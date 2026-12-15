# A proof assistant from indexed unions and closure arrows

**The first-stage construction works.** The ten constructors below suffice to define classical propositions, equality, value quantification, totality, dependent sections, least fixed points and induction. The same indexed union has two uses. It can detect whether a counterexample exists, and it can collect all functions that diverge on at least one required input.

A [separate stratified grammar](ProofSTT/Foundation/Hierarchy/Syntax.lean) adds one type-to-value operation. It supports arbitrary collections of Dedekind reals, mathematical function spaces, and quantification over type constructors. A diagonal argument gives a strict definability result on the natural numbers at every rank. The [expressiveness guide](EXPRESSIVENESS.md) gives the exact comparison with finite-type arithmetic across all finite ranks. The correspondence to Lean's dependent type theory remains open.

## Reading the evidence

All unqualified names in sections 1 through 8 are in `ProofSTT.Foundation`. A theorem such as `T.total_iff` is a Lean proof **about** the object language. A term of type `D Γ A B` contains an actual instruction stream and a Lean proof that the stream solves the stated sequent. The independent Elixir checker receives only data. It has no access to the Lean proof or denotation.

Try the [native examples](ProofSTT/Foundation/Examples.lean) and [higher-level examples](ProofSTT/Foundation/Hierarchy.lean) after `lake build`.

```sh
f=.lake/build/bin/foundation
"$f" --example totalLaw | elixir elixir/foundation.exs
"$f" --example successStrong | "$f"
"$f" --example onlyNil | "$f"
"$f" --example thunks | "$f"
"$f" --example graph --levels | elixir elixir/foundation.exs --levels
elixir elixir/cantor.exs | "$f" --levels
```

See [the roadmap](ROADMAP.md) for a compact status table and [the Elixir guide](elixir/README.md) for the formats. All examples discussed here are part of the project build or [the tests](tests/run.sh).

## 1. Executable values and ordinary arrows

The [machine](ProofSTT/Machine.lean) has finite values `atom(s)`, `[]`, `cons(v,w)`, `closure(body,env)` and `recList(base,step,env)`. Closure environments are lists of values. Program variables and type variables occupy different stacks. Higher-order application, self-application, branching on `[]` and structural list recursion are executable. This is a pure unary core. Concurrency, effects, exceptions with handlers and the full BEAM runtime are outside this model.

[Execution.run](ProofSTT/Foundation/Execution.lean) evaluates a command strictly from left to right with a depth budget.

| Operational event | Evidence |
| --- | --- |
| Success `f(x) ⇓ y` | Some budget returns `some (.ok y)`. |
| Error | Some budget returns `some .error`. Bad application, a missing variable and a malformed list tail can fail. |
| Divergence | Every budget returns `none`. |

A single `none` is inconclusive. The [regressions](tests/Foundation.lean) give the same one-step timeout for a success, an error and a diverging call. Larger budgets preserve any finished result. `Execution.erase_run` proves agreement with the old successful evaluator at **every** budget. `Execution.unique`, `success_no_error`, `diverges_iff` and `trichotomy` separate the outcomes.

[Execution.infinite_path](ProofSTT/Foundation/Demand.lean) identifies divergence with an infinite chain of required child commands. Evidence can skip a subcommand only after a successful evaluation justifies doing so. [Cycle certificates](ProofSTT/Foundation/Cycles.lean) exhibit a nonempty loop on such a path. Section 6 gives a different proof for an execution with no loop.

The only function constructor is the [ordinary arrow](ProofSTT/Foundation/Ordinary.lean).

```text
f ∈ A → B  iff  callable(f)
                 and for each x ∈ A
                       f(x) does not raise an error
                       every successful result belongs to B
```

Consequently `Fun = ⊥ → ⊥` denotes all callable values. For a singleton input, `{x} → ⊥` describes exactly the callables diverging at x. The complement of `{x} → ⊤` includes failed applications to noncallable values. `ordinary.strict` proves a strict difference from total correctness for every inhabited domain, regardless of the result type.

## 2. Syntax, scope and evidence

[Syntax.lean](ProofSTT/Foundation/Syntax.lean) defines the complete base-level type grammar.

```text
T ::= ⊥ | {v} | Xᵢ
    | T ∪ T | T ∩ T | ¬T | T × T | T → T
    | ⋃ x:T. T | ∀ X. T
```

The singleton literal stores a finite value, including any captured environment. A variable denotes the set at its de Bruijn index. The latest binding has index zero. At a **type binder** it is an arbitrary subset of the entire runtime domain. At a **value binder** it is the singleton of a selected element of the input set. In particular, type quantification includes subsets with no finite definition.

```text
⟦⋃ x:A. B⟧ρ = ⋃ { ⟦B⟧({v} :: ρ) | v ∈ ⟦A⟧ρ }
⟦∀ X. B⟧ρ   = ⋂ { ⟦B⟧(S   :: ρ) | S ⊆ Val }
⋂ x:A. B     = ¬ (⋃ x:A. ¬B)
```

The body is another finite tree. Neither binder accepts a host predicate. The semantic interpretation in Lean uses sets represented by functions into Prop. These functions are absent from submitted syntax. Subtyping is set inclusion. Negation is relative to the whole carrier.

[Binding.lean](ProofSTT/Foundation/Binding.lean) and `T.eval_inst` prove capture-avoiding renaming and substitution for both binders. A value witness must denote a singleton. The [binder rules](ProofSTT/Foundation/Binders.lean) require that fact and the corresponding membership premise before specializing at a witness. Introducing a fresh value adds both facts to a lifted context.

## 3. Logic without assumptions about arrows

Use `1 = {[]}` and `0 = ⊥`. A proposition is a type contained in 1. These [definitions and truth conditions](ProofSTT/Foundation/Logic.lean) work for **any** interpretation of the arrow, including a constant operation. Here braces on a bound variable mean its existing singleton interpretation. Binder bodies below are written with names for readability. The implementation shifts free variables when crossing binders.

| Operation | Expansion |
| --- | --- |
| Inhabitation `‖A‖` | `⋃ x:A. 1` |
| Falsity and truth | `0` and `1` |
| Negation of P | `1 ∖ P` |
| Conjunction and disjunction | `P ∩ Q` and `P ∪ Q` |
| Implication | `(1 ∖ P) ∪ Q` |
| Inclusion proposition `[A ⊆ B]` | `1 ∖ ‖A ∖ B‖` |
| Membership `x ∈ A` | `‖{x} ∩ A‖` |
| Value equality | `‖{x} ∩ {y}‖` |
| Type equality | `[A ⊆ B] ∩ [B ⊆ A]` |
| Existential and universal | `⋃ x:A. P(x)` and `1 ∩ ⋂ x:A. P(x)` |
| Conditional data `When(P,A)` | `⋃ p:P. A` with p fresh |

Inhabitation yields exactly 1 or 0. The selector returns arbitrary data A or nothing. It works even when A excludes `[]`. The intersection with 1 in the universal matters on an empty domain. Quantification over propositions restricts a type variable to subsets of 1.

The proof of `1 ⊆ [A ⊆ B]` still requires evidence. [D.reflect and D.read](ProofSTT/Foundation/LogicalProof.lean) convert in both directions using ordinary inclusions, cuts and a case split that supplies a counterexample in the negative branch. They do not evaluate semantic truth. `D.assumeInc`, `D.universal`, `D.witness`, `D.congruence` and `D.transport` generate further proof steps.

### Is the full binder necessary?

[Boundary.criterion](ProofSTT/Foundation/Probe.lean) proves that a single nonbinding test `E(A) = ⋃ x:A. ⊤` suffices with full type quantification. Select singletons by excluding sets that can be split into two inhabited parts. [The conversion](ProofSTT/Foundation/Compile.lean) preserves the two endpoints' denotations and supplies an accepted proof in the existing calculus. Use `--constant-body` to try it.

Removing even this test has precise consequences. [Locality](ProofSTT/Foundation/Locality.lean) excludes a uniform construction of inhabitation at `[]` and of [Totality(A) even when A contains `[]`](ProofSTT/Foundation/Boundary.lean). [Every fixed closed domain](VISIBILITY.md) has a totality test without indexed unions. Both checkers accept a conversion with evidence about the domain. [Strict domain and codomain](ProofSTT/Foundation/Strictness.lean) remain definable. One can still translate every inclusion **question** to a question about [membership at the executable identity](ProofSTT/Foundation/PointScope.lean). See [the proofs and examples](EXPRESSIVENESS.md#how-much-of-indexed-union-is-essential).

## 4. Totality, strictness and behavior

For a fixed x the difference `({x} → B) ∖ ({x} → ⊥)` requires a successful result in B. An error violates the first arrow. Divergence satisfies both arrows and is removed. Determinism ensures that one successful result in B suffices.

```text
Total(A,B)   = (A → B) ∖ (⋃ x:A. ({x} → ⊥))
Totality(A)  = Total(A,⊤)
[f(x) ⇓ y]   = [{f} ⊆ Total({x},{y})]
```

[ordinary.refine](ProofSTT/Foundation/Ordinary.lean) and [T.total_iff](ProofSTT/Foundation/Functions.lean) prove

```text
f ∈ Total(A,B)  iff  callable(f) ∧ ∀ x ∈ A, ∃ y ∈ B, f(x) ⇓ y
```

For empty A this denotes all and only callables, independently of B. The [definitions](ProofSTT/Foundation/Functions.lean) construct the successful domain, range, graph, error set and divergence predicate from this grammar. With `D_f = {x | ∃ y, f(x) ⇓ y}` and `R_f = {y | ∃ x, f(x) ⇓ y}`, the three refinements of callable values are as follows.

| Additional condition | Intersected with `A → B` | Guarantee |
| --- | --- | --- |
| StrictDomain(A) | Success(A,B) | `D_f ⊆ A` |
| StrictCodomain(B) | Strong(A,B) | `R_f ⊆ B` |
| Totality(A) | Total(A,B) | `A ⊆ D_f` |

This extends the decomposition in Duboc's [chapter 5](thesis-duboc/chapters/05_gradual.tex), “Specialization of strong arrows”. Two consequences have [portable proof generators](ProofSTT/Foundation/ContractProof.lean).

* Success alone implies strong typing. Any successful input must lie in A, where the ordinary arrow guarantees B.
* Success together with totality gives exactly `D_f = A`. The example `onlyNil` proves this for a [closure](ProofSTT/Foundation/Selective.lean) that returns `[]` on `[]` and diverges everywhere else.

Structural equality compares code and captures. Equality of successful graphs can identify a failing program with a diverging one. `T.behavioral` also compares error sets. `behavioral_iff` proves agreement of all three outcomes at every argument. Results here are compared as literal values. The [behavior certificate](ProofSTT/Foundation/Extensional.lean) proves inequality of two identity closures and agreement on every input.

[Contextual equivalence](BEHAVIOR.md) compares returned closures by every possible use. The single type equality `({x} → ⊥) = ({y} → ⊥)` captures agreement under every program context. This equivalence also has a coinductive characterization and a portable proof for closures returning themselves.

## 5. Dependent reasoning

```text
{x:A | P(x)} = ⋃ x:A. When(P(x), {x})
Σ x:A. B(x)  = ⋃ x:A. {x} × B(x)
Π x:A. B(x)  = Fun ∩ ⋂ x:A. Total({x}, B(x))
```

Using ordinary singleton arrows instead gives `partialPi`. The [decomposition](ProofSTT/Foundation/Dependent.lean) and `piLaw` certificate show that adding `Totality(A)` gives exactly Π. Both versions retain callability at empty A.

The same file proves introduction, elimination, substitution at a successful result, application β, projection β, pair η, transport along value and type equality and extensionality of total sections on their domain. [DependentProof](ProofSTT/Foundation/DependentProof.lean) and [RefinementProof](ProofSTT/Foundation/RefinementProof.lean) construct portable evidence. The `map` proof checks the curried closure over every pair of semantic types and every total function between them. The `copy` proof gives the input list itself as the singleton output type. The original dependent calculus, including J, transfers as described in section 8.

## 6. Least fixed points and program recursion

There is no μ constructor. [Recursive.lean](ProofSTT/Foundation/Recursive.lean) expands μ through the type binder with an inclusion guard.

```text
Guard(P,A) = ¬When(P,⊤) ∪ A
μ F        = ∀ X. Guard([F(X) ⊆ X], X)
```

This intersects exactly the pre-fixed points. Leastness holds for the intersection by definition. Claiming the recursive equation requires monotonicity. The syntactic check tracks polarity through negation, reverses the input of an ordinary arrow, and treats both the domain and body of an indexed union covariantly. It shifts indices under either binder. `T.recursive?` rejects failed checks. One can instead supply a proof of the algebraic monotonicity proposition. For example, `X ∩ ¬X` fails the syntactic check and has a proof of monotonicity because it is constantly empty.

The [variance](ProofSTT/Foundation/Variance.lean) and [induction](ProofSTT/Foundation/FixedProof.lean) generators expand into ordinary rules. The checker has no μ, positivity or induction instruction. The results include `F(μ F) = μ F`, induction from `F(P) ⊆ P`, and the stronger step `F(μ F ∩ P) ⊆ P`. The latter retains the original inductive domain in each hypothesis.

Three [regressions](ProofSTT/Foundation/Regression.lean) explain why this matters.

* For `T = :ok ∪ (:ok × T) ∪ ((:ok × :ok) → T)`, identity fails at stage two and succeeds at stage three. `identity_mem` and `arrow_sub` hold at the least fixed point. The `identityIn` and `arrowIn` certificates verify both claims.
* The guarded equation `X = {identity} → ¬X` has no solution. Test it on the identity closure itself.
* Even taking the union of **all finite unfoldings** can fail. The positive, arrow-free body `{[]} ∪ ({[]} × X) ∪ When([Nat ⊆ X], {:limit})` eventually includes every numeral individually. No finite stage contains them all, so the extra atom never occurs at a finite stage. The least fixed point contains it. See `beyond_omega`.

Type recursion has no direct effect on program evaluation. The executable proof language has complementary ways to reason about programs.

| Proof method | What is checked |
| --- | --- |
| [Observation and cycles](ProofSTT/Foundation/Calls.lean) | Ground evaluation to an actual result or error, or a required nonempty loop. |
| [Plan](ProofSTT/Foundation/Programs.lean) | A terminating expression with an inferred postcondition. The list recursor carries a syntactic motive indexed by the current list. |
| [Induction for general calls](ProofSTT/Foundation/InductiveCalls.lean) | Given callability, a proof for arbitrary X inside μF may assume total correctness on X to prove it on F(X). The invariant is the definable set of inputs on which the postcondition holds after a successful call. |
| [Safety](ProofSTT/Foundation/Safety.lean) | Partial correctness. A recursive call must establish the same literal closure and an argument in the input domain. The recursive contract is unavailable as a general inclusion hypothesis. Soundness follows by induction on evaluation depth. |

[Thunks.count](ProofSTT/Foundation/Thunks.lean) implements length by self-application. A link can be any closure returning the next link when called on `[]`. The input type is `μ X. {[]} ∪ Total({[]}, X)`. The `thunks` certificate proves termination with a natural result. The Lean theorems `Thunks.graph` and `Thunks.domain` prove the exact answer and the converse for every input. A link that returns itself is outside the least fixed point. The `thunksLoop` proof checks divergence there.

[Growing.loop](ProofSTT/Foundation/Growing.lean) tail-calls itself with a strictly longer list. `Growing.no_cycle` rules out **every** cycle certificate for it. The `growing` proof instead establishes `⊤ → ⊥`, certifying divergence at every input. The [Elixir generator](elixir/growing.exs) constructs this proof independently.

[Greatest fixed points](ProofSTT/Foundation/Postfixed.lean) and [coinduction](ProofSTT/Foundation/Coinduction.lean) follow by dual reasoning. The examples `coinduction` and `force` prove productivity and unfolding using the same quantified proof rules.

### Data-valued recursion and program correctness

[The dependent recursor](RECURSION.md#from-induction-to-a-data-valued-recursor) constructs a mathematical term with a given base, step and indexed result type at any finite rank. Its two equations and uniqueness are proved using the existing certificates. Taking values in a universe gives the type of lists of length n.

The [pointwise proof](ProofSTT/Foundation/Pointwise.lean) recovers the older definition of map for arbitrary dependent postconditions. A relation of pairs in the runtime algebra represents the family. The [mapLength certificate](RECURSION.md) combines the runtime derivation with vector equations and induction to prove totality with the original length at every index.

## 7. Decidable proof verification

The [kernel](ProofSTT/Foundation/Kernel.lean) is a Boolean interpreter of prefix proof streams. A rule replaces the leading goal by a finite list of obligations. Replay succeeds exactly when the instructions and goals run out together. The checker requires closed endpoints. Auxiliary sequents at level zero are interpreted for every assignment. At higher levels the [ranked kernel](ProofSTT/Foundation/Hierarchy/Kernel.lean) also checks the scope and level of every premise.

* `Certificate.sound` and `Bundle.sound` prove semantic inclusion for every accepted decoded request. `Certificate.consistent` rules out a proof of `1 ⊆ 0`.
* The [ranked proof builders](ProofSTT/Foundation/Hierarchy/Proof/Replay.lean) produce ordinary streams together with a proof of replay on the exact goal. They cover [deduction and transport](ProofSTT/Foundation/Hierarchy/Proof/Logic.lean), [dependent pairs and functions](ProofSTT/Foundation/Hierarchy/Proof/Dependent.lean), [variance](ProofSTT/Foundation/Hierarchy/Proof/Variance.lean) and [induction](ProofSTT/Foundation/Hierarchy/Proof/Fixed.lean). [The β, η and Leibniz scripts](ProofSTT/Foundation/Hierarchy/Proof/Laws.lean) work for every finite sort. [The list scripts](ProofSTT/Foundation/Hierarchy/Proof/Induction.lean) work for every rank. The `manualFixed` example uses a supplied proof of monotonicity for a layer with a negative occurrence.
* [The higher-order proof compiler](ProofSTT/Foundation/Hierarchy/Higher/Proof/Deduction.lean) translates classical natural deductions into ranked streams. This includes β, η, both function and propositional extensionality, induction with parameters, and the elementary equations of arithmetic. A [calculation step](ProofSTT/Foundation/Hierarchy/Calculation.lean) checks explicit rewrites of structural programs on singleton arguments. It compares both sides with their algebraic graph expressions. No arithmetic equation is assumed.
* [Sharing](ProofSTT/Foundation/Hierarchy/Sharing/Encode.lean) stores each distinct ranked expression once. `Packed.round_trip` and `Packed.check_pack` give exact recovery of the original stream and its verdict. Try `"$f" --example addZero --levels --shared | elixir elixir/foundation.exs --levels`.
* A [diagonal argument](EXPRESSIVENESS.md#can-an-executable-verifier-accept-every-true-inclusion) proves that a sound executable closure verifier misses some valid base inclusion, even with arbitrary runtime witnesses. It also gives the exact rank needed for a semantic test of lower-rank inclusions.
* The [Elixir implementation](elixir/lib/proof_stt/foundation/checker.ex) implements its own replay, evaluator and side-condition generation. The [differential tests](tests/foundation.sh) send generated proofs, incorrect witnesses, timeouts, tampered programs, bad level crossings, malformed JSON structures and edited streams to both implementations.
* The trust claim is about the formal Lean checkers on decoded structures. The JSON parsers, compiler, host execution and handwritten Elixir implementation have no cross-language correctness theorem. A failed certificate leaves the semantic question open. A resource limit on an actual machine is independent of mathematical decidability of replay.

## 8. Formal comparisons

### The earlier calculus

The [earlier experiment](FOUNDATIONS.md) had two total-arrow interpretations. [Legacy.embed](ProofSTT/Foundation/Legacy.lean) translates the unrestricted contract to `⋂ x:A. Total({x}, B)`. This contains **every** value for empty A. `Legacy.guarded` translates the callable-only version directly to `Total(A,B)`. Both interpretations have exact preservation theorems. Substitutions commute with the [translation](ProofSTT/Foundation/LegacyBinding.lean).

`Legacy.union`, `inter`, `sigma` and `mu` establish agreement with the old derived binders, sums and fixed points. The old inclusion proposition is the new `When([A ⊆ B], ⊤)`. The old Π agrees after intersecting its translation with Fun. `pi_nonempty` proves agreement without that intersection on inhabited domains. `pi_difference` shows why a blanket replacement would invalidate earlier results.

[Bundle.transfer_iff](ProofSTT/Foundation/Transfer.lean) proves that a translated certificate is accepted exactly when the original is. The bundle records the original proof, rechecks it, and supplies only its translated inclusion as a lemma. `Legacy.accepted` covers every previous dependent typing derivation. `Legacy.preserves` covers open assignments and the exact successful value of the erased program. This is proof reuse through a verified bridge. The proof instructions of earlier derivations still use their own checker.

The new checker also proves something that the earlier checker could not. [Separation.strictly_more](ProofSTT/Foundation/Transfer.lean) supplies a certificate for the exact translation of the earlier unprovable self-application example and a proof that every old instruction stream for it fails.

### Finite graphs

Keep the two comparisons separate. [Trace](ProofSTT/Foundation/Trace.lean) works over graphs of the same runtime values. [Static](ProofSTT/Foundation/Static.lean) compares two different carriers, nested finite graphs and closures.

* An actual sample has a value edge for success and an error edge for failure. Divergence contributes no edge. There is no runtime input for the graph model's universal probe. `Trace.all_samples` proves the ordinary arrow equivalent to callability and satisfaction by every actual sample. For n arrow tests, `Trace.finite` gives one simultaneous sample with at most n edges. This is an existence theorem.
* [Static.transfer](ProofSTT/Foundation/Static.lean) preserves graph inclusions for closed expressions of constants, Boolean operations, products and ordinary arrows with arbitrary finite nesting. A deterministic closure at a singleton input distributes a union of outputs into a union of arrows. A graph may contain two different outputs at that input. [Static.Relation.reverse_gap](ProofSTT/Foundation/Static/Exact.lean) exhibits the failed converse even for canonical graphs.
* [Static.Relation.transfer](ProofSTT/Foundation/Static/Transfer.lean) extends preservation to positive recursive data and to both earlier interpretations of recursion. Closed arrows may test recursive data and may occur inside recursive lists. No arrow may refer back to an enclosing recursive variable. For arrow-free data, [inclusions coincide](ProofSTT/Foundation/Static/Exact.lean) even with full type quantification.
* The guard just described matters. For `F(X) = ¬(⊤ → ⊤) ∪ (⊤ → X)`, the least fixed point contains all finite graph values. Every observed output has smaller rank. For closures, `id(id) ⇓ id` gives a cycle of successful results. The [least fixed point](ProofSTT/Foundation/RecursiveGap.lean) excludes identity, even though ⊤ is also a fixed point. Replay the `descent` proof. No type quantifier occurs in F.
* One type quantifier already invalidates unrestricted transfer. [Static.quantifier_gap](ProofSTT/Foundation/StaticGap.lean) uses the same syntax to require a nonempty collection of observed inputs closed under `x ↦ ([],x)`, while excluding universal probe edges. No finite graph can satisfy it. Runtime identity does, with the certificate `infinite`.

For quantified data with a fixed finite collection of closed arrow tests, [Static.Relation.criterion](ProofSTT/Foundation/Static/Criterion.lean) characterizes preservation of **all** inclusions in that fragment. The tests must jointly permit infinitely many distinct edges. [The comparison](EXPRESSIVENESS.md#which-finite-graph-inclusions-transfer) explains why one has to distinguish mathematical finite relations from lists of edges.

The [reverse criterion](GRAPHS.md) characterizes agreement on **every Boolean inclusion between arrows** for a fixed finite collection of data domains. On numerical domains, each domain must be inhabited and subtracting a union of tested domains must leave nothing or infinitely many inputs. [Three deterministic edges](ProofSTT/Foundation/Trace/Limits.lean) show why this simplification needs an assumption on the inputs.

There is also a precise simple-arrow criterion. Define

```text
O(A) = { x | [(A → ⊥) ⊆ ({x} → ⊥)] }
```

[Observation](ProofSTT/Foundation/Observation.lean) proves this operation extensive, monotone and idempotent. It is the largest input enlargement that preserves the arrow to bottom. Every closure of type `A → B` also has type `O(A) → O(B)`. If **either** A or B is closed under O, the following condition is exact.

```text
(A → B) ⊆ (C → D)  iff  C ⊆ O(A)  and  (C inhabited implies B ⊆ D)
```

For singleton inputs [there is a complete contextual description of O](BEHAVIOR.md#implication-for-semantic-subtyping). A total program recognizing A on the entire carrier exists for precisely four sets in this machine.

For closed A, replace O(A) by A. In particular every [executable domain recognizer](ProofSTT/Foundation/Recognizable.lean) yields closed A. With C inhabited, the graph criterion is then recovered exactly. For empty C the universal probe can still make a graph inclusion fail. A further difference occurs with two inhabited singleton inputs. The [context argument](ProofSTT/Foundation/Contextual.lean) shows that the machine cannot recognize one identity closure against an otherwise identical closure with unused captures. An ordinary arrow into ⊥ cannot distinguish the two inputs. A graph with one edge can. An intensional singleton result type can distinguish them even at runtime.

### Standard second-order arithmetic

[Upper](ProofSTT/Foundation/Upper.lean) encodes values, open membership, successful execution and [runtime errors](ProofSTT/Foundation/Upper/Failure.lean) in full standard second-order arithmetic. `sentence_iff` closes every free position in a proposed inclusion. In the [converse translation](ProofSTT/Foundation/Arithmetic.lean), `formula_iff` holds for an arbitrary interpretation of the arrow. The image uses only ⊥, `[]`, variables, Boolean operations, products and both binders. Closure literals and arrows are unnecessary for this lower bound.

`Upper.eliminate` reduces **validity questions** to this minimal fragment. It does not replace each type by an arrow-free type with identical members. `Upper.proofs` separately transfers explicit derivations in the earlier arithmetic proof calculus. Standard semantic truth for every formula would be a much stronger specification for a verifier.

## 9. What a higher rank buys

[Domain.lean](ProofSTT/Foundation/Hierarchy/Domain.lean) defines the runtime domain at rank zero. Each next domain consists of finite pairs and tagged boxes of arbitrary subsets of the preceding domain. The tags keep a pair distinct from every box. The hierarchy is indexed by natural numbers. The choices of rank and of bound variables are explicit in [Term](ProofSTT/Foundation/Hierarchy/Syntax.lean). An ordinary arrow or runtime literal is well sorted only at zero.

```text
D₀      = Val
Dᵢ₊₁    = finite trees with leaves box(A) for A ⊆ Dᵢ
⟦Box A⟧ = {box(⟦A⟧)}
A ∈ F   iff  Box A ⊆ F
```

A set binder or indexed union over rank j can produce a set at another rank i. Propositions always land at zero. There is no rank-polymorphic self-application of Box. [Substitution](ProofSTT/Foundation/Hierarchy/Binding.lean) checks levels. `Term.self_forbidden` excludes a direct same-level variable/box confusion. Box is **invariant** in a recursive variable. Treating it as covariant would admit a [well-sorted equation without a solution](ProofSTT/Foundation/Hierarchy/Recursion.lean).

### Derived constructions and checked examples

* [Lifting](ProofSTT/Foundation/Hierarchy/Lifting.lean) derives `universeOf i`, the set of boxes of all subsets of Dᵢ. `decodeSet` unions all sets named by boxes in a collection. It decodes a singleton box exactly. `power` is the full powerset and `liftSet` maps each member to its boxed singleton. They both preserve and reflect inclusion. By contrast, `Box A ⊆ Box B` means A and B are extensionally equal.
* [Relations](ProofSTT/Foundation/Hierarchy/Relations.lean) builds Π-spaces of mathematical functions as boxed functional relations. `pi_full` gives exactly all dependent sections between the indicated sets. The graph determines its section, and application computes by a derived fiber. [Realization](ProofSTT/Foundation/Hierarchy/Realization.lean) proves when an executable closure implements one of these maps. The `graph` certificate imports a checked runtime proof to construct the identity graph.
* [Mixed.full](ProofSTT/Foundation/Hierarchy/Mixed.lean) allows the source at i and output family at j to differ in rank. Iterated [promotion](ProofSTT/Foundation/Hierarchy/Promotion.lean) puts their pairs at k = max(i,j) and graphs of sections at k+1. [Abstraction](ProofSTT/Foundation/Hierarchy/Abstraction.lean) proves formation, introduction, substitution β and η. [MapRule.sound](ProofSTT/Foundation/Hierarchy/Maps.lean) checks the corresponding expansion rules. The `polymorphic` example proves membership in `Π A:universeOf i. Π x:decode(A). {x}`.
* [The optimal rank](UNIVERSES.md#the-least-rank-for-a-full-function-space) to store all functions Dᵢ → Dⱼ as individual values is max(i+1,j). The bound is attained by a second, more compact representation with dependent fibers.
* [Families.full](ProofSTT/Foundation/Hierarchy/Families.lean) gives one code for each assignment of subsets of Dⱼ to the points of a domain in Dᵢ. `classify` maps an open type B(x) to the graph x ↦ box(B(x)). `display` applies that graph and decodes the resulting box. Both β and η hold. The `powersets` proof gives an example. The [polymorphic identity](ProofSTT/Foundation/Hierarchy/Instances.lean) is the unique extensional point of its specification.
* [Mixed.pair_elim](ProofSTT/Foundation/Hierarchy/Projections.lean) computes the second projection in the fiber determined by the first. [Package proofs](ProofSTT/Foundation/Hierarchy/Packages.lean) check introduction, projections, β and η for `Σ A:universeOf i. decode(A)`.
* [Diagonal.separation](ProofSTT/Foundation/Hierarchy/Diagonal.lean) gives a closed mathematical function from all runtime values to two distinct values that no closure realizes. At x choose the other value if x applied to itself returns `[]`, and choose `[]` otherwise.
* [Reals](ProofSTT/Foundation/Hierarchy/Reals.lean) represents Dedekind cuts by canonical boxed sets of rational codes. [Reals.all_collections](ProofSTT/Foundation/Hierarchy/Completeness.lean) covers **every** subset of these reals one rank higher, with no countability condition. `Reals.complete` checks the closed statement that every inhabited bounded family has a least upper bound, given by union of cuts. This longer proof is checked in Lean.
* [Universes.full](ProofSTT/Foundation/Hierarchy/Universes.lean) represents all functions from subsets of Dᵢ to subsets of Dᵢ at rank i+2. Its quantifier ranges over all such functions. `Universes.compute` proves application. `no_same_level` proves that even all two-valued functions on Dᵢ cannot inject back into Dᵢ.
* The [Cantor certificate](ProofSTT/Foundation/Hierarchy/Cantor.lean) constructs, for every relation, a subset different from every row. The [induction certificates](ProofSTT/Foundation/Hierarchy/Induction.lean) verify folding, unfolding and a proof about lists of boxes. These are portable proofs in the higher calculus.

### Dependent proofs about type codes

[The dependent presentation](UNIVERSES.md) implements explicit universes with coding and decoding. The [compiler](ProofSTT/Foundation/Hierarchy/Tarski/Compiler.lean) accepts a derivation Γ ⊢ t : A and emits only ranked proof steps. Rules cover dependent abstraction and application, packages and projections, β and η, equality transport and J, type-valued functions, power sets and explicit promotion. The [proof transformation](ProofSTT/Foundation/Hierarchy/Proof/Instantiation/Discharge.lean) provides simultaneous substitution in open proofs. `Has.conservative` proves that this presentation preserves and reflects provability of closed ranked inclusions.

### A strict definability result

A cardinality increase alone would leave open whether the syntax defines more subsets of the naturals. The following results address that stronger question.

1. [Truth.Numbers.exact_zero](ProofSTT/Foundation/Hierarchy/Truth/Numbers.lean) identifies the subsets of the naturals definable without parameters at rank zero with exactly those definable in full standard second-order arithmetic.
2. [Truth.code](ProofSTT/Foundation/Hierarchy/Truth/Code.lean) represents a finite base type by a runtime value. A rank-one set can store a compositional interpretation table with boxed environments, codes and queried values. [Truth.equations](ProofSTT/Foundation/Hierarchy/Truth/Syntax.lean) is a finite type expression constraining that table. There is at least one solution, and all solutions agree on actual codes.
3. [Truth.interpret_code](ProofSTT/Foundation/Hierarchy/Truth/Interpreter.lean) recovers base membership. `reflects_subtyping` gives the truth condition for any closed base inclusion. No reflection instruction is added to the checker.
4. A [pure algebraic serialization](ProofSTT/Foundation/Hierarchy/Truth/Serialization.lean) converts codes of the minimal fragment into numbers. [Truth.beyond_second_order](ProofSTT/Foundation/Hierarchy/Truth/Separation.lean) uses diagonalization to exclude every parameter-free second-order arithmetic definition of the resulting set of naturals. `Truth.Numbers.strict_rank` proves that a single closed expression with binder ranks at most one differs from every closed expression restricted to rank zero, even when tested only on numerals.

These are semantic results about the formal languages in this repository. Allowing an arbitrary set of naturals as a free parameter would trivialize the distinction. The proofs do not give a procedure for deciding base subtyping. They do not measure the proof-theoretic strength of the certificate systems.

[The general interpreter](ProofSTT/Foundation/Hierarchy/Rank/Correct.lean) extends the construction from rank zero to **any** input bound n. [Rank.reflects_subtyping](ProofSTT/Foundation/Hierarchy/Rank/Strict.lean) tests lower-level inclusions at the next rank. A [rank-preserving translation](ProofSTT/Foundation/Hierarchy/Rank/Numeric/Translate.lean) encodes even literal closures by arithmetic, so the diagonal test can be restricted to numbers. [Rank.Numeric.strict](ProofSTT/Foundation/Hierarchy/Rank/Numeric/Strict.lean) proves that each step from n to n+1 defines a new subset of ℕ. See the [walkthrough](EXPRESSIVENESS.md#do-later-ranks-keep-adding-mathematical-content).

### The bound across all finite ranks

[Higher.Form](ProofSTT/Foundation/Hierarchy/Higher/Language.lean) formalizes finite-type arithmetic with full function spaces over naturals and truth values. [Form.correct](ProofSTT/Foundation/Hierarchy/Higher/Correct.lean) compiles open terms into the existing grammar. [The reverse translation](ProofSTT/Foundation/Hierarchy/Higher/Upper/Membership.lean) codes each higher-rank pair tree by a predicate of a finite type. [Higher.Reverse.exact_finite_types](ProofSTT/Foundation/Hierarchy/Higher/Comparison.lean) gives exactly the same parameter-free definable subsets of the natural numbers in both directions. The [worked examples](EXPRESSIVENESS.md#from-finite-type-arithmetic-to-inclusions) include a proof of arithmetic induction by portable certificate, with P ranging over the full space of maps ℕ → Prop. [The exact rank comparison](EXPRESSIVENESS.md#exact-comparison-at-each-rank) identifies rank n with standard order n+2 arithmetic. [The proof translation](EXPRESSIVENESS.md#which-deductions-compile) establishes a deductive lower bound separately.

[Rank.beyond_ranks](ProofSTT/Foundation/Hierarchy/Rank/Limit.lean) gives a concrete limitation compared with Lean. Using Lean to interpret the entire hierarchy, define the set of numbers n for which there is no closed expression numbered n containing the numeral for n. This set cannot be defined by any closed finite-rank expression with the same interpretation on numerals.

### From external indices to rank variables

[The limit experiment](LIMIT.md) lets a variable range over every finite rank. One formula tests the truth condition of every lower inclusion. Its [numerical diagonal](ProofSTT/Foundation/Omega/Strict.lean) lies beyond all finite ranks. The limit also admits a new diagonal in Lean and still lacks a truth predicate for its own inclusions. Use `--omega` for the separate [checker](ProofSTT/Foundation/Omega/Kernel.lean).

### Closed universes

The [size obstruction](ProofSTT/Foundation/UniverseLimits.lean) also applies to every candidate smaller universe with the naturals and full dependent functions in these models. [A larger model](INNER.md) uses well-founded collections to interpret the very same syntax as Ω. It has a strict numerical separation from Ω and, given the requisite size, supports cumulative universes closed under full Π, Σ and W-types. The `--universes` checker verifies the size declarations alongside the proof.

The [comparison of universes](STRATA.md) characterizes containment and lifting. The [truth and size theorems](HEIGHT.md) give exact conditions for internal reflection and additional definability on ℕ.

[The source calculus](CALCULUS.md) builds an impredicative sort of propositions and cumulative data sorts in this larger model. Its compiler translates dependent functions, pairs, equality elimination and coherent data extraction from mere existence into ordinary universe proofs. It also explains why graph-coded predicates characterize equality only on small domains. [Quotients](CALCULUS.md#quotients) use invariant subsets and indexed union. [Indexed inductive declarations](DECLARATIONS.md) derive from monotone operators with an index constraint on each child. [Automatic conversion](CALCULUS.md#automatic-conversion) constructs proofs of equations, including verified constructor reductions.

## What remains open

The core has finite syntax, explicit replayable proofs and a strictly more expressive stratified semantics. The [comparison with Lean](CALCULUS.md#remaining-differences-with-lean) describes what would still be needed to translate Lean's universe parameters, conversion and full range of inductive declarations. A full space of maps on a whole domain Dᵢ requires at least rank i+1. The distinction between intensional program identity and extensional maps is essential. The existing operational model is a starting point for the Elixir project. Proving correspondence with the source language, its runtime and its optimized static descriptors remains a separate task.
