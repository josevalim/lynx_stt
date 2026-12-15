# What indexed union and higher ranks add

The [closure calculus](CLOSURES.md) has two different kinds of expressiveness. Given a type depending on a parameter, can we build a type with exactly the same members using fewer operations? Given an inclusion, can we express a new question with exactly the same truth value? The answers differ even on the runtime domain.

This guide uses [finite syntax](ProofSTT/Foundation/Syntax.lean). Variables range over all subsets of a domain. A variable bound by an indexed union ranges over singletons. A theorem about the semantics of these expressions is distinct from a certificate that the object checker accepts.

## How much of indexed union is essential?

Call the grammar without indexed union *plain*. It still has ordinary arrows, all finite literal values including closures, and full type quantification. Write `E(A)` for the type equal to ⊤ when A is inhabited and ⊥ otherwise.

| Task | Plain | Plain plus E |
| --- | --- | --- |
| Test a proposed inclusion at one designated closure | Yes | Yes |
| Express strict domain and strict codomain as types of closures | Yes | Yes |
| Test arbitrary inhabitation at the data value `[]` | No | Yes |
| Construct the set of closures total on a variable domain A, even given `[] ∈ A` | No | Yes |
| Preserve all members of every open type in the full grammar | No | Yes |

### Sufficiency

[Boundary.criterion](ProofSTT/Foundation/Probe.lean) proves that a **uniform nonemptiness test** is necessary and sufficient for expressing every indexed union. This applies to either fragment above and to any interpretation of the arrow. Necessity follows by choosing the constant body ⊤. For sufficiency, use the type-level existential `∃ X. B = ¬∀ X. ¬B`.

```text
Atomic(X) = E(X) ∩ ∀ Y. ¬(E(X ∩ Y) ∩ E(X ∖ Y))
⋃ x:A. B(x) = ∃ X. Atomic(X) ∩ ¬E(X ∖ A) ∩ B(X)
```

A nonempty X is a singleton exactly when no Y splits it into two inhabited parts. Quantification over all subsets includes the singleton of any chosen element. The two guards therefore select precisely the singletons in A. Both guards are uniform across **all** possible result points of B. The [compiler](ProofSTT/Foundation/Probe.lean) proves scope and denotation preservation for arbitrary open terms.

In the earlier unrestricted total-contract semantics, `¬(A → ⊥)` supplies E. With ordinary arrows this expression includes all noncallables, even if A is empty. The new syntax supplies E by `⋃ x:A. ⊤`. This is the only use of indexed union in the compiler's output. A test returning just `{[]}` on success does not by itself have the same uniformity as E.

[Boundary.proof_iff](ProofSTT/Foundation/ProbeProof.lean) translates subtyping proofs in both directions for these endpoints. [Boundary.reduce_checked](ProofSTT/Foundation/Compile.lean) takes a checked runtime bundle, converts both sides of the main claim and constructs an accepted proof of the result. The translation preserves the original imports. Intermediate proof steps still have access to the ordinary full checker.

```sh
f=.lake/build/bin/foundation
"$f" --example map | "$f" --constant-body | elixir elixir/foundation.exs
.lake/build/bin/algebra --example depBeta | "$f" --constant-body --legacy | "$f"
```

### Necessity for uniform types

[Boundary.locality](ProofSTT/Foundation/Locality.lean) says that membership at a point in S only depends on the parameters restricted to S, provided S satisfies three closure conditions.

1. For a pair in S, both components are in S.
2. For a callable in S, every input on which the call succeeds or errors is in S.
3. For a successful call of a value in S, the result is in S.

An ordinary arrow imposes no further condition on a diverging input. In the case of type quantification, compare the two assignments extended by the same arbitrary set. These are the key steps of the induction over the plain grammar. S need not be finite.

At `[]`, take S to be just `{[]}`. The parameter can change from empty to `{:other}` without changing the judgment there. This rules out even a nonemptiness test that returns truth at `[]`.

For totality take the [selective closure](ProofSTT/Foundation/Selective.lean) s that returns `[]` on `[]` and diverges otherwise. The set `S = {s, []}` satisfies all three conditions. The domains `{[]}` and `{[], :other}` agree on S. The first requires a successful result that s supplies. The second requires an additional result it never supplies. [Boundary.no_total_inhabited](ProofSTT/Foundation/Boundary.lean) rules out any plain expression defining this operation on the input parameter. This concerns a **uniform** construction. [Every fixed closed domain](VISIBILITY.md) admits a plain totality type. There is also an exact criterion for families admitting a uniform expression. A third problem arises when the compiler receives a closed expression, possibly containing indexed unions. The [classification on codes](ProofSTT/Foundation/Visibility/Compiler/Exact.lean) determines which promises allow a single compiler. Proofs about the domain let `--plain-total` handle all three cases.

### Which numerical sets survive without indexed union?

Use unary numerals n built from `[]` and S(x) = (`[]`, x). Test whether the numeral belongs to a closed type. With no indexed union the possible sets are **exactly the finite and cofinite subsets of ℕ**. This holds [at the runtime level](ProofSTT/Foundation/LocalNumbers.lean), [across all finite ranks and at the limit](ProofSTT/Foundation/Omega/Local.lean), and [in every hereditary universe](HEIGHT.md).

A literal can recognize a fixed numeral, and an arrow never contains a numeral. A product can inspect the head `[]` and consume one element of the tail. A finite expression has a computable bound on these inspections. Two longer lists agree if the environment agrees at `[]` and the visible suffixes. The difficult case is full type quantification. Given **any** subset in one assignment, the proof constructs a subset in the other assignment with the corresponding membership bits at all these positions. Once a type is closed, no assignment remains to distinguish the lists. Conversely, a type can encode a finite table and a constant answer beyond it.

Parity shows how sharp this result is. [Parity.proof](ProofSTT/Foundation/Parity.lean) gives an explicit inclusion certificate for the partition

```text
Even = μX. {[]} ∪ S(S(X))
Odd  = S(Even)

Nat = Even ∪ Odd           Even ⊆ ¬Odd
```

A product elimination rule opens two fresh singleton variables. This lets the proof split a case on the tail and retain the head. Induction uses only the derived μ rules. `Parity.even_iff` proves that Even recognizes exactly the even numerals. Both checkers also accept the version in which every indexed union of the statement uses the constant body ⊤.

```sh
f=.lake/build/bin/foundation
"$f" --example parity | "$f" --constant-body | elixir elixir/foundation.exs
```

At the limit, [just six forms](LIMIT.md#six-forms-suffice-for-numerical-definitions) retain all the numerical expressiveness, including the example beyond full finite-type arithmetic.

### Why strictness behaves differently

[Boundary.onSuccess_iff](ProofSTT/Foundation/Strictness.lean) gives an alternative expansion that uses no indexed union.

```text
Good(A,B) = Fun ∩ ∀ X. (¬((A ∩ X) → ⊤) ∪ ((A ∩ X) → B))
StrictDomain(A)   = Good(¬A, ⊥)
StrictCodomain(B) = Good(⊤, B)
```

Good constrains every **successful** result from A to B while allowing errors. If there is a bad success at x, choose X equal to its singleton. Conversely, on any restriction where all errors are excluded, bounding the successes suffices to prove the ordinary arrow. Intersecting these formulas with `A → B` recovers the success and strong arrows of [the main construction](CLOSURES.md#4-totality-strictness-and-behavior).

### Why an inclusion question is easier

Let id be the executable closure with body `var 0` and empty environment. Then `id ∈ A → B` exactly when `A ⊆ B`. [D.identity_iff](ProofSTT/Foundation/ProbeProof.lean) gives proof conversions for this particular equivalence.

The [point translation](ProofSTT/Foundation/Point.lean) goes further. It represents the question “is v in T?” at id, with `{v}` in a fresh slot. At that one point it can test singletonhood, range over singletons using type quantification and test successful evaluation with singleton arrow differences. It translates membership structurally, including arrows whose domain and codomain themselves contain indexed unions. [Point.valid](ProofSTT/Foundation/PointScope.lean) yields

```text
A ⊆ B    iff    {id} ⊆ claim(A,B)
```

The right side is plain. The reduction preserves the answer for each assignment. It supplies neither an equivalent type at every data point nor a general proof compiler for the reduced questions. The identity used here is an ordinary machine value. There is no infinite-graph constant, evaluation oracle or bounded unfolding of recursive types.

## Which finite-graph inclusions transfer?

The [reverse comparison](GRAPHS.md) asks when both models validate the same Boolean inclusions for arrows with fixed input types. The results here also cover expressions with recursive data **around** the arrows.

An ordinary arrow is a universal constraint on observations. A closure satisfying finitely many arrow tests has a finite sample with the same test results. A negative test needs at most one counterexample. Nested arrows require further samples of their arguments and results. A single graph for every possible test would be a stronger demand.

The following results concern finite relations on a nested domain of atoms, nil, pairs and graphs with the two special endpoints for probe and error. The [canonical representation](ProofSTT/Foundation/Static/Canonical.lean) sorts and deduplicates edges recursively. It excludes the earlier observer. `Relation.graph_eq` identifies graphs exactly by the set of their edges. [Locality](ProofSTT/Foundation/Static/Carrier.lean) proves that membership at a canonical value depends only on canonical points. Quantification, pre-fixed points and guarded unfolding restrict to this carrier.

| Fragment | Graph inclusion implies closure inclusion | Converse |
| --- | --- | --- |
| [Recursive data and closed arrow tests](ProofSTT/Foundation/Static/Transfer.lean) | Yes | Can fail by determinism |
| [Arrow-free data, including quantification and positive recursion](ProofSTT/Foundation/Static/Exact.lean) | Yes | Yes |
| [Recursion through arrow codomains](ProofSTT/Foundation/RecursiveGap.lean) | Can fail for a positive layer | Can fail |
| [Quantifying across arrow boundaries](ProofSTT/Foundation/StaticGap.lean) | Can fail with one quantifier | Can fail |

In the first row the [fragment check](ProofSTT/Foundation/Static/Fragment.lean) allows both least and guarded definitions with positive bodies. A guarded definition also has to pass the old guard test. Each arrow starts a closed subexpression. For example, a recursive list can have members that are functions from naturals to naturals. A function can take or return those lists. The proof samples arrows up to their nesting depth and maps data spines recursively to their full length. [The fixed-point argument](ProofSTT/Foundation/Static/Fixed.lean) needs no rank comparison between a closure and its approximating graph.

For the third row take `F(X) = ¬(⊤ → ⊤) ∪ (⊤ → X)`. Both graph interpretations give ⊤. In the runtime interpretation, follow a successful result from f only if f satisfies ⊤ → ⊤. The least fixed point consists exactly of the values accessible under this relation. A function diverging everywhere has no outgoing edge and belongs immediately. Identity has an edge to itself and stays outside. The `descent` certificate uses the complement of the identity singleton as a pre-fixed point.

### Quantified data with closed arrow tests

Fix a finite family of tests `Aᵢ → Bᵢ`, each in the first row. Build data expressions using those tests as leaves, constants, Boolean operations, products, type quantification and positive data recursion. The quantifiers and recursive variables of the enclosing expression stay outside each test. An edge is **compatible** if every test accepting its input admits its output.

[Relation.criterion](ProofSTT/Foundation/Static/Criterion.lean) proves that **every** graph inclusion in this language transfers exactly when there are infinitely many distinct compatible edges. This is a criterion on the whole fragment. A particular inclusion can transfer under weaker conditions.

* For sufficiency, [choose a fresh compatible edge](ProofSTT/Foundation/Static/Abundant.lean) numbered above every edge in each sample and differently for each closure. Adding it preserves all the tests. The new maximum identifies the closure, so the resulting injection can transport quantification over arbitrary sets.
* For necessity, all closures diverging everywhere pass all tests. Even unused captures distinguish infinitely many such values. If only finitely many edges are compatible, only finitely many canonical graphs pass every test. [A finite type for each n](ProofSTT/Foundation/Static/Distinct.lean) asks for n distinct entries in their intersection. It uses a set variable to distinguish each head from its tail. For sufficiently large n the type is empty on graphs and inhabited by closures.
* Two [sufficient conditions](ProofSTT/Foundation/Static/Examples.lean) are a common missed input or a common permitted output. In either case the opposite endpoint can vary freely. The test `⊤ → ⊥` has no compatible edge. It admits just the empty graph.

The original list carrier retains multiplicity and order as part of value identity. [Tests.criterion](ProofSTT/Foundation/Static/Common.lean) proves that **one** compatible edge suffices there, by assigning different numbers of repetitions. The tests `¬{[]} → ⊥` and `{[]} → {[]}` permit only `[] ↦ []`. That gives just two finite relations, empty and singleton, but infinitely many lists. [Relation.different](ProofSTT/Foundation/Static/Examples.lean) verifies the difference formally.

## What changes as ranks increase?

| Language | Semantic result | Evidence |
| --- | --- | --- |
| Plain runtime grammar | Inclusion questions have the expressive power of full standard second-order arithmetic. | [Point.arithmetic](ProofSTT/Foundation/PointScope.lean) and [Upper.sentence_iff](ProofSTT/Foundation/Upper.lean) |
| Full runtime grammar | The same bound on validity, and exactly the parameter-free second-order definable subsets of ℕ. | [Upper.lower](ProofSTT/Foundation/Arithmetic.lean) and [Truth.Numbers.exact_zero](ProofSTT/Foundation/Hierarchy/Truth/Numbers.lean) |
| Ranks at most one | A particular definable set of naturals exceeds that bound. | [Truth.beyond_second_order](ProofSTT/Foundation/Hierarchy/Truth/Separation.lean) |
| Rank bound n | Full standard order n+2 arithmetic, for both validity and parameter-free definable subsets of ℕ. | [Higher.Order.exact_at](ProofSTT/Foundation/Hierarchy/Higher/Order/Exact.lean) |
| Any bound n+1 | [A new definable subset of ℕ at each step](#do-later-ranks-keep-adding-mathematical-content). | [Rank.Numeric.strict](ProofSTT/Foundation/Hierarchy/Rank/Numeric/Strict.lean) |
| All finite ranks together | Two-way translations of truth questions and exactly the parameter-free subsets of ℕ definable in full standard finite-type arithmetic. | [Higher.Reverse.exact_finite_types](ProofSTT/Foundation/Hierarchy/Higher/Comparison.lean) |

The result rank of a proposition is always zero. The distinction in the table concerns ranks **used inside** the expression, including binder domains. “Parameter-free” means there is no externally supplied set carrying the answer.

### From finite-type arithmetic to inclusions

[Higher.Form](ProofSTT/Foundation/Hierarchy/Higher/Language.lean) is a separate, intrinsically typed source language. Start with ℕ and truth values, then form full arrow spaces between any two previous sorts. Terms include variables, numerals, successor, addition, multiplication, falsity, implication, equality, universal quantification, lambda and application. The target grammar remains [Hierarchy.Term](ProofSTT/Foundation/Hierarchy/Syntax.lean).

A natural is a unary list. Truth values used as *arguments* are two distinct data values, `[]` and `:false`. A proposition used as a statement is a subset of `{[]}`. [Coding.full_product](ProofSTT/Foundation/Hierarchy/Higher/Coding.lean) represents all mathematical functions with the prescribed source and target by boxed graphs. For an input at i and output at j, [promotion](ProofSTT/Foundation/Hierarchy/Promotion.lean) embeds both in rank `max(i,j)` by iterated singleton boxing. The graph lives there and its box lives one rank higher. [Application](ProofSTT/Foundation/Hierarchy/Abstraction.lean) takes a fiber and removes the promotion of its result.

[Form.correct](ProofSTT/Foundation/Hierarchy/Higher/Correct.lean) proves that the translation of every open term denotes the singleton of its encoded value under matching assignments. For a closed sentence p, `Form.inclusion` identifies truth with validity of `{[]} ⊆ p.statement`. The two semantic directions do not require a proof stream. If a stream is supplied and accepted, `Form.checked` proves the source sentence.

For example, the [induction certificate](ProofSTT/Foundation/Hierarchy/Higher/Induction.lean) proves

```text
∀ P : ℕ → Prop. P(0) ⇒ (∀ n. P(n) ⇒ P(n+1)) ⇒ ∀ n. P(n)
```

For each graph P the proof constructs the subset of naturals where the result of P is true. The two hypotheses show it is closed under the natural-number layer. Leastness puts all naturals into that subset. The proof generator expands this argument to primitive inclusion steps. No arbitrary predicate, induction axiom or interpretation table appears in the certificate.

```sh
f=.lake/build/bin/foundation
"$f" --example higherInduction --levels | elixir elixir/foundation.exs --levels
"$f" --example leibniz --levels | "$f" --levels
"$f" --example polymorphic --levels | "$f" --levels
```

[Leibniz substitution](ProofSTT/Foundation/Hierarchy/Higher/Examples.lean) quantifies over A and B of type `ℕ → Prop` and every P of type `(ℕ → Prop) → Prop`. The [polymorphic example](ProofSTT/Foundation/Hierarchy/Polymorphism.lean) constructs one graph mapping each boxed A to the identity graph on A, including the empty A. This is different from checking a single runtime closure that works for each instantiation.

### Which deductions compile?

There is a separate **proof translation** for [classical extensional natural deduction](ProofSTT/Foundation/Hierarchy/Higher/Proof/Deduction.lean) over the entire typed term language above. The source includes assumption, implication introduction and elimination, explosion, double-negation elimination, universal introduction and specialization at any sort, equality by reflexivity and substitution, β, η, function and proposition extensionality, and arithmetic. Arithmetic supplies zero, successor separation and injectivity, the four recursion equations of addition and multiplication, numeral expansion and induction on any formula with parameters.

* `Form.typing_checked` supplies typing evidence for each closed term. The underlying [open construction](ProofSTT/Foundation/Hierarchy/Higher/Proof/Typing.lean) looks up both singletonhood and carrier membership in the local context. Addition and multiplication use proofs of [closure by induction](ProofSTT/Foundation/Hierarchy/Higher/Proof/Closure.lean).
* [Substitution](ProofSTT/Foundation/Hierarchy/Higher/Proof/Substitution.lean) commutes with the translation of terms. Substituting a compound proposition for a proposition variable can change the outer statement representation. [Reification](ProofSTT/Foundation/Hierarchy/Higher/Proof/Reify.lean) supplies explicit conversions in both directions. The example `specialize` instantiates `∀ p. p ⇒ p` at the formula `0 ⇒ 0`.
* `Deduction.accepted` proves that every closed source deduction produces a replayable certificate. [Open deductions](ProofSTT/Foundation/Hierarchy/Higher/Proof/ClosureTheorem.lean) can be closed by discharging the assumptions and abstracting the free variables. `sound_open` then recovers the source conclusion under every assignment satisfying the assumptions.
* [The examples](ProofSTT/Foundation/Hierarchy/Higher/Proof/Laws.lean) include `∀ n. n + 0 = n`. Addition recurses on the **first** argument. The step uses the equation `succ n + 0 = succ (n + 0)` and substitutes the induction hypothesis. The [equations](ProofSTT/Foundation/Hierarchy/Higher/Proof/Equations.lean) carry symbolic reduction traces checked against the compiled graphs of structural programs. The ranked checker has no natural-deduction, induction or arithmetic axiom instruction.

```sh
f=.lake/build/bin/foundation
"$f" --example addZero --levels --shared | elixir elixir/foundation.exs --levels
"$f" --example funExt --levels --shared | "$f" --levels
"$f" --example propExt --levels --shared | "$f" --levels
```

This proves a lower bound on what can be deduced. The semantic reverse translation below does not assert that every accepted certificate has a proof in the source natural-deduction system. Nor does semantic truth imply the existence of a proof stream.

### From inclusions to finite-type arithmetic

[Higher.Reverse](ProofSTT/Foundation/Hierarchy/Higher/Upper/Tree.lean) represents runtime values by number codes and higher values by predicates.

```text
Code(0)   = ℕ
Code(i+1) = ℕ → Code(i) → Prop
```

Row zero distinguishes a box from a pair, even for an empty box. Row one records the contents of a box. A pair interleaves its left and right subtrees at rows `2n+2` and `2n+3`. [The validity formula](ProofSTT/Foundation/Hierarchy/Higher/Upper/Symbols.lean) restricts quantification to codes of real finite trees by intersecting the predicates closed under those constructors. The [membership translation](ProofSTT/Foundation/Hierarchy/Higher/Upper/Membership.lean) uses the runtime arithmetic formulas for success and error and handles quantification across ranks. [The composition theorems](ProofSTT/Foundation/Hierarchy/Higher/Comparison.lean) prove agreement of the original and translated questions and characterize definability on numerals.

These bounds concern **full standard semantics**. In particular quantifiers range over all mathematical functions of the specified sorts. They give no proof of completeness or automatic proof search, and no identification with Lean's universes. Verifying a proposed certificate is a separate finite computation.

### Exact comparison at each rank

[Higher.Order.exact_at](ProofSTT/Foundation/Hierarchy/Higher/Order/Exact.lean) refines the comparison. Define the order of numbers and truth as zero, and the order of a function A → B as `max(order(A)+1, order(B))`. In order n+2 arithmetic all quantifiers and intermediate terms have type order at most n+1. Functions are full mathematical maps. At n = 0 the language includes functions of any finite number of curried number arguments and predicates on numbers. [Order.zero_iff](ProofSTT/Foundation/Hierarchy/Higher/Order/Exact.lean) proves that this presentation and the earlier second-order formulas define the same subsets of ℕ.

* [Upper bound](ProofSTT/Foundation/Hierarchy/Higher/Order/Membership.lean) — Code(i) has order i. Predicates over it have order i+1. The checks for valid codes, including the closure condition for pair trees, and the interpretation of every constructor fit this bound. `upper_at` translates closed validity queries.
* [Lower bound](ProofSTT/Foundation/Hierarchy/Higher/Order/Compile.lean) — Keep the representation of a function as a **set** until it is passed as an argument. Quantify over that set directly. A function maps its input key to all the members of the representation of its result. [The condition on candidate sets](ProofSTT/Foundation/Hierarchy/Higher/Order/Functions.lean) checks that the fibers encode genuine values and rebuilding the graph returns the candidate. `compact_correct` proves agreement in open environments. [The syntax bound](ProofSTT/Foundation/Hierarchy/Higher/Order/Bound.lean) charges at most order minus one, with ground types staying at rank zero. `lower_at` translates closed sentences to inclusions.
* [Order.strict](ProofSTT/Foundation/Hierarchy/Higher/Order/Exact.lean) gives an explicit separating subset of ℕ for each adjacent pair of orders. The construction below supplies the witness.

For example, a quantified binary operation ℕ → ℕ → ℕ needs only a set of runtime rows. A functional taking such an operation as input can use the box of the set as a key at rank one. [The tests](tests/Orders.lean) check both rank budgets. [Storing each function as a single value](UNIVERSES.md#the-least-rank-for-a-full-function-space) has a different cost. The proof compiler uses the original boxed representation, so the sharp bound concerns semantic expressibility.

## Do later ranks keep adding mathematical content?

**Yes, at every step, even for subsets of ℕ.** [Rank.Numeric.order_iff](ProofSTT/Foundation/Hierarchy/Rank/Numeric/Strict.lean) proves

```text
(∀ P ⊆ ℕ, Definable(n, P) ⇒ Definable(m, P))  iff  n ≤ m
```

Here a definition of P is one closed expression T of result rank zero, using no binder above n, with `encode(k) ∈ T` exactly when `k ∈ P`. We use unary numerals built from `[]` and pairs. The theorem covers definitions containing literal executable closures, negation, terms that mention higher-rank sets, and all derived operations. No arbitrary set parameters are allowed.

### Step 1. Interpret rank n inside rank n+1

1. [Rank.code](ProofSTT/Foundation/Hierarchy/Rank/Code.lean) quotes any finite expression as one runtime value. The quote retains the rank of each binder and the actual value at a literal.
2. [Rank.key](ProofSTT/Foundation/Hierarchy/Rank/Environment.lean) stores a query in a single value at rank n+1. The key records the result rank, environment, quoted expression and candidate member. Environment entries contain tagged boxes of promoted sets. The level tag distinguishes assignments to a variable of one rank from assignments of another.
3. [Rank.equations](ProofSTT/Foundation/Hierarchy/Rank/Syntax.lean) constrains a proposed table R, a subset of Dₙ₊₁. Its clauses give the meaning of each constructor. At construction time the compiler enumerates all rank pairs through n. The result is a finite expression. Binders inside those clauses still quantify over the appropriate **full** sets of values and types.
4. [Rank.exists_correct and Correct.agrees](ProofSTT/Foundation/Hierarchy/Rank/Equations.lean) give existence of a table and agreement on all legal queries. R need not have a unique answer on malformed inputs. [Rank.interpret_code](ProofSTT/Foundation/Hierarchy/Rank/Correct.lean) existentially quantifies over tables and recovers exactly the desired set.
5. [Rank.Safe.self](ProofSTT/Foundation/Hierarchy/Rank/Scope.lean) checks scope and the n+1 bound of a single test `self(n)`. At a quote of t, it asks whether that quote belongs to t itself. If a level-n expression d defined this same set, substituting the quote of `¬d` would give a contradiction. [Rank.strict](ProofSTT/Foundation/Hierarchy/Rank/Strict.lean) proves the separation on runtime values. The same file gives a truth test for arbitrary closed lower-rank inclusions.

### Step 2. Make the test numerical

A quote might contain an atom, a program or an environment, while the [serialization relation](ProofSTT/Foundation/Hierarchy/Truth/Serialization.lean) only handles finite trees of pairs with `[]` leaves. To rule out *all* lower-rank competitors, the proof first eliminates that mismatch.

* [Embed](ProofSTT/Foundation/Hierarchy/Rank/Numeric/Embed.lean) maps a runtime value to its arithmetic code written as a unary numeral. It maps higher boxes to the exact image of the boxed set and pairs to pairs.
* [Runtime](ProofSTT/Foundation/Hierarchy/Rank/Numeric/Runtime.lean) compiles the formulas for the ordinary arrow and product on numerical codes with two set parameters. It uses the arithmetic descriptions of successful execution and runtime failure.
* [Carrier](ProofSTT/Foundation/Hierarchy/Rank/Numeric/Carrier.lean) defines exactly the valid codes at each rank. Complement is relative to that carrier, and a type quantifier ranges over subsets of the carrier. Including invalid codes could change negation or quantifier results.
* [Translate](ProofSTT/Foundation/Hierarchy/Rank/Numeric/Translate.lean) proves exact image preservation on well-sorted open terms. [Fragment](ProofSTT/Foundation/Hierarchy/Rank/Numeric/Fragment.lean) proves that no rank increases, and [Numbers](ProofSTT/Foundation/Hierarchy/Rank/Numeric/Numbers.lean) converts back to the original unary inputs. Consequently the fragment with no arrows and only the literal `[]` defines exactly the same subsets of ℕ at each rank.
* [Rank.Numeric.diagonal](ProofSTT/Foundation/Hierarchy/Rank/Numeric/Strict.lean) collects the serial numbers of trees that pass `self(n)`. Suppose a level-n type t agreed with this numerical set. Translate t as above. Form d by taking the complement of the preimage of that translation along serialization. The quote of d is itself serializable, say with serial m. Testing m now gives the equivalence of its own membership and nonmembership. This proves `Rank.Numeric.strict`.

These are constructions of finite expressions. The numerical compilation may expand even a small literal into a very large unary representation. It is intended for comparison of expressive power, independently of implementation cost.

## Can an executable verifier accept every true inclusion?

**No, for the closure machine and the specified representation of requests.** A request carries the two quoted endpoints of an inclusion and one runtime value as a proposed proof. A successful return of `:accept` counts as acceptance. [Verification.no_complete_base](ProofSTT/Foundation/Hierarchy/Rank/Programs.lean) shows that any sound closure verifier, including one with a captured environment, misses a true closed inclusion even at rank zero. A proof may be arbitrarily large. Neither termination on bad witnesses nor a bound on proof search is required.

There is a stronger result about [definable verification relations](ProofSTT/Foundation/Hierarchy/Rank/Verification.lean). Let the inputs be closed expressions of result rank zero with binder ranks through n. This includes propositions about higher ranks. A relation R of rank m accepts an input if some witness w makes the triple of endpoint quotes and w a member of R. Then `Verification.exact_rank` says

```text
∃ sound and complete R with binder bound m   iff   n < m
```

For the lower bound form the expression d of values x for which R accepts **no** witness to the request with left endpoint the literal x and right endpoint quoted by x. Building a literal quote just pairs a tag with x. The expression d has the same rank bound as R. With x equal to the quote of d, validity of the request is exactly the absence of an accepting witness. Soundness rules out any witness, so the inclusion is true. At the next rank, `relation` uses the interpretation table for both endpoints and checks semantic inclusion. That mathematical relation may ignore the witness. It quantifies over full powersets.

The result for an executable closure is unconditional given soundness. For the Lean ranked checker, `Verification.unproved` takes the additional hypothesis that R represents accepted proofs on those inputs. The checker itself is a Lean function. Its complete implementation has not been encoded as a closure by this argument.

## What Lean can define beyond the finite ranks

[Rank.missing](ProofSTT/Foundation/Hierarchy/Rank/Limit.lean) is a concrete predicate on ℕ defined in Lean using the semantics of the whole hierarchy. Assign each finite expression t an injective natural number `number(t)`. Include n precisely when there is no closed rank-zero result expression with that number containing the numeral for n. The binders of the candidate may use **any** finite ranks.

At its own number, any candidate definition disagrees with this predicate. `Rank.beyond_ranks` rules out definitions across the entire hierarchy, and `Rank.beyond_finite_types` rules out parameter-free finite-type arithmetic formulas. Thus even an unbounded supply of externally indexed finite ranks still leaves a gap for a translation that must preserve this standard interpretation on natural numbers. The proof uses the host's ability to describe the entire interpretation at once. There is no expression in the finite hierarchy for all the lower-level interpreters. This argument alone does not separate proof systems by consistency strength or exclude alternative encodings with different semantics.

## What changes at the limit

[The limit construction](LIMIT.md) makes rank variables and mixed pairs available together. The one-table interpreter can now cover every finite rank. [Omega.beyond_finite_types](ProofSTT/Foundation/Omega/Strict.lean) exhibits one numerical definition escaping the union of those ranks. It uses a different diagonal from `Rank.missing`. [Ceiling.no_inclusion_test](ProofSTT/Foundation/Omega/Ceiling.lean) gives a new limitation for the limit language itself.

## Beyond the limit

[The well-founded model](INNER.md) interprets the limit language and gives a strict separation on ℕ even from Ω. [UniverseLimits](ProofSTT/Foundation/UniverseLimits.lean) proves that no smaller internal universe with ℕ and full Π could fit inside Ω or a finite rank, even with arbitrary encodings. The larger domain supports these closed universes relative to explicit size assumptions.

[Inside the larger model](HEIGHT.md), each supported increase in the canonical hierarchy strictly enlarges the definable subsets of ℕ. A single expression diagonalizes over all its finite stages when all are supported. Six forms still suffice for open validity and parameter-free numerical definitions. Without any indexed union, the finite and cofinite bound persists throughout the hierarchy.
