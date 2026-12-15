# How much logic can the type algebra express?

This document records the earlier total-contract and finite-graph experiments. The [current foundation](CLOSURES.md) adds an explicit indexed union binder, uses ordinary arrows over executable closures and derives a totality test. It retains these experiments and proves translations for them.

**The answer depends on what an arrow means.** The experiments in [ProofSTT/Algebra](ProofSTT/Algebra) separate three questions.

* Can types express logic without a primitive for arbitrary mathematical predicates? **Yes**, under the total-contract interpretation. The syntax has eleven constructors, with one binder ranging over subsets of a fixed value domain. Propositions, value binders, equality, comprehension and least fixed points all expand into that syntax.
* Do the same constructions work for the finite relations in Duboc's static model? **There is a specific obstruction.** Even adding full type quantification and two forms of recursion, no two open types can test nonemptiness of their parameter by a single successful inclusion. There is also a [closed-input separation](#a-closed-interpreter-and-a-separation-theorem) for explicitly specified compiler classes. Giving one point the behavior of the identity on the entire domain suffices to express full second-order arithmetic. That point is an infinite observation.
* Does expressing a statement mean the checker can prove it? **No.** There is a concrete true inclusion for which every certificate is rejected. Conversely, we prove that every derivation in a classical second-order arithmetic calculus with induction and full comprehension compiles to an accepted script. Open sequents are closed automatically.

These are results about the models defined here. They leave the proof-theoretic comparison with Lean open.

## Reproduce the results

Use the pinned Lean toolchain and a recent Elixir with the built-in `JSON` module. The Elixir scripts use no dependencies from Hex. From the project root, run

```sh
lake build
bash tests/run.sh
lake env leanchecker -v --fresh ProofSTT
lake env leanchecker -v Main
lake env leanchecker -v AlgebraMain
```

Generate and verify a proof entirely in Elixir, without building the Lean project or calling Lean.

```sh
elixir elixir/example.exs | elixir elixir/check.exs
elixir elixir/map.exs | elixir elixir/check.exs
elixir elixir/witness.exs | elixir elixir/check.exs
```

The same JSON travels in either direction.

```sh
checker=.lake/build/bin/algebra
"$checker" --list
"$checker" --example comprehension | elixir elixir/check.exs
elixir elixir/example.exs | "$checker"
"$checker" --example cantor | "$checker"
"$checker" --example addZero | elixir elixir/check.exs
"$checker" --example reversal | elixir elixir/check.exs
```

The [Elixir guide](elixir/README.md) shows how to build formulas, supply explicit instructions, ask for a proof, infer a contract from quoted syntax or check an overloaded function.

One small example proves that a literal atom is disjoint from the empty list.

```sh
echo '{"lhs":{"atom":{"name":"ok"}},"rhs":{"neg":{"a":"nil"}},"proof":["apart"]}' | elixir elixir/check.exs
```

Both single-request commands exit with 0 for acceptance, 1 for a failed proof and 2 for invalid input. The Lean-built `--batch` command reads one JSON value per nonempty line and reports one outcome per line. A failed proof leaves the truth of the claim open.

## The language

[Syntax.lean](ProofSTT/Algebra/Syntax.lean) fixes the object language. A binder uses de Bruijn indices with the most recent binding at zero.

```text
T ::= ⊥ | nil | atom(s) | lam(body) | Xᵢ
    | T ∪ T | T ∩ T | ¬T | T × T | T → T | ∀X. T
```

The first three value literals denote singletons. A lambda literal names a closure with an empty environment and a finite [program body](ProofSTT/Machine.lean). Lambda bodies have their own variable indices. The type checker tests closure of the type variables in the conclusion. Naming a closure does not certify its execution.

A type denotes a set of values. The one domain contains atoms, the empty list, pairs, closures and list recursors. Complement is relative to that whole domain. Subtyping means inclusion. The type `∀X. T` is the intersection of the interpretations of T over **all subsets** X of the domain. Existential quantification is its Boolean dual.

There are two different roles for predicates here. Lean functions into `Prop` describe the semantics, including subsets for which the grammar has no name. A submitted type or proof can only contain finite syntax. There is no constructor to import a Lean predicate, a proof of the desired conclusion or executable Elixir code. [Limits.missing_set](ProofSTT/Algebra/Limits.lean) proves that each fixed assignment misses some semantic set, even if every finite expression may be tried. Restricting the quantifier to named types would change the experiment.

### How an inclusion becomes a proposition

For a total input/output contract, a value f belongs to A → B exactly when every input x in A has a terminating call with a result in B. For an empty domain this holds vacuously at every value. No result can belong to ⊥. Consequently

```text
[A ⊆ B]  =  (A ∩ ¬B) → ⊥
```

is the whole domain if A is included in B and empty otherwise. This is a type expression. Evaluating an arbitrary inclusion is never a step of the checker. The rules `reflect` and `read` change the form of a proof obligation while retaining the obligation to prove it.

[Derived.lean](ProofSTT/Algebra/Derived.lean) verifies the following expansions. The brackets above denote the displayed abbreviation. Implication denotes pointwise Boolean implication. When its operands are uniform sets it has the usual classical truth table.

| Concept | Expansion or meaning |
| --- | --- |
| Truth, falsity | ⊤ = ¬⊥ and ⊥ |
| Proposition test | [P ⊆ ⊥] ∪ [⊤ ⊆ P] |
| Implication, conjunction, disjunction | ¬P ∪ Q, P ∩ Q, P ∪ Q |
| Type equality | [A ⊆ B] ∩ [B ⊆ A] |
| Singleton test | A is nonempty and every type either contains A or is disjoint from A |
| Value variable x in A | A type variable X restricted to singletons included in A |
| Value equality | Equality of the two singletons. The diagonal is also definable by agreement under every type test using only Boolean operations, products and quantification |
| Family F at x | The set of y such that {x} × {y} ⊆ F |
| Dependent product Π x ∈ A, B(x) | Intersection of the contracts {x} → B(x) for all x in A |
| Dependent sum Σ x ∈ A, B(x) | Union of the products {x} × B(x) for all x in A |
| Comprehension | Union over singleton X of X ∩ P(X) |
| Least pre-fixed point μX. F(X) | ∀X. ([F(X) ⊆ X] ⇒ X) |

The singleton characterization uses separation by the full powerset. If a nonempty A contains x, apply the test with {x}. The disjoint case is impossible, so A is included in {x}. Using a singleton in this mathematical argument does not require the user to be able to name x.

Leastness follows directly by instantiation. [Recursive.lean](ProofSTT/Algebra/Recursive.lean) checks variance, including the polarity reversals at complement and the domain of an arrow. Monotonicity then gives both directions of the recursive equation. For F(X) = ¬X that equation has no solution. The kernel refuses to fold and unfold such bodies. [Script.induction_proves](ProofSTT/Algebra/Proofs.lean) uses the intersection of the recursive type and the invariant to generate induction scripts. Induction has no primitive instruction.

The original runtime model restricts arrows to callable values even on empty input. [Guarded.translate_iff](ProofSTT/Algebra/Guarded.lean) translates **whole inclusions** to that model, naming intermediate sets and checking their defining equations at the identity closure. [Boundary.lean](ProofSTT/Algebra/Boundary.lean) explains why simply replacing the arrow in the displayed formula would fail at data leaves.

## The finite-graph experiment

The reference is the [static domain and arrow semantics in chapter 3](thesis-duboc/chapters/03_typingbg.tex) of Duboc's thesis. The experiment models the unary fragment with constants, products, nested finite graphs, a universal input marker and an error output marker. Lists present finite relations. The arrow test ignores order and repetition. Set variables can distinguish presentations. The static language adds full quantification and explicit recursive binders to study their effect.

For a finite observation v, form its finite support by recursively collecting v, pair components and graph endpoints. [Static.locality](ProofSTT/Algebra/Static/Locality.lean) proves that the answer at v depends only on the free variables' membership bits on this support. The same support works for all expressions. For a least pre-fixed point, extend a locally closed candidate set with every point outside the support. Closure of the support makes that a global pre-fixed point. For contractive recursion, [Static.guarded_unique](ProofSTT/Algebra/Static/Recursion.lean) derives uniqueness by induction on observation rank. This allows negative occurrences beneath a product or arrow.

Here is the obstruction proved by `Static.no_nonempty`. Suppose a(X) ⊆ b(X) succeeded precisely when X was nonempty. Test the inclusion at the empty parameter and any observation v. Choose w outside the support of v. The parameter {w} is nonempty, and v sees exactly the same membership bits for {w} and ∅. Hence the inclusion holds at v under ∅. Since v was arbitrary, it holds everywhere under ∅, a contradiction.

This result concerns a **single inclusion with an open set parameter**. It allows arbitrary fixed additional parameters. The separate closed-input argument below uses a stronger hypothesis about a proposed compiler. [Membership.lean](ProofSTT/Algebra/Static/Membership.lean) implements a complete membership test by enumerating the subsets of the support. [Enumeration.lean](ProofSTT/Algebra/Static/Enumeration.lean) gives a computable enumeration of values and proves

```text
a ⊆ b    iff    for every natural n, refutes(a, b, n) = false
```

with free variables initialized to ∅. This supplies finite counterexamples to failed inclusions. The enumeration is a mathematical bound and can be very expensive.

### Computation inside the finite model

The obstruction to nonemptiness leaves considerable power. [Tape.reduction](ProofSTT/Algebra/Rewriting/Tape.lean) translates a one-tape machine, a starting configuration and a target state into either of **two closed types**. For either type T,

```text
the machine reaches the target    iff    some finite value passes T.member
the machine never reaches it     iff    T ⊆ ⊥
```

These theorems quantify over every finite transition table and every finite starting configuration. There is no bound on run length. An empty table and a target equal to the initial state give a zero-step acceptance. Each transition can move left, move right or stay, with a blank read beyond either represented half of the tape.

The translation uses [root rewrite rules](ProofSTT/Algebra/Rewriting/System.lean) on trees. The two sides of a rule share variables. A [repeated pattern variable](ProofSTT/Algebra/Rewriting/Pattern.lean) requires all its occurrences to agree on every set test. The full powerset separates distinct values, so this enforces equality even at distant positions.

* [The list version](ProofSTT/Algebra/Rewriting/History.lean) uses no arrows. Each record gives the current and next states. One shared variable links the end of one step to the beginning of the next. The list is a positive recursive type. [The same type](ProofSTT/Algebra/Rewriting/Fragment.lean) can use either least or guarded recursion.
* [The graph version](ProofSTT/Algebra/Rewriting/Cuts.lean) uses no recursive binders. A graph stores states and transition pairs as inputs. An initial arrow test excludes universal input markers. For every set X, require a sampled start outside X, a sampled step from X to its complement, or a sampled goal inside X. A Boolean combination of products describes these alternatives. A negated arrow into ⊥ tests whether some sampled input satisfies one of them. Any run supplies a finite sample meeting every such cut. Conversely take X to be all reachable states. Only the goal alternative can hold.

The [tests](tests/Static.lean) run the finite membership algorithm on both formats, including a history with individually legal but disconnected steps. The algorithm removes duplicate subvalues before enumerating their membership bits. The number of subsets can still grow exponentially.

### A closed interpreter and a separation theorem

[Internal.relation](ProofSTT/Algebra/Static/Internal.lean) is **one fixed, closed type** in the total-contract algebra. Applied to a pair of finite-model type codes, membership means exactly that the first static type is included in the second, with any free variables initialized to ∅. This is a semantic interpretation. The kernel does not have a new instruction deciding it.

The [value codes](ProofSTT/Algebra/Static/Coding.lean) permit an internal description of the least set W closed under taking the subvalues of the point being tested. Every subset of this finite W can be named by a row of a single [binary relation](ProofSTT/Algebra/Static/Tables.lean). A stack of row names represents an environment. One table of triples of environment, type code and value can therefore record the truth of every subexpression under every relevant assignment. The [evaluation equations](ProofSTT/Algebra/Static/Interpreter.lean) always have a solution, and every solution is correct on the codes. [Ranks](ProofSTT/Algebra/Static/Rank.lean) give the specified number of approximations even when a recursive body fails the guard check.

This interpreter gives a stronger obstruction for **closed** statements. Suppose a closed relation compiled any pair of closed algebraic types into a unique pair of static types with the same inclusion answer. Composing with the interpreter would yield a closed truth test for pairs of original syntax trees. [Quotation](ProofSTT/Algebra/Static/Quotation.lean) builds the code of the type naming a syntax tree. This lets us form the type B of trees x on which the test denies that the singleton naming x is below the type coded by x. At the code of B, that answer contradicts its own specification.

[Gap.witness and Gap.no_reduction](ProofSTT/Algebra/Static/Gap.lean) construct the disagreeing input and rule out any such compiler whose graph is expressible by a closed type. Two concrete corollaries cover every closure of the value machine and every [finite tree rewrite program](ProofSTT/Algebra/Rewriting/Compiler.lean) with the stated input and output conventions. [Rewriting.no_logical_compiler](ProofSTT/Algebra/Rewriting/Separation.lean) still holds when that program only needs to handle lambda-free inputs whose arrows have empty codomain. The code formats and compiler classes matter. No claim is made about arbitrary mathematical maps, or about compilers that only need to preserve positive proofs.

### What changes with one identity

Keep the arrows at every finite graph and every ordinary data value. At a single distinguished point require that **all** identity samples pass. [Observer.all_samples](ProofSTT/Algebra/Static/Observer.lean) proves the equivalence to testing every finite collection of edges (x,x) there. This point sees A → B precisely when A ⊆ B. The law for subtyping one arrow by another remains contravariance in the domain and covariance in the codomain.

[Observer.arithmetic_iff](ProofSTT/Algebra/Static/Translation.lean) proves that this one change suffices for full standard second-order arithmetic. [Observer.lower_iff](ProofSTT/Algebra/Static/Translation.lean) transports any closed inclusion of the runtime algebra to one in this model. The translation emits closed syntax without recursive binders, named atoms or a literal for the new point. A [pair-preserving bijection](ProofSTT/Algebra/Static/Carrier.lean) is used only in its correctness proof. It can ignore the identities of the remaining leaves because the arithmetic embedding tests only nil and pair structure.

[Observer.conservative](ProofSTT/Algebra/Static/Conservative.lean) pinpoints which existing judgments survive. For **every** pair of closed types formed with ⊥, nil, atom literals, Boolean operations, products and arrows, the two models agree on subtyping. At each depth pick one counterexample for each failed arrow test among the finitely many relevant tests. Together their identity edges form a finite graph that passes exactly the tests the new point passes. The proof transports counterexamples to inclusions in both directions, including at nested arrows. Individual values can still change membership.

[Observer.separate](ProofSTT/Algebra/Static/Separation.lean) shows why the quantifier restriction matters. The following type I is empty in the finite model and singles out the new point in the extended model.

```text
I = (∀X. X → X) ∩ (∀X. ¬X ∪ ¬(X → ⊥))
```

The first conjunct with X = ∅ rules out universal input markers. With X the singleton of the graph itself, the second conjunct then demands an edge whose input is that graph. This is impossible for a finite observation, whose endpoints all have smaller rank. The new point sees itself. [Observer.translate](ProofSTT/Algebra/Static/Separation.lean) uses I as the left side of the translated inclusion, so the extension needs no new literal.

There is a cost for recursive types. The equation X = I ∩ (X → ⊥) passes the original syntactic guard check and has the unique solution ∅ in the finite model. At the new point it demands membership exactly when X is empty, with no possible members elsewhere. [Observer.guarded_failure](ProofSTT/Algebra/Static/Separation.lean) proves that no solution exists there. One cannot reuse the original rule for negative recursion through arrows.

[Tape.positive](ProofSTT/Algebra/Rewriting/Observer.lean) makes the change of meaning concrete. Take exactly the graph query T above. In the finite model T ⊆ ⊥ means that the machine never reaches its target. In the extended model I ⊆ T means that it does. No literal naming an atom, a program or the observer occurs in either query.

An ordinary finite graph cannot serve as this one point. In particular the empty graph satisfies every arrow. The result gives a sufficient extension. No uniqueness or minimality among all possible extensions is claimed. It says nothing about a particular Elixir compiler optimization.

## Expressiveness and its limits

[Arithmetic.lean](ProofSTT/Algebra/Arithmetic.lean) defines source syntax for zero, successor, addition, multiplication, equality, membership, falsity, implication, number quantifiers and set quantifiers. A number is represented by a finite unary list. Arithmetic operations are compiled graphs of [structurally recursive programs](ProofSTT/Algebra/Programs.lean). Sets of numbers are represented by their answers on the number codes. Every subset of ℕ has such a semantic representative.

[Upper.lean](ProofSTT/Algebra/Upper.lean) proves truth-preserving translations in **both directions** between closed semantic inclusion and the standard model of second-order arithmetic. The reverse translation uses explicit [codes](ProofSTT/Algebra/Upper/Coding.lean) for Unicode strings, syntax, environments and values. It defines [well-formed codes](ProofSTT/Algebra/Upper/Grammar.lean) and [successful execution](ProofSTT/Algebra/Upper/Rules.lean) by closing tagged relations under finite sets of rules. Type quantifiers turn into set quantifiers. A set of codes can be arbitrary away from the valid value codes. The round-trip theorems cover both interpretations of total arrows.

[Arithmetic.eliminate](ProofSTT/Algebra/Pure.lean) strengthens the result. Every closed inclusion can be expressed using only ⊥, nil, variables, Boolean operations, products, quantification and arrows **with empty codomain**. Even the program operations used in arithmetic are encoded as types. These effective translations can enlarge terms substantially. They compare semantic truth, with full set quantifiers and classical reasoning. They do not compare recursively axiomatized theories, establish equiconsistency with Lean or extract a proof from a true statement.

[Universe.lean](ProofSTT/Algebra/Universe.lean) constructs stages of type descriptions as values. A stage can describe singletons, negation, union, products, arrows, the preceding stage and lifts of its codes. Decoding and lifting have proved equations. Stages are strict. They do not enumerate all the subsets over which `all` quantifies.

Two separate diagonal arguments constrain extensions.

* [Cantor.cantor](ProofSTT/Algebra/Cantor.lean) is obtained from a checked inclusion certificate. Any relation on pairs misses a subset among its rows. [Limits.no_self_universe](ProofSTT/Algebra/Limits.lean) shows that each closed decoder even misses a particular **definable** type, its complemented diagonal.
* [Limits.no_complete_relation](ProofSTT/Algebra/Incompleteness.lean) rules out any closed algebraic relation on codes and proof witnesses recognizing exactly the true diagonal inclusions with the specified quotation. `no_complete_program` specializes this to programs in the value machine. The result is tied to the stated representation of inputs and answers.

## Proof construction and verification

[Kernel.lean](ProofSTT/Algebra/Kernel.lean) checks a pair of closed types and a finite prefix list of instructions. A goal consists of an inclusion and a list of inclusion hypotheses. The kernel constructs every premise itself, shifts the context at binders, rejects unsafe recursive unfolding, and requires the entire list to finish with no unsolved goals. An independently proved schema must be replayed under the empty context before substitution. [Substitution.lean](ProofSTT/Algebra/Substitution.lean) proves the required equations for capture avoidance.

[Reduction.lean](ProofSTT/Algebra/Reduction.lean) implements a conservative Boolean normalization, disjointness of value constructors and positive evidence for terminating ground computations. [Tableau.lean](ProofSTT/Algebra/Tableau.lean) checks propositional refutations with a shared budget across branches. A failed computation or exhausted search supplies no negative evidence.

[Logic.lean](ProofSTT/Algebra/Logic.lean) has a separate natural-deduction syntax with inclusion as its only atomic formula. It supports classical reasoning, universal and existential introduction and elimination, substitution of equals, induction and comprehension. `Proof.accepted` proves replay for the compiled stream of **every** closed source derivation. `Proof.sound` obtains validity of open derivations through those streams. [Comprehension.lean](ProofSTT/Algebra/Comprehension.lean) generates a proof for every syntactically uniform formula, including every compiled formula of second-order arithmetic. Both implications of membership in the constructed set are proved using the ordinary inclusion rules.

[Terms.lean](ProofSTT/Algebra/Terms.lean) and [Translation.lean](ProofSTT/Algebra/Translation.lean) separately define a language of dependent specifications and terms with open contexts. `Source.typing_iff` proves preservation and reflection of its semantic typing judgment. The judgment requires a result. The application of the empty list to itself cannot be verified even at ⊤. This translation and the proof compiler for natural deduction cover different source languages.

The concrete incompleteness theorem [Limits.incomplete](ProofSTT/Algebra/Incompleteness.lean) is independent of the diagonal representation assumptions. Write δ for the closure `fun x => x x`. The inclusion {δ} ⊆ ¬({δ} → ⊤) is true because δ applied to itself loops. Every current rule also preserves truth in a countermodel that assigns the result [] to the call δ δ and propagates it to enclosing computations. The countermodel preserves every successful call, determinism and all the forward execution rules needed by the program checker. The displayed inclusion fails there. **No instruction list of any length proves it.** A stronger system could add rules to establish particular divergence facts.

### Dependent programs with explicit evidence

[Dependent.Typing](ProofSTT/Algebra/Dependent/Proof.lean) is a source calculus for actual programs. Its contexts mix type and value assumptions. Its families are type expressions, which may refer to a value through the singleton naming it. Each term t has an expression Out(t) for its possible results. Typing t at A compiles to an inclusion

```text
⊤ ⊆ Single(Out(t)) ∩ [Out(t) ⊆ A].
```

The singleton requirement rules out proving a program correct because it has no results. A type binder extends only the type environment. A value binder supplies a singleton there and a corresponding runtime argument. [Assignment](ProofSTT/Algebra/Dependent/Soundness.lean) relates the two environments. The compiler discharges the whole context and generalizes any remaining type parameters.

* The 23 source rules include dependent function and pair introduction, elimination, polymorphic generalization and specialization, identity, transport and J. Subsumption takes an explicit inclusion derivation. Pairs use two-element lists so that both projections run using the existing list recursor.
* There are four [replay implications](ProofSTT/Algebra/Dependent/Facts.lean) for closure capture, evaluating a body, invocation and unpacking. The instruction `fact` checks the exact expanded conclusion and generates the premise. Their soundness is proved for every compatible behavior, including the incompleteness countermodel. Implications for equality and dependent elimination are [derived proof generators](ProofSTT/Algebra/Dependent/Elimination.lean).
* `Typing.accepted` covers every source derivation. `Typing.exact_result` extracts termination, the identity of the result and its membership in the specified type from the accepted inclusion at each satisfying assignment. `Typing.preserves` covers any evaluation of the same term, and `Typing.consistent` rules out a closed term typed at ⊥.
* [The examples](ProofSTT/Algebra/Dependent/Examples.lean) include an executable witness paired with reflexivity, application and projection for a family supplied as an arbitrary relation, β with a captured variable, an eliminator that reconstructs its input and a J motive using both endpoint and proof. [The Elixir term builder](elixir/lib/proof_stt/term.ex) can generate certificates for all these rules without Lean.

Identity is extensional equality of sets, represented by the singleton [] when the sets agree and ∅ otherwise. For two value names this means ordinary equality of their values. All its proofs erase to the same value. β and pair η here produce explicit equality proofs. There is no general dependent conversion procedure, intensional identity or open-ended hierarchy of Lean universes. This is a translation for a specific dependent calculus.

### Proofs in second-order arithmetic

The grammar used for the semantic comparison also has an independent [proof language](ProofSTT/Algebra/Arithmetic/Proof.lean). It has implication and falsity, classical deduction, quantifiers over numbers and sets, equality substitution for numbers, six Peano axioms, set induction and the full comprehension schema. Number quantifiers specialize to arbitrary arithmetic terms. Set quantifiers specialize to set variables. Comprehension supplies a set for any definable predicate, including predicates with parameters and internal set quantifiers.

* [Binding](ProofSTT/Algebra/Arithmetic/Binding.lean) verifies substitution equations between the two source namespaces and the one target binder.
* [The Peano proofs](ProofSTT/Algebra/Peano.lean) establish the separation of zero, injectivity of successor and the four recursion equations for addition and multiplication. [Closure](ProofSTT/Algebra/Arithmetic/Closure.lean) proves that the operations produce numbers. [The term compiler](ProofSTT/Algebra/Arithmetic/Environment.lean) supplies the required membership and singleton proofs when a quantified variable is replaced by a compound expression.
* [Proof.close_accepted and Proof.valid](ProofSTT/Algebra/Arithmetic/Open.lean) cover **every derivation**, including open ones. They discharge the assumptions, bind every free parameter and derive truth under arbitrary satisfying assignments from acceptance. `Proof.consistent` rules out a proof of falsity in this source system.
* [The addZero example](ProofSTT/Algebra/Arithmetic/Examples.lean) uses comprehension to choose the set of numbers n satisfying n + 0 = n, proves closure under successor and instantiates second-order induction. The recursion equations alone simplify addition on the left argument. The `product` and `comprehend` examples exercise substitution of a product and parameterized impredicative comprehension.

These proofs are a lower bound on deductive strength. The reverse translation in Upper concerns **truth**, so it provides no proof-theoretic upper bound or completeness theorem.

### Programs and induction

The [contract rule](ProofSTT/Algebra/Functions.lean) checks a literal program by erasing its annotation and reconstructing its contract and inclusion obligations. In particular it verifies calls of higher-order arguments, exact branch choices and a fold with a decreasing list argument. [Contracts.map_total](ProofSTT/Algebra/Contracts.lean) extracts the result for all input and output types from a checked certificate. The [Elixir elaborator](elixir/lib/proof_stt/infer.ex) can infer this contract from a quoted anonymous function. Its output concerns the translated machine term. The translation from Elixir itself is unverified.

[Symbolic reduction](ProofSTT/Algebra/Symbolic.lean) is a separate rule for the types of pairs representing first-order recursive programs. It compares two finite reductions and generates singleton premises for each variable. A stuck lookup stays symbolic. Product cancellation likewise requires a nonempty other factor. [List induction](ProofSTT/Algebra/ListInduction.lean) is derived for any closed element type and any syntactically uniform formula with one free element position. The generator uses comprehension to turn the formula into an invariant. [Reversal](ProofSTT/Algebra/Reversal.lean) uses the generator twice. The first induction proves a law about appending a final element. The second proves that two reversals restore the input.

### Indexed blocks and general recursive equations

[Indexed blocks](ProofSTT/Algebra/Indexed/Block.lean) encode a family name, constructor, index and payload in one positive recursive type. The construction provides simultaneous induction. The [alternating families](ProofSTT/Algebra/Indexed/Alternating.lean) example relates even and odd derivations at every natural index. [Dispatch](ProofSTT/Algebra/Indexed/Match.lean) checks coverage by family and constructor keys and verifies structurally decreasing branches.

For the [first-order plan language](ProofSTT/Algebra/Recursion/Program.lean), recursion can follow proper child paths or jump to a computed argument. Its [least domain](ProofSTT/Algebra/Recursion/Termination.lean) describes exactly finite evaluation. Its [graph](ProofSTT/Algebra/Recursion/Graph.lean) also captures the result of a partial program where it terminates. The [structural generator](ProofSTT/Algebra/Recursion/Structural.lean) supplies termination certificates for strict descent. [Transfer](ProofSTT/Algebra/Recursion/Transfer.lean) proves termination for a transformed accumulator by explicit induction. These first-order plans use a separate evaluator from the closure machine.

```sh
elixir elixir/count.exs | elixir elixir/check.exs
elixir elixir/count.exs --equation | elixir elixir/check.exs
.lake/build/bin/algebra --example transfer | .lake/build/bin/foundation --legacy
```

### Shared certificates

A plain certificate has `lhs`, `rhs` and `proof` fields. [A bundle](ProofSTT/Algebra/Sharing.lean) has a `nodes` array and a `root` certificate. Each array entry has one type constructor. A variable at the root of an array entry names the ordinary de Bruijn variable. Each type-valued child and each type field of the root certificate instead contains a variable tag giving a zero-based table index. A child can only refer to an earlier node. This excludes cycles. Each checker resolves the references before replay. `Bundle.sound` relates acceptance to the inclusion of the expanded certificate.

Use `algebra --shared NAME` to request sharing for any example. Larger examples use it automatically. For reversal the current proof has 1,724 instructions, 1,217 distinct type nodes and over 13 million occurrences of type nodes in instruction arguments before sharing. The bundle occupies about 121 KB. Expansion and replay can still take resources proportional to the expanded size.

## Mathematical checks

Every row below has a closed algebraic statement. The evidence column distinguishes portable proof streams from Lean proofs of the interpretation of a statement. The latter demonstrate expressibility and correctness of a translation, and require Lean to verify those particular proofs.

| Example | What was verified | Evidence |
| --- | --- | --- |
| [List reversal](ProofSTT/Algebra/Data.lean) | Two reversals give the original finite list of arbitrary values | Portable, [`reversal`](ProofSTT/Algebra/Reversal.lean), and Lean, `Program.reversal` |
| [Merge sort](ProofSTT/Algebra/Math/MergeSort.lean) | On finite lists of naturals a result exists, is ordered and preserves every multiplicity. The [algorithm](ProofSTT/Algebra/Math/Sorting.lean) agrees with Lean's merge sort | Lean, `Sorting.correctness` |
| [Euclid](ProofSTT/Algebra/Math/Gcd.lean) | Totality and the greatest common divisor specification on all pairs of naturals | Lean, `Euclid.correctness` |
| [Integers](ProofSTT/Algebra/Math/Numbers.lean) | Differences of naturals, arithmetic and order, additive cancellation | Lean, `Z.cancel_valid` |
| [Rationals](ProofSTT/Algebra/Math/Numbers.lean) | Integer numerators and positive denominators, arithmetic and order, distributivity | Lean, `Q.distribute_valid` |
| [Groups, rings and fields](ProofSTT/Algebra/Math/Structures.lean) | Carriers and operation graphs on naturals, cancellation, multiplication by zero, no zero divisors in fields and a two-element field witness | Lean, `Structures` |
| [Finite maps](ProofSTT/Algebra/Math/Maps.lean) | Association lists with natural keys and value payloads, reading an updated key and a distinct key | Lean, `Maps.read_after_write` and `Maps.read_other` |
| [Typed lambda calculus](ProofSTT/Algebra/Math/LambdaGraph.lean) | Six encoded judgments for unit and function types, including substitution and call-by-value reduction | Lean, `Lambda.type_iff` and `Lambda.reduces_iff` in [Safety](ProofSTT/Algebra/Math/Safety.lean) |
| [Progress and preservation](ProofSTT/Algebra/Math/Safety.lean) | Every well-typed closed term is a value or can step. Every step preserves its type | Lean, `Lambda.safety` |
| [Cantor](ProofSTT/Algebra/Cantor.lean) | No family indexed by values enumerates every subset | Portable, `cantor` |
| [Real numbers](ProofSTT/Algebra/Math/Cuts.lean) | Dedekind cuts, rational embedding, linearity and least upper bounds of bounded sequences. Real field operations are outside this example | Lean, `Cuts.complete` |
| [Basic category theory](ProofSTT/Algebra/Math/Category.lean) | Coded objects, arrows and composition, uniqueness of inverses and discrete models | Lean, `Category.inverse_valid` |

Additional portable examples include arithmetic induction, parity, a generated tree induction, type transport, an indexed pair and specialization of a dependent contract. The labels in `algebra --list` identify proofs that can actually be replayed.

## What to trust

The checked statement of [Certificate.sound](ProofSTT/Algebra/Kernel.lean) concerns a decoded certificate. Lean verifies the metatheory. [AlgebraMain.lean](AlgebraMain.lean) adds JSON and I/O. [The Elixir verifier](elixir/lib/proof_stt/checker.ex) implements the same steps by hand. It has no Lean dependency. Neither the codecs, the runtimes nor the correspondence of implementations are covered by the soundness theorem.

[The differential tests](tests/algebra.sh) compare the two checkers on valid proofs, negative examples, malformed requests and edits to valid streams. [The kernel regressions](tests/Algebra.lean) also verify concrete proof streams by reduction inside Lean. [The axiom audit](tests/Audit.lean) allows only propositional extensionality, classical choice and quotient soundness. These are local research tools. They impose no general input size or memory limits.

The remaining engineering work includes a proved connection to a subset of real Elixir execution, converting the remaining mathematical examples to proof streams, proof search for larger goals and a systematic evaluation of replay cost. None of the results require trusting changes to the supplied `descr/` reference implementation.
