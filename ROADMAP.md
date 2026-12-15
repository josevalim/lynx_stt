# Foundations roadmap

The [current foundation](CLOSURES.md) is in [ProofSTT/Foundation](ProofSTT/Foundation). It preserves the previous models and their checkers. Only the current calculus uses an explicit value binder and the partial-correctness arrow as its starting point.

## Closures, indexed union and stratification

| Stage | Result | Example or theorem |
| --- | --- | --- |
| 1. Execution | [Separate success, runtime error and unbounded evaluation](ProofSTT/Foundation/Execution.lean), with [infinite demand paths](ProofSTT/Foundation/Demand.lean). | `Execution.infinite_path`, `return`, `error`, `loop` |
| 2. Binders | [Finite syntax](ProofSTT/Foundation/Syntax.lean), substitution and [verified introduction and elimination](ProofSTT/Foundation/Binders.lean) for value and type binders. | `T.eval_inst`, `witness` |
| 3. Logic | [Truth conditions independent of arrows](ProofSTT/Foundation/Logic.lean) and [proof generators](ProofSTT/Foundation/LogicalProof.lean). | `inclusionTrans`, `excludedMiddle`, `transport` |
| 4. Arrows | [Derived total, strong and success typing](ProofSTT/Foundation/Functions.lean) and [portable derivations](ProofSTT/Foundation/ContractProof.lean). | `totalLaw`, `successStrong`, `onlyNil`, `behavior` |
| 5. Dependency | [Π, Σ and refinements](ProofSTT/Foundation/Dependent.lean), a [proof transfer](ProofSTT/Foundation/Transfer.lean) for every earlier typed term, and native proofs. | `map`, `copy`, `sigma`, `piLaw`, `Legacy.preserves` |
| 6. Recursion | [Least fixed points and induction](ProofSTT/Foundation/FixedProof.lean), [self-application with a termination proof](ProofSTT/Foundation/Thunks.lean) and [partial correctness](ProofSTT/Foundation/Safety.lean). | `identityIn`, `induction`, `thunks`, `growing`, `Regression.beyond_omega` |
| 7. Checkers | [Lean replay](ProofSTT/Foundation/Kernel.lean), [Elixir replay](elixir/lib/proof_stt/foundation/checker.ex) and [two-way tests](tests/foundation.sh) for base, imported and stratified proofs. | `bash tests/run.sh` |
| 8. Comparisons | [Finite-graph transfer](ProofSTT/Foundation/Static.lean), [counterexamples](ProofSTT/Foundation/StaticGap.lean), [exact simple-arrow criteria](ProofSTT/Foundation/Recognizable.lean), [earlier calculus](ProofSTT/Foundation/Legacy.lean) and [second-order arithmetic](ProofSTT/Foundation/Arithmetic.lean). | `Static.transfer`, `Observation.graph_iff`, `Upper.eliminate`, `separation` |
| 9. Stratification | [Type-to-value lifting](ProofSTT/Foundation/Hierarchy/Lifting.lean), all mathematical sections, [families of reals](ProofSTT/Foundation/Hierarchy/Completeness.lean), [type constructors](ProofSTT/Foundation/Hierarchy/Universes.lean) and [strict rank separation](ProofSTT/Foundation/Hierarchy/Rank/Numeric/Strict.lean). | `--levels` with `cantor`, `induction`, `graph`. Lean theorems `Reals.complete` and `Rank.Numeric.strict`. |

### Further results from the nine stages

* [Contextual equivalence](BEHAVIOR.md) coincides with equality of singleton arrows to ⊥. A greatest fixed point gives an equivalent comparison and a coinduction proof for closures that return themselves.

* [Finite-relation transfer](EXPRESSIVENESS.md#which-finite-graph-inclusions-transfer) covers recursive data and closed arrows. With quantified data, a sharp criterion depends on the number of edges allowed by all arrow tests. `descent` gives a positive recursive counterexample.
* [The reverse comparison](GRAPHS.md) characterizes agreement on Boolean inclusions between arrows. It gives a set-theoretic criterion when each input can be recognized by a closure on the union of the domains.
* [The role of indexed union](EXPRESSIVENESS.md#how-much-of-indexed-union-is-essential) is now characterized by a uniform nonemptiness test. The `--constant-body` proof conversion demonstrates sufficiency and the [locality theorem](ProofSTT/Foundation/Locality.lean) proves a limitation without it.
* [The exact criteria for eliminating indexed unions](VISIBILITY.md) distinguish translation on a set of result points, totality on domain parameters and compilation on closed syntax. Use `--plain-total` to construct a checked equality from evidence for the applicable domain case.
* [Mathematical Π across ranks](ProofSTT/Foundation/Hierarchy/Mixed.lean) and [proofs of polymorphic abstraction](ProofSTT/Foundation/Hierarchy/Polymorphism.lean) cover general input and output ranks. Run the `polymorphic` and `project` examples with `--levels`.
* [The exact rank bound](UNIVERSES.md#the-least-rank-for-a-full-function-space) for storing a full space Dᵢ → Dⱼ is max(i+1,j). For quantification and numerical definitions [rank n corresponds to order n+2 arithmetic](EXPRESSIVENESS.md#exact-comparison-at-each-rank).
* The union of the finite ranks has a [two-way semantic comparison](ProofSTT/Foundation/Hierarchy/Higher/Comparison.lean) with full standard finite-type arithmetic. The `higherInduction` and `leibniz` examples use ordinary higher-level certificates.
* The [verified natural-deduction compiler](EXPRESSIVENESS.md#which-deductions-compile) proves a deductive lower bound for classical extensional higher-order arithmetic. [Lossless certificate sharing](ProofSTT/Foundation/Hierarchy/Sharing/Encode.lean) makes examples such as `addZero` and `funExt` practical to send between checkers.
* [The rank hierarchy is strict on ℕ at every step](EXPRESSIVENESS.md#do-later-ranks-keep-adding-mathematical-content). [Rank.beyond_ranks](ProofSTT/Foundation/Hierarchy/Rank/Limit.lean) gives one specific Lean definition beyond all finite ranks.
* The [family space](ProofSTT/Foundation/Hierarchy/Families.lean) and [dependent pair laws](ProofSTT/Foundation/Hierarchy/Projections.lean) work across mixed ranks. The [Elixir higher-order frontend](elixir/lib/proof_stt/foundation/higher.ex) emits the same ranked expressions and the [proof generators](elixir/lib/proof_stt/foundation/level_proof.ex) independently construct arithmetic induction and Leibniz substitution.
* [Uniform proof builders](ProofSTT/Foundation/Hierarchy/Proof.lean) verify mixed-rank Π and Σ, substitution, fixed points and induction. A [verification bound](EXPRESSIVENESS.md#can-an-executable-verifier-accept-every-true-inclusion) separates executable replay from complete semantic verification.
* [Dependent reasoning over type codes](UNIVERSES.md) now includes β, η, J, telescope substitution, extensionality, power sets and explicit finite universe changes. `universeIdentity`, `typeBeta` and `identityElim` use the ranked checker.
* [Dependent recursion and vector lengths](RECURSION.md) use the existing fixed-point and dependent rules. The `mapLength` proof imports the runtime proofs and applies induction to vector types.
* [The limit construction](LIMIT.md) expresses rank-polymorphic statements, repeats the diagonal separation beyond all finite types, and proves a size obstruction for unbounded products. The `--omega` mode imports finite proofs with a checked translation.
* [Closed universes](INNER.md) give an obstruction to full Π even for smaller universes in the finite ranks and Ω. A well-founded domain supports cumulative universes with full Π, Σ and W-types. The `--universes` checker makes the size assumptions explicit and imports proofs from Ω.
* The [numerical boundary](EXPRESSIVENESS.md#which-numerical-sets-survive-without-indexed-union) is exact across the three presentations. A proof of the even and odd partition replays in both checkers. At the limit [six forms](LIMIT.md#six-forms-suffice-for-numerical-definitions) suffice for all numerical definitions and validity queries.

* [Every supported strict step](HEIGHT.md) of the internal tower adds a uniform interpreter for the lower level and a new numerical definition. The six-form result and the finite or cofinite bound without the binder extend to every hereditary universe. Both checkers can quote any verified runtime theorem.

* [The dependent source calculus](CALCULUS.md) compiles impredicative proof products, graph products, dependent sums, equality reflection, J and coherent data elimination. It computes a sort and an independent type formation certificate for every closed typing tree.
* [Quotient types](CALCULUS.md#quotients) have exact identification by the generated equivalence relation, dependent elimination and a necessary and sufficient condition for lifting a computation.
* [Indexed inductive declarations](DECLARATIONS.md) use finite signatures with dependent fields and arbitrary small branching. The universal length theorem `vecLengthCorrect` and the parameterized tree declaration `indexedFan` replay with the universe checker.
* [Automatic conversion](CALCULUS.md#automatic-conversion) synthesizes evidence for β, η, projections and checked equations, including recursor equations. `--derive --universes` emits the proof and `--derive --universes --type` gives its type formation proof.

### Remaining research questions

* Which [remaining differences with Lean](CALCULUS.md#remaining-differences-with-lean) admit a sound translation, particularly symbolic universe parameters, nested declarations and a wider range of conversion rules?
* How much of the semantic mathematics can be compiled to portable proofs with manageable certificate sizes? Definability alone provides no proof-search procedure.
* Which rules for actual Elixir programs and descriptors admit a verified translation? The [runtime core](ProofSTT/Machine.lean) and the [reference implementation](descr/) have distinct scopes.
* Can we establish the correspondence of independent implementations beyond differential testing? Lean verifies the decoded formal checkers.

## Earlier total-contract experiment

[Foundations](FOUNDATIONS.md) describes the [Algebra](ProofSTT/Algebra) experiment and its limits considered in isolation.

| Phase | Checked result or working implementation | Remaining gap |
| --- | --- | --- |
| 1. Independent syntax | [Eleven type constructors](ProofSTT/Algebra/Syntax.lean), finite program bodies and [inclusion instructions](ProofSTT/Algebra/Kernel.lean). Propositions, value binders and least fixed points expand into this grammar. | A single impredicative sort of subsets of one domain. Higher universes in the earlier Lean embedding have different semantics. |
| 2. Binding, computation and universes | [Capture-avoiding substitution](ProofSTT/Algebra/Substitution.lean), [conservative normalization and ground execution](ProofSTT/Algebra/Reduction.lean), [stratified type codes](ProofSTT/Algebra/Universe.lean) with decoding and lifting laws. | Broader conversion rules and a hierarchy of arbitrary carriers. A self-decoder covering all closed types is impossible in this model. |
| 3. Executable verification | [Certificate.sound](ProofSTT/Algebra/Kernel.lean) and [Logic.Proof.accepted](ProofSTT/Algebra/Logic.lean) cover replay of decoded streams. [Elixir replay](elixir/lib/proof_stt/checker.ex) runs independently. | Correspondence of the handwritten verifier and wire parsing. The rule set has a [proved incompleteness example](ProofSTT/Algebra/Incompleteness.lean). |
| 4. Induction and termination | [Indexed vectors](ProofSTT/Algebra/Vector.lean), [mutually indexed declarations and coverage](ProofSTT/Algebra/Indexed/Match.lean), [termination via least domains](ProofSTT/Algebra/Recursion/Termination.lean), and [guarded static recursion](ProofSTT/Algebra/Static/Recursion.lean). | Richer patterns and automated decrease proofs beyond strict subtrees. |
| 5. Translation | [Dependent specifications](ProofSTT/Algebra/Translation.lean) preserve and reflect semantic typing. [Second-order arithmetic](ProofSTT/Algebra/Upper.lean) and closed inclusion reduce to each other. [Dependent programs with Π, Σ and J](ProofSTT/Algebra/Dependent/Proof.lean), [natural deduction](ProofSTT/Algebra/Logic.lean) and [second-order arithmetic derivations](ProofSTT/Algebra/Arithmetic/Open.lean) compile to portable proofs. | General dependent conversion, user-defined inductive eliminators and cumulative universe levels. |
| 6. Mathematics | [Twelve examples](FOUNDATIONS.md#mathematical-checks) have algebraic statements with verified interpretations. List reversal, Cantor, the basic Peano laws and arithmetic induction have portable proofs. | Port the longer semantic proofs to replayable evidence and extend the mathematics beyond representative laws. |
| 7. Elaboration and automation | [Elixir binders](elixir/lib/proof_stt.ex) elaborate to finite syntax. [Search](elixir/lib/proof_stt/search.ex) generates proofs of small goals, including recursive list subtyping. [Boolean replay](ProofSTT/Algebra/Tableau.lean), [lemma reuse](ProofSTT/Algebra/Reuse.lean) and [symbolic reduction](ProofSTT/Algebra/Symbolic.lean) are verified. | Broader inference, proof diagnostics and scale measurements. |
| 8. Elixir | [Standalone generation and verification](elixir/README.md), [dependent term construction](elixir/lib/proof_stt/term.ex), [inference for quoted unary functions](elixir/lib/proof_stt/infer.ex) and [differential tests](tests/algebra.sh). | A faithful bridge to actual Elixir program execution and descriptors. The reference `descr/` remains separate. |

### The foundational result

The [tape machine reductions](ProofSTT/Algebra/Rewriting/Tape.lean) and [uniform interpreter](ProofSTT/Algebra/Static/Internal.lean) give lower and upper bounds for the static model. [A diagonal argument](ProofSTT/Algebra/Static/Gap.lean) separates it from the total-contract algebra on closed inputs for specified compiler classes. The [finite-graph language](ProofSTT/Algebra/Static/Locality.lean) has a finite support theorem even with full type quantification. [A single infinite observation](ProofSTT/Algebra/Static/Observer.lean) changes what can be expressed while retaining the tests at every finite graph. [Closed subtyping without binders](ProofSTT/Algebra/Static/Conservative.lean) survives, while [quantified types and guarded equations](ProofSTT/Algebra/Static/Separation.lean) distinguish the models. [The bare fragment](ProofSTT/Algebra/Pure.lean) shows that the arithmetic translation uses no named predicates, executable lambda literals or nonempty arrow codomains. These comparisons concern semantic expressiveness. The separately verified proof compiler is the evidence for deductive capabilities.

## Earlier embedding

All ten reference problems now have checked counterparts in the Lean embedding. [Reference statements](tests/Expressiveness.lean) and [implementation tests](tests/Capabilities.lean) are separate. The implementation tests import only ProofSTT, so the reference proofs cannot discharge them.

The correspondence proofs in [tests/Expressiveness.lean](tests/Expressiveness.lean) check both directions of the vector encoding and preservation of head, equivalence of reachability for every relation, agreement of GCD on all pairs of naturals, and agreement of the two parity functions on every quotient element.

A milestone requires a statement and a derivation using the system's rules. Merely wrapping a Lean proposition in a membership predicate would make any proposition expressible while delegating the entire proof to Lean. The [mixed proof judgment](ProofSTT/Deduction.lean) has an explicit set of constructors with a soundness proof. It has no rule for importing an arbitrary Lean proof of the conclusion.

### What to try

| # | Goal | Checked implementation | JSON example |
|---|---|---|---|
| 1 | Bind propositions and pass proofs as arguments | [composeChecked](ProofSTT/Propositions.lean) proves ∀ P Q R, (P → Q) → (Q → R) → P → R by abstraction and application. | `compose` |
| 2 | Instantiate a polymorphic argument locally | [twiceProof](ProofSTT/Polymorphism.lean) uses one closure at two singleton types. [twiceBeta](ProofSTT/Mathematics.lean) uses a mathematical section at Nat and Bool. | `poly`, `twice`, `exclude` |
| 3 | Bind a carrier, dependent family, section, indices and equality in one proof | [transportSection](ProofSTT/Mathematics.lean) derives transport of f x to f y by equality elimination. [packMeaning](ProofSTT/FamilyCode.lean) covers arbitrary value-indexed runtime families. | `family` for the runtime fragment |
| 4 | Quantify over constructors F : Type u → Type v and certify a record | [Mapper, mapIdentity and listMapper](ProofSTT/Mathematics.lean) package an operation with its identity law. The list instance discharges that law by induction and congruence. | Embedded |
| 5 | Hide a witness in a proposition or retain it in a dependent pair | [hidden, consumeHidden and packageBeta](ProofSTT/Mathematics.lean) introduce and eliminate a carrier witness, then separately project data from a Sigma package. | `hidden` for a hidden predicate |
| 6 | Derive extensional equalities and rewrite | [sectionsEqual, predicatesEqual and rewriteType](ProofSTT/Mathematics.lean) handle dependent functions, predicates and mutually included semantic types. | Embedded |
| 7 | Declare indexed data and eliminate by index | [Vector](ProofSTT/Inductive.lean) defines vectors as fibers of a strictly positive signature, computes head for successor lengths, and proves length agrees with the index. | Embedded |
| 8 | Declare inductive propositions and prove an invariant | [Relation.invariant](ProofSTT/Inductive.lean) handles reflexivity and a recursive path extension. [Schema.inhabited](ProofSTT/Declarations.lean) connects derivability to a witness tree. | Embedded |
| 9 | Recurse with a proved decrease and use unfolding equations | [Recursion and Euclid](ProofSTT/Recursion.lean) require decrease evidence on each call, prove gcd 21 14 = 7 and verify an executable evaluator against the well-founded definition. | Embedded |
| 10 | Form a quotient, identify related representatives and lift a function | [Classes and Parity](ProofSTT/Quotients.lean) check a respect proof, identify 2 and 4, and compute parity of the class of 5. Pullback preserves Boolean operations and reflects inclusion. | Embedded |

“Embedded” means explicit proof terms checked through Lean. JSON supports a smaller language. A JSON example in a row demonstrates the indicated fragment. For instance, quantifying over predicates on Val is different from binding arbitrary carriers in a universe.

### Worked example across the layers

The type ∀ A. A → A is an intersection over every predicate on Val. For a particular input x, instantiate A with {x}. The output must then equal x. Conversely, returning x preserves any predicate containing x. The [two inclusion certificates](ProofSTT/Polymorphism.lean) give

```text
⋂ A. (A → A) = Π x : Top. {x}
```

[uniformIdentity](ProofSTT/Interaction.lean) turns those certificates into an equality by predicate extensionality. [excludeWrong](ProofSTT/Interaction.lean) uses deterministic evaluation to show that for every distinct x and y, the intersection lies below the complement of the arrow {x} → {y}. These theorems concern a single erased closure. They make no general parametricity assertion about every universe-polymorphic Lean function.

Try the combined proof in the CLI.

```sh
lake build
checker=.lake/build/bin/proofstt
"$checker" --example mixed
"$checker" --example mixed | "$checker"
```

[The proof](ProofSTT/Propositions.lean) assumes A ⊑ B and handles an arbitrary proposition P. It specializes identity at A, widens its result from A to B using the hypothesis, and passes the resulting typing proof to a function proving P. Reversing the inclusion in the claim makes the certificate fail.

### Limits of the earlier embedding

* The mixed calculus has shallow Lean expressions and inductive proof trees. Lean still performs binding, definitional computation and universe checking. General serialization of those binders and declarations is open.
* User declarations use indexed, strictly positive tree descriptions. The generic eliminators are available to each signature. Deriving convenient surface syntax, automatic pattern coverage and a translation for arbitrary Lean inductive definitions remain separate work.
* The original portable checker verifies supplied proofs. The new algebra has a separate instruction language, bounded tactics and a small mathematical library. Neither a full equivalence of foundations nor a translation of real Elixir execution follows from the ten examples.
