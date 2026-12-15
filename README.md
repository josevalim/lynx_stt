# ProofSTT

ProofSTT is a proof assistant experiment for Elixir, formalized in Lean. In the [current calculus](CLOSURES.md), every theorem asks for an inclusion between two finite type expressions. The checker verifies an explicit proof. No expression can contain an arbitrary Lean predicate.

**Indexed union lets the type algebra express both logic and total correctness.** Quantifying over the elements of a type gives an inhabitation test. Combining the same binder with ordinary closure arrows gives a total arrow. Propositions, equality, dependent pairs and functions, least fixed points and induction are derived. In particular, ordinary arrows permit divergence. A program needs a separate proof to guarantee a result.

[The expressiveness results](EXPRESSIVENESS.md) pinpoint what the value binder adds. A uniform test that returns ⊤ for an inhabited type and ⊥ otherwise already suffices with type quantification. Without it, the plain algebra can still ask every inclusion question at one chosen closure. It cannot build the type of all closures total on an arbitrary domain parameter. [Each fixed closed domain](VISIBILITY.md) does have such a type. The `--plain-total` converter constructs one given evidence about the domain. [On unary numerals](EXPRESSIVENESS.md#which-numerical-sets-survive-without-indexed-union) it can express exactly finite and cofinite sets, even with higher ranks.

The [stratified version](CLOSURES.md#9-what-a-higher-rank-buys) adds a box for naming a set one level up. [Every additional rank](EXPRESSIVENESS.md#do-later-ranks-keep-adding-mathematical-content) defines a new subset of the natural numbers, starting with one beyond parameter-free full standard second-order arithmetic. [Rank n corresponds exactly to full standard order n+2 arithmetic](EXPRESSIVENESS.md#exact-comparison-at-each-rank) on validity and parameter-free definitions on ℕ. Across all finite ranks the [two translations](ProofSTT/Foundation/Hierarchy/Higher/Comparison.lean) give exactly the definable subsets of ℕ of full standard finite-type arithmetic. [A concrete predicate in Lean](ProofSTT/Foundation/Hierarchy/Rank/Limit.lean) escapes every finite rank.

[The dependent language](UNIVERSES.md) can take a type code as an argument and use it to specify the next argument. Its compiler translates polymorphic functions, dependent pairs, equality elimination and universe changes to the same ranked proof checker. Lean and Elixir independently generate the proof of the polymorphic identity.

[A worked proof about map](RECURSION.md) uses dependent recursion to construct length-indexed vectors, then proves that the executable closure preserves every length. The `pointwiseMap` proof also allows a different output type for each input element.

[The limit experiment](LIMIT.md) puts rank variables inside the algebra. A single expression interprets all finite levels and yields a numerical definition beyond finite-type arithmetic. The limit has [its own definability gap](ProofSTT/Foundation/Omega/Ceiling.lean). [The box elimination result](LIMIT.md#can-we-remove-the-box-constructor) separates the power of the domain from the ability to name individual abstract values.

[A larger well-founded domain](INNER.md) resolves a size obstruction. Even a smaller universe with natural numbers and full dependent functions cannot fit inside any finite rank or the first limit. The new model supports cumulative universes closed under Π, Σ and W-types. Each proof records its size requirements. Lean's own universe hierarchy supplies a model for each specified finite height.

[The dependent source compiler](CALCULUS.md) adds an impredicative sort of propositions and cumulative data sorts over this domain. It checks proof erasure, equality transport, coherent elimination of mere existence and [quotient types](CALCULUS.md#quotients). A closed typing tree produces two certificates, one for the term and one for the formation of its type. [Automatic conversion](CALCULUS.md#automatic-conversion) builds explicit proofs with bounded search.

[Indexed inductive declarations](DECLARATIONS.md) let users specify constructors, their result indices and the required index of each recursive argument. Both verifiers check induction, dependent recursion and constructor equations. The `vecLengthCorrect` example proves that a recursively computed length equals the declared index for every vector. See [remaining differences with Lean](CALCULUS.md#remaining-differences-with-lean) for the scope of these results.

[The internal hierarchy](STRATA.md) orders hereditary universes by naming. A larger one names every subset of the smaller domain. A single finite term computes the stage at a variable n, and a checked proof describes exactly when a smaller model can name that stage. [Eliminating boxes](STRATA.md#can-we-eliminate-boxes-here) preserves inclusion questions in the large model, including their explicit size conditions.

[The exact height results](HEIGHT.md) show that a strict increase in this hierarchy buys two capabilities. The larger universe can define the truth of every smaller closed inclusion and a new set of natural numbers. The checker still requires a proof of any inclusion it quotes.

## Run it

Use the pinned Lean 4.36.0 toolchain. There are no external Lake dependencies. The [Elixir checker](elixir/README.md) uses the built-in `JSON` module. From the repository root, run

```sh
lake build
checker=.lake/build/bin/foundation
"$checker" --list
"$checker" --example identityIn | "$checker"
"$checker" --example thunks | elixir elixir/foundation.exs
elixir elixir/growing.exs | "$checker"
"$checker" --example map | "$checker" --constant-body | "$checker"
"$checker" --example wideDomain | "$checker" --plain-total | elixir elixir/foundation.exs
"$checker" --list --levels
"$checker" --example higherInduction --levels | elixir elixir/foundation.exs --levels
"$checker" --example addZero --levels --shared | elixir elixir/foundation.exs --levels
elixir elixir/cantor.exs | "$checker" --levels
elixir elixir/tarski.exs | "$checker" --levels
elixir elixir/pointwise.exs | "$checker"
"$checker" --example mapLength --levels --shared | elixir elixir/foundation.exs --levels
elixir elixir/omega.exs | "$checker" --omega
"$checker" --example tower --omega | "$checker" --without-boxes | elixir elixir/foundation.exs --omega
elixir elixir/universes.exs | "$checker" --universes
elixir elixir/universes.exs room | "$checker" --universes
"$checker" --example copy | "$checker" --reflect | elixir elixir/foundation.exs --universes
"$checker" --example polyFormation --universes | elixir elixir/foundation.exs --universes
elixir elixir/calculus.exs | "$checker" --derive --universes | elixir elixir/calculus.exs check
elixir elixir/universes.exs quotient | "$checker" --universes
"$checker" --example vecLengthCorrect --universes | elixir elixir/foundation.exs --universes
elixir elixir/calculus.exs vector | "$checker" --derive --universes | elixir elixir/calculus.exs check-vector
bash tests/run.sh
```

The commands below generate a certificate and check it entirely in Elixir.

```sh
elixir elixir/native.exs map | elixir elixir/foundation.exs
elixir elixir/growing.exs | elixir elixir/foundation.exs
elixir elixir/levels.exs | elixir elixir/foundation.exs --levels
elixir elixir/higher.exs | elixir elixir/foundation.exs --levels
```

| Example | What the proof establishes |
| --- | --- |
| `identityIn`, `arrowIn`, `unfold` | Identity and the complete function branch are members of the recursive type from the [regression](ProofSTT/Foundation/Regression.lean). Two unfoldings miss identity. |
| `totalLaw`, `successStrong`, `exactDomain` | The three arrow laws hold for all input and output types. |
| `thunks`, `thunksLoop`, `thunksTwo` | A self-applying closure counts a chain of delayed computations. It terminates on finite chains, diverges on a cyclic link and evaluates a concrete chain to two. |
| `growing`, `onlyNil` | A diverging program has no repeated states along the required calls. A second program using it has successful domain exactly `{[]}`. The [no-cycle theorem](ProofSTT/Foundation/Growing.lean) is checked in Lean. |
| `wideDomain`, `onlyNil`, `emptyDomain` | Each supplies one of the three premises for [`--plain-total`](VISIBILITY.md). |
| `parity` | Even and odd form a disjoint partition of the naturals. Try it with `--constant-body` as well. |
| `behavior` | Identity closures with different captures are unequal and agree on every call. |
| `contextual`, `simulation` | [Coinduction for two closures](BEHAVIOR.md) whose exact outputs differ but whose behavior agrees in all program contexts. |
| `coinduction`, `force` | A productive stream of closures, and unfolding its derived greatest fixed point. |
| `map`, `copy`, `sigma`, `transport` | Polymorphic map, exact list copying, dependent witnesses and substitution by type equality. |
| `cantor`, `graph`, `induction` with `--levels` | Cantor's diagonal proof, realization of an extensional graph and induction for lists of boxed types. |
| `polymorphic`, `betaBox`, `etaBox` with `--levels` | One mathematical identity family indexed by types, and computation and extensionality laws across ranks. |
| `package`, `unpack`, `pairBeta`, `pairEta` with `--levels` | Pairing a boxed type with an element of that type, projecting both components and reconstructing the package. |
| `addZero`, `funExt`, `propExt` with `--levels --shared` | [Higher-order deductions](EXPRESSIVENESS.md#which-deductions-compile) translated to ranked proofs with shared type expressions. |
| `higherInduction`, `leibniz` with `--levels` | Arithmetic induction over arbitrary predicates and substitution for higher-order properties of sets of naturals. |
| `identity`, `tower`, `eta` with `--omega` | [Single proofs quantified over every finite rank](LIMIT.md) of identity typing, universe formation and function η. |
| `graph`, `quote` with `--omega` | Two ways to import verified finite-rank results, by translation and by quotation. |
| `polyId`, `polyFormation` with `--universes` | A polymorphic identity on decoded types and the formation of its full function space in a larger universe. |
| `copySpec`, `copyCheck`, `noncomputable` with `--universes` | [Which functions are executable](INNER.md#which-mathematical-functions-can-programs-realize). A recursive copy implements identity. A two-valued function on callables has no implementation. |
| `allLayers`, `room`, `cutoff`, `liftDomain` with `--universes` | [Universes at variable indices](STRATA.md), their size tests and lifting an entire domain. |
| `readMixed`, `reflectCopy`, `reflectBack` with `--universes` | [Interpret a quotation](HEIGHT.md), quote a verified closure theorem and recover an inclusion from its reflected proof. |
| `rootFunction`, `treeInduction`, `treeBeta` with `--universes` | A dependent recursor, induction and computation on well-founded trees. |
| `proofId`, `dataIdType`, `motive`, `forgetBeta` with `--universes` | Impredicative identity, data product formation, equality elimination and coherent computation through mere existence. |
| `sameClass`, `liftClass`, `classBeta` with `--universes` | Identification of representatives, a well-defined lift and its computation law. |
| `indexedFan`, `lengthApp`, `lengthBeta`, `vecLengthCorrect` with `--universes` | A family with countably many children, a typed application of a recursor, its constructor equation and the length theorem for all vectors. |

A small native proof in Lean uses only the singleton, union and inclusion rules after expansion.

```lean
import ProofSTT.Foundation
open ProofSTT.Foundation

def myWitness : D [] T.truth (T.squash (.atom "ok")) :=
  D.squashIntro (D.literal (.atom "ok")) (D.refl _)

example : myWitness.certificate.check := myWitness.checked rfl rfl

#check Certificate.sound
#check T.total_iff
#check T.pi_decomposition
#check T.fixed
#check D.recursive
#check Static.transfer
#check Observation.graph_iff
#check Upper.sentence_iff
#check Boundary.criterion
#check Boundary.no_total_inhabited
#check Boundary.reduce_checked
#check Boundary.Visibility.exact
#check Boundary.Visibility.Compiler.exact
#check Boundary.Visibility.Compiler.converted
#check Hierarchy.Truth.Numbers.strict_rank
#check Hierarchy.Mixed.full
#check Static.Relation.transfer
#check Static.Relation.criterion
#check Static.Descent.gap
#check Hierarchy.Higher.induction_replayed
#check Hierarchy.Higher.Deduction.accepted
#check Hierarchy.Higher.Deduction.sound_open
#check Hierarchy.Packed.round_trip
#check Hierarchy.Higher.Reverse.exact_finite_types
#check Hierarchy.Rank.Numeric.strict
#check Hierarchy.Rank.beyond_ranks
#check Omega.Certificate.sound
#check Omega.reflects_subtyping
#check Omega.beyond_finite_types
#check Omega.Families.separation
#check Omega.Ceiling.beyond_limit
#check Omega.Reduction.expressible_iff
#check Omega.Certificate.provable_iff
#check UniverseLimits.no_limit_pi
#check Universe.Program.realization
#check Universe.Program.represents_iff
#check Universe.Program.separates
#check Universe.Closed.pi
#check Universe.small_inner
#check Universe.W.Fan.escapes
#check Universe.Limit.strict
#check Universe.Strata.strict_iff
#check Universe.Strata.subsets
#check Universe.Strata.higher_stage_iff
#check Universe.Strata.local_at
#check Universe.Strata.local_requirement
#check Universe.Reduction.expressible_iff
#check Universe.Certificate.provable_iff
#check Universe.Certificate.checked
#check Universe.Sorts.formation
#check Universe.Sorts.leibniz_exact
#check Universe.Sorts.factor_iff
#check Universe.Calculus.Deriv.accepted
#check Universe.Calculus.Deriv.typed_sound
#check Universe.Calculus.Deriv.consistent
#check Universe.Calculus.Auto.derived
#check Universe.Calculus.Auto.checked
#check Universe.Quotients.exactness
#check Universe.Quotients.factor_iff
#check Universe.Indexed.inductionOn
#check Universe.Indexed.betaAt
#check Universe.Indexed.Vectors.exact_at
#check Universe.Indexed.Vectors.Portable.accepted
```

[`bash tests/run.sh`](tests/run.sh) audits axiom dependencies and compares the Lean and Elixir implementations on valid, edited and malformed certificates. Run [`bash tests/replay.sh`](tests/replay.sh) for an independent replay after building. It uses `lake env leanchecker -v --fresh ProofSTT` to load all library declarations into a fresh environment and checks the additions of `Main`, `AlgebraMain` and `FoundationMain` separately. This reuses Lean's kernel in a separate process.

The [native Elixir frontend](elixir/README.md#named-binders-and-native-proofs) supports named value and type binders, inclusion proofs and inference of total contracts for quoted unary programs. The generated JSON contains the erased machine code and explicit proof steps. The correspondence of the source translation with BEAM execution remains open.

## Earlier total-contract calculus

The [earlier calculus](FOUNDATIONS.md) uses an unrestricted total contract to define propositions. Its [finite-graph comparison](FOUNDATIONS.md#the-finite-graph-experiment) explains the original motivation for an infinite identity observer. The revised system needs no such observer. [The translation](ProofSTT/Foundation/Legacy.lean) retains the old empty-domain semantics exactly. An old proof can be passed to either new verifier with `--legacy`.

```sh
.lake/build/bin/algebra --example depJ | .lake/build/bin/foundation --legacy
elixir elixir/witness.exs | elixir elixir/foundation.exs --legacy
```

The [Elixir example](elixir/example.exs) constructs a proof that A ⊆ B implies List A ⊆ List B. The [map example](elixir/map.exs) infers a polymorphic contract from a quoted anonymous function. The [dependent example](elixir/witness.exs) constructs a program of type ∀ A. Π x ∈ A. Σ y ∈ A. y = x. All three run with only Elixir installed. See the [Elixir guide](elixir/README.md) for proof construction and the precise program subset.

```sh
elixir elixir/example.exs | elixir elixir/check.exs
elixir elixir/map.exs | elixir elixir/check.exs
elixir elixir/witness.exs | elixir elixir/check.exs
```

The earlier calculus has its own `algebra` executable. It shares a wire format with the Elixir checker.

```sh
checker=.lake/build/bin/algebra
"$checker" --list
"$checker" --example arithmetic | "$checker"
"$checker" --example comprehension | elixir elixir/check.exs
"$checker" --example depJ | elixir elixir/check.exs
"$checker" --example addZero | elixir elixir/check.exs
"$checker" --example reversal | elixir elixir/check.exs
elixir elixir/example.exs | "$checker"
```

Try a small proof compiled from natural deduction in a Lean file.

```lean
import ProofSTT.Algebra
open ProofSTT.Algebra

def duplicateFact (p : Logic.Claim) : Logic.Proof [] (.imp p (.and p p)) :=
  .impI (.andI (.hyp 0 rfl) (.hyp 0 rfl))

example (p : Logic.Claim) (h : p.type.scopedAt 0) :
    (duplicateFact p).certificate.check = true := by
  apply Logic.Proof.accepted
  simp [Logic.Claim.type, T.imp, T.scopedAt, h]

#check Certificate.sound
#check Logic.Proof.accepted
#check Arithmetic.Proof.close_accepted
#check Arithmetic.Proof.valid
#check Reversal.accepted
#check Dependent.Typing.accepted
#check Dependent.Typing.terminates
#check Dependent.Typing.preserves
#check Dependent.Examples.witness_runs
#check Source.typing_iff
#check Upper.round_trip
#check Static.no_nonempty
#check Static.Internal.represents
#check Static.Gap.no_reduction
#check Rewriting.Tape.reduction
#check Static.Observer.conservative
#check Static.Observer.translate
#check Static.Observer.guarded_failure
#check Limits.incomplete
```

## Earlier Lean embedding and proofstt executable

The original experiment uses Lean's own universe hierarchy, function binders and inductive definitions. Its [ten proof expressiveness milestones](ROADMAP.md#earlier-embedding) include operations on arbitrary Lean carriers. The older `proofstt` checker below has its own JSON format for a restricted part of that embedding. These examples remain available.

```sh
checker=.lake/build/bin/proofstt
"$checker" --example assoc
"$checker" --example assoc | "$checker"
```

| Example name | Claim |
| --- | --- |
| `map` | For arbitrary semantic types A and B, map has type (A → B) → List A → List B. |
| `dependent` | Applying a nested constant function to the atom "kept" and the empty list produces exactly "kept". |
| `lists` | List A is included in List Top, by an explicit induction certificate. |
| `compose` | For all propositions P, Q and R, proofs of P → Q and Q → R yield P → R. |
| `poly` | A single identity closure preserves every semantic type. |
| `twice` | One argument of type ∀ A. A → A is used at two different singletons. |
| `family` | For every family F and index x, package y ∈ F(x) with x. |
| `hidden` | A pair of different values shares an existentially hidden type. |
| `exclude` | A uniform endofunction cannot take the empty list to the atom "wrong". |
| `mixed` | Under A ⊑ B, use a proof of identity at A → B as a premise of a proposition. |
| `assoc` | (a + b) + c = a + (b + c) for all naturals, by induction on c. |

A small direct request needs no generator.

```sh
echo '{"inclusion":{"lhs":"nil","rhs":"top","proof":"top"}}' | .lake/build/bin/proofstt
```

The checker reads one request from standard input. Exit 0 means accepted, 1 means the supplied proof failed, and 2 means invalid format or invocation. Rejection need not imply the claim is false. The input is proof data. The checker does not run the submitted program to see whether it passes some tests.

## Start with a proof in the earlier embedding

Save the following as a Lean file and run `lake env lean <file>` from the project root.

```lean
import ProofSTT
open ProofSTT Ty

-- A generic natural-deduction derivation using the current hypothesis twice.
def duplicate (A : VTy) : Proof [] (.incl A (A ⋒ A)) :=
  .gen fun _ => .both .here .here

-- Interpret the closed derivation as semantic inclusion.
example (A : VTy) : A ⊑ A ⋒ A := (duplicate A).check

-- A singleton codomain depends on the argument.
example (A : VTy) : Typing [] Programs.identity (dep A one) :=
  .lam fun _ _ => .var rfl

-- Propositions, type families and terms can share a proof context.
def compose : Math.D.{0} [] (∀ P Q R : Prop, (P → Q) → (Q → R) → P → R) :=
  .gen fun _ => .gen fun _ => .gen fun _ =>
    .intro (.intro (.intro (.mp .second (.mp .third .here))))

example (A : Type) (B : A → Type) (f : ∀ x, B x) (x y : A) (h : x = y) :
    (h ▸ f x) = f y := Math.transportSection.check A B f x y h

#eval Math.Euclid.run 21 14
#check Math.Judgment.sound
#check Programs.mapId
#check Realization.mapId
#check Arithmetic.add_assoc
#check no_runtime_decider
```

For a longer proof, start with [Programs.lean](ProofSTT/Programs.lean). The postcondition `mapped B xs` describes each output position using the corresponding input value. The proof of `mapId` instantiates B with the singleton operation. An induction turns this pointwise guarantee into exact equality with the input list. The result holds for lists of closures, too. [Realization.lean](ProofSTT/Realization.lean) connects this program to the mathematical identity function.

## What Lean checks in the earlier embedding

| Question | Principal declarations |
| --- | --- |
| What justifies a Boolean subtype judgment? | [Ty.sub_iff_empty](ProofSTT/Core.lean), [BExpr.check_iff](ProofSTT/Boolean.lean) |
| What do arrows mean for finite observations? | [Graph.arrow_sub and Graph.samples_iff](ProofSTT/Graph.lean), [Graph.check_iff](ProofSTT/GraphCheck.lean) |
| How do intersections handle overlapping functions? | [overload and arr_graph](ProofSTT/Types.lean), [transfer and Graph.Test.certified](ProofSTT/Transfer.lean) |
| Which recursive equations are allowed? | [Operator.fixed and Operator.induction](ProofSTT/Core.lean), [Guarded.unique and Parity.agrees_length](ProofSTT/Guarded.lean) |
| How are proofs verified? | [Proof.sound and Proof.consistent](ProofSTT/Logic.lean), [Arithmetic.assoc](ProofSTT/Proofs.lean) |
| Can an argument be polymorphic? | [quantifiedIdentity and twiceChecked](ProofSTT/Polymorphism.lean), [packMeaning](ProofSTT/FamilyCode.lean) |
| How do mathematical proofs use program types? | [Judgment.sound](ProofSTT/Deduction.lean), [uniformIdentity and twiceResult](ProofSTT/Interaction.lean), [mixed](ProofSTT/Propositions.lean) |
| What ensures that a typed program actually returns? | [Cmd.mono and Cmd.deterministic](ProofSTT/Machine.lean), [Typing.sound](ProofSTT/Typing.lean), [Programs.omega_untypable](ProofSTT/Programs.lean) |
| What supports dependent mathematics? | [Space.beta, eta, J_beta and polyId_beta](ProofSTT/Families.lean), [Schema.elim_beta](ProofSTT/Trees.lean), [Indexed.computed](ProofSTT/Indexed.lean) |
| How do code and mathematical functions differ? | [Realization.dep_iff and not_surjective](ProofSTT/Realization.lean), [no_runtime_decider](ProofSTT/Boundary.lean) |
| Why trust an accepted certificate? | [Sub.sound](ProofSTT/Certificates.lean), [Code.den_inst](ProofSTT/Binding.lean), [Deriv.reconstruct](ProofSTT/Checker.lean), [Equations.sound](ProofSTT/Equations.lean), [Deduction.reconstruct](ProofSTT/Propositions.lean), [Request.sound](Main.lean) |

See [Design and scope](DESIGN.md) for the semantic choices, references to Duboc's thesis, limits of the proof and integration implications. [Examples.lean](ProofSTT/Examples.lean) and [the regressions](tests/Regression.lean) show more accepted and rejected cases.
