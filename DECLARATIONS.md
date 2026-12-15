# Indexed inductive declarations

A declaration describes an entire family of types. Its constructors specify how to build a parent and which children it needs. Each recursive position can demand a different index. The verifier derives the family from this description. It has no built-in notion of a vector.

## Try a complete example

[Vectors](ProofSTT/Foundation/Universe/Indexed/Vectors.lean) have natural number entries and a length index. The `nil` constructor has index zero. The `cons` constructor takes a predecessor n and an element a, and requires one child of length n. Its output index is n+1.

```sh
lake build foundation
f=.lake/build/bin/foundation
"$f" --example vecLengthCorrect --universes | elixir elixir/foundation.exs --universes
"$f" --example lengthApp --universes | elixir elixir/foundation.exs --universes
elixir elixir/universes.exs vector | "$f" --universes
elixir elixir/calculus.exs vector | "$f" --derive --universes | elixir elixir/calculus.exs check-vector
lake env lean -DwarningAsError=true --run tests/Declarations.lean
```

The first proof establishes **∀ v : Vec. length(v) = index(v)**. The function computes zero for `nil` and takes the successor of the recursive result for `cons`. It never reads the stored length. In the [portable proof](ProofSTT/Foundation/Universe/Indexed/Proof.lean) the motive at v is the singleton containing its index. Returning a point of that singleton forces the result to be exactly the specified number. This certificate needs no size declarations.

The second proof applies that function in the [dependent calculus](CALCULUS.md). The last two pipelines use an independently generated Elixir computation proof and an Elixir request to rewrite under a pair. The generic verifier checks the claim in the stream. The `check-vector` command also fixes the expected claim.

```lean
import ProofSTT.Foundation.Universe.Indexed.Source
import ProofSTT.Foundation.Universe.Indexed.Proof
open ProofSTT.Foundation.Universe
open Indexed.Vectors

example : Portable.certificate.check := Portable.accepted
example : Source.application.certificate.check := Source.application.accepted
example : Source.application.typeCert.check := Source.application.type_checked
example (ρ : Env) : eval ρ Source.call.term = ProofSTT.Ty.one (num 1) :=
  Source.computed ρ
```

[`Vectors.exact_at`](ProofSTT/Foundation/Universe/Indexed/Exact.lean) characterizes **all** the inhabitants of the fiber at i. They are precisely the encodings of lists of i natural numbers, and the encoding is injective. This also supplies an inhabitant for each i. `Vectors.reject` proves that no proof stream with the empty header can assign the example one-element vector to the zero fiber.

## Writing a declaration

[`Indexed.Decl`](ProofSTT/Foundation/Universe/Indexed/Declaration.lean) contains an index type and a finite list of constructors. Each entry has a distinct string tag. Apart from the tag, every field is a finite expression in the type algebra. A declaration with n parameters may reference them in each of these expressions. Local binders shift the parameters in the usual de Bruijn convention.

| Expression | New local slots, starting at 0 | Proof obligation |
| --- | --- | --- |
| `indices` | none | A type in the chosen universe |
| `fields` | none | A type of nonrecursive data, which may be a dependent sum |
| `result` | field packet | A single point of `indices` |
| `arity` | field packet | A type of recursive positions in the chosen universe |
| `request` | position, field packet | A single point of `indices` for that child |
| `Branch.rhs` | recursive results, children, field packet | A point of the motive at the constructed parent |

A zero-argument constructor can use the truth singleton as its field packet and ⊥ as its arity. Its children are the unique map from the empty type. A function-valued recursive argument uses its input type as the arity. For example, [`Fan.decl`](ProofSTT/Foundation/Universe/Indexed/Fan.lean) has a tip carrying a value of a parameter type, a fork with two children and a fan with one child at every natural number. Its formation proof quantifies over all small parameter types.

```lean
import ProofSTT.Foundation.Universe.Indexed.Fan
open ProofSTT.Foundation.Universe Indexed
open ProofSTT.Foundation.Omega.Term (truth)

def leaf : Constructor := ⟨"leaf", truth, truth, .bot, truth⟩
def branch : Constructor := ⟨"branch", truth, truth, numbers, truth⟩
def treesAtUnit : Decl := ⟨truth, [leaf, branch]⟩

example : treesAtUnit.valid 0 := by decide +kernel
example : (Decl.mk truth [leaf, leaf]).valid 0 = false := by decide +kernel
open Examples (theoremOf both outer refl)

def treeSpec :=
  both outer (both Fan.unit
    (both (Fan.branch Fan.unit (Vectors.form .empty))
      (both (Fan.branch Fan.unit (Vectors.form .naturals)) refl)))

def treeFormationProof :=
  theoremOf (named names treesAtUnit.all) (.indexed treesAtUnit names .form :: treeSpec)

set_option maxHeartbeats 2400000 in
example : treeFormationProof.check := by decide +kernel
example : Fan.formation.check := Fan.accepted
```

`valid` checks scope and distinct tags. The first two examples test only that structural check. [`Decl.spec`](ProofSTT/Foundation/Universe/Indexed/Formation.lean) expresses the typing and size obligations as a proposition of the algebra. Every declaration instruction first asks for evidence of that proposition. Even an empty list of constructors requires a well-formed index type.

`treeSpec` provides this evidence for the new declaration. The first two premises show that the universe of small sets is closed under the required operations and that the index type is small. `Fan.branch` packages the argument for any constructor whose result and child indices are the unique point of `truth`. Here both constructors have unit fields, with ⊥ and ℕ as position types. The last two examples check formation for this closed declaration and for the parameterized fan.

## Why recursion is sound

A node stores the label (index, tag, fields) and a graph from positions to children. Let L be the set of labels, B(l) the positions for label l, and C(l,i) the constraint selecting nodes at the requested index. One layer of the family is

```text
F(X) = Σ l:L. Π i:B(l). X ∩ C(l,i)
All  = μ F
D(j) = All ∩ { nodes whose label has index j }
```

There is no variable for X in the user's fields, position type, or index expressions. Recursive use enters only in the output of the child graph. [Monotonicity and leastness](ProofSTT/Foundation/Universe/Indexed/Model.lean) give unfolding and induction, with no bound on tree depth. [Constructor laws](ProofSTT/Foundation/Universe/Indexed/Constructors.lean) give disjointness of different tags and fibers, injectivity, and inversion at the requested index.

[Induction](ProofSTT/Foundation/Universe/Indexed/Elimination.lean) checks one `caseGoal` per constructor. Its child map already lands in the refinement satisfying the motive. For recursion, a `stepGoal` supplies the children and a graph of recursive results in their respective motive types. Each branch must produce a value of the motive at the parent. The [computation rule](ProofSTT/Foundation/Universe/Indexed/Computation.lean) substitutes the fields, child map and graph of actual recursive results into the selected branch. The branch list must contain exactly the constructor tags in declaration order. Coverage and scope are checked even for unused branches.

## From signatures to source terms

[`Indexed.Signature`](ProofSTT/Foundation/Universe/Indexed/Assembly.lean) packages the structural check and proof of `spec`. [`Calculus.Declared`](ProofSTT/Foundation/Universe/Calculus/Families.lean) uses it at a data universe to produce source derivations for formation, fibers, introduction and induction. `Equations` adds a motive, a complete branch list and a proof for each step. It constructs a dependent function, its application, and equations for computation and constructor reduction. See [the complete source example](ProofSTT/Foundation/Universe/Indexed/Source.lean).

The [Lean rules](ProofSTT/Foundation/Universe/Check/Inductive.lean) and [Elixir rules](elixir/lib/proof_stt/foundation/indexed.ex) reconstruct the expansion and premises from the signature in the certificate. [Elixir's vector example](elixir/lib/proof_stt/foundation/vectors.ex) generates proof streams independently. Use `--example` with `--universes` to inspect each stage.

| Example names | Judgment |
| --- | --- |
| `indexedFan`, `vecForm`, `vecFiber` | Formation with a parameter, all vectors, one fiber |
| `vecMonotone`, `vecUnfold` | Monotonicity and the fixed point equation |
| `vecNil`, `vecCons`, `vecIndex`, `vecIndexEq` | Constructor typing, index typing and index equality |
| `vecInduction`, `vecLength`, `vecCompute`, `vecBeta` | Induction, recursion, result typing and a constructor equation |
| `vector`, `vectorType`, `lengthFn`, `lengthApp`, `lengthAppType`, `lengthBeta` | Source typing, formation and conversion |
| `vecLengthCorrect` | Agreement of recursive length and stored index on all vectors |

The supported class is strictly positive indexed families presented by this signature. A finite list of branches may describe infinitely many children. The checker requires explicit field, position, index and branch terms. A translation of arbitrary inductive syntax or recursive pattern matches would require a separate elaboration result. See the [comparison with Lean](CALCULUS.md#remaining-differences-with-lean).
