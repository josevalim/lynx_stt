# A dependent calculus with proof erasure

The [source language](ProofSTT/Foundation/Universe/Calculus/Syntax.lean) adds notation, derivation trees and [automatic conversion](#automatic-conversion) to the set algebra. [Quotients](#quotients) and [indexed declarations](DECLARATIONS.md) use additional verified proof instructions. Their types still expand into the same finite grammar. See [remaining differences with Lean](#remaining-differences-with-lean) for the limits of this comparison.

There are two different products in the [well-founded model](INNER.md). A proof of ∀ x:A. P(x) is a witness of a proposition. A mathematical function is a code for its graph. Separating them lets the first product quantify over arbitrarily large domains. The second product computes with arbitrary data. Neither adds a constructor or a rule to the universe checker.

## Trying the compiler

```lean
import ProofSTT.Foundation.Universe.Calculus.Export
open ProofSTT.Foundation.Universe Calculus Calculus.Examples

def proofId := polyId (Nat.le_refl 0)
def dataId := polyId (Nat.le_refl 1)

example : proofId.certificate.check := proofId.accepted
example : dataId.typeCert.check := dataId.type_checked

#eval (proofId.regular.1, dataId.regular.1)
#eval (unpack (.atom "ok")).certificate.check
```

The result sorts are 0 and 2. In the first example the entire function type is a proposition. In the second, the outer argument ranges over the first universe of data types. The function space lies in the next universe. Each derivation constructs separate streams proving the typing judgment and the formation of its type.

```sh
lake build foundation
f=.lake/build/bin/foundation
"$f" --example proofId --universes | elixir elixir/foundation.exs --universes
"$f" --example dataIdType --universes | "$f" --universes
elixir elixir/universes.exs prop | "$f" --universes
lake env lean -DwarningAsError=true --run tests/Calculus.lean
```

## What the sorts mean

[Hierarchy.lean](ProofSTT/Foundation/Universe/Sorts/Hierarchy.lean) defines `sort 0` as the type of codes for subsets of the truth singleton, `𝒫({[]})`. It has exactly [two distinct elements](ProofSTT/Foundation/Universe/Sorts/Propositions.lean), the codes of ∅ and {[]}. At positive indices `sort (i+1)` is the cumulative universe Uᵢ. A set A belongs to a sort when its code is a point in that sort. This requires a code to exist.

* `Sorts.formation` proves that `sort i` has a code in `sort j` exactly when i < j and the host supports height i. In particular no sort is an element of itself.
* `Sorts.sub` proves cumulativity. A code can be viewed at a higher sort. Its decoding stays the same.
* `Sorts.irrelevant` and `Sorts.prop_ext_code` prove proof irrelevance and extensional equality of codes of equivalent propositions. The truth witness is always []. A certificate must still establish its membership.

For a family B in sort j over a domain A in sort i, [Products.lean](ProofSTT/Foundation/Universe/Sorts/Products.lean) uses the **indicated result sort** to choose a representation.

| Result sort j | Product | Abstraction and application | Sort of product |
| --- | --- | --- | --- |
| 0 | `every A B`, the derived universal quantifier | Both erase to {[]} | 0 |
| j > 0 | `piTy A B`, the full space of sections | Build and evaluate graphs | max(i,j) |

The two branches validate introduction, application, β, η and function extensionality. A dependent sum stores both components, even when both are proofs. Its sort is max(1,i,j).

The annotation matters if one raises a proposition to a data sort before making a product. For proposition-valued B, the [graph space](ProofSTT/Foundation/Universe/Sorts/Graphs.lean) has a point exactly when A is small and ∀ x:A. B(x). The two products have disjoint representations. [Conversion.lean](ProofSTT/Foundation/Universe/Sorts/Conversion.lean) constructs mutually inverse maps exactly when the truth of the universal proposition implies smallness of A. For the entire carrier with constant true body, the universal proposition holds but the graph space is empty. Silently changing the annotation would be unsound.

## Equality, dependent elimination and information loss

[Identity.lean](ProofSTT/Foundation/Universe/Sorts/Identity.lean) compares three tests on points. The direct definition is inhabitation of the intersection of their singletons. Quantifying over arbitrary subsets gives the same answer. Quantifying over graph-coded predicates A → Prop gives equality **or** failure of smallness of A. The latter case is vacuous because there are no such graphs. Every type formed in a sort is small, so the three agree there.

[Elimination.lean](ProofSTT/Foundation/Universe/Sorts/Elimination.lean) proves J for a motive with two free variables, the endpoint and the equality witness. The source rule checks the motive in that context. Its proof replaces equal endpoints, then uses proof irrelevance in the witness position.

Mere existence `‖A‖` erases the original witness. A proposed branch t(x) factors through this erasure with its computation rule **if and only if** its result is independent of the witness. `Sorts.factor_iff` proves both directions. The term `⋃ x:A. t(x)` computes that common result. Proof branches agree automatically. Recovering x itself with this law works exactly when A has at most one element, by `Sorts.recover_iff`. This prevents a false computation rule that would extract every original witness from [].

## From a source tree to a checkable statement

[Expressions](ProofSTT/Foundation/Universe/Calculus/Syntax.lean) use de Bruijn indices. A term denotes a singleton when it is well typed. A type term denotes its code. Decoding it uses the derived `readSet`. For a source expression t, write ⟨t⟩ for its translation and El(t) for the decoding of that translation.

| [Source judgment](ProofSTT/Foundation/Universe/Calculus/Rules.lean) | Target proposition |
| --- | --- |
| `form A i` | ⟨A⟩ is a point of sort i |
| `typed t A` | ⟨t⟩ is a point of El(A) |
| `convert x y` | ⟨x⟩ and ⟨y⟩ include one another |
| `constant A t` | ⟨t⟩ has the same value at every two witnesses from El(A) |
| `respects A R t` | ⟨t⟩ agrees on pairs of elements of El(A) related by El(R) |

The translation [commutes with substitution](ProofSTT/Foundation/Universe/Calculus/Binding.lean). [Source scope](ProofSTT/Foundation/Universe/Calculus/Scope.lean) checks erased subexpressions too. Every source rule has an explicit, finite derivation. The [compiler](ProofSTT/Foundation/Universe/Calculus/Compile.lean) produces ordinary `--universes` certificates. Its [sequent library](ProofSTT/Foundation/Universe/Sorts/Proof/Steps.lean) uses cut to reuse evidence. No new trusted conversion step is required.

* `Deriv.accepted` proves replay for every closed derivation. `Deriv.closed` proves its interpretation in every host meeting the recorded size premises. `Deriv.consistent` excludes closed inhabitants of the empty type at every supported height.
* [Regularity](ProofSTT/Foundation/Universe/Calculus/Formation.lean) computes a result sort and a second certificate for the type itself. `Deriv.typed_sound` proves the two conclusions together.
* [Examples](ProofSTT/Foundation/Universe/Calculus/Examples.lean) include polymorphic identity at any supported sort, its specialization and application, a package Σ A:Sort 1. A, conversion of the second projection, a proof-dependent motive and a constant data branch through mere existence.
* [Elixir](elixir/lib/proof_stt/foundation/calculus.ex) translates source judgments and checks the requested conclusion and size header. It also builds several proofs independently. [Differential tests](elixir/test/universes.exs) compare both translations and both replay algorithms. A portable proof certifies its **translated claim**. Multiple raw terms can translate to the same claim after erasure.

The [core interface](ProofSTT/Foundation/Universe/Calculus/Core.lean) lets an expression `E.core t` refer to any finite term t of the algebra. The rule `expand` equates a scoped expression with its own translation. Importing formation, typing or equality from the core requires a proof stream checked against the exact goal. A Lean predicate or an unchecked name cannot occupy this slot.

## Quotients

Let R be any type of pairs. For x in a small type A, intersect A with all sets that contain x and agree on both ends of each edge of R inside A. This is the [class of x](ProofSTT/Foundation/Universe/Quotients/Classes.lean). Box that class to obtain a single point. The quotient is the indexed union of these points over x in A.

[`Quotients.exactness`](ProofSTT/Foundation/Universe/Quotients/Laws.lean) says that two such points are equal exactly when a finite zigzag of edges connects the representatives inside A. This works even if R is asymmetric or contains pairs outside A. A quotient of a type in sort i is formed in sort max(1,i).

The [dependent eliminator](ProofSTT/Foundation/Universe/Quotients/Elimination.lean) takes a class q, a motive B(q) and a branch t(x) in B([x]). It computes `⋃ x:readSet(q). t(x)`. Agreement on generating edges suffices for agreement on the entire class. The [source rules](ProofSTT/Foundation/Universe/Calculus/Classes.lean) require this evidence for both elimination and computation. `factor_iff` and `unique` prove that agreement is necessary and sufficient for a factorization with this computation law, and the result is unique on the quotient.

In [the example](ProofSTT/Foundation/Universe/Calculus/QuotientExamples.lean) all pairs of proposition codes are related. True and false have distinct codes but the same class. A constant function returning `:ok` descends. Returning the original code would give two different answers for that one class. `ExampleQuotient.reject` rules out **every** proof stream for that proposed respect judgment with the empty header.

```sh
f=.lake/build/bin/foundation
"$f" --example sameClass --universes | elixir elixir/foundation.exs --universes
"$f" --example liftClass --universes | elixir elixir/foundation.exs --universes
elixir elixir/universes.exs quotient | "$f" --universes
```

## Automatic conversion

Consider the goal `[] : (λ A : Sort 1. A) {[]}`. The point has the singleton type `{[]}`. Its expected type is an application. [The elaborator](ProofSTT/Foundation/Universe/Calculus/Auto/Search.lean) checks the abstraction and argument, obtains an equality by β, proves that the expected type forms, and converts the point to that type. No reduction oracle runs in the verifier.

```sh
f=.lake/build/bin/foundation
elixir elixir/calculus.exs | "$f" --derive --universes | elixir elixir/calculus.exs check
elixir elixir/calculus.exs | "$f" --derive --universes --type | elixir elixir/calculus.exs check-type
elixir elixir/calculus.exs vector | "$f" --derive --universes | elixir elixir/calculus.exs check-vector
lake env lean -DwarningAsError=true --run tests/Conversion.lean
```

`--derive --universes` reads a JSON object with `height`, `fuel`, `goal` and optionally `equations`. [`Wire.query`](elixir/lib/proof_stt/wire.ex) builds one. Height selects the universe header. Fuel bounds recursive search depth. The default output is a proof of the translated goal. For a typing question, `--type` returns the formation certificate instead. Exit 1 with `unresolved` means search did not construct a proof within these parameters. Exit 2 indicates a malformed query.

* Type synthesis uses [syntactic guesses](ProofSTT/Foundation/Universe/Calculus/Auto/Hints.lean) and [checking against expected types](ProofSTT/Foundation/Universe/Calculus/Auto/Typing.lean). A returned proof justifies each guess it uses.
* [Conversion](ProofSTT/Foundation/Universe/Calculus/Auto/Context.lean) tests scoped syntactic equality, tries a step on the left, then tries the right if the left cannot step. [Built-in steps](ProofSTT/Foundation/Universe/Calculus/Auto/Redex.lean) include function β and η, pair projections and η, quotient computation with agreement evidence, and elimination of a truncated singleton. The search can descend into subterms, including binder bodies.
* At each expression, after built-in computation and before descent, [supplied equations](ProofSTT/Foundation/Universe/Calculus/Auto/Equations.lean) can rewrite an exact match. Each has `lhs`, `rhs` and `proof`. The proof must replay at the current depth, context and height against those endpoints. The vector command above uses a checked index equation under a pair. [The declaration tests](tests/Declarations.lean) also rewrite a recursor application with its constructor equation. A changed conclusion or truncated proof cannot authorize that rewrite.
* `Auto.derived`, `Auto.accepted` and `Auto.sound` link successful synthesis to source derivation, replay and semantics under the size premise. `Auto.checked` checks both certificates returned by `Auto.certify`. Equating two scoped expressions by itself proves no typing judgment.

## Remaining differences with Lean

| Topic | What this implementation establishes | What remains different or open |
| --- | --- | --- |
| Equality and computation | Equality is extensional. Evidence can turn a proof of equality into conversion. The bounded elaborator emits explicit equations. | [Lean's definitional equality](https://lean-lang.org/doc/reference/latest/The-Type-System/) has its own computational rules. Here proof search can fail on equal terms. There is no completeness, confluence or normalization theorem for search with arbitrary proved equations. |
| Propositions | Classical truth values use exactly two codes. Proofs erase, while dependent sums retain witnesses. | This model does not reconstruct the syntax or the elimination discipline of all Lean proofs. Mathematical functions are extensional graphs. Executable programs are separate closure values. |
| Universes | Data sorts are cumulative. A certificate carries a concrete height h. Semantic soundness at positive heights depends on [`Supports h`](INNER.md). | The implementation lacks [universe parameters on declarations](https://lean-lang.org/doc/reference/latest/The-Type-System/Universes/) and inference of symbolic level constraints. Iterating a construction at each fixed height is weaker than a verified translation of polymorphic declarations. |
| Inductive families | [Strictly positive indexed declarations](DECLARATIONS.md) support dependent fields, arbitrary small branching, induction, recursion and computation. | The interface expects an explicit signature and branch proofs. It has no general translation from [Lean inductive syntax](https://lean-lang.org/doc/reference/latest/The-Type-System/Inductive-Types/), including mutual and nested declarations, or pattern compiler. |
| Quotients | Classes and descent are defined in the type algebra. A proof instruction checks the premises for each use. | [Lean's primitive quotient](https://lean-lang.org/doc/reference/latest/The-Type-System/Quotients/) has its own computation rule. This calculus establishes an explicit equality with the result on a representative. |
| Development environment | Lean terms and a small JSON interface construct certificates. Elixir checks them independently. | A general elaborator with metavariables, implicit arguments, type classes, tactics and a substantial mathematical library is outside this prototype. |
| Verification | [The soundness proof](ProofSTT/Foundation/Universe/Kernel.lean) covers decoded Lean proof streams. Closed source derivations also have a verified compiler. | Agreement of the JSON parsers and handwritten Elixir implementation is tested differentially. The Elixir check of an erased claim does not reconstruct a particular source derivation. |

Taken together these are relative soundness and expressiveness results. A proof-preserving translation of all Lean declarations, or a comparison of the consistency strengths of the two systems, remains open.
