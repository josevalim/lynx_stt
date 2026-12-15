# Closed universes inside the type algebra

Can a universe contain the naturals and stay closed under full dependent functions? The [finite ranks](UNIVERSES.md) and their [first limit](LIMIT.md) both have a size obstruction. A larger, well-founded domain gives a **positive relative model**. It supports cumulative universes, full dependent Π and Σ inside each universe, and well-founded trees with arbitrary branching. All these expressions expand into finite type syntax.

The new interpretation lives in [ProofSTT.Foundation.Universe](ProofSTT/Foundation/Universe.lean). Its standalone proof format uses `--universes`. The earlier three interpretations retain their original semantics and verifiers.

```sh
lake build foundation
f=.lake/build/bin/foundation
elixir elixir/universes.exs | "$f" --universes
"$f" --example polyFormation --universes | elixir elixir/foundation.exs --universes
elixir elixir/universes.exs beta | "$f" --universes
```

## Why another model?

The [size theorem](ProofSTT/Foundation/UniverseLimits.lean) applies even to a candidate universe with its own code type I and arbitrary decoding El. It allows unrelated representations for different types. Assume only that the naturals inject into one of the decoded types.

* Closure under binary-valued functions forces the size of the decoded types to exceed every fixed finite rank. Iteration includes a copy of each full powerset in succession.
* Closure under countable products then lets one decoded type hold a tuple selecting a subset at **every** finite rank. The [limit size theorem](ProofSTT/Foundation/Omega/Size.lean) rules out any injection of this space into Ω.
* Full dependent Π implies both closure conditions. No choice of more efficient encoding of a smaller universe with these properties inside those domains can work.

The lower bound concerns full semantic functions. Restricted function collections and executable closures are different questions.

## What changes in the larger model?

For each Lean universe level u, form Vᵤ from [well-founded presentations](ProofSTT/Foundation/Universe/Shape.lean). There are three kinds of objects.

* A leaf holds a non-pair machine value, including any closure and its captured environment.
* An ordered pair holds any two objects.
* A collection has a family of children indexed by a type in Lean `Type u`.

Quotient the presentations by matching leaves, matching pairs componentwise, and matching each collection member in both directions. Enumerating a collection twice or in another order gives the same object. Pairing stays injective. [Runtime embedding](ProofSTT/Foundation/Universe/Runtime.lean) preserves equality of closures. Ordinary arrows use exactly the runtime slice of each argument type. A function over mathematical inputs is a graph, with its own application operation.

Vᵤ lives in Lean `Type (u+1)`. A semantic type is a subset of Vᵤ. The object language is the [same eleven finite constructors](ProofSTT/Foundation/Omega/Syntax.lean) as at Ω. [Evaluation](ProofSTT/Foundation/Universe/Syntax.lean) still interprets type quantification over **all** subsets of Vᵤ. There is no syntax for an arbitrary host type, collection, function or predicate.

Call a subset A small if A is the image of some I in `Type u`. Smallness permits empty, infinite and uncountable collections. The interpretation of the one boxing constructor is

```text
box A = {the unique code of A}    if A is small
box A = ∅                         otherwise
```

[Membership induction](ProofSTT/Foundation/Universe/Induction.lean) gives x ∉ contents(x). Both Vᵤ and the set of all codes are too large to name in Vᵤ. Thus `box ⊤ = box Codes` even though ⊤ and Codes differ. The unboxing rule requires evidence of smallness. This is a material difference from the total lift between successive finite ranks.

[Successor lifting](ProofSTT/Foundation/Universe/Lift.lean) is total. It preserves all existing objects and codes. Every subset A of Vᵤ, even Vᵤ itself, becomes small in Vᵤ₊₁, because its elements form a type in `Type (u+1)`. The new name `boxUp A` is unique. Membership in an arbitrary collection F at the next level is exactly the inclusion `box (higherSet A) ⊆ F`. Cantor diagonalization rules out even an arbitrary injection from Vᵤ₊₁ back into Vᵤ.

## What does the algebra derive?

Write ‖A‖ for the [indexed-union test](CLOSURES.md#3-logic-without-assumptions-about-arrows) and 1 for the singleton containing `[]`. [The macros](ProofSTT/Foundation/Universe/Types.lean) include

```text
Small(A)   = ‖box A‖
Named(U,A) = ‖U ∩ box A‖
Codes      = ∃ X. box X
El(z)      = ∃ X. When(Named(z,X), X)
P(A)       = ∃ X. When([X ⊆ A], box X)
Σ a:A. B   = ⋃ a:A. {a} × B(a)
```

Here ∃ X is the Boolean dual of type quantification. The test in El requires a real witness to membership. `El(box A) = A` for small A. The [runtime region](ProofSTT/Foundation/Universe/Region.lean) is the least pair-closed type containing all non-pair non-code leaves.

A [mathematical function](ProofSTT/Foundation/Universe/Functions.lean) belongs to Π a:A. B(a) if its code names a subset of Σ a:A. B(a) with exactly one result per input. The graph has no rows outside A. Given small A, `full`, `encode_inj`, `beta` and `eta` give a bijection with all dependent sections in Lean. The values of B may lie in a larger universe. If A and all B(a) are small, the entire space is small. This includes the unique empty graph on an empty domain. The [runtime total arrow](CLOSURES.md#4-totality-strictness-and-behavior) on an empty domain still contains all callable closures.

## Which mathematical functions can programs realize?

[The runtime translation](ProofSTT/Foundation/Universe/Program/Translate.lean) preserves and reflects every inclusion, even with free variables. It restricts variables and complement to the runtime region. Restriction is onto all subsets of the machine values, so quantification is still full. `Certificate.program_iff` proves that importing a runtime bundle preserves and reflects acceptance, including any earlier proofs used in that bundle.

For a closure f and input x, define Out(f,x) as the type of all y such that f belongs to ({x} → {y}) ∖ ({x} → ⊥). [The dependent closure contract](ProofSTT/Foundation/Universe/Program/Contract.lean) intersects Fun with this success test for each x in A, using B(x) for the result type. A mathematical input cannot disappear from a totality check. For such an input both ordinary singleton arrows see an empty runtime domain, so their difference is empty.

`Table(f,A) = box (Σ x:A. Out(f,x))` always has a name for a runtime f. Every row is a pair of runtime values, including when A is too big to name. Divergence and failure contribute no rows. [The realization theorem](ProofSTT/Foundation/Universe/Program/Realize.lean) gives

```text
f : Contract(A,B)  ↔  f : Fun  ∧  Table(f,A) : Π x:A. B(x).
```

The callability premise is essential on an empty domain. For a mathematical section m, [the specification theorem](ProofSTT/Foundation/Universe/Program/Specification.lean) proves that a callable f has Table(f,A) = m exactly when each input in A has a successful call yielding the specified answer. This compares the mathematical graphs. Ordinary closure equality still tests code and environment.

Two [portable proofs](ProofSTT/Foundation/Universe/Program/Examples.lean) illustrate the difference.

* `copySpec` replays the runtime proof for a recursive list copy. The singleton postcondition forces its mathematical graph to equal the identity on **all** finite lists of runtime values. `copyCheck` uses this equality and the mathematical identity typing to recover the closure's total contract.
* `noncomputable` constructs the mathematical function on callables sending f to `:ok` if f(f) succeeds with `[]`, and to `[]` otherwise. Its value exists by classical case analysis. [At every candidate closure](ProofSTT/Foundation/Universe/Program/Diagonal.lean), its answer differs from the set of successes there. No program can realize it. The checker uses a proof of disjointness of the two answers and a general diagonal rule. It never runs a timeout test.

```sh
elixir elixir/universes.exs copy | "$f" --universes
"$f" --example noncomputable --universes | elixir elixir/foundation.exs --universes
```

## How can a type express a closed universe?

For U ⊆ Codes, write A ∈ U as shorthand for Named(U,A). A [closed universe](ProofSTT/Foundation/Universe/Closed.lean) contains the runtime type and is closed under subsets, products, power sets and indexed unions. In the union clause both A and every fiber B(a) belong to U. The [object-language formula](ProofSTT/Foundation/Universe/Internal.lean) expresses the family quantifier using a type variable R and the fiber

```text
B(a) = { y | (a,y) ∈ R }.
```

Every family occurs this way. In the metatheory one may take R to contain all pairs with second element in the appropriate fiber. The proofs derive closure under full dependent sums, full dependent functions, unions, runtime arrows and W-types. There is no closure requirement for complements relative to the whole domain. Relative complement inside a small type follows by taking a subset.

Now take the intersection of all closed collections containing a seed S. Quantification over types, inclusion and conditionals suffice to express this intersection. [The tower proofs](ProofSTT/Foundation/Universe/Tower.lean) show that it is itself closed whenever S ⊆ Codes.

```text
U₀     = least(∅)
Uᵢ₊₁   = least(Uᵢ ∪ box Uᵢ)
```

`inner i` is a closed finite term for Uᵢ. We have Uᵢ ⊆ Uᵢ₊₁. If Uᵢ is small, Uᵢ₊₁ also contains its name, so the inclusion is strict. If Uᵢ is too large to name, that step stabilizes. Assuming strictness without checking smallness would be unsound.

The exact criterion `supports_iff` says that a chain of n+1 small closed universes exists precisely when Uₙ is small. Lifting a model by one host level preserves each previously closed collection, including its closure under arbitrary families, and adds space for another one. The proofs `ground`, `Supports.up` and `third` illustrate how to construct a witness for any specified finite height. This uses Lean's own universe hierarchy to justify size. It gives no internal proof that the original countable runtime domain supplies such universes.

[Hereditary universes](STRATA.md) have a well-founded linear order. The larger one names every subset of the smaller domain. A single finite term computes the stage at a variable index, and heredity itself is a formula. These stronger conditions hold at each canonical stage. [Box elimination](STRATA.md#can-we-eliminate-boxes-here) preserves the validity of inclusion questions in this model and exposes the size conditions as part of the translated claim.

## Well-founded trees and computation

For labels A and branch indices B(a), [the type of trees](ProofSTT/Foundation/Universe/W/Syntax.lean) expands to

```text
W(A,B) = μ X. Σ a:A. Π b:B(a). X
```

Both μ and the function space expand away. The step is monotone. [Induction](ProofSTT/Foundation/Universe/W/Tree.lean) gives one hypothesis for every child. To see why W(A,B) stays in the same universe as A and the B(a), consider the table of labels reached by finite paths in a tree. The paths are finite words over the union of the branching types. [The table determines the whole tree](ProofSTT/Foundation/Universe/W/Trace.lean), even when no finite height bound exists. Its code belongs to a small power set. Separate induction shows that each tree singleton is in the universe. Taking the indexed union of the at-most-singleton fibers over the table codes [establishes closure](ProofSTT/Foundation/Universe/W/Closure.lean).

A [dependent recursor](ProofSTT/Foundation/Universe/W/Recursor.lean) is another least fixed point, this time of a relation from trees to results. The step receives the label, the children and a function giving the recursive answer on each branch. If the branch types are small and the step produces exactly one correctly typed output on arbitrary valid inputs, recursion has a unique result at each tree. [The computation theorem](ProofSTT/Foundation/Universe/Check/Compute.lean) substitutes the graph of recursive calls in the step body. The proof checker verifies these step obligations under fresh binders.

The [countable fan](ProofSTT/Foundation/Universe/W/Example.lean) is a closed term whose branch n has depth n. It belongs to the tree type and lies outside every finite approximation. [Following the first branch](ProofSTT/Foundation/Universe/W/Depth.lean) computes 1 at the fan and n on a tree of uniform depth n. Those particular fan results are Lean metatheorems. Portable proofs include tree formation, induction, typing the function returning the root label, and a constructor computation.

## Are more numerical sets definable?

**Yes.** [The translation](ProofSTT/Foundation/Universe/Limit/Translate.lean) preserves and reflects every Ω inclusion under arbitrary assignments. A box at old rank i maps to the ordered pair of i with the name of its contents. This preserves the difference between empty boxes at different ranks. [One finite expression](ProofSTT/Foundation/Universe/Limit/Ladder.lean) recovers all ranks and all mixed pairs.

Every subset of the image of Ω now has a name. Thus one can store a full assignment to the old type variables in a finite stack, including sets that span arbitrarily many ranks. A quantified relation can implement a table of results at stacks and syntax codes. [A solution exists](ProofSTT/Foundation/Universe/Limit/Equations.lean) and [all solutions agree on every genuine code](ProofSTT/Foundation/Universe/Limit/Agreement.lean). The [interpreter](ProofSTT/Foundation/Universe/Limit/Interpreter.lean) tests all closed Ω inclusions.

For a numerical diagonal, code the [six-constructor fragment](LIMIT.md#six-forms-suffice-for-numerical-definitions) by finite trees built from `[]` and pairs. Include n exactly when no such expression numbered n accepts n. If any Ω term defined that subset, some six-constructor term would do so. At its own serial number its answer would equal its negation. [Limit.strict](ProofSTT/Foundation/Universe/Limit/Strict.lean) proves that the same closed expression in every Vᵤ defines one specific subset of ℕ outside Ω.

## What an accepted certificate means

[Lean](ProofSTT/Foundation/Universe/Kernel.lean) and [Elixir](elixir/lib/proof_stt/foundation/universes.ex) check the same finite instructions independently. A certificate carries its expanded endpoints, a proof stream and a list of universe declarations. For height n the declarations must be precisely `inner 0` through `inner (n−1)`. A checker cannot accept a user-supplied arbitrary expression as a small universe.

* With no declarations, `Certificate.sound` applies at any Vᵤ.
* With n declarations the proof uses the assumption `Supports n`. The [header theorem](ProofSTT/Foundation/Universe/Check/Header.lean) identifies that condition with Small(Uₙ₋₁) for n > 0. `Certificate.checked` proves the explicit implication at every host level. `three_levels` discharges the assumption for certificates using at most three declarations in Vᵤ₊₃.
* `Certificate.direct_iff` and `quote_iff` each recheck a full Ω certificate. The quoted form uses the interpreter. Neither path accepts an inclusion on semantic truth alone.

For a concrete example see [polyId](ProofSTT/Foundation/Universe/Scripts.lean). The identity function takes a code X in U₀ and an element x in El(X), then returns x. The companion proof `polyFormation` names the entire space Π X:U₀. El(X) → El(X) in U₁. [The Elixir generator](elixir/lib/proof_stt/foundation/universe_proof.ex) works at any specified finite input level. [Regression tests](tests/Universes.lean) and [differential checks](elixir/test/universes.exs) cover all imports, missing size premises, malformed declarations, invalid induction and proof edits.

The [internal truth construction](HEIGHT.md) also gives an interpreter for any strictly smaller hereditary universe. It explains both the gain in definability and the size premise required for quoting proofs.

[The dependent calculus](CALCULUS.md) defines Prop as the codes of subsets of {[]}. Its proof-valued products can quantify over the entire host. Product formation remains cumulative for data. A compiler emits ordinary universe streams for both typing and type formation. [Quotients](CALCULUS.md#quotients) stay in the carrier's data universe. [Indexed families](DECLARATIONS.md) use the existing W-type bound, with extra constraints on each recursive result's index.

The formal trust result covers decoded Lean proof streams. The handwritten Elixir implementation and the JSON parsers are tested independently. These results establish a classical extensional model relative to Lean. [Automatic conversion](CALCULUS.md#automatic-conversion) produces bounded proofs. The [comparison with Lean](CALCULUS.md#remaining-differences-with-lean) distinguishes this result from a translation of the full language.
