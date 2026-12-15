# Could ProofSTT make formalization faster than Lean?

## New evidence from the type algebra

[The current foundation](CLOSURES.md) derives logic, dependent contracts and induction from a closure-based type algebra. At level zero the formal language has a semantic correspondence with full standard second-order arithmetic. Every successive rank [strictly increases definability on the naturals](ProofSTT/Foundation/Hierarchy/Rank/Numeric/Strict.lean). Across all finite levels [the upper and lower bounds coincide](EXPRESSIVENESS.md#what-changes-as-ranks-increase) with standard finite-type arithmetic, both for validity questions and for definability on numerals. [The roadmap](ROADMAP.md) separates semantic results from replayable proofs. Neither a timing advantage nor proof-theoretic parity with Lean follows from these results.

A concrete limitation of the **finite-rank** calculus is [Rank.missing](ProofSTT/Foundation/Hierarchy/Rank/Limit.lean). Lean defines this predicate by interpreting arbitrary finite ranks. Each candidate from that calculus disagrees with it on its own code. The [limit model](LIMIT.md) ranges over all finite levels in one expression. The [well-founded model](INNER.md) goes further and supports smaller universes closed under dependent products. The finite-rank obstruction alone says nothing about a translation into these larger models.

The distinction between two function spaces affects any comparison. Ordinary executable arrows admit divergence. Derived total arrows guarantee results. Higher [mathematical functions](ProofSTT/Foundation/Hierarchy/Relations.lean) are extensional relations, and the full space of maps from a rank to two points cannot always live at that rank. The [dependent calculus](CALCULUS.md) now supports impredicative propositions, cumulative data sorts, equality elimination, quotients and [indexed declarations](DECLARATIONS.md). Its compiler verifies typing and type formation separately. [Remaining differences with Lean](CALCULUS.md#remaining-differences-with-lean) include the scope of automatic conversion, universe parameters and declaration elaboration.

## Work completed in the earlier Lean embedding

**ProofSTT is a working proof assistant prototype embedded in Lean 4.** It uses semantic subtyping for both program verification and mathematical proofs. Lean has verified that every program accepted by the typing rules terminates with a unique result in its declared type, and that every closed proof in the natural-deduction calculus establishes a true proposition under the model.

| Area | Implemented and verified |
| --- | --- |
| [Set-theoretic types](ProofSTT/Core.lean) | Union, intersection, complement, singleton types and subtyping by inclusion. Two decision procedures cover [Boolean laws](ProofSTT/Boolean.lean) and [finite graph arrows](ProofSTT/GraphCheck.lean) under explicit assumptions. |
| [Higher-order programs](ProofSTT/Typing.lean) | An executable evaluator, dependent function contracts and overlapping specifications. A [transfer theorem](ProofSTT/Transfer.lean) shows when graph inclusions justify runtime subtyping. |
| [Mathematical proofs](ProofSTT/Logic.lean) | Explicit proof trees for quantification over values and predicates, equality, refinement and induction. The [mathematical layer](ProofSTT/Families.lean) also supports universe levels, dependent pairs and polymorphic identity. |
| [Recursive types](ProofSTT/Guarded.lean) | Least fixed points for monotone definitions, guarded negative recursion on smaller data and [dependent elimination for indexed trees](ProofSTT/Trees.lean). |
| [Portable certificates](Main.lean) | A JSON command-line checker for program typing, subtype inclusions, natural deduction and arithmetic identities. Lean proves the soundness of the checker on decoded requests. |

Worked proofs include [addition associativity by induction](ProofSTT/Equations.lean), [the identity law for map on lists, including lists of functions](ProofSTT/Programs.lean), and [the impossibility of a universal runtime subtype test](ProofSTT/Boundary.lean). The clean build, regression suite and fresh Lean kernel replay passed. The [README](README.md) gives commands to reproduce these checks.

## What remains to be demonstrated

**The most promising advantage is less work for the person writing a proof.** When a proof depends on combining specifications, narrowing possible inputs or reusing an existing result at a more general type, semantic subtyping can turn those steps into inclusion checks. A solver could then supply the evidence automatically.

The prototype establishes that several such checks are sound. Whether they save time compared with idiomatic Lean remains an experimental question. We have no comparative timings and no proof that an independent ProofSTT calculus could express all of Lean.

The [design notes](DESIGN.md) explain which features still rely on Lean and what an Elixir implementation would require.

## A concrete advantage worth testing

Suppose a library author proves three facts about the same sorting function. Its output is sorted, is a permutation of the input, and has the same length. In proposed notation, each fact gives the function a type.

```text
sort ∈ (xs ∈ List A) → Sorted A
sort ∈ (xs ∈ List A) → PermutationOf xs
sort ∈ (xs ∈ List A) → LengthIs (length xs)
```

A caller needs a sorted permutation. Another needs a list of the original length. With intersection types, each caller can use the relevant part of the combined specification. A later proof that sorting an already sorted list returns that exact list can add a fourth contract on a narrower domain.

The mechanism rests on two laws for deterministic functions that return on every required input.

```text
(A → B) ∩ (A → C) = A → (B ∩ C)
(A → C) ∩ (B → C) = (A ∪ B) → C
```

The first law relies on both guarantees describing the **same result**. The second lets callers use a union of input types. When domains overlap and outputs depend on the input, every applicable guarantee must hold. [`overload` and `dep_split`](ProofSTT/Types.lean) formalize this reasoning. The sorting example is a proposed benchmark. The implemented [`map` example](ProofSTT/Programs.lean) proves a position-by-position guarantee, length preservation and the identity law.

Lean can express the same facts with predicates, structures and lemmas. A Lean library could also automate their combination. The question is whether making this reasoning part of ordinary type checking saves authors and callers enough work to justify the extra machinery. It would still take a proof to establish that sorting preserves permutations.

## Where the design differs

| Task | What semantic subtyping offers | What the prototype establishes |
| --- | --- | --- |
| Reuse a refined value | An integer in Positive ∩ Even satisfies either requirement without changing the integer. | [`Space.coherent`](ProofSTT/Families.lean) proves that different inclusion paths preserve the same datum. Automatic integer reasoning is pending. |
| Narrow a union | If x belongs to A ∪ B ∪ C and two tests exclude A and B, the remaining type is contained in C. | [Boolean reflection](ProofSTT/Boolean.lean) handles the abstract law. The [portable program checker](ProofSTT/Checker.lean) narrows the most recent binding in an empty-list test. |
| Combine overloads | A graph inclusion can justify reusing one closure at another function type. | [`transfer`](ProofSTT/Transfer.lean) proves this direction for an intersection of arrow contracts implying one arrow, given callability. Arbitrary negated graph claims need separate justification. |
| Define recursive refinements | A predicate can refer negatively to itself on smaller data. | [`Parity.agrees_length`](ProofSTT/Guarded.lean) relates a negatively recursive list type to arithmetic parity. Guardedness supplies a decreasing rank. |
| Verify progressively | A program can acquire more specifications without changing its code. | [`Typing.inter` and `Typing.sub`](ProofSTT/Typing.lean) combine and reuse derivations. Automatic discovery of relevant contracts is pending. |

For Elixir, a guard such as `when is_integer(y) and y != 0` suggests a direct route to the refinement Integer ∩ ¬{0}. A division operation could use that fact to discharge its nonzero precondition. A real translation must also account for Elixir's guard semantics, numeric operations, exceptions and other failure modes. The current machine handles a small pure language.

## Where Lean is ahead

Lean already has a general language of dependent terms, a kernel that checks elaborated declarations, and an elaborator that supports interactive proof development. Its type system includes computation rules for inductive types and quotients. The elaborator can insert coercions and run tactics to construct proofs. See the Lean reference on [the type system](https://lean-lang.org/doc/reference/latest/The-Type-System/), [elaboration and kernel checking](https://lean-lang.org/doc/reference/latest/Elaboration-and-Compilation/) and [coercions](https://lean-lang.org/doc/reference/latest/Coercions/).

ProofSTT currently depends on that infrastructure. Three distinctions matter when assessing expressive power.

1. **A model in Lean and an autonomous calculus are different milestones.** [The mathematical layer](ProofSTT/Families.lean) provides universe levels, dependent products and sums, equality elimination and polymorphic identity. [Indexed trees](ProofSTT/Trees.lean) support dependent elimination. Lean supplies the underlying binders, recursion and universe discipline. We have no translation covering general Lean declarations, inductive families or quotients.
2. **The full proof language exceeds the portable fragment.** [Natural deduction](ProofSTT/Logic.lean) permits semantic premises proved in Lean. The [JSON checker](Main.lean) checks explicit certificates for programs, inclusions, quantified propositions and natural-number equations. It lacks a general elaborator, tactic framework and mathematical library comparable to Lean with Mathlib.
3. **Mathematical functions and executable closures have different scopes.** [`Realization.dep_iff`](ProofSTT/Realization.lean) connects a total typed closure to a unique mathematical function on its domain. The same file proves that some mathematical functions cannot be implemented by any closure in the machine. A foundation must specify which terms are executable and what computational guarantees their proofs provide.

### Do we quantify over types?

Yes, at several levels. [`Formula.types`](ProofSTT/Logic.lean) quantifies over all predicates on one carrier. [`Space.polyId`](ProofSTT/Families.lean) quantifies over type codes from a lower universe. Free parameters in [portable certificates](ProofSTT/Certificates.lean) are interpreted universally by the soundness theorem. [Mixed judgments](ProofSTT/Deduction.lean) bind carriers, families, sections and higher-kinded constructors.

There is a further distinction between **giving a type a meaning** and **writing it in portable syntax**. Since a runtime type is a predicate, the Lean embedding can already describe a single closure satisfying every instance of a contract.

```lean
import ProofSTT
open ProofSTT Ty

def preservesEveryType : VTy :=
  fun f => ∀ A : VTy, (A ⇛ A) f

example (f : Val) (h : preservesEveryType f) (x : Val) :
    (Cmd.call f x).Runs x := by
  obtain ⟨y, r, e⟩ := (h (one x)).2 x rfl
  exact (show y = x from e) ▸ r
```

Choosing the singleton {x} forces the result to be x. This argument uses the full space of predicates, including singletons. It demonstrates a useful consequence of type quantification without establishing a general parametricity theorem.

The [portable language](ProofSTT/Code.lean) now has local type quantifiers that can occur inside intersections, complements and higher-order arguments. On the fixed runtime carrier their semantics is

```text
∀ A. T(A) = ⋂ A. T(A)
∃ A. T(A) = ⋃ A. T(A)
```

The universal rule checks one erased program under a fresh predicate parameter. Determinism identifies its result across instantiations. Existential elimination in the portable logic keeps the witness scoped to the proof. [Mathematical packages](ProofSTT/Mathematics.lean) can retain a witness as data. See the [roadmap](ROADMAP.md) for checked examples and limits.

## What could actually be faster?

| Cost | Why it might fall | Why it might rise |
| --- | --- | --- |
| Human time | Fewer explicit inclusion proofs, representation changes and repetitive branch arguments | More annotations, unfamiliar failures or difficult subtype goals |
| Proof search and elaboration | Specialized solvers can share intermediate results across related queries | Normalization, branching and failed solver attempts can dominate |
| Verification | A small certificate may be cheaper to check than rediscovering the proof | Large certificates or expensive reduction can make replay slow |

For example, after establishing A ⊆ B, a solver can justify A ∩ C ⊆ B and A ∩ C ∩ D ⊆ B by projection and transitivity. Workloads with many related refinements could benefit from shared representations and memoization. Duboc's [implementation chapter](thesis-duboc/chapters/09_implementing.tex) and [type representation chapter](thesis-duboc/chapters/10_type_representation.tex) motivate exploring these techniques.

The current [Boolean checker](ProofSTT/Boolean.lean) enumerates all valuations of its atoms. The [graph checker](ProofSTT/GraphCheck.lean) considers every subset of its arrow tests and requires a proof that representative edges cover the possible observations. Both searches are exponential in the number of tests. Their correctness theorems make them useful reference implementations for evaluating faster algorithms.

## Why some proof obligations must remain explicit

For any proposition P, consider the semantic inclusion

```text
Unit ⊆ {u ∈ Unit | P}
```

It holds exactly when P holds. A procedure that settled all such inclusions would settle arbitrary propositions. [`sub_encodes`](ProofSTT/Boundary.lean) proves this equivalence. The same file proves a concrete impossibility result. No total program in the modeled runtime can decide for every callable f whether f applied to itself returns the empty list.

This leaves room for complete algorithms on restricted languages. A practical architecture could combine four components.

1. A static solver decides supported Boolean and structural inclusions.
2. Specialized solvers produce evidence for selected arithmetic and equality obligations.
3. A general proof language lets users establish remaining claims by lemmas and induction.
4. A kernel verifies the evidence regardless of its source.

A solver that exhausts its budget should report an unresolved obligation. A counterexample or a proof of failure is needed to conclude that an inclusion is false.

## Research priorities

1. **Measure quantified subtyping.** The portable language now supports local quantified types. Evaluate proof search, certificate size and replay costs under nested binders and complement.
2. **Extend the common core.** Test which dependent eliminators require additional proof-relevant data beyond inclusion evidence.
3. **Measure expressive power by translation.** Specify a fragment of Lean whose declarations can be translated to the [source calculus](CALCULUS.md). Prove preservation of typing, substitution and computation for the fragment. Record where explicit evidence is needed. A one-way translation alone would leave questions about equivalence open.
4. **Build automation and measure it.** Use the verified checkers as references for optimized solvers. Track both the cost of generating evidence and the cost of replaying it.
5. **Check the independent verifier.** Establish a formal correspondence between the Elixir and Lean checkers on decoded certificates. Account for parsing separately.

## A fair comparison with Lean

Start with `map identity`, list reversal, sorting, finite-map lookup and a guarded numeric function. Add indexed trees, arithmetic induction and algebraic structures to test whether any gains extend beyond structural subtyping.

For each task, agree on the statement, input domain, equality and termination requirements first. Compare idiomatic Lean with appropriate libraries and automation against ProofSTT. Include a third baseline using a Lean library or tactic that implements the same inclusion reasoning. This separates benefits of the algorithm from benefits of making it part of the type system.

Record active authoring time, manually supplied proof steps, unresolved obligations, elaboration time, certificate size, kernel replay time and peak memory. Include the cost of reusable infrastructure separately. Run cold and warm builds on the same machine with pinned versions. Change one precondition and measure the work required to repair downstream proofs. Report unsupported tasks and timeouts alongside successes.

**The strongest early result would be lower authoring and maintenance effort for equivalent verified claims.** If the Lean tactic baseline captures most of the benefit, that would favor delivering the solver as a library. If integrating semantic subtyping also reduces annotations and proof repairs across callers, that would be evidence for a new language design.
