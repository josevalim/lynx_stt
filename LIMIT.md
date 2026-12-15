# One algebra that ranges over all finite levels

A result of the [finite-rank experiment](EXPRESSIVENESS.md) raises a question. Every additional level defines more sets of natural numbers. How much does it help to put the **rank variable itself** inside a type?

[ProofSTT.Foundation.Omega](ProofSTT/Foundation/Omega.lean) is a separate experiment. It can define one truth set for inclusions at all finite levels. It defines a single set of natural numbers beyond **all** parameter-free finite-type arithmetic formulas. Its own truth set is still out of reach.

The [next model](INNER.md) gives every subset of Ω a name. It defines a single truth set for all Ω inclusions and supports full dependent products inside smaller universes.

## Try it

Run `lake build` first. Choose `--omega` for the limit checker.

```sh
f=.lake/build/bin/foundation
"$f" --list --omega
"$f" --example tower --omega | elixir elixir/foundation.exs --omega
"$f" --example eta --omega | "$f" --omega
elixir elixir/omega.exs | "$f" --omega
elixir elixir/omega.exs quote | "$f" --omega
```

* `tower` proves that the universe of types at n has a code in the universe at n+1, for **every** finite n.
* `identity`, also the default Elixir example, proves that λx.x is in the full space of maps from A to A for every n and every A restricted to level n. The script introduces a fresh numeral and an arbitrary set.
* `eta` reabstracts the identity map, with a proof of its type. `beta`, `apply` and `ext` check evaluation, application typing and extensionality.
* `quote` in the Elixir demo constructs a lower-rank Cantor proof and uses it to prove that a particular syntax tree belongs to the truth set.

## What changes at the limit

The [domain](ProofSTT/Foundation/Omega/Domain.lean) contains a disjoint copy of every finite domain Dᵢ, keeping the pairing operation of each copy. It also contains mixed pairs. For example, an environment can pair a code for a set of reals with a runtime value. The leaves are the runtime values other than pairs, and the codes boxᵢ(X) of arbitrary subsets X of Dᵢ. A pair's height is the maximum of the two heights. Membership in a boxed set strictly decreases height. `founded` and `no_self` prove well-foundedness and exclude self-membership.

In the [syntax](ProofSTT/Foundation/Omega/Syntax.lean) the two binders range over all objects and over all subsets of the limit domain respectively. The complement is relative to that whole domain. Arrows live on the runtime component, using ordinary closure behavior there. Mathematical functions on other objects use relations.

For the first presentation, one box operation takes the section of a type A at every finite level.

```text
sliceᵢ(A)  = { x ∈ Dᵢ | embedᵢ(x) ∈ A }
boxes(A)   = { boxᵢ(sliceᵢ(A)) | i ∈ ℕ }
```

Even `boxes(⊥)` has one element at every successor level. No component sees a mixed pair whose leaves have different ranks. [Check.boxes_iff](ProofSTT/Foundation/Omega/Derived.lean) characterizes inclusion of boxes as equality on every finite slice. Using that to conclude A ⊆ B requires a separate premise that A consists of finite-level objects.

### Deriving the rank selector

* Removing one homogeneous object x from ⊤ changes exactly one box. Subtract the new family of boxes from the old to obtain its marker. Two homogeneous points have the same rank exactly when their markers intersect. The [definitions](ProofSTT/Foundation/Omega/Levels.lean) start with the peers of `[]` and move to the peers of the marker to identify the next rank.
* [A positive recursive type](ProofSTT/Foundation/Omega/Ladder.lean) relates zero to every runtime value. From a pair (n,x), it generates (n+1,y) for every y one level above x. Leastness excludes extra pairs. Its projection yields the numeral type, and its fiber at n gives the entire domain Dₙ.
* [The box at one rank](ProofSTT/Foundation/Omega/Operations.lean) is the intersection of `boxes(A)` with the next domain. It is a singleton. [Decoding](ProofSTT/Foundation/Omega/Universe.lean) quantifies over candidate sets and compares their boxes. For a known rank, decoding a box returns A restricted to that rank.

There is no rank-test primitive, recursion opcode in the term grammar, or host-language function stored in an expression. Recursion uses [the derived intersection of pre-fixed points](ProofSTT/Foundation/Omega/Recursion.lean). Checking positivity treats boxes as invariant and ordinary arrows as contravariant in their inputs.

### Dependent types and a size obstruction

[Sections](ProofSTT/Foundation/Omega/Sections.lean) constructs dependent sums at the selected rank i. A dependent product is the space of boxed single-valued total relations and lives at i+1. `pi_full` proves that every mathematical section occurs. [Computation](ProofSTT/Foundation/Omega/Computation.lean) proves introduction, elimination, β, η and pointwise extensionality. Rank annotations can refer to a bound numeral in each of these rules.

There is a difference between two forms of universal quantification.

| Mathematical request | Result |
| --- | --- |
| For every n, choose any single type at level n. | Quantify over values in the universe at n. |
| Quantify over a whole simultaneous choice Xₙ ⊆ Dₙ at every n. | Quantify over a relation represented by a type. |
| Assign a distinct limit value to each such simultaneous choice. | Impossible, even allowing arbitrary encodings. |

[Size.encode_inj](ProofSTT/Foundation/Omega/Size.lean) encodes every object, including a mixed tree, at a sufficiently high finite level. A sequence of subsets can therefore encode any subset of the entire limit domain. Cantor diagonalization rules out an enumeration by limit values. [Families.claim](ProofSTT/Foundation/Omega/Families.lean) expresses the obstruction as a closed inclusion proposition. For every table with rows indexed by values, there is a family that is missing from every row. `Families.separation` is a Lean proof of this semantic theorem.

## One truth set for all lower levels

[Translation](ProofSTT/Foundation/Omega/Translate.lean) preserves and reflects open inclusions. `translate_eval` works simultaneously at all result levels. To restrict value and type quantification to Dᵢ, it uses the selector and an inclusion condition. Intersect the answer with Dᵢ to obtain `atRank i t`.

The following construction goes further. It uses **one finite expression**, independent of the term and of any rank bound.

1. Store the environment as a mixed list of boxes. Each binding needs just one finite-level box. The runtime quotation of the expression includes the levels of its binders.
2. Use a single relation with entries (environment, code, result). The [equations](ProofSTT/Foundation/Omega/Equations.lean) for each tag have a solution. All solutions agree on terms in every stack produced by the binders.
3. [Express the equations](ProofSTT/Foundation/Omega/Laws.lean) by Boolean operations, equality, indexed union, type quantification, pairing, the ordinary arrow and boxes. The selector makes the binder equations uniform in the rank.
4. Existentially quantify over the table. [uniform_code](ProofSTT/Foundation/Omega/Interpreter.lean) recovers the interpretation of every finite expression. `reflects_subtyping` gives the exact truth condition for each well-scoped closed inclusion, with no bound on its ranks.

This is strong enough for a [strict separation on ℕ](ProofSTT/Foundation/Omega/Strict.lean). Use the existing rank-preserving encoding to turn any proposed lower definition into one using only serializable syntax. The limit's `diagonal` recognizes the serial numbers of codes whose lower interpretation contains the code itself. Negate the proposed definition after reading the serial number of the input. The resulting lower expression disagrees at the serial number of its own code. `beyond_ranks` and `beyond_finite_types` prove strictness.

There is still a [ceiling](ProofSTT/Foundation/Omega/Ceiling.lean). Number the limit expressions in Lean. Include n when no closed expression numbered n contains its own numeral. `Ceiling.beyond_limit` proves that this particular subset of ℕ has no closed limit definition. `Ceiling.no_inclusion_test` rules out an internal truth set for all closed inclusions of the limit language itself, under the displayed quotation. These results concern parameter-free definability. They establish no equivalence of proof-theoretic strength with Lean.

## Evidence

[Lean replay](ProofSTT/Foundation/Omega/Kernel.lean) checks every generated goal, including its scope and assumptions. The [independent Elixir implementation](elixir/lib/proof_stt/foundation/omega.ex) reconstructs the expanded goals. Every universe and function rule needs a proof that its index is a single numeral. The [bridge](ProofSTT/Foundation/Omega/Bridge.lean) can prove a translated inclusion or the membership of its quote in the truth set. Both paths replay the entire lower-rank proof and compare the actual endpoints. `Certificate.direct_iff` and `Certificate.quote_iff` show that each conversion preserves and reflects acceptance.

[Lean regressions](tests/Omega.lean) and [cross-implementation tests](elixir/test/omega.exs) cover invalid proofs of true claims, malformed rank evidence, substitution under boxes, and the mixed-pair obstruction. The handwritten Elixir implementation and JSON parsers remain outside the Lean soundness theorem.

## Can we remove the box constructor?

**Yes for validity and numerical definitions, with the larger domain and full subset quantification retained.** A separate result rules out defining any particular single abstract box that way. These two answers address different requirements.

[The translation](ProofSTT/Foundation/Omega/Reduction/Syntax.lean) quantifies over two relations. The first relates numerals to their levels. The second relates abstract names to their elements. A finite list of conditions asks for the following properties.

* The first level is the runtime component. A point x belongs to it exactly when some callable fails the arrow {x} → ⊥. A constant closure witnesses this for runtime inputs. Outside that component the rank-zero input restriction is empty.
* Each leaf belongs to a level. Levels are disjoint. A pair belongs to a level exactly when both components do.
* A leaf at level i+1 can name only elements of level i. Every subset of level i has exactly one such name.

These are [object-language formulas](ProofSTT/Foundation/Omega/Reduction/Laws.lean). The original interpretation witnesses consistency. Conversely, [any solution](ProofSTT/Foundation/Omega/Reduction/Permutation.lean) differs from it by a permutation of the abstract labels fixing the runtime values and preserving pairs. Full quantification over subsets matters for this conclusion.

Under a given solution, replace boxing A by collecting, for each i, the unique name of the restriction of A to level i. The [transport theorem](ProofSTT/Foundation/Omega/Reduction/Translate.lean) handles both binders, mixed pairs, ordinary arrows and free variables. For an inclusion, require it under every solution. For a closed numerical definition, pick any solution. All solutions agree on runtime values.

[Reduction.expressible_iff](ProofSTT/Foundation/Omega/Reduction/Eliminate.lean) gives an exact criterion for preserving the denotation of a type on **all** objects and assignments. A box-free expression exists exactly when relabeling the arguments relabels the output in the same way, for every permutation fixing runtime values and preserving pairs. [Swapping each box with the box of its complement](ProofSTT/Foundation/Omega/Reduction/Boundary.lean) refutes that criterion for any fixed box. Relabeling does preserve numerical output for closed expressions.

The two checkers support both directions of [proof conversion](ProofSTT/Foundation/Omega/Presentation.lean). `Certificate.provable_iff` proves that one statement has evidence exactly when the other does. The converted endpoints contain no boxes. The premise and the imported proof can still mention them. Both directions check the premise without local assumptions, since an assumption can depend on the old labeling.

```sh
f=.lake/build/bin/foundation
"$f" --example tower --omega | "$f" --without-boxes | "$f" --omega
```

The cost of this reduction includes the larger semantic domain. Interpreting the same grammar only on countable executable values would bring back the second-order arithmetic bound.

## Six forms suffice for numerical definitions

Keep the same domain and all its subsets. [Small](ProofSTT/Foundation/Omega/Pure/Small.lean) is a second presentation using only

```text
s ::= Xᵢ | s ∩ s | ¬s | s × s | ∀ X. s | E(s)

E(A) = ⋃ x:A. ⊤
```

The last expression has a constant body. It returns the whole domain if A is inhabited and the empty set otherwise. There are no literal values. The empty type is ∀ X. X. The complement of ⊤ × ⊤ gives the set of all leaves.

[Small.numerical](ProofSTT/Foundation/Omega/Pure/Anonymous.lean) proves that the six forms and the full limit grammar define exactly the same subsets of ℕ, using membership of unary numerals in closed types on both sides. [Small.validity](ProofSTT/Foundation/Omega/Pure/Validity.lean) gives a uniform translation of open inclusions valid under every assignment. The new inclusion has all leaves on its left. This does not imply equality of the original and translated denotations throughout the domain. For instance, every closed term of this smaller grammar is invariant under exchanges of leaves and cannot distinguish an identity closure from an atom.

The reduction uses the following steps.

1. Eliminate boxes using the two bound relations above.
2. [Code runtime trees by numbers](ProofSTT/Foundation/Omega/Pure/Names.lean), including the bodies and captured environments of closures. Give every abstract box a distinct anonymous non-pair leaf other than the one for zero. [A bijection in the metatheory](ProofSTT/Foundation/Omega/Pure/Labels.lean) justifies using every such leaf. A mixed pair has a separate tag that distinguishes it from a number.
3. [Build addition and multiplication](ProofSTT/Foundation/Omega/Pure/Arithmetic.lean) as positive recursive relations. [Compile arithmetic](ProofSTT/Foundation/Omega/Pure/Formula.lean) and [reuse the numerical description of ordinary arrows](ProofSTT/Foundation/Omega/Pure/Runtime.lean). This preserves the successful runs and errors tested by the arrow, including unbounded quantification over evaluation budgets.
4. [Define the range of the code](ProofSTT/Foundation/Omega/Pure/Carrier.lean) by another least fixed point. [Restrict complement and quantified sets to that range](ProofSTT/Foundation/Omega/Pure/Translate.lean). The proof works with arbitrary free arguments. [Decode the output](ProofSTT/Foundation/Omega/Pure/Eliminate.lean) on unary numerals.
5. The remaining literal is `[]`. Every unary numeral is either this leaf or a pair with this left component. Quantify over candidate leaves and require the selected one to match the input in that position. For validity, exchanging two leaves transports the assignment, so the test at one leaf for every assignment suffices at every leaf. Use E and type quantification to reconstruct indexed unions by quantifying over nonempty, unsplittable subsets.

The [diagonal separation](ProofSTT/Foundation/Omega/Pure/Anonymous.lean) therefore survives in the smaller grammar. These translations are formal results about semantics. Their expansions can be very large. Only the earlier box conversion and the base constant-body conversion include portable proof conversion.

### What happens if we remove E too?

Even restoring all the other operations of the full language, including arrows, boxes and literals, gives only finite and cofinite sets of unary numerals when indexed union is absent. [The proof](ProofSTT/Foundation/Omega/Local.lean) reduces the entire runtime section of such an expression to a local base type. A small [parity example](ProofSTT/Foundation/Omega/Pure/Parity.lean) separates the languages. With L the leaves and S(A) = L × A, iterate X ↦ L ∪ S(S(X)) from below. The entire least fixed point expands into the six forms by

```text
μF = ∀ X. (E(F(X) ∩ ¬X) ∪ X)
```

On unary numerals this includes exactly the even numbers. See also the [replayable parity proof](EXPRESSIVENESS.md#which-numerical-sets-survive-without-indexed-union).
