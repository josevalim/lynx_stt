# Which universe does a theorem describe?

The [well-founded model](INNER.md) lets a type name another type. Three questions then arise. Which collections of names are universes? What can a smaller universe see? How much does the ability to name a particular set contribute to logic?

For a concrete proof, run

```sh
lake build foundation
f=.lake/build/bin/foundation
elixir elixir/universes.exs room | "$f" --universes
"$f" --example liftDomain --universes | elixir elixir/foundation.exs --universes
```

The first proof quantifies over **every hereditary universe U and every natural number n**. It says that U's own test for smallness of its nth stage succeeds exactly when U names the external nth stage. The second proof lifts the whole domain of the first universe into the next. It requires one height declaration. Both statements are finite expressions of the same type algebra.

## A universe and its domain

Let U be a collection of codes satisfying the [closure conditions](ProofSTT/Foundation/Universe/Closed.lean). Write A ∈ U for `Named(U,A)`. The type A belongs to U when its name occurs there. Write x ∈ A for ordinary membership of an object.

```text
D(U) = { x | {x} ∈ U } = ⋃ c:U. El(c)
```

[Heredity](ProofSTT/Foundation/Universe/Strata/Domain.lean) adds two conditions. If a pair belongs to D(U), so do both components. If a code lies in D(U), then it belongs to U. These keep a small universe from including just the name of a large object as an unexplained atom. All the [canonical stages](ProofSTT/Foundation/Universe/Strata/Hereditary.lean) are hereditary. No closed U names D(U). Indeed that name would belong to its own contents. No collection U names U either.

The [comparison proof](ProofSTT/Foundation/Universe/Strata/Order.lean) obtains a strong order law for hereditary universes.

```text
U ⊊ V   ⇔   U ∈ V   ⇔   V ⊈ U
U ∈ V   ⇒   every A ⊆ D(U) belongs to V
```

This supplies the total type-to-value lift of the proposal. Once strictness is proved, **every** subset of the smaller domain has a unique name in the larger universe. It includes the smaller domain itself and all subsets that the smaller universe could not name. This quantifies over all semantic subsets, including those with no closed description. The proof uses classical choice, including [comparability by injection](ProofSTT/Foundation/Universe/Size/Comparison.lean).

A useful step in the proof is to find the first difference between two universes. If U has any extra codes, it has a code for a set whose members all lie in D(V) but whose name is missing from V. Otherwise structural induction on objects would show D(U) ⊆ D(V). If both sides had such a missing set, one would inject into the other. Closure under indexed unions of singletons and empty sets then supplies the missing name, a contradiction.

## Successors, induction and limits

Given U, form its successor by closing U ∪ box U under the universe operations. There is no intervening hereditary universe. The [order is well-founded](ProofSTT/Foundation/Universe/Strata/WellOrder.lean) by membership induction on the presentations. Thus a proof at U can use the induction hypothesis at every strictly smaller hereditary V. The [induction rule](ProofSTT/Foundation/Universe/Check/Strata.lean) receives a finite expression P with one bound type variable. Its step checks P(U) under the two hypotheses that U is hereditary and that P(V) holds for each such V named in U. It does not get P(U) as an assumption.

Take U₀ to be the least closed universe. Starting from U₀, [a single term](ProofSTT/Foundation/Universe/Strata/Indices.lean) computes the stage at a variable n. Quantify over a relation R satisfying

```text
row(R,0)   = U₀
row(R,n+1) = successor(row(R,n))
```

Each row is a type. The entire relation is a type variable. This avoids needing a value for the sequence, or even a value for each row. A solution exists and induction shows that all solutions agree on all numeral rows. The least closed universe containing every finite stage is the closure of their indexed union. We call it `limit` here. It lives inside Vᵤ and is distinct in construction from [the earlier domain Ω](LIMIT.md).

[Exhaustion](ProofSTT/Foundation/Universe/Strata/Exhaustion.lean) has a sharp criterion. A hereditary universe is small exactly when it differs from the collection of all codes. If Uₙ₊₁ = Uₙ, then Uₙ already contains **all** codes in that host. Every later stage coincides with it. An infinite strictly increasing tower in one host is not assumed. The object term `unbounded` is true there exactly when every finite step is supported.

## What survives a change of model?

[Relativization](ProofSTT/Foundation/Universe/Strata/Relative.lean) rewrites a finite expression t into `model U t`. It masks variables, complements and boxes by D(U). It restricts type quantification to all subsets of D(U). Every literal and every program already lies in the domain. The restriction on boxes matters even for the type ⊤. A larger host can name D(U). U cannot.

* [Absolute interpretation](ProofSTT/Foundation/Universe/Strata/Absolute.lean) preserves every term on a domain moved to the next Lean universe. This includes open assignments, higher-order arrows, arbitrary type quantifiers and boxes.
* [Nesting](ProofSTT/Foundation/Universe/Strata/Nesting.lean) shows that computing in an inner domain via an intermediate universe agrees with computing directly in the inner domain.
* [Closure](ProofSTT/Foundation/Universe/Strata/Closure.lean) and [heredity](ProofSTT/Foundation/Universe/Strata/Stages.lean) have the same meaning on locally available collections. For arbitrary indexed families, it suffices to represent the rows over the indicated index by a relation in the smaller domain.
* [Internal stages](ProofSTT/Foundation/Universe/Strata/Polymorphism.lean) satisfy Uₙ viewed from U = U ∩ Uₙ. The same holds for the first limit. The interpretation of the height requirement of a proof with n declarations in U is exactly `Room U n`.
* [Raising the host](ProofSTT/Foundation/Universe/Strata/Lifting.lean) preserves Uₙ exactly when the original host supports n steps. It preserves the first limit exactly when every finite step was supported.

There is a distinction between the last two results. One compares evaluations on a **specified old domain**. The other asks whether the expression defining that domain picks the same objects in the larger model.

## Can we eliminate boxes here?

For universal inclusion questions and closed observations on runtime values, **yes**. For naming individual mathematical objects, **no**. The elimination works even though the box in Vᵤ is partial. Its domain of definition has to be recoverable without using it.

Let B(A) consist of positions in a table. A position is a finite word over A and the runtime alphabet paired with a runtime label. A relation R separates objects when the sets of positions they receive are all different. The [size criterion](ProofSTT/Foundation/Universe/Size/Separate.lean) is

```text
A is small ⇔ no R separates all objects using B(A).
```

If A is small, so is the powerset of B(A). An injection of the entire domain into that powerset is impossible. In the other direction, when A is too large to name, every collection's children can be indexed injectively by elements of A. Pair edges and node labels use runtime tags. The table of labels reached by finite paths determines the entire well-founded object. Its construction uses no uniform depth bound. The same argument [works inside each hereditary universe](ProofSTT/Foundation/Universe/Strata/Relative.lean) with the appropriate domain. The [test for smallness](ProofSTT/Foundation/Universe/Size/Syntax.lean) expands to finite syntax without any box.

We can now quantify over a proposed naming relation on the abstract leaves. Require its rows to be small, each small set to have exactly one name, and induction to hold for the resulting collections, pairs and runtime values. [Every presentation](ProofSTT/Foundation/Universe/Reduction/Frame.lean) of this kind gives the same structure up to a permutation fixing runtime values and respecting pairs. [The translation](ProofSTT/Foundation/Universe/Reduction/Eliminate.lean) uses one such relation consistently for the entire query. It preserves and reflects validity for arbitrary open inclusions. For a closed term it preserves membership of each runtime value, including each numeral. In particular the numerical separation from Ω holds without boxes.

There is also an exact criterion for preserving the entire type as a function of its assignment. It must commute with every such permutation, with the permutation applied to the assignment as well. Swapping the name of the empty set with a different name shows why [even that particular singleton](ProofSTT/Foundation/Universe/Reduction/Boundary.lean) is impossible to recover.

```sh
"$f" --example polyId --universes | "$f" --without-boxes --universes |
  elixir elixir/foundation.exs --universes
```

The [certificate transformation](ProofSTT/Foundation/Universe/Check/Presentation.lean) moves the original height requirement into the implication in the conclusion. Both endpoints of the resulting inclusion are box-free and the header is empty. The proof stream still carries the original proof and verifies it. A reverse instruction requires the exact matching claim and declarations. `Certificate.provable_iff` proves equivalence of the existence of explicit proofs under these translations. This result gives no decision procedure for the truth of arbitrary inclusion claims.

[The same elimination works inside every hereditary universe](HEIGHT.md#why-the-gain-holds-already-on-numbers). A strict increase between canonical stages adds a new numerical definition and a truth set for smaller inclusions. The [reflection rules](HEIGHT.md#what-the-proof-stream-checks) require proof of the strict size step.

All these constructions are classical relative models. The theorems impose no equality between a Lean universe and an internal collection of names.
