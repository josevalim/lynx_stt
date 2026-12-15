# Types as values in the proof assistant

A term can take a type as its first argument and use that type to specify its next argument. Here is the polymorphic identity at any finite rank i.

```text
λ A : Uᵢ. λ x : El(A). x
    ∈ Π A : Uᵢ. Π x : El(A). El(A)
```

[The Lean derivation](ProofSTT/Foundation/Hierarchy/Tarski/Examples.lean) and [the Elixir builder](elixir/tarski.exs) independently produce the same proof at rank i = 1. Both checkers replay all 167 instructions. The mathematical function is a functional relation. An executable closure implementing it at runtime would require a separate realization theorem.

```sh
lake build foundation
f=.lake/build/bin/foundation
elixir elixir/tarski.exs | "$f" --levels
elixir elixir/tarski.exs family | "$f" --levels
elixir elixir/tarski.exs package | "$f" --levels
"$f" --example typeBeta --levels --shared | elixir elixir/foundation.exs --levels
"$f" --example identityElim --levels --shared | elixir elixir/foundation.exs --levels
lake env lean -DwarningAsError=true --run tests/Tarski.lean
```

## What is a universe here?

At rank i, a type A denotes a subset of Dᵢ. A value term x denotes a singleton subset. The [Tarski presentation](ProofSTT/Foundation/Hierarchy/Tarski/Language.lean) distinguishes a type A, its name `code(A)`, and the type `El(c)` read from a name. The syntax is finite. There is no constructor that takes a Lean subset or an arbitrary value above rank zero.

| Object | Rank | Interpretation |
| --- | --- | --- |
| A | i | A subset of Dᵢ |
| code(A) | i+1 | The singleton containing box(A) |
| Uᵢ | i+1 | All boxes of subsets of Dᵢ |
| El(c) | i | Union of the sets named by the boxes in c |
| 𝒫(A) | i+1 | All boxes of subsets of A |
| promote(A,1) | i+1 | The boxes of the singletons of the members of A |
| ↑x | i+1 | The box of the singleton named by x |
| Σ x:A. B(x) | max(i,j) | Pairs of promoted values, with the second component in the fiber at x |
| Π x:A. B(x) | max(i,j)+1 | Boxes of graphs of total sections |

Here B(x) has rank j. Promotion is explicit and can cross any finite number of ranks. [The lifting rules](ProofSTT/Foundation/Hierarchy/Tarski/Cumulative.lean) prove that raising a point and lowering it returns the original point. The converse requires a point of the promoted type. Inclusion of promoted types is provable exactly when the original inclusion is provable. In contrast, an inclusion between two singleton codes gives **equality** of the two lower types.

[Universe rules](ProofSTT/Foundation/Hierarchy/Tarski/Codes.lean) give El(code(A)) = A and code(El(c)) = c for c : Uᵢ. The premise in the second law is essential. For example, decoding all the codes of subsets of A yields their union A. Boxing that union gives just one code. [Power.lean](ProofSTT/Foundation/Hierarchy/Tarski/Power.lean) proves both the union law and the equivalence of proofs of code(B) : 𝒫(A) and B ⊆ A. Quantification over Uᵢ can name arbitrary semantic types, even when no closed expression individually defines them.

## What does a typing proof check?

The [dependent judgment](ProofSTT/Foundation/Hierarchy/Tarski/Judgment.lean) is `Has Γ i t A`. Its compilation requires the following two facts.

1. The type expression naming t contains exactly one point of Dᵢ.
2. That singleton is included in A.

The proof of a proposition P is the special case `Has Γ 0 [] P`. An empty type expression would satisfy every inclusion with it on the left. The singleton premise prevents it from serving as a term. Evidence remains a checked instruction stream even when the value witnessing P is always `[]`.

[Has.sound_open](ProofSTT/Foundation/Hierarchy/Tarski/Compiler.lean) gives an actual point satisfying both conditions in every assignment that satisfies Γ. `Has.accepted` universally closes the context and guarantees successful replay. `Has.conservative` proves that *every* original closed inclusion is derivable in the new presentation exactly when a certificate for it exists in the ranked calculus. The two directions are proof transformations. There is no semantic oracle and no universe-specific extension of the checker.

### Binding and substitution

A [telescope](ProofSTT/Foundation/Hierarchy/Tarski/Context.lean) is an ordered context where each type can refer to all earlier declarations. Each variable brings a singleton and a containment hypothesis into scope. Lookup shifts both facts correctly. `E.compile_bind` and `E.compile_inst` prove commutation with substitution, including under Π, Σ, lambda and the algebra binders.

The [script transformation](ProofSTT/Foundation/Hierarchy/Proof/Instantiation/Replay.lean) also changes open proof streams. It reindexes assumptions, substitutes type expressions in the operands, and tracks fresh variables and assumptions introduced by proof steps. It preserves length when the destination already has the required facts. [Discharge](ProofSTT/Foundation/Hierarchy/Proof/Instantiation/Discharge.lean) uses cut when these facts themselves need proofs. This works even for scripts involving imported execution proofs, arithmetic traces and a mixture of bound ranks.

[Parallel substitution](ProofSTT/Foundation/Hierarchy/Tarski/Substitution.lean) uses this result to specialize dependent contexts. For example, with A : U₀ and x : El(A), first supply the code of the type {[]}, then supply [] with a conversion to El(code({[]})). The type of the second replacement depends on the first. `parallelSubst` checks the resulting reference to the older declaration. The [regression tests](tests/Tarski.lean) also put every ranked example under an additional binder and replay it.

### Equality, families and packages

* [Conversion](ProofSTT/Foundation/Hierarchy/Tarski/Conversion.lean) uses two proven inclusions. Changing the term, changing the type, and transport along an equality are explicit. There is no general test for semantic equality.
* [Identity elimination](ProofSTT/Foundation/Hierarchy/Tarski/Identity.lean) allows the motive to depend on y and on p : x = y. Membership gives p ⊆ {[]}. Singletonhood then gives the reverse inclusion, so the proof object equals []. The proof of x = y transports the endpoint. The diagonal case keeps the original term. The `identityElim` example transports (x,[]) into {y} × {p}. The identity type is extensional and proof-irrelevant.
* [Extensionality](ProofSTT/Foundation/Hierarchy/Tarski/Extensionality.lean) for mathematical functions follows from pointwise equality and η. For pairs it follows from equality of both projections. A closure's identity still includes its code and environment.
* [Family classification](ProofSTT/Foundation/Hierarchy/Tarski/Families.lean) builds x ↦ code(B(x)). Applying the graph at a and decoding gives B(a). The `typeBeta` certificate specializes the function A ↦ code(Π x:El(A). El(A)) and converts both occurrences of El(code({[]})).
* The same file packages t : A as (code(A),t) in Σ A:Uᵢ. El(A). The second projection has the type named by the first. `dependentPack` works under arbitrary type and term parameters, and the unpacking proofs recover the original type and value.

## Computing a family of codes

[Dependent recursion](RECURSION.md) can return a code in Uᵢ. For example, start with the code of the empty-list singleton and map the previous code Y to code(A × El(Y)). Decoding the nth result yields the type of vectors of length n. The [successor proof](ProofSTT/Foundation/Hierarchy/Recursor/Vectors.lean) uses equality transport through decoding. The verifier checks the same sequence of elementary proof rules used for the other universe examples.

## The least rank for a full function space

The Π used by the proof compiler boxes the graph after promoting inputs and outputs to a common rank. This costs one rank above the larger of i and j. A [second encoding](ProofSTT/Foundation/Hierarchy/FunctionRanks/Space.lean) gives an exact semantic bound.

```text
All functions Dᵢ → Dⱼ can be stored in Dₙ   iff   max(i+1, j) ≤ n.
```

[FunctionRanks.cardinal](ProofSTT/Foundation/Hierarchy/FunctionRanks/Exact.lean) proves necessity for **any** injection. Two different outputs let us recover every subset of Dᵢ from a function. Constant functions also embed Dⱼ. Cantor's diagonal argument gives the two lower bounds.

[FunctionRanks.exact](ProofSTT/Foundation/Hierarchy/FunctionRanks/Exact.lean) achieves the bound with a closed type whose binders also stay within n. For n = k+1, promote the argument into Dₖ and the result into Dₖ₊₁. Each result is a tree of boxed sets. [Flatten](ProofSTT/Foundation/Hierarchy/FunctionRanks/Codec.lean) encodes that tree by **one subset** of Dₖ, using tags for the two branches and a marker to distinguish a pair from a leaf. A positive recursive relation performs the conversion. Store each member of this subset alongside the argument in a graph, then box the graph once.

The representation also works for dependent sections. [Application](ProofSTT/Foundation/Hierarchy/FunctionRanks/Maps.lean) takes the fiber of the graph and inverts the tree encoding. The Π definition checks that each application lands in the required fiber and that reconstructing the graph from all its applications returns the same code. The second test excludes junk outside the domain, including for the empty domain. The Lean proofs establish introduction, elimination, β, η and exact correspondence with sections. The portable Π proofs above use the simpler original representation.

For example, the set of all sequences of reals has a representation at the rank of the reals themselves. A map taking an arbitrary real to a Boolean can encode any collection of reals, and representing all these maps costs another rank. [The regression tests](tests/Orders.lean) also distinguish storing a point from quantifying over a set representing a function.

## Scope of the result

This is a predicatively stratified language of codes with full set quantification at each rank. The computation rules are extensional equations backed by certificates. A derivation can name an arbitrary *semantic* object by a bound variable. A closed term still has to specify its object using finite syntax.

[Cantor's obstruction](ProofSTT/Foundation/Hierarchy/Universes.lean) rules out any encoding of every binary-valued function on Dᵢ by points of Dᵢ. In particular these Uᵢ do not have Lean's same-universe Π rule in general. The proofs establish a specific dependent calculus and its conservativity over the ranked checker. Equivalence with Lean's universes, conversion and general inductive declarations remains open. See [the definability bounds](EXPRESSIVENESS.md) and [the separate limit construction](LIMIT.md). For closure under full dependent functions in a different model see [closed universes](INNER.md).
