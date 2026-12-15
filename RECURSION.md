# From dependent recursion to a theorem about map

The [ranked proof assistant](UNIVERSES.md) can define types by recursion on a value. One example is Vec(A,n), the type of lists of exactly n elements of A. The `mapLength` proof checks the following statement for the actual closure implementing map in the machine.

```text
∀ A B. ∀ n : ℕ.
  {map} ⊆ (A →ₜ B) →ₜ (Vec(A,n) →ₜ Vec(B,n))
```

All three arrows require successful termination. In particular A can be empty, n can be zero, and A and B can contain other closures. [Map.run](ProofSTT/Foundation/Map/Length.lean) extracts a single resulting closure g for every f : A →ₜ B. The same g works at **every length** by determinism.

## Replay the evidence

```sh
lake build foundation
f=.lake/build/bin/foundation
elixir elixir/pointwise.exs | "$f"
"$f" --example pointwiseMap | elixir elixir/foundation.exs
"$f" --example natRec --levels --shared | "$f" --levels
"$f" --example natUnique --levels --shared | elixir elixir/foundation.exs --levels
"$f" --example vectorTypes --levels --shared | "$f" --levels
"$f" --example vectorSucc --levels --shared | elixir elixir/foundation.exs --levels
"$f" --example mapLength --levels --shared | elixir elixir/foundation.exs --levels
lake env lean -DwarningAsError=true --run tests/Recursor.lean
```

The last map proof contains 33,731 ranked instructions, three of which import runtime proofs. The ranked checker also replays the imports. `--shared` indexes repeated type expressions in a table. [Cut](ProofSTT/Foundation/Hierarchy/Recursor/Sharing.lean) shares **proofs** of intermediate equalities within the derivation. Neither optimization adds an axiom.

## From induction to a data-valued recursor

Take a family B(n) at any fixed rank j. Give a base term z : B(0) and a step s under the declarations n : ℕ and y : B(n), with result in B(S(n)). In [the syntax](ProofSTT/Foundation/Hierarchy/Recursor/Syntax.lean) the step sees y at index 0 and n at index 1. Its outer parameters remain free. The same construction works for B(n) = Uᵢ with j = i+1, producing a family of type codes.

Let row(n,y) pair the numeral and the result, promoting the numeral to the appropriate rank. Out(R,n) collects all y such that {row(n,y)} ⊆ R. Derive a relation G by a least fixed point.

```text
G = μ R. (⋃ y:z. {row(0,y)})
       ∪ (⋃ n:ℕ. ⋃ y:Out(R,n). ⋃ v:s(n,y). {row(S(n),v)})

rec(z,s) = λ n:ℕ. Out(G,n)
```

* [Positivity](ProofSTT/Foundation/Hierarchy/Recursor/Positive.lean) holds for every step expression. R occurs positively in the row test. The step receives the previous result as a point and cannot inspect the growing relation. [Substitution](ProofSTT/Foundation/Hierarchy/Recursor/Binding.lean) respects both local binders.
* [The two equations](ProofSTT/Foundation/Hierarchy/Recursor/Equations.lean) follow by folding and unfolding G. Inverting a successor row uses injectivity of pairing and separation of zero from a successor. To replace the union over previous results by substitution of Out(G,n), the proof needs that this fiber is a singleton.
* [Induction](ProofSTT/Foundation/Hierarchy/Recursor/Induction.lean) supplies this premise. Its motive says that the fiber is a singleton **and** lies in B(n). This proves existence, uniqueness of the result, and its type together.
* [Formation and computation](ProofSTT/Foundation/Hierarchy/Recursor/Functions.lean) give a term of Π n:ℕ. B(n), with proofs of rec(z,s)(0) = z and rec(z,s)(S(n)) = s(n,rec(z,s)(n)). [Uniqueness](ProofSTT/Foundation/Hierarchy/Recursor/Unique.lean) identifies any other singleton-valued solution with the same mathematical map.
* [Has.natRec](ProofSTT/Foundation/Hierarchy/Recursor/Tarski.lean), `Has.natZero` and `Has.natSucc` derive the corresponding rules in the dependent language. They expand to existing instructions. For `natRec` the example takes B(n) = {n} and s(n,y) = S(y). The `natUnique` certificate identifies the result with the identity map.

[The semantic interpretation](ProofSTT/Foundation/Hierarchy/Recursor/Meaning.lean) also covers empty and many-valued step sets. At a numeral n, the fiber is exactly the set of results of n applications of the step relation to the base set. [The specification](ProofSTT/Foundation/Hierarchy/Recursor/Specification.lean) proves that a typed base and typed step determine a unique solution at every input. These semantic results provide no automatic evidence about a submitted step.

## A type-valued computation

[Vectors](ProofSTT/Foundation/Hierarchy/Recursor/Vectors.lean) chooses the code of the empty-list singleton as the base and the code of A × El(y) as the step. At a higher element rank i, the empty-list marker is the promotion of [] to that rank. Decode the result to obtain a type.

```text
Vec(A,0)     = {[]}
Vec(A,S(n))  = A × Vec(A,n)
```

Both equations have portable proofs. [Length.lean](ProofSTT/Foundation/Hierarchy/Recursor/Length.lean) verifies that a value cannot have two distinct lengths, even with different element types. At runtime rank the union of the fibers over ℕ is exactly the original list type.

## A program with dependent output

A single type R of pairs can specify an arbitrary dependent postcondition P(x) by its fibers. Use a second positive least fixed point L(R) containing the pair ([],[]) and closed under simultaneous extension of the two lists by any pair in R. The [runtime derivation](ProofSTT/Foundation/RelationalMap.lean) proves

```text
∀ A R. {map} ⊆
  Π f:(Π x:A. Out(R,x)). Π xs:List(A). Out(L(R),xs)
```

[Pointwise.lean](ProofSTT/Foundation/Pointwise.lean) proves equivalence with the [original specification](ProofSTT/Programs.lean) that took an external function P : Val → VTy. Given P, choose the relation of pairs (x,y) with y ∈ P(x). Conversely every relation specifies such a P. The closed certificate only quantifies over types. Both [Elixir](elixir/lib/proof_stt/foundation/pointwise.ex) and Lean generate a proof.

## Combining the proofs

Fix A, B and R = ⊤ × B. The [invariant](ProofSTT/Foundation/Map/Invariant.lean) for X and Y requires X ⊆ List(A) and excludes all rows in L(R) whose input belongs to X and whose output lies outside Y.

1. The invariant holds at X = Y = {[]}.
2. If it holds at X and Y, it holds at A × X and B × Y. In a nonempty row, a tail outside X rules out the input. Otherwise the induction hypothesis controls the output tail, and R controls its head.
3. [The program proof](ProofSTT/Foundation/Map/End.lean) converts this invariant to the required total typing of map from X to Y given f : A →ₜ B.

The [ranked construction](ProofSTT/Foundation/Map/Transport.lean) instantiates X and Y with the vector types at n. The two vector equations transport the invariant to zero and successor. [Induction and specialization](ProofSTT/Foundation/Map/Length.lean) finish the proof. No instruction asserts that map preserves length. The tests change the program to discard every head and separately change the output length to S(n). Both altered claims must be rejected.

The recursive function used to **form the types** is an extensional mathematical graph. The function that **processes the lists** is an executable closure with a separate termination proof. The result is a statement about the pure machine used by this project. A correctness theorem for an Elixir compiler or for the BEAM implementation of Enum.map would require additional work.
