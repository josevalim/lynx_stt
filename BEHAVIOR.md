# Which equality of programs?

Two closures can have different code or captures, return different closure values, and still agree under every possible use by a program. [Spinners.lean](ProofSTT/Foundation/Behavior/Spinners.lean) gives such a pair and an explicit certificate. The results here concern [this pure machine](ProofSTT/Machine.lean). Changing the observations available to a program can change contextual equivalence.

```sh
f=.lake/build/bin/foundation
"$f" --example contextual | elixir elixir/foundation.exs
elixir elixir/behavior.exs | "$f"
"$f" --example coinduction | "$f"
"$f" --example force | "$f"
```

## Four comparisons

| Expression for singleton arguments | What must agree |
| --- | --- |
| `same(f,g)` | Program representation, including captured values |
| `eqv(graph(f), graph(g))` | Every successful input and its exact returned value |
| `behavioral(f,g)` | Successful graphs and error sets, which also determines divergence |
| `contextual(f,g)` | In any program using the value, whether the program diverges, errors, or succeeds, with successes compared contextually |

The second comparison identifies a program that fails everywhere with one that diverges everywhere. The fourth distinguishes them. The third compares successful results by their representation, which is sometimes stronger than any program test. Only structural equality licenses unrestricted substitution in **types**. A singleton type can always inspect exact representation.

## One ordinary arrow test

For values x and y, write

```text
x ≼ y   iff   ({y} → ⊥) ⊆ ({x} → ⊥)
x ≈ y   iff   ({y} → ⊥) = ({x} → ⊥)
```

The input order is reversed. Every callable that diverges on y must diverge on x. [Behavior.full_abstraction](ProofSTT/Foundation/Behavior/Correspondence.lean) proves that `T.contextual`, the second comparison, holds exactly when **every** expression with any captures diverges in the same cases with x as with y. The expression can discard the variable, duplicate it, apply it, store it or pass it to other closures.

This single observation distinguishes all three effects. For example, after a successful evaluation we can run a diverging continuation. An error bypasses that continuation. [Same.context and Match.success](ProofSTT/Foundation/Behavior/Consequences.lean) prove that related environments preserve errors and divergence in both directions and pair successful results by ≈. For **callable** f and g, [pointwise](ProofSTT/Foundation/Behavior/Exact.lean) also proves the converse. They are contextually equivalent exactly when their calls on every common argument both diverge, both fail, or both succeed with contextually equivalent results.

## A finite proof of an infinite behavior

[The same comparison](ProofSTT/Foundation/Behavior/Syntax.lean) has a second expression in terms of pairs. Take a candidate relation R and require that each pair (x,y) passes the following tests.

1. Both give the same answer to the empty-list test.
2. If y is a nonempty proper list, x is also one, with heads and tails related by R. These are precisely the components the list recursor can observe. It traverses the tail before reading the head.
3. For each argument a, either y(a) fails, x(a) diverges, or both calls return results related by R.

Call the relation of passing pairs F(R). It is positive in R. Its greatest fixed point is defined by a type existential, the dual of the [least fixed point](CLOSURES.md#6-least-fixed-points-and-program-recursion).

```text
νF = ∃ X. When([X ⊆ F(X)], X)
```

[Postfixed.lean](ProofSTT/Foundation/Postfixed.lean) proves the equation under monotonicity. [Coinduction.lean](ProofSTT/Foundation/Coinduction.lean) constructs proof streams for folding, unfolding and coinduction. To exhibit members of νF, give a finite expression I and prove I ⊆ F(I). The checker verifies the step. There is no recursive assumption at the root and no fixed point instruction.

[Behavior.greatest](ProofSTT/Foundation/Behavior/Correspondence.lean) proves that νF contains exactly the pairs with x ≼ y. The hard direction is compatibility. The [proof](ProofSTT/Foundation/Behavior/Congruence.lean) closes the relation under constructors and related environments and verifies simulation by induction on the budget of a finished evaluation. The other evaluation may require more fuel. It also proves that an improper list cannot expose components by a failed traversal. The converse builds executable probes for the three requirements. The [context rule](ProofSTT/Foundation/Calls.lean) therefore interchanges the two inclusions given both singleton proofs and evidence for the other inclusion.

In `contextual`, each of two spinners calls a captured maker that reconstructs that spinner. The captures differ. Applying both to `[]` already gives different concrete values. In each direction the proof takes **one pair** as its candidate I and proves that all calls return that pair. The [independent Elixir generator](elixir/lib/proof_stt/foundation/behavior.ex) builds this evidence using program typing, evaluation and subtyping. A related example proves that a spinner belongs to νX.Total({[]},X) and is outside the [finite chains](ProofSTT/Foundation/Thunks.lean). Productivity does not imply termination of a program that keeps forcing until it sees data.

## Implication for semantic subtyping

The [input enlargement](ProofSTT/Foundation/Observation.lean) O({y}) is precisely the set of x with x ≼ y. For **any** atom a it is therefore the complement of {[]}. Any nonempty-list, atom, closure or improper pair is below an atom. Applying an atom always fails and a list traversal on one also fails. The only total branch test in this machine is `ifNil`.

[Behavior.four](ProofSTT/Foundation/Behavior/Consequences.lean) classifies every set with a total executable recognizer on the entire carrier. The four possibilities are ∅, all values, {[]} and its complement. In particular a type can denote an atom singleton while no such total program recognizes it. Programs restricted to smaller input types, such as proper lists, can perform more tests. This theorem concerns the specified operations. Elixir itself has further observations.
