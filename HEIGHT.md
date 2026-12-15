# Which universe can answer a subtyping question?

A larger hereditary universe can express the semantics of a smaller one. This includes every closed subtyping question, even with full type quantification and executable closures. No hereditary universe can express the same general test for itself. The [Lean proof](ProofSTT/Foundation/Universe/Truth/Ceiling.lean) gives exact bounds for the [internal hierarchy](STRATA.md).

To see what the distinction means for proofs, try a runtime theorem.

```sh
lake build foundation
f=.lake/build/bin/foundation
"$f" --example copy | "$f" --reflect | elixir elixir/foundation.exs --universes
elixir elixir/universes.exs reflect | "$f" --universes
```

The input proves that the list-copying closure returns its argument on every finite list. The output proves that the **code for that inclusion** belongs to the truth set for U₀. It declares that U₀ has a name in the surrounding model. It includes the proof about the closure. Removing that proof makes the checker reject the certificate.

## Two exact bounds

Let Uᵢ be the ith hereditary universe in a fixed host Vᵤ. Its domain D(Uᵢ) contains runtime objects, pairs and the available codes. Let `Supports(i+1)` mean that the host can name Uᵢ. These indices count closures under the [universe operations](INNER.md). They are distinct from the ranks of the [finite powerset construction](EXPRESSIVENESS.md#exact-comparison-at-each-rank).

| Capability of Uⱼ relative to Uᵢ | Exact condition |
| --- | --- |
| Define a uniform truth set for closed inclusions over Uᵢ | i < j and `Supports(i+1)` |
| Preserve all parameter-free numerical definitions and add at least one | i < j and `Supports(i+1)` |

See `Truth.exact_reflection` and `Truth.exact_gain`. Once a stage exhausts the host, later indices describe the same universe. Lean supplies a model for each specified finite height. These theorems do not assume there is one host with all finite heights.

There is also a [single closed expression](ProofSTT/Foundation/Universe/Truth/Uniform.lean) diagonalizing over **all** the finite stages. A hereditary universe V defines some set of numbers beyond every finite stage exactly when V is none of those stages. For the least universe containing every Uᵢ, and for the host, this is equivalent to supporting every finite height. The expression `unbounded` tests that condition locally.

## How can the algebra express truth?

Suppose U ∈ V. Every subset of D(U) then has a name in V. Use these names to [encode finite stacks](ProofSTT/Foundation/Universe/Truth/Stack.lean) of assignments, even assignments U cannot name. Quote the finite syntax of a type t as a runtime tree ⌜t⌝. A literal in t is carried intact. The interpreter needs no inspector for closure bodies.

Quantify over a type R of triples. A row indexed by an assignment stack and a quotation contains the members of the type at that assignment. Require the [equations for the constructors](ProofSTT/Foundation/Universe/Truth/Laws.lean). A few of these equations, with the quotation marks suppressed, are

```text
R(s, ¬t)         = D(U) ∖ R(s, t)
R(s, box t)      = D(U) ∩ box R(s, t)
R(s, ∀α. t)      = ⋂ X ⊆ D(U). R(box X :: s, t)
R(s, ⋃ x:A. B)   = ⋃ x ∈ R(s, A). R(box {x} :: s, B)
```

The last two binders push different assignments. In the universal case the index ranges over the powerset. In the union case each assignment is a singleton. The mask on the second row prevents V from silently giving U extra names.

Lean proves [existence of a table](ProofSTT/Foundation/Universe/Truth/Equations.lean) and [agreement on genuine quotations](ProofSTT/Foundation/Universe/Truth/Agreement.lean). This suffices without requiring a unique answer on malformed syntax. The [interpreter](ProofSTT/Foundation/Universe/Truth/Interpreter.lean) existentially selects a table and reads its row. Everything expands to finite type syntax. The agreement proof is semantic and supplies no decision procedure.

A putative self-interpreter fails even on questions of the form `{x} ⊆ B`. Construct a type d of objects x for which the test denies that {x} is included in the type coded by x. This needs only the syntax constructors for the inclusion and a literal. Setting x to ⌜d⌝ gives a contradiction. See `Truth.no_inclusion_test`.

## Why the gain holds already on numbers

A counting argument about domains would leave open whether the extra sets are definable. Here the proof gives an actual expression.

1. [Eliminate boxes](ProofSTT/Foundation/Universe/Relative/Eliminate.lean) throughout a complete question. Inside every hereditary universe a locally admissible presentation of the codes works just as it does [in the host](STRATA.md#can-we-eliminate-boxes-here).
2. [Translate to six forms](ProofSTT/Foundation/Universe/Pure/Validity.lean) for numerical definitions and universally valid open inclusions. The forms are variable, intersection, complement, product, type quantification and the constant-body test `⋃ x:A. ⊤`. This translation preserves the indicated observations. It need not preserve a particular abstract code or produce short expressions.
3. [Serialize](ProofSTT/Foundation/Universe/Truth/Numbers.lean) the quotations of this fragment as numbers. No serialization of arbitrary executable closures is required.
4. In V, given a closed description of U, [define](ProofSTT/Foundation/Universe/Truth/Diagonal.lean) the numbers n for which no fragment expression with serial number n contains n when evaluated in U. If U defined the resulting set, translate its definition to the fragment and evaluate it at its own serial number.

For the simultaneous diagonal, serialize a pair of the stage index and the quotation and use the internal computation of Uᵢ. Both arguments cover the full source grammar. Conversely, [without the test or any indexed union](ProofSTT/Foundation/Universe/Local.lean) the entire runtime slice of an expression reduces to the binder-free runtime calculus. Even at these heights, its closed subsets of unary numerals are exactly finite and cofinite sets. Parity separates the two fragments.

## What the proof stream checks

The [Lean rules](ProofSTT/Foundation/Universe/Check/Reflection.lean) and [Elixir rules](elixir/lib/proof_stt/foundation/universe_truth.ex) reconstruct the exact conclusion and every premise. Each rule involving quotation first checks that the quoted expressions are closed, before encoding any variable index as a unary numeral.

| Rule | Evidence required |
| --- | --- |
| `runtime` | Heredity. Restriction leaves the embedded runtime algebra unchanged. |
| `read`, `test` | Heredity and a name for the smaller universe. They prove the interpretation equation or an equivalence of questions. |
| `quote` | The same two facts and the smaller-model inclusion. |
| `unquote` | The same two facts and membership of the quoted inclusion in its truth set. |
| `direct` | The same two facts and the translated runtime inclusion. |

The [certificate transformer](ProofSTT/Foundation/Universe/Truth/Certificates.lean) preserves and reflects checker acceptance for any runtime bundle, including imports from the older total-contract calculus. Both command-line transformers reject invalid evidence before emitting a quotation.

```sh
lake build algebra foundation
.lake/build/bin/algebra --example depBeta |
  elixir elixir/foundation.exs --reflect --legacy |
  .lake/build/bin/foundation --universes
```

In particular, `test` can establish an equivalence for a false inclusion. Trying to prove that inclusion by `quote` still leaves the false premise to prove. The [regressions](tests/Universes.lean) and [cross-checks](elixir/test/universes.exs) exercise both directions.
