# ProofSTT

ProofSTT is a Lean 4 experiment in building a proof assistant around semantic subtyping. A type is a predicate on a specified carrier. Union, intersection and complement are pointwise Boolean operations. Subtyping is inclusion, even for dependent functions, recursive types and propositions used as refinements.

**The experiment supports a qualified yes.** The same set-theoretic judgments support both higher-order programs and inductive mathematical proofs. To use a runtime function as a mathematical function, we must prove it returns a result on its domain. The finite-graph interpretation alone cannot supply such a result. The development proves the connection and exhibits limits on deciding the resulting judgments.

This is an embedding in Lean. Lean supplies the kernel, universe hierarchy, function binders and inductive definitions. The project makes no claim of an independent foundation equiconsistent with Lean or a complete implementation of Elixir.

See [Could ProofSTT make formalization faster than Lean?](COMPARISON.md) for the comparison, open questions and proposed benchmarks.

## Run it

Use the repository's pinned Lean 4.36.0 toolchain. There are no external Lake dependencies.

```sh
lake build
bash tests/run.sh
```

For a full replay with the Lean kernel, run `lake env leanchecker --fresh ProofSTT` and `lake env leanchecker Main`. The first command includes imported declarations and can take longer than building the project.

The test script runs Lean examples, prints axiom dependencies, and checks valid, tampered and malformed JSON requests. Rejections in the negative tests are expected. To inspect and verify a single certificate, run

```sh
checker=.lake/build/bin/proofstt
"$checker" --example assoc
"$checker" --example assoc | "$checker"
```

| Example name | Claim |
| --- | --- |
| `map` | For arbitrary semantic types A and B, map has type (A → B) → List A → List B. |
| `dependent` | Applying a nested constant function to the atom "kept" and the empty list produces exactly "kept". |
| `lists` | List A is included in List Top, by an explicit induction certificate. |
| `assoc` | (a + b) + c = a + (b + c) for all naturals, by induction on c. |

A small direct request needs no generator.

```sh
echo '{"inclusion":{"lhs":"nil","rhs":"top","proof":"top"}}' | .lake/build/bin/proofstt
```

The checker reads one request from standard input. Exit 0 means accepted, 1 means the supplied proof failed, and 2 means invalid format or invocation. Rejection need not imply the claim is false. The input is proof data. The checker does not run the submitted program to see whether it passes some tests.

## Start with a proof

Save the following as a Lean file and run `lake env lean <file>` from the project root.

```lean
import ProofSTT
open ProofSTT Ty

-- A generic natural-deduction derivation using the current hypothesis twice.
def duplicate (A : VTy) : Proof [] (.incl A (A ⋒ A)) :=
  .gen fun _ => .both .here .here

-- Interpret the closed derivation as semantic inclusion.
example (A : VTy) : A ⊑ A ⋒ A := (duplicate A).check

-- A singleton codomain depends on the argument.
example (A : VTy) : Typing [] Programs.identity (dep A one) :=
  .lam fun _ _ => .var rfl

#check Programs.mapId
#check Realization.mapId
#check Arithmetic.add_assoc
#check no_runtime_decider
```

For a longer proof, start with [Programs.lean](ProofSTT/Programs.lean). The postcondition `mapped B xs` describes each output position using the corresponding input value. The proof of `mapId` instantiates B with the singleton operation. An induction turns this pointwise guarantee into exact equality with the input list. The result holds for lists of closures, too. [Realization.lean](ProofSTT/Realization.lean) connects this program to the mathematical identity function.

## What Lean checks

| Question | Principal declarations |
| --- | --- |
| What justifies a Boolean subtype judgment? | [Ty.sub_iff_empty](ProofSTT/Core.lean), [BExpr.check_iff](ProofSTT/Boolean.lean) |
| What do arrows mean for finite observations? | [Graph.arrow_sub and Graph.samples_iff](ProofSTT/Graph.lean), [Graph.check_iff](ProofSTT/GraphCheck.lean) |
| How do intersections handle overlapping functions? | [overload and arr_graph](ProofSTT/Types.lean), [transfer and Graph.Test.certified](ProofSTT/Transfer.lean) |
| Which recursive equations are allowed? | [Operator.fixed and Operator.induction](ProofSTT/Core.lean), [Guarded.unique and Parity.agrees_length](ProofSTT/Guarded.lean) |
| How are proofs verified? | [Proof.sound and Proof.consistent](ProofSTT/Logic.lean), [Arithmetic.assoc](ProofSTT/Proofs.lean) |
| What ensures that a typed program actually returns? | [Cmd.mono and Cmd.deterministic](ProofSTT/Machine.lean), [Typing.sound](ProofSTT/Typing.lean), [Programs.omega_untypable](ProofSTT/Programs.lean) |
| What supports dependent mathematics? | [Space.beta, eta, J_beta and polyId_beta](ProofSTT/Families.lean), [Schema.elim_beta](ProofSTT/Trees.lean), [Indexed.computed](ProofSTT/Indexed.lean) |
| How do code and mathematical functions differ? | [Realization.dep_iff and not_surjective](ProofSTT/Realization.lean), [no_runtime_decider](ProofSTT/Boundary.lean) |
| Why trust an accepted certificate? | [Sub.sound](ProofSTT/Certificates.lean), [Code.den_inst](ProofSTT/Binding.lean), [Deriv.reconstruct](ProofSTT/Checker.lean), [Equations.sound](ProofSTT/Equations.lean), [Request.sound](Main.lean) |

See [Design and scope](DESIGN.md) for the semantic choices, references to Duboc's thesis, limits of the proof and integration implications. [Examples.lean](ProofSTT/Examples.lean) and [the regressions](tests/Regression.lean) show more accepted and rejected cases.
