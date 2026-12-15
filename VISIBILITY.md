# Can we eliminate indexed union from totality?

**Every fixed closed domain has a totality type without indexed union. No single expression works for an arbitrary domain parameter. Even a compiler that receives the domain's syntax needs extra information in general.** These three results concern the same closure model.

Call a type *plain* if it uses no indexed unions. It can still quantify over all types and use Boolean operations, ordinary arrows, products, variables and singleton literals. The definitions and proofs are in [Boundary.Visibility](ProofSTT/Foundation/Visibility). All claims below are at the runtime level.

## Try a conversion

From the repository root, after `lake build foundation`, run

```sh
f=.lake/build/bin/foundation
"$f" --example wideDomain | "$f" --plain-total | elixir elixir/foundation.exs
"$f" --example onlyNil | elixir elixir/foundation.exs --plain-total | "$f"
"$f" --example emptyDomain | "$f" --plain-total | "$f"
```

Both compilers take a checked theorem about a domain A. The output proves `1 ⊆ [Totality(A) = U]`. U is plain. The equality, original expression and intermediate proof steps can still use indexed unions.

| Example | Required conclusion | Domain in the example | Replacement U |
| --- | --- | --- | --- |
| `emptyDomain` | A ⊆ ⊥ | ℕ ∖ ℕ | Fun |
| `onlyNil` | 1 ⊆ [A = {[]}] | Successful domain of a [partial program](ProofSTT/Foundation/Selective.lean) | ({[]} → ⊤) ∖ ({[]} → ⊥) |
| `wideDomain` | 1 ⊆ ‖A ∖ {[]}‖ | Unary natural numbers | `compile(Totality(A))` |

The [Lean converter](ProofSTT/Foundation/Visibility/Certificate.lean) checks scope, the exact conclusion, imports and proof stream. `convert_iff` characterizes acceptance. `converted` proves that the output replays, preserves imports and establishes the desired equality for every assignment. [Elixir](elixir/lib/proof_stt/foundation/eliminate.ex) independently builds proof steps. Both verifiers recompute the translation in the rules `expose` and `restore`. The forward rule requires evidence of the condition below. A tag naming one of the cases carries no authority.

## What can a type inspect?

From a value v, take one step to either component of a pair, to any input where a callable finishes, or to any successful result. A runtime error makes the input visible. Divergence contributes no step. Let `ball n v` contain v and all values reached within n steps. One step can reach infinitely many values.

[Locality](ProofSTT/Foundation/Visibility/Local.lean) bounds the observations of a plain type by its nesting depth of products and arrows. Changing a free variable outside this ball leaves membership at v unchanged. In a type quantifier one can compare assignments extended by the same set. [The converse construction](ProofSTT/Foundation/Visibility/Reach.lean) expresses the existence of a point in any given type within n steps. In particular, `Fun ∩ ¬(A → ⊥)` recognizes a callable with some completed call on A.

* [`bounded`](ProofSTT/Foundation/Visibility/Radius.lean) characterizes a uniform nonemptiness test on a set S of result points. Such a test of depth at most n exists exactly when every point in S can reach **every** value in at most n steps.
* [`exact`](ProofSTT/Foundation/Visibility/Express.lean) characterizes translation of **all open types** to plain ones with equal membership on S. This is possible exactly when every point in S can reach the executable identity at some common bounded depth. At that closure, [ordinary arrows can test inclusion](ProofSTT/Foundation/Point.lean). A singleton variable remembers the original query point. The identity can reach every value in one further step.
* A common bound matters. Nest the identity under n pairs whose other component is `[]`. Each fixed point admits translation. [`unbounded`](ProofSTT/Foundation/Visibility/Radius.lean) rules it out on the union of these points.

## Why the third case works

Call a closure active if it finishes at least one call on an input other than `[]`. Finishing includes error here. The following fact uses the precise [operational observations](BEHAVIOR.md) of this machine.

Given any value z, the improper pair `[z | :""]` is above every non-`[]` value in the contextual order. The machine can distinguish `[]` from the pair. Operations that require a proper list or a callable can fail on the pair. [`upper` and `sees_all`](ProofSTT/Foundation/Visibility/Active.lean) prove that an active closure finishes on this pair. It can therefore see z in two steps. The depth bound of two is sharp.

Choose z to be the identity closure. [`compile_iff`](ProofSTT/Foundation/Visibility/Compiler/Direct.lean) gives a plain expression satisfying

```text
v ∈ compile(T)    iff    v is active and v ∈ T.
```

Every function total on a domain containing a non-`[]` input is active. The proof of this fact supplies the premise of `expose`. The reverse inclusion `restore` holds for every type. [`Case.correct_iff`](ProofSTT/Foundation/Visibility/Compiler/Exact.lean) proves that each of the three replacements in the table is correct exactly in its stated case. [`fixed_domain`](ProofSTT/Foundation/Visibility/Fixed.lean) also gives a plain type for any fixed closed domain and plain result family independent of the input.

## A parameter versus syntax

For a family of permitted semantic domains F, [`uniform_iff`](ProofSTT/Foundation/Visibility/Uniform.lean) gives an exact criterion for one plain expression with a domain variable. Some common n must suffice so that, for every closure f and every A and B in F, agreement of A and B on `ball n f` implies that f is total on A exactly when it is total on B. The proof constructs a type when this holds. F occurs in the metatheorem only.

For domains containing no callable values, [`data_iff`](ProofSTT/Foundation/Visibility/Data.lean) reduces the criterion to two conditions.

1. If ∅ is permitted, every permitted domain is empty.
2. If {[]} is permitted, every permitted domain containing [] equals {[]}.

A closure that always diverges witnesses the first obstruction. One that succeeds only on [] witnesses the second. Admitting callable inputs changes the result. For example, {∅, ⊤} admits a single expression.

Now consider a compiler represented by a closed base type relating **codes** of inputs and outputs. The promise covers all closed input expressions whose denotation belongs to F. [`Compiler.exact`](ProofSTT/Foundation/Visibility/Compiler/Exact.lean) says there is a functional relation producing a correct plain totality type exactly when **one row of the table covers every permitted closed input**. For the third row the [graph of syntax translation](ProofSTT/Foundation/Visibility/Compiler/Graph.lean) is itself a closed type. The other rows use constant outputs. Even allowing multiple answers and testing only two closure values gives exactly the same criterion.

For instance F consisting of {[]} and {:ok} admits a uniform expression on a semantic parameter. The two domains fall in different rows, so no such compiler works on all closed descriptions of these domains. Substituting a domain description into a plain expression could itself reintroduce indexed unions.

## Why a compiler cannot always choose

At the two test closures above a plain type can be [evaluated](ProofSTT/Foundation/Visibility/Decision/Evaluate.lean) with two membership bits per variable. Even the type quantifier needs only four cases. The [evaluator on codes](ProofSTT/Foundation/Visibility/Decision/Formula.lean) is definable in the base algebra. Running the tests on any correct proposed output would distinguish the three rows.

[`property_iff`](ProofSTT/Foundation/Visibility/Decision/Diagonal.lean) rules this out. A closed base type testing a property of the **denotation** of every permitted closed code exists exactly when that property is constant on the permitted denotations. The diagonal construction conditionally chooses one of two permitted types depending on whether a type contains its own code. It stays within the promise.

The negative result includes [machine closures](ProofSTT/Foundation/Visibility/Decision/Selector.lean) and [tree rewriting systems](ProofSTT/Foundation/Visibility/Decision/Rewriting.lean), already for the promise that the domain is either {[]} or {[], [[]]}. It leaves room for more restrictive promises on syntax, lifting the decision to a stronger universe, or supplying a certificate, as in the commands above. This also explains why [translating inclusion questions](EXPRESSIVENESS.md) to one query at the identity does not provide general elimination of the binder from types.
