# Working notes

State of the SetTT proof of concept: a proof assistant on Castagna-style set-theoretic types,
formalized in Lean 4 (`v4.36.0`, no dependencies, `lake build`). About 8,300 lines. No `sorry`,
no warnings. Theorems use only `propext`, `Classical.choice`, `Quot.sound`. Untracked on branch
`jv-dt-cc` (nothing committed). The README has the full design and theorem table.

## Base assumptions

- **Model.** Realizability: types are sets of values of an untyped call-by-value language
  with Elixir-like values (atoms, integers, pairs, closures, type codes). Judgments are semantic
  (`Has`, `Sub`, `Holds` in `Typing.lean`). Every kernel rule is a theorem about the model.
- **Subtyping** is set inclusion. It is decided by Castagna's DNF algorithm with
  memoization for μ-types, sound but fuel-bounded (`Subtype.lean`). Dependent and propositional
  subterms are opaque literals, so the algorithm also decides classical propositional
  entailment.
- **Propositions** are types that hold all values or none: classical logic with proof
  irrelevance.
- **The kernel is LCF-style.** Explicit derivations `D` are checked by
  `infer : Ctx → D → Option (Tm × Ty)`, proven sound (`infer_sound`, `consistent`). Example
  proofs are checked by `decide` in Lean's kernel.
- **Equality is extensional** (applicative bisimilarity `Ext`). It is a congruence
  (`ext_subst`), types are closed under it, and rewriting works anywhere.
- **Decidability** lives in checking derivations. Static subtyping, conversion, evaluation of
  closed propositions and certificate checking are decision procedures; everything dependent
  is supplied by the derivation.

## Scope decision (from Jose)

We need not stick to untyped terms or inference: we may assume a fully statically typed Elixir.
That does not change the base assumptions (semantics, soundness, what types mean). It only
simplifies proofs: program typing and structural termination become automatic, and
derivations shrink to the logical steps.

## Files, in dependency order

| File | Content |
|---|---|
| `Syntax.lean` | `Tm` (with frozen `clo`, `code`, `prim`), `Val`, `Ty`, `Former`, `Prim`, `Test`, renaming and substitution |
| `Subst.lean` | substitution algebra |
| `Eval.lean` | big-step evaluation, `primOp`, determinism, first-order substitution (`fo`, now only used by conversion) |
| `Congruence.lean` | `Bisim`/`Ext`; counted evaluation `EvalN`; step-indexed logical relation `V`; fundamental lemma; **`ext_subst`** |
| `Semantics.lean` | universes (`InterpAt`, levels, determinism, cumulativity); `den`; μ-types as size-indexed iteration (`den_mu`) |
| `Extensional.lean` | types closed under `Ext` (`den_closed`), invariance (`den_env`), `den_inst_ext` (no first-order condition) |
| `Typing.lean` | `Good`/`Sub`/`Has`/`Conv`; core rules (functions, recursion by size, occurrence typing, equality, quantifiers, refinements) |
| `Subtype.lean` | DNF algorithm and its soundness (`subAlg_sound`) |
| `Conv.lean` | context hypotheses, `subCtx`, primitive typing, `synth`, head reduction, normalizer (`convAlg_sound`) |
| `Universe.lean` | `decode`, `wfCode` at numeric or term levels, `wfCode_sound`, `unEl` elaboration, `subK` |
| `Logic.lean` | Σ projections, measures (`fixM`), mutual recursion (`fix2`), guards, `decide`, linear arithmetic certificates, least fixpoints (`lfp`), `∀X`/`∃X`, `find`, funext and η, casting along inclusion |
| `Kernel.lean` | derivations `D` (about 70 rules), `infer`, soundness |
| `Examples*.lean` | about 50 `decide`-checked example proofs |

## Capabilities

- Boolean types, μ-types, dependent Π/⋂/⋃, refinements, singletons.
- Universes `U j` and `U ℓ` with levels as terms (universe polymorphism); codes as values;
  large elimination; type families as functions.
- Inductive predicates (`lfp`), impredicative quantification over closed sets.
- Recursion terminating by value size or by lexicographic measures.
- Classical logic; linear integer arithmetic.
- Function extensionality, η, and rewriting under binders.

## Known gaps and next steps

- **Proof ergonomics.** Proofs are verbose because of the prototype, not intrinsically. Next:
  1. guard-aware `case` (branches get `t = true`/`false`);
  2. type checking up to conversion;
  3. certificate search for `linarith`;
  4. typed core with a bidirectional checker emitting derivations, plus structural termination
     (under the statically typed Elixir assumption);
  5. tactics and named syntax.
- **Quotient types:** now feasible through extensional equality; not yet written.
- **Definitional η and reduction under binders in the normalizer:** sound but not implemented.
- **No impredicative universe of propositions as values.**
- **No completeness proof** for the subtyping algorithm.
- **Typed funext stays out by design:** a function belongs to many arrow types.
