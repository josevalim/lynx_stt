# Working notes

See `DESIGN.md` for the explanation of the design, its decisions and their costs.

State of the SetTT proof of concept: a proof assistant on Castagna-style set-theoretic types,
formalized in Lean 4 (`v4.36.0`, no dependencies, `lake build`). About 8,300 lines. No `sorry`,
no warnings. Theorems use only `propext`, `Classical.choice`, `Quot.sound`. Committed on branch
`jv-dt-cc` (`0c03d52`); the STT core below is committed on top. The README has the full design
and theorem table.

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
- **No completeness proof** for the old SetTT subtyping algorithm. (The STT algorithm is proven
  complete for data types, recursive ones included, and provably incomplete for function types;
  see "Completeness for data types first" in `DESIGN.md`.)
- **Typed funext stays out by design:** a function belongs to many arrow types.

## The minimal core (`STT/`)

The question: what is the smallest extension of Castagna's algebra that serves as a
general-purpose proof assistant? The answer being formalized:

- **Three type formers:** `sing x` (singleton of a variable), `big A B` (`⋃ x : A. B`, the
  only binder), `el x` (the members of the set held by `x`). `univ n` (sets of level `n`) is
  kept as a convenience; it is definable (`den_univDef`).
- **Commitments:** values include sets; closures capture program values only, so they have
  rank 0 and every function type is a set; equality is extensional; arrows are partial, total
  arrows derived; `μ` is a least fixpoint.
- **Propositions are `0`/`1` types:** `‖A‖ = ⋃ x : A. 1`. ∀, ∃, =, ∈, ⊆, Π, Σ and refinements
  are all definitions. Types contain variables, never program terms.

| File | Content |
|---|---|
| `Syntax.lean` | programs, types (Castagna + the formers + `val t` constants), renaming, type substitution, polarity |
| `Domain.lean` | program values `PV` (atoms, ints, pairs, closures over `PV`); `D : Type 1` adds Aczel sets; evaluation |
| `Ext.lean` | coinductive bisimilarity `Ext`, an equivalence; set membership `Mem` |
| `Congr.lean` | `Ext` is a congruence for evaluation and application (Howe's method) |
| `Closed.lean` | closed programs evaluate equally in every environment (syntactic relation `Rel ⊆ Ext`) |
| `Rank.lean` | ranks (closures rank 0); a tower of small representatives; **comprehension** |
| `Semantics.lean` | `den`; closure under `Ext`; invariance under the environment; μ fold, unfold, Park |
| `Rules.lean` | derived types (∀, ⊆, ∈, Π, total arrows, rank, data, acc, capt); `Sub`/`Has`; core rules proven sound |
| `Split.lean` | function types are sets (`arr_set`) |
| `Programs.lean` | constants (`Has.self`, `valHas`, β-rule `valFix`), primitives, `run`, `accSub`, distributivity, pair naming, unpacking |
| `Arith.lean` | arithmetic atoms as facts about primitive constants; `linarith` with certificates; `cmpAtom` |
| `Algorithm.lean` | Castagna's DNF algorithm (pair components deduplicated); new formers are opaque literals; memo sound by induction on pair depth |
| `Taut.lean`, `MoreRules.lean` | truth-table check (`tautCheck_iff`); structural, determinism and total-arrow rules |
| `FixInd.lean` | partial correctness `HasP`; fixpoint induction for admissible codomains, dependent or not |
| `Kernel.lean` | one derivation type `Deriv` for the judgments `sub`, `has`, `hasP`, with facts (`have`, `alg`); `Deriv.sound`, `consistent` |
| `Library.lean` | derived rules: ∀/→ intro, ∀ elim, ⊆ and ∈ intro/elim, transitivity |
| `Prov.lean`, `ProvLib.lean`, `Parity.lean`, `Results.lean` | the calculus as an inductive relation; parity with the kernel |
| `TST.lean`, `TSTSound.lean`, `Sets.lean`, `SetRules.lean`, `ZF.lean`, `ZFSound.lean` | higher-order logic and ZFC, with adequacy |
| `Minimal.lean`, `MinimalEl.lean`, `MinimalSing.lean` | each former is necessary; singletons only for urelements |
| `Conserv.lean` | relation to Castagna's subtyping: the continuity and determinism gaps |
| `Unfold.lean`, `Complete.lean`, `CompleteRec.lean` | completeness of the algorithm for data types |
| `Cantor.lean` | Cantor's theorem in the calculus |
| `Examples.lean` | list covariance, symmetry of `=`, Leibniz, comprehension, `id : Π x. {x}`, `toInt` total on naturals (Park + β) |
| `ExamplesArith.lean` | `max` is an upper bound for all integers (`cmpAtom` + `linarith`) |
| `ExamplesFix.lean` | partial correctness by fixpoint induction: `down`, `iter`, `same` |

How a recursive program is verified: Park induction over its argument type, at the level of
inclusions (where variables are introduced freely by `⋃`); each case uses the β-rule `valFix` to
type the body at a singleton argument, with the function known by its constant, so recursive
calls are typed by the induction hypothesis, a fact about that constant.

Old SetTT features and their counterparts in the core:
- `=`, `ext` → `x = y := ‖{x} ∩ {y}‖`; Leibniz is `rewrite` (examples done).
- singletons of terms → variables, or closed programs `val t`.
- `all`/`ex`, Π, refinements → `⋂`/`⋃` with singletons (done); Σ → `⋃x:A. {x} × B` (no example yet).
- universes, codes, `decode` → `univ n`/`el x` + comprehension (done). Universe polymorphism
  (levels as terms) has no counterpart yet.
- `lfp` → `μ` (done); `allT`/`exT` → `⋃` over `univ n` (expressible, no example).
- `fix` by size → `accSub` + `Has.fix`, or Park + `valFix` (done); measures (`fixM`) → `acc` with
  a measure relation (not done).
- `decide` → `run` (done); `linarith` → `linarith` on arithmetic atoms (done).
- `find`, funext/η examples: not redone.

Decisions (see `DESIGN.md` for the reasoning and costs):
- **Closures may be members of sets; no ε.** Resolved by the domain split: closures capture
  program values only, so they have rank 0. Mathematical functions are graphs, which programs
  cannot call; application of a graph is a description type (`app`, not yet written).
- **`μ` is positive-only** (least fixpoint). Greatest fixpoints are definable without a new
  former: `νX. F(X) = ¬μY. ¬F(¬Y)`, a legal positive `μ` when `X` is positive in `F`. Under
  least fixpoints, recursion through arrow codomains (`μX. int → X`) is inherently
  non-admissible for fixpoint induction; its greatest fixpoint `νX. int → X` is expressible, and
  making `ν` types admissible is open. Recursion through arrow domains would need step-indexing.
- **Recursion**: total correctness by an accessibility type `acc A L` or Park with β; partial
  correctness by fixpoint induction.
- **Arrows are partial** (Castagna's reading: every result on the domain is in the codomain;
  the closure that never returns is in every arrow). Total arrows are derived:
  `A ⇒ B = (A → B) ∧ ⋂ x : A. ¬({x} → 0)` (`Ty.tarr`, `den_tarr`), used by the rules that need
  termination (application, Π, β for constants, recursion). Earlier versions had it the other way.

## Sufficiency: higher-order logic is derivable (`Prov.lean`, `ProvLib.lean`, `TST.lean`, `TSTSound.lean`)

- `Prov` is the proof calculus as an inductive relation: the core rules, plus one propositional
  rule (`taut`: a tautology over non-Boolean subterms, given derived facts). Each rule is a proven
  semantic lemma (`Prov.sound`), so `Prov.consistent`.
- Target: Russell's simple type theory with infinity (TST), the set-theoretic presentation of
  higher-order logic (equiconsistent with Mac Lane set theory). Formulas: `∈`, `=`, successor on
  individuals, `⊥`, `→`, `∀` per level. Axioms: extensionality, comprehension schema, Peano axioms
  for successor (Dedekind-infinite individuals). Classical natural deduction.
- `Pf.translate`: every TST proof becomes a `Prov` derivation of the translated inclusion.
  Translation: level `n` ↦ `lvl n` (data, then sets of the level below), `∈` ↦ `el`, `=` ↦ singleton
  overlap, `∀` ↦ `⋂`. Substitution is renaming only.
- `den_tr` (adequacy): the translation means the standard interpretation, so the theorem is not
  vacuous. `lvl_full`: each level is the full power set of the previous one, up to `Ext`.
- Rules added to the calculus for this (all sound): the decision procedure on closed types,
  intersection of products, inhabited products, atoms and pairs of singletons are singletons,
  atoms are inhabited.

Not formalized: the λ-presentation of HOL (it reduces to TST by encoding functions as graphs).

## Sufficiency: ZFC is derivable (`Sets.lean`, `SetRules.lean`, `ZF.lean`, `ZFSound.lean`)

- Pure sets are definable, so no new former: `V = μX. ⋃ s : sets. {s} ∩ (el s ⊆ X)`.
- The calculus gains one rule per ZFC axiom: separation, pairing, union, power set,
  replacement, infinity, foundation, choice, plus set extensionality and `el x ⊆ V`. All are
  proven sound in the Aczel model (`Prov.sound`). Choice holds because the metatheory has it
  (`Classical.choice`).
- `ZF.Pf.translate`: every proof of first-order ZFC (with replacement as a schema over
  functional formulas, and choice for families of disjoint nonempty sets) becomes a `Prov`
  derivation. Quantifiers range over `V`, `∈` is `el`, `=` is singleton overlap.
- `den_tr` (adequacy): the translation means the standard interpretation in pure Aczel sets.
- Consequence: everything provable in ZFC is provable here; the Gödel limit means a system proven
  consistent inside Lean cannot reach Lean's own strength, so ZFC strength is the target.

## Checker parity (`Taut.lean`, `MoreRules.lean`, `Parity.lean`, `Results.lean`)

- `tautCheck` decides `taut` by truth tables over the non-Boolean subterms, and is exact:
  `tautCheck_iff : tautCheck Φ A B = true ↔ PTaut Φ A B`.
- The kernel's `Deriv` has every `Prov` rule (truth tables, weakening, the decision procedure on
  closed types, product and singleton rules, the ten set rules).
- `Prov.toDeriv`: every `Prov` derivation becomes a `Deriv` that `Deriv.check` accepts, under any
  facts. With `Deriv.sound`, the checker accepts exactly what is provable, up to soundness.
- `ZF.Pf.checkable`, `TST.Pf.checkable`: every ZFC and TST theorem has an accepted derivation.

## Minimality (`Minimal.lean`, `MinimalEl.lean`)

Each former is necessary: removing it loses a basic statement, whatever the other formers.
- `sing_necessary`: without singletons, `x = y` is not expressible. Such types depend on the
  environment only through set membership, so they cannot tell which atom a variable holds.
- `big_necessary`: without `⋃`, "the set `x` is nonempty" is not expressible. Whether an atom
  belongs to such a type is decided locally from the environment (`atomDen`), and an atom outside
  both sets cannot tell `∅` from `{a}`.
- `el_necessary`: without `el`, `x ∈ y` is not expressible. Exchanging `{a}` and `{b}` outside
  sets preserves evaluation, equality and rank, hence every `el`-free type, but not `a ∈ y`.
- `den_univDef`: `univ n` is definable from singletons, `⋃`, `el` and `μ`; so is `V`. (`sets`
  is plain Castagna: the complement of atoms, integers, pairs and functions.) The primitive
  formers are therefore exactly `sing`, `big` and `el`; `univ` stays as a convenience.

All results depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Equality is a congruence (`Congr.lean`)

`Eval.congr`, `Apply.congr`: programs respect `Ext`, by Howe's method (the constructor closure
`How` of `Ext` is preserved by evaluation; its symmetric part is a bisimulation). Needed to derive
total arrows from partial ones; generally useful for rewriting under programs.

## Relation to Castagna's subtyping (`Conserv.lean`)

- The extension is conservative over the program model: the meaning of a pure Castagna type is
  unchanged, so the inclusions between pure types are the same facts. Sets are one more kind of
  value, which the algorithm handles like any kind. Elixir's `term()` is the type of program
  values, `rank 0` (not `¬sets`, which also contains pairs holding sets).
- Castagna's algorithm is sound (`subAlg_sound`) but **not complete** for programs, independently
  of the extension. Membership in an arrow type is decided by behaviour, and programs are
  continuous: `((int → int) → :a) ∧ ((fn ∖ (int → int)) → :b) ≤ (any → 0) → 0` holds
  (`gap_holds`) and the algorithm rejects it (`gap_rejected`). A function returning on a
  never-returning argument never called it, so it returns the same on `fun _ -> true`. In
  Castagna's relational model no such constraint exists. Exactness would need arrow membership
  decided by a declared interface (as in CDuce), not by behaviour.
- With total arrows the gap was larger (`int → 0` was empty); partial arrows remove that one.
- **Determinism gap** (`det_holds`, `det_rejected`): `fn ∖ ({1} → {2}) ≤ {1} → ¬{2}` holds for
  any deterministic functions, already at first order, and the algorithm rejects it: Castagna's
  model uses relations, which may return both `2` and `3` on `1`. So exactness fails for any
  deterministic functions, programs or not, even with first-order domains. It would need
  nondeterministic function values, or membership in arrow types by declared interface (as in
  CDuce, where the interface `{1} → any` inhabits the type).
- **Decision:** exactness is not pursued. The algorithm stays sound and incomplete for function
  types; it is proven complete for data types. Completeness against Castagna's relational model
  (verifying Elixir's checker against its intended meaning) is optional future work.

## Fixpoint induction (`FixInd.lean`, `ExamplesFix.lean`)

- `HasP`: partial correctness (every result is in the type), with rules for application through
  partial arrows, pairs, projections, case, subsumption; in the kernel as the judgment `hasP`.
- `Sub.fixInd`: if the body maps `A` into `B` assuming the function does, the function is in
  `A → B`, for closure-free `B` (`Ty.noClo`). No termination proof. Proof: compare with the
  unfoldings `cs m` (`Eval.approx`, `Eval.unrename`). Some restriction on `B` is necessary:
  fixpoint induction is unsound for types not closed under limits. This first version is
  generalized to admissible codomains below.
- `down_partial`: `n ↦ if n == 0 then :done else down (n - 2)` is in `int → :done`, though it loops
  on odd and negative numbers.

## Minimality, refined (`MinimalSing.lean`)

- Counting formers is meaningless (any finite set of formers merges into one with a tag), so
  minimality means irredundancy, which `sing_necessary`, `big_necessary`, `el_necessary` prove.
- Singletons are needed only for non-set values: for a set-valued variable,
  `{x} = sets ∩ ⋃ y : sets. el y ∩ ⋂ z : el y. el z ≡ el x` (`den_singSet`), and `V` is
  definable without singletons (`den_V'`). The pure-set part (ZFC) needs only `⋃` and `el`;
  singletons come with the urelements (Elixir data, closures).

## Mathematics in the calculus (`Cantor.lean`)

- Cantor's theorem (no function from `x ∈ V` onto its subsets; functions as graphs of native
  pairs), proven in `Prov` (`cantor`) and accepted by the kernel (`cantor_checks`).
- About 170 lines. Propositional steps and kind reasoning are automatic (`taut` by truth tables,
  `alg`); the cost is de Bruijn bookkeeping, which a surface syntax with names would remove.
- Found and fixed: the truth-table check enumerated duplicate atoms (2^25 rows for 8 atoms).

## Completeness for data types (`Complete.lean`)

`subAlg_complete`: for non-recursive data types (atoms, integers, pairs, Boolean combinations,
set and function kinds), `A ⊆ B` implies the algorithm accepts with enough fuel. Proof: per
clause and kind, a failed check yields a witness value; pairs by induction on pair depth.
`subAlg_complete_rec` (`CompleteRec.lean`, `Unfold.lean`): recursive data types with positive
guarded recursion. The algorithm now deduplicates pair components; the explored types lie in a
finite universe built from the closure `cl`; induction on unexplored memo entries.

Rules added: `Sub.tarr` (total-arrow variance), `Sub.det` (determinism on singleton domains),
`Sub.algFuel` (algorithm with chosen fuel); in `Prov` and the kernel, with parity.

## Domain split and admissible fixpoint induction

- `Domain.lean`: program values `PV` (atoms, integers, pairs, closures) are a separate small type;
  closures capture `PV` environments (`Eval.fix` projects the environment, `Apply` embeds it).
  Closures have rank 0; every function type is a set (`arr_set`). `rank 0` is Elixir's
  `term()`. `letIn` and `fix` require the captured variables to hold program values
  (`Ty.capt`); `eqv` uses `Ty.dataT`.
- `FixInd.lean`: fixpoint induction for admissible codomains (`Ty.adm`, `den_adm`,
  `Sub.fixIndAdm`), including arrows and recursion through pairs; `Rn.ext` (renaming closures'
  code preserves equality); `iter_partial` returns functions.

Fixpoint induction, extended: singletons and program constants (`adm_ext`, via the reverse
simulation `Eval.approxRev`), complements of arrows and products (`den_dn` down-closure),
dependent codomains (`Sub.fixIndDep`, kernel `fixIndDep`, example `same_partial`). Recursion
through arrows is inherently non-admissible under least fixpoints.

Open:
- **Surface language** with named variables and goal-directed tactics: the main obstacle to use.
- **Induction on ω**, arithmetic on von Neumann naturals or on integers in `Prov` (the kernel has
  integer arithmetic; `Prov` does not), the infinitude of primes.
- **Polymorphism**: prenex type variables with explicit instantiation; tallying later.
- **Gradual typing**: Elixir's `dynamic()` is not modelled.
- **Elixir's other data**: maps (open and closed records), tuples of any arity, binaries,
  floats, pids, references.
- **Coinductive types**: a library rule for coinduction (Park on the dual), admissibility of `ν`
  types for fixpoint induction (covers recursion through arrow codomains).
- **Inductive types**: examples of inductive predicates and indexed families; a declaration
  syntax elaborating to `μ` and its rules.
- **Recursion through arrow domains** (`μX. X → int`): would need step-indexing.
- **Library**: graph application `app`, the program-to-graph bridge, a global choice constant if
  needed.
- **Completeness against the relational model** (optional).
- **Strength beyond ZFC** (inaccessibles, universe levels as terms) was judged unnecessary.
- **Statically typed Elixir** would simplify program proofs; it does not change the foundations.
