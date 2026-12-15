# STT: a proof assistant on set-theoretic types

STT extends Castagna's set-theoretic types (the types of Elixir) just enough to serve as a
general-purpose proof assistant. Everything here is formalized in Lean 4 under `STT/`, with no
axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`).

This document explains what was added to Castagna's algebra, why, and what it costs. Then it
lists the decisions behind the design: who made each one, what it costs, and why.

## What Castagna gives

Castagna's algebra has base types (atoms, integers), products, arrows, union, negation, the
empty type, and recursive types. Types denote sets of values, and inclusion between types is
decided by an algorithm. Intersection, difference and `any` are derived. Because negation is
complement, the types form a Boolean algebra.

What it lacks, for mathematics: there is no way to refer to a particular value, no quantifier,
and no sets as values. A type can say "an integer" or "a pair of atoms", but not "the value `x`",
"some `y` such that …", or "a member of `s`".

## The three additions

| Former | Meaning | Plays the role of |
|---|---|---|
| `{x}` | the values equal to the variable `x` | `=` |
| `⋃ x : A. B` | the union of `B` over all `x` in `A` (the only binder) | `∃` (and, with negation, `∀`) |
| `el x` | the members of the set held by `x` | `∈` |

The domain of values gains sets (Aczel-style, indexed by small types), and equality becomes
extensional (`Ext`: coinductive bisimilarity; sets with the same members are equal, closures that
behave the same are equal).

Castagna's Boolean algebra supplies the propositional connectives. The three formers supply
exactly the primitives of first-order set theory with urelements (ZFA): `=`, `∈`, `∃`. Elixir's
data are the urelements.

**Propositions are types.** A proposition is a type that is either empty or everything:
`‖A‖ = ⋃ x : A. any` says "`A` is inhabited". From this, `∀`, `∃`, `=`, `∈`, `⊆`, dependent
functions and refinements are all definitions (`Rules.lean`). The logic is derived, not added.

### Why these three

**They suffice.**
- Higher-order logic (simple type theory with infinity) translates in, with adequacy:
  `TST.Pf.translate`, `den_tr`.
- ZFC with choice translates in, with adequacy: `ZF.Pf.translate`, `den_tr` in `ZFSound.lean`.
  The universe of pure sets `V` is definable, so ZFC needs no further former.
- Cantor's theorem is proven directly in the calculus and accepted by the kernel
  (`Cantor.cantor_checks`).

**Each is necessary** (`Minimal.lean`, `MinimalEl.lean`):

| Former | Without it, this cannot be expressed | Proof idea |
|---|---|---|
| `{x}` | `x = y` | Without singletons, a type cannot tell which atom a variable holds (`sing_necessary`) |
| `⋃` | "the set `x` is nonempty" | Whether an atom belongs to the type is decided locally, so the type cannot tell `∅` from `{a}` (`big_necessary`) |
| `el` | `x ∈ y` | Exchanging `{a}` and `{b}` preserves everything but membership (`el_necessary`) |

Counting formers is not a meaningful measure, since finitely many formers can always be merged
into one with a tag. The claim is irredundancy: none of the three is definable from the others.

**Singletons are needed only because of urelements** (`MinimalSing.lean`). For a variable `x`
holding a set:

  `{x} = sets ∩ ⋃ y : sets. (el y ∩ ⋂ z : el y. el z ≡ el x)`

That is: the subject is a set that belongs to some set all of whose members have exactly the
members of `x`. By extensionality, the subject is `x` (`den_singSet`). `V` is likewise definable
without singletons (`den_V'`). This is the classical fact that in pure set theory, equality is
definable from membership. Atoms have no members, so `el` cannot tell `:a` from `:b`, and
singletons become primitive, as in ZFA.

**What became definable**: the types of sets of each level (`univ n`, `den_univDef`), pure sets
(`V`), the kind of all sets (`sets`, which is plain Castagna: the complement of the other kinds).

**If HOL-level strength is sufficient, `el` can be replaced by a tower.** `el` reads sets that
already exist in the domain. The alternative keeps values to program values only and builds sets
on top:

- type quantification `∀α. T`, with `α` ranging over all subsets of the values (impredicative,
  harmless because types are never values), and
- a tower of levels: a `box` former turns a type at level `n` into a value at level `n+1`.

Type quantification alone reaches second-order arithmetic. Level `n` reaches arithmetic of order
`n+2`, and all finite levels together reach higher-order logic, the strength of Isabelle/HOL and
HOL Light. That covers mainstream mathematics, and program verification needs far less. It stops
below ZFC, because Replacement is missing:

- Borel determinacy is not provable;
- V_{ω+ω}, ℵ_ω and ℶ_ω are not available;
- set theory itself (forcing, independence proofs) is out of reach.

Getting there needs levels indexed by ordinals, which amounts to putting sets back in the domain.
Every term also carries a level, so a theorem stated once for all levels needs level variables, as
with Lean's universe polymorphism. With ZFC as the target, `el` is the smaller design. With HOL as
the target, the tower with prenex type variables is the conventional one.

### What they cost

**Inclusion becomes undecidable.** With the three formers, inclusion encodes ZFC. The algorithm
treats `{x}`, `⋃` and `el` as opaque literals: it still decides everything Castagna's formers
determine, and reasons propositionally about the rest. The remaining inclusions need
derivations in the calculus.

**A calculus and a kernel.** Since the algorithm no longer decides everything, there is a proof
calculus (`Prov`) and an executable checker (`Deriv.check`), both proven sound (`Prov.sound`,
`Deriv.sound`). The checker accepts every derivation of the calculus (`Prov.toDeriv`).

**A richer domain.** Values include sets, so the semantics needs extensional equality
(coinductive), ranks, and a tower of small representatives to justify comprehension
(`Rank.lean`). Programs cannot inspect sets: they fail every runtime test, and no primitive
accepts them. Closures never capture sets, so they have rank 0 (see the domain split below). Sets are a new kind of value, which the algorithm handles like any kind.

**Classical logic is forced.** Negation is complement, so `P ∨ ¬P` holds for every proposition,
and propositional reasoning is by truth tables. This was not a choice: a constructive negation
would no longer be Castagna's algebra.

**The algorithm is sound but not complete.** Castagna's algorithm is exact for his own model, in
which functions are arbitrary relations. Here functions are programs, which are deterministic and
continuous, so more inclusions hold:

- **Continuity** (`gap_holds`, `gap_rejected`):
  `((int → int) → :a) ∧ ((fn ∖ (int → int)) → :b) ≤ (any → 0) → 0`.
  A function that returns on an argument that never returns cannot have called it, so it returns
  the same on `fun _ -> true`.
- **Determinism** (`det_holds`, `det_rejected`): `fn ∖ ({1} → {2}) ≤ {1} → ¬{2}`. A
  function returns at most one value on `1`.

The algorithm rejects both, though they are true. Neither affects mathematics (ZFC and higher-order
logic do not use arrow types; mathematical functions are graphs). Both are facts about programs.
For data types, the algorithm is complete (see "Completeness for data types first" below).

## Decisions made by José

**The goal.** Find the smallest extension of Castagna's algebra that serves as a general-purpose
proof assistant, then derive the rest from it.

**Independence.** Do not link against `descr/`, and do not compare with the sibling attempt
unless asked. Cost: none to the design; the development stands alone.

**Judge by expressiveness, not proof size.** "If it takes 5k lines, that's fine." This ruled out
choices that would trade what can be stated or proven for shorter proofs.

**ZFC strength is enough.** No universes, inaccessibles, or level polymorphism. Cost: theorems
needing more than ZFC (some category theory, large cardinals) are out of reach. Why: a system
proven consistent in Lean cannot interpret Lean (Gödel), and ZFC covers ordinary mathematics.
Choice itself is one rule and nothing else depends on it; dropping it would leave ZF.

**A statically typed Elixir may be assumed.** It does not change the foundations, only simplifies
proofs about programs. Not acted on yet.

**Partial arrows as the primitive, total arrows derived.** Arrows now have Castagna's meaning:
every result on the domain is in the codomain, and the function that never returns belongs to
every arrow. Total arrows are defined:

  `A ⇒ B = (A → B) ∧ ⋂ x : A. ¬({x} → 0)`

and `den_tarr` proves this means exactly what the old primitive did. Why: Elixir's function types
are partial, so with partial arrows the algorithm decides Elixir's function subtyping directly.
Fixpoint induction needs partial arrows, and the total-arrow version had a larger gap with
Castagna (`int → 0` was empty). Cost: deriving total arrows needed a new theorem (evaluation
respects equality, by Howe's method), and total-arrow variance is no longer automatic; a derived
rule restores it (`Sub.tarr`).

**Do not pursue exactness** (`Conserv.lean`). Castagna's algorithm stays sound but incomplete
for function types in our semantics. The semantics is not changed to make it exact.

- *What exactness would mean.* For types built from Castagna's formers, the algorithm says yes
  exactly when the inclusion holds. Then a "no" would mean the inclusion is false (Elixir's
  checker could report definite type errors), every true inclusion between pure types would be
  automatic, and the proof assistant would be a specification of Elixir's checker: we could
  prove the checker correct and complete against it. (With `{x}`, `⋃` and `el`, inclusion
  encodes ZFC, so exactness can only ever be about Castagna's own types.)
- *Root cause.* Castagna's algorithm is exact for his model, in which functions are arbitrary
  relations. Our functions are programs, which are deterministic and continuous, so more
  inclusions hold than the algorithm accepts. Two gaps are proven:
  - *Continuity* (`gap_holds`, `gap_rejected`):
    `((int → int) → :a) ∧ ((fn ∖ (int → int)) → :b) ≤ (any → 0) → 0`. A function that returns
    on an argument that never returns cannot have called it, so it returns the same on
    `fun _ -> true`, which must give `:b`. A relation may map the two to different results.
  - *Determinism* (`det_holds`, `det_rejected`): `fn ∖ ({1} → {2}) ≤ {1} → ¬{2}`. A function
    returns at most one value on `1`; a relation may return both `2` and `3`. This gap appears
    already with first-order domains.
- *The options considered.*
  - **A. Membership by declared interface** (as in CDuce): closures carry their type, and
    `f ∈ A → B` when the interface is below `A → B`. Exact, by Frisch, Castagna and Benzaken's
    theorem. Rejected: arrows would stop describing behaviour, so specifications like
    `⋂ x : A. {x} ⇒ B` (used for `toInt`, `max`, recursion) would need another former for
    application results, and values would have to be well-typed closures, putting a program type
    system inside the semantics.
  - **B. All functions in arrow types, not only programs.** With deterministic functions it is
    still inexact (the determinism gap). With nondeterministic function values (relations) it is
    likely exact, being Castagna's own model. Rejected: evaluation would become
    nondeterministic, and most of the metatheory rests on determinism (the congruence proof,
    the derived total arrow, fixpoint induction).
  - **C. Exactness for programs on first-order domains only.** False: the determinism gap is
    first-order.
- *Why this decision.* Exactness for programs is impossible, and both ways to recover it trade
  away something the proof assistant relies on. Exactness matters for verifying Elixir's
  checker, not for proving things: the missed inclusions are true and exotic, needing a
  function-typed argument with a negation, or negated arrows on a domain with one value. No
  proof assistant has semantic exactness in this sense: Lean, Rocq, Agda and Isabelle have no
  semantic subtyping at all, their checkers are exact only for their own syntactic rules, and
  their functions are deterministic, so the determinism gap is a theorem there too. Castagna's
  relational model is the outlier, chosen for the algorithm, not for faithfulness to programs.
- *What it costs.*
  - For function types, a "no" from the algorithm does not mean false.
  - True inclusions the algorithm misses need derivations in the calculus. Determinism has a
    rule (`Sub.det`: on a domain with at most one value, a function returning outside `B`
    never returns inside it). Continuity has none; it would need a rule about functions that do
    not call their argument, to be added only if a proof needs it. Some such inclusions remain
    out of reach of the calculus, as some truths always will (Gödel).
  - Elixir's checker is not verified complete against anything yet; see the next decision.
- *What it keeps.* One semantics for everything: deterministic, behavioural, the one every
  proof uses. The algorithm is proven sound for it (`subAlg_sound`), so everything Elixir's
  checker accepts is true in the proof assistant.

**Completeness for data types first, the relational model later** (`Complete.lean`,
`CompleteRec.lean`, `Unfold.lean`).

- *What was proven.* For data types (atoms, integers, pairs, unions, negations, the set and
  function kinds, and positive guarded recursion: lists, trees, mutually recursive types), if
  `A ⊆ B` then with enough fuel the algorithm says yes (`subAlg_complete`,
  `subAlg_complete_rec`). For these types, a "no" with ample fuel means the inclusion is false.
- *Root cause, why data types.* Both gaps need arrows. On types without arrows (other than the
  function kind itself), our semantics and Castagna's relational model agree, so the algorithm
  can be complete for the model we use, with no second model. Data types are most Elixir
  types: tuples, lists, atoms, integers, recursive structures.
- *Why this order.* Data-type completeness is a guarantee in the model every proof uses, and the
  relational proof can reuse its machinery: the normal form, the product decomposition, the
  finiteness argument for recursive types, and the witness construction. Only the arrow case
  differs (relations as witnesses, by Castagna's construction).
- *The proof.* Each clause of the normal form is shown empty, kind by kind: if a kind's check
  failed, an explicit value would satisfy the clause (a fresh atom or integer, a set of the right
  rank, a closure, or a pair of witnesses for the components). Non-recursive types go by
  induction on the nesting of pairs. For recursive types, every type the algorithm reaches is
  built from the closed instances of the input's subterms (the closure `cl`; the key equation is
  that unfolding a closed `μ` extends the environment, `open1_tup`), so the explored types come
  from a finite universe, and the induction is on the types of that universe not yet assumed
  empty by the memo.
- *What it gives.* A definite answer for data types, which is what most type checks are.
  Completeness also explains the fuel: for data types enough fuel always exists.
- *What it costs.*
  - A change to the algorithm: pair components are deduplicated, so the types it explores come
    from a finite set (needed for termination on recursive types; soundness is unaffected).
  - Recursion must be guarded (the variable under a pair), as well as positive: unguarded types
    like `μX. X ∨ int` make the normal form loop.
  - The fuel bound is existential: the proof shows enough fuel exists but does not compute it, so
    `alg` takes the fuel as a parameter (`Sub.algFuel`).
  - Function types, and types using `{x}`, `⋃`, `el`, are outside the theorem.
- *The relational model, later.* A second semantics for pure Castagna types only, with functions
  as relations, used to state that the algorithm is exact for Elixir's intended meaning (the
  Frisch–Castagna–Benzaken theorem, formalized). It would verify Elixir's checker; nothing in
  the proof assistant would use it, and the inclusion from relations to programs is already
  `subAlg_sound`. Deferred because it is a verification project for the checker, not part of the
  proof assistant, and it requires no change to the foundation.

**Split the domain: programs never contain sets** (`Domain.lean`, `Split.lean`). Program values
(`PV`: atoms, integers, pairs, closures) form their own small type, and closures capture only
program values. A closure created where a variable holds a set captures the atom `nil` instead.
Programs can still receive and return sets; they never store them in closures.

- *Root cause.* A closure could capture any value, including a set of any rank. A type like
  `int → int` constrains only behaviour on integers, so it contained closures such as
  `fn x -> if is_integer(x), do: x + 1, else: s` for every set `s`. Its members had unbounded
  rank, so it was a proper class, not a set. Since closures had no rank at all, no set built by
  the rules could contain a closure, and quantifying over sets (`⋂ a : sets. … el a …`) could
  never range over function types. That blocked the set-based polymorphic type of `map` at
  function types, and kept the earlier "closures as members of sets" question open.
- *Why this fix.* Elixir's runtime values never include mathematical sets; sets entered closures
  only because the model let environments hold any value. Removing the environment altogether
  would also make function types sets, but captures are essential (`fn x -> x + y end`,
  currying). Removing only the sets is exactly what Elixir needs.
- *What it gives.* Closures have rank 0, like data. Every function type is a set
  (`arr_set`), closures can be members of sets, and set quantification reaches function types,
  so `map ∈ ⋂ a : sets. ⋂ b : sets. ((el a ⇒ el b) ⇒ list (el a) ⇒ list (el b))` covers lists of
  functions. The deferred decision on closures in sets is settled, without a choice operator.
  Elixir's `term()` is the type of program values, `rank 0`.
- *What it costs.*
  - Programs cannot hold mathematical sets in closures (`fn _ -> s` for a set `s`); Elixir code
    never does.
  - The rules that create closures under a context (`letIn`, `fix`) require the variables the
    body can see to hold program values (`Ty.capt`, with the body's closedness bound).
  - `rank 0` now includes closures, so equality of data (`eqv`) needs its own data type
    (`Ty.dataT`).
  - A total arrow whose domain contains sets is empty (applying a closure to a set captures
    nothing of it, and no Elixir function receives sets); total arrows are stated over program
    values. Partial arrows are unaffected.
  - A refactor of the domain, equality, congruence, ranks and the program proofs. Mathematics
    (ZFC, higher-order logic, Cantor) was untouched.
- *Rejected alternative.* Ranking closures by what they capture keeps set-capturing closures:
  each rank slice of `int → int` is a set, but `int → int` itself stays a class, and
  polymorphism over sets works only slice by slice.

## Decisions made by Claude

**The domain** (`Domain.lean`): atoms, integers, pairs, closures with environments of program
values, and Aczel sets `set (α : Type) (f : α → D)`, so `D : Type 1`. Why: Aczel sets model ZFC
inside Lean; closures with environments give a direct big-step semantics. Cost: one universe
level up, and sets indexed by types rather than built from data.

**Sets are opaque to programs.** They fail every runtime test, and no primitive accepts them.
Why: programs then cannot distinguish sets, which is what makes the minimality and congruence
proofs work, and keeps evaluation independent of the set-theoretic part. Cost: programs cannot
compute with mathematical sets; mathematics happens in types and proofs.

**Equality is coinductive bisimilarity** (`Ext.lean`). Sets with the same members are equal;
closures with the same behaviour are equal. Why: extensionality for both sets and functions.
Cost: a coinductive definition, and a congruence proof (Howe's method, `Congr.lean`).

**Mathematical functions are graphs, programs cannot call them, and there is no choice
operator ε.** Programs are closures; mathematical functions are sets of pairs. Application of a
graph is a type, by definite description: `app f a = ⋃ b : any. {b} ∩ ‖({a} × {b}) ∩ el f‖`,
which is the singleton `{f(a)}` when `f` is functional at `a` (a library definition, not yet
written). A program computing a
mathematical function `g` on `A` is specified by `p ∈ ⋂ a : A. {a} ⇒ app g a`; conversely, a
program's graph on a set of inputs is a set (programs are countable), automatically functional
(evaluation is deterministic), and total exactly where the program terminates (not yet
formalized). Choosing an
element is `⋃`-elimination; ZFC choice is a rule. Why: callable graphs would put sets back into
programs, undoing the split, and make evaluation non-computable; ε would add a former for a
convenience. Cost: two notions of function, bridged by the specification above; no global
choice constant (one could be added, conservatively).

**Recursive types are positive-only, interpreted as least fixpoints.** Why: least fixpoints give
induction (Park), the natural reading for finite Elixir data. Greatest fixpoints need no new
former: types have complement, so `νX. F(X) = ¬μY. ¬F(¬Y)`, which is a legal positive `μ`
whenever `X` is positive in `F`. Cost: Castagna also allows recursion through arrow domains
(`μX. X → int`), which is not expressible; it would need step-indexing. Recursion through arrow
codomains is not admissible for fixpoint induction as a least fixpoint (`μX. int → X` holds only
of functions whose chains of returns end), but its greatest fixpoint `νX. int → X` is
expressible; making `ν` types admissible is open.

**Propositions as 0/1 types, logic derived.** Why: no separate logic layer; the type algebra is
the logic. Cost: propositional reasoning needs its own rule (`taut`, decided exactly by truth
tables, `tautCheck_iff`).

**De Bruijn indices** for value and type variables. Why: substitution lemmas are mechanical.
Cost: proofs written in the calculus carry index bookkeeping, which was most of the 170 lines of
Cantor's theorem. A surface syntax with names is the main usability gap.

**One derivation type with facts** (`Kernel.lean`): derivations can state a fact (`have`) and
continue with it, and the algorithm works modulo facts. Why: proofs reuse lemmas without
re-deriving them. Cost: none significant.

**Termination of recursive functions** by an accessibility type (`acc`) or by Park induction with
a β-rule for constants (`valFix`). Why: total correctness needs well-foundedness. Partial
correctness has its own rule (below).

**Fixpoint induction for admissible codomains** (`FixInd.lean`). A new judgment `hasP` (every
result of the program is in the type) and the rules: if the body maps `x ∈ A` into `B` assuming
the function does, then the function is in `A → B` (`Sub.fixIndAdm`), or with a dependent
codomain in `⋂ x : A. {x} → B(x)` (`Sub.fixIndDep`). No termination proof. Why: this is how
Elixir's checker types recursive functions. Examples: `down_partial` (`int → :done`, loops on
odd numbers), `iter_partial` (returns a function), `same_partial` (returns its argument:
`⋂ x : int. {x} → {x}`).

- *Admissible codomains* (`Ty.adm`, `den_adm`): data; singletons `{x}`, of data or of closures;
  program constants; products, unions and intersections; partial arrows into admissible types,
  with any domain; recursive types whose recursion goes through pairs (`list (int → int)`); and
  complements of closure-free types, of arrows into down-closed types (`¬(A → B)`: "returns a
  bad result somewhere"), and of products of such.
- *What it cannot do, by definition.*
  1. Anything the never-returning function fails: termination, totality, "returns on some
     input". The first unfolding never returns, so only partial correctness is provable; total
     correctness uses well-founded induction (`acc`, Park with β).
  2. Codomain properties that fail in the limit: "the returned function diverges somewhere",
     "the result is not the function `g`" (`¬{g}`), infinite unions over conditions on
     functions, finiteness of returned functions. With least-fixpoint recursion this includes
     recursion through arrows: `μX. int → X` holds only of functions whose chains of returns
     end, which every unfolding of `fn _ -> f` satisfies and the function does not. A
     contractive (greatest-fixpoint) reading of such recursion would make it admissible; that is
     the deferred decision on recursion beyond positive types.
- *The proof.* The function is compared with its finite unfoldings, which each meet the
  specification by induction. A terminating run of the function is matched by deep enough
  unfoldings (`Eval.approx`); conversely, a run of an unfolding is matched by a run of the
  function (`Eval.approxRev`: the unfoldings are below the function). Admissibility puts the
  limit of the unfoldings' results in the codomain: for arrows, through applications of deep
  approximations; for singletons, by a bisimulation that uses both directions (`adm_ext`); for
  recursive types, by induction on the nesting of pairs; for complements, through
  down-closure (`den_dn`). Renaming the code of closures, used to build the unfoldings, does not
  change them (`Rn.ext`).

**Keep the behavioural semantics, with the algorithm sound and incomplete.** See the
exactness decision above; the gap theorems document exactly what is lost.

**The fuel is a parameter of the algorithm rule** (`Sub.algFuel`, `Deriv.algF`). Fuel never
affects soundness (running out answers "no"); a proof can request more on large types.

**Truth tables over distinct atoms.** The propositional check enumerated repeated atoms
separately (2^25 rows for 8 atoms), found while writing Cantor's theorem; atoms are now
deduplicated.

## Inductive and coinductive types

Inductive types are `μ` types: no new primitive, and no per-declaration extension of the kernel.
Positivity is a checked function (`Ty.pol`), and folding, unfolding and induction were proven
sound once for every `μ` (`fold`, `unfold`, `park`).

- **Data types**: `nat = μX. :zero ∨ ({:succ} × X)`. Constructors are tagged tuples, so values
  are Elixir data; pattern matching is `case`.
- **Induction**: Park, `F(P) ⊆ P` gives `μF ⊆ P`. **Recursion**: `acc` or Park with β (total),
  fixpoint induction (partial).
- **Inductive predicates** (`Even`, `≤`): `μ` types over values, with arithmetic through program
  constants and singletons.
- **Indexed families** (vectors of length `n`): pair the index with the value under one `μ`,
  then select by the index.
- **Set-sized definitions** (`ω`, closures under rules): the least set closed under the rules,
  by the ZFC rules.
- **Coinductive types**: `νX. F(X) = ¬μY. ¬F(¬Y)`. Coinduction (`P ⊆ F(P)` gives `P ⊆ νF`) is
  Park on the dual. Not yet a library rule; `ν` types are not yet admissible for fixpoint
  induction.
- **Not available**: non-positive types (`μX. X → int`), induction-recursion, inductive types of
  types (types are not values; codes exist as sets through `univ`/`el`), and a declaration
  syntax (`defdata nat = :zero | {:succ, nat}` elaborating to the `μ` type and its rules).

## Summary of costs

| Item | Cost |
|---|---|
| The three formers | Inclusion undecidable in general; a calculus and kernel needed |
| Sets in the domain | Extensional equality, ranks, comprehension machinery |
| Classical logic | Forced by Castagna; propositional steps by truth tables |
| Partial arrows | Total arrows derived (needs Howe congruence); variance by a derived rule |
| Behavioural semantics | Algorithm incomplete for arrows (continuity, determinism) |
| Fixpoint induction | Partial correctness only; codomain must be admissible (inherent: no `¬{g}`, no recursion through arrows under least fixpoints) |
| Programs without sets | Closures cannot hold mathematical sets; `letIn`/`fix` need program-valued captures |
| De Bruijn indices | Proofs verbose until a surface syntax exists |
| ZFC as target | No universes or large cardinals |

## Open

- Completeness against Castagna's relational model (optional; verifies Elixir's checker).
- A surface syntax with named variables and goal-directed tactics.
- Mathematics: induction on ω, arithmetic in the calculus, the infinitude of primes.
- Programs: more partial-correctness rules, Elixir's other data (lists, maps, binaries) in the
  domain.
- Polymorphism: prenex type variables with explicit instantiation; tallying later.
- Gradual typing (`dynamic()`).
- Coinductive types: a library rule for coinduction (Park on the dual), admissibility of `ν`
  types for fixpoint induction (which would cover recursion through arrow codomains).
- Inductive types: examples of inductive predicates and indexed families; a declaration syntax.
- Deferred: recursion through arrow domains (step-indexing).
