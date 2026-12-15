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
For data types, the algorithm is complete (see below).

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

**Do not pursue exactness.** Exactness for programs is impossible (both gaps above). It could be
had by changing the semantics: membership in arrow types by declared interface (CDuce), or
nondeterministic function values (relations). Both were rejected: the first loses the
behavioural reading of arrows that program proofs rely on; the second loses determinism, on which
most of the metatheory rests. No proof assistant has semantic exactness in this sense; Lean and
Isabelle have no semantic subtyping at all, and their functions are deterministic.
Cost: some true inclusions about programs need manual derivations, or are out of reach until a
rule is added (a determinism rule was added: `Sub.det`; continuity has none).

**Completeness for data types first, the relational model later.** Completeness of the
algorithm holds where the gaps cannot arise, so it is proven there first. Completeness against
Castagna's relational model (which would verify Elixir's checker against its intended meaning)
is optional future work.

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
induction (Park), the natural reading for finite Elixir data. Cost: Castagna also allows
recursion through negation and arrow domains (`μX. X → int`), which is not expressible; a
contractive recursion would add it. Deferred.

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

## Completeness for data types

For data types (atoms, integers, pairs, unions, negations, the set and function kinds, and
positive guarded recursion: lists, trees, mutually recursive types), the algorithm is complete:
if `A ⊆ B` then with enough fuel it says so. So for these types, a "no" with ample fuel means
the inclusion is false.

- `subAlg_complete` (`Complete.lean`): non-recursive types, by induction on the nesting of pairs.
- `subAlg_complete_rec` (`CompleteRec.lean`): recursive types.

Both proofs show each clause of the normal form empty, kind by kind. If a kind's check failed, an
explicit value would satisfy the clause: a fresh atom or integer, a set of the right rank, a
closure, or a pair of witnesses for the components.

For recursive types, unfolding does not decrease anything, so termination needs finiteness:

1. **A change to the algorithm**: pair components are deduplicated, so the types it explores are
   Boolean combinations of a finite set.
2. **The closure** (`cl`): every type the algorithm reaches is built from the closed instances of
   the input's subterms, with free type variables replaced by their enclosing `μ` types. The key
   equation is that unfolding a closed `μ` is the same as extending that environment
   (`open1_tup`, `Unfold.lean`).
3. **The induction** is on the number of types of this finite universe not yet assumed empty by
   the memo. Each recursive call assumes one more, so the witness argument applies unchanged.

The recursion must be guarded (the variable occurs under a pair) as well as positive. Unguarded
types like `μX. X ∨ int` make the normal form loop.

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
- Deferred: recursion beyond positive types.
