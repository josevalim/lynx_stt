# SetTT: a proof assistant on set-theoretic types

A proof of concept, formalized in Lean 4 without `sorry`, of a foundational calculus that
combines the semantic subtyping of Castagna, Frisch and Duboc (the type system being
developed for Elixir) with dependent types, propositions, equality, induction, and
explicitly checked proofs.

Build with `lake build` (Lean `v4.36.0`, no dependencies). Every theorem depends only on
Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## The idea in one paragraph

A type is a set of values: Elixir-like atoms, integers, pairs (tuples), and closures. Subtyping
is set inclusion, so union, intersection and negation are the set operations. Types may mention
terms. Propositions are the types that denote either every value or none, so the connectives of
logic *are* the Boolean connectives of types, and entailment *is* subtyping. Castagna's
decision procedure for subtyping therefore doubles as a decision procedure for the
propositional structure of proofs. What it cannot decide (computation, equality, quantifiers,
induction) is supplied by explicit derivations that a small kernel checks. Every kernel rule is
a theorem about the set semantics, so whatever the kernel accepts is true.

This is the realizability tradition of NuPRL (types as sets of programs, subtyping by
extension). Here it is combined with Castagna's set-theoretic connectives and their
decision procedure. It is neither axiomatic set theory nor a conventional dependent type
theory: there is no typed term syntax and no judgmental equality to keep decidable.

## The calculus

| Syntax | Meaning (as a set of values, under an environment `ρ`) |
|---|---|
| `any`, `empty` | all values, no value |
| `atom a`, `atoms`, `int` | the singleton `a`, all atoms, all integers |
| `prod A B` | pairs of a value of `A` and a value of `B` |
| `arr A B` = `Π x:A. B` | closures that, applied to any `u ∈ A`, terminate in `B[x := u]` |
| `or`, `and`, `not` | union, intersection, complement (over all values) |
| `mu A`, `tvar n` | recursive types, guarded by products: the unique fixpoint |
| `all A B` = `⋂ x:A. B` | intersection of `B` over the values of `A` |
| `ex A B` = `⋃ x:A. B` | union of `B` over the values of `A` |
| `eq a b`, `lt a b` | propositions: `a` and `b` evaluate to the same value / a smaller one |
| `sing a` | the singleton of the value of `a` |
| `univ j` | the codes of the types of level `j` (`U_j`) |
| `univL a` | the codes of the types of the level computed by `a` (universe polymorphism) |
| `el t` | the type whose code is the value of `t` |
| `lfp A` | the least fixpoint of `X ↦ A`, for `X` positive: inductive predicates |
| `allT A`, `exT A` | `⋂ X. A` and `⋃ X. A` over all sets of values: impredicative quantification |
| `holds t` | the proposition that the type with code `t` is inhabited |
| `ext a b` | the proposition that `a` and `b` are extensionally equal (applicatively bisimilar) |

Derived forms include refinements `{x:A | P} = ⋃x:A. ({x} ∧ P)`, implication `¬P ∨ Q`, and
dependent pairs `⋃x:A. {x} × B`. Arrow types follow Castagna's interpretation: they constrain
only the arguments in their domain, so `arr empty any` is the type of all functions and an
intersection of arrows is an overloaded function. The arrow-decomposition rule of the
subtyping algorithm is sound for this interpretation.

Terms are an untyped call-by-value λ-calculus with pairs and recursive closures
(`fix`), and primitive operations: integer arithmetic and comparisons, and an equality guard
on data (`==`), defined only on data so that functions are never compared by their code. They also have Elixir's `case` with runtime type tests (`Test`: atoms, integers,
tuples, functions and their Boolean combinations). A `case` on a variable refines the
variable's type in place in each branch, by the test and by its negation: this is
occurrence typing.

## Universes

Types are values. The term `code f a b` builds the code of a type: `f` is a type former, and
`a`, `b` are its arguments. The code of `Π x : A. B x` takes its codomain as a *function*
from `A` to codes, as Lean's `(x : A) → B x` does, so codes need no binders and functions
can compute them. Codes are interpreted by a relation `Interp j` between a code and the set
it denotes (`SetTT/Semantics.lean`). The relation is inductive, so the interpretation of a
Π-code can range over the codes its codomain function computes. It is indexed by a level,
and the code of `U k` is only interpreted at levels above `k`. This rules out `U : U` and
Girard's paradox.

- `InterpAt.det`: each code has exactly one meaning, across all levels.
- `Interp.mono`: universes are cumulative.

`decode` turns a code tree into a type. Codes in `U_j` must be closed: their recursive type
variables have no meaning outside the `μ` that binds them. The checker `wfCode` accepts
well-formed code trees, and `wfCode_sound` proves that a well-formed code denotes its
decoding. Before running the algorithm, the kernel's subtyping replaces `el t` by the
decoding of `t`, so the decision procedure applies to codes too.

This yields, with every example checked by the kernel inside Lean (`SetTT/ExamplesUniverse.lean`):

- the hierarchy: `nat : U₀`, `U₀ : U₁`, and `Π (A : U₀). A → A : U₁`. The kernel rejects
  `U₀ : U₀` and `Π (A : U₀). A → A : U₀`: universes are predicative.
- polymorphism: `id : Π (A : U₀). A → A`, `id nat zero : nat`, and the free theorem
  `∀ (A : U₀) (x : A). id A x = x`.
- first-class type families: `List : U₀ → U₀` is a function, `List nat : U₀`, and
  `length : Π (A : U₀). List A → nat`, with `length nat [0, 0] = 2` and
  `∀ A. length A [] = 0`.
- large elimination: `T : bool → U₀`, computed by `case`, and `pick : Π (b : bool). T b`.
- dependent pairs: `(nat, zero) : Σ (A : U₀). A`, as `⋃ x : A. {x} × B x`.
- indexed families as refinements: `Vec A n = {l : List A | length A l = n}`, with
  `[] : Vec nat 0` and `[zero] : Vec nat 1`.

## Extensional equality (`SetTT/Congruence.lean`, `SetTT/Extensional.lean`)

Equality is applicative bisimilarity (`Ext`): two values are equal when they are equal data,
or functions that, applied to any argument, terminate together with equal results, to any
depth. The key theorem is that bisimilarity is a congruence (`ext_subst`). This is the
property Howe's method establishes; we prove it differently:

1. **A step-indexed logical relation `V n`**, over evaluation that counts applications.
   Functions are related when *related* arguments give related results within the step
   budget.
2. **Its fundamental lemma.** Every term is related to itself under related substitutions. The
   proof is by structural induction on terms, with Löb induction on the index for recursive
   closures.
3. **The bridge.** Step-indexed relations are usually not transitive, so `V` is used only as a
   bridge: bisimilarity is included in `V` (using the fundamental lemma on function bodies),
   and `V` in both directions is bisimilarity. Transitivity comes from bisimilarity, which is
   transitive by construction.

The congruence holds because programs cannot inspect closures: tests see only their kind, and
equality on data (`==`) is undefined on functions and codes.

On top of the congruence:
- singletons are taken up to bisimilarity;
- quantification over sets (`∀X`, `∃X`, least fixpoints) ranges over bisimilarity-closed sets;
- the interpretations of type variables are closed.

Then every type is closed under bisimilarity, and the first-order side condition disappears
from every rule (application, rewriting, quantifiers, refinements, dependent pairs). The
examples include:
- two syntactically different functions proven equal by funext (`fg_eq`);
- η as an equation (`etaNot_eq`);
- rewriting under a λ: `f = g → (fun x -> f x) = (fun x -> g x)` (`congLam_ok`).

## Design decisions

- **Semantics before syntax.** Each judgment is defined by the model (`SetTT/Typing.lean`):
  `Sub Γ A B` is inclusion under every environment satisfying `Γ`, and `Has Γ e A` means that `e`
  terminates with a value of `A`. Typing rules are theorems, not axioms.
- **Recursive types.** `mu A` is defined by iterating its body `size v + 1` times from the empty
  set. Because recursion is guarded by products, membership of `v` only depends on smaller
  values. This gives a unique fixpoint even with negation (`den_mu`). It is the semantic
  counterpart of the regularity and contractivity conditions of the thesis.
- **Propositions are truth values.** `isProp` types denote all values or none, so logic is
  classical and proofs are irrelevant. The proof of a proposition is any value, conventionally
  the atom `ok`. What carries information is the derivation, and the program inside it.
- **Induction is recursion.** `fix` is typed `Π x:A. B` when, in its body, the function itself
  is only available on `{y : A | y < x}`, by value size (`Has.fix`). A recursive function into
  a proposition is a proof by induction, and `allArr` turns it into a `∀`. This works for every
  recursive type at once (naturals, lists, trees) with no per-type eliminators.
- **Equality is extensional.** `a = b` holds when both sides evaluate to applicatively
  bisimilar values: equal data, or functions that agree on every argument, to any depth.
  - Bisimilarity is a congruence (`ext_subst`, see below).
  - Every type denotes a bisimilarity-closed set (`den_closed`).
  - Types depend on their variables only up to bisimilarity (`den_env`).

  So rewriting is Leibniz substitution anywhere in a type, including inside function bodies,
  and function extensionality and η are equations.
- **Dependent elimination by occurrence typing.** In a branch, a variable of singleton type is
  equal to the atom (`atomEq`), and the conversion checker uses the refined types of variables
  to reduce `case`. For example, `not (not b)` normalizes to `true` in the branch where `b : true`.
- **Disjointness is no-confusion.** Terms of disjoint types are different (`neq`), so
  injectivity and no-confusion of constructors come for free from the type algebra.

## The kernel

`SetTT/Kernel.lean` defines derivations `D` and the checker `infer : Ctx → D → Option (Tm × Ty)`.
It returns the program a derivation builds and its type. The side conditions are decided by:

- **`subAlg` / `subC`** (`Subtype.lean`, `Conv.lean`): Castagna's algorithm on disjunctive normal
  forms, run directly on our types.
  - μ-types are unfolded.
  - Products are decomposed by subsets of negative literals, with memoization, which is what
    decides recursive types coinductively.
  - Arrows are decomposed by subsets of positive literals.
  - Dependent and propositional subterms are opaque literals: a clause is empty when it contains
    a literal and its negation. With the propositions of the context added as hypotheses, the
    algorithm decides classical propositional entailment.
  - Structural rules handle `Π`, `⋂` and `⋃`.
- **Elaboration of types before subtyping** (`Universe.lean`):
  - codes are decoded;
  - `U (int k)` becomes `U k`;
  - an implication between propositions, written `∀ h : P. Q`, becomes `¬P ∨ Q`;
  - the hypotheses of the context are elaborated in the same way.
- **`convAlg`** (`Conv.lean`): a normalizer that never goes under binders. It does β-reduction
  when the argument is atomic or when a type synthesizer (`synth`) shows that it terminates.
  It also computes projections and primitive operations on literals. It reduces any `case`
  whose scrutinee's type decides the test, or whose scrutinee the hypotheses equate to an
  atom.
- **`evalProp`** (`Logic.lean`): decides closed propositions by evaluation.
- **`certOK`** (`Logic.lean`): checks linear-arithmetic certificates, which are nonnegative
  combinations of hypotheses and of the negated goal that cancel to a negative constant.
  Certificates are found outside the kernel.

## What is proven

| Theorem | Statement |
|---|---|
| `den_mu` | a guarded recursive type is the fixpoint of its body |
| `ext_subst` | **bisimilarity is a congruence**: substituting bisimilar values, or a terminating term for its value, into any term gives bisimilar results |
| `den_closed`, `den_env`, `den_inst_ext` | types are closed under bisimilarity, depend on their variables up to it, and instantiating a binder with a term is binding its value anywhere |
| `Has.fix`, `Has.app`, `Has.case`, `Has.rewrite`, … | the typing and proof rules are sound |
| `subAlg_sound` | the subtyping algorithm, with memoization for recursive types, is sound |
| `convAlg_sound` | conversion preserves evaluation under the context |
| `infer_sound`, `check_sound` | what the kernel accepts holds in the model |
| `consistent` | no derivation proves the empty type |
| `InterpAt.det`, `Interp.mono` | a code has one meaning, the same at every level of the cumulative hierarchy |
| `wfCode_sound`, `Has.code`, `Sub.el_decode` | well-formed code trees are codes, and denote their decoding |
| `Sub.el_conv` | convertible codes denote the same type (large elimination) |
| `check_true` | a closed proposition the kernel proves is true |
| `Has.fstDep`, `Has.sndDep` | dependent projections |
| `Has.fixM`, `Has.fix2` | recursion decreasing lexicographically in two measures; mutual recursion as one function with an intersection of arrow types |
| `evalProp_sound`, `Holds.decide` | closed propositions decided by evaluation |
| `Holds.linarith`, `certOK_sound` | linear integer arithmetic by certificates |
| `Holds.eqv_true`, `Holds.eqv_false` | equality guards yield equations and disequations |
| `den_pol`, `den_lfp`, `Sub.lfp_ind` | positivity gives monotonicity; positive least fixpoints are fixpoints (Knaster–Tarski); rule induction |
| `Has.allT_intro`, `Has.allT_elim`, `Holds.exT_elim` | impredicative second-order quantification |
| `Holds.holds_of_el`, `Holds.holds_elim` | propositions from the inhabitation of types |
| `Has.find` | a proof of `∃ n : nat. p n = true` yields the witness found by search |
| `Has.codeL`, `Has.codeUnivV`, `Sub.univL_le` | universe polymorphism: codes at levels given by terms, `U ℓ : U (ℓ + 1)`, cumulativity |
| `Bisim.refl/symm/trans`, `Holds.funext`, `Holds.eta_fun`, `Holds.eq_of_ext` | extensional equality is an equivalence, with funext and eta, and is equality on data |
| `Has.of_mem` | casting along a proven inclusion: extensional equality of types |

`SetTT/Examples.lean` has proofs checked by `decide` inside Lean's kernel (no compiler in the
trusted base):

- `not : (true → false) ∧ (false → true)`, and from it `not : bool → bool` by subtyping.
- `∀ b : bool. not (not b) = b`, by case analysis with occurrence typing.
- `add : nat → nat → nat` with `nat = μX. zero ∨ {succ, X}`, its termination checked by value
  size.
- `∀ n : nat. add 0 n = n`, by induction: a recursive proof, using conversion, the induction
  hypothesis, rewriting, and pair eta with a singleton type.
- No confusion (`{succ, n} ≠ zero`), from disjoint types.
- Excluded middle, decided by the subtyping algorithm.
- Modus ponens from hypotheses in the context, decided by the subtyping algorithm.

`zeroAdd_eval` then transfers the kernel-checked proof to a plain fact about evaluation:
for every value `u` of `nat`, `add 0 u` evaluates to `u`.

## The logic (`SetTT/Logic.lean`, `SetTT/ExamplesLogic.lean`)

Each extension is a semantic theorem and a kernel rule. Each has examples checked by `decide`:

- **Dependent pairs.** `Σ x : A. B` is `⋃ x : A. {x} × B`. Its projections are typed
  dependently, and `Σ ≤ C` holds when the second component is included in `C` under its
  witness. Example: `unpack : Π (p : Σ (A : U₀). A). fst p`.
- **Implication and negation.** An implication is proved by introducing its hypothesis as a
  variable (`∀ h : P. Q`). Elaboration turns it into `¬P ∨ Q` for the algorithm, so
  contraposition and modus ponens are subtyping. Example: `(P → Q) → ¬Q → ¬P`.
- **Termination.**
  - Recursion may decrease lexicographically in two measures (`fixM`). Example: tail-recursive
    addition, whose accumulator grows.
  - The size order is transitive (`ltTrans`), and pairs compare by components (`ltPairL`,
    `ltPairR`, `ltPairCongr`). Example: `half`.
- **Deciding closed propositions** by evaluation (`decide`), like Lean's `by decide`.
- **Guards.** Integer comparisons and data equality are primitives that return `true` or
  `false`. A `case` on their outcome gives the branches the corresponding facts:
  `eqvTrue`/`eqvFalse` turn the outcome of `==` into an equation or a disequation, and the
  normalizer reduces with these facts. Example: `∀ a b : int. a ≤ max a b`, by cases on the
  guard, conversion, and linear arithmetic.
- **Linear integer arithmetic** (`linarith`), checking certificates the way Lean's `omega`
  and `linarith` find them. Example: `∀ a b : int. a ≤ b → a < b + 1`.
- **Predicates as propositions.** `holds (P n)` is the proposition that the type `P n` is
  inhabited, as Lean's `Nonempty`. Example: `∀ (P : nat → U₀). (∀ n. P n) → P 0`. Codes of
  equations hold their sides as thunks, so they can compute.
- **Inductive predicates** as least fixpoints of positive types (`lfp`):
  - folding and unfolding (Knaster–Tarski);
  - rule induction into any closed type;
  - inductive relations, such as transitive closures, through membership propositions.

  Examples: even numbers, and `Even ⊆ Nat` by rule induction.
- **Mutual recursion** as one recursive function with an intersection of arrow types (`fix2`).
  Example: `length : (EvenList → EvenNat) ∧ (OddList → OddNat)`.
- **Impredicative quantification** over all sets of values (`allT`, `exT`). This is second-order
  logic and System F polymorphism at the level of types. Examples: `id : ∀X. X → X`, and
  Leibniz equality, `a = b → ∀X. a ∈ X → b ∈ X`.
- **Choice over the naturals** (`find`): a proof that a decidable predicate holds for some
  natural yields the least witness, computed by search.
- **Universe polymorphism.** Levels are integers, and `univL ℓ` is the universe of level `ℓ`.
  Examples:
  - `id : Π (ℓ : level) (A : U ℓ). A → A`;
  - `U ℓ : U (ℓ + 1)`;
  - `List : Π (ℓ : level). U ℓ → U ℓ`.
- **Extensional equality.** `=` and `ext` both mean applicative bisimilarity. Equality has
  function extensionality and η, rewriting works under binders, and on data it is equality of
  values. Examples: two different functions are equal by funext, and `not = fun b -> not b`.
- **Extensional equality of types** is mutual inclusion, with membership as a proposition. A
  term casts along a proven inclusion (`ofMem`). For propositions, equivalence is equality as
  types, which is propositional extensionality. Example: a coercion
  `Π (A B : U₀). (∀ x : A. x ∈ B) → A → B` along an inclusion the algorithm cannot see.

## Compared with Lean

Lean's main proof facilities are now expressible: dependent functions and pairs, universes and
universe polymorphism, impredicative quantification, inductive types and predicates,
recursion on measures, mutual recursion, decidable propositions, arithmetic, choice over
countable domains, function extensionality, and rewriting under binders. The remaining
differences are of three kinds.

**Deliberate.** These follow from semantic subtyping:

- **Typed function extensionality is unsound.** Lean's `(∀ x : A, f x = g x) → f = g` cannot hold
  here. A function belongs to many arrow types at once, so two functions that agree on `A`
  can be told apart by another arrow type. With semantic subtyping, function extensionality is
  necessarily over all arguments, which is what equality provides.
- **There is no general choice.** Values must be computed, and proofs carry no data. Choice
  holds over decidable predicates on countable domains (`find`), as in Lean's `Nat.find`.

**Work in progress.**

- **Quotients.** With extensional equality, an equivalence class can be a value compared
  extensionally, such as the characteristic function of the class for a decidable relation.
  Quotient types and their lift need a type former and rules built on that representation.
- **Definitional η and reduction under binders in the normalizer.** Both are now sound as
  equations, by the congruence, but the conversion checker does not yet perform them; they are
  proved with funext and rewriting.
- **An impredicative universe of propositions as values.** Quantifying over propositions and
  predicates is impredicative here (`allT`), but codes of propositions live in the predicative
  hierarchy. A universe of truth values that can be passed around as data needs a
  non-computational code former.

**Surface.** Elaboration from Elixir syntax, implicit arguments, and tactics. Derivations are
still written by hand. Tactics are untrusted, since the kernel rechecks what they produce.
