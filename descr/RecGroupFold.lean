module

public import Erlang.program
public import RecGroupTuples
public import RecGroupOptNest

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Operations folding optimized operations over their own results, for any recursive node. Each step of such a fold
climbs one level of the leveled classes above the types with arrows of a group (`env_levelsFAC`); the number of steps
only depends on the literals of the inputs, which the plain operations compute the same at every call depth, so the
levels are chosen once the inputs are known (`group_fold_setup`: `∀ d M`, levels up to `M`).

* Fold bounds: `vcost` (literals without negations, `process_tuples_values/1`), `lineCost`/`fcost` (lines with
  negations, `tuple_bdd_fetch_lines/3`: one level per negation, one per pair a projection may split into, one for the
  union), computed from the lines `no_negsU`/`dnf_negU` give the same at every call depth (`fetch_bound`).
* Leveled copies of the phase-1 projections (`prepend_pairL` … `static_fetchL`) take element types `B` with an
  `OptBase` and a `TupEx`, and levels `F` whose optimized operations climb one level; the non-optimized parts are
  `take_pairO`, `split_pairsO`, `keeps_fullO`, `pos_sizeO`, `size_at_leastO`, `leaf_fetchO` (as the phase-1 lemmas,
  over an `OptBase` instead of an `LEF`).
* The literal elements of a group's types get the semantics of the semantic class `Ty` (`OptBase.transferD`), and
  emptiness of their tuple fields is exact through the maps over `Ty`, in the class `Tp` one up (`tupEx_up`).
* Results: `g_values`, `g_fetch` (static inputs), `g_insert_long`, `g_same_fetch`, and the laws `g_values_*`,
  `g_fetch_*`, `g_insert_fetch`, `g_insert_other` (inserted maps are fixed at every call depth, so a second deep
  invariant covers them). -/

/-- The packages of the map laws, from a deep invariant of a group. -/
theorem gpkgL_of {Nd L : List Term} {N : Nat} (G : GrpOk Nd L N) (d : Nat) : ∃ K, GPkgL Nd L N d K := by
  obtain ⟨K, ex⟩ := claim_all G.g G.no G.dc (d + 1) (Nat.le_refl _)
  obtain ⟨K', gcs⟩ := gclassA_uniform G.g G.no (d + 1)
  refine ⟨K + K', ⟨(gcs (d + 1) (Nat.le_refl _)).monoK (by omega), (ex [] (invA_nil (d + 1))).mono (by omega),
    fun T t => ?_, G.g.hN, G.g.leaf⟩, (gcs d (by omega)).monoK (by omega)⟩
  exact tda_mono (Nat.zero_le _) (tda_zero (td_tyT G.g G.no 0 T t))

/-- The laws folding optimized operations, for any recursive node: a deep invariant covering the inputs gives the
packages of the types with arrows of every depth, and, for any depth `d` and number of steps `M`, leveled classes
above the types with arrows of depth `d` whose optimized operations climb one level up to level `M`, inside a semantic
class `Ty` with exact checks, itself inside a semantic class `Tp` holding the maps over `Ty`. -/
theorem group_fold_setup {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (ins : List Term) :
    ∃ (Nd L : List Term) (N : Nat), node ∈ Nd ∧ (∀ a ∈ ins, HashD N (· ∈ L) a) ∧
      (∀ d, ∃ K, GPkgL Nd L N d K) ∧ ∀ d M, ∃ (K Kp Kl : Nat) (Fn Ty Tp : Term → Prop) (F : Nat → Term → Prop),
        SPkg Fn Nd Ty nodeExp K ∧ SPkg Fn Nd Tp nodeExp Kp ∧ (∀ {x}, Ty x → Tp x) ∧
        (∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w) ∧ (∀ {x}, MapC Fn Ty x → Tp x) ∧
        (∀ {i a}, F i a → F (i + 1) a) ∧ (∀ i, F i (.atom "term")) ∧ (∀ i, F i (.map [])) ∧
        (∀ {a}, TDA Nd L N d a → F 0 a) ∧ (∀ {i a}, F i a → Ty a) ∧
        (∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl []) ∧
        (∀ {x}, TDA Nd L N d x → ∀ w, GDen Nd L N d x w ↔ TDen Nd Ty x w) := by
  obtain ⟨k, v, S, A, rfl, env, hn, dis⟩ := recursive_node_spec cn rn
  obtain ⟨L, N, G, hx⟩ := grp_covers (k := k) env hn dis ins
  refine ⟨_, L, N, root_mem, hx, gpkgL_of G, fun d M => ?_⟩
  obtain ⟨C, K, Kl, F, sp, mono, fT, fN, inF, sub, cg, ops⟩ := env_levelsFAC env hn dis G.g G.no d M
  have acov := acov_env (k := k) env hn dis
  obtain ⟨Kp, sp'⟩ := spkg_FA G.g G.no acov d (C + 1)
  have e : d + 1 + (C + 1) = d + 1 + C + 1 := by omega
  rw [e] at sp'
  have up : ∀ {x}, TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C) x →
      TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C + 1) x :=
    fun h => td_monoNA (Nat.le_succ _) h
  refine ⟨K, Kp, Kl, _, _, _, F, sp, sp', up, fun hx w => gdw_transferFA sp.gc sp'.gc up hx w,
    fun h => Or.inr h, mono, fT, fN, inF, sub, fun i hi => ?_, fun hx w => (tda_liftFA G.g G.no sp.gc hx).2 w⟩
  obtain ⟨od, oi, ou⟩ := ops [] i hi
  exact OptAt.mk3 ou oi od

/-! Folds whose steps know the elements still to fold. -/

theorem foldl1_rel_atB {m : Nat} (f : Term) (R : List Term → Term → Prop) (l : List Term)
    (step : ∀ pre x a, (∃ rest, pre ++ x :: rest = l) → R pre a → ∃ a', R (pre ++ [x]) a' ∧
      (D m).pure f #[x, a] = .ok a') :
    ∀ (rest pre : List Term) acc, pre ++ rest = l → R pre acc →
      ∃ r, R (pre ++ rest) r ∧ Erlang.lists.«foldl_1/3» (D m) f acc (Term.list rest) = .ok r := by
  intro rest
  induction rest with
  | nil => intro pre acc _ h; exact ⟨acc, by simpa using h, by simp [Erlang.lists.«foldl_1/3»]⟩
  | cons x xs ih =>
    intro pre acc e h
    obtain ⟨a', h', run⟩ := step pre x acc ⟨xs, e⟩ h
    obtain ⟨r, hr, rest⟩ := ih (pre ++ [x]) a' (by simpa using e) h'
    refine ⟨r, by simpa using hr, ?_⟩
    rw [Erlang.lists.«foldl_1/3».eq_def]
    simp only at rest ⊢
    simp only [run, Lynx.Except.ok_bind]
    exact rest

/-- Folds at a call depth whose steps keep a relation between the elements folded so far and the accumulator, knowing
the elements still to fold. -/
theorem foldl_rel_atB {m : Nat} (mo nm : String) (caps : Array Term) (R : List Term → Term → Prop) (l : List Term)
    (step : ∀ pre x a, (∃ rest, pre ++ x :: rest = l) → R pre a → ∃ a', R (pre ++ [x]) a' ∧
      (D m).pure (.function false mo nm 2 caps) #[x, a] = .ok a') (acc : Term) (h : R [] acc) :
    ∃ r, R l r ∧ Erlang.lists.«foldl/3» (D m) (.function false mo nm 2 caps) acc (Term.list l) = .ok r := by
  obtain ⟨r, hr, run⟩ := foldl1_rel_atB (.function false mo nm 2 caps) R l step l [] acc (by simp) h
  refine ⟨r, by simpa using hr, ?_⟩
  cases l with
  | nil =>
    have e : acc = r := by simpa [Term.list, Erlang.lists.«foldl_1/3», pure, Except.pure] using run
    subst e
    simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  | cons x xs =>
    rw [Erlang.lists.«foldl_1/3».eq_def] at run
    simpa [Erlang.lists.«foldl/3», Lynx.Except.guard, Erlang.erlang.«is_function/2», Term.list] using run

/-! Lengths of term lists. -/

/-- The length of a term list. -/
def tlen : Term → Nat
  | .cons _ t => tlen t + 1
  | _ => 0

theorem tlen_list : ∀ l : List Term, tlen (Term.list l) = l.length
  | [] => rfl
  | _ :: l => by simp [tlen, tlen_list l]

/-- The number of elements of a literal without negations. -/
def pieceLen : Term → Nat
  | .tuple ⟨[_, l]⟩ => tlen l
  | _ => 0

theorem pieceLen_eq (tag : Term) (l : List Term) : pieceLen (.tuple #[tag, Term.list l]) = l.length := by
  simp [pieceLen, tlen_list]

/-- The levels `process_tuples_values/1` climbs on literals without negations. -/
def vcost (P : List Term) : Nat := (P.map fun p => pieceLen p + 1).sum

theorem vcost_append (P Q : List Term) : vcost (P ++ Q) = vcost P + vcost Q := by
  simp [vcost]

theorem vcost_single (p : Term) : vcost [p] = pieceLen p + 1 := by
  simp [vcost]

/-! Folds of optimized unions over leveled classes. -/

section
variable {F : Nat → Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat}
  (mono : ∀ {i a}, F i a → F (i + 1) a)

include mono in
theorem lvl_le {i j : Nat} {a : Term} (le : i ≤ j) (h : F i a) : F j a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  induction k with
  | zero => exact h
  | succ k ih => exact mono (ih (by omega))

variable (ops : ∀ i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K [])
include mono ops

/-- The fold of `opt_union/2` over element types of a level climbs one level per element and unites their values. -/
theorem union_elementsL {n : Nat} (hn : K ≤ n) (fN : F 0 (.map [])) (dN : ∀ v, ¬den (.map []) v) (j : Nat)
    (l : List Term) (hl : ∀ e ∈ l, F j e) (hj : j + l.length ≤ M) :
    ∃ r, F (j + l.length) r ∧ Erlang.lists.«foldl/3» (D (n + 1))
      (.function false "Elixir.Module.Types.Descr" "opt_union" 2 #[]) (.map []) (Term.list l) = .ok r ∧
      ∀ y, den r y ↔ ∃ e ∈ l, den e y := by
  obtain ⟨r, ⟨hr, sr⟩, run⟩ := foldl_rel_atB (m := n + 1) "Elixir.Module.Types.Descr" "opt_union" #[]
    (fun pre a => F (j + pre.length) a ∧ ∀ y, den a y ↔ ∃ e ∈ pre, den e y) l
    (fun pre x a ⟨rest, e⟩ ⟨ha, sa⟩ => by
      have len : pre.length + 1 + rest.length = l.length := by rw [← e]; simp; omega
      obtain ⟨c, hc, rc, sc⟩ := (ops (j + pre.length) (by omega)).opt_union
        (lvl_le mono (Nat.le_add_right _ _) (hl x (by rw [← e]; simp))) ha hn
      refine ⟨c, ⟨by simpa [Nat.add_assoc] using hc, fun y => ?_⟩, ?_⟩
      · rw [sc, sa]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro (h | ⟨e, me, h⟩)
          · exact ⟨x, Or.inr rfl, h⟩
          · exact ⟨e, Or.inl me, h⟩
        · rintro ⟨e, me | rfl, h⟩
          · exact Or.inr ⟨e, me, h⟩
          · exact Or.inl h
      · rw [Erlang.program.«Elixir.Module.Types.Descr:opt_union/2».pure]
        simpa [Elixir.Module.Types.Descr.«opt_union/2»] using rc)
    (.map []) ⟨lvl_le mono (Nat.zero_le _) fN, fun y => by simp [dN y]⟩
  exact ⟨r, hr, run, sr⟩

/-- The fold of `process_tuples_values/1` over literals without negations of element types of the bottom level climbs
at most the number of their elements plus one per literal, and unites the values of their positions. -/
theorem values_piecesL {E : Term → Prop} (inE : ∀ {a}, E a → F 0 a) (fN : ∀ i, F i (.map []))
    (fT : ∀ i, F i (.atom "term")) (dN : ∀ v, ¬den (.map []) v) (dT : ∀ v, den (.atom "term") v)
    (emp : ∀ {a}, E a → ∃ b : Bool, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) a = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ v, ¬den a v))
    {n : Nat} (hn : K ≤ n) (P : List Term) (tP : ∀ p ∈ P, Piece E p) (hP : vcost P ≤ M) :
    ∃ r, F (vcost P) r ∧ Erlang.lists.«foldl/3» (D (n + 2))
      (.function false "Elixir.Module.Types.Descr" "-process_tuples_values/1-fun-0-" 2 #[]) (.map []) (Term.list P) = .ok r ∧
      ∀ y, den r y ↔ ∃ p ∈ P, PieceVal den p y := by
  obtain ⟨r, ⟨hr, sr⟩, run⟩ := foldl_rel_atB (m := n + 2) "Elixir.Module.Types.Descr" "-process_tuples_values/1-fun-0-" #[]
    (fun pre a => F (vcost pre) a ∧ ∀ y, den a y ↔ ∃ p ∈ pre, PieceVal den p y) P
    (fun pre x a ⟨rest, ex⟩ ⟨ha, sa⟩ => by
      have mx : x ∈ P := by rw [← ex]; simp
      have cost : vcost pre + vcost [x] + vcost rest = vcost P := by
        rw [← ex, show pre ++ x :: rest = pre ++ [x] ++ rest by simp, vcost_append, vcost_append]
      obtain ⟨tag, l, rfl, g, hl⟩ := tP x mx
      rw [vcost_single, pieceLen_eq] at cost
      -- The value of the literal.
      have empties : ∀ e ∈ l, (D (n + 1)).pure (.function false "Elixir.Module.Types.Descr" "empty?" 1 #[]) #[e] =
          .ok (boolAtom (bp (∀ v, ¬den e v))) := by
        intro e me
        obtain ⟨b, rb, sb⟩ := emp (hl e me)
        rw [Erlang.program.«Elixir.Module.Types.Descr:empty?/1».pure, rb n hn]
        congr 2
        cases b <;> cases h : bp (∀ v, ¬den e v) <;> simp_all
      have hany := any_list (D (n + 1)) _ _ _ (fun e => bp (∀ v, ¬den e v)) l empties
      obtain ⟨val, hval, rval, sval⟩ : ∃ val, F l.length val ∧
          Elixir.Module.Types.Descr.«-process_tuples_values/1-fun-0-/2» (D (n + 1)) (.tuple #[.atom tag, Term.list l]) a =
            Elixir.Module.Types.Descr.«opt_union/2» (D (n + 1)) val a ∧
          ∀ y, den val y ↔ PieceVal den (.tuple #[.atom tag, Term.list l]) y := by
        by_cases emp : ∃ e ∈ l, ∀ v, ¬den e v
        · have t : (l.any fun e => bp (∀ v, ¬den e v)) = Bool.true := by
            obtain ⟨e, me, he⟩ := emp
            exact List.any_eq_true.mpr ⟨e, me, bp_true.mpr he⟩
          refine ⟨.map [], fN _, ?_, fun y => ?_⟩
          · simp [Elixir.Module.Types.Descr.«-process_tuples_values/1-fun-0-/2», hany, t, boolAtom,
              Lynx.Except.andAlso, Erlang.erlang.«/=/2», pure, Except.pure]
          · simp only [dN y, false_iff]
            rintro ⟨tag', l', e, ne, -⟩
            simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.atom.injEq, and_true] at e
            obtain ⟨rfl, e⟩ := e
            obtain rfl := list_inj e
            obtain ⟨e', me', he'⟩ := emp
            obtain ⟨y', hy'⟩ := ne e' me'
            exact he' y' hy'
        · have f : (l.any fun e => bp (∀ v, ¬den e v)) = Bool.false := by
            cases h : l.any fun e => bp (∀ v, ¬den e v)
            · rfl
            · obtain ⟨e, me, he⟩ := List.any_eq_true.mp h
              exact absurd ⟨e, me, bp_true.mp he⟩ emp
          have ne : ∀ e ∈ l, ∃ y', den e y' := fun e me =>
            Classical.byContradiction fun h => emp ⟨e, me, fun v hv => h ⟨v, hv⟩⟩
          have pv : ∀ y, PieceVal den (.tuple #[.atom tag, Term.list l]) y ↔ tag = "open" ∨ ∃ e ∈ l, den e y := by
            intro y
            constructor
            · rintro ⟨tag', l', e, -, h⟩
              simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.atom.injEq, and_true] at e
              obtain ⟨rfl, e⟩ := e
              obtain rfl := list_inj e
              exact h
            · intro h; exact ⟨tag, l, rfl, ne, h⟩
          rcases g with rfl | rfl
          · refine ⟨.atom "term", fT _, ?_, fun y => by rw [pv]; simp [dT y]⟩
            simp [Elixir.Module.Types.Descr.«-process_tuples_values/1-fun-0-/2», hany, f, boolAtom,
              Lynx.Except.andAlso, Erlang.erlang.«/=/2», Erlang.erlang.«==/2», pure, Except.pure]
          · obtain ⟨u, hu, ru, su⟩ := union_elementsL mono ops hn (fN 0) dN 0 l (fun e me => inE (hl e me))
              (by omega)
            refine ⟨u, by simpa using hu, ?_, fun y => by rw [pv, su]; simp⟩
            simp [Elixir.Module.Types.Descr.«-process_tuples_values/1-fun-0-/2», hany, f, boolAtom,
              Lynx.Except.andAlso, Erlang.erlang.«/=/2», Erlang.erlang.«==/2», pure, Except.pure, ru]
      obtain ⟨c, hc, rc, sc⟩ := (ops (vcost pre + l.length) (by omega)).opt_union
        (lvl_le mono (by omega) hval) (lvl_le mono (by omega) ha) (show K ≤ n + 1 by omega)
      refine ⟨c, ⟨?_, fun y => ?_⟩, ?_⟩
      · rw [vcost_append, vcost_single, pieceLen_eq]
        simpa [Nat.add_assoc] using hc
      · rw [sc, sa, sval]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro (h | ⟨p, mp, h⟩)
          · exact ⟨_, Or.inr rfl, h⟩
          · exact ⟨p, Or.inl mp, h⟩
        · rintro ⟨p, mp | rfl, h⟩
          · exact Or.inr ⟨p, mp, h⟩
          · exact Or.inl h
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-process_tuples_values/1-fun-0-/2».pure, rval]
        simpa [Elixir.Module.Types.Descr.«opt_union/2»] using rc)
    (.map []) ⟨fN _, fun y => by simp [dN y]⟩
  exact ⟨r, hr, run, sr⟩

end

/-! The tuples of the types of a group: types holding only tuples. -/

/-- Map types of a group holding only tuples, and some. -/
def TOnlyG (Nd L : List Term) (N d : Nat) (X : List (Term × Term)) : Prop :=
  (∀ w, GDen Nd L N d (.map X) w → ∃ u, w = gwTup u) ∧ ∃ u, GDen Nd L N d (.map X) (gwTup u)

section
variable {E : Term → Prop} {V : Type} {den den' : Term → V → Prop}

theorem pieceVal_congr {p : Term} (hp : Piece E p) (h : ∀ e, E e → ∀ y, den e y ↔ den' e y) (y : V) :
    PieceVal den p y ↔ PieceVal den' p y := by
  obtain ⟨tag, l, rfl, -, hl⟩ := hp
  constructor
  · rintro ⟨tag', l', e, ne, h'⟩
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.atom.injEq, and_true] at e
    obtain ⟨rfl, e⟩ := e
    obtain rfl := list_inj e
    refine ⟨_, _, rfl, fun e me => ?_, ?_⟩
    · obtain ⟨y', hy'⟩ := ne e me; exact ⟨y', (h e (hl e me) y').mp hy'⟩
    · rcases h' with h' | ⟨e, me, he⟩
      · exact Or.inl h'
      · exact Or.inr ⟨e, me, (h e (hl e me) y).mp he⟩
  · rintro ⟨tag', l', e, ne, h'⟩
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.atom.injEq, and_true] at e
    obtain ⟨rfl, e⟩ := e
    obtain rfl := list_inj e
    refine ⟨_, _, rfl, fun e me => ?_, ?_⟩
    · obtain ⟨y', hy'⟩ := ne e me; exact ⟨y', (h e (hl e me) y').mpr hy'⟩
    · rcases h' with h' | ⟨e, me, he⟩
      · exact Or.inl h'
      · exact Or.inr ⟨e, me, (h e (hl e me) y).mpr he⟩

end

section
variable {Nd L : List Term} {N n K : Nat} (pl : GPkgL Nd L N n K)
include pl

/-- A type of a group with no tuple field holds no tuple. -/
theorem gden_tup_none {X : List (Term × Term)} (hb : mapLookup X (.atom "tuple") = none) (u : List GW) :
    ¬GDen Nd L N (n + 1) (.map X) (gwTup u) := by
  rw [GDen, gdw_map_iff pl.pk.gc, gptW_tup]
  simp [hb, dn_none]

/-- `non_empty_tuple_only?/1` on a static map type of a group with a tuple field checks that it holds only tuples, and
some. -/
theorem g_only_run {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X)) {b : Term}
    (hb : mapLookup X (.atom "tuple") = some b) {m : Nat} (hm : K ≤ m) :
    ∃ c : Bool, Elixir.Module.Types.Descr.«non_empty_tuple_only?/1» (D m) (.map X) = .ok (boolAtom c) ∧
      (c = Bool.true ↔ TOnlyG Nd L N (n + 1) X) := by
  have pk := pl.pk
  have sX : DescrT Nd L N n X := tda_succ_fields pk.gc.shape hX
  have hh := tda_hashD hX
  have fb : TField (TDA Nd L N n) b := fieldC_tuple (sX.fields "tuple" b hb)
  have tR : TDA Nd L N (n + 1) (.map (rmT X)) := tda_map (descrC_rmT sX) (hashD_rmT hh)
  have tT : TDA Nd L N (n + 1) (.map [(.atom "tuple", b)]) :=
    tda_map (descrC_put descrC_nil fb) (hashD_single_tuple hh hb)
  have rE := g_empty1 pk tR hm
  have reb := g_empty1 pk tT hm
  rw [empty_map_seen] at reb
  replace reb := tuple_empty_of_single reb
  refine ⟨bp (∀ w, ¬GDen Nd L N (n + 1) (.map (rmT X)) w) &&
    !bp (∀ w, ¬GDen Nd L N (n + 1) (.map [(.atom "tuple", b)]) w), ?_, ?_⟩
  · simp only [Elixir.Module.Types.Descr.«non_empty_tuple_only?/1», Erlang.maps.«take/2», hb, equalExact_eq_decide]
    rw [show (List.filter (fun entry => !decide (compareExact (fuel (.atom "tuple") entry.fst) (.atom "tuple")
      entry.fst = .eq)) X) = rmT X from rfl]
    simp only [Lynx.Except.ok_bind, rE, reb]
    cases bp (∀ w, ¬GDen Nd L N (n + 1) (.map (rmT X)) w) <;>
      cases bp (∀ w, ¬GDen Nd L N (n + 1) (.map [(.atom "tuple", b)]) w) <;>
      simp [Lynx.Except.andAlso, Erlang.erlang.«not/1», boolAtom]
  · have single : ∀ u, GDen Nd L N (n + 1) (.map [(.atom "tuple", b)]) (gwTup u) ↔
        GDen Nd L N (n + 1) (.map X) (gwTup u) := fun u => by
      rw [gden_tup pk (by simp [mapLookup]) fb u, gden_tup pk hb fb u]
    simp only [Bool.and_eq_true, bp_true, Bool.not_eq_true', bp_false]
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨fun w hw => ?_, ?_⟩
      · by_cases ht : (gptW (TDA Nd L N (n + 1)) Nd nodeExp w).1.1 = "tuple"
        · exact gw_tuple ht
        · exact absurd ((gden_rmT pk X w).mpr ⟨hw, ht⟩) (h₁ w)
      · obtain ⟨w, hw⟩ := Classical.not_forall_not.mp h₂
        have ht : (gptW (TDA Nd L N (n + 1)) Nd nodeExp w).1.1 = "tuple" := by
          refine Classical.byContradiction fun ht => ?_
          rw [GDen, gdw_map_iff pk.gc] at hw
          simp [mapLookup, ht, dn_none] at hw
        obtain ⟨u, rfl⟩ := gw_tuple ht
        exact ⟨u, (single u).mp hw⟩
    · rintro ⟨h₁, u, hu⟩
      refine ⟨fun w hw => ?_, fun h => h _ ((single u).mpr hu)⟩
      obtain ⟨hX', ht⟩ := (gden_rmT pk X w).mp hw
      obtain ⟨u', rfl⟩ := h₁ w hX'
      exact ht (by rw [gptW_tup])

/-- The literals without negations of the tuple field of a type of a group, the same at every call depth. -/
theorem g_pieces {b : Term} (fb : TField (TDA Nd L N n) b) :
    ∃ P, (∀ m, K + K + 13 ≤ m → Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_no_negations/1» (D m) b =
        .ok (Term.list P)) ∧ (∀ p ∈ P, Piece (TDA Nd L N n) p) ∧
      ∀ u, (∃ p ∈ P, PieceIn (GDen Nd L N (n + 1)) p u) ↔
        denTF (TDA Nd L N n) (GDen Nd L N (n + 1)) b u = Bool.true := by
  rcases fb with ⟨k', rfl⟩ | wb
  · refine ⟨[.tuple #[.atom "open", .nil]], fun m hm => ?_, fun p mp => ?_, fun u => ?_⟩
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 10 := ⟨m - 10, by omega⟩
      exact dnf_top k' j
    · simp at mp; subst mp; exact ⟨"open", [], rfl, Or.inl rfl, by simp⟩
    · rw [denTF_top]
      simp only [List.mem_singleton, exists_eq_left, iff_true]
      exact ⟨"open", [], rfl, InT.open_nil u⟩
  · obtain ⟨P, rP, tP, sP⟩ := no_negsU (den := GDen Nd L N (n + 1)) pl.obE wb
    refine ⟨P, fun m hm => ?_, tP, fun u => by rw [sP, denTF_bdd wb]⟩
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
    exact rP j (by omega)

end

/-! `tuple_values/1` on the static types of a group. -/

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty : Term → Prop} {K Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ i, i < M → OptUAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [])
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
include pl sp mono fT fN inF sub ops lift

/-- `tuple_values/1` on a static map type of a group: `:badtuple` on types not only of tuples, and otherwise the
values of the positions of the literals without negations holding its tuples, in a level of the fold, once the levels
cover the literals. -/
theorem g_values {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none)
    (hP : ∀ b, mapLookup X (.atom "tuple") = some b → ∃ P,
      (∀ m, K₀ + K₀ + 13 ≤ m → Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_no_negations/1» (D m) b =
        .ok (Term.list P)) ∧ (∀ p ∈ P, Piece (TDA Nd L N n) p) ∧
      (∀ u, (∃ p ∈ P, PieceIn (GDen Nd L N (n + 1)) p u) ↔
        denTF (TDA Nd L N n) (GDen Nd L N (n + 1)) b u = Bool.true) ∧ vcost P ≤ M)
    {m : Nat} (hm : K₀ + K₀ + K + Kl + 17 ≤ m) :
    ∃ res, Elixir.Module.Types.Descr.«tuple_values/1» (D m) (.map X) = .ok res ∧
      ((res = .atom "badtuple" ∧ ¬TOnlyG Nd L N (n + 1) X) ∨
        (TOnlyG Nd L N (n + 1) X ∧ F M res ∧ ∃ P : List Term, (∀ p ∈ P, Piece (TDA Nd L N n) p) ∧
          (∀ u, (∃ p ∈ P, PieceIn (GDen Nd L N (n + 1)) p u) ↔ GDen Nd L N (n + 1) (.map X) (gwTup u)) ∧
          ∀ y, TDen Nd Ty res y ↔ ∃ p ∈ P, PieceVal (GDen Nd L N (n + 1)) p y)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  have pk := pl.pk
  have sX : DescrT Nd L N n X := tda_succ_fields pk.gc.shape hX
  cases hb : mapLookup X (.atom "tuple") with
  | none =>
    have nonly : ¬TOnlyG Nd L N (n + 1) X := fun ⟨_, u, hu⟩ => gden_tup_none pl hb u hu
    refine ⟨.atom "badtuple", ?_, Or.inl ⟨rfl, nonly⟩⟩
    rw [Elixir.Module.Types.Descr.«tuple_values/1».eq_def]
    by_cases e : X = []
    · subst e; simp [Erlang.erlang.«==/2», pure, Except.pure]
    · have ne : Erlang.erlang.«==/2» (.map X) (.map []) = .ok (.atom "false") := by
        simp [Erlang.erlang.«==/2»]; intro h; exact e (by cases X <;> simp_all)
      simp [ne, Erlang.maps.«take/2», sD, hb,
        Elixir.Module.Types.Descr.«non_empty_tuple_only?/1», Lynx.Term.isMember, pure, Except.pure]
  | some b =>
    have fb : TField (TDA Nd L N n) b := fieldC_tuple (sX.fields "tuple" b hb)
    have ne : Erlang.erlang.«==/2» (.map X) (.map []) = .ok (.atom "false") := by
      have : X ≠ [] := by intro h; subst h; simp [mapLookup] at hb
      simp [Erlang.erlang.«==/2»]; intro h; exact this (by cases X <;> simp_all)
    obtain ⟨c, rc, sc⟩ := g_only_run pl hX hb (m := k + 4) (by omega)
    have get : Elixir.Map.«get/3» (.map X) (.atom "tuple") (.atom "bdd_bot") = .ok b := by
      simp [Elixir.Map.«get/3», getMapKeys_single, hb, pure, Except.pure]
    by_cases ok : TOnlyG Nd L N (n + 1) X
    · have c_true : c = Bool.true := sc.mpr ok
      subst c_true
      obtain ⟨P, rP, tP, sP, cP⟩ := hP b hb
      have tdaE : ∀ {e}, TDA Nd L N n e → TDA Nd L N (n + 1) e := fun h => tda_mono (Nat.le_succ n) h
      have ops' : ∀ i, i < M → OptUAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) (K + Kl) [] :=
        fun i hi => ⟨fun ha hb => (let ⟨c, hc, run, sem⟩ := (ops i hi).opt_unionU ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩)⟩
      obtain ⟨r, hr, rr, sr⟩ := values_piecesL (F := F) (M := M) (E := TDA Nd L N n) mono ops'
        (fun h => inF (tdaE h)) fN fT (fun w h => by rw [gdw_map_iff sp.gc] at h; simp [mapLookup, dn_none] at h)
        (fun w => (tyBase sp.gc).den_term w)
        (fun {a} ha => ⟨_, fun m hm => g_empty1T sp (sub (inF (tdaE ha))) (by omega),
          by simp only [bp_true]⟩)
        (n := k + 2) (by omega) P tP cP
      refine ⟨r, ?_, Or.inr ⟨ok, lvl_le mono cP hr, P, tP, fun u => ?_, fun y => ?_⟩⟩
      · rw [Elixir.Module.Types.Descr.«tuple_values/1».eq_def]
        simp [ne, Erlang.maps.«take/2», sD, rc, boolAtom, Lynx.Term.isMember, get,
          Elixir.Module.Types.Descr.«process_tuples_values/1», rP (k + 4) (by omega), rr, pure, Except.pure]
      · rw [sP, gden_tup pk hb fb u]
      · refine (sr y).trans ?_
        exact exists_congr fun p => and_congr_right fun mp =>
          (pieceVal_congr (tP p mp) (fun e he w => (lift (tdaE he) w).symm) y)
    · have c_false : c = Bool.false := by
        cases c
        · rfl
        · exact absurd (sc.mp rfl) ok
      subst c_false
      refine ⟨.atom "badtuple", ?_, Or.inl ⟨rfl, ok⟩⟩
      rw [Elixir.Module.Types.Descr.«tuple_values/1».eq_def]
      simp [ne, Erlang.maps.«take/2», sD, rc, boolAtom, Lynx.Term.isMember, pure, Except.pure]

end

/-! The laws of `tuple_values/1`, for any recursive node. -/

/-- The top tuple type, as `tuple/0` builds it. -/
abbrev tupTop : Term := .map [(.atom "tuple", .tuple #[.integer 61102469, .atom "open", .nil])]

section
variable {Nd L : List Term} {N d K : Nat} (pk : GPkg Nd L N d K)
include pk

/-- The top tuple type holds the tuples. -/
theorem gden_tupTop (w : GW) : GDen Nd L N d tupTop w ↔ (gptW (TDA Nd L N d) Nd nodeExp w).1.1 = "tuple" := by
  rw [GDen, gdw_map_iff pk.gc]
  by_cases h : (gptW (TDA Nd L N d) Nd nodeExp w).1.1 = "tuple"
  · simp [mapLookup, h, dn_tuple, denO_top]
  · simp [mapLookup, h, dn_none]

/-- The top type holds a value that is not a tuple. -/
theorem not_gsub_term_tupTop : ¬GSub Nd L N d (.atom "term") tupTop := fun h => by
  have := (gden_tupTop pk ⟨.atm .nil, wf_atm _⟩).mp (h _ ((tyBase pk.gc).den_term _))
  simp [gptW, gpoint] at this

end

theorem tda_tupTop {Nd L : List Term} {N n : Nat} (h : HashD N (· ∈ L) tupTop) : TDA Nd L N (n + 1) tupTop :=
  tda_map (descrC_put descrC_nil (Or.inl ⟨61102469, rfl⟩)) h

/-- `tuple_values/1` on a static type with arrows of a recursive group is `:badtuple` exactly when the type is empty or
holds a value that is not a tuple. -/
theorem g_values_badtuple {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple : Term} (ct : Canonical tuple)
    (h : «arrows_static?/2» tuple (.tuple #[.integer n, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∃ (res : Term) (e s : Bool), Elixir.Module.Types.Descr.«tuple_values/1» (D m) tuple = .ok res ∧
      Elixir.Module.Types.Descr.«empty?/1» (D m) tuple = .ok (boolAtom e) ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) tuple tupTop = .ok (boolAtom s) ∧
      ((res = .atom "badtuple" ∧ (e = Bool.true ∨ s = Bool.false)) ∨ (Static res ∧ e = Bool.false ∧ s = Bool.true)) := by
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_fold_setup cn rn [tuple, tupTop]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt n h ct (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL n
  have pk := pl.pk
  have tTop : TDA Nd L N (n + 1) tupTop := tda_tupTop (hx _ (by simp))
  rcases st with rfl | ⟨X, rfl, sD⟩
  · refine ⟨K₀, fun m hm => ⟨.atom "badtuple", Bool.false, Bool.false, ?_, ?_, ?_, Or.inl ⟨rfl, Or.inr rfl⟩⟩⟩
    · simp [Elixir.Module.Types.Descr.«tuple_values/1», pure, Except.pure]
    · rw [g_empty1 pk tT hm, bp_false.mpr fun h => h ⟨.atm .nil, wf_atm _⟩ ((tyBase pk.gc).den_term _)]
    · rw [g_sub2 pk tT tTop hm, bp_false.mpr (not_gsub_term_tupTop pk)]
  -- The literals of the tuple field, which bound the levels of the fold.
  have sX : DescrT Nd L N n X := tda_succ_fields pk.gc.shape tT
  obtain ⟨M, hP⟩ : ∃ M, ∀ b, mapLookup X (.atom "tuple") = some b → ∃ P,
      (∀ m, K₀ + K₀ + 13 ≤ m → Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_no_negations/1» (D m) b =
        .ok (Term.list P)) ∧ (∀ p ∈ P, Piece (TDA Nd L N n) p) ∧
      (∀ u, (∃ p ∈ P, PieceIn (GDen Nd L N (n + 1)) p u) ↔
        denTF (TDA Nd L N n) (GDen Nd L N (n + 1)) b u = Bool.true) ∧ vcost P ≤ M := by
    cases hb : mapLookup X (.atom "tuple") with
    | none => exact ⟨0, fun b h => by cases h⟩
    | some b =>
      obtain ⟨P, rP, tP, sP⟩ := g_pieces pl (fieldC_tuple (sX.fields "tuple" b hb))
      refine ⟨vcost P, fun b' h => ?_⟩
      cases h
      exact ⟨P, rP, tP, sP, Nat.le_refl _⟩
  obtain ⟨K, Kp, Kl, Fn, Ty, Tp, F, sp, -, -, -, -, mono, fT, fN, inF, sub, ops, lift⟩ := lev (n + 1) M
  refine ⟨K₀ + K₀ + K + Kl + 17, fun m hm => ?_⟩
  obtain ⟨res, run, ⟨rfl, nonly⟩ | ⟨only, hres, -⟩⟩ := g_values pl sp mono fT fN inF sub (fun i hi => (ops i hi).toU)
    lift tT sD hP hm
  · refine ⟨_, _, _, run, g_empty1 pk tT (by omega), g_sub2 pk tT tTop (by omega), Or.inl ⟨rfl, ?_⟩⟩
    by_cases h₁ : ∀ w, ¬GDen Nd L N (n + 1) (.map X) w
    · exact Or.inl (bp_true.mpr h₁)
    · refine Or.inr (bp_false.mpr fun h₂ => nonly ⟨fun w hw => gw_tuple ((gden_tupTop pk w).mp (h₂ w hw)), ?_⟩)
      obtain ⟨w, hw⟩ := Classical.not_forall_not.mp h₁
      obtain ⟨u, rfl⟩ := gw_tuple ((gden_tupTop pk w).mp (h₂ w hw))
      exact ⟨u, hw⟩
  · refine ⟨_, _, _, run, g_empty1 pk tT (by omega), g_sub2 pk tT tTop (by omega),
      Or.inr ⟨staticFA sp.gc (sub hres), ?_, ?_⟩⟩
    · obtain ⟨-, u, hu⟩ := only
      exact bp_false.mpr fun h => h _ hu
    · refine bp_true.mpr fun w hw => (gden_tupTop pk w).mpr ?_
      obtain ⟨u, rfl⟩ := only.1 w hw
      rw [gptW_tup]

/-! Tuple literals over a semantic class. -/

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} (gc : GClass Fn Nd Ty nodeExp K)
include gc

/-- The map of a single tuple literal holds the tuples of values of its elements. -/
theorem tden_lit {k : Int} {tag : String} {l : List Term} (g : tag = "open" ∨ tag = "closed") (hl : ∀ e ∈ l, Ty e)
    (u : List GW) :
    TDen Nd Ty (.map [(.atom "tuple", .tuple #[.integer k, .atom tag, Term.list l])]) (gwTup u) ↔
      InT (TDen Nd Ty) (tag == "closed") l u := by
  have resp : ∀ (e e' : Term) (v : GW), Ty e → Ty e' → compare (fuel e e') e e' = .eq →
      gdw Ty Nd nodeExp e' v → gdw Ty Nd nodeExp e v := fun e e' v he he' c d => gdw_resp gc he he' c v d
  rw [TDen, gdw_map_iff gc, gptW_tup]
  simp only [mapLookup, List.find?_cons, compareExact_eq_atom, decide_true, Option.map_some, List.find?_nil,
    equalExact_eq_decide, cond_true, dn_tuple]
  by_cases top : tag = "open" ∧ l = []
  · obtain ⟨rfl, rfl⟩ := top
    simp only [Term.list, denO_top, true_iff]
    exact InT.open_nil u
  · have nt : isOpenTop (.tuple #[.integer k, .atom tag, Term.list l]) = Bool.false := by
      cases l with
      | nil =>
        have : tag ≠ "open" := fun e => top ⟨e, rfl⟩
        simp only [Term.list]
        unfold isOpenTop
        split
        · rename_i heq; simp at heq; exact absurd heq.2 this
        · rfl
      | cons _ _ => simp [isOpenTop, Term.list]
    simp only [denO, nt, Bool.false_or]
    rw [show eval (valT Ty (gdw Ty Nd nodeExp) u) (.tuple #[.integer k, .atom tag, Term.list l]) =
      valT Ty (gdw Ty Nd nodeExp) u (.tuple #[.integer k, .atom tag, Term.list l]) from rfl]
    exact vT_litR (E := Ty) resp g hl

end

/-- The map of a single tuple literal, over any function class. -/
theorem descrC_leaf {Fn E : Term → Prop} {k : Int} {tag : String} {l : List Term} (g : tag = "open" ∨ tag = "closed")
    (hl : ∀ e ∈ l, E e) (key : KeyOk (.tuple #[.integer k, .atom tag, Term.list l])) :
    DescrC Fn (TField E) (LF E) (MField E) [(.atom "tuple", .tuple #[.integer k, .atom tag, Term.list l])] := by
  refine ⟨fun q h => ?_, fun name w h => ?_⟩
  · simp only [mapLookup, List.find?_cons, List.find?_nil, equalExact_eq_decide] at h
    by_cases e : compareExact (fuel q (.atom "tuple")) q (.atom "tuple") = .eq
    · exact ⟨"tuple", by simp [names], (compareExact_eq_atom _ _).mp e⟩
    · simp [e] at h
  · simp only [mapLookup, List.find?_cons, List.find?_nil, compareExact_eq_atom, Term.atom.injEq,
      equalExact_eq_decide] at h
    by_cases e : name = "tuple"
    · subst e
      simp at h
      subst h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, tleaf_field g hl key⟩))))
    · simp [e] at h

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty Tp : Term → Prop} {K Kp : Nat} (gcT : GClass Fn Nd Ty nodeExp K)
  (gcP : GClass Fn Nd Tp nodeExp Kp) (mapC : ∀ {x}, MapC Fn Ty x → Tp x) (up : ∀ {x}, Ty x → Tp x)
  (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
include gcT gcP mapC up tr

/-- `closed_tuples/2` gives closed tuples of the sizes, of values of the type, a type of the class one up. -/
theorem g_closed_tuples {v : Term} (hv : Ty v) :
    ∀ ns : List Nat, ∃ C, Tp C ∧ (∀ m, Kp + 3 ≤ m → «closed_tuples/2» (D m)
        (Term.list (ns.map fun k : Nat => Term.integer (k : Int))) v = .ok C) ∧
      ∀ u, TDen Nd Tp C (gwTup u) → List.length u ∈ ns ∧ ∀ y ∈ u, TDen Nd Ty v y
  | [] => ⟨.map [], gcP.ops.none, fun m _ => by simp [«closed_tuples/2», Elixir.Module.Types.Descr.«none/0»],
      fun u h => by rw [TDen, gdw_map_iff gcP] at h; simp [mapLookup, dn_none] at h⟩
  | s :: ns => by
    obtain ⟨C', tC, rC, sC⟩ := g_closed_tuples hv ns
    have hl : ∀ e ∈ List.replicate s v, Ty e := fun e me => by rw [List.eq_of_mem_replicate me]; exact hv
    obtain ⟨k, rt, key⟩ := tuple_run (List.replicate s v) fun e me => staticFA gcT (hl e me)
    have tT : Tp (.map [(.atom "tuple", .tuple #[.integer k, .atom "closed", Term.list (List.replicate s v)])]) :=
      mapC ⟨_, rfl, descrC_leaf (Or.inr rfl) hl key⟩
    obtain ⟨c, tc, rc, sc⟩ := eld_union gcP tT tC
    refine ⟨c, tc, fun m hm => ?_, fun u h => ?_⟩
    · simp [«closed_tuples/2», dup_nat, rt, rC m hm, rc m hm]
    · rcases (sc _).mp h with h | h
      · have hl' : ∀ e ∈ List.replicate s v, Tp e := fun e me => up (hl e me)
        have h' := (tden_lit gcP (Or.inr rfl) hl' u).mp h
        obtain ⟨len, hy⟩ := (inT_replicate s u).mp (by simpa using h')
        exact ⟨by simp [len], fun y my => (tr hv y).mpr (hy y my)⟩
      · obtain ⟨len, hy⟩ := sC u h
        exact ⟨List.mem_cons_of_mem _ len, hy⟩

end

theorem le_sum_nat : ∀ (l : List Nat) (a : Nat), a ∈ l → a ≤ l.sum
  | [], _, h => by simp at h
  | b :: l, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := le_sum_nat l a h; simp; omega

/-- `tuple_values/1` on a static type of tuples of a group gives the least type including the values of its tuples
when the tuples are closed tuples of given sizes of values of a type. -/
theorem g_values_least {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple value : Term} (ct : Canonical tuple) (cv : Canonical value)
    (ht : «arrows_static?/2» tuple (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (ns : List Nat) :
    ∃ B, ∀ m, B ≤ m →
      (∃ r, Elixir.Module.Types.Descr.«tuple_values/1» (D m) tuple = .ok r ∧ r ≠ .atom "badtuple") →
      (∃ C, «closed_tuples/2» (D m) (Term.list (ns.map fun k : Nat => Term.integer (k : Int))) value = .ok C ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) tuple C = .ok (.atom "true")) →
      ∃ r, Elixir.Module.Types.Descr.«tuple_values/1» (D m) tuple = .ok r ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) r value = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_fold_setup cn rn [tuple, value]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt (n + 1) ht ct (hx _ (by simp))
  have tV := (arrows_static_tda cn mt n hv cv (hx _ (by simp))).1
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  have pk := pl.pk
  rcases st with rfl | ⟨X, rfl, sD⟩
  · refine ⟨0, fun m _ ⟨r, run, nb⟩ _ => absurd ?_ nb⟩
    simp [Elixir.Module.Types.Descr.«tuple_values/1», pure, Except.pure] at run
    exact run.symm
  have sX : DescrT Nd L N (n + 1) X := tda_succ_fields pk.gc.shape tT
  obtain ⟨M, hP⟩ : ∃ M, ∀ b, mapLookup X (.atom "tuple") = some b → ∃ P,
      (∀ m, K₀ + K₀ + 13 ≤ m → Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_no_negations/1» (D m) b =
        .ok (Term.list P)) ∧ (∀ p ∈ P, Piece (TDA Nd L N (n + 1)) p) ∧
      (∀ u, (∃ p ∈ P, PieceIn (GDen Nd L N (n + 1 + 1)) p u) ↔
        denTF (TDA Nd L N (n + 1)) (GDen Nd L N (n + 1 + 1)) b u = Bool.true) ∧ vcost P ≤ M := by
    cases hb : mapLookup X (.atom "tuple") with
    | none => exact ⟨0, fun b h => by cases h⟩
    | some b =>
      obtain ⟨P, rP, tP, sP⟩ := g_pieces pl (fieldC_tuple (sX.fields "tuple" b hb))
      refine ⟨vcost P, fun b' h => ?_⟩
      cases h
      exact ⟨P, rP, tP, sP, Nat.le_refl _⟩
  obtain ⟨K, Kp, Kl, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift⟩ := lev (n + 1 + 1) M
  have tyV : Ty value := sub (inF (tda_mono (Nat.le_succ _) tV))
  have tyX : Ty (.map X) := sub (inF tT)
  obtain ⟨C, tC, rC, sC⟩ := g_closed_tuples sp.gc sp'.gc mapC up tr tyV ns
  refine ⟨K₀ + K₀ + K + Kp + Kl + 17, fun m hm ⟨r₀, run₀, nb⟩ ⟨C', rC', hsub⟩ => ?_⟩
  obtain ⟨res, run, ⟨rfl, -⟩ | ⟨-, hres, P, tP, sP, sr⟩⟩ := g_values pl sp mono fT fN inF sub
    (fun i hi => (ops i hi).toU) lift tT sD hP (m := m) (by omega)
  · rw [run₀] at run; cases run; exact absurd rfl nb
  have eC := (rC m (by omega)).symm.trans rC'
  cases eC
  rw [sub2_eq, g_sub3T sp' (up tyX) tC (by omega)] at hsub
  have incl := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hsub))
  -- The tuples of the type are closed tuples of the sizes, of values of the value type.
  have tuples : ∀ u, GDen Nd L N (n + 1 + 1) (.map X) (gwTup u) → u.length ∈ ns ∧ ∀ y ∈ u, TDen Nd Ty value y :=
    fun u hu => sC u (incl _ ((tr tyX _).mp ((lift tT _).mp hu)))
  have vals : ∀ y, TDen Nd Ty res y → TDen Nd Ty value y := by
    intro y hy
    obtain ⟨q, mq, tag, l, rfl, ne, h⟩ := (sr y).mp hy
    obtain ⟨tag', l', e, g, -⟩ := tP _ mq
    simp only [Lynx.Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Lynx.Term.atom.injEq, and_true] at e
    obtain ⟨rfl, -⟩ := e
    by_cases op : tag = "open"
    · -- Open literals with values hold tuples longer than any size.
      exfalso
      subst op
      obtain ⟨w, hw, lw⟩ := inT_witness_open (den := GDen Nd L N (n + 1 + 1)) ⟨.atm .nil, wf_atm _⟩ ne
        (ns.sum + 1)
      have hX := (sP w).mp ⟨_, mq, pieceIn_iff.mpr (by simpa using hw)⟩
      have := le_sum_nat _ _ (tuples w hX).1
      omega
    · have cl : tag = "closed" := g.resolve_left op
      subst cl
      obtain ⟨e, me, he⟩ := h.resolve_left (by simp)
      obtain ⟨w, hw, j, hj⟩ := inT_witness_closed ne me he
      have hX := (sP w).mp ⟨_, mq, pieceIn_iff.mpr (by simpa using hw)⟩
      exact (tuples w hX).2 y (List.mem_of_getElem? hj)
  refine ⟨res, run, ?_⟩
  rw [sub2_eq, g_sub3T sp (sub hres) tyV (by omega), bp_true.mpr (show TSub Nd Ty res value from vals)]
  rfl

theorem inT_rep_trueG {V : Type} {den : Term → V → Prop} (hterm : ∀ y, den (.atom "term") y) (i : Nat) (v : List V) :
    InT den Bool.true (List.replicate i (.atom "term")) v ↔ v.length = i :=
  ⟨fun h => by simpa using h.closed_length, fun h => InT.terms hterm i v h.symm⟩

/-- The tuples of an open literal of top types and a type at an index. -/
theorem inT_open_at {V : Type} {den : Term → V → Prop} (hterm : ∀ y, den (.atom "term") y) (e : Term) (i : Nat)
    (w : List V) :
    InT den Bool.false (List.replicate i (.atom "term") ++ [e]) w ↔
      ∃ v₁ y v₂, w = v₁ ++ y :: v₂ ∧ List.length v₁ = i ∧ den e y := by
  rw [InT.mid]
  constructor
  · rintro ⟨v₁, y, v₂, rfl, h₁, hy, -⟩
    exact ⟨v₁, y, v₂, rfl, (inT_rep_trueG hterm i v₁).mp h₁, hy⟩
  · rintro ⟨v₁, y, v₂, rfl, len, hy⟩
    exact ⟨v₁, y, v₂, rfl, (inT_rep_trueG hterm i v₁).mpr len, hy, InT.open_nil v₂⟩

/-- On a static type of tuples of a group, the tuples long enough have the values `tuple_values/1` gives at an
index. -/
theorem g_values_sound {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple : Term} (ct : Canonical tuple)
    (h : «arrows_static?/2» tuple (.tuple #[.integer n, node]) = .ok (.atom "true")) (i : Nat) :
    ∃ B, ∀ m, B ≤ m →
      (∃ r, Elixir.Module.Types.Descr.«tuple_values/1» (D m) tuple = .ok r ∧ r ≠ .atom "badtuple") →
      ∃ r O₁ c O₂, Elixir.Module.Types.Descr.«tuple_values/1» (D m) tuple = .ok r ∧
        Elixir.Module.Types.Descr.«open_tuple/1» (Term.list (List.replicate (i + 1) (.atom "term"))) = .ok O₁ ∧
        Elixir.Module.Types.Descr.«opt_intersection/2» (D m) tuple O₁ = .ok c ∧
        Elixir.Module.Types.Descr.«open_tuple/1» (Term.list (List.replicate i (.atom "term") ++ [r])) = .ok O₂ ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) c O₂ = .ok (.atom "true") := by
  obtain ⟨k₁, rot₁, key₁⟩ := open_tuple_run (List.replicate (i + 1) (.atom "term"))
    fun x mx => by rw [List.eq_of_mem_replicate mx]; exact Or.inl rfl
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_fold_setup cn rn [tuple,
    .map [(.atom "tuple", .tuple #[.integer k₁, .atom "open", Term.list (List.replicate (i + 1) (.atom "term"))])]]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt n h ct (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL n
  have pk := pl.pk
  have hl₁ : ∀ x ∈ List.replicate (i + 1) (.atom "term"), TDA Nd L N n x := fun x mx => by
    rw [List.eq_of_mem_replicate mx]; exact tda_term n
  have tO₁ := tda_map (descrC_leaf (Fn := FunA (TDA Nd L N n)) (Or.inl rfl) hl₁ key₁) (hx _ (by simp))
  rcases st with rfl | ⟨X, rfl, sD⟩
  · refine ⟨0, fun m _ ⟨r, run, nb⟩ => absurd ?_ nb⟩
    simp [Elixir.Module.Types.Descr.«tuple_values/1», pure, Except.pure] at run
    exact run.symm
  have sX : DescrT Nd L N n X := tda_succ_fields pk.gc.shape tT
  obtain ⟨M, hP⟩ : ∃ M, ∀ b, mapLookup X (.atom "tuple") = some b → ∃ P,
      (∀ m, K₀ + K₀ + 13 ≤ m → Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_no_negations/1» (D m) b =
        .ok (Term.list P)) ∧ (∀ p ∈ P, Piece (TDA Nd L N n) p) ∧
      (∀ u, (∃ p ∈ P, PieceIn (GDen Nd L N (n + 1)) p u) ↔
        denTF (TDA Nd L N n) (GDen Nd L N (n + 1)) b u = Bool.true) ∧ vcost P ≤ M := by
    cases hb : mapLookup X (.atom "tuple") with
    | none => exact ⟨0, fun b h => by cases h⟩
    | some b =>
      obtain ⟨P, rP, tP, sP⟩ := g_pieces pl (fieldC_tuple (sX.fields "tuple" b hb))
      refine ⟨vcost P, fun b' h => ?_⟩
      cases h
      exact ⟨P, rP, tP, sP, Nat.le_refl _⟩
  obtain ⟨K, Kp, Kl, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift⟩ := lev (n + 1) (M + 1)
  refine ⟨K₀ + K₀ + K + Kp + Kl + 17, fun m hm ⟨r₀, run₀, nb⟩ => ?_⟩
  obtain ⟨res, run, ⟨rfl, -⟩ | ⟨onlyX, hres, P, tP, sP, sr⟩⟩ := g_values pl sp mono fT fN inF sub
    (fun i hi => (ops i (by omega)).toU) lift tT sD (fun b hb => let ⟨P, h₁, h₂, h₃, h₄⟩ := hP b hb;
      ⟨P, h₁, h₂, h₃, by omega⟩) (m := m) (by omega)
  · rw [run₀] at run; cases run; exact absurd rfl nb
  -- The long enough tuples.
  obtain ⟨c, hc, rc, sc⟩ := (ops 0 (by omega)).opt_inter (inF tT) (inF tO₁) (m := m) (by omega)
  -- The open tuple of the values.
  have hl₂ : ∀ x ∈ List.replicate i (.atom "term") ++ [res], Ty x := by
    intro x mx
    rcases List.mem_append.mp mx with mx | mx
    · rw [List.eq_of_mem_replicate mx]; exact sp.gc.ops.term
    · simp at mx; subst mx; exact sub hres
  obtain ⟨k₂, rot₂, key₂⟩ := open_tuple_run (List.replicate i (.atom "term") ++ [res])
    fun x mx => staticFA sp.gc (hl₂ x mx)
  have tO₂ := mapC ⟨_, rfl, descrC_leaf (Or.inl rfl) hl₂ key₂⟩
  refine ⟨res, _, c, _, run, rot₁, by simpa [Elixir.Module.Types.Descr.«opt_intersection/2»] using rc, rot₂, ?_⟩
  have incl : TSub Nd Tp c
      (.map [(.atom "tuple", .tuple #[.integer k₂, .atom "open", Term.list (List.replicate i (.atom "term") ++ [res])])]) := by
    intro w hw
    obtain ⟨hX, hO⟩ := (sc w).mp ((tr (sub hc) w).mpr hw)
    have hX := (lift tT w).mpr hX
    have hO := (lift tO₁ w).mpr hO
    obtain ⟨u, rfl⟩ := onlyX.1 _ hX
    have lu : i + 1 ≤ u.length :=
      (inT_terms_iff (fun y => (tyBase pk.gc).den_term y) (i + 1) u).mp
        (by simpa using (tden_lit pk.gc (Or.inl rfl) (fun x mx => tda_mono (Nat.le_succ n) (hl₁ x mx)) u).mp hO)
    rw [tden_lit sp'.gc (Or.inl rfl) (fun x mx => up (hl₂ x mx)) u]
    have hterm : ∀ y, TDen Nd Tp (.atom "term") y := fun y => (tyBase sp'.gc).den_term y
    rw [show ("open" == "closed") = Bool.false from rfl, inT_open_at hterm res i u]
    obtain ⟨p, mp, hp⟩ := (sP u).mpr hX
    refine ⟨u.take i, u[i], u.drop (i + 1), by simp, by simp; omega, ?_⟩
    exact (tr (sub hres) _).mp ((sr _).mpr ⟨p, mp, pieceIn_val (tP p mp) hp (j := i) (by simp)⟩)
  rw [sub2_eq, g_sub3T sp' (up (sub hc)) tO₂ (by omega), bp_true.mpr incl]
  rfl

/-! The projections of tuple lines at an index, over element types of the optimized operations (as `take_pair`,
`split_pairs` and `keeps_full`, which need no optimized operation). -/

section
variable {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

theorem flatMap_len_le {α β : Type} : ∀ (l : List α) (f : α → List β) (c : Nat), (∀ x ∈ l, (f x).length ≤ c) →
    (l.flatMap f).length ≤ c * l.length
  | [], _, _, _ => by simp
  | x :: l, f, c, h => by
    have h₁ := h x List.mem_cons_self
    have h₂ := flatMap_len_le l f c fun y my => h y (List.mem_cons_of_mem _ my)
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    omega

theorem splitH_len (i : Nat) (N : Term) : (splitH i N).length ≤ 1 := by
  unfold splitH
  split
  · split
    · split <;> simp
    · simp
  · simp

/-- `tuple_take_element/3` splits a literal at an index into a pair, or finds no tuple long enough. -/
theorem take_pairO (ef : OptBase E V den K) {tag : String} (g : tag = "open" ∨ tag = "closed") {l : List Term}
    (hl : ∀ e ∈ l, E e) (i : Nat) : ∃ res, Elixir.Module.Types.Descr.«tuple_take_element/3» (Term.list l) (.integer i)
      (.atom tag) = .ok res ∧
      ((res = .atom "empty" ∧ ∀ (v₁ : List V) y v₂, v₁.length = i → ¬InT den (tag == "closed") l (v₁ ++ y :: v₂)) ∨
        (PairOk E res ∧ res ≠ .atom "empty" ∧ (∀ y (w : List V), PairIn E den res y w → i ≤ w.length) ∧
          ∀ (v₁ : List V) y v₂, v₁.length = i →
          (InT den (tag == "closed") l (v₁ ++ y :: v₂) ↔ PairIn E den res y (v₁ ++ v₂)))) := by
  by_cases short : l.length ≤ i
  · rcases g with rfl | rfl
    · obtain ⟨k, run, key⟩ := take_open_short l i short
      have hl' : ∀ e ∈ l ++ List.replicate (i - l.length) (.atom "term"), E e := by
        intro e me
        rcases List.mem_append.mp me with me | me
        · exact hl e me
        · rw [List.eq_of_mem_replicate me]; exact ef.term
      refine ⟨_, run, Or.inr ⟨⟨_, _, rfl, ef.term, tleaf_field (Or.inl rfl) hl' key⟩, by simp, fun y w hw => ?_,
        fun v₁ y v₂ len => ?_⟩⟩
      · rw [pairIn_iff, denTF_leaf ef (Or.inl rfl) hl', vT_lit ef (Or.inl rfl) hl'] at hw
        have := hw.2.length_le
        simp at this; omega
      rw [pairIn_iff, denTF_leaf ef (Or.inl rfl) hl', vT_lit ef (Or.inl rfl) hl']
      have := InT.split_short (den := den) ef.den_term l v₁ y v₂ (by omega)
      rw [len] at this
      simpa [ef.den_term y] using this
    · exact ⟨_, take_closed_short l i short, Or.inl ⟨rfl, fun v₁ y v₂ len h => InT.split_closed (by omega) h⟩⟩
  · obtain ⟨l₁, x, l₂, rfl, len₁⟩ : ∃ l₁ x l₂, l = l₁ ++ x :: l₂ ∧ List.length l₁ = i := by
      refine ⟨l.take i, l[i]'(by omega), l.drop (i + 1), ?_, by simp; omega⟩
      simp
    obtain ⟨k, run, key⟩ := take_mid tag g l₁ x l₂
    rw [len₁] at run
    have hx : E x := hl x (by simp)
    have hl' : ∀ e ∈ l₁ ++ l₂, E e := fun e me => hl e (by
      rcases List.mem_append.mp me with me | me <;> simp [me])
    refine ⟨_, run, Or.inr ⟨⟨_, _, rfl, hx, tleaf_field g hl' key⟩, by simp, fun y w hw => ?_, fun v₁ y v₂ len => ?_⟩⟩
    · rw [pairIn_iff, denTF_leaf ef g hl', vT_lit ef g hl'] at hw
      have := hw.2.length_le
      simp at this; omega
    rw [pairIn_iff, denTF_leaf ef g hl', vT_lit ef g hl']
    exact InT.split l₁ x l₂ v₁ y v₂ (by omega)

/-- `tuple_split_negative_pairs/2` splits the negated literals of a line at an index. -/
theorem split_pairsO (ef : OptBase E V den K) (negs : List Term) (lits : ∀ N ∈ negs, TupleLit E N) (i : Nat) {m : Nat} :
    ∃ P, Elixir.Module.Types.Descr.«tuple_split_negative_pairs/2» (D m) (Term.list negs) (.integer i) = .ok (Term.list P) ∧
      (∀ p ∈ P, PairOk E p) ∧ (∀ (v₁ : List V) y v₂, v₁.length = i →
        ((∃ N ∈ negs, LitSem den N (v₁ ++ y :: v₂)) ↔ ∃ p ∈ P, PairIn E den p y (v₁ ++ v₂))) ∧
      P.length ≤ negs.length := by
  have each : ∀ N ∈ negs, (∀ (A : List Term) m', 0 ≤ m' →
      (D m').pure (.function false "Elixir.Module.Types.Descr" "-tuple_split_negative_pairs/2-fun-0-" 2 #[.integer i])
        #[N, Term.list A] = .ok (Term.list (splitH i N ++ A))) ∧ (∀ p ∈ splitH i N, PairOk E p) ∧
      ∀ (v₁ : List V) y v₂, v₁.length = i →
        (LitSem den N (v₁ ++ y :: v₂) ↔ ∃ p ∈ splitH i N, PairIn E den p y (v₁ ++ v₂)) := by
    intro N mN
    obtain ⟨k, tag, l, rfl, g, hl⟩ := lits N mN
    obtain ⟨res, run, ⟨rfl, none⟩ | ⟨ok, ne, -, sem⟩⟩ := take_pairO ef g hl i
    · have h : splitH i (.tuple #[.integer k, .atom tag, Term.list l]) = [] := by simp [splitH, run]
      refine ⟨fun A m' _ => ?_, by simp [h], fun v₁ y v₂ len => ?_⟩
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-tuple_split_negative_pairs/2-fun-0-/2».pure, h]
        simp [Elixir.Module.Types.Descr.«-tuple_split_negative_pairs/2-fun-0-/3», run]
      · simp only [h, List.not_mem_nil, false_and, exists_false, iff_false]
        exact fun hN => none v₁ y v₂ len (lit_sem hN)
    · have h : splitH i (.tuple #[.integer k, .atom tag, Term.list l]) = [res] := by simp [splitH, run, ne]
      refine ⟨fun A m' _ => ?_, by simp [h, ok], fun v₁ y v₂ len => ?_⟩
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-tuple_split_negative_pairs/2-fun-0-/2».pure, h]
        simp only [Elixir.Module.Types.Descr.«-tuple_split_negative_pairs/2-fun-0-/3», run, Lynx.Except.ok_bind]
        rfl
      · simp only [h, List.mem_singleton, exists_eq_left]
        rw [← sem v₁ y v₂ len]
        exact ⟨lit_sem, fun hv => ⟨k, tag, l, rfl, hv⟩⟩
  have fold := foldl_lists (K := 0) "Elixir.Module.Types.Descr" "-tuple_split_negative_pairs/2-fun-0-" #[.integer i]
    (splitH i) negs (fun N mN A m' h => (each N mN).1 A m' h) [] (m := m) (Nat.zero_le _)
  refine ⟨negs.reverse.flatMap (splitH i), ?_, fun p mp => ?_, fun v₁ y v₂ len => ?_, ?_⟩
  · simpa [Elixir.Module.Types.Descr.«tuple_split_negative_pairs/2»] using fold
  · simp only [List.mem_flatMap, List.mem_reverse] at mp
    obtain ⟨N, mN, mp⟩ := mp
    exact (each N mN).2.1 p mp
  · simp only [List.mem_flatMap, List.mem_reverse]
    constructor
    · rintro ⟨N, mN, hN⟩
      obtain ⟨p, mp, hp⟩ := ((each N mN).2.2 v₁ y v₂ len).mp hN
      exact ⟨p, ⟨N, mN, mp⟩, hp⟩
    · rintro ⟨p, ⟨N, mN, mp⟩, hp⟩
      exact ⟨N, mN, ((each N mN).2.2 v₁ y v₂ len).mpr ⟨p, mp, hp⟩⟩
  · have := flatMap_len_le negs.reverse (splitH i) 1 fun N _ => splitH_len i N
    simpa using this

/-- `tuple_pair_projection_keeps_full_fst?/2` checks for a remaining tuple outside every negated pair. -/
theorem keeps_fullO (ef : OptBase E V den K) (tz : TupEx E V den (K + 1)) {m : Nat} (hm : K + 1 ≤ m) (P : List Term) (hP : ∀ p ∈ P, PairOk E p)
    {b : Term} (hb : TField E b) : ∃ s : Bool,
      Elixir.Module.Types.Descr.«tuple_pair_projection_keeps_full_fst?/2» (D m) (Term.list P) b = .ok (boolAtom s) ∧
      (s = Bool.true ↔ ∃ w, denTF E den b w = Bool.true ∧
        ∀ p ∈ P, ∀ f nb, p = .tuple #[f, nb] → denTF E den nb w = Bool.false) := by
  obtain ⟨u, tu, su, run⟩ := union_pairs (den := den) P hP
  obtain ⟨d, rd, td, sd, -⟩ := tuple_diff_lh ef.litOk hb tu
  obtain ⟨e, re, se⟩ := tz td
  refine ⟨!e, ?_, ?_⟩
  · cases e <;> simp [Elixir.Module.Types.Descr.«tuple_pair_projection_keeps_full_fst?/2», run m, rd, re m hm,
      Erlang.erlang.«not/1», boolAtom]
  · cases e
    · simp only [Bool.not_false, true_iff]
      obtain ⟨w, hw⟩ := Classical.not_forall.mp (mt se.mpr (by simp))
      rw [sd] at hw
      simp only [Bool.not_eq_false, Bool.and_eq_true, Bool.not_eq_true'] at hw
      refine ⟨w, hw.1, fun p mp f nb e => ?_⟩
      cases h : denTF E den nb w
      · rfl
      · exact absurd ((su w).mpr ⟨p, mp, f, nb, e, h⟩) (by rw [hw.2]; simp)
    · simp only [Bool.not_true, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro w hw none
      have := (se.mp rfl) w
      rw [sd, hw] at this
      simp only [Bool.true_and, Bool.not_eq_false'] at this
      obtain ⟨p, mp, f, nb, e, h⟩ := (su w).mp this
      rw [none p mp f nb e] at h
      cases h


end

/-! Changing the semantics of element types. -/

section
variable {E : Term → Prop} {V : Type} {den den' : Term → V → Prop}

theorem inT_congrE {c : Bool} : ∀ {l : List Term} {vs : List V}, (∀ e ∈ l, ∀ w, den e w ↔ den' e w) →
    (InT den c l vs ↔ InT den' c l vs)
  | [], [], _ => Iff.rfl
  | [], _ :: _, _ => Iff.rfl
  | _ :: _, [], _ => Iff.rfl
  | e :: es, x :: xs, h => by
    simp only [InT]
    rw [h e List.mem_cons_self x, inT_congrE fun e' m => h e' (List.mem_cons_of_mem _ m)]

theorem valT_congrE (h : ∀ e, E e → ∀ w, den e w ↔ den' e w) (vs : List V) : valT E den vs = valT E den' vs := by
  funext t
  simp only [valT, LitSem]
  congr 1
  apply propext
  constructor <;> rintro ⟨t', c, ⟨k', tag', l', e', g', hl'⟩, k, tag, l, e, hin⟩ <;>
    refine ⟨t', c, ⟨k', tag', l', e', g', hl'⟩, k, tag, l, e, ?_⟩ <;>
    · rw [e] at e'
      obtain ⟨-, -, e₃⟩ := tuple3_inj e'
      have el : l = l' := list_inj e₃
      subst el
      first
        | exact (inT_congrE fun x mx => h x (hl' x mx)).mp hin
        | exact (inT_congrE fun x mx => h x (hl' x mx)).mpr hin

theorem denTF_congrE (h : ∀ e, E e → ∀ w, den e w ↔ den' e w) (x : Term) (vs : List V) :
    denTF E den x vs = denTF E den' x vs := by
  simp only [denTF, valT_congrE h vs]

variable {K : Nat}

/-- The facts the optimized operations need of element types hold for any semantics agreeing on them. -/
theorem OptBase.transferD (ob : OptBase E V den K) (h : ∀ e, E e → ∀ w, den e w ↔ den' e w) :
    OptBase E V den' K where
  term := ob.term
  den_term := fun v => (h _ ob.term v).mp (ob.den_term v)
  static := ob.static
  inhabited := ob.inhabited
  resp := fun he he' c d => (h _ he _).mp (ob.resp he he' c ((h _ he' _).mpr d))
  union := fun ha hb => let ⟨c, hc, run, sem⟩ := ob.union ha hb
    ⟨c, hc, run, fun v => by rw [← h _ hc, ← h _ ha, ← h _ hb]; exact sem v⟩
  inter := fun ha hb => let ⟨c, hc, run, sem⟩ := ob.inter ha hb
    ⟨c, hc, run, fun v => by rw [← h _ hc, ← h _ ha, ← h _ hb]; exact sem v⟩
  diff := fun ha hb => let ⟨c, hc, run, sem⟩ := ob.diff ha hb
    ⟨c, hc, run, fun v => by rw [← h _ hc, ← h _ ha, ← h _ hb]; exact sem v⟩
  empty := fun S ha => let ⟨b, run, ex⟩ := ob.empty S ha
    ⟨b, run, fun hS => (ex hS).trans (forall_congr' fun v => not_congr (h _ ha v))⟩
  sub := fun ha hb => let ⟨s, run, so⟩ := ob.sub ha hb
    ⟨s, run, fun hs v hv => (h _ hb v).mp (so hs v ((h _ ha v).mpr hv))⟩
  disj := fun ha hb => let ⟨s, run, so⟩ := ob.disj ha hb
    ⟨s, run, fun hs v hv hv' => so hs v ((h _ ha v).mpr hv) ((h _ hb v).mpr hv')⟩
  esub := ob.esub
  gsub := ob.gsub
  none := ob.none
  pos := ob.pos

theorem TupEx.transferD (tz : TupEx E V den K) (h : ∀ e, E e → ∀ w, den e w ↔ den' e w) : TupEx E V den' K :=
  fun fx => let ⟨b, run, ex⟩ := tz fx; ⟨b, run, by rw [ex]; simp only [denTF_congrE h]⟩

end

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty Tp : Term → Prop} {Kp : Nat}
  (sp' : SPkg Fn Nd Tp nodeExp Kp) (mapC : ∀ {x}, MapC Fn Ty x → Tp x) (up : ∀ {x}, Ty x → Tp x)
  (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
include sp' mapC up tr

/-- A map of a tuple field over a subclass of a class holds the tuples of values the field holds. -/
theorem tden_field {E : Term → Prop} (sub : ∀ {a}, E a → Ty a) {x : Term} (fx : TField E x) (u : List GW) :
    TDen Nd Tp (.map [(.atom "tuple", x)]) (gwTup u) ↔ denTF E (TDen Nd Ty) x u = Bool.true := by
  rw [TDen, gdw_map_iff sp'.gc, gptW_tup]
  simp only [mapLookup, List.find?_cons, compareExact_eq_atom, decide_true, Option.map_some, List.find?_nil,
    equalExact_eq_decide, cond_true, dn_tuple, denTF]
  rcases fx with ⟨k, rfl⟩ | wx
  · rw [denO_top, denO_top]
  · rw [denO_bdd tlit_not (wx.mono fun t ht => TLit.mono (fun _ h => up (sub h)) ht), denO_bdd tlit_not wx,
      eval_ext wx fun t ht => (valT_subC sp'.gc (fun h => up (sub h)) u ht.1.1).symm,
      valT_congrE (fun e he w => (tr (sub he) w).symm) u]

/-- Emptiness of tuple fields over a subclass of a class is exact, through the maps over the class. -/
theorem tupEx_up {E : Term → Prop} (sub : ∀ {a}, E a → Ty a) : TupEx E GW (TDen Nd Ty) Kp := by
  intro x fx
  have fxT : TField Ty x := fx.imp id fun wb => wb.mono fun t ht => TLit.mono (fun _ h => sub h) ht
  have tM : Tp (.map [(.atom "tuple", x)]) := mapC ⟨_, rfl, descrC_put descrC_nil fxT⟩
  refine ⟨bp (∀ w, ¬TDen Nd Tp (.map [(.atom "tuple", x)]) w), fun m hm => ?_, ?_⟩
  · have r := g_empty1T sp' tM hm
    rw [empty_map_seen] at r
    exact tuple_empty_of_single r
  · rw [bp_true]
    constructor
    · intro h u
      cases hu : denTF E (TDen Nd Ty) x u
      · rfl
      · exact absurd ((tden_field sp' mapC up tr sub fx u).mpr hu) (h _)
    · intro h w hw
      by_cases ht : (gptW Tp Nd nodeExp w).1.1 = "tuple"
      · obtain ⟨u, rfl⟩ := gw_tuple ht
        rw [tden_field sp' mapC up tr sub fx u, h u] at hw
        cases hw
      · rw [TDen, gdw_map_iff sp'.gc] at hw
        simp [mapLookup, ht, dn_none] at hw

end

section
variable {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat} {Safe : List (Term × Term) → Prop}

/-- `tuple_bdd_to_dnf_with_negations/1` lists the non-empty lines of a BDD, the same at every call depth. -/
theorem dnf_negU (ops : ElemOk E K) (dops : ElemDiff E K) (sem : ElemSem E K V den Safe) (hS : Safe [])
    {r : Term} (wr : Bdd (TLit E) r) :
    ∃ lines : List Term, (∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_with_negations/1» (D m) r =
        .ok (Term.list lines)) ∧ (∀ L ∈ lines, TLine E L ∧ ∃ v, InLine den L v) ∧
      ∀ v, eval (valT E den v) r = Bool.true ↔ ∃ L ∈ lines, InLine den L v := by
  obtain ⟨all, run, tl, sl⟩ := dnf_tupleU ops sem wr (fun t h => h.1) [] (.tuple #[.atom "open", .nil]) []
    ⟨"open", [], rfl, Or.inl rfl, by simp⟩ (by simp)
  have keeps : ∀ L ∈ all, ∃ keep : Bool, (∀ m acc, K + 2 ≤ m →
      (D m).pure (.function false "Elixir.Module.Types.Descr" "-tuple_bdd_to_dnf_with_negations/1-fun-0-" 2 #[]) #[L, acc] =
        .ok (if keep then .cons L acc else acc)) ∧ (keep = Bool.true ↔ ∃ v, InLine den L v) :=
    fun L mL => line_keep ops dops sem hS (tl L mL)
  classical
  let keep : Term → Bool := fun L => if h : L ∈ all then Classical.choose (keeps L h) else Bool.false
  have hk : ∀ L ∈ all, (∀ m acc, K + 2 ≤ m →
      (D m).pure (.function false "Elixir.Module.Types.Descr" "-tuple_bdd_to_dnf_with_negations/1-fun-0-" 2 #[]) #[L, acc] =
        .ok (if keep L then .cons L acc else acc)) ∧ (keep L = Bool.true ↔ ∃ v, InLine den L v) := by
    intro L mL
    simp only [keep, dite_eq_left mL]
    exact Classical.choose_spec (keeps L mL)
  have e := foldl_filter keep all []
  simp only [List.append_nil] at e
  simp only [Term.list] at e
  refine ⟨(all.filter keep).reverse, fun m hm => ?_, fun L mL => ?_, fun v => ?_⟩
  · have fold := foldl_det (K := K + 2) "Elixir.Module.Types.Descr" "-tuple_bdd_to_dnf_with_negations/1-fun-0-" #[]
      (fun x a => if keep x then .cons x a else a) all (fun x mx a m hm => (hk x mx).1 m a hm) .nil hm
    simp only [Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_with_negations/1»]
    have run' : Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6» (D m) (.atom "tuple") .nil (.tuple #[.atom "open", .nil]) .nil r (.map []) =
        .ok (Term.list all) := by simpa using run m (by omega)
    simp only [run', Lynx.Except.ok_bind]
    rw [show (do
        let f ← (pure (Term.function false "Elixir.Module.Types.Descr" "-tuple_bdd_to_dnf_with_negations/1-fun-0-" 2 #[]) :
          Except Exception Term)
        Erlang.lists.«foldl/3» (D m) f .nil (Term.list all)) =
        Erlang.lists.«foldl/3» (D m) (.function false "Elixir.Module.Types.Descr" "-tuple_bdd_to_dnf_with_negations/1-fun-0-" 2 #[])
          .nil (Term.list all) from rfl, fold, e]
  · simp only [List.mem_reverse, List.mem_filter] at mL
    exact ⟨tl L mL.1, (hk L mL.1).2.mp mL.2⟩
  · have hp : InPos den (.tuple #[.atom "open", .nil]) v := ⟨"open", [], rfl, InT.open_nil v⟩
    rw [← (by simpa [hp] using sl v : (∃ L ∈ all, InLine den L v) ↔ eval (valT E den v) r = Bool.true)]
    constructor
    · rintro ⟨L, mL, hL⟩
      exact ⟨L, by simp [mL, (hk L mL).2.mpr ⟨v, hL⟩], hL⟩
    · rintro ⟨L, mL, hL⟩
      simp only [List.mem_reverse, List.mem_filter] at mL
      exact ⟨L, mL.1, hL⟩

theorem pos_sizeO (ef : OptBase E V den K) (n : Nat) {ok : Term → Prop} {r : Term} (wr : Bdd ok r)
    (okT : ∀ t, ok t → TupleOk E t) : ∀ g : Bool, ∃ b : Bool,
      Elixir.Module.Types.Descr.«tuple_bdd_positive_size_at_least?/3» r (.integer n) (boolAtom g) = .ok (boolAtom b) ∧
      (b = Bool.true → ∀ v, eval (valT E den v) r = Bool.true → (g = Bool.true → n ≤ List.length v) → n ≤ List.length v) := by
  refine Bdd.induction (P := fun ok r => (∀ t, ok t → TupleOk E t) → ∀ g : Bool, ∃ b : Bool,
      Elixir.Module.Types.Descr.«tuple_bdd_positive_size_at_least?/3» r (.integer n) (boolAtom g) = .ok (boolAtom b) ∧
      (b = Bool.true → ∀ v, eval (valT E den v) r = Bool.true → (g = Bool.true → n ≤ List.length v) → n ≤ List.length v))
    ?_ ?_ ?_ ?_ ok r wr okT
  · intro ok _ g
    refine ⟨g, ?_, fun h v _ hg => hg h⟩
    cases g <;> rfl
  · intro ok _ g
    refine ⟨Bool.true, ?_, fun _ v h => by simp at h⟩
    cases g <;> rfl
  · intro ok k x y okl okLit g
    obtain ⟨⟨k', tag, l, e, gt, el⟩, -⟩ := okLit _ okl
    cases g
    · refine ⟨decide (n ≤ l.length), ?_, fun h v hv _ => ?_⟩
      · rw [e]
        unfold Elixir.Module.Types.Descr.«tuple_bdd_positive_size_at_least?/3»
        by_cases h : n ≤ l.length <;> simp [length_list, boolAtom, h]
      · simp only [decide_eq_true_eq] at h
        rw [eval_leaf, e] at hv
        have := (lit_sem (valT_lit ef.semR.toElemSemOps ⟨k', tag, l, rfl, gt, el⟩ hv)).length_le
        omega
    · exact ⟨Bool.true, by rfl, fun _ v _ hg => hg rfl⟩
  · intro ok h lit c u d leaf okl hc hu hd ic iu idd okLit g
    have hl := okLit _ okl
    obtain ⟨k', tag, l, rfl, gt, el⟩ := hl.1
    have okLit' : ∀ t, Above ok (.tuple #[.integer k', .atom tag, Term.list l]) t → TupleOk E t := fun t ht => okLit t ht.1
    cases g
    · obtain ⟨bu, ru, su⟩ := iu okLit' Bool.false
      obtain ⟨bc, rc, sc⟩ := ic okLit' (decide (n ≤ l.length))
      obtain ⟨bd, rd, sd⟩ := idd okLit' Bool.false
      refine ⟨bu && bc && bd, ?_, fun hb v hv _ => ?_⟩
      · unfold Elixir.Module.Types.Descr.«tuple_bdd_positive_size_at_least?/3»
        simp only [boolAtom_false] at ru rd
        have rc' := rc
        by_cases hn : n ≤ l.length <;> simp only [hn, decide_true, decide_false, boolAtom_true, boolAtom_false] at rc' <;>
          cases bu <;> cases bc <;> cases bd <;>
          simp [length_list, ru, rc', rd, Lynx.Except.andAlso, boolAtom, hn]
      · simp only [Bool.and_eq_true] at hb
        rw [eval_node] at hv
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hv
        rcases hv with (⟨hlit, hcv⟩ | huv) | ⟨-, hdv⟩
        · refine sc hb.1.2 v hcv fun hg => ?_
          simp only [decide_eq_true_eq] at hg
          have := (lit_sem (valT_lit ef.semR.toElemSemOps ⟨k', tag, l, rfl, gt, el⟩ hlit)).length_le
          omega
        · exact su hb.1.1 v huv (by simp)
        · exact sd hb.2 v hdv (by simp)
    · exact ⟨Bool.true, by rfl, fun _ v _ hg => hg rfl⟩

theorem size_at_leastO (ef : OptBase E V den K) (tz : TupEx E V den (K + 1)) {m : Nat} (hm : K + 1 ≤ m) {b : Term} (hb : TField E b) (n : Nat)
    (hn : 1 ≤ n) : ∃ sz : Bool, Elixir.Module.Types.Descr.«tuple_of_size_at_least_static?/2» (D m)
      (.map [(.atom "tuple", b)]) (.integer n) = .ok (boolAtom sz) ∧
      (sz = Bool.true ↔ ∀ v, denTF E den b v = Bool.true → n ≤ List.length v) := by
  -- The positive check, sound.
  obtain ⟨p, rp, sp⟩ : ∃ p : Bool, Elixir.Module.Types.Descr.«tuple_bdd_positive_size_at_least?/2» b (.integer n) =
      .ok (boolAtom p) ∧ (p = Bool.true → ∀ v, denTF E den b v = Bool.true → n ≤ List.length v) := by
    rw [pos2_ne b hn]
    rcases hb with ⟨k, rfl⟩ | wb
    · refine ⟨Bool.false, ?_, by simp⟩
      have := ge_ints 0 n
      have nn : decide (n ≤ 0) = Bool.false := by simp; omega
      rw [nn] at this
      simpa [Elixir.Module.Types.Descr.«tuple_bdd_positive_size_at_least?/3», Erlang.erlang.«length/1»] using this
    · obtain ⟨p, rp, sp⟩ := pos_sizeO ef n wb (fun t h => h.1) Bool.false
      exact ⟨p, rp, fun h v hv => sp h v (by rwa [denTF_bdd wb] at hv) (by simp)⟩
  obtain ⟨k, rk, key⟩ := leaf_new_key "open" (Or.inl rfl) (List.replicate n (.atom "term"))
  have hl : ∀ e ∈ List.replicate n (.atom "term"), E e := fun e me => by rw [List.eq_of_mem_replicate me]; exact ef.term
  obtain ⟨d, rd, td, sd, -⟩ := tuple_diff_lh ef.litOk hb (tleaf_field (Or.inl rfl) hl key)
  obtain ⟨e, re, se⟩ := tz td
  have leafSem : ∀ v, denTF E den (.tuple #[.integer k, .atom "open", Term.list (List.replicate n (.atom "term"))]) v =
      Bool.true ↔ n ≤ List.length v := fun v => by
    rw [denTF_leaf ef (Or.inl rfl) hl, vT_lit ef (Or.inl rfl) hl]
    exact inT_terms_iff ef.den_term n v
  cases p
  · refine ⟨e, ?_, ?_⟩
    · unfold Elixir.Module.Types.Descr.«tuple_of_size_at_least_static?/2»
      simp [getMapKeys_single, mapLookup, rp, dup_nat, Elixir.Module.Types.Descr.«tuple_new/2», rk, rd, re m hm,
        Lynx.Except.orElse, boolAtom]
    · rw [se]
      constructor
      · intro h v hv
        have := h v
        rw [sd, hv] at this
        simp only [Bool.true_and, Bool.not_eq_false'] at this
        exact (leafSem v).mp this
      · intro h v
        rw [sd]
        cases hv : denTF E den b v
        · rfl
        · simp [(leafSem v).mpr (h v hv)]
  · refine ⟨Bool.true, ?_, ⟨fun _ => sp rfl, fun _ => rfl⟩⟩
    unfold Elixir.Module.Types.Descr.«tuple_of_size_at_least_static?/2»
    simp [getMapKeys_single, mapLookup, rp, Lynx.Except.orElse, boolAtom]

theorem leaf_fetchO (ef : OptBase E V den K) {tag : String} (g : tag = "open" ∨ tag = "closed") {l : List Term}
    (hl : ∀ e ∈ l, E e) (ne : ∃ v, InT den (tag == "closed") l v) (i : Nat) :
    ∃ e o, Elixir.Module.Types.Descr.«tuple_fetch_element/3» (Term.list l) (.integer i) (.atom tag) =
        .ok (.tuple #[e, boolAtom o]) ∧ E e ∧
      (∀ v₁ y v₂, List.length v₁ = i → InT den (tag == "closed") l (v₁ ++ y :: v₂) → den e y) ∧
      (o = Bool.true ↔ ∃ v, InT den (tag == "closed") l v ∧ List.length v ≤ i) ∧
      (∀ y, den e y → ∃ v₁ v₂, List.length v₁ = i ∧ InT den (tag == "closed") l (v₁ ++ y :: v₂)) := by
  obtain ⟨v₀, hv₀⟩ := ne
  have hfe := fetch_element tag g l i
  by_cases short : i < l.length
  · obtain ⟨l₁, x, l₂, rfl, len₁⟩ : ∃ l₁ x l₂, l = l₁ ++ x :: l₂ ∧ List.length l₁ = i := by
      refine ⟨l.take i, l[i]'short, l.drop (i + 1), ?_, by simp; omega⟩
      simp
    have e : (l₁ ++ x :: l₂)[i]'(by simp; omega) = x := by subst len₁; simp
    refine ⟨x, Bool.false, by rw [hfe, dite_eq_left short, e]; rfl, hl x (by simp),
      fun v₁ y v₂ len h => ((InT.split l₁ x l₂ v₁ y v₂ (by omega)).mp h).1, ⟨fun h => (by cases h), ?_⟩, fun y hy => ?_⟩
    · rintro ⟨v, hv, len⟩
      have := hv.length_le
      simp at this; omega
    · obtain ⟨w₁, y₀, w₂, rfl, h₁, -, h₂⟩ := (InT.mid l₁ x l₂).mp hv₀
      have lw := h₁.closed_length
      have rest := ((InT.split l₁ x l₂ w₁ y₀ w₂ (by omega)).mp hv₀).2
      exact ⟨w₁, w₂, by omega, (InT.split l₁ x l₂ w₁ y w₂ (by omega)).mpr ⟨hy, rest⟩⟩
  · rcases g with rfl | rfl
    · refine ⟨.atom "term", Bool.true, by rw [hfe]; simp [short], ef.term, fun _ y _ _ _ => ef.den_term y,
        ⟨fun _ => ⟨v₀.take l.length, InT.open_take (by simpa using hv₀), by simp; omega⟩, fun _ => rfl⟩,
        fun y _ => ?_⟩
      have h₀ : InT den Bool.false l v₀ := by simpa using hv₀
      have lv := InT.open_length h₀
      let p := v₀.take l.length
      have hp : InT den Bool.false l p := InT.open_take h₀
      have lp : p.length = l.length := by simp [p]; omega
      let pad := List.replicate (i - l.length) (Classical.choice ef.inhabited)
      refine ⟨p ++ pad, [], by simp [pad, lp]; omega, ?_⟩
      simpa using InT.open_ext (pad ++ [y]) hp
    · refine ⟨.map [], Bool.true, by rw [hfe]; simp [short], ef.none,
        fun v₁ y v₂ len h => absurd h (InT.split_closed (l := l) (v₁ := v₁) (by omega)), ⟨fun _ => ⟨v₀, hv₀, ?_⟩, fun _ => rfl⟩,
        fun y hy => absurd hy (ef.den_none y)⟩
      have := (by simpa using hv₀ : InT den Bool.true l v₀).closed_length
      omega

end

/-! The projections of tuple lines at an index, with optimized operations climbing leveled classes. -/

/-- The levels `tuple_bdd_fetch_lines/3` climbs on a line: one per negated literal, one per pair a projection may
split into, and one for the union. -/
def lineCost : Term → Nat
  | .tuple ⟨[_, _, negs]⟩ => tlen negs + 2 ^ tlen negs + 1
  | _ => 0

theorem lineCost_eq (a b : Term) (negs : List Term) :
    lineCost (.tuple #[a, b, Term.list negs]) = negs.length + 2 ^ negs.length + 1 := by
  simp [lineCost, tlen_list]

/-- The levels `tuple_bdd_fetch_lines/3` climbs on lines. -/
def fcost (lines : List Term) : Nat := (lines.map lineCost).sum

theorem fcost_cons (L : Term) (lines : List Term) : fcost (L :: lines) = lineCost L + fcost lines := by
  simp [fcost]

/-- Lists of pairs whose element types are of a class and whose tuple types are not empty. -/
def QOkL {V : Type} (Fe B : Term → Prop) (den : Term → V → Prop) (Q : List Term) : Prop :=
  ∀ p ∈ Q, ∃ f b, p = .tuple #[f, b] ∧ Fe f ∧ TField B b ∧ ∃ w, denTF B den b w = Bool.true

theorem QOkL.mono {V : Type} {Fe Fe' B : Term → Prop} {den : Term → V → Prop} {Q : List Term} (h : QOkL Fe B den Q)
    (sub : ∀ {a}, Fe a → Fe' a) : QOkL Fe' B den Q := fun p mp =>
  let ⟨f, b, e, hf, hb, nb⟩ := h p mp; ⟨f, b, e, sub hf, hb, nb⟩

section
variable {B : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (tz : TupEx B V den (K + 1))
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a)
  (ops : ∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K [])
  (emp : ∀ {i a}, F i a → ∃ b : Bool, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) a = .ok (boolAtom b)) ∧
    (b = Bool.true ↔ ∀ v, ¬den a v))
  (resp : ∀ {i j e e' v}, F i e → F j e' → compare (fuel e e') e e' = .eq → den e' v → den e v)
include ob tz mono inB ops emp resp

/-- `prepend_tuple_pair_unless_empty_diff/4` keeps the pair of the difference, unless it is empty. -/
theorem prepend_pairL {j : Nat} (hj : j < M) {m : Nat} (hm : K ≤ m) {f nv b : Term} (hf : F j f) (hnv : F j nv)
    (hb : TField B b) (nb : ∃ w, denTF B den b w = Bool.true) :
    ∃ new, (∀ A, Elixir.Module.Types.Descr.«prepend_tuple_pair_unless_empty_diff/4» (D m) f nv b (Term.list A) =
        .ok (Term.list (new ++ A))) ∧ QOkL (F (j + 1)) B den new ∧
      (∀ y w, InPairs B den new y w ↔ (den f y ∧ ¬den nv y) ∧ denTF B den b w = Bool.true) ∧ QF den new ∧
      new.length ≤ 1 := by
  obtain ⟨d, hd, rd, sd⟩ := (ops j hj).opt_diff hf hnv hm
  obtain ⟨e, re, se⟩ : ∃ e : Bool, Elixir.Module.Types.Descr.«empty?/1» (D m) d = .ok (boolAtom e) ∧
      (e = Bool.true ↔ ∀ v, ¬den d v) := let ⟨e, re, se⟩ := emp hd; ⟨e, re m hm, se⟩
  cases e
  · refine ⟨[.tuple #[d, b]], fun A => ?_, ?_, fun y w => ?_, fun p mp => ?_, by simp⟩
    · simp [Elixir.Module.Types.Descr.«prepend_tuple_pair_unless_empty_diff/4»,
        Elixir.Module.Types.Descr.«opt_difference/2», rd, re, Lynx.Term.isMember, Term.list]
    · intro p mp; simp at mp; subst mp; exact ⟨d, b, rfl, hd, hb, nb⟩
    · simp [InPairs, pairIn_iff, sd]
    · simp at mp; subst mp
      exact ⟨d, b, rfl, Classical.byContradiction fun none => by
        have := se.mpr fun v hv => none ⟨v, hv⟩
        cases this⟩
  · refine ⟨[], fun A => ?_, by simp [QOkL], fun y w => ?_, by simp [QF], by simp⟩
    · simp [Elixir.Module.Types.Descr.«prepend_tuple_pair_unless_empty_diff/4»,
        Elixir.Module.Types.Descr.«opt_difference/2», rd, re, Lynx.Term.isMember]
    · simp only [InPairs, List.not_mem_nil, false_and, exists_false, false_iff, not_and]
      intro h₁ _
      exact se.mp rfl y ((sd y).mpr h₁)


/-- One step of `tuple_project_negative_pairs/3`: a pair minus a negated pair, as pairs of non-empty tuple types. -/
theorem project_stepL {j : Nat} (hj : j < M) {m : Nat} (hm : K + 1 ≤ m) {nv nb x : Term} (hnv : F j nv)
    (hnb : TField B nb) (hx : QOkL (F j) B den [x]) :
    ∃ new, (∀ A, Elixir.Module.Types.Descr.«-tuple_project_negative_pairs/3-fun-0-/4» (D m) nb nv x (Term.list A) =
        .ok (Term.list (new ++ A))) ∧ QOkL (F (j + 1)) B den new ∧
      (∀ y w, InPairs B den new y w ↔ PairIn B den x y w ∧ ¬(den nv y ∧ denTF B den nb w = Bool.true)) ∧
        (QF den [x] → QF den new) ∧ new.length ≤ 2 := by
  obtain ⟨f, b, rfl, hf, hb, nbw⟩ := hx _ List.mem_cons_self
  obtain ⟨ib, rib, tib, sib, -⟩ := tuple_inter_lh (den := den) hb hnb
  obtain ⟨eib, reib, seib⟩ := tz tib
  obtain ⟨i_f, hif, rif, sif⟩ := (ops j hj).opt_inter hf hnv (show K ≤ m by omega)
  obtain ⟨e1, re1, se1⟩ : ∃ e : Bool, Elixir.Module.Types.Descr.«empty?/1» (D m) i_f = .ok (boolAtom e) ∧
      (e = Bool.true ↔ ∀ v, ¬den i_f v) := let ⟨e, re, se⟩ := emp hif; ⟨e, re m (by omega), se⟩
  obtain ⟨db, rdb, tdb, sdb, -⟩ := tuple_diff_lh ob.litOk hb hnb
  obtain ⟨e2, re2, se2⟩ := tz tdb
  obtain ⟨pnew, rp, qp, sp, fp, lp⟩ := prepend_pairL ob tz mono inB ops emp resp hj (m := m) (by omega) hf hnv hb nbw
  have keepSem : ∀ y w, InPairs B den [.tuple #[f, b]] y w ↔ PairIn B den (.tuple #[f, b]) y w := fun y w => by
    simp [InPairs]
  by_cases keep : (∃ k r, nb = .tuple #[k, .atom "closed", r]) ∧ eib = Bool.true
  · obtain ⟨⟨k, r, rfl⟩, rfl⟩ := keep
    refine ⟨[.tuple #[f, b]], fun A => ?_, hx.mono mono, fun y w => ?_, id, by simp⟩
    · rw [Elixir.Module.Types.Descr.«-tuple_project_negative_pairs/3-fun-0-/4».eq_def]
      simp [rib, reib m hm, Lynx.Term.isMember, Term.list]
    · rw [keepSem, pairIn_iff]
      refine ⟨fun h => ⟨h, fun ⟨_, h'⟩ => ?_⟩, fun h => h.1⟩
      have := seib.mp rfl w
      rw [sib, h.2, h'] at this
      cases this
  -- The pair meets the negated pair: the intersection of the remaining tuples is not known to be empty.
  cases e1
  · cases e2
    · refine ⟨pnew ++ [.tuple #[i_f, db]], fun A => ?_, ?_, fun y w => ?_, fun _ p mp => ?_, by simp; omega⟩
      · rw [Elixir.Module.Types.Descr.«-tuple_project_negative_pairs/3-fun-0-/4».eq_def]
        have rp' := rp (.tuple #[i_f, db] :: A)
        simp only [Term.list] at rp'
        by_cases hc : ∃ k r, nb = .tuple #[k, .atom "closed", r]
        · obtain ⟨k, r, rfl⟩ := hc
          have : eib = Bool.false := by
            cases eib
            · rfl
            · exact absurd ⟨⟨k, r, rfl⟩, rfl⟩ keep
          subst this
          simp [rib, reib m hm, Lynx.Term.isMember, Elixir.Module.Types.Descr.«opt_intersection/2», rif, re1, rdb,
            re2 m hm, rp']
        · simp only
          split
          · exact absurd ⟨_, _, rfl⟩ hc
          · simp [Lynx.Term.isMember, Elixir.Module.Types.Descr.«opt_intersection/2», rif, re1, rdb, re2 m hm, rp']
      · intro p mp
        rcases List.mem_append.mp mp with mp | mp
        · exact qp p mp
        · simp at mp; subst mp
          refine ⟨i_f, db, rfl, hif, tdb, ?_⟩
          exact Classical.byContradiction fun none => by
            have := se2.mpr fun v => by
              cases h : denTF B den db v
              · rfl
              · exact absurd ⟨v, h⟩ none
            cases this
      · simp only [InPairs, List.mem_append, List.mem_singleton] at sp ⊢
        rw [pairIn_iff]
        constructor
        · rintro ⟨p, mp | rfl, hp⟩
          · obtain ⟨⟨h₁, h₂⟩, h₃⟩ := (sp y w).mp ⟨p, mp, hp⟩
            exact ⟨⟨h₁, h₃⟩, fun h => h₂ h.1⟩
          · rw [pairIn_iff, sif, sdb] at hp
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
            refine ⟨⟨hp.1.1, hp.2.1⟩, fun h => ?_⟩
            rw [h.2] at hp; cases hp.2.2
        · rintro ⟨⟨h₁, h₂⟩, h₃⟩
          by_cases hn : den nv y
          · refine ⟨_, Or.inr rfl, ?_⟩
            rw [pairIn_iff, sif, sdb, h₂]
            cases h : denTF B den nb w
            · exact ⟨⟨h₁, hn⟩, rfl⟩
            · exact absurd ⟨hn, h⟩ h₃
          · obtain ⟨p, mp, hp⟩ := (sp y w).mpr ⟨⟨h₁, hn⟩, h₂⟩
            exact ⟨p, Or.inl mp, hp⟩
      · rcases List.mem_append.mp mp with mp | mp
        · exact fp p mp
        · simp at mp; subst mp
          exact ⟨i_f, db, rfl, Classical.byContradiction fun none => by
            have := se1.mpr fun v hv => none ⟨v, hv⟩
            cases this⟩
    · refine ⟨pnew, fun A => ?_, qp, fun y w => ?_, fun _ => fp, by omega⟩
      · rw [Elixir.Module.Types.Descr.«-tuple_project_negative_pairs/3-fun-0-/4».eq_def]
        by_cases hc : ∃ k r, nb = .tuple #[k, .atom "closed", r]
        · obtain ⟨k, r, rfl⟩ := hc
          have : eib = Bool.false := by
            cases eib
            · rfl
            · exact absurd ⟨⟨k, r, rfl⟩, rfl⟩ keep
          subst this
          simp [rib, reib m hm, Lynx.Term.isMember, Elixir.Module.Types.Descr.«opt_intersection/2», rif, re1, rdb, re2 m hm, rp A]
        · simp only
          split
          · exact absurd ⟨_, _, rfl⟩ hc
          · simp [Lynx.Term.isMember, Elixir.Module.Types.Descr.«opt_intersection/2», rif, re1, rdb, re2 m hm, rp A]
      · rw [sp, pairIn_iff]
        have cover : ∀ w, denTF B den b w = Bool.true → denTF B den nb w = Bool.true := fun w h => by
          have := se2.mp rfl w
          rw [sdb, h] at this
          simpa using this
        constructor
        · rintro ⟨⟨h₁, h₂⟩, h₃⟩; exact ⟨⟨h₁, h₃⟩, fun h => h₂ h.1⟩
        · rintro ⟨⟨h₁, h₂⟩, h₃⟩; exact ⟨⟨h₁, fun hn => h₃ ⟨hn, cover w h₂⟩⟩, h₂⟩
  · refine ⟨[.tuple #[f, b]], fun A => ?_, hx.mono mono, fun y w => ?_, id, by simp⟩
    · rw [Elixir.Module.Types.Descr.«-tuple_project_negative_pairs/3-fun-0-/4».eq_def]
      by_cases hc : ∃ k r, nb = .tuple #[k, .atom "closed", r]
      · obtain ⟨k, r, rfl⟩ := hc
        have : eib = Bool.false := by
          cases eib
          · rfl
          · exact absurd ⟨⟨k, r, rfl⟩, rfl⟩ keep
        subst this
        simp [rib, reib m hm, Lynx.Term.isMember, Elixir.Module.Types.Descr.«opt_intersection/2», rif, re1, Term.list]
      · simp only
        split
        · exact absurd ⟨_, _, rfl⟩ hc
        · simp [Lynx.Term.isMember, Elixir.Module.Types.Descr.«opt_intersection/2», rif, re1, Term.list]
    · rw [keepSem, pairIn_iff]
      refine ⟨fun h => ⟨h, fun h' => (se1.mp rfl) y ((sif y).mpr ⟨h.1, h'.1⟩)⟩, fun h => h.1⟩

theorem project_pairsL {n : Nat} (hn : K + 1 ≤ n) (P : List Term) (hP : ∀ p ∈ P, PairOk B p) (hPM : P.length ≤ M)
    {value rest : Term} (hv : F 0 value) (hr : TField B rest) (nr : ∃ w, denTF B den rest w = Bool.true) :
    ∃ Q, Elixir.Module.Types.Descr.«tuple_project_negative_pairs/3» (D (n + 2)) (Term.list P) value rest =
        .ok (Term.list Q) ∧ QOkL (F P.length) B den Q ∧
      (∀ y w, InPairs B den Q y w ↔ den value y ∧ denTF B den rest w = Bool.true ∧ ∀ p ∈ P, ¬PairIn B den p y w) ∧
        ((∃ y, den value y) → QF den Q) ∧ Q.length ≤ 2 ^ P.length := by
  obtain ⟨r, ⟨Q, rfl, qQ, sQ, fQ, lQ⟩, run⟩ := foldl_rel_atB (m := n + 2) "Elixir.Module.Types.Descr"
    "-tuple_project_negative_pairs/3-fun-1-" #[]
    (fun pre a => ∃ Q, a = Term.list Q ∧ QOkL (F pre.length) B den Q ∧ (∀ y w, InPairs B den Q y w ↔
      den value y ∧ denTF B den rest w = Bool.true ∧ ∀ p ∈ pre, ¬PairIn B den p y w) ∧
      ((∃ y, den value y) → QF den Q) ∧ Q.length ≤ 2 ^ pre.length) P
    (fun pre x a ⟨rst, ex⟩ ⟨Q, ea, qQ, sQ, fQ, lQ⟩ => by
      subst ea
      have mx : x ∈ P := by rw [← ex]; simp
      have hj : pre.length < M := by
        have := congrArg List.length ex; simp at this; omega
      obtain ⟨nv, nb, rfl, hnv, hnb⟩ := hP x mx
      have each : ∀ p ∈ Q, ∃ new, (∀ A, Elixir.Module.Types.Descr.«-tuple_project_negative_pairs/3-fun-0-/4» (D n) nb nv
          p (Term.list A) = .ok (Term.list (new ++ A))) ∧ QOkL (F (pre.length + 1)) B den new ∧
          (∀ y w, InPairs B den new y w ↔ PairIn B den p y w ∧ ¬(den nv y ∧ denTF B den nb w = Bool.true)) ∧
          (QF den [p] → QF den new) ∧ new.length ≤ 2 :=
        fun p mp => project_stepL ob tz mono inB ops emp resp hj hn (lvl_le mono (Nat.zero_le _) (inB hnv)) hnb
          fun p' mp' => by rw [List.mem_singleton] at mp'; rw [mp']; exact qQ p mp
      classical
      let h : Term → List Term := fun p => if hp : p ∈ Q then Classical.choose (each p hp) else []
      have hh : ∀ p ∈ Q, (∀ A, Elixir.Module.Types.Descr.«-tuple_project_negative_pairs/3-fun-0-/4» (D n) nb nv
          p (Term.list A) = .ok (Term.list (h p ++ A))) ∧ QOkL (F (pre.length + 1)) B den (h p) ∧
          (∀ y w, InPairs B den (h p) y w ↔ PairIn B den p y w ∧ ¬(den nv y ∧ denTF B den nb w = Bool.true)) ∧
          (QF den [p] → QF den (h p)) ∧ (h p).length ≤ 2 := by
        intro p mp
        simp only [h, dite_eq_left mp]
        exact Classical.choose_spec (each p mp)
      have inner := foldl_lists_at (m := n + 1) "Elixir.Module.Types.Descr" "-tuple_project_negative_pairs/3-fun-0-"
        #[nb, nv] h Q (fun p mp A => by
          rw [Erlang.program.«Elixir.Module.Types.Descr:-tuple_project_negative_pairs/3-fun-0-/2».pure]
          exact (hh p mp).1 A) []
      refine ⟨Term.list (Q.reverse.flatMap h), ⟨Q.reverse.flatMap h, rfl, fun p mp => ?_, fun y w => ?_, fun nv p mp => ?_,
        ?_⟩, ?_⟩
      · simp only [List.mem_flatMap, List.mem_reverse] at mp
        obtain ⟨q, mq, mp⟩ := mp
        simpa using (hh q mq).2.1 p mp
      · simp only [InPairs, List.mem_flatMap, List.mem_reverse, List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨p, ⟨q, mq, mp⟩, hp⟩
          obtain ⟨hq, hn'⟩ := ((hh q mq).2.2.1 y w).mp ⟨p, mp, hp⟩
          obtain ⟨h₁, h₂, h₃⟩ := (sQ y w).mp ⟨q, mq, hq⟩
          refine ⟨h₁, h₂, fun p' mp' hp' => ?_⟩
          rcases mp' with mp' | rfl
          · exact h₃ p' mp' hp'
          · exact hn' (pairIn_iff.mp hp')
        · rintro ⟨h₁, h₂, h₃⟩
          obtain ⟨q, mq, hq⟩ := (sQ y w).mpr ⟨h₁, h₂, fun p' mp' => h₃ p' (Or.inl mp')⟩
          obtain ⟨p, mp, hp⟩ := ((hh q mq).2.2.1 y w).mpr ⟨hq, fun h => h₃ _ (Or.inr rfl) (pairIn_iff.mpr h)⟩
          exact ⟨p, ⟨q, mq, mp⟩, hp⟩
      · simp only [List.mem_flatMap, List.mem_reverse] at mp
        obtain ⟨q, mq, mp⟩ := mp
        exact (hh q mq).2.2.2.1 (fun p' mp' => by rw [List.mem_singleton] at mp'; rw [mp']; exact fQ nv q mq) p mp
      · have := flatMap_len_le (Q.reverse) h 2 fun q mq => (hh q (List.mem_reverse.mp mq)).2.2.2.2
        simp only [List.length_reverse] at this
        simp only [List.length_append, List.length_singleton, Nat.pow_succ]
        omega
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-tuple_project_negative_pairs/3-fun-1-/2».pure]
        simpa [Elixir.Module.Types.Descr.«-tuple_project_negative_pairs/3-fun-1-/2»] using inner)
    (Term.list [.tuple #[value, rest]]) ⟨[.tuple #[value, rest]], rfl, fun p mp => by
      simp at mp; subst mp; exact ⟨value, rest, rfl, hv, hr, nr⟩, fun y w => by simp [InPairs, pairIn_iff],
      fun ⟨y, hy⟩ p mp => by simp at mp; subst mp; exact ⟨value, rest, rfl, y, hy⟩, by simp⟩
  exact ⟨Q, by simpa [Elixir.Module.Types.Descr.«tuple_project_negative_pairs/3»] using run, qQ, sQ, fQ, lQ⟩


/-- Folding unions of the first elements of pairs of a level into an accumulator of the level climbs one level per
pair. -/
theorem union_fields_fromL {n : Nat} (hn : K ≤ n) (Q : List Term) (j : Nat)
    (hQ : ∀ p ∈ Q, ∃ f b, p = .tuple #[f, b] ∧ F j f) {acc : Term} (hacc : F j acc) (hM : j + Q.length ≤ M) :
    ∃ u, F (j + Q.length) u ∧ Erlang.lists.«foldl/3» (D (n + 1))
        (.function false "Elixir.Module.Types.Descr" "-tuple_bdd_fetch_lines/3-fun-0-" 2 #[]) acc (Term.list Q) = .ok u ∧
      ∀ y, den u y ↔ den acc y ∨ ∃ p ∈ Q, ∃ f b, p = .tuple #[f, b] ∧ den f y := by
  obtain ⟨u, ⟨hu, su⟩, run⟩ := foldl_rel_atB (m := n + 1) "Elixir.Module.Types.Descr" "-tuple_bdd_fetch_lines/3-fun-0-" #[]
    (fun pre a => F (j + pre.length) a ∧ ∀ y, den a y ↔ den acc y ∨ ∃ p ∈ pre, ∃ f b, p = .tuple #[f, b] ∧ den f y) Q
    (fun pre x a ⟨rst, ex⟩ ⟨ha, sa⟩ => by
      have mx : x ∈ Q := by rw [← ex]; simp
      have len : pre.length + 1 + rst.length = Q.length := by rw [← ex]; simp; omega
      obtain ⟨f, b, rfl, hf⟩ := hQ _ mx
      obtain ⟨c, hc, rc, sc⟩ := (ops (j + pre.length) (by omega)).opt_union
        (lvl_le mono (Nat.le_add_right _ _) hf) ha hn
      refine ⟨c, ⟨by simpa [Nat.add_assoc] using hc, fun y => ?_⟩, ?_⟩
      · rw [sc, sa]
        constructor
        · rintro (h | h | ⟨p, mp, h⟩)
          · exact Or.inr ⟨_, by simp, f, b, rfl, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨p, by simp [mp], h⟩
        · rintro (h | ⟨p, mp, f', b', e, h⟩)
          · exact Or.inr (Or.inl h)
          simp only [List.mem_append, List.mem_singleton] at mp
          rcases mp with mp | rfl
          · exact Or.inr (Or.inr ⟨p, mp, f', b', e, h⟩)
          · simp only [Term.tuple.injEq] at e
            obtain ⟨rfl, rfl, -⟩ := e
            exact Or.inl h
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-tuple_bdd_fetch_lines/3-fun-0-/2».pure]
        simpa [Elixir.Module.Types.Descr.«-tuple_bdd_fetch_lines/3-fun-0-/2», Elixir.Module.Types.Descr.«opt_union/2»] using rc)
    acc ⟨by simpa using hacc, fun y => by simp⟩
  exact ⟨u, hu, run, su⟩

theorem proj_valueL {n : Nat} (hn : K + 1 ≤ n) (P : List Term) (hP : ∀ p ∈ P, PairOk B p)
    (hPM : P.length + 2 ^ P.length ≤ M)
    {value rest : Term} (hv : F 0 value) (hr : TField B rest) (nr : ∃ w, denTF B den rest w = Bool.true) :
    ∃ (s : Bool) (value' : Term), Elixir.Module.Types.Descr.«tuple_pair_projection_keeps_full_fst?/2» (D (n + 2)) (Term.list P) rest =
        .ok (boolAtom s) ∧ (s = Bool.true → value' = value) ∧
      (s = Bool.false → ∃ Q, Elixir.Module.Types.Descr.«tuple_project_negative_pairs/3» (D (n + 2)) (Term.list P) value rest =
        .ok (Term.list Q) ∧ Erlang.lists.«foldl/3» (D (n + 2))
          (.function false "Elixir.Module.Types.Descr" "-tuple_bdd_fetch_lines/3-fun-0-" 2 #[]) (.map []) (Term.list Q) =
            .ok value' ∧ (∀ p ∈ Q, ∃ f b, p = .tuple #[f, b] ∧ F P.length f) ∧ Q.length ≤ 2 ^ P.length ∧
          ∀ y, den value' y ↔ ∃ p ∈ Q, ∃ f b, p = .tuple #[f, b] ∧ den f y) ∧ F (P.length + 2 ^ P.length) value' ∧
      ∀ y, den value' y ↔ ∃ w, den value y ∧ denTF B den rest w = Bool.true ∧ ∀ p ∈ P, ¬PairIn B den p y w := by
  have p2 := Nat.two_pow_pos P.length
  obtain ⟨s, rs, ss⟩ := keeps_fullO (den := den) ob tz (m := n + 2) (by omega) P hP hr
  cases s
  · obtain ⟨Q, rQ, qQ, sQ, -, lQ⟩ := project_pairsL ob tz mono inB ops emp resp hn P hP (by omega) hv hr nr
    obtain ⟨u, hu, ru, su⟩ := union_fields_fromL ob tz mono inB ops emp resp (n := n + 1) (by omega) Q P.length
      (fun p mp => by
        obtain ⟨f, b, e, hf, -⟩ := qQ p mp
        exact ⟨f, b, e, hf⟩) (lvl_le mono (Nat.zero_le _) (inB ob.none)) (by omega)
    have su : ∀ y, den u y ↔ ∃ p ∈ Q, ∃ f b, p = .tuple #[f, b] ∧ den f y := fun y => by
      rw [su]; simp [ob.den_none y]
    refine ⟨Bool.false, u, rs, by simp, fun _ => ⟨Q, rQ, ru, fun p mp => by
      obtain ⟨f, b, e, hf, -⟩ := qQ p mp
      exact ⟨f, b, e, hf⟩, lQ, su⟩, lvl_le mono (by omega) hu, fun y => ?_⟩
    rw [su]
    constructor
    · rintro ⟨p, mp, f, b, rfl, hy⟩
      obtain ⟨f', b', e, -, -, w, hw⟩ := qQ _ mp
      simp only [Term.tuple.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      exact ⟨w, (sQ y w).mp ⟨_, mp, pairIn_iff.mpr ⟨hy, hw⟩⟩⟩
    · rintro ⟨w, h⟩
      obtain ⟨p, mp, hp⟩ := (sQ y w).mpr h
      obtain ⟨f, b, rfl, hy, -⟩ := hp
      exact ⟨_, mp, f, b, rfl, hy⟩
  · obtain ⟨w₀, hw₀, out⟩ := ss.mp rfl
    refine ⟨Bool.true, value, rs, fun _ => rfl, by simp, lvl_le mono (Nat.zero_le _) hv, fun y => ⟨fun hy => ⟨w₀, hy, hw₀, fun p mp hp => ?_⟩,
      fun ⟨_, hy, _⟩ => hy⟩⟩
    obtain ⟨f, nb, rfl, -, hnb⟩ := hp
    rw [out _ mp f nb rfl] at hnb
    cases hnb


theorem line_posL {m : Nat} (hm : K ≤ m) (i : Nat) {tag : String} {l : List Term}
    (g : tag = "open" ∨ tag = "closed") (hl : ∀ e ∈ l, B e) (ne : ∃ v, InT den (tag == "closed") l v)
    (lines : List Term) {j : Nat} (hj : j < M) {ea : Term} (hea : F j ea) (fl : Bool)
    (nh : ¬(ea = .atom "term" ∧ fl = Bool.true)) :
    ∃ ea' fl', Elixir.Module.Types.Descr.«tuple_bdd_fetch_lines/3» (D m)
        (Term.list (.tuple #[.atom tag, Term.list l, Term.list []] :: lines)) (.integer i) (.tuple #[ea, boolAtom fl]) =
      Elixir.Module.Types.Descr.«tuple_bdd_fetch_lines/3» (D m) (Term.list lines) (.integer i)
        (.tuple #[ea', boolAtom fl']) ∧ F (j + 1) ea' ∧ (∀ y, den ea y → den ea' y) ∧
      (∀ y, LongIn den (.tuple #[.atom tag, Term.list l, Term.list []]) i y → den ea' y) ∧
      (fl = Bool.true → fl' = Bool.true) ∧
      (fl' = Bool.true → fl = Bool.true ∨ ShortIn den (.tuple #[.atom tag, Term.list l, Term.list []]) i) ∧
      (fl' = Bool.false → fl = Bool.false ∧ ∀ y, den ea' y →
        den ea y ∨ LongIn den (.tuple #[.atom tag, Term.list l, Term.list []]) i y) ∧
      (∀ y, den ea' y → den ea y ∨ LongIn den (.tuple #[.atom tag, Term.list l, Term.list []]) i y) := by
  obtain ⟨v₀, hv₀⟩ := ne
  have inl : ∀ v, InLine den (.tuple #[.atom tag, Term.list l, Term.list []]) v ↔ InT den (tag == "closed") l v :=
    fun v => by rw [inLine_iff]; simp
  have hfe := fetch_element tag g l i
  by_cases short : i < l.length
  · obtain ⟨l₁, x, l₂, rfl, len₁⟩ : ∃ l₁ x l₂, l = l₁ ++ x :: l₂ ∧ List.length l₁ = i := by
      refine ⟨l.take i, l[i]'short, l.drop (i + 1), ?_, by simp; omega⟩
      simp
    have hx : F j x := lvl_le mono (Nat.zero_le _) (inB (hl x (by simp)))
    obtain ⟨u, hu, ru, su⟩ := (ops j hj).opt_union hx hea hm
    have long : ∀ y, LongIn den (.tuple #[.atom tag, Term.list (l₁ ++ x :: l₂), Term.list []]) i y ↔ den x y := by
      intro y
      constructor
      · rintro ⟨v₁, v₂, len, hv⟩
        exact ((InT.split l₁ x l₂ v₁ y v₂ (by omega)).mp ((inl _).mp hv)).1
      · intro hy
        obtain ⟨w₁, y₀, w₂, rfl, h₁, -, h₂⟩ := (InT.mid l₁ x l₂).mp hv₀
        have lw := h₁.closed_length
        have rest := ((InT.split l₁ x l₂ w₁ y₀ w₂ (by omega)).mp hv₀).2
        exact ⟨w₁, w₂, by omega, (inl _).mpr ((InT.split l₁ x l₂ w₁ y w₂ (by omega)).mpr ⟨hy, rest⟩)⟩
    have e : (l₁ ++ x :: l₂)[i]'(by simp; omega) = x := by subst len₁; simp
    refine ⟨u, Bool.false || fl, fetch_step_pos (D m) tag _ lines i ea fl nh (descr := x) (o := Bool.false) (by rw [hfe, dite_eq_left short, e]; rfl)
      (by simpa [Elixir.Module.Types.Descr.«opt_union/2»] using ru), hu, fun y h => (su y).mpr (Or.inr h),
      fun y h => (su y).mpr (Or.inl ((long y).mp h)), fun h => by simp [h], fun h => Or.inl (by simpa using h),
      fun h => ⟨by simpa using h,
        fun y hy => ((su y).mp hy).elim (fun h => Or.inr ((long y).mpr h)) Or.inl⟩,
      fun y hy => ((su y).mp hy).elim (fun h => Or.inr ((long y).mpr h)) Or.inl⟩
  · rcases g with rfl | rfl
    · obtain ⟨u, hu, ru, su⟩ := (ops j hj).opt_union (lvl_le mono (Nat.zero_le _) (inB ob.term)) hea hm
      refine ⟨u, Bool.true || fl, fetch_step_pos (D m) "open" _ lines i ea fl nh (descr := .atom "term") (o := Bool.true) (by rw [hfe]; simp [short])
        (by simpa [Elixir.Module.Types.Descr.«opt_union/2»] using ru), hu, fun y h => (su y).mpr (Or.inr h),
        fun y _ => (su y).mpr (Or.inl (ob.den_term y)), fun _ => by simp, fun _ => Or.inr ⟨v₀.take l.length, (inl _).mpr ?_, ?_⟩,
        fun h => by simp at h, fun y hy => ((su y).mp hy).elim (fun _ => Or.inr ?_) Or.inl⟩
      · exact InT.open_take (by simpa using hv₀)
      · simp; omega
      · -- An open literal shorter than the index holds tuples with any value there.
        have h₀ : InT den Bool.false l v₀ := by simpa using hv₀
        have lv := InT.open_length h₀
        let p := v₀.take l.length
        have hp : InT den Bool.false l p := InT.open_take h₀
        have lp : p.length = l.length := by simp [p]; omega
        let pad := List.replicate (i - l.length) (Classical.choice ob.inhabited)
        refine ⟨p ++ pad, [], by simp [pad, lp]; omega, (inl _).mpr ?_⟩
        simpa using InT.open_ext (pad ++ [y]) hp
    · obtain ⟨u, hu, ru, su⟩ := (ops j hj).opt_union (lvl_le mono (Nat.zero_le _) (inB ob.none)) hea hm
      have nolong : ∀ y, ¬LongIn den (.tuple #[.atom "closed", Term.list l, Term.list []]) i y := by
        rintro y ⟨v₁, v₂, len, hv⟩
        exact InT.split_closed (l := l) (v₁ := v₁) (by omega) (by simpa using (inl _).mp hv)
      refine ⟨u, Bool.true || fl, fetch_step_pos (D m) "closed" _ lines i ea fl nh (descr := .map []) (o := Bool.true) (by rw [hfe]; simp [short])
        (by simpa [Elixir.Module.Types.Descr.«opt_union/2»] using ru), hu, fun y h => (su y).mpr (Or.inr h),
        fun y h => absurd h (nolong y), fun _ => by simp, fun _ => Or.inr ⟨v₀, (inl _).mpr hv₀, ?_⟩, fun h => by simp at h,
        fun y hy => ((su y).mp hy).elim (fun h => absurd h (ob.den_none y)) Or.inl⟩
      have := (by simpa using hv₀ : InT den Bool.true l v₀).closed_length
      omega


theorem line_negsL {n : Nat} (hn : K + 1 ≤ n) (i : Nat) {tag : String} {l negs : List Term}
    (g : tag = "open" ∨ tag = "closed") (hl : ∀ e ∈ l, B e) (lits : ∀ t ∈ negs, TupleLit B t) (nn : negs ≠ [])
    (ne : ∃ v, InLine den (.tuple #[.atom tag, Term.list l, Term.list negs]) v)
    (lines : List Term) {j : Nat} (hj : j + (negs.length + 2 ^ negs.length + 1) ≤ M) {ea : Term} (hea : F j ea)
    (fl : Bool) (nh : ¬(ea = .atom "term" ∧ fl = Bool.true)) :
    ∃ ea', Elixir.Module.Types.Descr.«tuple_bdd_fetch_lines/3» (D (n + 2))
        (Term.list (.tuple #[.atom tag, Term.list l, Term.list negs] :: lines)) (.integer i) (.tuple #[ea, boolAtom fl]) =
      Elixir.Module.Types.Descr.«tuple_bdd_fetch_lines/3» (D (n + 2)) (Term.list lines) (.integer i)
        (.tuple #[ea', boolAtom fl]) ∧ F (j + (negs.length + 2 ^ negs.length + 1)) ea' ∧ (∀ y, den ea y → den ea' y) ∧
      (∀ y, LongIn den (.tuple #[.atom tag, Term.list l, Term.list negs]) i y → den ea' y) ∧
      (∀ y, den ea' y → den ea y ∨ LongIn den (.tuple #[.atom tag, Term.list l, Term.list negs]) i y) := by
  obtain ⟨v₀, hv₀⟩ := ne
  obtain ⟨hv₀, -⟩ := inLine_iff.mp hv₀
  obtain ⟨res, ht, ⟨rfl, none⟩ | ⟨⟨value, rest, rfl, hval, hr⟩, nr, lenR, sem⟩⟩ := take_pairO ob g hl i
  · refine ⟨ea, fetch_step_negs (D (n + 2)) tag l negs lines i ea fl nh nn ht (Or.inl ⟨rfl, rfl⟩),
      lvl_le mono (Nat.le_add_right _ _) hea, fun y h => h,
      fun y ⟨v₁, v₂, len, hv⟩ => absurd (inLine_iff.mp hv).1 (none v₁ y v₂ len), fun y h => Or.inl h⟩
  obtain ⟨P, rP, hP, sP, lP⟩ := split_pairsO (den := den) ob negs lits i (m := n + 2)
  have pw : 2 ^ P.length ≤ 2 ^ negs.length := Nat.pow_le_pow_right (by omega) lP
  have p2 := Nat.two_pow_pos P.length
  have p2' := Nat.two_pow_pos negs.length
  -- The pair holds a tuple long enough, so its remaining tuples are not empty.
  obtain ⟨v, hv, long⟩ : ∃ v, InT den (tag == "closed") l v ∧ i < List.length v := by
    rcases g with rfl | rfl
    · obtain ⟨y₀⟩ := ob.inhabited
      exact ⟨v₀ ++ List.replicate (i + 1) y₀, InT.open_append _ (by simpa using hv₀), by simp; omega⟩
    · by_cases short : l.length ≤ i
      · have := take_closed_short l i short
        rw [this] at ht; cases ht
      · have := (by simpa using hv₀ : InT den Bool.true l v₀).closed_length
        exact ⟨v₀, hv₀, by omega⟩
  have split : v = v.take i ++ v[i] :: v.drop (i + 1) := by simp
  have restNe : ∃ w, denTF B den rest w = Bool.true := by
    rw [split] at hv
    have := (sem (v.take i) v[i] (v.drop (i + 1)) (by simp; omega)).mp hv
    exact ⟨_, (pairIn_iff.mp this).2⟩
  obtain ⟨s, value', rk, hs₁, hs₂, hv', sv'⟩ := proj_valueL ob tz mono inB ops emp resp hn P hP (by omega)
    (inB hval) hr restNe
  have longIff : ∀ y, LongIn den (.tuple #[.atom tag, Term.list l, Term.list negs]) i y ↔ den value' y := by
    intro y
    rw [sv']
    constructor
    · rintro ⟨v₁, v₂, len, hvl⟩
      obtain ⟨hin, hneg⟩ := inLine_iff.mp hvl
      obtain ⟨hy, hw⟩ := pairIn_iff.mp ((sem v₁ y v₂ len).mp hin)
      exact ⟨v₁ ++ v₂, hy, hw, fun p mp hp => (sP v₁ y v₂ len).mpr ⟨p, mp, hp⟩ |>.elim fun N ⟨mN, hN⟩ => hneg N mN hN⟩
    · rintro ⟨w, hy, hw, hno⟩
      have lw := lenR y w (pairIn_iff.mpr ⟨hy, hw⟩)
      have ew : w = w.take i ++ w.drop i := by simp
      refine ⟨w.take i, w.drop i, by simp; omega, inLine_iff.mpr ⟨?_, fun N mN hN => ?_⟩⟩
      · rw [sem _ y _ (by simp; omega), ← ew]
        exact pairIn_iff.mpr ⟨hy, hw⟩
      · obtain ⟨p, mp, hp⟩ := (sP _ y _ (by simp; omega)).mp ⟨N, mN, hN⟩
        rw [← ew] at hp
        exact hno p mp hp
  -- The full union of the pair's element.
  obtain ⟨u, hu, ru, su⟩ := (ops j (by omega)).opt_union (lvl_le mono (Nat.zero_le _) (inB hval)) hea
    (show K ≤ n + 2 by omega)
  have ru' : Elixir.Module.Types.Descr.«opt_union/2» (D (n + 2)) value ea = .ok u := by
    simpa [Elixir.Module.Types.Descr.«opt_union/2»] using ru
  have valueSub : ∀ y, den value' y → den value y := fun y h => by
    obtain ⟨w, hy, -⟩ := (sv' y).mp h; exact hy
  by_cases equ : Term.equal (Term.fuel u ea) u ea = Bool.true
  · have run := fetch_step_negs (D (n + 2)) tag l negs lines i ea fl nh nn ht
      (Or.inr ⟨value, rest, u, rfl, ru', Or.inl ⟨equ, rfl⟩⟩)
    have cmp : Term.compare (Term.fuel ea u) ea u = .eq :=
      Lynx.Term.compare_eq_symm ((Term.equal_iff _ _ _).mp equ)
    refine ⟨ea, run, lvl_le mono (by omega) hea, fun y h => h, fun y h => ?_, fun y h => Or.inl h⟩
    exact resp hea hu cmp ((su y).mpr (Or.inl (valueSub y ((longIff y).mp h))))
  have neq : Term.equal (Term.fuel u ea) u ea = Bool.false := by simpa using equ
  cases s
  · obtain ⟨Q, rQ, rf, hQ, lQ, sQ⟩ := hs₂ rfl
    obtain ⟨descr, hd, rd, sd⟩ := union_fields_fromL ob tz mono inB ops emp resp (n := n + 1) (by omega) Q
      (j + P.length) (fun p mp => let ⟨f, b, e, hf⟩ := hQ p mp; ⟨f, b, e, lvl_le mono (by omega) hf⟩)
      (lvl_le mono (by omega) hea) (by omega)
    have run := fetch_step_negs (D (n + 2)) tag l negs lines i ea fl nh nn ht
      (Or.inr ⟨value, rest, u, rfl, ru', Or.inr ⟨neq, P, Bool.false, rP, rk, Or.inr ⟨rfl, Q, descr, rQ, rd, rfl⟩⟩⟩)
    refine ⟨descr, run, lvl_le mono (by omega) hd, fun y h => (sd y).mpr (Or.inl h), fun y h => (sd y).mpr (Or.inr ((sQ y).mp
      ((longIff y).mp h))), fun y h => ((sd y).mp h).elim Or.inl fun hq => Or.inr ((longIff y).mpr ((sQ y).mpr hq))⟩
  · have ev := hs₁ rfl
    subst ev
    have run := fetch_step_negs (D (n + 2)) tag l negs lines i ea fl nh nn ht
      (Or.inr ⟨value', rest, u, rfl, ru', Or.inr ⟨neq, P, Bool.true, rP, rk, Or.inl ⟨rfl, rfl⟩⟩⟩)
    exact ⟨u, run, lvl_le mono (by omega) hu, fun y h => (su y).mpr (Or.inr h), fun y h => (su y).mpr (Or.inl ((longIff y).mp h)),
      fun y h => ((su y).mp h).elim (fun h => Or.inr ((longIff y).mpr h)) Or.inl⟩


theorem fetch_lines_semL {n : Nat} (hn : K + 1 ≤ n) (i : Nat) :
    ∀ (lines : List Term), (∀ L ∈ lines, TLine B L ∧ ∃ v, InLine den L v) → ∀ (ea : Term) (fl : Bool) (j : Nat),
      F j ea → j + fcost lines ≤ M →
      ∃ e o, Elixir.Module.Types.Descr.«tuple_bdd_fetch_lines/3» (D (n + 2)) (Term.list lines) (.integer i)
          (.tuple #[ea, boolAtom fl]) = .ok (.tuple #[e, boolAtom o]) ∧ F (j + fcost lines) e ∧ (∀ y, den ea y → den e y) ∧
        (∀ L ∈ lines, ∀ y, LongIn den L i y → den e y) ∧ (fl = Bool.true → o = Bool.true) ∧
        (o = Bool.true → fl = Bool.true ∨ ∃ L ∈ lines, ShortIn den L i) ∧
        (∀ y, den e y → den ea y ∨ ∃ L ∈ lines, LongIn den L i y)
  | lines, hlines, ea, fl, j, hea, hM => by
    by_cases halt : ea = .atom "term" ∧ fl = Bool.true
    · obtain ⟨rfl, rfl⟩ := halt
      exact ⟨_, Bool.true, fetch_halt _ _ _, lvl_le mono (Nat.zero_le _) (inB ob.term), fun y _ => ob.den_term y,
        fun _ _ y _ => ob.den_term y,
        fun _ => rfl, fun _ => Or.inl rfl, fun y h => Or.inl h⟩
    cases lines with
    | nil =>
      exact ⟨ea, fl, fetch_nil _ _ _, by simpa [fcost] using hea, fun y h => h, by simp, id, fun h => Or.inl h, fun y h => Or.inl h⟩
    | cons L rest =>
      obtain ⟨⟨tag, l, negs, rfl, g, hl, lits⟩, ne⟩ := hlines _ List.mem_cons_self
      have hrest := fun L' (m : L' ∈ rest) => hlines L' (List.mem_cons_of_mem _ m)
      by_cases nn : negs = []
      · subst nn
        obtain ⟨v, hv⟩ := ne
        have cst : fcost (.tuple #[.atom tag, Term.list l, Term.list []] :: rest) = 2 + fcost rest := by
          rw [fcost_cons, lineCost_eq]; simp
        obtain ⟨ea', fl', run, hea', sub, long, mono₁, short, -, back⟩ := line_posL ob tz mono inB ops emp resp
          (m := n + 2) (by omega) i g hl ⟨v, (inLine_iff.mp hv).1⟩ rest (j := j) (by omega) hea fl halt
        obtain ⟨e, o, run', he, sub', long', mono', short', back'⟩ := fetch_lines_semL hn i rest hrest ea' fl' (j + 1)
          hea' (by omega)
        refine ⟨e, o, run.trans run', by rw [cst]; exact lvl_le mono (by omega) he, fun y h => sub' y (sub y h),
          fun L' mL' y h => ?_, fun h => mono' (mono₁ h),
          fun h => ?_, fun y hy => ?_⟩
        · rcases List.mem_cons.mp mL' with rfl | mL'
          · exact sub' y (long y h)
          · exact long' L' mL' y h
        · rcases short' h with h | ⟨L', mL', h⟩
          · rcases short h with h | h
            · exact Or.inl h
            · exact Or.inr ⟨_, List.mem_cons_self, h⟩
          · exact Or.inr ⟨L', List.mem_cons_of_mem _ mL', h⟩
        · rcases back' y hy with h' | ⟨L', mL', h'⟩
          · rcases back y h' with h'' | h''
            · exact Or.inl h''
            · exact Or.inr ⟨_, List.mem_cons_self, h''⟩
          · exact Or.inr ⟨L', List.mem_cons_of_mem _ mL', h'⟩
      · have cst : fcost (.tuple #[.atom tag, Term.list l, Term.list negs] :: rest) =
            negs.length + 2 ^ negs.length + 1 + fcost rest := by rw [fcost_cons, lineCost_eq]
        have p2 := Nat.two_pow_pos negs.length
        obtain ⟨ea', run, hea', sub, long, back⟩ := line_negsL ob tz mono inB ops emp resp hn i g hl lits nn ne rest
          (j := j) (by omega) hea fl halt
        obtain ⟨e, o, run', he, sub', long', mono', short', back'⟩ := fetch_lines_semL hn i rest hrest ea' fl _
          hea' (by omega)
        refine ⟨e, o, run.trans run', by rw [cst]; exact lvl_le mono (by omega) he, fun y h => sub' y (sub y h), fun L' mL' y h => ?_, mono', fun h => ?_,
          fun y hy => ?_⟩
        · rcases List.mem_cons.mp mL' with rfl | mL'
          · exact sub' y (long y h)
          · exact long' L' mL' y h
        · rcases short' h with h | ⟨L', mL', h⟩
          · exact Or.inl h
          · exact Or.inr ⟨L', List.mem_cons_of_mem _ mL', h⟩
        · rcases back' y hy with h' | ⟨L', mL', h'⟩
          · rcases back y h' with h'' | h''
            · exact Or.inl h''
            · exact Or.inr ⟨_, List.mem_cons_self, h''⟩
          · exact Or.inr ⟨L', List.mem_cons_of_mem _ mL', h'⟩



theorem bdd_fetchL {n : Nat} (hn : K + 1 ≤ n) {r : Term} (wr : Bdd (TLit B) r) (i : Nat)
    (hM : ∀ lines, (∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_with_negations/1» (D m) r =
      .ok (Term.list lines)) → fcost lines ≤ M) :
    ∃ e o, Elixir.Module.Types.Descr.«tuple_bdd_fetch_static/2» (D (n + 2)) r (.integer i) =
        .ok (.tuple #[e, boolAtom o]) ∧ F M e ∧
      (∀ v₁ y v₂, List.length v₁ = i → denTF B den r (v₁ ++ y :: v₂) = Bool.true → den e y) ∧
      (o = Bool.true ↔ ∃ v, denTF B den r v = Bool.true ∧ List.length v ≤ i) ∧
      (∀ y, den e y → ∃ v₁ v₂, List.length v₁ = i ∧ denTF B den r (v₁ ++ y :: v₂) = Bool.true) := by
  obtain ⟨lines, rl, tl', sl⟩ := dnf_negU (den := den) ob.opsU ob.dopsU ob.msemZ rfl wr
  have cM := hM lines rl
  replace rl := rl (n + 2) (by omega)
  have inR : ∀ v, denTF B den r v = Bool.true ↔ ∃ L ∈ lines, InLine den L v := fun v => by rw [denTF_bdd wr]; exact sl v
  obtain ⟨e, o, rf, he, -, long, -, short, back⟩ := fetch_lines_semL ob tz mono inB ops emp resp hn i lines tl' (.map [])
    Bool.false 0 (inB ob.none) (by omega)
  obtain ⟨sz, rs, ss⟩ := size_at_leastO ob tz (m := n + 2) (by omega) (Or.inr wr) (i + 1) (by omega)
  have shortIff : (∃ v, denTF B den r v = Bool.true ∧ List.length v ≤ i) ↔ sz = Bool.false := by
    rw [← Bool.not_eq_true, ss]
    constructor
    · rintro ⟨v, hv, len⟩ h; have := h v hv; omega
    · intro h
      obtain ⟨v, hv⟩ := Classical.not_forall.mp h
      obtain ⟨hv, len⟩ := Classical.not_imp.mp hv
      exact ⟨v, hv, by omega⟩
  refine ⟨e, o || !sz, ?_, lvl_le mono (by omega) he, fun v₁ y v₂ len hv => ?_, ?_, fun y hy => ?_⟩
  · unfold Elixir.Module.Types.Descr.«tuple_bdd_fetch_static/2»
    have rs' : Elixir.Module.Types.Descr.«tuple_of_size_at_least_static?/2» (D (n + 2)) (.map [(.atom "tuple", r)])
        (.integer ((i : Int) + 1)) = .ok (boolAtom sz) := by simpa using rs
    simp only [rl, rf, Lynx.Except.ok_bind, plus_one, boolAtom_false] at rf ⊢
    cases o <;> cases sz <;> simp [rs', Lynx.Except.orElse, Erlang.erlang.«not/1», boolAtom]
  · obtain ⟨L, mL, hL⟩ := (inR _).mp hv
    exact long L mL y ⟨v₁, v₂, len, hL⟩
  · rw [shortIff]
    cases o <;> cases sz <;> simp
    obtain h | ⟨L, mL, v, hv, len⟩ := short rfl
    · cases h
    · have := (shortIff.mp ⟨v, (inR v).mpr ⟨L, mL, hv⟩, len⟩); cases this
  · rcases back y hy with h' | ⟨L, mL, v₁, v₂, len, hL⟩
    · exact absurd h' (ob.den_none y)
    · exact ⟨v₁, v₂, len, (inR _).mpr ⟨L, mL, hL⟩⟩


theorem static_fetchL {n : Nat} (hn : K + 1 ≤ n) {X : List (Term × Term)} {b : Term}
    (hb : mapLookup X (.atom "tuple") = some b) (fb : TField B b) (ne : ∃ v, denTF B den b v = Bool.true) (i : Nat)
    (hM : Bdd (TLit B) b → ∀ lines, (∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_with_negations/1» (D m) b =
      .ok (Term.list lines)) → fcost lines ≤ M) :
    ∃ e o, Elixir.Module.Types.Descr.«tuple_fetch_static/2» (D (n + 2)) (.map X) (.integer i) =
        .ok (.tuple #[e, boolAtom o]) ∧ F M e ∧
      (∀ v₁ y v₂, List.length v₁ = i → denTF B den b (v₁ ++ y :: v₂) = Bool.true → den e y) ∧
      (o = Bool.true ↔ ∃ v, denTF B den b v = Bool.true ∧ List.length v ≤ i) ∧
      (∀ y, den e y → ∃ v₁ v₂, List.length v₁ = i ∧ denTF B den b (v₁ ++ y :: v₂) = Bool.true) := by
  by_cases three : ∃ k x y, b = .tuple #[k, x, y]
  · obtain ⟨k₀, x₀, y₀, e₀⟩ := three
    obtain ⟨k, tag, l, rfl, g, hl⟩ := tfield_three fb e₀
    have sem : ∀ v, denTF B den (.tuple #[.integer k, .atom tag, Term.list l]) v = Bool.true ↔
        InT den (tag == "closed") l v := fun v => by rw [denTF_leaf ob g hl, vT_lit ob g hl]
    obtain ⟨v₀, hv₀⟩ := ne
    obtain ⟨e, o, run, he, s₁, s₂, s₃⟩ := leaf_fetchO ob g hl ⟨v₀, (sem v₀).mp hv₀⟩ i
    -- The literal holds tuples, so none of its elements is empty.
    obtain ⟨c, check, -, empty⟩ := elements_exact ob.opsU ob.msemZ rfl l hl
    have c_false : c = Bool.false := by
      cases c
      · rfl
      · obtain ⟨x, mx, hx⟩ := empty rfl
        obtain ⟨y, hy⟩ := inT_nonempty ((sem v₀).mp hv₀) x mx
        exact absurd hy (hx y)
    subst c_false
    refine ⟨e, o, ?_, lvl_le mono (Nat.zero_le _) (inB he), fun v₁ y v₂ len h => s₁ v₁ y v₂ len ((sem _).mp h), ?_, fun y hy => ?_⟩
    · unfold Elixir.Module.Types.Descr.«tuple_fetch_static/2»
      simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«tuple_fetch_leaf/3», check (n + 2) (by omega), boolAtom, run]
    · rw [s₂]; simp only [sem]
    · obtain ⟨v₁, v₂, len, h⟩ := s₃ y hy
      exact ⟨v₁, v₂, len, (sem _).mpr h⟩
  · have wb : Bdd (TLit B) b := by
      rcases fb with ⟨k, rfl⟩ | wb
      · exact absurd ⟨_, _, _, rfl⟩ three
      · exact wb
    obtain ⟨e, o, run, he, s₁, s₂, s₃⟩ := bdd_fetchL ob tz mono inB ops emp resp hn wb i (hM wb)
    refine ⟨e, o, ?_, he, s₁, s₂, s₃⟩
    unfold Elixir.Module.Types.Descr.«tuple_fetch_static/2»
    rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h, lit, c, u, d, rfl⟩
    · simp [getMapKeys_single, hb, run]
    · simp [getMapKeys_single, hb, run]
    · exact absurd ⟨_, _, _, rfl⟩ three
    · simp [getMapKeys_single, hb, run]

end

/-! `tuple_fetch/2` on the static types of a group. -/

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [])
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
include pl sp sp' up tr mapC mono inF sub ops lift

omit sp sp' up tr mapC mono inF sub ops in
/-- The literal elements of the types of a group one depth down hold the same values in the class. -/
theorem lift_down {e : Term} (he : TDA Nd L N n e) (w : GW) : GDen Nd L N (n + 1) e w ↔ TDen Nd Ty e w :=
  lift (tda_mono (Nat.le_succ n) he) w

/-- The element types one depth down, with the semantics of the class, and a common call depth. -/
theorem fetch_base :
    OptBase (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K) ∧
      TupEx (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + 1) ∧
      (∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) (K₀ + K₀ + 3 + Kp + Kl + K) []) ∧
      (∀ {i a}, F i a → ∃ b : Bool, (∀ m, K₀ + K₀ + 3 + Kp + Kl + K ≤ m →
        Elixir.Module.Types.Descr.«empty?/1» (D m) a = .ok (boolAtom b)) ∧ (b = Bool.true ↔ ∀ v, ¬TDen Nd Ty a v)) ∧
      (∀ {i j e e' v}, F i e → F j e' → compare (fuel e e') e e' = .eq → TDen Nd Ty e' v → TDen Nd Ty e v) := by
  refine ⟨(pl.obE.transferD fun e he w => lift_down pl lift he w).mono (by omega), fun fx => ?_,
    fun i hi => ⟨fun ha hb => (let ⟨c, hc, run, sem⟩ := (ops i hi).opt_unionU ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩),
      fun ha hb => (let ⟨c, hc, run, sem⟩ := (ops i hi).opt_interU ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩), fun ha hb => (let ⟨c, hc, run, sem⟩ := (ops i hi).opt_diffU ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩)⟩,
    fun {i a} ha => ⟨_, fun m hm => g_empty1T sp (sub ha) (by omega), by simp only [bp_true]⟩,
    fun he he' c d => gdw_resp sp.gc (sub he) (sub he') c _ d⟩
  obtain ⟨b, run, ex⟩ := tupEx_up sp' mapC up tr (E := TDA Nd L N n) (fun h => sub (inF (tda_mono (Nat.le_succ n) h))) fx
  exact ⟨b, fun m hm => run m (by omega), ex⟩

/-- `tuple_fetch/2` on a static map type of a group: `:badtuple` on types not only of tuples, `:badindex` on types
holding a tuple too short, and otherwise the values at the index of its tuples, in the top level of the fold, once the
levels cover the lines of the tuple field. -/
theorem g_fetch {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) (i : Nat)
    (hM : ∀ b, mapLookup X (.atom "tuple") = some b → Bdd (TLit (TDA Nd L N n)) b → ∀ lines,
      (∀ m, K₀ + K₀ + 3 + Kp + Kl + K + 2 ≤ m →
      Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_with_negations/1» (D m) b = .ok (Term.list lines)) →
      fcost lines ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + 4 ≤ m) :
    ∃ res, Elixir.Module.Types.Descr.«tuple_fetch/2» (D m) (.map X) (.integer i) = .ok res ∧
      ((res = .atom "badtuple" ∧ ¬TOnlyG Nd L N (n + 1) X) ∨
        (res = .atom "badindex" ∧ TOnlyG Nd L N (n + 1) X ∧
          ∃ u, GDen Nd L N (n + 1) (.map X) (gwTup u) ∧ u.length ≤ i) ∨
        ∃ e, res = .tuple #[.atom "false", e] ∧ F M e ∧ TOnlyG Nd L N (n + 1) X ∧
          (∀ u, GDen Nd L N (n + 1) (.map X) (gwTup u) → i < u.length) ∧
          (∀ v₁ y v₂, v₁.length = i → GDen Nd L N (n + 1) (.map X) (gwTup (v₁ ++ y :: v₂)) → TDen Nd Ty e y) ∧
          (∀ y, TDen Nd Ty e y → ∃ v₁ v₂, v₁.length = i ∧ GDen Nd L N (n + 1) (.map X) (gwTup (v₁ ++ y :: v₂)))) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have pk := pl.pk
  have sX : DescrT Nd L N n X := tda_succ_fields pk.gc.shape hX
  obtain ⟨ob, tz, ops', emp, resp⟩ := fetch_base pl sp sp' up tr mapC mono inF sub ops lift
  rw [Elixir.Module.Types.Descr.«tuple_fetch/2».eq_def]
  simp only [Erlang.maps.«take/2», sD, lt_zero_false]
  cases hb : mapLookup X (.atom "tuple") with
  | none =>
    refine ⟨.atom "badtuple", ?_, Or.inl ⟨rfl, fun ⟨_, u, hu⟩ => gden_tup_none pl hb u hu⟩⟩
    simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Lynx.Except.andAlso,
      Lynx.Term.isMember]
  | some b =>
    have fb : TField (TDA Nd L N n) b := fieldC_tuple (sX.fields "tuple" b hb)
    have tt : ∀ u, GDen Nd L N (n + 1) (.map X) (gwTup u) ↔ denTF (TDA Nd L N n) (TDen Nd Ty) b u = Bool.true :=
      fun u => by rw [gden_tup pk hb fb u, denTF_congrE (fun e he w => lift_down pl lift he w)]
    obtain ⟨c, rc, sc⟩ := g_only_run pl hX hb (m := k + 2) (by omega)
    have key : Elixir.Module.Types.Descr.«descr_key?/2» (.map X) (.atom "tuple") = .ok (.atom "true") := by
      simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Term.true]
    by_cases ok : TOnlyG Nd L N (n + 1) X
    · have c_true : c = Bool.true := sc.mpr ok
      subst c_true
      obtain ⟨u₀, hu₀⟩ := ok.2
      obtain ⟨e, o, run, he, s₁, s₂, s₃⟩ := static_fetchL ob tz mono (fun h => inF (tda_mono (Nat.le_succ n) h))
        ops' emp resp (n := k) (by omega) hb fb ⟨u₀, (tt u₀).mp hu₀⟩ i (hM b hb)
      have re₂ := g_empty1T sp (sub he) (m := k + 2) (by omega)
      cases o
      · have long : ∀ u, GDen Nd L N (n + 1) (.map X) (gwTup u) → i < List.length u := fun u hu => by
          by_cases h : List.length u ≤ i
          · exact absurd (s₂.mpr ⟨u, (tt u).mp hu, h⟩) (by simp)
          · omega
        by_cases emptyE : ∀ w, ¬TDen Nd Ty e w
        · exfalso
          have lw := long u₀ hu₀
          have split : u₀ = u₀.take i ++ u₀[i] :: u₀.drop (i + 1) := by simp
          have hw' := (tt u₀).mp hu₀
          rw [split] at hw'
          exact emptyE _ (s₁ _ _ _ (by simp; omega) hw')
        · rw [bp_false.mpr emptyE] at re₂
          refine ⟨_, ?_, Or.inr (Or.inr ⟨e, rfl, he, ok, long, fun v₁ y v₂ len h => s₁ v₁ y v₂ len ((tt _).mp h),
            fun y hy => ?_⟩)⟩
          · simp [key, rc, run, re₂, Lynx.Except.andAlso, Lynx.Term.isMember, Lynx.Except.orElse, boolAtom]
          · obtain ⟨v₁, v₂, len, h⟩ := s₃ y hy
            exact ⟨v₁, v₂, len, (tt _).mpr h⟩
      · refine ⟨.atom "badindex", ?_, Or.inr (Or.inl ⟨rfl, ok, ?_⟩)⟩
        · simp [key, rc, run, Lynx.Except.andAlso, Lynx.Term.isMember, Lynx.Except.orElse, boolAtom]
        · obtain ⟨u, hu, len⟩ := s₂.mp rfl
          exact ⟨u, (tt u).mpr hu, len⟩
    · have c_false : c = Bool.false := by
        cases c
        · rfl
        · exact absurd (sc.mp rfl) ok
      subst c_false
      refine ⟨.atom "badtuple", ?_, Or.inl ⟨rfl, ok⟩⟩
      simp [key, rc, Lynx.Except.andAlso, Lynx.Term.isMember, boolAtom]

end

/-! The laws of `tuple_fetch/2`, for any recursive node. -/

/-- The lines of the tuple field of a type of a group bound the levels its fetch climbs. -/
theorem fetch_bound {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀) (X : List (Term × Term)) :
    ∃ M, ∀ b, mapLookup X (.atom "tuple") = some b → Bdd (TLit (TDA Nd L N n)) b → ∀ K' lines,
      (∀ m, K' ≤ m → Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_with_negations/1» (D m) b = .ok (Term.list lines)) →
      fcost lines ≤ M := by
  cases hb : mapLookup X (.atom "tuple") with
  | none => exact ⟨0, fun b h => by cases h⟩
  | some b =>
    by_cases wb : Bdd (TLit (TDA Nd L N n)) b
    · obtain ⟨lines₀, r₀, -, -⟩ := dnf_negU (den := GDen Nd L N (n + 1)) pl.obE.opsU pl.obE.dopsU pl.obE.msemZ rfl wb
      refine ⟨fcost lines₀, fun b' h _ K' lines r => ?_⟩
      cases h
      have e := (r₀ (K' + K₀ + K₀ + 5) (by omega)).symm.trans (r (K' + K₀ + K₀ + 5) (by omega))
      rw [list_inj (Except.ok.inj e)]
      exact Nat.le_refl _
    · exact ⟨0, fun b' h wb' => by cases h; exact absurd wb' wb⟩

/-- The tuples of an open literal of top types and a type at an index, as a map over a class. -/
theorem tden_open_at {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat}
    (gc : GClass Fn Nd Ty nodeExp K) {k : Int} {e : Term} (he : Ty e) (i : Nat) (u : List GW) :
    TDen Nd Ty (.map [(.atom "tuple", .tuple #[.integer k, .atom "open",
      Term.list (List.replicate i (.atom "term") ++ [e])])]) (gwTup u) ↔
      ∃ v₁ y v₂, u = v₁ ++ y :: v₂ ∧ List.length v₁ = i ∧ TDen Nd Ty e y := by
  have hl : ∀ x ∈ List.replicate i (.atom "term") ++ [e], Ty x := by
    intro x mx
    rcases List.mem_append.mp mx with mx | mx
    · rw [List.eq_of_mem_replicate mx]; exact gc.ops.term
    · simp at mx; subst mx; exact he
  rw [tden_lit gc (Or.inl rfl) hl u, show ("open" == "closed") = Bool.false from rfl]
  exact inT_open_at (fun y => (tyBase gc).den_term y) e i u

/-- On a static type of tuples of a group, `tuple_fetch/2` gives a type of the values at the index of its tuples, so the
type holds only tuples with such values. -/
theorem g_fetch_sound {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple : Term} (ct : Canonical tuple)
    (h : «arrows_static?/2» tuple (.tuple #[.integer n, node]) = .ok (.atom "true")) (i : Nat) :
    ∃ B, ∀ m, B ≤ m → ∃ res, Elixir.Module.Types.Descr.«tuple_fetch/2» (D m) tuple (.integer i) = .ok res ∧
      (res = .atom "badtuple" ∨ res = .atom "badindex" ∨ ∃ e O, res = .tuple #[.atom "false", e] ∧
        Elixir.Module.Types.Descr.«open_tuple/1» (Term.list (List.replicate i (.atom "term") ++ [e])) = .ok O ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) tuple O = .ok (.atom "true")) := by
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_fold_setup cn rn [tuple]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt n h ct (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL n
  rcases st with rfl | ⟨X, rfl, sD⟩
  · exact ⟨0, fun m _ => ⟨_, fetch_term _ i, Or.inl rfl⟩⟩
  obtain ⟨M, hM⟩ := fetch_bound pl X
  obtain ⟨K, Kp, Kl, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift⟩ := lev (n + 1) M
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + 4, fun m hm => ?_⟩
  obtain ⟨res, run, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨e, rfl, he, only, long, s₁, -⟩⟩ :=
    g_fetch pl sp sp' up tr mapC mono inF sub ops lift tT sD i (fun b hb wb lines r => hM b hb wb _ lines r) hm
  · exact ⟨_, run, Or.inl rfl⟩
  · exact ⟨_, run, Or.inr (Or.inl rfl)⟩
  have hl : ∀ x ∈ List.replicate i (.atom "term") ++ [e], Ty x := by
    intro x mx
    rcases List.mem_append.mp mx with mx | mx
    · rw [List.eq_of_mem_replicate mx]; exact sp.gc.ops.term
    · simp at mx; subst mx; exact sub he
  obtain ⟨k, rot, key⟩ := open_tuple_run (List.replicate i (.atom "term") ++ [e]) fun x mx => staticFA sp.gc (hl x mx)
  have tO := mapC ⟨_, rfl, descrC_leaf (Or.inl rfl) hl key⟩
  refine ⟨_, run, Or.inr (Or.inr ⟨e, _, rfl, rot, ?_⟩)⟩
  have tyX : Ty (.map X) := sub (inF tT)
  have incl : TSub Nd Tp (.map X)
      (.map [(.atom "tuple", .tuple #[.integer k, .atom "open", Term.list (List.replicate i (.atom "term") ++ [e])])]) := by
    intro w hw
    have hX := (lift tT w).mpr ((tr tyX w).mpr hw)
    obtain ⟨u, rfl⟩ := only.1 _ hX
    rw [tden_open_at sp'.gc (up (sub he)) i u]
    have lw := long u hX
    have split : u = u.take i ++ u[i] :: u.drop (i + 1) := by simp
    refine ⟨u.take i, u[i], u.drop (i + 1), split, by simp; omega, (tr (sub he) _).mp (s₁ (u.take i) u[i] (u.drop (i + 1)) (by simp; omega) ?_)⟩
    rw [← split]; exact hX
  rw [sub2_eq, g_sub3T sp' (up tyX) tO (by omega), bp_true.mpr incl]
  rfl

/-- On a static type of tuples of a group, `tuple_fetch/2` gives the least type of the values at the index of its
tuples. -/
theorem g_fetch_least {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple element : Term} (ct : Canonical tuple) (ce : Canonical element)
    (h : «arrows_static?/2» tuple (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (he : «arrows_static?/2» element (.tuple #[.integer n, node]) = .ok (.atom "true")) (i : Nat) :
    ∃ B, ∀ m, B ≤ m → ∃ res, Elixir.Module.Types.Descr.«tuple_fetch/2» (D m) tuple (.integer i) = .ok res ∧
      (res = .atom "badtuple" ∨ res = .atom "badindex" ∨ ∃ e O, res = .tuple #[.atom "false", e] ∧
        Elixir.Module.Types.Descr.«open_tuple/1» (Term.list (List.replicate i (.atom "term") ++ [element])) = .ok O ∧
        (Elixir.Module.Types.Descr.«subtype?/2» (D m) tuple O = .ok (.atom "true") →
          Elixir.Module.Types.Descr.«subtype?/2» (D m) e element = .ok (.atom "true"))) := by
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_fold_setup cn rn [tuple, element]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt (n + 1) h ct (hx _ (by simp))
  have tE := (arrows_static_tda cn mt n he ce (hx _ (by simp))).1
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  rcases st with rfl | ⟨X, rfl, sD⟩
  · exact ⟨0, fun m _ => ⟨_, fetch_term _ i, Or.inl rfl⟩⟩
  obtain ⟨M, hM⟩ := fetch_bound pl X
  obtain ⟨K, Kp, Kl, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift⟩ := lev (n + 1 + 1) M
  have tyE : Ty element := sub (inF (tda_mono (Nat.le_succ _) tE))
  have hl : ∀ x ∈ List.replicate i (.atom "term") ++ [element], Ty x := by
    intro x mx
    rcases List.mem_append.mp mx with mx | mx
    · rw [List.eq_of_mem_replicate mx]; exact sp.gc.ops.term
    · simp at mx; subst mx; exact tyE
  obtain ⟨k, rot, key⟩ := open_tuple_run (List.replicate i (.atom "term") ++ [element])
    fun x mx => staticFA sp.gc (hl x mx)
  have tO := mapC ⟨_, rfl, descrC_leaf (Or.inl rfl) hl key⟩
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + 4, fun m hm => ?_⟩
  obtain ⟨res, run, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨e, rfl, he, -, -, -, s₂⟩⟩ :=
    g_fetch pl sp sp' up tr mapC mono inF sub ops lift tT sD i (fun b hb wb lines r => hM b hb wb _ lines r) hm
  · exact ⟨_, run, Or.inl rfl⟩
  · exact ⟨_, run, Or.inr (Or.inl rfl)⟩
  refine ⟨_, run, Or.inr (Or.inr ⟨e, _, rfl, rot, fun hsub => ?_⟩)⟩
  have tyX : Ty (.map X) := sub (inF tT)
  rw [sub2_eq, g_sub3T sp' (up tyX) tO (by omega)] at hsub
  have incl := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hsub))
  have vals : TSub Nd Ty e element := fun y hy => by
    obtain ⟨v₁, v₂, len, hX⟩ := s₂ y hy
    have := incl _ ((tr tyX _).mp ((lift tT _).mp hX))
    rw [tden_open_at sp'.gc (up tyE) i] at this
    obtain ⟨w₁, y', w₂, ew, lw, hy'⟩ := this
    obtain ⟨-, e₂⟩ := List.append_inj ew (by omega)
    simp only [List.cons.injEq] at e₂
    rw [e₂.1]; exact (tr tyE _).mpr hy'
  rw [sub2_eq, g_sub3T sp (sub he) tyE (by omega), bp_true.mpr vals]
  rfl

/-- On a static non-empty type of tuples of a group, `tuple_fetch/2` gives `:badindex` exactly when some of its
tuples is too short. -/
theorem g_fetch_badindex {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple : Term} (ct : Canonical tuple)
    (h : «arrows_static?/2» tuple (.tuple #[.integer n, node]) = .ok (.atom "true")) (i : Nat) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«subtype?/2» (D m) tuple tupTop = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«empty?/1» (D m) tuple = .ok (.atom "false") →
      ∃ (res O : Term) (s : Bool), Elixir.Module.Types.Descr.«tuple_fetch/2» (D m) tuple (.integer i) = .ok res ∧
        Elixir.Module.Types.Descr.«open_tuple/1» (Term.list (List.replicate (i + 1) (.atom "term"))) = .ok O ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) tuple O = .ok (boolAtom s) ∧
        ((res = .atom "badindex" ∧ s = Bool.false) ∨ (s = Bool.true ∧ ∃ e, res = .tuple #[.atom "false", e])) := by
  obtain ⟨k₁, rot₁, key₁⟩ := open_tuple_run (List.replicate (i + 1) (.atom "term"))
    fun x mx => by rw [List.eq_of_mem_replicate mx]; exact Or.inl rfl
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_fold_setup cn rn [tuple, tupTop,
    .map [(.atom "tuple", .tuple #[.integer k₁, .atom "open", Term.list (List.replicate (i + 1) (.atom "term"))])]]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt n h ct (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL n
  have pk := pl.pk
  have tTop : TDA Nd L N (n + 1) tupTop := tda_tupTop (hx _ (by simp))
  have hl₁ : ∀ x ∈ List.replicate (i + 1) (.atom "term"), TDA Nd L N n x := fun x mx => by
    rw [List.eq_of_mem_replicate mx]; exact tda_term n
  have tO₁ := tda_map (descrC_leaf (Fn := FunA (TDA Nd L N n)) (Or.inl rfl) hl₁ key₁) (hx _ (by simp))
  rcases st with rfl | ⟨X, rfl, sD⟩
  · refine ⟨K₀, fun m hm hT _ => ?_⟩
    rw [g_sub2 pk tT tTop hm, bp_false.mpr (not_gsub_term_tupTop pk)] at hT
    simp [boolAtom] at hT
  obtain ⟨M, hM⟩ := fetch_bound pl X
  obtain ⟨K, Kp, Kl, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift⟩ := lev (n + 1) M
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + 4, fun m hm hT hE => ?_⟩
  rw [g_sub2 pk tT tTop (by omega)] at hT
  have onlyT := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hT))
  rw [g_empty1 pk tT (by omega)] at hE
  have ne := bp_false.mp (boolAtom_inj (q := Bool.false) (Except.ok.inj hE))
  have only : TOnlyG Nd L N (n + 1) X := by
    refine ⟨fun w hw => gw_tuple ((gden_tupTop pk w).mp (onlyT w hw)), ?_⟩
    obtain ⟨w, hw⟩ := Classical.not_forall_not.mp ne
    obtain ⟨u, rfl⟩ := gw_tuple ((gden_tupTop pk w).mp (onlyT w hw))
    exact ⟨u, hw⟩
  have subIff : GSub Nd L N (n + 1) (.map X)
      (.map [(.atom "tuple", .tuple #[.integer k₁, .atom "open", Term.list (List.replicate (i + 1) (.atom "term"))])]) ↔
      ∀ u, GDen Nd L N (n + 1) (.map X) (gwTup u) → i + 1 ≤ u.length := by
    have sem : ∀ u, GDen Nd L N (n + 1) (.map [(.atom "tuple", .tuple #[.integer k₁, .atom "open",
        Term.list (List.replicate (i + 1) (.atom "term"))])]) (gwTup u) ↔ i + 1 ≤ u.length := fun u =>
      ((tden_lit pk.gc (Or.inl rfl) (fun x mx => tda_mono (Nat.le_succ n) (hl₁ x mx)) u).trans
        (by simp only [show ("open" == "closed") = Bool.false from rfl])).trans
        (inT_terms_iff (fun y => (tyBase pk.gc).den_term y) (i + 1) u)
    constructor
    · intro hs u hu; exact (sem u).mp (hs _ hu)
    · intro hs w hw
      obtain ⟨u, rfl⟩ := only.1 w hw
      exact (sem u).mpr (hs u hw)
  have rs := g_sub2 pk tT tO₁ (m := m) (by omega)
  obtain ⟨res, run, ⟨rfl, nonly⟩ | ⟨rfl, -, u, hu, len⟩ | ⟨e, rfl, -, -, long, -, -⟩⟩ :=
    g_fetch pl sp sp' up tr mapC mono inF sub ops lift tT sD i (fun b hb wb lines r => hM b hb wb _ lines r) hm
  · exact absurd only nonly
  · refine ⟨_, _, _, run, rot₁, rs, Or.inl ⟨rfl, bp_false.mpr fun h => ?_⟩⟩
    have := (subIff.mp h) u hu
    omega
  · exact ⟨_, _, _, run, rot₁, rs, Or.inr ⟨bp_true.mpr (subIff.mpr fun u hu => long u hu), e, rfl⟩⟩

/-! Inserting into the static types of a group, then fetching. -/

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [])
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
include pl sp sp' up tr mapC mono inF sub ops lift

/-- `tuple_insert_at_checked/3` on a static map type of a group gives a map only when the type holds only tuples,
and some, all long enough. -/
theorem g_insert_long {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) {x : Term} (i : Nat) {m : Nat}
    (hm : K₀ + K₀ + 3 + Kp + Kl + K + 4 ≤ m) {Y : List (Term × Term)}
    (run : Elixir.Module.Types.Descr.«tuple_insert_at_checked/3» (D m) (.map X) (.integer i) x = .ok (.map Y)) :
    TOnlyG Nd L N (n + 1) X ∧ ∀ u, GDen Nd L N (n + 1) (.map X) (gwTup u) → i ≤ u.length := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have pk := pl.pk
  have sX : DescrT Nd L N n X := tda_succ_fields pk.gc.shape hX
  obtain ⟨ob, tz, -, -, -⟩ := fetch_base pl sp sp' up tr mapC mono inF sub ops lift
  unfold Elixir.Module.Types.Descr.«tuple_insert_at_checked/3» at run
  simp only [Erlang.maps.«take/2», sD, Lynx.Except.ok_bind] at run
  cases hb : mapLookup X (.atom "tuple") with
  | none =>
    exfalso
    simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Lynx.Except.andAlso,
      Lynx.Except.guard] at run
    split at run
    · simp [Erlang.erlang.«/=/2»] at run
    · cases h : Elixir.Module.Types.Descr.«tuple_of_size_at_least_static?/2» (D (k + 3)) (.map X) (.integer i) <;>
        simp [h, Erlang.erlang.«/=/2»] at run
  | some b =>
    have fb : TField (TDA Nd L N n) b := fieldC_tuple (sX.fields "tuple" b hb)
    have tt : ∀ u, GDen Nd L N (n + 1) (.map X) (gwTup u) ↔ denTF (TDA Nd L N n) (TDen Nd Ty) b u = Bool.true :=
      fun u => by rw [gden_tup pk hb fb u, denTF_congrE (fun e he w => lift_down pl lift he w)]
    have key : Elixir.Module.Types.Descr.«descr_key?/2» (.map X) (.atom "tuple") = .ok (.atom "true") := by
      simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Term.true]
    obtain ⟨sz, rsz, ssz⟩ : ∃ sz : Bool, Lynx.Except.orElse (Erlang.erlang.«==/2» (.integer i) (.integer 0))
        (Elixir.Module.Types.Descr.«tuple_of_size_at_least_static?/2» (D (k + 3)) (.map X) (.integer i)) =
          .ok (boolAtom sz) ∧ (sz = Bool.true → ∀ u, GDen Nd L N (n + 1) (.map X) (gwTup u) → i ≤ List.length u) := by
      by_cases z : i = 0
      · subst z
        exact ⟨Bool.true, by simp [Lynx.Except.orElse, Erlang.erlang.«==/2», boolAtom], fun _ w _ => Nat.zero_le _⟩
      · obtain ⟨sz, rs, ss⟩ := size_at_leastO ob tz (m := k + 3) (by omega) fb i (by omega)
        refine ⟨sz, ?_, fun h u hu => ss.mp h u ((tt u).mp hu)⟩
        have eq0 : Erlang.erlang.«==/2» (.integer (i : Int)) (.integer 0) = .ok (.atom "false") := by
          simp [Erlang.erlang.«==/2»]; omega
        rw [size_map _ hb, eq0]
        simpa [Lynx.Except.orElse] using rs
    obtain ⟨c, rc, sc⟩ := g_only_run pl hX hb (m := k + 3) (by omega)
    simp only [key, rc, rsz] at run
    cases c <;> cases sz <;>
      simp [boolAtom, Lynx.Except.andAlso, Erlang.erlang.«/=/2», pure, Except.pure] at run
    exact ⟨sc.mp rfl, ssz rfl⟩

end


section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
include sp

/-- `equal?/2` on types of a semantic class with exact checks holds of types with the same values. -/
theorem gT_eq_true {a b : Term} (ha : Ty a) (hb : Ty b) {m : Nat} (hm : K ≤ m)
    (h : ∀ w, TDen Nd Ty a w ↔ TDen Nd Ty b w) :
    Elixir.Module.Types.Descr.«equal?/2» (D m) a b = .ok (.atom "true") := by
  have r₁ : Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true") := by
    rw [sub2_eq, g_sub3T sp ha hb hm, bp_true.mpr (show TSub Nd Ty a b from fun w => (h w).mp)]; rfl
  have r₂ : Elixir.Module.Types.Descr.«subtype?/2» (D m) b a = .ok (.atom "true") := by
    rw [sub2_eq, g_sub3T sp hb ha hm, bp_true.mpr (show TSub Nd Ty b a from fun w => (h w).mpr)]; rfl
  by_cases c : Term.compare (Term.fuel a b) a b = .eq
  · simp [Elixir.Module.Types.Descr.«equal?/2», Lynx.Except.orElse, Erlang.erlang.«==/2», c, Term.true]
  · simp [Elixir.Module.Types.Descr.«equal?/2», Lynx.Except.orElse, Lynx.Except.andAlso, Erlang.erlang.«==/2», c,
      Term.false, r₁, r₂]

end

/-- Inserting a non-empty type at an index of the tuples of a static type of a group and fetching that index gives the
type back. -/
theorem g_insert_fetch {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple value : Term} (ct : Canonical tuple) (cv : Canonical value)
    (ht : «arrows_static?/2» tuple (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (z : Int) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") →
      (∃ Y, Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) tuple (.integer z) value = .ok (.map Y)) →
      ∃ Y e, Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) tuple (.integer z) value = .ok (.map Y) ∧
        Elixir.Module.Types.Descr.«tuple_fetch/2» (D m) (.map Y) (.integer z) = .ok (.tuple #[.atom "false", e]) ∧
        Elixir.Module.Types.Descr.«equal?/2» (D m) e value = .ok (.atom "true") := by
  -- The inserted map, fixed at every call depth by a first hash invariant.
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, pk₀⟩ := recursive_group_pkgL cn rn [tuple, value]
  obtain ⟨K₀, pl₀⟩ := pk₀ (n + 1)
  have tl₀ := arrows_static_tda cn mt₀ (n + 1) ht ct (hx₀ _ (by simp))
  have tv₀ := arrows_static_tda cn mt₀ n hv cv (hx₀ _ (by simp))
  rcases tl₀.2 with rfl | ⟨X, rfl, sD⟩
  · refine ⟨0, fun m _ _ ⟨Y, h⟩ => ?_⟩
    rw [insert_at_term] at h; cases h
  by_cases neg : z < 0
  · refine ⟨0, fun m _ _ ⟨Y, h⟩ => ?_⟩
    rw [insert_at_neg _ _ _ neg] at h; cases h
  obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := ⟨z.toNat, by omega⟩
  cases hb : mapLookup X (.atom "tuple") with
  | none =>
    refine ⟨K₀ + K₀ + 6, fun m hm _ ⟨Y, h⟩ => ?_⟩
    rw [insert_at_static _ _ _ tv₀.2] at h
    have := (g_insert_tuple pl₀ tl₀.1 sD tv₀.1 i hm h).1
    rw [hb] at this; cases this
  | some b =>
  have fb : TField (TDA Nd₀ L₀ N₀ (n + 1)) b :=
    fieldC_tuple ((tda_succ_fields pl₀.pk.gc.shape tl₀.1).fields "tuple" b hb)
  obtain ⟨res, rres⟩ := insert_static_okU (den := gdw (TDA Nd₀ L₀ N₀ (n + 1 + 1)) Nd₀ nodeExp) pl₀.obE hb fb tv₀.1 i
  by_cases hres : ∃ Y₀, res = .map Y₀
  rotate_left
  · refine ⟨K₀ + K₀ + 6, fun m hm _ ⟨Y, h⟩ => ?_⟩
    rw [insert_at_static _ _ _ tv₀.2] at h
    obtain ⟨-, -, srun, -⟩ := g_insert_tuple pl₀ tl₀.1 sD tv₀.1 i (by omega) h
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    exact absurd ⟨Y, Except.ok.inj ((rres k (by omega)).symm.trans srun)⟩ hres
  obtain ⟨Y₀, rfl⟩ := hres
  -- A second hash invariant covering the inserted map, and the levels of its fetch.
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_fold_setup cn rn [.map X, value, .map Y₀]
  obtain ⟨K₁, pl⟩ := pkL (n + 1)
  have pk := pl.pk
  have tX := (arrows_static_tda cn mt (n + 1) ht ct (hx _ (by simp))).1
  have tV := (arrows_static_tda cn mt n hv cv (hx _ (by simp))).1
  obtain ⟨M, hM⟩ := fetch_bound pl Y₀
  obtain ⟨K, Kp, Kl, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift⟩ := lev (n + 1 + 1) M
  have tV' : TDA Nd L N (n + 1 + 1) value := tda_mono (Nat.le_succ _) tV
  refine ⟨K₀ + K₀ + 6 + K₁ + K₁ + 6 + Kp + Kl + K + 4, fun m hm hne ⟨Y, h⟩ => ?_⟩
  have h₀ := h
  rw [insert_at_static _ _ _ tv₀.2] at h
  obtain ⟨onlyX, longX⟩ := g_insert_long pl sp sp' up tr mapC mono inF sub ops lift tX sD i (m := m) (by omega) h
  obtain ⟨-, -, srun, b', eY, tb', sb'⟩ := g_insert_tuple pl tX sD tV i (by omega) h
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have eq := Except.ok.inj ((rres k (by omega)).symm.trans srun)
  have eq' : Y = Y₀ := by cases eq; rfl
  subst eq'
  have tY : TDA Nd L N (n + 1 + 1) (.map Y) := by
    have hY := hx (.map Y) (by simp)
    rw [eY] at hY ⊢
    exact tda_map (descrC_put (tda_succ_fields pk.gc.shape tX) tb') hY
  have sDY : mapLookup Y (.atom "dynamic") = none := by
    rw [eY, lookup_put]; simp [sD]
  -- The tuples of the inserted map.
  have ttY : ∀ u, GDen Nd L N (n + 1 + 1) (.map Y) (gwTup u) ↔
      Ins (fun v => GDen Nd L N (n + 1 + 1) (.map X) (gwTup v)) i (GDen Nd L N (n + 1 + 1) value) u := fun u => by
    rw [eY, gden_tup pk (by rw [lookup_put]; simp) tb' u]
    exact sb' u
  -- The value has values.
  rw [g_empty1 pk tV' (by omega)] at hne
  have ne := bp_false.mp (boolAtom_inj (q := Bool.false) (Except.ok.inj hne))
  obtain ⟨y₀, hy₀⟩ := Classical.not_forall_not.mp ne
  obtain ⟨u₀, hu₀⟩ := onlyX.2
  have lu₀ := longX u₀ hu₀
  have inY : ∀ y, GDen Nd L N (n + 1 + 1) value y →
      GDen Nd L N (n + 1 + 1) (.map Y) (gwTup (u₀.take i ++ y :: u₀.drop i)) := fun y hy =>
    (ttY _).mpr ⟨u₀.take i, y, u₀.drop i, rfl, by simp; omega, hy, by simpa using hu₀⟩
  have onlyY : TOnlyG Nd L N (n + 1 + 1) Y := by
    refine ⟨fun w hw => ?_, ⟨_, inY y₀ hy₀⟩⟩
    rw [eY, gden_put pk tb'] at hw
    rcases hw with ⟨hX, ne⟩ | ⟨u, rfl, -⟩
    · obtain ⟨u, rfl⟩ := onlyX.1 _ hX
      exact absurd (by rw [gptW_tup]) ne
    · exact ⟨u, rfl⟩
  obtain ⟨res, run, ⟨rfl, nonly⟩ | ⟨rfl, -, u, hu, len⟩ | ⟨e, rfl, he, -, -, s₁, s₂⟩⟩ :=
    g_fetch pl sp sp' up tr mapC mono inF sub ops lift tY sDY i (fun b hb wb lines r => hM b hb wb _ lines r)
      (m := k + 3) (by omega)
  · exact absurd onlyY nonly
  · obtain ⟨w₁, y, w₂, rfl, l₁, -, -⟩ := (ttY u).mp hu
    simp at len; omega
  refine ⟨Y, e, h₀, run, gT_eq_true sp (sub he) (sub (inF tV')) (by omega) fun y => ?_⟩
  constructor
  · intro hy
    obtain ⟨v₁, v₂, len, hYv⟩ := s₂ y hy
    obtain ⟨w₁, y', w₂, ew, l₁, hy', -⟩ := (ttY _).mp hYv
    obtain ⟨-, e₂⟩ := List.append_inj ew (by omega)
    simp only [List.cons.injEq] at e₂
    rw [e₂.1]
    exact (lift tV' y').mp hy'
  · intro hy
    exact s₁ (u₀.take i) y (u₀.drop i) (by simp; omega) (inY y ((lift tV' y).mpr hy))

/-! Fetching two types of tuples of a group with the same values at two indexes. -/

/-- Some tuple of a type of a group is no longer than an index. -/
def ShortG (Nd L : List Term) (N d : Nat) (X : List (Term × Term)) (i : Nat) : Prop :=
  ∃ u, GDen Nd L N d (.map X) (gwTup u) ∧ u.length ≤ i

/-- Values at an index of the tuples of a type of a group. -/
def ElG (Nd L : List Term) (N d : Nat) (X : List (Term × Term)) (i : Nat) (y : GW) : Prop :=
  ∃ v₁ v₂, List.length v₁ = i ∧ GDen Nd L N d (.map X) (gwTup (v₁ ++ y :: v₂))

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [])
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
include pl sp sp' up tr mapC mono inF sub ops lift

/-- `tuple_fetch/2` of two static types of tuples of a group with the same tuples (up to the indexes) agree. -/
theorem g_same_fetch {X Y : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sX : mapLookup X (.atom "dynamic") = none) (hY : TDA Nd L N (n + 1) (.map Y))
    (sY : mapLookup Y (.atom "dynamic") = none)
    (hMX : ∀ b, mapLookup X (.atom "tuple") = some b → Bdd (TLit (TDA Nd L N n)) b → ∀ lines,
      (∀ m, K₀ + K₀ + 3 + Kp + Kl + K + 2 ≤ m →
        Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_with_negations/1» (D m) b = .ok (Term.list lines)) → fcost lines ≤ M)
    (hMY : ∀ b, mapLookup Y (.atom "tuple") = some b → Bdd (TLit (TDA Nd L N n)) b → ∀ lines,
      (∀ m, K₀ + K₀ + 3 + Kp + Kl + K + 2 ≤ m →
        Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_with_negations/1» (D m) b = .ok (Term.list lines)) → fcost lines ≤ M)
    (i j : Nat) {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + 4 ≤ m)
    (only : TOnlyG Nd L N (n + 1) X ↔ TOnlyG Nd L N (n + 1) Y)
    (short : TOnlyG Nd L N (n + 1) X → (ShortG Nd L N (n + 1) X i ↔ ShortG Nd L N (n + 1) Y j))
    (el : TOnlyG Nd L N (n + 1) X → ¬ShortG Nd L N (n + 1) X i → ∀ y,
      ElG Nd L N (n + 1) X i y ↔ ElG Nd L N (n + 1) Y j y) :
    ∃ a b, Elixir.Module.Types.Descr.«tuple_fetch/2» (D m) (.map X) (.integer i) = .ok a ∧
      Elixir.Module.Types.Descr.«tuple_fetch/2» (D m) (.map Y) (.integer j) = .ok b ∧
      «same_fetch?/2» (D m) a b = .ok (.atom "true") := by
  obtain ⟨a, ra, ⟨rfl, na⟩ | ⟨rfl, oa, wa, ha, la⟩ | ⟨e, rfl, he, oa, longa, s₁, s₂⟩⟩ :=
    g_fetch pl sp sp' up tr mapC mono inF sub ops lift hX sX i hMX hm <;>
  obtain ⟨b, rb, ⟨rfl, nb⟩ | ⟨rfl, ob, wb, hb, lb⟩ | ⟨f, rfl, hf, ob, longb, t₁, t₂⟩⟩ :=
    g_fetch pl sp sp' up tr mapC mono inF sub ops lift hY sY j hMY hm
  · exact ⟨_, _, ra, rb, by simp [«same_fetch?/2», Erlang.erlang.«==/2»]⟩
  · exact absurd (only.mpr ob) na
  · exact absurd (only.mpr ob) na
  · exact absurd (only.mp oa) nb
  · exact ⟨_, _, ra, rb, by simp [«same_fetch?/2», Erlang.erlang.«==/2»]⟩
  · obtain ⟨w, hw, lw⟩ := (short oa).mp ⟨wa, ha, la⟩
    have := longb w hw; omega
  · exact absurd (only.mp oa) nb
  · obtain ⟨w, hw, lw⟩ := (short oa).mpr ⟨wb, hb, lb⟩
    have := longa w hw; omega
  · have ns : ¬ShortG Nd L N (n + 1) X i := fun ⟨w, hw, lw⟩ => by have := longa w hw; omega
    have sem : ∀ y, TDen Nd Ty e y ↔ TDen Nd Ty f y := fun y => by
      constructor
      · intro hy
        obtain ⟨v₁, v₂, l₁, h⟩ := (el oa ns y).mp (s₂ y hy)
        exact t₁ v₁ y v₂ l₁ h
      · intro hy
        obtain ⟨v₁, v₂, l₁, h⟩ := (el oa ns y).mpr (t₂ y hy)
        exact s₁ v₁ y v₂ l₁ h
    refine ⟨_, _, ra, rb, ?_⟩
    simp only [«same_fetch?/2»]
    exact gT_eq_true sp (sub he) (sub hf) (by omega) sem

end

/-- Inserting a non-empty type at an index of the tuples of a static type of a group and fetching another index gives
what fetching the tuples at the corresponding index gives. -/
theorem g_insert_other {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple value : Term} (ct : Canonical tuple) (cv : Canonical value)
    (ht : «arrows_static?/2» tuple (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (z : Int) (o : Nat)
    (ne : (o : Int) ≠ z) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") →
      (∃ Y, Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) tuple (.integer z) value = .ok (.map Y)) →
      ∃ Y a b, Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) tuple (.integer z) value = .ok (.map Y) ∧
        Elixir.Module.Types.Descr.«tuple_fetch/2» (D m) (.map Y) (.integer o) = .ok a ∧
        Elixir.Module.Types.Descr.«tuple_fetch/2» (D m) tuple
          (.integer (if (o : Int) < z then (o : Int) else (o : Int) - 1)) = .ok b ∧
        «same_fetch?/2» (D m) a b = .ok (.atom "true") := by
  -- The inserted map, fixed at every call depth by a first hash invariant.
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, pk₀⟩ := recursive_group_pkgL cn rn [tuple, value]
  obtain ⟨K₀, pl₀⟩ := pk₀ (n + 1)
  have tl₀ := arrows_static_tda cn mt₀ (n + 1) ht ct (hx₀ _ (by simp))
  have tv₀ := arrows_static_tda cn mt₀ n hv cv (hx₀ _ (by simp))
  rcases tl₀.2 with rfl | ⟨X, rfl, sD⟩
  · refine ⟨0, fun m _ _ ⟨Y, h⟩ => ?_⟩
    rw [insert_at_term] at h; cases h
  by_cases neg : z < 0
  · refine ⟨0, fun m _ _ ⟨Y, h⟩ => ?_⟩
    rw [insert_at_neg _ _ _ neg] at h; cases h
  obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := ⟨z.toNat, by omega⟩
  have oi : o ≠ i := fun h => ne (by rw [h])
  cases hb : mapLookup X (.atom "tuple") with
  | none =>
    refine ⟨K₀ + K₀ + 6, fun m hm _ ⟨Y, h⟩ => ?_⟩
    rw [insert_at_static _ _ _ tv₀.2] at h
    have := (g_insert_tuple pl₀ tl₀.1 sD tv₀.1 i hm h).1
    rw [hb] at this; cases this
  | some b =>
  have fb : TField (TDA Nd₀ L₀ N₀ (n + 1)) b :=
    fieldC_tuple ((tda_succ_fields pl₀.pk.gc.shape tl₀.1).fields "tuple" b hb)
  obtain ⟨res, rres⟩ := insert_static_okU (den := gdw (TDA Nd₀ L₀ N₀ (n + 1 + 1)) Nd₀ nodeExp) pl₀.obE hb fb tv₀.1 i
  by_cases hres : ∃ Y₀, res = .map Y₀
  rotate_left
  · refine ⟨K₀ + K₀ + 6, fun m hm _ ⟨Y, h⟩ => ?_⟩
    rw [insert_at_static _ _ _ tv₀.2] at h
    obtain ⟨-, -, srun, -⟩ := g_insert_tuple pl₀ tl₀.1 sD tv₀.1 i (by omega) h
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    exact absurd ⟨Y, Except.ok.inj ((rres k (by omega)).symm.trans srun)⟩ hres
  obtain ⟨Y₀, rfl⟩ := hres
  -- A second hash invariant covering the inserted map, and the levels of both fetches.
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_fold_setup cn rn [.map X, value, .map Y₀]
  obtain ⟨K₁, pl⟩ := pkL (n + 1)
  have pk := pl.pk
  have tX := (arrows_static_tda cn mt (n + 1) ht ct (hx _ (by simp))).1
  have tV := (arrows_static_tda cn mt n hv cv (hx _ (by simp))).1
  obtain ⟨M₁, hM₁⟩ := fetch_bound pl X
  obtain ⟨M₂, hM₂⟩ := fetch_bound pl Y₀
  obtain ⟨K, Kp, Kl, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift⟩ :=
    lev (n + 1 + 1) (M₁ + M₂)
  have tV' : TDA Nd L N (n + 1 + 1) value := tda_mono (Nat.le_succ _) tV
  refine ⟨K₀ + K₀ + 6 + K₁ + K₁ + 6 + Kp + Kl + K + 4, fun m hm hne ⟨Y, h⟩ => ?_⟩
  have h₀ := h
  rw [insert_at_static _ _ _ tv₀.2] at h
  obtain ⟨onlyX, longX⟩ := g_insert_long pl sp sp' up tr mapC mono inF sub ops lift tX sD i (m := m) (by omega) h
  obtain ⟨-, -, srun, b', eY, tb', sb'⟩ := g_insert_tuple pl tX sD tV i (by omega) h
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have eq := Except.ok.inj ((rres k (by omega)).symm.trans srun)
  have eq' : Y = Y₀ := by cases eq; rfl
  subst eq'
  have tY : TDA Nd L N (n + 1 + 1) (.map Y) := by
    have hY := hx (.map Y) (by simp)
    rw [eY] at hY ⊢
    exact tda_map (descrC_put (tda_succ_fields pk.gc.shape tX) tb') hY
  have sDY : mapLookup Y (.atom "dynamic") = none := by
    rw [eY, lookup_put]; simp [sD]
  have ty : ∀ u, GDen Nd L N (n + 1 + 1) (.map Y) (gwTup u) ↔ ∃ x' y, GDen Nd L N (n + 1 + 1) (.map X) (gwTup x') ∧
      i ≤ List.length x' ∧ GDen Nd L N (n + 1 + 1) value y ∧ u = x'.take i ++ y :: x'.drop i := fun u => by
    rw [eY, gden_tup pk (by rw [lookup_put]; simp) tb' u, sb' u, ins_insert]
  -- The value has values.
  rw [g_empty1 pk tV' (by omega)] at hne
  have ne' := bp_false.mp (boolAtom_inj (q := Bool.false) (Except.ok.inj hne))
  obtain ⟨y₀, hy₀⟩ := Classical.not_forall_not.mp ne'
  have onlyY : TOnlyG Nd L N (n + 1 + 1) Y := by
    obtain ⟨u₀, hu₀⟩ := onlyX.2
    refine ⟨fun w hw => ?_, ⟨_, (ty _).mpr ⟨u₀, y₀, hu₀, longX u₀ hu₀, hy₀, rfl⟩⟩⟩
    rw [eY, gden_put pk tb'] at hw
    rcases hw with ⟨hX, ne⟩ | ⟨u, rfl, -⟩
    · obtain ⟨u, rfl⟩ := onlyX.1 _ hX
      exact absurd (by rw [gptW_tup]) ne
    · exact ⟨u, rfl⟩
  have short : ShortG Nd L N (n + 1 + 1) Y o ↔ ShortG Nd L N (n + 1 + 1) X (if o < i then o else o - 1) := by
    constructor
    · rintro ⟨w, hw, lw⟩
      obtain ⟨x', y, hx, lx, -, rfl⟩ := (ty w).mp hw
      rw [insert_length lx] at lw
      refine ⟨x', hx, ?_⟩
      split <;> omega
    · rintro ⟨x', hx, lx⟩
      have := longX x' hx
      refine ⟨_, (ty _).mpr ⟨x', y₀, hx, this, hy₀, rfl⟩, ?_⟩
      rw [insert_length this]
      split at lx <;> omega
  have el : ∀ y, ElG Nd L N (n + 1 + 1) Y o y ↔ ElG Nd L N (n + 1 + 1) X (if o < i then o else o - 1) y := by
    intro y
    refine (split_getElem (P := fun w => GDen Nd L N (n + 1 + 1) (.map Y) (gwTup w)) (i := o) (y := y)).trans
      (Iff.trans ?_ (split_getElem (P := fun w => GDen Nd L N (n + 1 + 1) (.map X) (gwTup w))
        (i := if o < i then o else o - 1) (y := y)).symm)
    constructor
    · rintro ⟨w, hw, hy⟩
      obtain ⟨x', y', hx, lx, -, rfl⟩ := (ty w).mp hw
      refine ⟨x', hx, ?_⟩
      rw [insert_getElem lx] at hy
      by_cases hoi : o < i <;> simpa [hoi, oi] using hy
    · rintro ⟨x', hx, hy⟩
      have lx := longX x' hx
      refine ⟨_, (ty _).mpr ⟨x', y₀, hx, lx, hy₀, rfl⟩, ?_⟩
      rw [insert_getElem lx]
      by_cases hoi : o < i <;> simpa [hoi, oi] using hy
  obtain ⟨a, b, ra, rb, same⟩ := g_same_fetch pl sp sp' up tr mapC mono inF sub ops lift tY sDY tX sD
    (fun b hb wb lines r => Nat.le_trans (hM₂ b hb wb _ lines r) (Nat.le_add_left _ _))
    (fun b hb wb lines r => Nat.le_trans (hM₁ b hb wb _ lines r) (Nat.le_add_right _ _))
    o (if o < i then o else o - 1) (m := k + 3) (by omega) ⟨fun _ => onlyX, fun _ => onlyY⟩ (fun _ => short)
    (fun _ _ y => el y)
  refine ⟨Y, a, b, h₀, ra, ?_, same⟩
  by_cases hoi : o < i
  · have lt : (o : Int) < (i : Int) := by omega
    simpa [hoi, lt] using rb
  · have nlt : ¬(o : Int) < (i : Int) := by omega
    have : ((o - 1 : Nat) : Int) = (o : Int) - 1 := by omega
    simpa [hoi, nlt, this] using rb

/-- Inserting into a static type of a group gives a map only at a non-negative index. -/
theorem g_insert_nonneg {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple value : Term} (ct : Canonical tuple)
    (ht : «arrows_static?/2» tuple (.tuple #[.integer n, node]) = .ok (.atom "true")) {z : Int} {m : Nat}
    {Y : List (Term × Term)}
    (h : Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) tuple (.integer z) value = .ok (.map Y)) : 0 ≤ z := by
  obtain ⟨Nd, L, N, mt, hx, -⟩ := recursive_group_pkgL cn rn [tuple]
  rcases (arrows_static_tda cn mt n ht ct (hx _ (by simp))).2 with rfl | ⟨X, rfl, -⟩
  · rw [insert_at_term] at h; cases h
  · refine Classical.byContradiction fun neg => ?_
    rw [insert_at_neg _ _ _ (by omega)] at h; cases h

end Elixir.STTDescrProofsTest.Nest
