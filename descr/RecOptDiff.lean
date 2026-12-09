module

public import Erlang.program
public import RecOptNest

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Optimized differences of the nested types over a recursive group whose map fields have no literals, at every
nesting depth: their walks only call the operations of the literal elements of their operands (list differences), or
none at all (tuple differences, and differences of top map fields), so each depth closes on its own, by induction on the
nesting depth, at every seen set. -/

/-- The nested types over a group without map literals, by depth: the group's own types without map literals at depth
zero, and maps whose tuple and list literals hold types of the depth below and whose map fields are top. -/
def TDF (Nd L : List Term) (N : Nat) : Nat → Term → Prop
  | 0 => OM Nd L N
  | n + 1 => fun x => TDF Nd L N n x ∨
      ∃ M, x = .map M ∧ DescrC FunTop (TField (TDF Nd L N n)) (LF (TDF Nd L N n)) MFTop M

/-- The optimized differences of elements at the seen set `S` (the part of `OptAt` differences need). -/
structure OptDAt (A B E : Term → Prop) (V : Type) (den : Term → V → Prop) (K : Nat) (S : List (Term × Term)) : Prop where
  opt_diff : ∀ {a b m}, A a → B b → K ≤ m → ∃ c, E c ∧
    Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c ∧ ∀ v, den c v ↔ den a v ∧ ¬den b v

theorem OptAt.toD {A B E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat} {S : List (Term × Term)}
    (oa : OptAt A B E V den K S) : OptDAt A B E V den K S := ⟨oa.opt_diff⟩

theorem OptDAt.restrict {A B E A' B' E' : Term → Prop} {V : Type} {den : Term → V → Prop} {K K' : Nat}
    {S : List (Term × Term)} (oa : OptDAt A B E V den K S) (ha : ∀ {a}, A' a → A a) (hb : ∀ {b}, B' b → B b)
    (he : ∀ {c}, E c → E' c) (le : K ≤ K') : OptDAt A' B' E' V den K' S where
  opt_diff := fun {a b m} pa pb hm => let ⟨c, hc, run, sem⟩ := oa.opt_diff (ha pa) (hb pb) (by omega)
    ⟨c, he hc, run, sem⟩

/-- The optimized operations from their three parts. -/
theorem OptAt.mk3 {A B E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat} {S : List (Term × Term)}
    (ou : OptUAt A B E V den K S) (oi : OptIAt A B E V den K S) (od : OptDAt A B E V den K S) :
    OptAt A B E V den K S := ⟨ou.opt_union, oi.opt_inter, od.opt_diff⟩

section
variable {Nd L : List Term} {N : Nat}

theorem tf_succ {n : Nat} {x : Term} (h : TDF Nd L N n x) : TDF Nd L N (n + 1) x := Or.inl h

theorem tf_le {n : Nat} : ∀ k {x : Term}, TDF Nd L N n x → TDF Nd L N (n + k) x
  | 0, _, h => h
  | k + 1, _, h => tf_succ (tf_le k h)

theorem tf_mono {n n' : Nat} (le : n ≤ n') {x : Term} (h : TDF Nd L N n x) : TDF Nd L N n' x := by
  have := tf_le (n' - n) h
  rwa [Nat.add_sub_cancel' le] at this

theorem om_tf {n : Nat} {x : Term} (h : OM Nd L N x) : TDF Nd L N n x := by
  simpa using tf_le n (show TDF Nd L N 0 x from h)

theorem e0_tf {n : Nat} {x : Term} (h : E0 Nd L N x) : TDF Nd L N n x := om_tf (e0_om h)

theorem descrF_mono {E E' : Term → Prop} (sub : ∀ {a}, E a → E' a) {M : List (Term × Term)}
    (sM : DescrC FunTop (TField E) (LF E) MFTop M) : DescrC FunTop (TField E') (LF E') MFTop M :=
  sM.monoF id (OField.mono fun _ h => TLit.mono (fun _ h => sub h) h)
    (fun h => h.mono fun _ h => LLit.mono (fun _ h => sub h) h) id

theorem descrF_up {E E' : Term → Prop} (sub : ∀ {a}, E a → E' a) {M : List (Term × Term)}
    (sM : DescrC FunTop (TField E) (LF E) MFTop M) : DescrC FunTop (TField E') (LF E') (MField E') M :=
  sM.monoF id (OField.mono fun _ h => TLit.mono (fun _ h => sub h) h)
    (fun h => h.mono fun _ h => LLit.mono (fun _ h => sub h) h) mftop_mfield

theorem fieldF_up {E E' : Term → Prop} (sub : ∀ {a}, E a → E' a) {name : String} {x : Term}
    (h : FieldC FunTop (TField E) (LF E) MFTop name x) : FieldC FunTop (TField E') (LF E') (MField E') name x :=
  h.monoF id (OField.mono fun _ h => TLit.mono (fun _ h => sub h) h)
    (fun h => h.mono fun _ h => LLit.mono (fun _ h => sub h) h) mftop_mfield

/-- A type of some depth is the group's own type without map literals, or a map over fields of that depth. -/
theorem tf_cases : ∀ {n : Nat} {x : Term}, TDF Nd L N (n + 1) x →
    OM Nd L N x ∨ ∃ M, x = .map M ∧ DescrC FunTop (TField (TDF Nd L N n)) (LF (TDF Nd L N n)) MFTop M
  | 0, _, h => h.elim Or.inl Or.inr
  | n + 1, _, h => by
    rcases h with h | h
    · rcases tf_cases h with h | ⟨M, rfl, sM⟩
      · exact Or.inl h
      · exact Or.inr ⟨M, rfl, descrF_mono tf_succ sM⟩
    · exact Or.inr h

theorem tf_td : ∀ {n : Nat} {x : Term}, TDF Nd L N n x → TD FunTop Nd L N n x
  | 0, _, h => om_td h
  | _ + 1, _, h => by
    rcases h with h | ⟨M, rfl, sM⟩
    · exact Or.inl (tf_td h)
    · exact Or.inr ⟨M, rfl, descrF_up tf_td sM⟩

theorem tf_xc {n : Nat} {x : Term} (h : TDF Nd L N (n + 1) x) : XC Nd (TDF Nd L N n) x := by
  rcases tf_cases h with ⟨-, h⟩ | ⟨M, rfl, sM⟩
  · rcases h with rfl | mn | ⟨M, rfl, sM⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl mn)
    · exact Or.inr (Or.inr ⟨M, rfl, descrF_up (fun h => e0_tf h) sM⟩)
  · exact Or.inr (Or.inr ⟨M, rfl, descrF_up id sM⟩)

end

/-! Optimized differences of fields without map literals, over elements whose optimized operations run at every seen
set. -/

section
variable {Nd : List Term} {Ty Ein : Term → Prop} {exp : Term → Term} {K Ke : Nat}
  (gc : GClass FunTop Nd Ty exp K) (ef : OptBase Ty GW (gdw Ty Nd exp) Ke) (hKe : K + 3 ≤ Ke)
  (inty : ∀ {a}, Ein a → Ty a)
include gc ef hKe inty

/-- Optimized differences of fields without map literals: list differences call the operations of the literal
elements, tuple differences and map differences of top fields call none. -/
theorem ff_opt_diff (oa : ∀ S, OptAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) {name : String} {x y : Term}
    (fx : FieldC FunTop (TField Ein) (LF Ein) MFTop name x) (fy : FieldC FunTop (TField Ein) (LF Ein) MFTop name y)
    (S : List (Term × Term)) {m : Nat} (hm : Ke + 3 ≤ m) :
    ∃ w, Elixir.Module.Types.Descr.«opt_difference/4» (D m) (.atom name) x y (.map S) = .ok w ∧
      (kept (.atom name, w) = Bool.true → FieldC FunTop (TField Ty) (LF Ty) (MField Ty) name w) ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (keptO name w) p = (dn name (some x) p && !dn name (some y) p) := by
  have hK := gc.hK
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show Ke + 2 + 1 ≤ m by omega)
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨w, run, k, sem⟩ := fieldC_diff (groupOps gc 1) gc.fn.ops (m := n + 1) (by omega)
      (fieldF_up inty fx) (fieldF_up inty fy)
    exact ⟨w, by rw [opt_diff4_eq _ (Or.inl rfl)]; exact run, fun kw => (k kw).1, sem⟩
  · obtain ⟨w, run, k, sem⟩ := fieldC_diff (groupOps gc 1) gc.fn.ops (m := n + 1) (by omega)
      (fieldF_up inty fx) (fieldF_up inty fy)
    exact ⟨w, by rw [opt_diff4_eq _ (Or.inr (Or.inl rfl))]; exact run, fun kw => (k kw).1, sem⟩
  · obtain ⟨w, run, k, sem⟩ := fieldC_diff (groupOps gc 1) gc.fn.ops (m := n + 1) (by omega)
      (fieldF_up inty fx) (fieldF_up inty fy)
    exact ⟨w, by rw [opt_diff4_eq _ (Or.inr (Or.inr rfl))]; exact run, fun kw => (k kw).1, sem⟩
  · have wx := fieldC_list (fieldF_up inty fx)
    have wy := fieldC_list (fieldF_up inty fy)
    obtain ⟨w, run, fw, sem⟩ := nl_opt_diff ef inty (P := LLit Ein) id (m := n + 1) (by omega)
      (fieldC_list fx) (fieldC_list fy) S (fun _ _ S' _ _ _ => oa S')
    refine ⟨w, run, fun _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩))), fun p ok => ?_⟩
    obtain ⟨v, lv, hv⟩ := ok.2.2.1 rfl
    cases k : kept (.atom "list", w)
    · rw [keptO_false k, dn_none, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv, ← sem v lv,
        dropped_bdd (by rw [kept_name]; exact k) (lf_nz fw), nl_dL_bot]
    · rw [keptO_true k, dn_listL (tyBase gc) fw hv, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv,
        sem v lv]
  · have tx := fieldC_tuple (fieldF_up inty fx)
    have ty := fieldC_tuple (fieldF_up inty fy)
    obtain ⟨w, run, fw, sem⟩ := opt_tuple_diff_val ef (show Ke ≤ n by omega) tx ty
    refine ⟨w, by simpa [Elixir.Module.Types.Descr.«opt_difference/4»] using run,
      fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩)))), fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.1 rfl
    cases k : kept (.atom "tuple", w)
    · rw [keptO_false k, dn_none, dn_tupleT hv, dn_tupleT hv, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (tfield_nz fw), denTF_bot]
    · rw [keptO_true k, dn_tupleT hv, dn_tupleT hv, dn_tupleT hv, sem]
  · obtain ⟨w, run, k, d⟩ := mftop_opt_diff gc ef (fieldC_map fx) (fieldC_map fy) S (show Ke ≤ n by omega)
    refine ⟨w, by simpa [Elixir.Module.Types.Descr.«opt_difference/4»] using run,
      fun kw => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, (k kw).1⟩)))), fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.2.1 rfl
    cases kw : kept (.atom "map", w)
    · rw [keptO_false kw, dn_none, dn_mapW hv, dn_mapW hv, d kw v]
    · rw [keptO_true kw, dn_mapW hv, dn_mapW hv, dn_mapW hv, (k kw).2]

end


/-! Optimized differences of the nested types without map literals of one depth more. -/

section
variable {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X)
include g no mfx

/-- Types of one depth more unfold to maps over fields of their depth without map literals. -/
theorem tf_unf {n : Nat} {a : Term} (ha : TDF Nd L N (n + 1) a) :
    ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧ DescrC FunTop (TField (TDF Nd L N n)) (LF (TDF Nd L N n)) MFTop A := by
  rcases tf_cases ha with h | ⟨M, rfl, sM⟩
  · obtain ⟨A, uA, sA, -⟩ := om_unf g no mfx h
    exact ⟨A, uA, descrF_mono (fun h => e0_tf h) sA⟩
  · exact ⟨M, fun m _ => Or.inr (Or.inl rfl), sM⟩

variable {Ty : Term → Prop} {K Ke : Nat} (gc : GClass FunTop Nd Ty exp K)

include gc in
theorem tf_unfT {n : Nat} {a : Term} (ha : TDF Nd L N (n + 1) a) (tya : Ty a) :
    ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧ DescrC FunTop (TField (TDF Nd L N n)) (LF (TDF Nd L N n)) MFTop A ∧
      (∀ w, gdw Ty Nd exp a w ↔ gdw Ty Nd exp (.map A) w) := by
  obtain ⟨A, uA, sA⟩ := tf_unf g no mfx ha
  obtain ⟨A', uA', -, eA⟩ := eld_unfT gc tya
  obtain rfl := unf_det (uA' 3 (Nat.le_refl _)) (uA 3 (Nat.le_refl _))
  exact ⟨A', uA, sA, eA⟩

variable (ef : OptBase Ty GW (gdw Ty Nd exp) Ke) (hKe : K + 3 ≤ Ke)
include gc ef hKe

/-- Optimized differences of the nested types without map literals of one depth more, given the optimized operations
of the depth below at every seen set. -/
theorem tf_opt_diff {n : Nat} (inty : ∀ {a}, TDF Nd L N n a → Ty a)
    (oa : ∀ S, OptAt (TDF Nd L N n) (TDF Nd L N n) Ty GW (gdw Ty Nd exp) Ke S) {a b : Term}
    (ha : TDF Nd L N (n + 1) a) (hb : TDF Nd L N (n + 1) b) (tya : Ty a) (tyb : Ty b)
    (S : List (Term × Term)) {m : Nat} (hm : Ke + 5 ≤ m) :
    ∃ c, ResC Ty c ∧ Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∧ ¬gdw Ty Nd exp b w := by
  have hK := gc.hK
  have tt := fun (w : GW) => gden_term (E := Ty) (exp := exp) (term_notin gc) w.1
  by_cases tb : b = .atom "term"
  · subst tb
    exact ⟨_, Or.inl gc.ops.none, opt_diff_term_r _ _ _,
      fun w => ⟨fun h => absurd h (gdw_none gc w), fun h => absurd (tt w) h.2⟩⟩
  by_cases nb : Term.compare (Term.fuel b (.map [])) b (.map []) = .eq
  · have e := xc_ne_none no (tf_xc hb) tb nb
    subst e
    exact ⟨a, Or.inl tya, opt_diff_none_r _ tb nb, fun w => ⟨fun h => ⟨h, gdw_none gc w⟩, fun h => h.1⟩⟩
  obtain ⟨A, uA, sA, eA⟩ := tf_unfT g no mfx gc ha tya
  obtain ⟨B, uB, sB, eB⟩ := tf_unfT g no mfx gc hb tyb
  by_cases nB : B = []
  · subst nB
    have nb' : ∀ w, ¬gdw Ty Nd exp b w := fun w h => gdw_none gc w ((eB w).mp h)
    rw [unf_opt_diff_nil _ (uA m (by omega)) (uB m (by omega)) tb nb sA.static]
    by_cases ta : a = .atom "term"
    · subst ta
      refine ⟨_, Or.inl gc.ops.term, by simp, fun w => ⟨fun h => ⟨h, nb' w⟩, fun h => h.1⟩⟩
    · refine ⟨.map A, Or.inr ⟨A, rfl, descrF_up inty sA⟩, by simp [ta],
        fun w => ⟨fun h => ⟨(eA w).mpr h, nb' w⟩, fun h => (eA w).mp h.1⟩⟩
  obtain ⟨n', rfl⟩ : ∃ n', m = n' + 2 := ⟨m - 2, by omega⟩
  obtain ⟨O, fold, kO, fO, semO⟩ := diff_gen2 (Fc := FieldC FunTop (TField Ty) (LF Ty) (MField Ty)) sA.keys
    (fun name x hx => fieldF_up inty (sA.fields name x hx)) n' (optDFn (.map S))
    (fun q x y => Elixir.Module.Types.Descr.«opt_difference/4» (D n') q x y (.map S)) sB.keys
    (fun q x y => by
      rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_difference/3-anonymous-0-/3».pure]
      simp only [Elixir.Module.Types.Descr.«-opt_difference/3-anonymous-0-/4»])
    (fun name x y hx hy => ff_opt_diff gc ef hKe inty oa (sA.fields name x hx) (sB.fields name y hy) S (m := n')
      (by omega))
  refine ⟨.map O, Or.inr ⟨O, rfl, ⟨kO, fO⟩⟩, ?_, fun w => ?_⟩
  · rw [unf_opt_diff _ (uA _ (by omega)) (uB _ (by omega)) tb nb nB sA.static sB.static]
    simp [Erlang.maps.«fold/3»]
    simpa using fold
  · rw [eA, eB, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc, semO _ _ (gptW _ _ _ w).2.2]
    simp [Bool.and_eq_true]

end


/-! Nested types without map literals, by depth. -/

section
variable {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term}

/-- Optimized differences into a class of some depth also give their results in any deeper class. -/
theorem optD_lift {B C K₁ K₂ Ke : Nat} (gc₁ : GClass FunTop Nd (TD FunTop Nd L N B) exp K₁)
    (gc₂ : GClass FunTop Nd (TD FunTop Nd L N C) exp K₂) (le : B ≤ C) {A : Term → Prop}
    (hA : ∀ {a}, A a → TD FunTop Nd L N B a) {S : List (Term × Term)}
    (od : OptDAt A A (TD FunTop Nd L N B) GW (gdw (TD FunTop Nd L N B) Nd exp) Ke S) :
    OptDAt A A (TD FunTop Nd L N C) GW (gdw (TD FunTop Nd L N C) Nd exp) Ke S where
  opt_diff := fun {a b m} pa pb hm => by
    obtain ⟨c, hc, run, sem⟩ := od.opt_diff pa pb hm
    have sub : ∀ {x}, TD FunTop Nd L N B x → TD FunTop Nd L N C x := fun h => td_mono le h
    refine ⟨c, sub hc, run, fun w => ?_⟩
    rw [← gdw_transfer gc₁ gc₂ sub hc w, sem, gdw_transfer gc₁ gc₂ sub (hA pa) w, gdw_transfer gc₁ gc₂ sub (hA pb) w]

/-- Optimized operations into a class of some depth also give their results in any deeper class. -/
theorem optA_lift {B C K₁ K₂ Ke : Nat} (gc₁ : GClass FunTop Nd (TD FunTop Nd L N B) exp K₁)
    (gc₂ : GClass FunTop Nd (TD FunTop Nd L N C) exp K₂) (le : B ≤ C) {A : Term → Prop}
    (hA : ∀ {a}, A a → TD FunTop Nd L N B a) {S : List (Term × Term)}
    (oa : OptAt A A (TD FunTop Nd L N B) GW (gdw (TD FunTop Nd L N B) Nd exp) Ke S) :
    OptAt A A (TD FunTop Nd L N C) GW (gdw (TD FunTop Nd L N C) Nd exp) Ke S :=
  OptAt.mk3 (optU_lift gc₁ gc₂ le hA oa.toU) (optI_lift gc₁ gc₂ le hA oa.toI) (optD_lift gc₁ gc₂ le hA oa.toD)

variable (g : GroupOk Nd L N K₀) (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X) (cov : GroupCovers Nd)
include g no mfx cov

/-- One depth more: optimized differences of the nested types without map literals whose literal elements' optimized
operations run at every seen set also run at every seen set, one depth deeper. -/
theorem diff_level_tf {n C K K' Ke : Nat} (gc : GClass FunTop Nd (TD FunTop Nd L N C) exp K)
    (gc' : GClass FunTop Nd (TD FunTop Nd L N (C + 1)) exp K') (le : n + 1 ≤ C)
    (oa : ∀ S, OptAt (TDF Nd L N n) (TDF Nd L N n) (TD FunTop Nd L N C) GW (gdw (TD FunTop Nd L N C) Nd exp) Ke S)
    (S : List (Term × Term)) :
    OptDAt (TDF Nd L N (n + 1)) (TDF Nd L N (n + 1)) (TD FunTop Nd L N (C + 1)) GW
      (gdw (TD FunTop Nd L N (C + 1)) Nd exp) (max Ke (K + 15) + 5) S where
  opt_diff := fun {a b m} pa pb hm => by
    have ef := (class_optBase gc (td_tyT g no C) cov).mono (Nat.le_max_right Ke (K + 15))
    have oa' := fun S => (oa S).restrict id id id (Nat.le_max_left Ke (K + 15))
    have inty : ∀ {a}, TDF Nd L N n a → TD FunTop Nd L N C a := fun h => td_mono (by omega) (tf_td h)
    have ty : ∀ {a}, TDF Nd L N (n + 1) a → TD FunTop Nd L N C a := fun h => td_mono le (tf_td h)
    obtain ⟨c, hc, run, sem⟩ := tf_opt_diff g no mfx gc ef (by omega) inty oa' pa pb (ty pa) (ty pb) S hm
    have sub : ∀ {x}, TD FunTop Nd L N C x → TD FunTop Nd L N (C + 1) x := fun h => Or.inl h
    refine ⟨c, (resc_up gc gc' hc).1, run, fun w => ?_⟩
    rw [(resc_up gc gc' hc).2, sem, gdw_transfer gc gc' sub (ty pa) w, gdw_transfer gc gc' sub (ty pb) w]

/-- Optimized unions, intersections and differences of the nested types of every depth over a group without map nor
function constructors, whose map fields have no literals at any depth, run at every seen set, from some call depth,
and give types of some depth holding the union, intersection or difference of their values. -/
theorem tf_opt_total : ∀ d, ∃ B Ke, d ≤ B ∧ ∀ S,
    OptAt (TDF Nd L N d) (TDF Nd L N d) (TD FunTop Nd L N B) GW (gdw (TD FunTop Nd L N B) Nd exp) Ke S
  | 0 => by
    obtain ⟨B, Ke, h⟩ := opt_total g no mfx cov
    exact ⟨B, Ke, Nat.zero_le _, h⟩
  | d + 1 => by
    obtain ⟨B, Ke, hB, ih⟩ := tf_opt_total d
    obtain ⟨Kf, fu⟩ := td_fuseAt g no cov d B hB
    obtain ⟨K₁, gc₁, -⟩ := gclass_depth g no B
    obtain ⟨K, gc, -⟩ := gclass_depth g no (B + 1)
    obtain ⟨K', gc', -⟩ := gclass_depth g no (B + 1 + 1)
    have ihL : ∀ S, OptAt (TDF Nd L N d) (TDF Nd L N d) (TD FunTop Nd L N (B + 1)) GW
        (gdw (TD FunTop Nd L N (B + 1)) Nd exp) Ke S :=
      fun S => optA_lift gc₁ gc (by omega) (fun h => td_mono hB (tf_td h)) (ih S)
    have inty : ∀ {a}, TDF Nd L N d a → TD FunTop Nd L N (B + 1) a := fun h => td_mono (by omega) (tf_td h)
    have hX : ∀ {a}, TDF Nd L N (d + 1) a → XC Nd (TDF Nd L N d) a ∧ TD FunTop Nd L N (B + 1) a :=
      fun h => ⟨tf_xc h, td_mono (by omega) (tf_td h)⟩
    have tin : TDF Nd L N d (.atom "term") := om_tf ⟨.atom _, Or.inl rfl⟩
    have nin : TDF Nd L N d (.map []) := e0_tf e0_none
    have ui := union_level g no mfx cov (Ein := TDF Nd L N d) (Ke := max Ke Kf) (fun h => e0_tf h) gc gc' inty hX
      (fu.restrict (fun h => tf_td h) (Nat.le_max_right _ _))
      (fun S => (ihL S).toU.restrict id id id (Nat.le_max_left _ _))
    have ii := inter_level g no mfx cov (Ein := TDF Nd L N d) (fun h => e0_tf h) gc gc' inty tin nin hX
      (fun S => (ihL S).toI)
    have dd := diff_level_tf g no mfx cov gc gc' (by omega) ihL
    refine ⟨B + 1 + 1, max (max Ke Kf) (K + 15) + 5, by omega, fun S => OptAt.mk3 ((ui S).restrict id id id
      (Nat.le_refl _)) ((ii S).restrict id id id ?_) ((dd S).restrict id id id ?_)⟩
    · have := Nat.le_max_left Ke Kf; omega
    · have := Nat.le_max_left Ke Kf; omega

end

/-! Groups of contractive equations without function constructors. -/

section
variable {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk False S A) {n : Term} (hn : VarOf S n)
include env hn

/-- Contractive equations without function constructors, whose arguments compare equal only when equal: for any
finitely many given terms, there is a deep invariant covering them under which, for every nesting depth `d`, from some
call depth, at every seen set, the optimized union, intersection and difference of any two types of depth `d` over the
group whose map fields have no literals (the top type, its nodes, and maps whose tuple and list literals hold such types
of depth `d - 1`, down to basic types and nodes) run and give types of some fixed depth holding the union,
intersection or difference of their values. -/
theorem env_nest_optF (dis : ArgsDistinct A n) (extra : List Term) :
    ∃ L N, (∀ t ∈ extra, HashD N (· ∈ L) t) ∧ ∀ d, ∃ B Ke, ∀ S',
      OptAt (TDF (groupNodes k S A n) L N d) (TDF (groupNodes k S A n) L N d)
        (TD FunTop (groupNodes k S A n) L N B) GW
        (gdw (TD FunTop (groupNodes k S A n) L N B) (groupNodes k S A n) nodeExp) Ke S' := by
  obtain ⟨L, N, g, hx⟩ := group_ok_ext (k := k) env hn extra
  have no := nodesOk_of env hn dis g
  have mfx := group_mfx env hn g
  have cov := env_covers (k := k) env hn
  refine ⟨L, N, hx, fun d => ?_⟩
  obtain ⟨B, Ke, -, h⟩ := tf_opt_total g no mfx cov d
  exact ⟨B, Ke, h⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest
open Lynx Lynx.Term BddProofs

/-! Differences guided by comparing leaves whose answers climb levels: the leaf classes are indexed by levels, the
comparison of two leaves of a level answers with differences and intersections one level higher and with unions at
their own level, and `bdd_difference/3` then climbs at most as many levels as the size of its second BDD, whatever its
first BDD is (the comparisons only climb along the second BDD, and along the first only through unions). -/

/-- What a leaf comparison of two literals of level `i` answers, with result leaves one level higher (or at the same
level for unions). -/
def CmpOkL (Val : (Term → Bool) → Prop) (ok : Nat → Term → Prop) (i : Nat) (a₁ a₂ type res : Term) : Prop :=
  (res = .atom "disjoint" ∧ ∀ ρ, Val ρ → (ρ a₁ && ρ a₂) = Bool.false) ∨
  (res = .atom "subtype" ∧ ∀ ρ, Val ρ → ρ a₁ = Bool.true → ρ a₂ = Bool.true) ∨
  (∃ ad at', res = .tuple #[.atom "one_key_difference", ad, at'] ∧ LeafOrBot (ok (i + 1)) ad ∧
    LeafOrBot (ok (i + 1)) at' ∧ (type = .atom "union" → LeafOrBot (ok i) at') ∧
    (∀ ρ, Val ρ → eval ρ ad = (ρ a₁ && !ρ a₂)) ∧
    (type = .atom "intersection" → ∀ ρ, Val ρ → eval ρ at' = (ρ a₁ && ρ a₂)) ∧
    (type = .atom "union" → ∀ ρ, Val ρ → eval ρ at' = (ρ a₁ || ρ a₂)) ∧
    (type = .atom "none" → at' = .atom "bdd_bot")) ∨
  res = .atom "none"

section
variable {Val : (Term → Bool) → Prop} {ok : Nat → Term → Prop} {d : Dispatcher} {cmp : Term}

theorem okL_le (mono : ∀ {i t}, ok i t → ok (i + 1) t) {i j : Nat} {t : Term} (le : i ≤ j) (h : ok i t) : ok j t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  induction k with
  | zero => exact h
  | succ k ih => exact mono (ih (by omega))

variable (resp : ∀ ρ, Val ρ → Resp ρ) (mono : ∀ {i t}, ok i t → ok (i + 1) t)
  {M : Nat} (spec : ∀ i, i < M → ∀ a₁ a₂ type, TypeOk type → ok i a₁ → ok i a₂ →
    ∃ res, d.pure cmp #[a₁, a₂, type] = .ok res ∧ CmpOkL Val ok i a₁ a₂ type res)
include resp mono spec

/-- Leaves minus leaves, one level up. -/
theorem diff3L_leaves (i : Nat) (hi : i < M) (k₁ : Int) (x₁ y₁ : Term) (k₂ : Int) (x₂ y₂ : Term)
    (h₁ : ok i (.tuple #[.integer k₁, x₁, y₁])) (h₂ : ok i (.tuple #[.integer k₂, x₂, y₂])) :
    Diff3 Val (ok (i + 1)) d cmp (.tuple #[.integer k₁, x₁, y₁]) (.tuple #[.integer k₂, x₂, y₂]) := by
  obtain ⟨res, run, cmpOk⟩ := spec i hi _ _ (.atom "none") (Or.inl rfl) h₁ h₂
  have w₁ : Bdd (ok (i + 1)) (.tuple #[.integer k₁, x₁, y₁]) := Bdd.leaf_iff.mpr (mono h₁)
  have w₂ : Bdd (ok (i + 1)) (.tuple #[.integer k₂, x₂, y₂]) := Bdd.leaf_iff.mpr (mono h₂)
  rcases cmpOk with ⟨rfl, disj⟩ | ⟨rfl, sub⟩ | ⟨ad, at', rfl, had, -, -, sad, -, -, -⟩ | rfl
  · refine ⟨_, ?_, w₁, fun ρ v => ?_⟩
    · rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]; simp only [run, Lynx.Except.ok_bind]; rfl
    · have := disj ρ v
      simp only [eval_leaf] at this ⊢
      revert this; cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k₂, x₂, y₂]) <;> simp
  · refine ⟨_, ?_, Bdd.bot, fun ρ v => ?_⟩
    · rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]; simp only [run, Lynx.Except.ok_bind]; rfl
    · have := sub ρ v
      simp only [eval_leaf] at this ⊢
      revert this; cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k₂, x₂, y₂]) <;> simp
  · refine ⟨ad, ?_, had.bdd, fun ρ v => by simp only [eval_leaf]; exact sad ρ v⟩
    rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]; simp only [run, Lynx.Except.ok_bind]; rfl
  · refine diff3_plain resp w₁ w₂ ?_
    rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]; simp only [run, Lynx.Except.ok_bind]

/-- BDDs of a level minus leaves of that level, one level up: unions keep the level of the right leaf. -/
theorem diff3L_left :
    ∀ ok₁ b₁, Bdd ok₁ b₁ → ∀ i, i < M → (∀ t, ok₁ t → ok i t) → ∀ (k : Int) x y, ok i (.tuple #[.integer k, x, y]) →
      Diff3 Val (ok (i + 1)) d cmp b₁ (.tuple #[.integer k, x, y]) := by
  refine Bdd.induction (P := fun ok₁ b₁ => ∀ i, i < M → (∀ t, ok₁ t → ok i t) → ∀ (k : Int) x y,
    ok i (.tuple #[.integer k, x, y]) → Diff3 Val (ok (i + 1)) d cmp b₁ (.tuple #[.integer k, x, y])) ?_ ?_ ?_ ?_
  · intro ok₁ i _ _ k x y h
    exact diff3_plain resp Bdd.top (Bdd.leaf_iff.mpr (mono h)) (d3_top_left _ _ _)
  · intro ok₁ i _ _ k x y h
    exact diff3_plain resp Bdd.bot (Bdd.leaf_iff.mpr (mono h)) (d3_bot_left _ _ _)
  · intro ok₁ k₁ x₁ y₁ h₁ i hi sub k x y h
    exact diff3L_leaves resp mono spec i hi k₁ x₁ y₁ k x y (sub _ h₁) h
  · intro ok₁ hh a₁ c₁ u₁ d₁ isLeaf oka hc hu hd ic iu id i hi sub k x y h₂
    have sub' : ∀ t, Above ok₁ a₁ t → ok i t := fun t ht => sub t ht.1
    have up : ∀ t, ok i t → ok (i + 1) t := fun _ h => mono h
    have wc : Bdd (ok (i + 1)) c₁ := hc.mono fun t ht => mono (sub t ht.1)
    have wd : Bdd (ok (i + 1)) d₁ := hd.mono fun t ht => mono (sub t ht.1)
    have w₂ : Bdd (ok (i + 1)) (.tuple #[.integer k, x, y]) := Bdd.leaf_iff.mpr (mono h₂)
    have w₁ : Bdd (ok (i + 1)) (.tuple #[.integer hh, a₁, c₁, u₁, d₁]) :=
      Bdd.node_iff.mpr ⟨isLeaf, mono (sub _ oka), hc.mono fun t ht => ⟨mono (sub t ht.1), ht.2⟩,
        hu.mono fun t ht => ⟨mono (sub t ht.1), ht.2⟩, hd.mono fun t ht => ⟨mono (sub t ht.1), ht.2⟩⟩
    obtain ⟨k₁, x₁, y₁, rfl⟩ := isLeaf
    classical
    let type : Term := .atom (if d₁ = .atom "bdd_bot" then "none" else "union")
    obtain ⟨res, run, cmpOk⟩ := spec i hi _ _ type (by simp only [type]; split <;> simp [TypeOk]) (sub _ oka) h₂
    obtain ⟨ru, hru, okru, semru⟩ := iu i hi sub' k x y h₂
    rcases cmpOk with ⟨rfl, -⟩ | ⟨rfl, sb⟩ | ⟨ad, au, rfl, had, hau, hau', sad, -, sau, snone⟩ | rfl
    · obtain ⟨hn, runn⟩ := node_new (.tuple #[.integer k₁, x₁, y₁]) c₁ (.atom "bdd_bot") d₁ ⟨k₁, x₁, y₁, rfl⟩ hc
        (Bdd.bot (ok := ok₁)) hd
      have wn : Bdd (ok (i + 1)) (.tuple #[.integer hn, .tuple #[.integer k₁, x₁, y₁], c₁, .atom "bdd_bot", d₁]) :=
        Bdd.node_iff.mpr ⟨⟨k₁, x₁, y₁, rfl⟩, mono (sub _ oka), hc.mono fun t ht => ⟨mono (sub t ht.1), ht.2⟩,
          Bdd.bot, hd.mono fun t ht => ⟨mono (sub t ht.1), ht.2⟩⟩
      obtain ⟨r₂, hr₂, okr₂, semr₂⟩ := diff_ok wn w₂
      obtain ⟨r, hr, okr, semr⟩ := union_ok (okru) (okr₂ _ wn w₂)
      refine ⟨r, ?_, okr _ okru (okr₂ _ wn w₂), fun ρ v => ?_⟩
      · rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
        simp only [eq_bot_atom]
        by_cases e : d₁ = .atom "bdd_bot"
        · simp only [ite_eq_left e, type] at run ⊢; simp [run, hru, runn, hr₂, hr]
        · simp only [ite_eq_right e, type] at run ⊢; simp [run, hru, runn, hr₂, hr]
      · rw [semr ρ (resp ρ v), semru ρ v, semr₂ ρ (resp ρ v)]
        simp only [eval]
        cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k, x, y]) <;> cases eval ρ c₁ <;>
          cases eval ρ u₁ <;> cases eval ρ d₁ <;> rfl
    · obtain ⟨rd, hrd, okrd, semrd⟩ := id i hi sub' k x y h₂
      obtain ⟨r, hr, okr, semr⟩ := union_ok okru okrd
      refine ⟨r, ?_, okr _ okru okrd, fun ρ v => ?_⟩
      · rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
        simp only [eq_bot_atom]
        by_cases e : d₁ = .atom "bdd_bot"
        · simp only [ite_eq_left e, type] at run ⊢; simp [run, hru, hrd, hr]
        · simp only [ite_eq_right e, type] at run ⊢; simp [run, hru, hrd, hr]
      · rw [semr ρ (resp ρ v), semru ρ v, semrd ρ v]
        have := sb ρ v
        simp only [eval_node, eval_leaf]
        revert this
        cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k, x, y]) <;> cases eval ρ c₁ <;>
          cases eval ρ u₁ <;> cases eval ρ d₁ <;> simp
    · obtain ⟨ri, hri, okri, semri⟩ := inter_ok had.bdd wc
      obtain ⟨r₁, hr₁, okr₁, semr₁⟩ := union_ok (okri _ had.bdd wc) okru
      obtain ⟨rd, hrd, okrd, semrd⟩ : Diff3 Val (ok (i + 1)) d cmp d₁ au := by
        by_cases e : d₁ = .atom "bdd_bot"
        · subst e; exact diff3_plain resp Bdd.bot hau.bdd (d3_bot_left _ _ _)
        · rcases hau' (by simp [type, e]) with rfl | ⟨k', x', y', rfl, okau⟩
          · exact diff3_plain resp wd Bdd.bot (d3_atom_right _ wd _ _)
          · exact id i hi sub' k' x' y' okau
      obtain ⟨r, hr, okr, semr⟩ := union_ok (okr₁ _ (okri _ had.bdd wc) okru) okrd
      refine ⟨r, ?_, okr _ (okr₁ _ (okri _ had.bdd wc) okru) okrd, fun ρ v => ?_⟩
      · rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
        simp only [eq_bot_atom]
        by_cases e : d₁ = .atom "bdd_bot"
        · simp only [ite_eq_left e, type] at run ⊢; simp [run, hri, hru, hr₁, hrd, hr]
        · simp only [ite_eq_right e, type] at run ⊢; simp [run, hri, hru, hr₁, hrd, hr]
      · rw [semr ρ (resp ρ v), semr₁ ρ (resp ρ v), semri ρ (resp ρ v), semru ρ v, semrd ρ v, sad ρ v]
        simp only [eval_node, eval_leaf]
        by_cases e : d₁ = .atom "bdd_bot"
        · have := snone (by simp [type, e])
          subst this e
          try simp only [eval]
          cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k, x, y]) <;> cases eval ρ c₁ <;>
            cases eval ρ u₁ <;> rfl
        · rw [sau (by simp [type, e]) ρ v]
          cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k, x, y]) <;> cases eval ρ c₁ <;>
            cases eval ρ u₁ <;> cases eval ρ d₁ <;> rfl
    · refine diff3_plain resp w₁ w₂ ?_
      rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
      simp only [eq_bot_atom]
      by_cases e : d₁ = .atom "bdd_bot"
      · simp only [ite_eq_left e, type] at run ⊢; simp [run]
      · simp only [ite_eq_right e, type] at run ⊢; simp [run]

/-- `bdd_difference/3` subtracts BDDs exactly, climbing at most as many levels as the size of its second BDD, whatever
its first BDD is, for the valuations its leaf comparisons are right about. -/
theorem diff3L_ok :
    ∀ ok₂ b₂, Bdd ok₂ b₂ → ∀ i, i + sizeOf b₂ ≤ M → (∀ t, ok₂ t → ok i t) → ∀ b₁, Bdd (ok i) b₁ →
      Diff3 Val (ok (i + sizeOf b₂)) d cmp b₁ b₂ := by
  have lift : ∀ {i j : Nat} {b : Term}, i ≤ j → Bdd (ok i) b → Bdd (ok j) b :=
    fun {i j b} le w => w.mono fun t h => (okL_le (ok := ok) mono (i := i) (j := j) (t := t) le h : ok j t)
  refine Bdd.induction (P := fun ok₂ b₂ => ∀ i, i + sizeOf b₂ ≤ M → (∀ t, ok₂ t → ok i t) → ∀ b₁, Bdd (ok i) b₁ →
    Diff3 Val (ok (i + sizeOf b₂)) d cmp b₁ b₂) ?_ ?_ ?_ ?_
  · intro ok₂ i _ _ b₁ w₁
    exact diff3_plain resp (lift (by omega) w₁) Bdd.top (d3_atom_right _ w₁ _ _)
  · intro ok₂ i _ _ b₁ w₁
    exact diff3_plain resp (lift (by omega) w₁) Bdd.bot (d3_atom_right _ w₁ _ _)
  · intro ok₂ k x y h i hi sub b₁ w₁
    have one : 1 ≤ sizeOf (Term.tuple #[.integer k, x, y]) := by simp
    obtain ⟨r, hr, okr, semr⟩ := diff3L_left resp mono spec (ok i) b₁ w₁ i (by omega) (fun _ h => h) k x y (sub _ h)
    exact ⟨r, hr, lift (by omega) okr, semr⟩
  · intro ok₂ hh a₂ c₂ u₂ d₂ isLeaf oka hc hu hd ic iu id i hi sub b₁ w₁
    have hsz : sizeOf c₂ + sizeOf u₂ + sizeOf d₂ + 1 ≤ sizeOf (Term.tuple #[.integer hh, a₂, c₂, u₂, d₂]) := by
      simp; omega
    generalize sizeOf (Term.tuple #[.integer hh, a₂, c₂, u₂, d₂]) = sn at hsz hi ⊢
    generalize sizeOf c₂ = sc at hsz ic
    generalize sizeOf u₂ = su at hsz iu
    generalize sizeOf d₂ = sd at hsz id
    have sub' : ∀ {j}, i ≤ j → ∀ t, Above ok₂ a₂ t → ok j t := fun le t ht => okL_le mono le (sub t ht.1)
    have w₂ : Bdd (ok i) (.tuple #[.integer hh, a₂, c₂, u₂, d₂]) :=
      Bdd.node_iff.mpr ⟨isLeaf, sub _ oka, hc.mono fun t ht => ⟨sub t ht.1, ht.2⟩,
        hu.mono fun t ht => ⟨sub t ht.1, ht.2⟩, hd.mono fun t ht => ⟨sub t ht.1, ht.2⟩⟩
    have plain : Elixir.Module.Types.Descr.«bdd_difference/3» d b₁ (.tuple #[.integer hh, a₂, c₂, u₂, d₂]) cmp =
        Elixir.Module.Types.Descr.«bdd_difference/2» b₁ (.tuple #[.integer hh, a₂, c₂, u₂, d₂]) →
        Diff3 Val (ok (i + sn)) d cmp b₁ (.tuple #[.integer hh, a₂, c₂, u₂, d₂]) :=
      fun run => diff3_plain resp (lift (by omega) w₁) (lift (by omega) w₂) run
    obtain ⟨k₂, x₂, y₂, rfl⟩ := isLeaf
    rcases w₁.shape with rfl | rfl | ⟨k₁, x₁, y₁, rfl⟩ | ⟨h₁, l₁, c₁, u₁, d₁, rfl⟩
    · exact plain (d3_top_left _ _ _)
    · exact plain (d3_bot_left _ _ _)
    rotate_left
    · exact plain (by rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def])
    have h₁ : ok i (.tuple #[.integer k₁, x₁, y₁]) := Bdd.leaf_iff.mp w₁
    classical
    let type : Term := .atom (if c₂ = .atom "bdd_top" then "none" else "intersection")
    obtain ⟨res, run, cmpOk⟩ := spec i (by omega) _ _ type (by simp only [type]; split <;> simp [TypeOk]) h₁
      (sub _ oka)
    rcases cmpOk with ⟨rfl, dj⟩ | ⟨rfl, sb⟩ | ⟨ad, ai, rfl, had, hai, -, sad, sai, -, snone⟩ | rfl
    · obtain ⟨r₁, hr₁, okr₁, semr₁⟩ := id i (by omega) (sub' (Nat.le_refl _)) _ w₁
      obtain ⟨r, hr, okr, semr⟩ := iu (i + sd) (by omega) (sub' (by omega)) _ okr₁
      refine ⟨r, ?_, lift (by omega) okr, fun ρ v => ?_⟩
      · rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
        simp only [eq_top_atom]
        by_cases e : c₂ = .atom "bdd_top"
        · simp only [ite_eq_left e, type] at run ⊢; simp [run, hr₁, hr]
        · simp only [ite_eq_right e, type] at run ⊢; simp [run, hr₁, hr]
      · rw [semr ρ v, semr₁ ρ v]
        have := dj ρ v
        simp only [eval_node, eval_leaf] at this ⊢
        revert this
        cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k₂, x₂, y₂]) <;> cases eval ρ c₂ <;>
          cases eval ρ u₂ <;> cases eval ρ d₂ <;> simp
    · obtain ⟨r₁, hr₁, okr₁, semr₁⟩ := ic i (by omega) (sub' (Nat.le_refl _)) _ w₁
      obtain ⟨r, hr, okr, semr⟩ := iu (i + sc) (by omega) (sub' (by omega)) _ okr₁
      refine ⟨r, ?_, lift (by omega) okr, fun ρ v => ?_⟩
      · rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
        simp only [eq_top_atom]
        by_cases e : c₂ = .atom "bdd_top"
        · simp only [ite_eq_left e, type] at run ⊢; simp [run, hr₁, hr]
        · simp only [ite_eq_right e, type] at run ⊢; simp [run, hr₁, hr]
      · rw [semr ρ v, semr₁ ρ v]
        have := sb ρ v
        simp only [eval_node, eval_leaf] at this ⊢
        revert this
        cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k₂, x₂, y₂]) <;> cases eval ρ c₂ <;>
          cases eval ρ u₂ <;> cases eval ρ d₂ <;> simp
    · obtain ⟨r₁, hr₁, okr₁, semr₁⟩ := id (i + 1) (by omega) (sub' (by omega)) _ had.bdd
      obtain ⟨r₂, hr₂, okr₂, semr₂⟩ := iu (i + 1 + sd) (by omega) (sub' (by omega)) _ okr₁
      obtain ⟨r₃, hr₃, okr₃, semr₃⟩ := ic (i + 1) (by omega) (sub' (by omega)) _ hai.bdd
      obtain ⟨r₄, hr₄, okr₄, semr₄⟩ := iu (i + 1 + sc) (by omega) (sub' (by omega)) _ okr₃
      have o₂ := lift (j := i + sn) (by omega) okr₂
      have o₄ := lift (j := i + sn) (by omega) okr₄
      obtain ⟨r, hr, okr, semr⟩ := union_ok o₂ o₄
      refine ⟨r, ?_, okr _ o₂ o₄, fun ρ v => ?_⟩
      · rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
        simp only [eq_top_atom]
        by_cases e : c₂ = .atom "bdd_top"
        · simp only [ite_eq_left e, type] at run ⊢; simp [run, hr₁, hr₂, hr₃, hr₄, hr]
        · simp only [ite_eq_right e, type] at run ⊢; simp [run, hr₁, hr₂, hr₃, hr₄, hr]
      · rw [semr ρ (resp ρ v), semr₂ ρ v, semr₁ ρ v, semr₄ ρ v, semr₃ ρ v, sad ρ v]
        simp only [eval_node, eval_leaf]
        by_cases e : c₂ = .atom "bdd_top"
        · have := snone (by simp [type, e])
          subst this e
          simp only [eval]
          cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k₂, x₂, y₂]) <;>
            cases eval ρ u₂ <;> cases eval ρ d₂ <;> rfl
        · rw [sai (by simp [type, e]) ρ v]
          cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k₂, x₂, y₂]) <;> cases eval ρ c₂ <;>
            cases eval ρ u₂ <;> cases eval ρ d₂ <;> rfl
    · refine plain ?_
      rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
      simp only [eq_top_atom]
      by_cases e : c₂ = .atom "bdd_top"
      · simp only [ite_eq_left e, type] at run ⊢; simp [run]
      · simp only [ite_eq_right e, type] at run ⊢; simp [run]

end

end Elixir.STTDescrProofsTest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

theorem sizeOf_le_foldr {l : List Term} {x : Term} (mx : x ∈ l) : sizeOf x ≤ (l.map sizeOf).foldr max 0 := by
  induction l with
  | nil => cases mx
  | cons y l ih =>
    rcases List.mem_cons.mp mx with rfl | mx
    · exact Nat.le_max_left _ _
    · have := ih mx; simp only [List.map_cons, List.foldr_cons]; omega

/-- BDDs under the deep invariant with literals in `L` have a bounded size, so the levels `bdd_difference/3` climbs on
them (`diff3L_ok`) are bounded uniformly. -/
theorem hashD_bdd_size (N : Nat) (L : List Term) :
    ∃ M, ∀ {ok : Term → Prop} {b : Term}, Bdd ok b → HashD N (· ∈ L) b → sizeOf b ≤ M :=
  ⟨((bdds N L).map sizeOf).foldr max 0, fun wb hb => sizeOf_le_foldr (mem_bdds_of_hashD wb hb)⟩

end Elixir.STTDescrProofsTest.Nest
