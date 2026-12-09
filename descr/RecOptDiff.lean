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

omit ef hKe in
theorem fieldN_up {name : String} {x : Term} (h : FieldC FunTop (TField Ein) (LF Ein) (MField TN) name x) :
    FieldC FunTop (TField Ty) (LF Ty) (MField Ty) name x :=
  h.monoF id (OField.mono fun _ h => TLit.mono (fun _ h => inty h) h)
    (fun h => h.mono fun _ h => LLit.mono (fun _ h => inty h) h)
    (OField.mono fun _ h => MLit.mono (fun _ h => tn_ty gc h) h)

/-- Optimized differences of fields without map literals: list differences call the operations of the literal
elements, tuple differences and map differences of top fields call none. -/
theorem ff_opt_diff (oa : ∀ S, OptAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) {name : String} {x y : Term}
    (fx : FieldC FunTop (TField Ein) (LF Ein) (MField TN) name x)
    (fy : FieldC FunTop (TField Ein) (LF Ein) (MField TN) name y)
    (S : List (Term × Term)) {m : Nat} (hm : Ke + 3 ≤ m) :
    ∃ w, Elixir.Module.Types.Descr.«opt_difference/4» (D m) (.atom name) x y (.map S) = .ok w ∧
      (kept (.atom name, w) = Bool.true → FieldC FunTop (TField Ty) (LF Ty) (MField TN) name w) ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (keptO name w) p = (dn name (some x) p && !dn name (some y) p) := by
  have hK := gc.hK
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show Ke + 2 + 1 ≤ m by omega)
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨w, run, k, sem⟩ := fieldC_diff (groupOps gc 1) gc.fn.ops (m := n + 1) (by omega)
      (fieldN_up gc inty fx) (fieldN_up gc inty fy)
    exact ⟨w, by rw [opt_diff4_eq _ (Or.inl rfl)]; exact run, fun kw => fieldC_nomap (k kw).1 (by decide), sem⟩
  · obtain ⟨w, run, k, sem⟩ := fieldC_diff (groupOps gc 1) gc.fn.ops (m := n + 1) (by omega)
      (fieldN_up gc inty fx) (fieldN_up gc inty fy)
    exact ⟨w, by rw [opt_diff4_eq _ (Or.inr (Or.inl rfl))]; exact run, fun kw => fieldC_nomap (k kw).1 (by decide), sem⟩
  · obtain ⟨w, run, k, sem⟩ := fieldC_diff (groupOps gc 1) gc.fn.ops (m := n + 1) (by omega)
      (fieldN_up gc inty fx) (fieldN_up gc inty fy)
    exact ⟨w, by rw [opt_diff4_eq _ (Or.inr (Or.inr rfl))]; exact run, fun kw => fieldC_nomap (k kw).1 (by decide), sem⟩
  · have wx := fieldC_list (fieldN_up gc inty fx)
    have wy := fieldC_list (fieldN_up gc inty fy)
    obtain ⟨w, run, fw, sem⟩ := nl_opt_diff ef inty (P := LLit Ein) id (m := n + 1) (by omega)
      (fieldC_list fx) (fieldC_list fy) S (fun _ _ S' _ _ _ => oa S')
    refine ⟨w, run, fun _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩))), fun p ok => ?_⟩
    obtain ⟨v, lv, hv⟩ := ok.2.2.1 rfl
    cases k : kept (.atom "list", w)
    · rw [keptO_false k, dn_none, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv, ← sem v lv,
        dropped_bdd (by rw [kept_name]; exact k) (lf_nz fw), nl_dL_bot]
    · rw [keptO_true k, dn_listL (tyBase gc) fw hv, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv,
        sem v lv]
  · have tx := fieldC_tuple (fieldN_up gc inty fx)
    have ty := fieldC_tuple (fieldN_up gc inty fy)
    obtain ⟨w, run, fw, sem⟩ := opt_tuple_diff_val ef (show Ke ≤ n by omega) tx ty
    refine ⟨w, by simpa [Elixir.Module.Types.Descr.«opt_difference/4»] using run,
      fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩)))), fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.1 rfl
    cases k : kept (.atom "tuple", w)
    · rw [keptO_false k, dn_none, dn_tupleT hv, dn_tupleT hv, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (tfield_nz fw), denTF_bot]
    · rw [keptO_true k, dn_tupleT hv, dn_tupleT hv, dn_tupleT hv, sem]
  · obtain ⟨w, run, k, d⟩ := tn_opt_diff gc ef (fieldC_map fx) (fieldC_map fy) S (show Ke ≤ n by omega)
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
  obtain ⟨O, fold, kO, fO, semO⟩ := diff_gen2 (Fc := FieldC FunTop (TField Ty) (LF Ty) (MField TN)) sA.keys
    (fun name x hx => (sA.fields name x hx).monoF id (OField.mono fun _ h => TLit.mono (fun _ h => inty h) h)
      (fun h => h.mono fun _ h => LLit.mono (fun _ h => inty h) h) mftop_tn) n' (optDFn (.map S))
    (fun q x y => Elixir.Module.Types.Descr.«opt_difference/4» (D n') q x y (.map S)) sB.keys
    (fun q x y => by
      rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_difference/3-anonymous-0-/3».pure]
      simp only [Elixir.Module.Types.Descr.«-opt_difference/3-anonymous-0-/4»])
    (fun name x y hx hy => ff_opt_diff gc ef hKe inty oa ((sA.fields name x hx).monoF id id id mftop_tn)
      ((sB.fields name y hy).monoF id id id mftop_tn) S (m := n') (by omega))
  refine ⟨.map O, ResC2.resC (fun h => tn_ty gc h) (Or.inr ⟨O, rfl, ⟨kO, fO⟩⟩), ?_, fun w => ?_⟩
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

/-- Classes indexed by levels that grow with the level grow along any climb. -/
theorem okL_le {ok : Nat → Term → Prop} (mono : ∀ {i t}, ok i t → ok (i + 1) t) {i j : Nat} {t : Term} (le : i ≤ j)
    (h : ok i t) : ok j t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  induction k with
  | zero => exact h
  | succ k ih => exact mono (ih (by omega))

end Elixir.STTDescrProofsTest
