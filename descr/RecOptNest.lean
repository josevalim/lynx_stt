module

public import Erlang.program
public import RecOpt

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Optimized unions and intersections of nested types over a recursive group, whose map fields may have literals:
their walks only call the same operation on literal elements, so each closes on its own, by induction on the nesting
depth, at every seen set. -/

/-- Types whose literals hold elements of `Ein`: the top type, the nodes, and maps over fields of `Ein`. -/
def XC2 (Nd : List Term) (Ein Em : Term → Prop) (x : Term) : Prop :=
  x = .atom "term" ∨ x ∈ Nd ∨ ∃ M, x = .map M ∧ DescrC FunTop (TField Ein) (LF Ein) (MField Em) M

/-- Types whose literals hold elements of `Ein`. -/
abbrev XC (Nd : List Term) (Ein : Term → Prop) : Term → Prop := XC2 Nd Ein Ein

/-- Fields of maps whose tuple and list literals hold elements of `Ein` and whose map literals hold elements of
`Em`. -/
abbrev XF2 (Ein Em : Term → Prop) : String → Term → Prop := FieldC FunTop (TField Ein) (LF Ein) (MField Em)

theorem descrX2_mono {E E' Em Em' : Term → Prop} (sub : ∀ {a}, E a → E' a) (subm : ∀ {a}, Em a → Em' a)
    {M : List (Term × Term)} (sM : DescrC FunTop (TField E) (LF E) (MField Em) M) :
    DescrC FunTop (TField E') (LF E') (MField Em') M :=
  sM.monoF id (OField.mono fun _ h => TLit.mono (fun _ h => sub h) h)
    (fun h => h.mono fun _ h => LLit.mono (fun _ h => sub h) h) (OField.mono fun _ h => MLit.mono (fun _ h => subm h) h)

theorem xf2_up {Ein Em Ty Tm : Term → Prop} (inty : ∀ {a}, Ein a → Ty a) (inm : ∀ {a}, Em a → Tm a) {name : String}
    {x : Term} (h : XF2 Ein Em name x) : FieldC FunTop (TField Ty) (LF Ty) (MField Tm) name x :=
  h.monoF id (OField.mono fun _ h => TLit.mono (fun _ h => inty h) h)
    (fun h => h.mono fun _ h => LLit.mono (fun _ h => inty h) h) (OField.mono fun _ h => MLit.mono (fun _ h => inm h) h)

/-- Fields of maps whose literals hold elements of `Ein`. -/
abbrev XF (Ein : Term → Prop) : String → Term → Prop := FieldC FunTop (TField Ein) (LF Ein) (MField Ein)

theorem OptIAt.restrict {A B E A' B' E' : Term → Prop} {V : Type} {den : Term → V → Prop} {K K' : Nat}
    {S : List (Term × Term)} (oa : OptIAt A B E V den K S) (ha : ∀ {a}, A' a → A a) (hb : ∀ {b}, B' b → B b)
    (he : ∀ {c}, E c → E' c) (le : K ≤ K') : OptIAt A' B' E' V den K' S where
  opt_inter := fun {a b m} pa pb hm => let ⟨c, hc, run, sem⟩ := oa.opt_inter (ha pa) (hb pb) (by omega)
    ⟨c, he hc, run, sem⟩

theorem OptUAt.restrict {A B E A' B' E' : Term → Prop} {V : Type} {den : Term → V → Prop} {K K' : Nat}
    {S : List (Term × Term)} (oa : OptUAt A B E V den K S) (ha : ∀ {a}, A' a → A a) (hb : ∀ {b}, B' b → B b)
    (he : ∀ {c}, E c → E' c) (le : K ≤ K') : OptUAt A' B' E' V den K' S where
  opt_union := fun {a b m} pa pb hm => let ⟨c, hc, run, sem⟩ := oa.opt_union (ha pa) (hb pb) (by omega)
    ⟨c, he hc, run, sem⟩

theorem FuseAt.restrict {Ein E Ein' : Term → Prop} {V : Type} {den : Term → V → Prop} {K K' : Nat}
    (fu : FuseAt Ein E V den K) (ha : ∀ {a}, Ein' a → Ein a) (le : K ≤ K') : FuseAt Ein' E V den K' where
  fuse := fun {_ _} n {_} pa pb ne hm => fu.fuse n (ha pa) pb ne (by omega)

theorem xf_up {Ein Ty : Term → Prop} (inty : ∀ {a}, Ein a → Ty a) {name : String} {x : Term} (h : XF Ein name x) :
    FieldC FunTop (TField Ty) (LF Ty) (MField Ty) name x :=
  h.monoF id (OField.mono fun _ h => TLit.mono (fun _ h => inty h) h)
    (fun h => h.mono fun _ h => LLit.mono (fun _ h => inty h) h) (OField.mono fun _ h => MLit.mono (fun _ h => inty h) h)

theorem descrX_mono {Ein Ein' : Term → Prop} (sub : ∀ {a}, Ein a → Ein' a) {M : List (Term × Term)}
    (sM : DescrC FunTop (TField Ein) (LF Ein) (MField Ein) M) : DescrC FunTop (TField Ein') (LF Ein') (MField Ein') M :=
  ⟨sM.keys, fun name x hx => xf_up sub (sM.fields name x hx)⟩

theorem XC.mono {Nd : List Term} {Ein Ein' : Term → Prop} (sub : ∀ {a}, Ein a → Ein' a) {x : Term}
    (h : XC Nd Ein x) : XC Nd Ein' x := by
  rcases h with h | h | ⟨M, rfl, sM⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨M, rfl, descrX_mono sub sM⟩)


/-! Optimized intersections and unions of fields over elements whose own operations run at every seen set. -/

section
variable {Nd : List Term} {Ty Ein : Term → Prop} {exp : Term → Term} {K Ke : Nat}
  (gc : GClass FunTop Nd Ty exp K) (ef : OptBase Ty GW (gdw Ty Nd exp) Ke) (hKe : K + 3 ≤ Ke)
  (inty : ∀ {a}, Ein a → Ty a)
include gc ef hKe inty

omit ef hKe inty in
theorem trm_den {Tm : Term → Prop} (tmty : ∀ {a}, Tm a → Ty a) {z : Term} (hz : MField Tm z) (w : MW GW) :
    denMF Tm (gdw Ty Nd exp) z w = denMF Ty (gdw Ty Nd exp) z w :=
  denMF_sub (fun _ h => tmty h) (lit_ty gc) hz w

/-- Optimized intersections of fields whose tuple and list literals hold elements of `Ein` and whose map literals hold
elements of `Em`, over element operations that run at every seen set, with the map literals' results in `Tm`. -/
theorem xf_opt_inter2 {Em Tm : Term → Prop} (efm : OptBase Tm GW (gdw Ty Nd exp) Ke) (inm : ∀ {a}, Em a → Tm a)
    (tmty : ∀ {a}, Tm a → Ty a) (tinm : Em (.atom "term")) (ninm : Em (.map []))
    (oi : ∀ S, OptIAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) (oim : ∀ S, OptIAt Em Em Tm GW (gdw Ty Nd exp) Ke S)
    {name : String} {x y : Term}
    (fx : XF2 Ein Em name x) (fy : XF2 Ein Em name y) (S : List (Term × Term)) {m : Nat} (hm : Ke + 3 ≤ m) :
    ∃ w, Elixir.Module.Types.Descr.«opt_intersection/4» (D m) (.atom name) x y (.map S) = .ok w ∧
      (kept (.atom name, w) = Bool.true → FieldC FunTop (TField Ty) (LF Ty) (MField Tm) name w) ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (keptO name w) p = (dn name (some x) p && dn name (some y) p) := by
  have hK := gc.hK
  have up := fun {name x} (h : XF2 Ein Em name x) => xf2_up (Ty := Ty) (Tm := Ty) inty (fun h => tmty (inm h)) h
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨w, run, k, sem⟩ := fieldC_inter (groupOps gc 1) gc.fn.ops (m := m) (by omega) (up fx) (up fy)
    exact ⟨w, by rw [opt_inter4_eq _ (Or.inl rfl)]; exact run, fun kw => fieldC_nomap (k kw).1 (by decide), sem⟩
  · obtain ⟨w, run, k, sem⟩ := fieldC_inter (groupOps gc 1) gc.fn.ops (m := m) (by omega) (up fx) (up fy)
    exact ⟨w, by rw [opt_inter4_eq _ (Or.inr (Or.inl rfl))]; exact run, fun kw => fieldC_nomap (k kw).1 (by decide),
      sem⟩
  · obtain ⟨w, run, k, sem⟩ := fieldC_inter (groupOps gc 1) gc.fn.ops (m := m) (by omega) (up fx) (up fy)
    exact ⟨w, by rw [opt_inter4_eq _ (Or.inr (Or.inr rfl))]; exact run, fun kw => fieldC_nomap (k kw).1 (by decide),
      sem⟩
  · have wx := fieldC_list (up fx)
    have wy := fieldC_list (up fy)
    obtain ⟨w, run, fw, sem⟩ := nl_opt_inter ef inty (P := LLit Ein) id (m := m) (by omega)
      (fieldC_list fx) (fieldC_list fy) S (fun _ _ S' _ _ _ => oi S')
    refine ⟨w, run, fun _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩))), fun p ok => ?_⟩
    obtain ⟨v, lv, hv⟩ := ok.2.2.1 rfl
    cases k : kept (.atom "list", w)
    · rw [keptO_false k, dn_none, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv, ← sem v lv,
        dropped_bdd (by rw [kept_name]; exact k) (lf_nz fw), nl_dL_bot]
    · rw [keptO_true k, dn_listL (tyBase gc) fw hv, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv,
        sem v lv]
  · obtain ⟨w, run, fw, sem⟩ := opt_tuple_inter_val ef inty (P := TLit Ein) id hm
      (fieldC_tuple fx) (fieldC_tuple fy) S (fun _ _ S' _ _ _ => oi S')
    refine ⟨w, by simpa [Elixir.Module.Types.Descr.«opt_intersection/4»] using run,
      fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩)))), fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.1 rfl
    cases k : kept (.atom "tuple", w)
    · rw [keptO_false k, dn_none, dn_tupleT hv, dn_tupleT hv, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (tfield_nz fw), denTF_bot]
    · rw [keptO_true k, dn_tupleT hv, dn_tupleT hv, dn_tupleT hv, sem]
  · have mx := OField.mono (fun _ h => MLit.mono (fun _ h => inm h) h) (fieldC_map fx)
    have my := OField.mono (fun _ h => MLit.mono (fun _ h => inm h) h) (fieldC_map fy)
    obtain ⟨w, run, fw, sem⟩ := opt_map_inter_val efm inm tinm ninm hm (fieldC_map fx) (fieldC_map fy) S
      (fun _ _ S' _ _ _ => oim S')
    refine ⟨w, by simpa [Elixir.Module.Types.Descr.«opt_intersection/4»] using run,
      fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, fw⟩)))), fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.2.1 rfl
    cases k : kept (.atom "map", w)
    · rw [keptO_false k, dn_none, dn_mapW hv, dn_mapW hv, ← trm_den gc tmty mx, ← trm_den gc tmty my, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (mfield_nz fw), denMF_bot]
    · rw [keptO_true k, dn_mapW hv, dn_mapW hv, dn_mapW hv, ← trm_den gc tmty mx, ← trm_den gc tmty my,
        ← trm_den gc tmty fw, sem]

/-- Optimized unions of fields whose tuple and list literals hold elements of `Ein` and whose map literals hold
elements of `Em`, over element operations that run at every seen set, with the map literals' results in `Tm`. -/
theorem xf_opt_union2 {Em Tm : Term → Prop} (efm : OptBase Tm GW (gdw Ty Nd exp) Ke) (inm : ∀ {a}, Em a → Tm a)
    (tmty : ∀ {a}, Tm a → Ty a) (fu : FuseAt Ein Ty GW (gdw Ty Nd exp) Ke)
    (oum : ∀ S, OptUAt Em Em Tm GW (gdw Ty Nd exp) Ke S)
    {name : String} {x y : Term}
    (fx : XF2 Ein Em name x) (fy : XF2 Ein Em name y) (S : List (Term × Term)) {m : Nat} (hm : Ke + 3 ≤ m) :
    ∃ u, Elixir.Module.Types.Descr.«opt_union/4» (D m) (.atom name) x y (.map S) = .ok u ∧
      FieldC FunTop (TField Ty) (LF Ty) (MField Tm) name u ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (some u) p = (dn name (some x) p || dn name (some y) p) := by
  have hK := gc.hK
  have up := fun {name x} (h : XF2 Ein Em name x) => xf2_up (Ty := Ty) (Tm := Ty) inty (fun h => tmty (inm h)) h
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨w, run, fw, sem, -⟩ := fieldC_union (groupOps gc 1) gc.fn.ops (m := m) (by omega) (up fx) (up fy)
    exact ⟨w, by rw [opt_union4_eq _ (Or.inl rfl)]; exact run, fieldC_nomap fw (by decide), sem⟩
  · obtain ⟨w, run, fw, sem, -⟩ := fieldC_union (groupOps gc 1) gc.fn.ops (m := m) (by omega) (up fx) (up fy)
    exact ⟨w, by rw [opt_union4_eq _ (Or.inr (Or.inl rfl))]; exact run, fieldC_nomap fw (by decide), sem⟩
  · obtain ⟨w, run, fw, sem, -⟩ := fieldC_union (groupOps gc 1) gc.fn.ops (m := m) (by omega) (up fx) (up fy)
    exact ⟨w, by rw [opt_union4_eq _ (Or.inr (Or.inr (Or.inl rfl)))]; exact run, fieldC_nomap fw (by decide), sem⟩
  · have wx := fieldC_list (up fx)
    have wy := fieldC_list (up fy)
    obtain ⟨w, run, fw, sem, -⟩ := nl_opt_union ef wx wy
    refine ⟨w, run _ _, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩))), fun p ok => ?_⟩
    obtain ⟨v, -, hv⟩ := ok.2.2.1 rfl
    rw [dn_listL (tyBase gc) fw hv, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv, sem]
  · obtain ⟨w, run, fw, sem⟩ := opt_tuple_union_sem ef inty fu (m := m) (by omega)
      (fieldC_tuple fx) (fieldC_tuple fy)
    refine ⟨w, by simpa [Elixir.Module.Types.Descr.«opt_union/4»] using run,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩)))), fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.1 rfl
    rw [dn_tupleT hv, dn_tupleT hv, dn_tupleT hv, sem]
  · have mx := OField.mono (fun _ h => MLit.mono (fun _ h => inm h) h) (fieldC_map fx)
    have my := OField.mono (fun _ h => MLit.mono (fun _ h => inm h) h) (fieldC_map fy)
    obtain ⟨w, run, fw, -, sem⟩ := opt_map_union_sem efm inm (m := m) (by omega) (fieldC_map fx) (fieldC_map fy) S
      (fun _ _ S' _ _ _ => oum S')
    refine ⟨w, by simpa [Elixir.Module.Types.Descr.«opt_union/4»] using run,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, fw⟩)))), fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.2.1 rfl
    rw [dn_mapW hv, dn_mapW hv, dn_mapW hv, ← trm_den gc tmty mx, ← trm_den gc tmty my, ← trm_den gc tmty fw, sem]

/-- Optimized intersections of fields over elements whose optimized intersections run at every seen set. -/
theorem xf_opt_inter (tin : Ein (.atom "term")) (nin : Ein (.map []))
    (oi : ∀ S, OptIAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) {name : String} {x y : Term}
    (fx : XF Ein name x) (fy : XF Ein name y) (S : List (Term × Term)) {m : Nat} (hm : Ke + 3 ≤ m) :
    ∃ w, Elixir.Module.Types.Descr.«opt_intersection/4» (D m) (.atom name) x y (.map S) = .ok w ∧
      (kept (.atom name, w) = Bool.true → FieldC FunTop (TField Ty) (LF Ty) (MField Ty) name w) ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (keptO name w) p = (dn name (some x) p && dn name (some y) p) := by
  have hK := gc.hK
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨w, run, k, sem⟩ := fieldC_inter (groupOps gc 1) gc.fn.ops (m := m) (by omega)
      (xf_up inty fx) (xf_up inty fy)
    exact ⟨w, by rw [opt_inter4_eq _ (Or.inl rfl)]; exact run, fun kw => (k kw).1, sem⟩
  · obtain ⟨w, run, k, sem⟩ := fieldC_inter (groupOps gc 1) gc.fn.ops (m := m) (by omega)
      (xf_up inty fx) (xf_up inty fy)
    exact ⟨w, by rw [opt_inter4_eq _ (Or.inr (Or.inl rfl))]; exact run, fun kw => (k kw).1, sem⟩
  · obtain ⟨w, run, k, sem⟩ := fieldC_inter (groupOps gc 1) gc.fn.ops (m := m) (by omega)
      (xf_up inty fx) (xf_up inty fy)
    exact ⟨w, by rw [opt_inter4_eq _ (Or.inr (Or.inr rfl))]; exact run, fun kw => (k kw).1, sem⟩
  · have wx := fieldC_list (xf_up inty fx)
    have wy := fieldC_list (xf_up inty fy)
    obtain ⟨w, run, fw, sem⟩ := nl_opt_inter ef inty (P := LLit Ein) id (m := m) (by omega)
      (fieldC_list fx) (fieldC_list fy) S (fun _ _ S' _ _ _ => oi S')
    refine ⟨w, run, fun _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩))), fun p ok => ?_⟩
    obtain ⟨v, lv, hv⟩ := ok.2.2.1 rfl
    cases k : kept (.atom "list", w)
    · rw [keptO_false k, dn_none, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv, ← sem v lv,
        dropped_bdd (by rw [kept_name]; exact k) (lf_nz fw), nl_dL_bot]
    · rw [keptO_true k, dn_listL (tyBase gc) fw hv, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv,
        sem v lv]
  · obtain ⟨w, run, fw, sem⟩ := opt_tuple_inter_val ef inty (P := TLit Ein) id hm
      (fieldC_tuple fx) (fieldC_tuple fy) S (fun _ _ S' _ _ _ => oi S')
    refine ⟨w, by simpa [Elixir.Module.Types.Descr.«opt_intersection/4»] using run,
      fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩)))), fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.1 rfl
    cases k : kept (.atom "tuple", w)
    · rw [keptO_false k, dn_none, dn_tupleT hv, dn_tupleT hv, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (tfield_nz fw), denTF_bot]
    · rw [keptO_true k, dn_tupleT hv, dn_tupleT hv, dn_tupleT hv, sem]
  · obtain ⟨w, run, fw, sem⟩ := opt_map_inter_val ef inty tin nin hm (fieldC_map fx) (fieldC_map fy) S
      (fun _ _ S' _ _ _ => oi S')
    refine ⟨w, by simpa [Elixir.Module.Types.Descr.«opt_intersection/4»] using run,
      fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, fw⟩)))), fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.2.1 rfl
    cases k : kept (.atom "map", w)
    · rw [keptO_false k, dn_none, dn_mapW hv, dn_mapW hv, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (mfield_nz fw), denMF_bot]
    · rw [keptO_true k, dn_mapW hv, dn_mapW hv, dn_mapW hv, sem]

/-- Optimized unions of fields over elements whose optimized unions run at every seen set, and which fuse. -/
theorem xf_opt_union (fu : FuseAt Ein Ty GW (gdw Ty Nd exp) Ke)
    (ou : ∀ S, OptUAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) {name : String} {x y : Term}
    (fx : XF Ein name x) (fy : XF Ein name y) (S : List (Term × Term)) {m : Nat} (hm : Ke + 3 ≤ m) :
    ∃ u, Elixir.Module.Types.Descr.«opt_union/4» (D m) (.atom name) x y (.map S) = .ok u ∧
      FieldC FunTop (TField Ty) (LF Ty) (MField Ty) name u ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (some u) p = (dn name (some x) p || dn name (some y) p) := by
  have hK := gc.hK
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨w, run, fw, sem, -⟩ := fieldC_union (groupOps gc 1) gc.fn.ops (m := m) (by omega)
      (xf_up inty fx) (xf_up inty fy)
    exact ⟨w, by rw [opt_union4_eq _ (Or.inl rfl)]; exact run, fw, sem⟩
  · obtain ⟨w, run, fw, sem, -⟩ := fieldC_union (groupOps gc 1) gc.fn.ops (m := m) (by omega)
      (xf_up inty fx) (xf_up inty fy)
    exact ⟨w, by rw [opt_union4_eq _ (Or.inr (Or.inl rfl))]; exact run, fw, sem⟩
  · obtain ⟨w, run, fw, sem, -⟩ := fieldC_union (groupOps gc 1) gc.fn.ops (m := m) (by omega)
      (xf_up inty fx) (xf_up inty fy)
    exact ⟨w, by rw [opt_union4_eq _ (Or.inr (Or.inr (Or.inl rfl)))]; exact run, fw, sem⟩
  · have wx := fieldC_list (xf_up inty fx)
    have wy := fieldC_list (xf_up inty fy)
    obtain ⟨w, run, fw, sem, -⟩ := nl_opt_union ef wx wy
    refine ⟨w, run _ _, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩))), fun p ok => ?_⟩
    obtain ⟨v, -, hv⟩ := ok.2.2.1 rfl
    rw [dn_listL (tyBase gc) fw hv, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv, sem]
  · obtain ⟨w, run, fw, sem⟩ := opt_tuple_union_sem ef inty fu (m := m) (by omega)
      (fieldC_tuple fx) (fieldC_tuple fy)
    refine ⟨w, by simpa [Elixir.Module.Types.Descr.«opt_union/4»] using run,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩)))), fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.1 rfl
    rw [dn_tupleT hv, dn_tupleT hv, dn_tupleT hv, sem]
  · obtain ⟨w, run, fw, -, sem⟩ := opt_map_union_sem ef inty (m := m) (by omega) (fieldC_map fx) (fieldC_map fy) S
      (fun _ _ S' _ _ _ => ou S')
    refine ⟨w, by simpa [Elixir.Module.Types.Descr.«opt_union/4»] using run,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, fw⟩)))), fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.2.1 rfl
    rw [dn_mapW hv, dn_mapW hv, dn_mapW hv, sem]

end


/-! Optimized intersections and unions of types whose literals hold such elements. -/

section
variable {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X)
  {Ein : Term → Prop} (e0in : ∀ {a}, E0 Nd L N a → Ein a)
include g no mfx e0in

theorem xc_unf {a : Term} (ha : XC Nd Ein a) :
    ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧ DescrC FunTop (TField Ein) (LF Ein) (MField Ein) A := by
  have up : ∀ {A}, OMap Nd L N A → DescrC FunTop (TField Ein) (LF Ein) (MField Ein) A :=
    fun sA => descrX_mono e0in (omap_descr sA)
  rcases ha with rfl | mn | ⟨M, rfl, sM⟩
  · obtain ⟨A, uA, sA, -⟩ := om_unf g no mfx (a := .atom "term") ⟨.atom _, Or.inl rfl⟩
    exact ⟨A, uA, up sA⟩
  · obtain ⟨A, uA, sA, -⟩ := om_unf g no mfx ⟨(g.nodes _ mn).2.2.1, Or.inr (Or.inl mn)⟩
    exact ⟨A, uA, up sA⟩
  · exact ⟨M, fun m _ => Or.inr (Or.inl rfl), sM⟩

omit g mfx e0in in
theorem xc_ne_none {a : Term} (ha : XC Nd Ein a) (nt : a ≠ .atom "term")
    (c : Term.compare (Term.fuel a (.map [])) a (.map []) = .eq) : a = .map [] := by
  rcases ha with rfl | mn | ⟨M, rfl, -⟩
  · exact absurd rfl nt
  · obtain ⟨k, x, S, rfl⟩ := no.shape _ mn; exact absurd c triple_ne_none
  · by_cases e : M = []
    · rw [e]
    · exact absurd c (map_ne_none e)

variable {Ty : Term → Prop} {K Ke : Nat} (gc : GClass FunTop Nd Ty exp K) (ef : OptBase Ty GW (gdw Ty Nd exp) Ke)
  (hKe : K + 3 ≤ Ke) (inty : ∀ {a}, Ein a → Ty a)
include gc ef hKe inty

omit ef hKe inty in
theorem xc_unfT {a : Term} (ha : XC Nd Ein a) (tya : Ty a) :
    ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧ DescrC FunTop (TField Ein) (LF Ein) (MField Ein) A ∧
      (∀ w, gdw Ty Nd exp a w ↔ gdw Ty Nd exp (.map A) w) := by
  obtain ⟨A, uA, sA⟩ := xc_unf g no mfx e0in ha
  obtain ⟨A', uA', -, eA⟩ := eld_unfT gc tya
  obtain rfl := unf_det (uA' 3 (Nat.le_refl _)) (uA 3 (Nat.le_refl _))
  exact ⟨A', uA, sA, eA⟩

/-- Optimized intersections of types whose literals hold elements whose optimized intersections run at every seen
set. -/
theorem xc_opt_inter (tin : Ein (.atom "term")) (nin : Ein (.map []))
    (oi : ∀ S, OptIAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) {a b : Term} (ha : XC Nd Ein a) (hb : XC Nd Ein b)
    (tya : Ty a) (tyb : Ty b)
    (S : List (Term × Term)) {m : Nat} (hm : Ke + 5 ≤ m) :
    ∃ c, ResC Ty c ∧ Elixir.Module.Types.Descr.«opt_intersection/3» (D m) a b (.map S) = .ok c ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∧ gdw Ty Nd exp b w := by
  have hK := gc.hK
  have tt := fun (w : GW) => gden_term (E := Ty) (exp := exp) (term_notin gc) w.1
  by_cases ta : a = .atom "term"
  · subst ta
    exact ⟨b, Or.inl tyb, opt_inter_term_l _ _ _, fun w => ⟨fun h => ⟨tt w, h⟩, fun h => h.2⟩⟩
  by_cases tb : b = .atom "term"
  · subst tb
    exact ⟨a, Or.inl tya, opt_inter_term_r _ _ _, fun w => ⟨fun h => ⟨h, tt w⟩, fun h => h.1⟩⟩
  obtain ⟨A, uA, sA, eA⟩ := xc_unfT g no mfx e0in gc ha tya
  obtain ⟨B, uB, sB, eB⟩ := xc_unfT g no mfx e0in gc hb tyb
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show Ke + 4 + 1 ≤ m by omega)
  obtain ⟨I, run, look, keysI⟩ := opt_inter_lookup n A B (.map S) sA.static sB.static (fun q x y hx hy => by
    obtain ⟨name, -, rfl⟩ := sA.keys q (by simp [hx])
    obtain ⟨u, run, -⟩ := xf_opt_inter gc ef hKe inty tin nin oi (sA.fields name x hx) (sB.fields name y hy) S
      (m := n) (by omega)
    exact ⟨u, run⟩)
  obtain ⟨kI, fI, semI⟩ := inter_gen2 (Fc := FieldC FunTop (TField Ty) (LF Ty) (MField Ty)) (R := B) sA.keys
    (fun q x y => Elixir.Module.Types.Descr.«opt_intersection/4» (D n) q x y (.map S))
    (fun name => ⟨(look name).1, (look name).2.1, fun x y w hx hy r => by rw [(look name).2.2 x y w hx hy r]; rfl⟩)
    keysI
    (fun name x y hx hy => xf_opt_inter gc ef hKe inty tin nin oi (sA.fields name x hx) (sB.fields name y hy) S
      (m := n) (by omega))
  refine ⟨.map I, Or.inr ⟨I, rfl, ⟨kI, fI⟩⟩, ?_, fun w => ?_⟩
  · rw [unf_opt_inter _ (uA _ (by omega)) (uB _ (by omega)) ta tb]; exact run
  · rw [eA, eB, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc, semI _ _ (gptW _ _ _ w).2.2, Bool.and_eq_true]

/-- Optimized unions of types whose literals hold elements whose optimized unions run at every seen set, and which
fuse. -/
theorem xc_opt_union (fu : FuseAt Ein Ty GW (gdw Ty Nd exp) Ke)
    (ou : ∀ S, OptUAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) {a b : Term} (ha : XC Nd Ein a) (hb : XC Nd Ein b)
    (tya : Ty a) (tyb : Ty b)
    (S : List (Term × Term)) {m : Nat} (hm : Ke + 5 ≤ m) :
    ∃ c, ResC Ty c ∧ Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map S) = .ok c ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∨ gdw Ty Nd exp b w := by
  have hK := gc.hK
  have tt := fun (w : GW) => gden_term (E := Ty) (exp := exp) (term_notin gc) w.1
  by_cases ta : a = .atom "term"
  · subst ta
    exact ⟨_, Or.inl gc.ops.term, opt_union_term_left _ _ _, fun w => ⟨fun _ => Or.inl (tt w), fun _ => tt w⟩⟩
  by_cases tb : b = .atom "term"
  · subst tb
    exact ⟨_, Or.inl gc.ops.term, opt_union_term_r _ _ _, fun w => ⟨fun _ => Or.inr (tt w), fun _ => tt w⟩⟩
  by_cases na : Term.compare (Term.fuel a (.map [])) a (.map []) = .eq
  · have e := xc_ne_none no ha ta na
    subst e
    exact ⟨b, Or.inl tyb, opt_union_none_l _ ta tb na,
      fun w => ⟨Or.inr, fun h => h.elim (fun h' => absurd h' (gdw_none gc w)) id⟩⟩
  by_cases nb : Term.compare (Term.fuel b (.map [])) b (.map []) = .eq
  · have e := xc_ne_none no hb tb nb
    subst e
    exact ⟨a, Or.inl tya, opt_union_none_r _ ta tb na nb,
      fun w => ⟨Or.inl, fun h => h.elim id (fun h' => absurd h' (gdw_none gc w))⟩⟩
  obtain ⟨A, uA, sA, eA⟩ := xc_unfT g no mfx e0in gc ha tya
  obtain ⟨B, uB, sB, eB⟩ := xc_unfT g no mfx e0in gc hb tyb
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show Ke + 4 + 1 ≤ m by omega)
  obtain ⟨U, run, look, keysU⟩ := opt_merge_lookup n A B (.map S) (fun q x y hx hy => by
    obtain ⟨name, -, rfl⟩ := sA.keys q (by simp [hx])
    obtain ⟨u, run, -⟩ := xf_opt_union gc ef hKe inty fu ou (sA.fields name x hx) (sB.fields name y hy) S (m := n)
      (by omega)
    exact ⟨u, run⟩)
  obtain ⟨kU, fU, semU⟩ := union_gen2 (Fc := FieldC FunTop (TField Ty) (LF Ty) (MField Ty)) sA.keys
    (fun name x hx => xf_up inty (sA.fields name x hx)) sB.keys (fun name x hx => xf_up inty (sB.fields name x hx))
    (fun q x y => Elixir.Module.Types.Descr.«opt_union/4» (D n) q x y (.map S)) look keysU
    (fun name x y hx hy => xf_opt_union gc ef hKe inty fu ou (sA.fields name x hx) (sB.fields name y hy) S (m := n)
      (by omega))
  refine ⟨.map U, Or.inr ⟨U, rfl, ⟨kU, fU⟩⟩, ?_, fun w => ?_⟩
  · rw [unf_opt_union _ (uA _ (by omega)) (uB _ (by omega)) ta tb na nb sA.static sB.static]; exact run
  · rw [eA, eB, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc, semU _ _ (gptW _ _ _ w).2.2, Bool.or_eq_true]

end


/-! The same with the map literals over their own element types. -/

section
variable {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X)
  {Ein Em : Term → Prop} (e0in : ∀ {a}, E0 Nd L N a → Ein a)
include g no mfx e0in

theorem xc2_unf {a : Term} (ha : XC2 Nd Ein Em a) :
    ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧ DescrC FunTop (TField Ein) (LF Ein) (MField Em) A := by
  have up : ∀ {A}, OMap Nd L N A → DescrC FunTop (TField Ein) (LF Ein) (MField Em) A :=
    fun sA => descrX2_mono e0in (fun h => h.elim) sA
  rcases ha with rfl | mn | ⟨M, rfl, sM⟩
  · obtain ⟨A, uA, sA, -⟩ := om_unf g no mfx (a := .atom "term") ⟨.atom _, Or.inl rfl⟩
    exact ⟨A, uA, up sA⟩
  · obtain ⟨A, uA, sA, -⟩ := om_unf g no mfx ⟨(g.nodes _ mn).2.2.1, Or.inr (Or.inl mn)⟩
    exact ⟨A, uA, up sA⟩
  · exact ⟨M, fun m _ => Or.inr (Or.inl rfl), sM⟩

omit g mfx e0in in
theorem xc2_ne_none {a : Term} (ha : XC2 Nd Ein Em a) (nt : a ≠ .atom "term")
    (c : Term.compare (Term.fuel a (.map [])) a (.map []) = .eq) : a = .map [] := by
  rcases ha with rfl | mn | ⟨M, rfl, -⟩
  · exact absurd rfl nt
  · obtain ⟨k, x, S, rfl⟩ := no.shape _ mn; exact absurd c triple_ne_none
  · by_cases e : M = []
    · rw [e]
    · exact absurd c (map_ne_none e)

variable {Ty Tm : Term → Prop} {K Ke : Nat} (gc : GClass FunTop Nd Ty exp K) (ef : OptBase Ty GW (gdw Ty Nd exp) Ke)
  (hKe : K + 3 ≤ Ke) (inty : ∀ {a}, Ein a → Ty a) (efm : OptBase Tm GW (gdw Ty Nd exp) Ke) (inm : ∀ {a}, Em a → Tm a)
  (tmty : ∀ {a}, Tm a → Ty a)
include gc ef hKe inty efm inm tmty

omit ef hKe inty efm inm tmty in
theorem xc2_unfT {a : Term} (ha : XC2 Nd Ein Em a) (tya : Ty a) :
    ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧ DescrC FunTop (TField Ein) (LF Ein) (MField Em) A ∧
      (∀ w, gdw Ty Nd exp a w ↔ gdw Ty Nd exp (.map A) w) := by
  obtain ⟨A, uA, sA⟩ := xc2_unf g no mfx e0in ha
  obtain ⟨A', uA', -, eA⟩ := eld_unfT gc tya
  obtain rfl := unf_det (uA' 3 (Nat.le_refl _)) (uA 3 (Nat.le_refl _))
  exact ⟨A', uA, sA, eA⟩

/-- Optimized intersections of types whose tuple and list literals hold elements of `Ein` and whose map literals hold
elements of `Em`, whose optimized intersections run at every seen set. -/
theorem xc_opt_inter2 (tinm : Em (.atom "term")) (ninm : Em (.map []))
    (oi : ∀ S, OptIAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) (oim : ∀ S, OptIAt Em Em Tm GW (gdw Ty Nd exp) Ke S)
    {a b : Term} (ha : XC2 Nd Ein Em a) (hb : XC2 Nd Ein Em b) (tya : Ty a) (tyb : Ty b)
    (S : List (Term × Term)) {m : Nat} (hm : Ke + 5 ≤ m) :
    ∃ c, ResC2 Ty Tm c ∧ Elixir.Module.Types.Descr.«opt_intersection/3» (D m) a b (.map S) = .ok c ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∧ gdw Ty Nd exp b w := by
  have hK := gc.hK
  have tt := fun (w : GW) => gden_term (E := Ty) (exp := exp) (term_notin gc) w.1
  by_cases ta : a = .atom "term"
  · subst ta
    exact ⟨b, Or.inl tyb, opt_inter_term_l _ _ _, fun w => ⟨fun h => ⟨tt w, h⟩, fun h => h.2⟩⟩
  by_cases tb : b = .atom "term"
  · subst tb
    exact ⟨a, Or.inl tya, opt_inter_term_r _ _ _, fun w => ⟨fun h => ⟨h, tt w⟩, fun h => h.1⟩⟩
  obtain ⟨A, uA, sA, eA⟩ := xc2_unfT g no mfx e0in gc ha tya
  obtain ⟨B, uB, sB, eB⟩ := xc2_unfT g no mfx e0in gc hb tyb
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show Ke + 4 + 1 ≤ m by omega)
  obtain ⟨I, run, look, keysI⟩ := opt_inter_lookup n A B (.map S) sA.static sB.static (fun q x y hx hy => by
    obtain ⟨name, -, rfl⟩ := sA.keys q (by simp [hx])
    obtain ⟨u, run, -⟩ := xf_opt_inter2 gc ef hKe inty efm inm tmty tinm ninm oi oim (sA.fields name x hx)
      (sB.fields name y hy) S (m := n) (by omega)
    exact ⟨u, run⟩)
  obtain ⟨kI, fI, semI⟩ := inter_gen2 (Fc := FieldC FunTop (TField Ty) (LF Ty) (MField Tm)) (R := B) sA.keys
    (fun q x y => Elixir.Module.Types.Descr.«opt_intersection/4» (D n) q x y (.map S))
    (fun name => ⟨(look name).1, (look name).2.1, fun x y w hx hy r => by rw [(look name).2.2 x y w hx hy r]; rfl⟩)
    keysI
    (fun name x y hx hy => xf_opt_inter2 gc ef hKe inty efm inm tmty tinm ninm oi oim (sA.fields name x hx)
      (sB.fields name y hy) S (m := n) (by omega))
  refine ⟨.map I, Or.inr ⟨I, rfl, ⟨kI, fI⟩⟩, ?_, fun w => ?_⟩
  · rw [unf_opt_inter _ (uA _ (by omega)) (uB _ (by omega)) ta tb]; exact run
  · rw [eA, eB, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc, semI _ _ (gptW _ _ _ w).2.2, Bool.and_eq_true]

/-- Optimized unions of types whose tuple and list literals hold elements of `Ein` and whose map literals hold
elements of `Em`, whose optimized unions run at every seen set, and which fuse. -/
theorem xc_opt_union2 (fu : FuseAt Ein Ty GW (gdw Ty Nd exp) Ke)
    (oum : ∀ S, OptUAt Em Em Tm GW (gdw Ty Nd exp) Ke S)
    {a b : Term} (ha : XC2 Nd Ein Em a) (hb : XC2 Nd Ein Em b) (tya : Ty a) (tyb : Ty b)
    (S : List (Term × Term)) {m : Nat} (hm : Ke + 5 ≤ m) :
    ∃ c, ResC2 Ty Tm c ∧ Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map S) = .ok c ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∨ gdw Ty Nd exp b w := by
  have hK := gc.hK
  have tt := fun (w : GW) => gden_term (E := Ty) (exp := exp) (term_notin gc) w.1
  by_cases ta : a = .atom "term"
  · subst ta
    exact ⟨_, Or.inl gc.ops.term, opt_union_term_left _ _ _, fun w => ⟨fun _ => Or.inl (tt w), fun _ => tt w⟩⟩
  by_cases tb : b = .atom "term"
  · subst tb
    exact ⟨_, Or.inl gc.ops.term, opt_union_term_r _ _ _, fun w => ⟨fun _ => Or.inr (tt w), fun _ => tt w⟩⟩
  by_cases na : Term.compare (Term.fuel a (.map [])) a (.map []) = .eq
  · have e := xc2_ne_none no ha ta na
    subst e
    exact ⟨b, Or.inl tyb, opt_union_none_l _ ta tb na,
      fun w => ⟨Or.inr, fun h => h.elim (fun h' => absurd h' (gdw_none gc w)) id⟩⟩
  by_cases nb : Term.compare (Term.fuel b (.map [])) b (.map []) = .eq
  · have e := xc2_ne_none no hb tb nb
    subst e
    exact ⟨a, Or.inl tya, opt_union_none_r _ ta tb na nb,
      fun w => ⟨Or.inl, fun h => h.elim id (fun h' => absurd h' (gdw_none gc w))⟩⟩
  obtain ⟨A, uA, sA, eA⟩ := xc2_unfT g no mfx e0in gc ha tya
  obtain ⟨B, uB, sB, eB⟩ := xc2_unfT g no mfx e0in gc hb tyb
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show Ke + 4 + 1 ≤ m by omega)
  obtain ⟨U, run, look, keysU⟩ := opt_merge_lookup n A B (.map S) (fun q x y hx hy => by
    obtain ⟨name, -, rfl⟩ := sA.keys q (by simp [hx])
    obtain ⟨u, run, -⟩ := xf_opt_union2 gc ef hKe inty efm inm tmty fu oum (sA.fields name x hx)
      (sB.fields name y hy) S (m := n) (by omega)
    exact ⟨u, run⟩)
  obtain ⟨kU, fU, semU⟩ := union_gen2 (Fc := FieldC FunTop (TField Ty) (LF Ty) (MField Tm)) sA.keys
    (fun name x hx => xf2_up inty inm (sA.fields name x hx)) sB.keys
    (fun name x hx => xf2_up inty inm (sB.fields name x hx))
    (fun q x y => Elixir.Module.Types.Descr.«opt_union/4» (D n) q x y (.map S)) look keysU
    (fun name x y hx hy => xf_opt_union2 gc ef hKe inty efm inm tmty fu oum (sA.fields name x hx)
      (sB.fields name y hy) S (m := n) (by omega))
  refine ⟨.map U, Or.inr ⟨U, rfl, ⟨kU, fU⟩⟩, ?_, fun w => ?_⟩
  · rw [unf_opt_union _ (uA _ (by omega)) (uB _ (by omega)) ta tb na nb sA.static sB.static]; exact run
  · rw [eA, eB, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc, semU _ _ (gptW _ _ _ w).2.2, Bool.or_eq_true]

end

/-- Results over a class whose maps a second class holds are types of the second class, of the same values. -/
theorem resc2_up {Nd : List Term} {exp : Term → Term} {Ty Ty' Tm : Term → Prop} {K K' : Nat}
    (gc : GClass FunTop Nd Ty exp K) (gc' : GClass FunTop Nd Ty' exp K') (sub : ∀ {x}, Ty x → Ty' x)
    (tmty : ∀ {a}, Tm a → Ty a)
    (mapIn : ∀ {U}, DescrC FunTop (TField Ty) (LF Ty) (MField Tm) U → Ty' (.map U)) {c : Term} (hc : ResC2 Ty Tm c) :
    Ty' c ∧ ∀ w, gdw Ty' Nd exp c w ↔ gdw Ty Nd exp c w := by
  rcases hc with hc | ⟨U, rfl, sU⟩
  · exact ⟨sub hc, fun w => (gdw_transfer gc gc' sub hc w).symm⟩
  · exact ⟨mapIn sU, fun w => (gdw_transfer_map gc gc' sub (descrX2_mono id tmty sU) w).symm⟩

section
variable {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X) (cov : GroupCovers Nd)
include g no mfx cov

/-- One more level of a family of classes: optimized intersections of types whose literals hold elements whose
optimized intersections run at every seen set also run at every seen set, into the next class. -/
theorem inter_level2 {Ein Em Tm X Ty Ty' : Term → Prop} {K K' Ke : Nat} (e0in : ∀ {a}, E0 Nd L N a → Ein a)
    (gc : GClass FunTop Nd Ty exp K) (gc' : GClass FunTop Nd Ty' exp K')
    (tyT : ∀ T, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) → Ty (.map T)) (sub : ∀ {x}, Ty x → Ty' x)
    (mapIn : ∀ {U}, DescrC FunTop (TField Ty) (LF Ty) (MField Tm) U → Ty' (.map U))
    (mkm : ∀ {Ke'}, OptBase Ty GW (gdw Ty Nd exp) Ke' → OptBase Tm GW (gdw Ty Nd exp) Ke')
    (inty : ∀ {a}, Ein a → Ty a) (inm : ∀ {a}, Em a → Tm a) (tmty : ∀ {a}, Tm a → Ty a)
    (tinm : Em (.atom "term")) (ninm : Em (.map []))
    (hX : ∀ {a}, X a → XC2 Nd Ein Em a ∧ Ty a)
    (oi : ∀ S, OptIAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) (oim : ∀ S, OptIAt Em Em Tm GW (gdw Ty Nd exp) Ke S)
    (S : List (Term × Term)) :
    OptIAt X X Ty' GW (gdw Ty' Nd exp) (max Ke (K + 15) + 5) S where
  opt_inter := fun {a b m} pa pb hm => by
    have ef := (class_optBase gc tyT cov).mono (Nat.le_max_right Ke (K + 15))
    have oi' := fun S => (oi S).restrict id id id (Nat.le_max_left Ke (K + 15))
    have oim' := fun S => (oim S).restrict id id id (Nat.le_max_left Ke (K + 15))
    obtain ⟨c, hc, run, sem⟩ := xc_opt_inter2 g no mfx e0in gc ef (by omega) inty (mkm ef) inm tmty tinm ninm oi' oim'
      (hX pa).1 (hX pb).1 (hX pa).2 (hX pb).2 S hm
    refine ⟨c, (resc2_up gc gc' sub tmty mapIn hc).1, run, fun w => ?_⟩
    rw [(resc2_up gc gc' sub tmty mapIn hc).2, sem, gdw_transfer gc gc' sub (hX pa).2 w,
      gdw_transfer gc gc' sub (hX pb).2 w]

/-- One more level of a family of classes for optimized unions, given element fusions. -/
theorem union_level2 {Ein Em Tm X Ty Ty' : Term → Prop} {K K' Ke : Nat} (e0in : ∀ {a}, E0 Nd L N a → Ein a)
    (gc : GClass FunTop Nd Ty exp K) (gc' : GClass FunTop Nd Ty' exp K')
    (tyT : ∀ T, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) → Ty (.map T)) (sub : ∀ {x}, Ty x → Ty' x)
    (mapIn : ∀ {U}, DescrC FunTop (TField Ty) (LF Ty) (MField Tm) U → Ty' (.map U))
    (mkm : ∀ {Ke'}, OptBase Ty GW (gdw Ty Nd exp) Ke' → OptBase Tm GW (gdw Ty Nd exp) Ke')
    (inty : ∀ {a}, Ein a → Ty a) (inm : ∀ {a}, Em a → Tm a) (tmty : ∀ {a}, Tm a → Ty a)
    (hX : ∀ {a}, X a → XC2 Nd Ein Em a ∧ Ty a) (fu : FuseAt Ein Ty GW (gdw Ty Nd exp) Ke)
    (oum : ∀ S, OptUAt Em Em Tm GW (gdw Ty Nd exp) Ke S)
    (S : List (Term × Term)) :
    OptUAt X X Ty' GW (gdw Ty' Nd exp) (max Ke (K + 15) + 5) S where
  opt_union := fun {a b m} pa pb hm => by
    have ef := (class_optBase gc tyT cov).mono (Nat.le_max_right Ke (K + 15))
    have oum' := fun S => (oum S).restrict id id id (Nat.le_max_left Ke (K + 15))
    obtain ⟨c, hc, run, sem⟩ := xc_opt_union2 g no mfx e0in gc ef (by omega) inty (mkm ef) inm tmty
      (fu.restrict id (Nat.le_max_left Ke (K + 15))) oum' (hX pa).1 (hX pb).1 (hX pa).2 (hX pb).2 S hm
    refine ⟨c, (resc2_up gc gc' sub tmty mapIn hc).1, run, fun w => ?_⟩
    rw [(resc2_up gc gc' sub tmty mapIn hc).2, sem, gdw_transfer gc gc' sub (hX pa).2 w,
      gdw_transfer gc gc' sub (hX pb).2 w]

end


/-! Nested types over a group, by depth. -/

theorem e0_none {Nd L : List Term} {N : Nat} : E0 Nd L N (.map []) :=
  ⟨hashD_none, Or.inl (Or.inr ⟨[], rfl, ⟨fun q h => by simp [mapLookup] at h, fun w h => by simp [mapLookup] at h,
    fun w h => by simp [mapLookup] at h, fun S h => by simp [mapLookup] at h⟩⟩)⟩

theorem td_mono {Nd L : List Term} {N n n' : Nat} (le : n ≤ n') {x : Term} (h : TD FunTop Nd L N n x) :
    TD FunTop Nd L N n' x := by
  have := td_le (n' - n) h
  rwa [Nat.add_sub_cancel' le] at this

theorem e0_td {Nd L : List Term} {N n : Nat} {a : Term} (h : E0 Nd L N a) : TD FunTop Nd L N n a := by
  simpa using td_le n (show TD FunTop Nd L N 0 a from e0_eld h)

theorem td0_xc {Nd L : List Term} {N : Nat} {x : Term} (h : TD FunTop Nd L N 0 x) : XC Nd (E0 Nd L N) x := h.2

theorem td_xc {Nd L : List Term} {N d K : Nat} {exp : Term → Term} (gc : GClass FunTop Nd (TD FunTop Nd L N d) exp K)
    {x : Term} (h : TD FunTop Nd L N (d + 1) x) : XC Nd (TD FunTop Nd L N d) x := by
  rcases h with h | ⟨Y, rfl, sY⟩
  · rcases gc.cases h with h' | mn | ⟨M, rfl, sM⟩
    · exact Or.inl h'
    · exact Or.inr (Or.inl mn)
    · exact Or.inr (Or.inr ⟨M, rfl, sM⟩)
  · exact Or.inr (Or.inr ⟨Y, rfl, sY⟩)

section
variable {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X) (cov : GroupCovers Nd)

/-- Optimized intersections into a class of some depth also give their results in any deeper class. -/
theorem optI_lift {B C K₁ K₂ Ke : Nat} (gc₁ : GClass FunTop Nd (TD FunTop Nd L N B) exp K₁)
    (gc₂ : GClass FunTop Nd (TD FunTop Nd L N C) exp K₂) (le : B ≤ C) {A : Term → Prop}
    (hA : ∀ {a}, A a → TD FunTop Nd L N B a) {S : List (Term × Term)}
    (oi : OptIAt A A (TD FunTop Nd L N B) GW (gdw (TD FunTop Nd L N B) Nd exp) Ke S) :
    OptIAt A A (TD FunTop Nd L N C) GW (gdw (TD FunTop Nd L N C) Nd exp) Ke S where
  opt_inter := fun {a b m} pa pb hm => by
    obtain ⟨c, hc, run, sem⟩ := oi.opt_inter pa pb hm
    have sub : ∀ {x}, TD FunTop Nd L N B x → TD FunTop Nd L N C x := fun h => td_mono le h
    refine ⟨c, sub hc, run, fun w => ?_⟩
    rw [← gdw_transfer gc₁ gc₂ sub hc w, sem, gdw_transfer gc₁ gc₂ sub (hA pa) w, gdw_transfer gc₁ gc₂ sub (hA pb) w]

/-- Optimized unions into a class of some depth also give their results in any deeper class. -/
theorem optU_lift {B C K₁ K₂ Ke : Nat} (gc₁ : GClass FunTop Nd (TD FunTop Nd L N B) exp K₁)
    (gc₂ : GClass FunTop Nd (TD FunTop Nd L N C) exp K₂) (le : B ≤ C) {A : Term → Prop}
    (hA : ∀ {a}, A a → TD FunTop Nd L N B a) {S : List (Term × Term)}
    (ou : OptUAt A A (TD FunTop Nd L N B) GW (gdw (TD FunTop Nd L N B) Nd exp) Ke S) :
    OptUAt A A (TD FunTop Nd L N C) GW (gdw (TD FunTop Nd L N C) Nd exp) Ke S where
  opt_union := fun {a b m} pa pb hm => by
    obtain ⟨c, hc, run, sem⟩ := ou.opt_union pa pb hm
    have sub : ∀ {x}, TD FunTop Nd L N B x → TD FunTop Nd L N C x := fun h => td_mono le h
    refine ⟨c, sub hc, run, fun w => ?_⟩
    rw [← gdw_transfer gc₁ gc₂ sub hc w, sem, gdw_transfer gc₁ gc₂ sub (hA pa) w, gdw_transfer gc₁ gc₂ sub (hA pb) w]

theorem resc_up {C K K' : Nat} (gc : GClass FunTop Nd (TD FunTop Nd L N C) exp K)
    (gc' : GClass FunTop Nd (TD FunTop Nd L N (C + 1)) exp K') {c : Term} (hc : ResC (TD FunTop Nd L N C) c) :
    TD FunTop Nd L N (C + 1) c ∧
      ∀ w, gdw (TD FunTop Nd L N (C + 1)) Nd exp c w ↔ gdw (TD FunTop Nd L N C) Nd exp c w := by
  have sub : ∀ {x}, TD FunTop Nd L N C x → TD FunTop Nd L N (C + 1) x := fun h => Or.inl h
  rcases hc with hc | ⟨U, rfl, sU⟩
  · exact ⟨sub hc, fun w => (gdw_transfer gc gc' sub hc w).symm⟩
  · exact ⟨Or.inr ⟨U, rfl, sU⟩, fun w => (gdw_transfer_map gc gc' sub sU w).symm⟩

include g no mfx cov

/-- One depth more: optimized intersections of types whose literals hold elements whose optimized intersections run
at every seen set also run at every seen set, one depth deeper. -/
theorem inter_level {Ein X : Term → Prop} {C K K' Ke : Nat} (e0in : ∀ {a}, E0 Nd L N a → Ein a)
    (gc : GClass FunTop Nd (TD FunTop Nd L N C) exp K) (gc' : GClass FunTop Nd (TD FunTop Nd L N (C + 1)) exp K')
    (inty : ∀ {a}, Ein a → TD FunTop Nd L N C a) (tin : Ein (.atom "term")) (nin : Ein (.map []))
    (hX : ∀ {a}, X a → XC Nd Ein a ∧ TD FunTop Nd L N C a)
    (oi : ∀ S, OptIAt Ein Ein (TD FunTop Nd L N C) GW (gdw (TD FunTop Nd L N C) Nd exp) Ke S) (S : List (Term × Term)) :
    OptIAt X X (TD FunTop Nd L N (C + 1)) GW (gdw (TD FunTop Nd L N (C + 1)) Nd exp) (max Ke (K + 15) + 5) S where
  opt_inter := fun {a b m} pa pb hm => by
    have ef := (class_optBase gc (td_tyT g no C) cov).mono (Nat.le_max_right Ke (K + 15))
    have oi' := fun S => (oi S).restrict id id id (Nat.le_max_left Ke (K + 15))
    obtain ⟨c, hc, run, sem⟩ := xc_opt_inter g no mfx e0in gc ef (by omega) inty tin nin oi' (hX pa).1 (hX pb).1
      (hX pa).2 (hX pb).2 S hm
    have sub : ∀ {x}, TD FunTop Nd L N C x → TD FunTop Nd L N (C + 1) x := fun h => Or.inl h
    refine ⟨c, (resc_up gc gc' hc).1, run, fun w => ?_⟩
    rw [(resc_up gc gc' hc).2, sem, gdw_transfer gc gc' sub (hX pa).2 w, gdw_transfer gc gc' sub (hX pb).2 w]

/-- One depth more for optimized unions, given element fusions. -/
theorem union_level {Ein X : Term → Prop} {C K K' Ke : Nat} (e0in : ∀ {a}, E0 Nd L N a → Ein a)
    (gc : GClass FunTop Nd (TD FunTop Nd L N C) exp K) (gc' : GClass FunTop Nd (TD FunTop Nd L N (C + 1)) exp K')
    (inty : ∀ {a}, Ein a → TD FunTop Nd L N C a)
    (hX : ∀ {a}, X a → XC Nd Ein a ∧ TD FunTop Nd L N C a)
    (fu : FuseAt Ein (TD FunTop Nd L N C) GW (gdw (TD FunTop Nd L N C) Nd exp) Ke)
    (ou : ∀ S, OptUAt Ein Ein (TD FunTop Nd L N C) GW (gdw (TD FunTop Nd L N C) Nd exp) Ke S) (S : List (Term × Term)) :
    OptUAt X X (TD FunTop Nd L N (C + 1)) GW (gdw (TD FunTop Nd L N (C + 1)) Nd exp) (max Ke (K + 15) + 5) S where
  opt_union := fun {a b m} pa pb hm => by
    have ef := (class_optBase gc (td_tyT g no C) cov).mono (Nat.le_max_right Ke (K + 15))
    have ou' := fun S => (ou S).restrict id id id (Nat.le_max_left Ke (K + 15))
    obtain ⟨c, hc, run, sem⟩ := xc_opt_union g no mfx e0in gc ef (by omega) inty
      (fu.restrict id (Nat.le_max_left Ke (K + 15))) ou' (hX pa).1 (hX pb).1 (hX pa).2 (hX pb).2 S hm
    have sub : ∀ {x}, TD FunTop Nd L N C x → TD FunTop Nd L N (C + 1) x := fun h => Or.inl h
    refine ⟨c, (resc_up gc gc' hc).1, run, fun w => ?_⟩
    rw [(resc_up gc gc' hc).2, sem, gdw_transfer gc gc' sub (hX pa).2 w, gdw_transfer gc gc' sub (hX pb).2 w]

/-- Optimized intersections of the nested types of every depth over a group without map nor function constructors
run at every seen set, from some call depth, and give types of some depth holding the intersection of their
values. -/
theorem td_opt_inter : ∀ d, ∃ B Ke, d ≤ B ∧ ∀ S,
    OptIAt (TD FunTop Nd L N d) (TD FunTop Nd L N d) (TD FunTop Nd L N B) GW (gdw (TD FunTop Nd L N B) Nd exp) Ke S
  | 0 => by
    obtain ⟨B₀, Ke₀, h₀⟩ := opt_total g no mfx cov
    obtain ⟨K, gc, -⟩ := gclass_depth g no B₀
    obtain ⟨K', gc', -⟩ := gclass_depth g no (B₀ + 1)
    exact ⟨B₀ + 1, _, Nat.zero_le _, inter_level g no mfx cov (Ein := E0 Nd L N) id gc gc' (fun h => e0_td h)
      (e0_term g) e0_none (fun h => ⟨td0_xc h, by simpa using td_le B₀ h⟩)
      (fun S => (h₀ S).toI.restrict (fun h => e0_om h) (fun h => e0_om h) id (Nat.le_refl _))⟩
  | d + 1 => by
    obtain ⟨B, Ke, hB, ih⟩ := td_opt_inter d
    obtain ⟨K₁, gc₁, -⟩ := gclass_depth g no B
    obtain ⟨K, gc, -⟩ := gclass_depth g no (B + 1)
    obtain ⟨K', gc', -⟩ := gclass_depth g no (B + 1 + 1)
    obtain ⟨Kd, gcd, -⟩ := gclass_depth g no d
    exact ⟨B + 1 + 1, _, by omega, inter_level g no mfx cov (Ein := TD FunTop Nd L N d) (fun h => e0_td h) gc gc'
      (fun h => td_mono (by omega) h) gcd.ops.term gcd.ops.none
      (fun h => ⟨td_xc gcd h, td_mono (by omega) h⟩)
      (fun S => optI_lift gc₁ gc (by omega) (fun h => td_mono hB h) (ih S))⟩

/-- Optimized unions of the depth-zero types over a group without map nor function constructors (whose map fields may
have literals of basic types and nodes) run at every seen set, from some call depth, and give types of some depth
holding the union of their values. -/
theorem td0_opt_union : ∃ B Ke, ∀ S,
    OptUAt (TD FunTop Nd L N 0) (TD FunTop Nd L N 0) (TD FunTop Nd L N B) GW (gdw (TD FunTop Nd L N B) Nd exp) Ke S := by
  obtain ⟨B₀, Ke₀, h₀⟩ := opt_total g no mfx cov
  obtain ⟨K, gc, -⟩ := gclass_depth g no B₀
  obtain ⟨K', gc', -⟩ := gclass_depth g no (B₀ + 1)
  have hK := gc.hK
  exact ⟨B₀ + 1, _, union_level g no mfx cov (Ein := E0 Nd L N) (Ke := max Ke₀ (K + 3)) id gc gc'
    (fun h => e0_td h) (fun h => ⟨td0_xc h, by simpa using td_le B₀ h⟩)
    (e0_fuseAt gc (Nat.le_max_right _ _) fun h => e0_td h)
    (fun S => (h₀ S).toU.restrict (fun h => e0_om h) (fun h => e0_om h) id (Nat.le_max_left _ _))⟩

end


/-! Element fusions of types whose literals hold elements that fuse. -/

section
variable {Nd L : List Term} {N : Nat} {exp : Term → Term} {B K K' Ke : Nat}
  (gc : GClass FunTop Nd (TD FunTop Nd L N B) exp K) (gc' : GClass FunTop Nd (TD FunTop Nd L N (B + 1)) exp K')
  (ef : OptBase (TD FunTop Nd L N B) GW (gdw (TD FunTop Nd L N B) Nd exp) Ke) (hKe : K + 3 ≤ Ke) (hKe' : K' + 3 ≤ Ke)
include gc gc' ef hKe hKe'

/-- Fusing a type whose literals hold elements that fuse with a type one depth deeper gives up, or unites them into a
type of that depth. -/
theorem xc_fuseAt {Ein : Term → Prop} (inty : ∀ {a}, Ein a → TD FunTop Nd L N B a)
    (fu : FuseAt Ein (TD FunTop Nd L N B) GW (gdw (TD FunTop Nd L N B) Nd exp) Ke) :
    FuseAt (XC Nd Ein) (TD FunTop Nd L N (B + 1)) GW (gdw (TD FunTop Nd L N (B + 1)) Nd exp) Ke where
  fuse := fun {a b} n {m} ha hb _ hm => by
    have e0ty : ∀ {a}, Ein a → TD FunTop Nd L N B a := inty
    have sub : ∀ {x}, TD FunTop Nd L N B x → TD FunTop Nd L N (B + 1) x := fun h => Or.inl h
    rcases ha with rfl | mn | ⟨X, rfl, sX⟩
    · exact ⟨_, fuse_term_l _ _ _, Or.inl rfl⟩
    · obtain ⟨k, x, S, rfl⟩ := gc.shape _ mn
      exact ⟨_, fuse_triple_l _ _ _ _ _ _, Or.inl rfl⟩
    rcases gc'.cases hb with rfl | mn | ⟨Y, rfl, -⟩
    · exact ⟨_, fuse_term_r _ _ _, Or.inl rfl⟩
    · obtain ⟨k, x, S, rfl⟩ := gc'.shape _ mn
      exact ⟨_, fuse_triple_r _ _ _ _ _ _, Or.inl rfl⟩
    have sY := td_succ_map gc hb
    have hX : TD FunTop Nd L N (B + 1) (.map X) := Or.inr ⟨X, rfl, descrX_mono inty sX⟩
    obtain ⟨u, hu, urun, usem⟩ := eld_union gc' hX hb
    have run := urun m (by omega)
    obtain ⟨c₁, r₁⟩ := aob_bool (.map X)
    obtain ⟨c₂, r₂⟩ := aob_bool (.map Y)
    have second : ∃ r, (do
        let _19 ← Lynx.Except.andAlso (Elixir.Module.Types.Descr.«atom_or_bitmap_only?/1» (.map X))
          (Elixir.Module.Types.Descr.«atom_or_bitmap_only?/1» (.map Y)) Bool.true
        Lynx.Except.guard (Except.ok (_19.isMember [Term.atom "false", Term.atom "nil"]))
          (fun _ => pure (Term.atom "nil")) fun _ => Elixir.Module.Types.Descr.«bare_union/2» (D m) (.map X) (.map Y)) =
          .ok r ∧
        (r = .atom "nil" ∨ (TD FunTop Nd L N (B + 1) r ∧ ∀ v, gdw (TD FunTop Nd L N (B + 1)) Nd exp r v ↔
          gdw (TD FunTop Nd L N (B + 1)) Nd exp (.map X) v ∨ gdw (TD FunTop Nd L N (B + 1)) Nd exp (.map Y) v)) := by
      rw [r₁, r₂]
      cases c₁ <;> cases c₂ <;>
        simp [Lynx.Except.andAlso, boolAtom, isMember, run, hu, usem]
    rw [Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3».eq_def]
    simp only [getMapKeys_single]
    split
    · rename_i k₀ tag e₁ hA
      have hxA : mapLookup X (.atom "tuple") = some (.tuple ⟨[k₀, tag, e₁]⟩) := by
        cases h : mapLookup X (.atom "tuple") <;> simp_all
      obtain ⟨kA, tA, lA, eA, gA, elA⟩ := tfield_three (fieldC_tuple (sX.fields _ _ hxA)) rfl
      obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj eA
      split
      · rename_i k₁ tag₂ e₂ hB
        have hxB : mapLookup Y (.atom "tuple") = some (.tuple ⟨[k₁, tag₂, e₂]⟩) := by
          cases h : mapLookup Y (.atom "tuple") <;> simp_all
        obtain ⟨kB, tB, lB, eB, gB, elB⟩ := tfield_three (fieldC_tuple (sY.fields _ _ hxB)) rfl
        obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj eB
        obtain ⟨sa, hsa⟩ : ∃ sa : Int, Erlang.erlang.«map_size/1» (.map X) = .ok (.integer sa) :=
          ⟨_, by simp [Erlang.erlang.«map_size/1»]; rfl⟩
        obtain ⟨sb, hsb⟩ : ∃ sb : Int, Erlang.erlang.«map_size/1» (.map Y) = .ok (.integer sb) :=
          ⟨_, by simp [Erlang.erlang.«map_size/1»]; rfl⟩
        have fallback : ∀ (x : Except Exception Term),
            (∀ c₁ c₂ : Bool, Elixir.Module.Types.Descr.«atom_or_bitmap_only?/1» (.map X) = .ok (boolAtom c₁) →
              Elixir.Module.Types.Descr.«atom_or_bitmap_only?/1» (.map Y) = .ok (boolAtom c₂) →
              x = .ok (if c₁ && c₂ then u else .atom "nil")) →
            ∃ r, x = .ok r ∧ (r = .atom "nil" ∨ (TD FunTop Nd L N (B + 1) r ∧ ∀ v,
              gdw (TD FunTop Nd L N (B + 1)) Nd exp r v ↔
                gdw (TD FunTop Nd L N (B + 1)) Nd exp (.map X) v ∨ gdw (TD FunTop Nd L N (B + 1)) Nd exp (.map Y) v)) := by
          intro x hx
          refine ⟨_, hx c₁ c₂ r₁ r₂, ?_⟩
          cases c₁ <;> cases c₂ <;> simp [hu, usem]
        by_cases G : tB = tA ∧ sa = 1 ∧ sb = 1 ∧ 0 < n
        · obtain ⟨rfl, rfl, rfl, pos⟩ := G
          have pc : compare n 0 = Ordering.gt := by exact Int.compare_eq_gt.mpr pos
          obtain ⟨r, rr, out⟩ := fuse_elements_sem ef e0ty fu (m := m) (by omega) (n - 1)
            lA lB [] elA elB (by simp)
          rcases out with rfl | ⟨l, rfl, hl, ll, sl⟩
          · refine ⟨_, ?_, Or.inl rfl⟩
            simp only [Term.list] at rr
            simp [hsa, hsb, Erlang.erlang.«=:=/2», Lynx.Except.andAlso,
              Erlang.erlang.«and/2», Erlang.erlang.«==/2», Erlang.erlang.«>/2», pc, rr, isMember]
          · obtain ⟨k, hk, key⟩ := leaf_new_key tB gA l
            have nf : Term.compareExact (Term.fuel (Term.list l) (.atom "false")) (Term.list l) (.atom "false") ≠ .eq ∧
                Term.compareExact (Term.fuel (Term.list l) (.atom "nil")) (Term.list l) (.atom "nil") ≠ .eq := by
              cases l <;> simp [Term.list]
            have sF : DescrC FunTop (TField (TD FunTop Nd L N B)) (LF (TD FunTop Nd L N B))
                (MField (TD FunTop Nd L N B)) [(.atom "tuple", .tuple #[.integer k, .atom tB, Term.list l])] :=
              descrC_one (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, tfield_lit gA hl key⟩)))))
            have sXB : DescrC FunTop (TField (TD FunTop Nd L N B)) (LF (TD FunTop Nd L N B))
                (MField (TD FunTop Nd L N B)) X := descrX_mono inty sX
            refine ⟨_, ?_, Or.inr ⟨Or.inr ⟨_, rfl, sF⟩, fun w => ?_⟩⟩
            · simp [hsa, hsb, Erlang.erlang.«=:=/2», Lynx.Except.andAlso,
                Erlang.erlang.«and/2», Erlang.erlang.«==/2», Erlang.erlang.«>/2», pc, rr, isMember, hk, nf.1, nf.2]
            · rw [← gdw_transfer_map gc gc' sub sF, ← gdw_transfer_map gc gc' sub sXB,
                ← gdw_transfer_map gc gc' sub sY, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc]
              obtain ⟨⟨name, p⟩, -, ok⟩ := gptW (TD FunTop Nd L N B) Nd exp w
              simp only
              by_cases hn : name = "tuple"
              · subst hn
                obtain ⟨v, hv⟩ := ok.2.2.2.1 rfl
                have one : mapLookup [(.atom "tuple", .tuple #[.integer k, .atom tB, Term.list l])] (.atom "tuple") =
                    some (.tuple #[.integer k, .atom tB, Term.list l]) := by simp [mapLookup]
                have hA' : ∀ e ∈ lA, TD FunTop Nd L N B e := fun e me => e0ty (elA e me)
                rw [one, hxA, hxB, dn_tupleT hv, dn_tupleT hv, dn_tupleT hv, denTF_leafO ef gA hl,
                  denTF_leafO ef gA hA', denTF_leafO ef gA elB,
                  vT_fused ef (k₁ := kA) (k₂ := kB) gA gA hA' elB hl (fun w => by simpa using sl (tB == "closed") w),
                  Bool.or_eq_true]
              · have none : mapLookup [(.atom "tuple", .tuple #[.integer k, .atom tB, Term.list l])] (.atom name) =
                    Option.none := by simp [mapLookup, hn]
                rw [none, single_other hsa hxA hn, single_other hsb hxB hn]
                simp [dn_none]
        · refine fallback _ fun c₁ c₂ r₁ r₂ => ?_
          have pc : compare n 0 = Ordering.gt ↔ 0 < n := Int.compare_eq_gt
          by_cases e₁ : tB = tA <;> by_cases e₂ : sa = 1 <;> by_cases e₃ : sb = 1 <;> by_cases e₄ : 0 < n <;>
            simp only [e₁, e₂, e₃, e₄, and_self, not_true_eq_false] at G <;>
            cases c₁ <;> cases c₂ <;>
            simp [hsa, hsb, e₁, e₂, e₃, e₄, pc, r₁, r₂, run, Erlang.erlang.«=:=/2»,
              Lynx.Except.andAlso, Erlang.erlang.«and/2», Erlang.erlang.«==/2»,
              Erlang.erlang.«>/2», isMember, boolAtom]
      · exact second
    · exact second

end


section
variable {Nd : List Term} {exp : Term → Term} {Ty Ty' Tm : Term → Prop} {K K' Ke : Nat}
  (gc : GClass FunTop Nd Ty exp K) (gc' : GClass FunTop Nd Ty' exp K')
  (ef : OptBase Ty GW (gdw Ty Nd exp) Ke) (hKe' : K' + 3 ≤ Ke)
  (sub : ∀ {x}, Ty x → Ty' x) (tmty : ∀ {a}, Tm a → Ty a)
  (mapIn : ∀ {U}, DescrC FunTop (TField Ty) (LF Ty) (MField Tm) U → Ty' (.map U))
  (mapOut : ∀ {Y}, Ty' (.map Y) → DescrC FunTop (TField Ty) (LF Ty) (MField Ty) Y)
include gc gc' ef hKe' sub tmty mapIn mapOut

/-- Fusing a type whose tuple and list literals hold elements that fuse with a type of a class holding the maps over
the fields of the first class gives up, or unites them into a type of that class. -/
theorem xc_fuseAt2 {Ein Em : Term → Prop} (inty : ∀ {a}, Ein a → Ty a) (inm : ∀ {a}, Em a → Tm a)
    (fu : FuseAt Ein Ty GW (gdw Ty Nd exp) Ke) :
    FuseAt (XC2 Nd Ein Em) Ty' GW (gdw Ty' Nd exp) Ke where
  fuse := fun {a b} n {m} ha hb _ hm => by
    have e0ty : ∀ {a}, Ein a → Ty a := inty
    rcases ha with rfl | mn | ⟨X, rfl, sX⟩
    · exact ⟨_, fuse_term_l _ _ _, Or.inl rfl⟩
    · obtain ⟨k, x, S, rfl⟩ := gc.shape _ mn
      exact ⟨_, fuse_triple_l _ _ _ _ _ _, Or.inl rfl⟩
    rcases gc'.cases hb with rfl | mn | ⟨Y, rfl, -⟩
    · exact ⟨_, fuse_term_r _ _ _, Or.inl rfl⟩
    · obtain ⟨k, x, S, rfl⟩ := gc'.shape _ mn
      exact ⟨_, fuse_triple_r _ _ _ _ _ _, Or.inl rfl⟩
    have sY := mapOut hb
    have hX : Ty' (.map X) := mapIn (descrX2_mono inty inm sX)
    obtain ⟨u, hu, urun, usem⟩ := eld_union gc' hX hb
    have run := urun m (by omega)
    obtain ⟨c₁, r₁⟩ := aob_bool (.map X)
    obtain ⟨c₂, r₂⟩ := aob_bool (.map Y)
    have second : ∃ r, (do
        let _19 ← Lynx.Except.andAlso (Elixir.Module.Types.Descr.«atom_or_bitmap_only?/1» (.map X))
          (Elixir.Module.Types.Descr.«atom_or_bitmap_only?/1» (.map Y)) Bool.true
        Lynx.Except.guard (Except.ok (_19.isMember [Term.atom "false", Term.atom "nil"]))
          (fun _ => pure (Term.atom "nil")) fun _ => Elixir.Module.Types.Descr.«bare_union/2» (D m) (.map X) (.map Y)) =
          .ok r ∧
        (r = .atom "nil" ∨ (Ty' r ∧ ∀ v, gdw (Ty') Nd exp r v ↔
          gdw (Ty') Nd exp (.map X) v ∨ gdw (Ty') Nd exp (.map Y) v)) := by
      rw [r₁, r₂]
      cases c₁ <;> cases c₂ <;>
        simp [Lynx.Except.andAlso, boolAtom, isMember, run, hu, usem]
    rw [Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3».eq_def]
    simp only [getMapKeys_single]
    split
    · rename_i k₀ tag e₁ hA
      have hxA : mapLookup X (.atom "tuple") = some (.tuple ⟨[k₀, tag, e₁]⟩) := by
        cases h : mapLookup X (.atom "tuple") <;> simp_all
      obtain ⟨kA, tA, lA, eA, gA, elA⟩ := tfield_three (fieldC_tuple (sX.fields _ _ hxA)) rfl
      obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj eA
      split
      · rename_i k₁ tag₂ e₂ hB
        have hxB : mapLookup Y (.atom "tuple") = some (.tuple ⟨[k₁, tag₂, e₂]⟩) := by
          cases h : mapLookup Y (.atom "tuple") <;> simp_all
        obtain ⟨kB, tB, lB, eB, gB, elB⟩ := tfield_three (fieldC_tuple (sY.fields _ _ hxB)) rfl
        obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj eB
        obtain ⟨sa, hsa⟩ : ∃ sa : Int, Erlang.erlang.«map_size/1» (.map X) = .ok (.integer sa) :=
          ⟨_, by simp [Erlang.erlang.«map_size/1»]; rfl⟩
        obtain ⟨sb, hsb⟩ : ∃ sb : Int, Erlang.erlang.«map_size/1» (.map Y) = .ok (.integer sb) :=
          ⟨_, by simp [Erlang.erlang.«map_size/1»]; rfl⟩
        have fallback : ∀ (x : Except Exception Term),
            (∀ c₁ c₂ : Bool, Elixir.Module.Types.Descr.«atom_or_bitmap_only?/1» (.map X) = .ok (boolAtom c₁) →
              Elixir.Module.Types.Descr.«atom_or_bitmap_only?/1» (.map Y) = .ok (boolAtom c₂) →
              x = .ok (if c₁ && c₂ then u else .atom "nil")) →
            ∃ r, x = .ok r ∧ (r = .atom "nil" ∨ (Ty' r ∧ ∀ v,
              gdw (Ty') Nd exp r v ↔
                gdw (Ty') Nd exp (.map X) v ∨ gdw (Ty') Nd exp (.map Y) v)) := by
          intro x hx
          refine ⟨_, hx c₁ c₂ r₁ r₂, ?_⟩
          cases c₁ <;> cases c₂ <;> simp [hu, usem]
        by_cases G : tB = tA ∧ sa = 1 ∧ sb = 1 ∧ 0 < n
        · obtain ⟨rfl, rfl, rfl, pos⟩ := G
          have pc : compare n 0 = Ordering.gt := by exact Int.compare_eq_gt.mpr pos
          obtain ⟨r, rr, out⟩ := fuse_elements_sem ef e0ty fu (m := m) (by omega) (n - 1)
            lA lB [] elA elB (by simp)
          rcases out with rfl | ⟨l, rfl, hl, ll, sl⟩
          · refine ⟨_, ?_, Or.inl rfl⟩
            simp only [Term.list] at rr
            simp [hsa, hsb, Erlang.erlang.«=:=/2», Lynx.Except.andAlso,
              Erlang.erlang.«and/2», Erlang.erlang.«==/2», Erlang.erlang.«>/2», pc, rr, isMember]
          · obtain ⟨k, hk, key⟩ := leaf_new_key tB gA l
            have nf : Term.compareExact (Term.fuel (Term.list l) (.atom "false")) (Term.list l) (.atom "false") ≠ .eq ∧
                Term.compareExact (Term.fuel (Term.list l) (.atom "nil")) (Term.list l) (.atom "nil") ≠ .eq := by
              cases l <;> simp [Term.list]
            have sF : DescrC FunTop (TField (Ty)) (LF (Ty))
                (MField (Ty)) [(.atom "tuple", .tuple #[.integer k, .atom tB, Term.list l])] :=
              descrC_one (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, tfield_lit gA hl key⟩)))))
            have sFm : DescrC FunTop (TField Ty) (LF Ty)
                (MField Tm) [(.atom "tuple", .tuple #[.integer k, .atom tB, Term.list l])] :=
              descrC_one (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, tfield_lit gA hl key⟩)))))
            have sXB : DescrC FunTop (TField (Ty)) (LF (Ty))
                (MField (Ty)) X := descrX2_mono inty (fun h => tmty (inm h)) sX
            refine ⟨_, ?_, Or.inr ⟨mapIn sFm, fun w => ?_⟩⟩
            · simp [hsa, hsb, Erlang.erlang.«=:=/2», Lynx.Except.andAlso,
                Erlang.erlang.«and/2», Erlang.erlang.«==/2», Erlang.erlang.«>/2», pc, rr, isMember, hk, nf.1, nf.2]
            · rw [← gdw_transfer_map gc gc' sub sF, ← gdw_transfer_map gc gc' sub sXB,
                ← gdw_transfer_map gc gc' sub sY, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc]
              obtain ⟨⟨name, p⟩, -, ok⟩ := gptW (Ty) Nd exp w
              simp only
              by_cases hn : name = "tuple"
              · subst hn
                obtain ⟨v, hv⟩ := ok.2.2.2.1 rfl
                have one : mapLookup [(.atom "tuple", .tuple #[.integer k, .atom tB, Term.list l])] (.atom "tuple") =
                    some (.tuple #[.integer k, .atom tB, Term.list l]) := by simp [mapLookup]
                have hA' : ∀ e ∈ lA, Ty e := fun e me => e0ty (elA e me)
                rw [one, hxA, hxB, dn_tupleT hv, dn_tupleT hv, dn_tupleT hv, denTF_leafO ef gA hl,
                  denTF_leafO ef gA hA', denTF_leafO ef gA elB,
                  vT_fused ef (k₁ := kA) (k₂ := kB) gA gA hA' elB hl (fun w => by simpa using sl (tB == "closed") w),
                  Bool.or_eq_true]
              · have none : mapLookup [(.atom "tuple", .tuple #[.integer k, .atom tB, Term.list l])] (.atom name) =
                    Option.none := by simp [mapLookup, hn]
                rw [none, single_other hsa hxA hn, single_other hsb hxB hn]
                simp [dn_none]
        · refine fallback _ fun c₁ c₂ r₁ r₂ => ?_
          have pc : compare n 0 = Ordering.gt ↔ 0 < n := Int.compare_eq_gt
          by_cases e₁ : tB = tA <;> by_cases e₂ : sa = 1 <;> by_cases e₃ : sb = 1 <;> by_cases e₄ : 0 < n <;>
            simp only [e₁, e₂, e₃, e₄, and_self, not_true_eq_false] at G <;>
            cases c₁ <;> cases c₂ <;>
            simp [hsa, hsb, e₁, e₂, e₃, e₄, pc, r₁, r₂, run, Erlang.erlang.«=:=/2»,
              Lynx.Except.andAlso, Erlang.erlang.«and/2», Erlang.erlang.«==/2»,
              Erlang.erlang.«>/2», isMember, boolAtom]
      · exact second
    · exact second

end

section
variable {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X) (cov : GroupCovers Nd)
include g no cov

/-- Element fusions of the nested types of a depth with the types of any deeper depth. -/
theorem td_fuseAt : ∀ d C, d ≤ C → ∃ Ke,
    FuseAt (TD FunTop Nd L N d) (TD FunTop Nd L N (C + 1)) GW (gdw (TD FunTop Nd L N (C + 1)) Nd exp) Ke
  | 0, C, _ => by
    obtain ⟨K, gc, -⟩ := gclass_depth g no C
    obtain ⟨K', gc', -⟩ := gclass_depth g no (C + 1)
    have ef := class_optBase gc (td_tyT g no C) cov
    exact ⟨K + K' + 15, (xc_fuseAt gc gc' (ef.mono (by omega)) (by omega) (by omega) (Ein := E0 Nd L N)
      (fun h => e0_td h) (e0_fuseAt gc (Ke := K + K' + 15) (by omega) fun h => e0_td h)).restrict
      (fun h => td0_xc h) (Nat.le_refl _)⟩
  | d + 1, C, h => by
    obtain ⟨C', rfl⟩ : ∃ C', C = C' + 1 := ⟨C - 1, by omega⟩
    obtain ⟨Ke, fu⟩ := td_fuseAt d C' (by omega)
    obtain ⟨K, gc, -⟩ := gclass_depth g no (C' + 1)
    obtain ⟨K', gc', -⟩ := gclass_depth g no (C' + 1 + 1)
    obtain ⟨Kd, gcd, -⟩ := gclass_depth g no d
    have ef := class_optBase gc (td_tyT g no (C' + 1)) cov
    exact ⟨max Ke (K + K' + 15), (xc_fuseAt gc gc' (ef.mono (by omega)) (by omega) (by omega)
      (Ein := TD FunTop Nd L N d) (fun h => td_mono (by omega) h) (fu.restrict id (Nat.le_max_left _ _))).restrict
      (fun h => td_xc gcd h) (Nat.le_refl _)⟩

include mfx

/-- Optimized unions of the nested types of every depth over a group without map nor function constructors run at
every seen set, from some call depth, and give types of some depth holding the union of their values. -/
theorem td_opt_union : ∀ d, ∃ B Ke, d ≤ B ∧ ∀ S,
    OptUAt (TD FunTop Nd L N d) (TD FunTop Nd L N d) (TD FunTop Nd L N B) GW (gdw (TD FunTop Nd L N B) Nd exp) Ke S
  | 0 => let ⟨B, Ke, h⟩ := td0_opt_union g no mfx cov; ⟨B, Ke, Nat.zero_le _, h⟩
  | d + 1 => by
    obtain ⟨B, Ke, hB, ih⟩ := td_opt_union d
    obtain ⟨Kf, fu⟩ := td_fuseAt g no cov d B hB
    obtain ⟨K₁, gc₁, -⟩ := gclass_depth g no B
    obtain ⟨K, gc, -⟩ := gclass_depth g no (B + 1)
    obtain ⟨K', gc', -⟩ := gclass_depth g no (B + 1 + 1)
    obtain ⟨Kd, gcd, -⟩ := gclass_depth g no d
    exact ⟨B + 1 + 1, _, by omega, union_level g no mfx cov (Ein := TD FunTop Nd L N d) (Ke := max Ke Kf)
      (fun h => e0_td h) gc gc' (fun h => td_mono (by omega) h) (fun h => ⟨td_xc gcd h, td_mono (by omega) h⟩)
      (fu.restrict id (Nat.le_max_right _ _))
      (fun S => (optU_lift gc₁ gc (by omega) (fun h => td_mono hB h) (ih S)).restrict id id id
        (Nat.le_max_left _ _))⟩

end

/-! Groups of contractive equations without function constructors. -/

section
variable {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk False S A) {n : Term} (hn : VarOf S n)
include env hn

/-- Contractive equations without function constructors, whose arguments compare equal only when equal: for any
finitely many given terms, there is a deep invariant covering them under which, for every nesting depth `d`, from some
call depth, at every seen set, the optimized union and intersection of any two types of depth `d` over the group (the
top type, its nodes, and maps whose tuple, list and map literals hold types of depth `d - 1`, down to basic types and
nodes) run and give types of some fixed depth holding the union or intersection of their values. -/
theorem env_nest_opt (dis : ArgsDistinct A n) (extra : List Term) :
    ∃ L N, (∀ t ∈ extra, HashD N (· ∈ L) t) ∧ ∀ d,
      (∃ B Ke, ∀ S',
        OptUAt (TD FunTop (groupNodes k S A n) L N d) (TD FunTop (groupNodes k S A n) L N d)
          (TD FunTop (groupNodes k S A n) L N B) GW
          (gdw (TD FunTop (groupNodes k S A n) L N B) (groupNodes k S A n) nodeExp) Ke S') ∧
      (∃ B Ke, ∀ S',
        OptIAt (TD FunTop (groupNodes k S A n) L N d) (TD FunTop (groupNodes k S A n) L N d)
          (TD FunTop (groupNodes k S A n) L N B) GW
          (gdw (TD FunTop (groupNodes k S A n) L N B) (groupNodes k S A n) nodeExp) Ke S') := by
  obtain ⟨L, N, g, hx⟩ := group_ok_ext (k := k) env hn extra
  have no := nodesOk_of env hn dis g
  have mfx := group_mfx env hn g
  have cov := env_covers (k := k) env hn
  refine ⟨L, N, hx, fun d => ⟨?_, ?_⟩⟩
  · obtain ⟨B, Ke, -, h⟩ := td_opt_union g no mfx cov d; exact ⟨B, Ke, h⟩
  · obtain ⟨B, Ke, -, h⟩ := td_opt_inter g no mfx cov d; exact ⟨B, Ke, h⟩

end

end Elixir.STTDescrProofsTest.Nest
