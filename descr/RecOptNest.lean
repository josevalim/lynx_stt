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
def XC2 (Fn : Term → Prop) (Nd : List Term) (Ein Em : Term → Prop) (x : Term) : Prop :=
  x = .atom "term" ∨ x ∈ Nd ∨ ∃ M, x = .map M ∧ DescrC Fn (TField Ein) (LF Ein) (MField Em) M

/-- Types whose literals hold elements of `Ein`. -/
abbrev XC (Fn : Term → Prop) (Nd : List Term) (Ein : Term → Prop) : Term → Prop := XC2 Fn Nd Ein Ein

/-- Fields of maps whose tuple and list literals hold elements of `Ein` and whose map literals hold elements of
`Em`. -/
abbrev XF2 (Fn Ein Em : Term → Prop) : String → Term → Prop := FieldC Fn (TField Ein) (LF Ein) (MField Em)

theorem descrX2_mono {Fn : Term → Prop} {E E' Em Em' : Term → Prop} (sub : ∀ {a}, E a → E' a) (subm : ∀ {a}, Em a → Em' a)
    {M : List (Term × Term)} (sM : DescrC Fn (TField E) (LF E) (MField Em) M) :
    DescrC Fn (TField E') (LF E') (MField Em') M :=
  sM.monoF id (OField.mono fun _ h => TLit.mono (fun _ h => sub h) h)
    (fun h => h.mono fun _ h => LLit.mono (fun _ h => sub h) h) (OField.mono fun _ h => MLit.mono (fun _ h => subm h) h)

theorem xf2_up {Fn : Term → Prop} {Ein Em Ty Tm : Term → Prop} (inty : ∀ {a}, Ein a → Ty a) (inm : ∀ {a}, Em a → Tm a) {name : String}
    {x : Term} (h : XF2 Fn Ein Em name x) : FieldC Fn (TField Ty) (LF Ty) (MField Tm) name x :=
  h.monoF id (OField.mono fun _ h => TLit.mono (fun _ h => inty h) h)
    (fun h => h.mono fun _ h => LLit.mono (fun _ h => inty h) h) (OField.mono fun _ h => MLit.mono (fun _ h => inm h) h)

/-- Fields of maps whose literals hold elements of `Ein`. -/
abbrev XF (Fn Ein : Term → Prop) : String → Term → Prop := FieldC Fn (TField Ein) (LF Ein) (MField Ein)

theorem OptIAt.restrict {A B E A' B' E' : Term → Prop} {V : Type} {den : Term → V → Prop} {K K' : Nat}
    {S : List (Term × Term)} (oa : OptIAt A B E V den K S) (ha : ∀ {a}, A' a → A a) (hb : ∀ {b}, B' b → B b)
    (he : ∀ {c}, E c → E' c) (le : K ≤ K') : OptIAt A' B' E' V den K' S where
  opt_interU := fun pa pb => let ⟨c, hc, run, sem⟩ := oa.opt_interU (ha pa) (hb pb)
    ⟨c, he hc, fun m hm => run m (by omega), sem⟩

theorem OptUAt.restrict {A B E A' B' E' : Term → Prop} {V : Type} {den : Term → V → Prop} {K K' : Nat}
    {S : List (Term × Term)} (oa : OptUAt A B E V den K S) (ha : ∀ {a}, A' a → A a) (hb : ∀ {b}, B' b → B b)
    (he : ∀ {c}, E c → E' c) (le : K ≤ K') : OptUAt A' B' E' V den K' S where
  opt_unionU := fun pa pb => let ⟨c, hc, run, sem⟩ := oa.opt_unionU (ha pa) (hb pb)
    ⟨c, he hc, fun m hm => run m (by omega), sem⟩

theorem FuseAt.restrict {Ein E Ein' : Term → Prop} {V : Type} {den : Term → V → Prop} {K K' : Nat}
    (fu : FuseAt Ein E V den K) (ha : ∀ {a}, Ein' a → Ein a) (le : K ≤ K') : FuseAt Ein' E V den K' where
  fuseU := fun n pa pb ne => let ⟨r, run, out⟩ := fu.fuseU n (ha pa) pb ne
    ⟨r, fun m hm => run m (by omega), out⟩

theorem xf_up {Fn : Term → Prop} {Ein Ty : Term → Prop} (inty : ∀ {a}, Ein a → Ty a) {name : String} {x : Term} (h : XF Fn Ein name x) :
    FieldC Fn (TField Ty) (LF Ty) (MField Ty) name x :=
  h.monoF id (OField.mono fun _ h => TLit.mono (fun _ h => inty h) h)
    (fun h => h.mono fun _ h => LLit.mono (fun _ h => inty h) h) (OField.mono fun _ h => MLit.mono (fun _ h => inty h) h)

theorem descrX_mono {Fn : Term → Prop} {Ein Ein' : Term → Prop} (sub : ∀ {a}, Ein a → Ein' a) {M : List (Term × Term)}
    (sM : DescrC Fn (TField Ein) (LF Ein) (MField Ein) M) : DescrC Fn (TField Ein') (LF Ein') (MField Ein') M :=
  ⟨sM.keys, fun name x hx => xf_up sub (sM.fields name x hx)⟩

theorem XC.mono {Fn : Term → Prop} {Nd : List Term} {Ein Ein' : Term → Prop} (sub : ∀ {a}, Ein a → Ein' a) {x : Term}
    (h : XC Fn Nd Ein x) : XC Fn Nd Ein' x := by
  rcases h with h | h | ⟨M, rfl, sM⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨M, rfl, descrX_mono sub sM⟩)


/-! Optimized intersections and unions of fields over elements whose own operations run at every seen set. -/

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty Ein : Term → Prop} {exp : Term → Term} {K Ke : Nat}
  (gc : GClass Fn Nd Ty exp K) (ef : OptBase Ty GW (gdw Ty Nd exp) Ke) (hKe : K + 3 ≤ Ke)
  (inty : ∀ {a}, Ein a → Ty a)
include gc ef hKe inty

omit ef hKe inty in
theorem trm_den {Tm : Term → Prop} (tmty : ∀ {a}, Tm a → Ty a) {z : Term} (hz : MField Tm z) (w : MW GW) :
    denMF Tm (gdw Ty Nd exp) z w = denMF Ty (gdw Ty Nd exp) z w :=
  denMF_sub (fun _ h => tmty h) (lit_ty gc) hz w

/-- Optimized intersections of fields whose tuple and list literals hold elements of `Ein` and whose map literals hold
elements of `Em`, over element operations that run at every seen set, with the map literals' results in `Tm`. -/
theorem xf_opt_inter2U {Em Tm : Term → Prop} (efm : OptBase Tm GW (gdw Ty Nd exp) Ke) (inm : ∀ {a}, Em a → Tm a)
    (tmty : ∀ {a}, Tm a → Ty a) (tinm : Em (.atom "term")) (ninm : Em (.map []))
    (oi : ∀ S, OptIAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) (oim : ∀ S, OptIAt Em Em Tm GW (gdw Ty Nd exp) Ke S)
    {name : String} {x y : Term}
    (fx : XF2 Fn Ein Em name x) (fy : XF2 Fn Ein Em name y) (S : List (Term × Term)) :
    ∃ w, (∀ m, Ke + 3 ≤ m → Elixir.Module.Types.Descr.«opt_intersection/4» (D m) (.atom name) x y (.map S) = .ok w) ∧
      (kept (.atom name, w) = Bool.true → FieldC Fn (TField Ty) (LF Ty) (MField Tm) name w) ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (keptO name w) p = (dn name (some x) p && dn name (some y) p) := by
  have hK := gc.hK
  have up := fun {name x} (h : XF2 Fn Ein Em name x) => xf2_up (Ty := Ty) (Tm := Ty) inty (fun h => tmty (inm h)) h
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨w, run, k, sem⟩ := fieldC_inter (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega) (up fx) (up fy)
    exact ⟨w, fun m _ => by rw [opt_inter4_eq _ (Or.inl rfl), ← run]; rfl, fun kw => fieldC_nomap (k kw).1 (by decide), sem⟩
  · obtain ⟨w, run, k, sem⟩ := fieldC_inter (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega) (up fx) (up fy)
    exact ⟨w, fun m _ => by rw [opt_inter4_eq _ (Or.inr (Or.inl rfl)), ← run]; rfl, fun kw => fieldC_nomap (k kw).1 (by decide),
      sem⟩
  · obtain ⟨w, run, k, sem⟩ := fieldC_inter (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega) (up fx) (up fy)
    exact ⟨w, fun m hm => by rw [opt_inter4_eq _ (Or.inr (Or.inr rfl)), ← run]; obtain ⟨n, rfl, -⟩ := succ_of_le (show 1 ≤ m by omega); exact fun_inter_congr n (Ke + 2) (gc.fn.ops.funF (fieldC_fun (up fx))) (gc.fn.ops.funF (fieldC_fun (up fy))), fun kw => fieldC_nomap (k kw).1 (by decide),
      sem⟩
  · have wx := fieldC_list (up fx)
    have wy := fieldC_list (up fy)
    obtain ⟨w, run, fw, sem⟩ := nl_opt_interU ef inty (P := LLit Ein) id
      (fieldC_list fx) (fieldC_list fy) S (fun _ _ S' _ _ _ => oi S')
    refine ⟨w, fun m hm => run m (by omega), fun _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩))), fun p ok => ?_⟩
    obtain ⟨v, lv, hv⟩ := ok.2.2.1 rfl
    cases k : kept (.atom "list", w)
    · rw [keptO_false k, dn_none, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv, ← sem v lv,
        dropped_bdd (by rw [kept_name]; exact k) (lf_nz fw), nl_dL_bot]
    · rw [keptO_true k, dn_listL (tyBase gc) fw hv, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv,
        sem v lv]
  · obtain ⟨w, run, fw, sem⟩ := opt_tuple_inter_valU ef inty (P := TLit Ein) id
      (fieldC_tuple fx) (fieldC_tuple fy) S (fun _ _ S' _ _ _ => oi S')
    refine ⟨w, fun m hm => by simpa [Elixir.Module.Types.Descr.«opt_intersection/4»] using run m (by omega),
      fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩)))), fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.1 rfl
    cases k : kept (.atom "tuple", w)
    · rw [keptO_false k, dn_none, dn_tupleT hv, dn_tupleT hv, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (tfield_nz fw), denTF_bot]
    · rw [keptO_true k, dn_tupleT hv, dn_tupleT hv, dn_tupleT hv, sem]
  · have mx := OField.mono (fun _ h => MLit.mono (fun _ h => inm h) h) (fieldC_map fx)
    have my := OField.mono (fun _ h => MLit.mono (fun _ h => inm h) h) (fieldC_map fy)
    obtain ⟨w, run, fw, sem⟩ := opt_map_inter_valU efm inm tinm ninm (fieldC_map fx) (fieldC_map fy) S
      (fun _ _ S' _ _ _ => oim S')
    refine ⟨w, fun m hm => by simpa [Elixir.Module.Types.Descr.«opt_intersection/4»] using run m (by omega),
      fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, fw⟩)))), fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.2.1 rfl
    cases k : kept (.atom "map", w)
    · rw [keptO_false k, dn_none, dn_mapW hv, dn_mapW hv, ← trm_den gc tmty mx, ← trm_den gc tmty my, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (mfield_nz fw), denMF_bot]
    · rw [keptO_true k, dn_mapW hv, dn_mapW hv, dn_mapW hv, ← trm_den gc tmty mx, ← trm_den gc tmty my,
        ← trm_den gc tmty fw, sem]

/-- Optimized intersections of fields whose tuple and list literals hold elements of `Ein` and whose map literals hold
elements of `Em`, over element operations that run at every seen set, with the map literals' results in `Tm`. -/
theorem xf_opt_inter2 {Em Tm : Term → Prop} (efm : OptBase Tm GW (gdw Ty Nd exp) Ke) (inm : ∀ {a}, Em a → Tm a)
    (tmty : ∀ {a}, Tm a → Ty a) (tinm : Em (.atom "term")) (ninm : Em (.map []))
    (oi : ∀ S, OptIAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) (oim : ∀ S, OptIAt Em Em Tm GW (gdw Ty Nd exp) Ke S)
    {name : String} {x y : Term}
    (fx : XF2 Fn Ein Em name x) (fy : XF2 Fn Ein Em name y) (S : List (Term × Term)) {m : Nat} (hm : Ke + 3 ≤ m) :
    ∃ w, Elixir.Module.Types.Descr.«opt_intersection/4» (D m) (.atom name) x y (.map S) = .ok w ∧
      (kept (.atom name, w) = Bool.true → FieldC Fn (TField Ty) (LF Ty) (MField Tm) name w) ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (keptO name w) p = (dn name (some x) p && dn name (some y) p) :=
  let ⟨w, run, rest⟩ := xf_opt_inter2U gc ef hKe inty efm inm tmty tinm ninm oi oim fx fy S; ⟨w, run m hm, rest⟩

/-- Optimized unions of fields whose tuple and list literals hold elements of `Ein` and whose map literals hold
elements of `Em`, over element operations that run at every seen set, with the map literals' results in `Tm`. -/
theorem xf_opt_union2U {Em Tm : Term → Prop} (efm : OptBase Tm GW (gdw Ty Nd exp) Ke) (inm : ∀ {a}, Em a → Tm a)
    (tmty : ∀ {a}, Tm a → Ty a) (fu : FuseAt Ein Ty GW (gdw Ty Nd exp) Ke)
    (oum : ∀ S, OptUAt Em Em Tm GW (gdw Ty Nd exp) Ke S)
    {name : String} {x y : Term}
    (fx : XF2 Fn Ein Em name x) (fy : XF2 Fn Ein Em name y) (S : List (Term × Term)) :
    ∃ u, (∀ m, Ke + 3 ≤ m → Elixir.Module.Types.Descr.«opt_union/4» (D m) (.atom name) x y (.map S) = .ok u) ∧
      FieldC Fn (TField Ty) (LF Ty) (MField Tm) name u ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (some u) p = (dn name (some x) p || dn name (some y) p) := by
  have hK := gc.hK
  have up := fun {name x} (h : XF2 Fn Ein Em name x) => xf2_up (Ty := Ty) (Tm := Ty) inty (fun h => tmty (inm h)) h
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨w, run, fw, sem, -⟩ := fieldC_union (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega) (up fx) (up fy)
    exact ⟨w, fun m _ => by rw [opt_union4_eq _ (Or.inl rfl), ← run]; rfl, fieldC_nomap fw (by decide), sem⟩
  · obtain ⟨w, run, fw, sem, -⟩ := fieldC_union (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega) (up fx) (up fy)
    exact ⟨w, fun m _ => by rw [opt_union4_eq _ (Or.inr (Or.inl rfl)), ← run]; rfl, fieldC_nomap fw (by decide), sem⟩
  · obtain ⟨w, run, fw, sem, -⟩ := fieldC_union (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega) (up fx) (up fy)
    exact ⟨w, fun m hm => by rw [opt_union4_eq _ (Or.inr (Or.inr (Or.inl rfl))), ← run]; obtain ⟨n, rfl, -⟩ := succ_of_le (show 1 ≤ m by omega); exact fun_union_congr n (Ke + 2) (gc.fn.ops.funF (fieldC_fun (up fx))) (gc.fn.ops.funF (fieldC_fun (up fy))), fieldC_nomap fw (by decide), sem⟩
  · have wx := fieldC_list (up fx)
    have wy := fieldC_list (up fy)
    obtain ⟨w, run, fw, sem, -⟩ := nl_opt_union ef wx wy
    refine ⟨w, fun _ _ => run _ _, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩))), fun p ok => ?_⟩
    obtain ⟨v, -, hv⟩ := ok.2.2.1 rfl
    rw [dn_listL (tyBase gc) fw hv, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv, sem]
  · obtain ⟨w, run, fw, sem⟩ := opt_tuple_union_semU ef inty fu
      (fieldC_tuple fx) (fieldC_tuple fy)
    refine ⟨w, fun m hm => by simpa [Elixir.Module.Types.Descr.«opt_union/4»] using run m (by omega),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩)))), fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.1 rfl
    rw [dn_tupleT hv, dn_tupleT hv, dn_tupleT hv, sem]
  · have mx := OField.mono (fun _ h => MLit.mono (fun _ h => inm h) h) (fieldC_map fx)
    have my := OField.mono (fun _ h => MLit.mono (fun _ h => inm h) h) (fieldC_map fy)
    obtain ⟨w, run, fw, -, sem⟩ := opt_map_union_semU efm inm (fieldC_map fx) (fieldC_map fy) S
      (fun _ _ S' _ _ _ => oum S')
    refine ⟨w, fun m hm => by simpa [Elixir.Module.Types.Descr.«opt_union/4»] using run m (by omega),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, fw⟩)))), fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.2.1 rfl
    rw [dn_mapW hv, dn_mapW hv, dn_mapW hv, ← trm_den gc tmty mx, ← trm_den gc tmty my, ← trm_den gc tmty fw, sem]

/-- Optimized unions of fields whose tuple and list literals hold elements of `Ein` and whose map literals hold
elements of `Em`, over element operations that run at every seen set, with the map literals' results in `Tm`. -/
theorem xf_opt_union2 {Em Tm : Term → Prop} (efm : OptBase Tm GW (gdw Ty Nd exp) Ke) (inm : ∀ {a}, Em a → Tm a)
    (tmty : ∀ {a}, Tm a → Ty a) (fu : FuseAt Ein Ty GW (gdw Ty Nd exp) Ke)
    (oum : ∀ S, OptUAt Em Em Tm GW (gdw Ty Nd exp) Ke S)
    {name : String} {x y : Term}
    (fx : XF2 Fn Ein Em name x) (fy : XF2 Fn Ein Em name y) (S : List (Term × Term)) {m : Nat} (hm : Ke + 3 ≤ m) :
    ∃ u, Elixir.Module.Types.Descr.«opt_union/4» (D m) (.atom name) x y (.map S) = .ok u ∧
      FieldC Fn (TField Ty) (LF Ty) (MField Tm) name u ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (some u) p = (dn name (some x) p || dn name (some y) p) :=
  let ⟨u, run, rest⟩ := xf_opt_union2U gc ef hKe inty efm inm tmty fu oum fx fy S; ⟨u, run m hm, rest⟩

/-- Optimized intersections of fields over elements whose optimized intersections run at every seen set. -/
theorem xf_opt_interU (tin : Ein (.atom "term")) (nin : Ein (.map []))
    (oi : ∀ S, OptIAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) {name : String} {x y : Term}
    (fx : XF Fn Ein name x) (fy : XF Fn Ein name y) (S : List (Term × Term)) :
    ∃ w, (∀ m, Ke + 3 ≤ m → Elixir.Module.Types.Descr.«opt_intersection/4» (D m) (.atom name) x y (.map S) = .ok w) ∧
      (kept (.atom name, w) = Bool.true → FieldC Fn (TField Ty) (LF Ty) (MField Ty) name w) ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (keptO name w) p = (dn name (some x) p && dn name (some y) p) := by
  have hK := gc.hK
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨w, run, k, sem⟩ := fieldC_inter (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega)
      (xf_up inty fx) (xf_up inty fy)
    exact ⟨w, fun m _ => by rw [opt_inter4_eq _ (Or.inl rfl), ← run]; rfl, fun kw => (k kw).1, sem⟩
  · obtain ⟨w, run, k, sem⟩ := fieldC_inter (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega)
      (xf_up inty fx) (xf_up inty fy)
    exact ⟨w, fun m _ => by rw [opt_inter4_eq _ (Or.inr (Or.inl rfl)), ← run]; rfl, fun kw => (k kw).1, sem⟩
  · obtain ⟨w, run, k, sem⟩ := fieldC_inter (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega)
      (xf_up inty fx) (xf_up inty fy)
    exact ⟨w, fun m hm => by rw [opt_inter4_eq _ (Or.inr (Or.inr rfl)), ← run]; obtain ⟨n, rfl, -⟩ := succ_of_le (show 1 ≤ m by omega); exact fun_inter_congr n (Ke + 2) (gc.fn.ops.funF (fieldC_fun (xf_up inty fx))) (gc.fn.ops.funF (fieldC_fun (xf_up inty fy))), fun kw => (k kw).1, sem⟩
  · have wx := fieldC_list (xf_up inty fx)
    have wy := fieldC_list (xf_up inty fy)
    obtain ⟨w, run, fw, sem⟩ := nl_opt_interU ef inty (P := LLit Ein) id
      (fieldC_list fx) (fieldC_list fy) S (fun _ _ S' _ _ _ => oi S')
    refine ⟨w, fun m hm => run m (by omega), fun _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩))), fun p ok => ?_⟩
    obtain ⟨v, lv, hv⟩ := ok.2.2.1 rfl
    cases k : kept (.atom "list", w)
    · rw [keptO_false k, dn_none, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv, ← sem v lv,
        dropped_bdd (by rw [kept_name]; exact k) (lf_nz fw), nl_dL_bot]
    · rw [keptO_true k, dn_listL (tyBase gc) fw hv, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv,
        sem v lv]
  · obtain ⟨w, run, fw, sem⟩ := opt_tuple_inter_valU ef inty (P := TLit Ein) id
      (fieldC_tuple fx) (fieldC_tuple fy) S (fun _ _ S' _ _ _ => oi S')
    refine ⟨w, fun m hm => by simpa [Elixir.Module.Types.Descr.«opt_intersection/4»] using run m (by omega),
      fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩)))), fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.1 rfl
    cases k : kept (.atom "tuple", w)
    · rw [keptO_false k, dn_none, dn_tupleT hv, dn_tupleT hv, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (tfield_nz fw), denTF_bot]
    · rw [keptO_true k, dn_tupleT hv, dn_tupleT hv, dn_tupleT hv, sem]
  · obtain ⟨w, run, fw, sem⟩ := opt_map_inter_valU ef inty tin nin (fieldC_map fx) (fieldC_map fy) S
      (fun _ _ S' _ _ _ => oi S')
    refine ⟨w, fun m hm => by simpa [Elixir.Module.Types.Descr.«opt_intersection/4»] using run m (by omega),
      fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, fw⟩)))), fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.2.1 rfl
    cases k : kept (.atom "map", w)
    · rw [keptO_false k, dn_none, dn_mapW hv, dn_mapW hv, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (mfield_nz fw), denMF_bot]
    · rw [keptO_true k, dn_mapW hv, dn_mapW hv, dn_mapW hv, sem]

/-- Optimized intersections of fields over elements whose optimized intersections run at every seen set. -/
theorem xf_opt_inter (tin : Ein (.atom "term")) (nin : Ein (.map []))
    (oi : ∀ S, OptIAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) {name : String} {x y : Term}
    (fx : XF Fn Ein name x) (fy : XF Fn Ein name y) (S : List (Term × Term)) {m : Nat} (hm : Ke + 3 ≤ m) :
    ∃ w, Elixir.Module.Types.Descr.«opt_intersection/4» (D m) (.atom name) x y (.map S) = .ok w ∧
      (kept (.atom name, w) = Bool.true → FieldC Fn (TField Ty) (LF Ty) (MField Ty) name w) ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (keptO name w) p = (dn name (some x) p && dn name (some y) p) :=
  let ⟨w, run, rest⟩ := xf_opt_interU gc ef hKe inty tin nin oi fx fy S; ⟨w, run m hm, rest⟩

/-- Optimized unions of fields over elements whose optimized unions run at every seen set, and which fuse. -/
theorem xf_opt_unionU (fu : FuseAt Ein Ty GW (gdw Ty Nd exp) Ke)
    (ou : ∀ S, OptUAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) {name : String} {x y : Term}
    (fx : XF Fn Ein name x) (fy : XF Fn Ein name y) (S : List (Term × Term)) :
    ∃ u, (∀ m, Ke + 3 ≤ m → Elixir.Module.Types.Descr.«opt_union/4» (D m) (.atom name) x y (.map S) = .ok u) ∧
      FieldC Fn (TField Ty) (LF Ty) (MField Ty) name u ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (some u) p = (dn name (some x) p || dn name (some y) p) := by
  have hK := gc.hK
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨w, run, fw, sem, -⟩ := fieldC_union (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega)
      (xf_up inty fx) (xf_up inty fy)
    exact ⟨w, fun m _ => by rw [opt_union4_eq _ (Or.inl rfl), ← run]; rfl, fw, sem⟩
  · obtain ⟨w, run, fw, sem, -⟩ := fieldC_union (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega)
      (xf_up inty fx) (xf_up inty fy)
    exact ⟨w, fun m _ => by rw [opt_union4_eq _ (Or.inr (Or.inl rfl)), ← run]; rfl, fw, sem⟩
  · obtain ⟨w, run, fw, sem, -⟩ := fieldC_union (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega)
      (xf_up inty fx) (xf_up inty fy)
    exact ⟨w, fun m hm => by rw [opt_union4_eq _ (Or.inr (Or.inr (Or.inl rfl))), ← run]; obtain ⟨n, rfl, -⟩ := succ_of_le (show 1 ≤ m by omega); exact fun_union_congr n (Ke + 2) (gc.fn.ops.funF (fieldC_fun (xf_up inty fx))) (gc.fn.ops.funF (fieldC_fun (xf_up inty fy))), fw, sem⟩
  · have wx := fieldC_list (xf_up inty fx)
    have wy := fieldC_list (xf_up inty fy)
    obtain ⟨w, run, fw, sem, -⟩ := nl_opt_union ef wx wy
    refine ⟨w, fun _ _ => run _ _, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩))), fun p ok => ?_⟩
    obtain ⟨v, -, hv⟩ := ok.2.2.1 rfl
    rw [dn_listL (tyBase gc) fw hv, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv, sem]
  · obtain ⟨w, run, fw, sem⟩ := opt_tuple_union_semU ef inty fu
      (fieldC_tuple fx) (fieldC_tuple fy)
    refine ⟨w, fun m hm => by simpa [Elixir.Module.Types.Descr.«opt_union/4»] using run m (by omega),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩)))), fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.1 rfl
    rw [dn_tupleT hv, dn_tupleT hv, dn_tupleT hv, sem]
  · obtain ⟨w, run, fw, -, sem⟩ := opt_map_union_semU ef inty (fieldC_map fx) (fieldC_map fy) S
      (fun _ _ S' _ _ _ => ou S')
    refine ⟨w, fun m hm => by simpa [Elixir.Module.Types.Descr.«opt_union/4»] using run m (by omega),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, fw⟩)))), fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.2.1 rfl
    rw [dn_mapW hv, dn_mapW hv, dn_mapW hv, sem]

/-- Optimized unions of fields over elements whose optimized unions run at every seen set, and which fuse. -/
theorem xf_opt_union (fu : FuseAt Ein Ty GW (gdw Ty Nd exp) Ke)
    (ou : ∀ S, OptUAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) {name : String} {x y : Term}
    (fx : XF Fn Ein name x) (fy : XF Fn Ein name y) (S : List (Term × Term)) {m : Nat} (hm : Ke + 3 ≤ m) :
    ∃ u, Elixir.Module.Types.Descr.«opt_union/4» (D m) (.atom name) x y (.map S) = .ok u ∧
      FieldC Fn (TField Ty) (LF Ty) (MField Ty) name u ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (some u) p = (dn name (some x) p || dn name (some y) p) :=
  let ⟨u, run, rest⟩ := xf_opt_unionU gc ef hKe inty fu ou fx fy S; ⟨u, run m hm, rest⟩

end


/-! Optimized intersections and unions of types whose literals hold such elements. -/

section
variable {Fn : Term → Prop} {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X)
  (ft : ∀ {x}, FunTop x → Fn x) {Ein : Term → Prop} (e0in : ∀ {a}, E0 Nd L N a → Ein a)
include g no mfx ft e0in

theorem xc_unf {a : Term} (ha : XC Fn Nd Ein a) :
    ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧ DescrC Fn (TField Ein) (LF Ein) (MField Ein) A := by
  have up : ∀ {A}, OMap Nd L N A → DescrC Fn (TField Ein) (LF Ein) (MField Ein) A :=
    fun sA => descrX_mono e0in ((omap_descr sA).monoF ft id id id)
  rcases ha with rfl | mn | ⟨M, rfl, sM⟩
  · obtain ⟨A, uA, sA, -⟩ := om_unf g no mfx (a := .atom "term") ⟨.atom _, Or.inl rfl⟩
    exact ⟨A, uA, up sA⟩
  · obtain ⟨A, uA, sA, -⟩ := om_unf g no mfx ⟨(g.nodes _ mn).2.2.1, Or.inr (Or.inl mn)⟩
    exact ⟨A, uA, up sA⟩
  · exact ⟨M, fun m _ => Or.inr (Or.inl rfl), sM⟩

omit g mfx ft e0in in
theorem xc_ne_none {a : Term} (ha : XC Fn Nd Ein a) (nt : a ≠ .atom "term")
    (c : Term.compare (Term.fuel a (.map [])) a (.map []) = .eq) : a = .map [] := by
  rcases ha with rfl | mn | ⟨M, rfl, -⟩
  · exact absurd rfl nt
  · obtain ⟨k, x, S, rfl⟩ := no.shape _ mn; exact absurd c triple_ne_none
  · by_cases e : M = []
    · rw [e]
    · exact absurd c (map_ne_none e)

variable {Ty : Term → Prop} {K Ke : Nat} (gc : GClass Fn Nd Ty exp K) (ef : OptBase Ty GW (gdw Ty Nd exp) Ke)
  (hKe : K + 3 ≤ Ke) (inty : ∀ {a}, Ein a → Ty a)
include gc ef hKe inty

omit ef hKe inty in
theorem xc_unfT {a : Term} (ha : XC Fn Nd Ein a) (tya : Ty a) :
    ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧ DescrC Fn (TField Ein) (LF Ein) (MField Ein) A ∧
      (∀ w, gdw Ty Nd exp a w ↔ gdw Ty Nd exp (.map A) w) := by
  obtain ⟨A, uA, sA⟩ := xc_unf g no mfx gc.ftop e0in ha
  obtain ⟨A', uA', -, eA⟩ := eld_unfTF gc tya
  obtain rfl := unf_det (uA' 3 (Nat.le_refl _)) (uA 3 (Nat.le_refl _))
  exact ⟨A', uA, sA, eA⟩

/-- Optimized intersections of types whose literals hold elements whose optimized intersections run at every seen
set. -/
theorem xc_opt_inter (tin : Ein (.atom "term")) (nin : Ein (.map []))
    (oi : ∀ S, OptIAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) {a b : Term} (ha : XC Fn Nd Ein a) (hb : XC Fn Nd Ein b)
    (tya : Ty a) (tyb : Ty b)
    (S : List (Term × Term)) {m : Nat} (hm : Ke + 5 ≤ m) :
    ∃ c, ResC Fn Ty c ∧ Elixir.Module.Types.Descr.«opt_intersection/3» (D m) a b (.map S) = .ok c ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∧ gdw Ty Nd exp b w := by
  have hK := gc.hK
  have tt := fun (w : GW) => gden_term (E := Ty) (exp := exp) (term_notin gc) w.1
  by_cases ta : a = .atom "term"
  · subst ta
    exact ⟨b, Or.inl tyb, opt_inter_term_l _ _ _, fun w => ⟨fun h => ⟨tt w, h⟩, fun h => h.2⟩⟩
  by_cases tb : b = .atom "term"
  · subst tb
    exact ⟨a, Or.inl tya, opt_inter_term_r _ _ _, fun w => ⟨fun h => ⟨h, tt w⟩, fun h => h.1⟩⟩
  obtain ⟨A, uA, sA, eA⟩ := xc_unfT g no mfx gc.ftop e0in gc ha tya
  obtain ⟨B, uB, sB, eB⟩ := xc_unfT g no mfx gc.ftop e0in gc hb tyb
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show Ke + 4 + 1 ≤ m by omega)
  obtain ⟨I, run, look, keysI⟩ := opt_inter_lookup n A B (.map S) sA.static sB.static (fun q x y hx hy => by
    obtain ⟨name, -, rfl⟩ := sA.keys q (by simp [hx])
    obtain ⟨u, run, -⟩ := xf_opt_inter gc ef hKe inty tin nin oi (sA.fields name x hx) (sB.fields name y hy) S
      (m := n) (by omega)
    exact ⟨u, run⟩)
  obtain ⟨kI, fI, semI⟩ := inter_gen2 (Fc := FieldC Fn (TField Ty) (LF Ty) (MField Ty)) (R := B) sA.keys
    (fun q x y => Elixir.Module.Types.Descr.«opt_intersection/4» (D n) q x y (.map S))
    (fun name => ⟨(look name).1, (look name).2.1, fun x y w hx hy r => by rw [(look name).2.2 x y w hx hy r]; rfl⟩)
    keysI
    (fun name x y hx hy => xf_opt_inter gc ef hKe inty tin nin oi (sA.fields name x hx) (sB.fields name y hy) S
      (m := n) (by omega))
  refine ⟨.map I, Or.inr ⟨I, rfl, ⟨kI, fI⟩⟩, ?_, fun w => ?_⟩
  · rw [unf_opt_inter _ (uA _ (by omega)) (uB _ (by omega)) ta tb]; exact run
  · rw [eA, eB, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc, semI _ _ (gptW _ _ _ w).2.2, Bool.and_eq_true]

/-- Optimized intersections of types whose literals hold elements whose optimized intersections run at every seen
set, the same at every call depth. -/
theorem xc_opt_interU (tin : Ein (.atom "term")) (nin : Ein (.map []))
    (oi : ∀ S, OptIAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) {a b : Term} (ha : XC Fn Nd Ein a) (hb : XC Fn Nd Ein b)
    (tya : Ty a) (tyb : Ty b) (S : List (Term × Term)) :
    ∃ c, ResC Fn Ty c ∧ (∀ m, Ke + 5 ≤ m → Elixir.Module.Types.Descr.«opt_intersection/3» (D m) a b (.map S) = .ok c) ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∧ gdw Ty Nd exp b w := by
  obtain ⟨c, hc, run₀, sem⟩ := xc_opt_inter g no mfx ft e0in gc ef hKe inty tin nin oi ha hb tya tyb S (Nat.le_refl _)
  refine ⟨c, hc, fun m hm => ?_, sem⟩
  rw [← run₀]
  have hK := gc.hK
  obtain ⟨A, uA, sA, -⟩ := xc_unfT g no mfx gc.ftop e0in gc ha tya
  obtain ⟨B, uB, sB, -⟩ := xc_unfT g no mfx gc.ftop e0in gc hb tyb
  let gf : Term → Term → Term → Term := fun q x y =>
    match Elixir.Module.Types.Descr.«opt_intersection/4» (D (Ke + 3)) q x y (.map S) with
    | .ok w => w | .error _ => .nil
  refine unf_inter_congr (K := Ke + 3) uA uB sA.static sB.static (.map S) gf (fun k hk q x y hx hy => ?_)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨name, -, rfl⟩ := sA.keys q (by simp [hx])
  obtain ⟨u, r, -⟩ := xf_opt_interU gc ef hKe inty tin nin oi (sA.fields name x hx) (sB.fields name y hy) S
  rw [r k hk]
  simp [gf, r (Ke + 3) (Nat.le_refl _)]

/-- Optimized unions of types whose literals hold elements whose optimized unions run at every seen set, and which
fuse. -/
theorem xc_opt_union (fu : FuseAt Ein Ty GW (gdw Ty Nd exp) Ke)
    (ou : ∀ S, OptUAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) {a b : Term} (ha : XC Fn Nd Ein a) (hb : XC Fn Nd Ein b)
    (tya : Ty a) (tyb : Ty b)
    (S : List (Term × Term)) {m : Nat} (hm : Ke + 5 ≤ m) :
    ∃ c, ResC Fn Ty c ∧ Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map S) = .ok c ∧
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
  obtain ⟨A, uA, sA, eA⟩ := xc_unfT g no mfx gc.ftop e0in gc ha tya
  obtain ⟨B, uB, sB, eB⟩ := xc_unfT g no mfx gc.ftop e0in gc hb tyb
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show Ke + 4 + 1 ≤ m by omega)
  obtain ⟨U, run, look, keysU⟩ := opt_merge_lookup n A B (.map S) (fun q x y hx hy => by
    obtain ⟨name, -, rfl⟩ := sA.keys q (by simp [hx])
    obtain ⟨u, run, -⟩ := xf_opt_union gc ef hKe inty fu ou (sA.fields name x hx) (sB.fields name y hy) S (m := n)
      (by omega)
    exact ⟨u, run⟩)
  obtain ⟨kU, fU, semU⟩ := union_gen2 (Fc := FieldC Fn (TField Ty) (LF Ty) (MField Ty)) sA.keys
    (fun name x hx => xf_up inty (sA.fields name x hx)) sB.keys (fun name x hx => xf_up inty (sB.fields name x hx))
    (fun q x y => Elixir.Module.Types.Descr.«opt_union/4» (D n) q x y (.map S)) look keysU
    (fun name x y hx hy => xf_opt_union gc ef hKe inty fu ou (sA.fields name x hx) (sB.fields name y hy) S (m := n)
      (by omega))
  refine ⟨.map U, Or.inr ⟨U, rfl, ⟨kU, fU⟩⟩, ?_, fun w => ?_⟩
  · rw [unf_opt_union _ (uA _ (by omega)) (uB _ (by omega)) ta tb na nb sA.static sB.static]; exact run
  · rw [eA, eB, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc, semU _ _ (gptW _ _ _ w).2.2, Bool.or_eq_true]

/-- Optimized unions of types whose literals hold elements whose optimized unions run at every seen set, and which
fuse, the same at every call depth. -/
theorem xc_opt_unionU (fu : FuseAt Ein Ty GW (gdw Ty Nd exp) Ke)
    (ou : ∀ S, OptUAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) {a b : Term} (ha : XC Fn Nd Ein a) (hb : XC Fn Nd Ein b)
    (tya : Ty a) (tyb : Ty b) (S : List (Term × Term)) :
    ∃ c, ResC Fn Ty c ∧ (∀ m, Ke + 5 ≤ m → Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map S) = .ok c) ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∨ gdw Ty Nd exp b w := by
  obtain ⟨c, hc, run₀, sem⟩ := xc_opt_union g no mfx ft e0in gc ef hKe inty fu ou ha hb tya tyb S (Nat.le_refl _)
  refine ⟨c, hc, fun m hm => ?_, sem⟩
  rw [← run₀]
  have hK := gc.hK
  obtain ⟨A, uA, sA, -⟩ := xc_unfT g no mfx gc.ftop e0in gc ha tya
  obtain ⟨B, uB, sB, -⟩ := xc_unfT g no mfx gc.ftop e0in gc hb tyb
  let gf : Term → Term → Term → Term := fun q x y =>
    match Elixir.Module.Types.Descr.«opt_union/4» (D (Ke + 3)) q x y (.map S) with
    | .ok w => w | .error _ => .nil
  refine unf_union_congr (K := Ke + 3) uA uB sA.static sB.static (.map S) gf (fun k hk q x y hx hy => ?_)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨name, -, rfl⟩ := sA.keys q (by simp [hx])
  obtain ⟨u, r, -⟩ := xf_opt_unionU gc ef hKe inty fu ou (sA.fields name x hx) (sB.fields name y hy) S
  rw [r k hk]
  simp [gf, r (Ke + 3) (Nat.le_refl _)]

end


/-! The same with the map literals over their own element types. -/

section
variable {Fn : Term → Prop} {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X)
  (ft : ∀ {x}, FunTop x → Fn x) {Ein Em : Term → Prop} (e0in : ∀ {a}, E0 Nd L N a → Ein a)
include g no mfx ft e0in

theorem xc2_unf {a : Term} (ha : XC2 Fn Nd Ein Em a) :
    ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧ DescrC Fn (TField Ein) (LF Ein) (MField Em) A := by
  have up : ∀ {A}, OMap Nd L N A → DescrC Fn (TField Ein) (LF Ein) (MField Em) A :=
    fun sA => descrX2_mono e0in (fun h => h.elim) (sA.monoF ft id id id)
  rcases ha with rfl | mn | ⟨M, rfl, sM⟩
  · obtain ⟨A, uA, sA, -⟩ := om_unf g no mfx (a := .atom "term") ⟨.atom _, Or.inl rfl⟩
    exact ⟨A, uA, up sA⟩
  · obtain ⟨A, uA, sA, -⟩ := om_unf g no mfx ⟨(g.nodes _ mn).2.2.1, Or.inr (Or.inl mn)⟩
    exact ⟨A, uA, up sA⟩
  · exact ⟨M, fun m _ => Or.inr (Or.inl rfl), sM⟩

omit g mfx ft e0in in
theorem xc2_ne_none {a : Term} (ha : XC2 Fn Nd Ein Em a) (nt : a ≠ .atom "term")
    (c : Term.compare (Term.fuel a (.map [])) a (.map []) = .eq) : a = .map [] := by
  rcases ha with rfl | mn | ⟨M, rfl, -⟩
  · exact absurd rfl nt
  · obtain ⟨k, x, S, rfl⟩ := no.shape _ mn; exact absurd c triple_ne_none
  · by_cases e : M = []
    · rw [e]
    · exact absurd c (map_ne_none e)

variable {Ty Tm : Term → Prop} {K Ke : Nat} (gc : GClass Fn Nd Ty exp K) (ef : OptBase Ty GW (gdw Ty Nd exp) Ke)
  (hKe : K + 3 ≤ Ke) (inty : ∀ {a}, Ein a → Ty a) (efm : OptBase Tm GW (gdw Ty Nd exp) Ke) (inm : ∀ {a}, Em a → Tm a)
  (tmty : ∀ {a}, Tm a → Ty a)
include gc ef hKe inty efm inm tmty

omit ef hKe inty efm inm tmty in
theorem xc2_unfT {a : Term} (ha : XC2 Fn Nd Ein Em a) (tya : Ty a) :
    ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧ DescrC Fn (TField Ein) (LF Ein) (MField Em) A ∧
      (∀ w, gdw Ty Nd exp a w ↔ gdw Ty Nd exp (.map A) w) := by
  obtain ⟨A, uA, sA⟩ := xc2_unf g no mfx gc.ftop e0in ha
  obtain ⟨A', uA', -, eA⟩ := eld_unfTF gc tya
  obtain rfl := unf_det (uA' 3 (Nat.le_refl _)) (uA 3 (Nat.le_refl _))
  exact ⟨A', uA, sA, eA⟩

/-- Optimized intersections of types whose tuple and list literals hold elements of `Ein` and whose map literals hold
elements of `Em`, whose optimized intersections run at every seen set. -/
theorem xc_opt_inter2 (tinm : Em (.atom "term")) (ninm : Em (.map []))
    (oi : ∀ S, OptIAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) (oim : ∀ S, OptIAt Em Em Tm GW (gdw Ty Nd exp) Ke S)
    {a b : Term} (ha : XC2 Fn Nd Ein Em a) (hb : XC2 Fn Nd Ein Em b) (tya : Ty a) (tyb : Ty b)
    (S : List (Term × Term)) {m : Nat} (hm : Ke + 5 ≤ m) :
    ∃ c, ResC2 Fn Ty Tm c ∧ Elixir.Module.Types.Descr.«opt_intersection/3» (D m) a b (.map S) = .ok c ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∧ gdw Ty Nd exp b w := by
  have hK := gc.hK
  have tt := fun (w : GW) => gden_term (E := Ty) (exp := exp) (term_notin gc) w.1
  by_cases ta : a = .atom "term"
  · subst ta
    exact ⟨b, Or.inl tyb, opt_inter_term_l _ _ _, fun w => ⟨fun h => ⟨tt w, h⟩, fun h => h.2⟩⟩
  by_cases tb : b = .atom "term"
  · subst tb
    exact ⟨a, Or.inl tya, opt_inter_term_r _ _ _, fun w => ⟨fun h => ⟨h, tt w⟩, fun h => h.1⟩⟩
  obtain ⟨A, uA, sA, eA⟩ := xc2_unfT g no mfx gc.ftop e0in gc ha tya
  obtain ⟨B, uB, sB, eB⟩ := xc2_unfT g no mfx gc.ftop e0in gc hb tyb
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show Ke + 4 + 1 ≤ m by omega)
  obtain ⟨I, run, look, keysI⟩ := opt_inter_lookup n A B (.map S) sA.static sB.static (fun q x y hx hy => by
    obtain ⟨name, -, rfl⟩ := sA.keys q (by simp [hx])
    obtain ⟨u, run, -⟩ := xf_opt_inter2 gc ef hKe inty efm inm tmty tinm ninm oi oim (sA.fields name x hx)
      (sB.fields name y hy) S (m := n) (by omega)
    exact ⟨u, run⟩)
  obtain ⟨kI, fI, semI⟩ := inter_gen2 (Fc := FieldC Fn (TField Ty) (LF Ty) (MField Tm)) (R := B) sA.keys
    (fun q x y => Elixir.Module.Types.Descr.«opt_intersection/4» (D n) q x y (.map S))
    (fun name => ⟨(look name).1, (look name).2.1, fun x y w hx hy r => by rw [(look name).2.2 x y w hx hy r]; rfl⟩)
    keysI
    (fun name x y hx hy => xf_opt_inter2 gc ef hKe inty efm inm tmty tinm ninm oi oim (sA.fields name x hx)
      (sB.fields name y hy) S (m := n) (by omega))
  refine ⟨.map I, Or.inr ⟨I, rfl, ⟨kI, fI⟩⟩, ?_, fun w => ?_⟩
  · rw [unf_opt_inter _ (uA _ (by omega)) (uB _ (by omega)) ta tb]; exact run
  · rw [eA, eB, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc, semI _ _ (gptW _ _ _ w).2.2, Bool.and_eq_true]

/-- Optimized intersections of types whose tuple and list literals hold elements of `Ein` and whose map literals hold
elements of `Em`, whose optimized intersections run at every seen set, the same at every call depth. -/
theorem xc_opt_inter2U (tinm : Em (.atom "term")) (ninm : Em (.map []))
    (oi : ∀ S, OptIAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) (oim : ∀ S, OptIAt Em Em Tm GW (gdw Ty Nd exp) Ke S)
    {a b : Term} (ha : XC2 Fn Nd Ein Em a) (hb : XC2 Fn Nd Ein Em b) (tya : Ty a) (tyb : Ty b)
    (S : List (Term × Term)) :
    ∃ c, ResC2 Fn Ty Tm c ∧
      (∀ m, Ke + 5 ≤ m → Elixir.Module.Types.Descr.«opt_intersection/3» (D m) a b (.map S) = .ok c) ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∧ gdw Ty Nd exp b w := by
  obtain ⟨c, hc, run₀, sem⟩ := xc_opt_inter2 g no mfx ft e0in gc ef hKe inty efm inm tmty tinm ninm oi oim ha hb
    tya tyb S (Nat.le_refl _)
  refine ⟨c, hc, fun m hm => ?_, sem⟩
  rw [← run₀]
  have hK := gc.hK
  obtain ⟨A, uA, sA, -⟩ := xc2_unfT g no mfx gc.ftop e0in gc ha tya
  obtain ⟨B, uB, sB, -⟩ := xc2_unfT g no mfx gc.ftop e0in gc hb tyb
  let gf : Term → Term → Term → Term := fun q x y =>
    match Elixir.Module.Types.Descr.«opt_intersection/4» (D (Ke + 3)) q x y (.map S) with
    | .ok w => w | .error _ => .nil
  refine unf_inter_congr (K := Ke + 3) uA uB sA.static sB.static (.map S) gf (fun k hk q x y hx hy => ?_)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨name, -, rfl⟩ := sA.keys q (by simp [hx])
  obtain ⟨u, r, -⟩ := xf_opt_inter2U gc ef hKe inty efm inm tmty tinm ninm oi oim (sA.fields name x hx)
    (sB.fields name y hy) S
  rw [r k hk]
  simp [gf, r (Ke + 3) (Nat.le_refl _)]

/-- Optimized unions of types whose tuple and list literals hold elements of `Ein` and whose map literals hold
elements of `Em`, whose optimized unions run at every seen set, and which fuse. -/
theorem xc_opt_union2 (fu : FuseAt Ein Ty GW (gdw Ty Nd exp) Ke)
    (oum : ∀ S, OptUAt Em Em Tm GW (gdw Ty Nd exp) Ke S)
    {a b : Term} (ha : XC2 Fn Nd Ein Em a) (hb : XC2 Fn Nd Ein Em b) (tya : Ty a) (tyb : Ty b)
    (S : List (Term × Term)) {m : Nat} (hm : Ke + 5 ≤ m) :
    ∃ c, ResC2 Fn Ty Tm c ∧ Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map S) = .ok c ∧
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
  obtain ⟨A, uA, sA, eA⟩ := xc2_unfT g no mfx gc.ftop e0in gc ha tya
  obtain ⟨B, uB, sB, eB⟩ := xc2_unfT g no mfx gc.ftop e0in gc hb tyb
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show Ke + 4 + 1 ≤ m by omega)
  obtain ⟨U, run, look, keysU⟩ := opt_merge_lookup n A B (.map S) (fun q x y hx hy => by
    obtain ⟨name, -, rfl⟩ := sA.keys q (by simp [hx])
    obtain ⟨u, run, -⟩ := xf_opt_union2 gc ef hKe inty efm inm tmty fu oum (sA.fields name x hx)
      (sB.fields name y hy) S (m := n) (by omega)
    exact ⟨u, run⟩)
  obtain ⟨kU, fU, semU⟩ := union_gen2 (Fc := FieldC Fn (TField Ty) (LF Ty) (MField Tm)) sA.keys
    (fun name x hx => xf2_up inty inm (sA.fields name x hx)) sB.keys
    (fun name x hx => xf2_up inty inm (sB.fields name x hx))
    (fun q x y => Elixir.Module.Types.Descr.«opt_union/4» (D n) q x y (.map S)) look keysU
    (fun name x y hx hy => xf_opt_union2 gc ef hKe inty efm inm tmty fu oum (sA.fields name x hx)
      (sB.fields name y hy) S (m := n) (by omega))
  refine ⟨.map U, Or.inr ⟨U, rfl, ⟨kU, fU⟩⟩, ?_, fun w => ?_⟩
  · rw [unf_opt_union _ (uA _ (by omega)) (uB _ (by omega)) ta tb na nb sA.static sB.static]; exact run
  · rw [eA, eB, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc, semU _ _ (gptW _ _ _ w).2.2, Bool.or_eq_true]

/-- Optimized unions of types whose tuple and list literals hold elements of `Ein` and whose map literals hold
elements of `Em`, whose optimized unions run at every seen set, and which fuse, the same at every call depth. -/
theorem xc_opt_union2U (fu : FuseAt Ein Ty GW (gdw Ty Nd exp) Ke)
    (oum : ∀ S, OptUAt Em Em Tm GW (gdw Ty Nd exp) Ke S)
    {a b : Term} (ha : XC2 Fn Nd Ein Em a) (hb : XC2 Fn Nd Ein Em b) (tya : Ty a) (tyb : Ty b)
    (S : List (Term × Term)) :
    ∃ c, ResC2 Fn Ty Tm c ∧ (∀ m, Ke + 5 ≤ m → Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map S) = .ok c) ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∨ gdw Ty Nd exp b w := by
  obtain ⟨c, hc, run₀, sem⟩ := xc_opt_union2 g no mfx ft e0in gc ef hKe inty efm inm tmty fu oum ha hb tya tyb S
    (Nat.le_refl _)
  refine ⟨c, hc, fun m hm => ?_, sem⟩
  rw [← run₀]
  have hK := gc.hK
  obtain ⟨A, uA, sA, -⟩ := xc2_unfT g no mfx gc.ftop e0in gc ha tya
  obtain ⟨B, uB, sB, -⟩ := xc2_unfT g no mfx gc.ftop e0in gc hb tyb
  let gf : Term → Term → Term → Term := fun q x y =>
    match Elixir.Module.Types.Descr.«opt_union/4» (D (Ke + 3)) q x y (.map S) with
    | .ok w => w | .error _ => .nil
  refine unf_union_congr (K := Ke + 3) uA uB sA.static sB.static (.map S) gf (fun k hk q x y hx hy => ?_)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨name, -, rfl⟩ := sA.keys q (by simp [hx])
  obtain ⟨u, r, -⟩ := xf_opt_union2U gc ef hKe inty efm inm tmty fu oum (sA.fields name x hx)
    (sB.fields name y hy) S
  rw [r k hk]
  simp [gf, r (Ke + 3) (Nat.le_refl _)]

end

/-- Results over a class whose maps a second class holds are types of the second class, of the same values. -/
theorem resc2_up {Fn : Term → Prop} {Nd : List Term} {exp : Term → Term} {Ty Ty' Tm : Term → Prop} {K K' : Nat}
    (gc : GClass Fn Nd Ty exp K) (gc' : GClass Fn Nd Ty' exp K') (sub : ∀ {x}, Ty x → Ty' x)
    (tmty : ∀ {a}, Tm a → Ty a)
    (mapIn : ∀ {U}, DescrC Fn (TField Ty) (LF Ty) (MField Tm) U → Ty' (.map U)) {c : Term} (hc : ResC2 Fn Ty Tm c) :
    Ty' c ∧ ∀ w, gdw Ty' Nd exp c w ↔ gdw Ty Nd exp c w := by
  rcases hc with hc | ⟨U, rfl, sU⟩
  · exact ⟨sub hc, fun w => (gdw_transferA gc gc' sub hc w).symm⟩
  · exact ⟨mapIn sU, fun w => (gdw_transfer_map gc gc' sub (descrX2_mono id tmty sU) w).symm⟩

section
variable {Fn : Term → Prop} {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X)
include g no mfx

/-- One more level of a family of classes: optimized intersections of types whose literals hold elements whose
optimized intersections run at every seen set also run at every seen set, into the next class. -/
theorem inter_level2 {Ein Em Tm X Ty Ty' : Term → Prop} {K K' Ke : Nat} (e0in : ∀ {a}, E0 Nd L N a → Ein a)
    (gc : GClass Fn Nd Ty exp K) (gc' : GClass Fn Nd Ty' exp K')
    (ef0 : OptBase Ty GW (gdw Ty Nd exp) (K + 15)) (sub : ∀ {x}, Ty x → Ty' x)
    (mapIn : ∀ {U}, DescrC Fn (TField Ty) (LF Ty) (MField Tm) U → Ty' (.map U))
    (mkm : ∀ {Ke'}, OptBase Ty GW (gdw Ty Nd exp) Ke' → OptBase Tm GW (gdw Ty Nd exp) Ke')
    (inty : ∀ {a}, Ein a → Ty a) (inm : ∀ {a}, Em a → Tm a) (tmty : ∀ {a}, Tm a → Ty a)
    (tinm : Em (.atom "term")) (ninm : Em (.map []))
    (hX : ∀ {a}, X a → XC2 Fn Nd Ein Em a ∧ Ty a)
    (oi : ∀ S, OptIAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) (oim : ∀ S, OptIAt Em Em Tm GW (gdw Ty Nd exp) Ke S)
    (S : List (Term × Term)) :
    OptIAt X X Ty' GW (gdw Ty' Nd exp) (max Ke (K + 15) + 5) S where
  opt_interU := fun {a b} pa pb => by
    have ef := ef0.mono (Nat.le_max_right Ke (K + 15))
    have oi' := fun S => (oi S).restrict id id id (Nat.le_max_left Ke (K + 15))
    have oim' := fun S => (oim S).restrict id id id (Nat.le_max_left Ke (K + 15))
    obtain ⟨c, hc, run, sem⟩ := xc_opt_inter2U g no mfx gc.ftop e0in gc ef (by omega) inty (mkm ef) inm tmty tinm ninm oi' oim'
      (hX pa).1 (hX pb).1 (hX pa).2 (hX pb).2 S
    refine ⟨c, (resc2_up gc gc' sub tmty mapIn hc).1, run, fun w => ?_⟩
    rw [(resc2_up gc gc' sub tmty mapIn hc).2, sem, gdw_transferA gc gc' sub (hX pa).2 w,
      gdw_transferA gc gc' sub (hX pb).2 w]

/-- One more level of a family of classes for optimized unions, given element fusions. -/
theorem union_level2 {Ein Em Tm X Ty Ty' : Term → Prop} {K K' Ke : Nat} (e0in : ∀ {a}, E0 Nd L N a → Ein a)
    (gc : GClass Fn Nd Ty exp K) (gc' : GClass Fn Nd Ty' exp K')
    (ef0 : OptBase Ty GW (gdw Ty Nd exp) (K + 15)) (sub : ∀ {x}, Ty x → Ty' x)
    (mapIn : ∀ {U}, DescrC Fn (TField Ty) (LF Ty) (MField Tm) U → Ty' (.map U))
    (mkm : ∀ {Ke'}, OptBase Ty GW (gdw Ty Nd exp) Ke' → OptBase Tm GW (gdw Ty Nd exp) Ke')
    (inty : ∀ {a}, Ein a → Ty a) (inm : ∀ {a}, Em a → Tm a) (tmty : ∀ {a}, Tm a → Ty a)
    (hX : ∀ {a}, X a → XC2 Fn Nd Ein Em a ∧ Ty a) (fu : FuseAt Ein Ty GW (gdw Ty Nd exp) Ke)
    (oum : ∀ S, OptUAt Em Em Tm GW (gdw Ty Nd exp) Ke S)
    (S : List (Term × Term)) :
    OptUAt X X Ty' GW (gdw Ty' Nd exp) (max Ke (K + 15) + 5) S where
  opt_unionU := fun {a b} pa pb => by
    have ef := ef0.mono (Nat.le_max_right Ke (K + 15))
    have oum' := fun S => (oum S).restrict id id id (Nat.le_max_left Ke (K + 15))
    obtain ⟨c, hc, run, sem⟩ := xc_opt_union2U g no mfx gc.ftop e0in gc ef (by omega) inty (mkm ef) inm tmty
      (fu.restrict id (Nat.le_max_left Ke (K + 15))) oum' (hX pa).1 (hX pb).1 (hX pa).2 (hX pb).2 S
    refine ⟨c, (resc2_up gc gc' sub tmty mapIn hc).1, run, fun w => ?_⟩
    rw [(resc2_up gc gc' sub tmty mapIn hc).2, sem, gdw_transferA gc gc' sub (hX pa).2 w,
      gdw_transferA gc gc' sub (hX pb).2 w]

end


/-! Nested types over a group, by depth. -/

theorem e0_none {Nd L : List Term} {N : Nat} : E0 Nd L N (.map []) :=
  ⟨hashD_none, Or.inl (Or.inr ⟨[], rfl, ⟨fun q h => by simp [mapLookup] at h, fun w h => by simp [mapLookup] at h,
    fun w h => by simp [mapLookup] at h, fun S h => by simp [mapLookup] at h⟩⟩)⟩

theorem td_mono {Fn : Term → Prop} {Nd L : List Term} {N n n' : Nat} (le : n ≤ n') {x : Term}
    (h : TD Fn Nd L N n x) : TD Fn Nd L N n' x := by
  have := td_le (n' - n) h
  rwa [Nat.add_sub_cancel' le] at this

theorem e0_td {Fn : Term → Prop} {Nd L : List Term} {N n : Nat} {a : Term} (h : E0 Nd L N a) : TD Fn Nd L N n a := by
  simpa using td_le n (show TD Fn Nd L N 0 a from e0_eld h)

theorem td_term {Fn : Term → Prop} {Nd L : List Term} {N n : Nat} : TD Fn Nd L N n (.atom "term") :=
  e0_td ⟨.atom _, Or.inl (Or.inl rfl)⟩

theorem td_none {Fn : Term → Prop} {Nd L : List Term} {N n : Nat} : TD Fn Nd L N n (.map []) := e0_td e0_none

theorem td0_xc {Fn : Term → Prop} {Nd L : List Term} {N : Nat} {x : Term} (h : TD Fn Nd L N 0 x) :
    XC Fn Nd (E0 Nd L N) x := h.2

/-- The nested types of a depth are types whose literals hold types of that depth. -/
theorem td_xc0 {Fn : Term → Prop} {Nd L : List Term} {N : Nat} :
    ∀ {d : Nat} {x : Term}, TD Fn Nd L N d x → XC Fn Nd (TD Fn Nd L N d) x
  | 0, _, h => XC.mono (fun h => e0_td h) h.2
  | _ + 1, _, Or.inl h => XC.mono (fun h => Or.inl h) (td_xc0 h)
  | _ + 1, _, Or.inr ⟨M, e, sM⟩ => Or.inr (Or.inr ⟨M, e, descrX_mono (fun h => Or.inl h) sM⟩)

theorem td_xc {Fn : Term → Prop} {Nd L : List Term} {N d : Nat} {x : Term} (h : TD Fn Nd L N (d + 1) x) :
    XC Fn Nd (TD Fn Nd L N d) x := by
  rcases h with h | ⟨Y, rfl, sY⟩
  · exact td_xc0 h
  · exact Or.inr (Or.inr ⟨Y, rfl, sY⟩)

/-- The top function type is in every function class the optimized operations handle. -/
theorem FnOk.ftop {Fn : Term → Prop} {Nd L : List Term} {N : Nat} {exp : Term → Term} {c₀ : Nat}
    (fo : FnOk Fn Nd L N exp c₀) : ∀ {x}, FunTop x → Fn x := fun {_} h => (show _ = funTopT from h) ▸ fo.top

/-- The facts the optimized operations need of the nested types of a depth from `c₀` on. -/
theorem FnOk.ob {Fn : Term → Prop} {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} {c₀ : Nat}
    (fo : FnOk Fn Nd L N exp c₀) (g : GroupOk Nd L N K₀) (no : NodesOk FunTop Nd L N exp) {C K : Nat} (hC : c₀ ≤ C)
    (gc : GClass Fn Nd (TD Fn Nd L N C) exp K) : OptBase (TD Fn Nd L N C) GW (gdw (TD Fn Nd L N C) Nd exp) (K + 15) :=
  fo.base gc id (fun h => td_mono hC h) (fun T t => td_monoF fo.ftop (td_tyT g no C T t))

/-! Optimized operations into a class also give their results in any class containing it, whatever its function
class. -/

section
variable {Fn₁ Fn₂ : Term → Prop} {Nd : List Term} {exp : Term → Term} {Ty₁ Ty₂ : Term → Prop} {K₁ K₂ Ke : Nat}
  (gc₁ : GClass Fn₁ Nd Ty₁ exp K₁) (gc₂ : GClass Fn₂ Nd Ty₂ exp K₂) (sub : ∀ {x}, Ty₁ x → Ty₂ x)
include gc₁ gc₂ sub

theorem OptIAt.liftG {A : Term → Prop} (hA : ∀ {a}, A a → Ty₁ a) {S : List (Term × Term)}
    (oi : OptIAt A A Ty₁ GW (gdw Ty₁ Nd exp) Ke S) : OptIAt A A Ty₂ GW (gdw Ty₂ Nd exp) Ke S where
  opt_interU := fun {a b} pa pb => by
    obtain ⟨c, hc, run, sem⟩ := oi.opt_interU pa pb
    refine ⟨c, sub hc, run, fun w => ?_⟩
    rw [← gdw_transferA gc₁ gc₂ sub hc w, sem, gdw_transferA gc₁ gc₂ sub (hA pa) w,
      gdw_transferA gc₁ gc₂ sub (hA pb) w]

theorem OptUAt.liftG {A : Term → Prop} (hA : ∀ {a}, A a → Ty₁ a) {S : List (Term × Term)}
    (ou : OptUAt A A Ty₁ GW (gdw Ty₁ Nd exp) Ke S) : OptUAt A A Ty₂ GW (gdw Ty₂ Nd exp) Ke S where
  opt_unionU := fun {a b} pa pb => by
    obtain ⟨c, hc, run, sem⟩ := ou.opt_unionU pa pb
    refine ⟨c, sub hc, run, fun w => ?_⟩
    rw [← gdw_transferA gc₁ gc₂ sub hc w, sem, gdw_transferA gc₁ gc₂ sub (hA pa) w,
      gdw_transferA gc₁ gc₂ sub (hA pb) w]

theorem OptAt.liftG {A B : Term → Prop} (hA : ∀ {a}, A a → Ty₁ a) (hB : ∀ {b}, B b → Ty₁ b) {S : List (Term × Term)}
    (oa : OptAt A B Ty₁ GW (gdw Ty₁ Nd exp) Ke S) : OptAt A B Ty₂ GW (gdw Ty₂ Nd exp) Ke S where
  opt_unionU := fun {a b} pa pb => by
    obtain ⟨c, hc, run, sem⟩ := oa.opt_unionU pa pb
    refine ⟨c, sub hc, run, fun w => ?_⟩
    rw [← gdw_transferA gc₁ gc₂ sub hc w, sem, gdw_transferA gc₁ gc₂ sub (hA pa) w,
      gdw_transferA gc₁ gc₂ sub (hB pb) w]
  opt_interU := fun {a b} pa pb => by
    obtain ⟨c, hc, run, sem⟩ := oa.opt_interU pa pb
    refine ⟨c, sub hc, run, fun w => ?_⟩
    rw [← gdw_transferA gc₁ gc₂ sub hc w, sem, gdw_transferA gc₁ gc₂ sub (hA pa) w,
      gdw_transferA gc₁ gc₂ sub (hB pb) w]
  opt_diffU := fun {a b} pa pb => by
    obtain ⟨c, hc, run, sem⟩ := oa.opt_diffU pa pb
    refine ⟨c, sub hc, run, fun w => ?_⟩
    rw [← gdw_transferA gc₁ gc₂ sub hc w, sem, gdw_transferA gc₁ gc₂ sub (hA pa) w,
      gdw_transferA gc₁ gc₂ sub (hB pb) w]

theorem FuseAt.liftG {A : Term → Prop} (hA : ∀ {a}, A a → Ty₁ a) (fu : FuseAt A Ty₁ GW (gdw Ty₁ Nd exp) Ke)
    (back : ∀ {b}, Ty₂ b → Ty₁ b) : FuseAt A Ty₂ GW (gdw Ty₂ Nd exp) Ke where
  fuseU := fun {a b} n pa pb ne => by
    obtain ⟨r, run, h⟩ := fu.fuseU n pa (back pb) ne
    refine ⟨r, run, h.imp id fun ⟨hr, sem⟩ => ⟨sub hr, fun w => ?_⟩⟩
    rw [← gdw_transferA gc₁ gc₂ sub hr w, sem, gdw_transferA gc₁ gc₂ sub (hA pa) w,
      gdw_transferA gc₁ gc₂ sub (back pb) w]

end

section
variable {Fn : Term → Prop} {Nd L : List Term} {N : Nat} {exp : Term → Term}

theorem resc_up {C K K' : Nat} (gc : GClass Fn Nd (TD Fn Nd L N C) exp K)
    (gc' : GClass Fn Nd (TD Fn Nd L N (C + 1)) exp K') {c : Term} (hc : ResC Fn (TD Fn Nd L N C) c) :
    TD Fn Nd L N (C + 1) c ∧
      ∀ w, gdw (TD Fn Nd L N (C + 1)) Nd exp c w ↔ gdw (TD Fn Nd L N C) Nd exp c w := by
  have sub : ∀ {x}, TD Fn Nd L N C x → TD Fn Nd L N (C + 1) x := fun h => Or.inl h
  rcases hc with hc | ⟨U, rfl, sU⟩
  · exact ⟨sub hc, fun w => (gdw_transferA gc gc' sub hc w).symm⟩
  · exact ⟨Or.inr ⟨U, rfl, sU⟩, fun w => (gdw_transfer_map gc gc' sub sU w).symm⟩

variable {K₀ c₀ : Nat} (g : GroupOk Nd L N K₀) (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X) (fo : FnOk Fn Nd L N exp c₀)
include g no mfx fo

/-- One depth more: optimized intersections of types whose literals hold elements whose optimized intersections run
at every seen set also run at every seen set, one depth deeper. -/
theorem inter_level {Ein X : Term → Prop} {C K K' Ke : Nat} (e0in : ∀ {a}, E0 Nd L N a → Ein a) (hC : c₀ ≤ C)
    (gc : GClass Fn Nd (TD Fn Nd L N C) exp K) (gc' : GClass Fn Nd (TD Fn Nd L N (C + 1)) exp K')
    (inty : ∀ {a}, Ein a → TD Fn Nd L N C a) (tin : Ein (.atom "term")) (nin : Ein (.map []))
    (hX : ∀ {a}, X a → XC Fn Nd Ein a ∧ TD Fn Nd L N C a)
    (oi : ∀ S, OptIAt Ein Ein (TD Fn Nd L N C) GW (gdw (TD Fn Nd L N C) Nd exp) Ke S) (S : List (Term × Term)) :
    OptIAt X X (TD Fn Nd L N (C + 1)) GW (gdw (TD Fn Nd L N (C + 1)) Nd exp) (max Ke (K + 15) + 5) S where
  opt_interU := fun {a b} pa pb => by
    have ef := (fo.ob g no hC gc).mono (Nat.le_max_right Ke (K + 15))
    have oi' := fun S => (oi S).restrict id id id (Nat.le_max_left Ke (K + 15))
    obtain ⟨c, hc, run, sem⟩ := xc_opt_interU g no mfx gc.ftop e0in gc ef (by omega) inty tin nin oi' (hX pa).1
      (hX pb).1 (hX pa).2 (hX pb).2 S
    have sub : ∀ {x}, TD Fn Nd L N C x → TD Fn Nd L N (C + 1) x := fun h => Or.inl h
    refine ⟨c, (resc_up gc gc' hc).1, run, fun w => ?_⟩
    rw [(resc_up gc gc' hc).2, sem, gdw_transferA gc gc' sub (hX pa).2 w, gdw_transferA gc gc' sub (hX pb).2 w]

/-- One depth more for optimized unions, given element fusions. -/
theorem union_level {Ein X : Term → Prop} {C K K' Ke : Nat} (e0in : ∀ {a}, E0 Nd L N a → Ein a) (hC : c₀ ≤ C)
    (gc : GClass Fn Nd (TD Fn Nd L N C) exp K) (gc' : GClass Fn Nd (TD Fn Nd L N (C + 1)) exp K')
    (inty : ∀ {a}, Ein a → TD Fn Nd L N C a)
    (hX : ∀ {a}, X a → XC Fn Nd Ein a ∧ TD Fn Nd L N C a)
    (fu : FuseAt Ein (TD Fn Nd L N C) GW (gdw (TD Fn Nd L N C) Nd exp) Ke)
    (ou : ∀ S, OptUAt Ein Ein (TD Fn Nd L N C) GW (gdw (TD Fn Nd L N C) Nd exp) Ke S) (S : List (Term × Term)) :
    OptUAt X X (TD Fn Nd L N (C + 1)) GW (gdw (TD Fn Nd L N (C + 1)) Nd exp) (max Ke (K + 15) + 5) S where
  opt_unionU := fun {a b} pa pb => by
    have ef := (fo.ob g no hC gc).mono (Nat.le_max_right Ke (K + 15))
    have ou' := fun S => (ou S).restrict id id id (Nat.le_max_left Ke (K + 15))
    obtain ⟨c, hc, run, sem⟩ := xc_opt_unionU g no mfx gc.ftop e0in gc ef (by omega) inty
      (fu.restrict id (Nat.le_max_left Ke (K + 15))) ou' (hX pa).1 (hX pb).1 (hX pa).2 (hX pb).2 S
    have sub : ∀ {x}, TD Fn Nd L N C x → TD Fn Nd L N (C + 1) x := fun h => Or.inl h
    refine ⟨c, (resc_up gc gc' hc).1, run, fun w => ?_⟩
    rw [(resc_up gc gc' hc).2, sem, gdw_transferA gc gc' sub (hX pa).2 w, gdw_transferA gc gc' sub (hX pb).2 w]

variable (cov : GroupCovers Nd)
include cov

/-- The optimized operations of the group's own types, into the nested types of any function class of some depth
from `c₀` on. -/
theorem opt_totalF : ∃ B Ke, c₀ ≤ B ∧ ∀ S,
    OptAt (OM Nd L N) (OM Nd L N) (TD Fn Nd L N B) GW (gdw (TD Fn Nd L N B) Nd exp) Ke S := by
  obtain ⟨B₀, Ke₀, h₀⟩ := opt_total g no mfx cov
  obtain ⟨K₀', gc₀, -⟩ := gclass_depth g no B₀
  obtain ⟨K, gc⟩ := fo.gc (max B₀ c₀) (Nat.le_max_right _ _)
  exact ⟨max B₀ c₀, Ke₀, Nat.le_max_right _ _, fun S => (h₀ S).liftG gc₀ gc
    (fun h => td_mono (Nat.le_max_left _ _) (td_monoF fo.ftop h)) (fun h => om_td h) (fun h => om_td h)⟩

/-- Optimized intersections of the nested types of every depth over a group run at every seen set, from some call
depth, and give types of some depth holding the intersection of their values. -/
theorem td_opt_inter : ∀ d, ∃ B Ke, d + c₀ ≤ B ∧ ∀ S,
    OptIAt (TD Fn Nd L N d) (TD Fn Nd L N d) (TD Fn Nd L N B) GW (gdw (TD Fn Nd L N B) Nd exp) Ke S
  | 0 => by
    obtain ⟨B₀, Ke₀, hB₀, h₀⟩ := opt_totalF g no mfx fo cov
    obtain ⟨K, gc⟩ := fo.gc B₀ hB₀
    obtain ⟨K', gc'⟩ := fo.gc (B₀ + 1) (by omega)
    exact ⟨B₀ + 1, _, by omega, inter_level g no mfx fo (Ein := E0 Nd L N) id hB₀ gc gc' (fun h => e0_td h)
      (e0_term g) e0_none (fun h => ⟨td0_xc h, td_mono (Nat.zero_le _) h⟩)
      (fun S => (h₀ S).toI.restrict (fun h => e0_om h) (fun h => e0_om h) id (Nat.le_refl _))⟩
  | d + 1 => by
    obtain ⟨B, Ke, hB, ih⟩ := td_opt_inter d
    obtain ⟨K₁, gc₁⟩ := fo.gc B (by omega)
    obtain ⟨K, gc⟩ := fo.gc (B + 1) (by omega)
    obtain ⟨K', gc'⟩ := fo.gc (B + 1 + 1) (by omega)
    exact ⟨B + 1 + 1, _, by omega, inter_level g no mfx fo (Ein := TD Fn Nd L N d) (fun h => e0_td h) (by omega)
      gc gc' (fun h => td_mono (by omega) h) td_term td_none
      (fun h => ⟨td_xc h, td_mono (by omega) h⟩)
      (fun S => (ih S).liftG gc₁ gc (fun h => td_mono (by omega) h) (fun h => td_mono (by omega) h))⟩

/-- Optimized unions of the depth-zero types over a group run at every seen set, from some call depth, and give types
of some depth holding the union of their values. -/
theorem td0_opt_union : ∃ B Ke, c₀ ≤ B ∧ ∀ S,
    OptUAt (TD Fn Nd L N 0) (TD Fn Nd L N 0) (TD Fn Nd L N B) GW (gdw (TD Fn Nd L N B) Nd exp) Ke S := by
  obtain ⟨B₀, Ke₀, hB₀, h₀⟩ := opt_totalF g no mfx fo cov
  obtain ⟨K, gc⟩ := fo.gc B₀ hB₀
  obtain ⟨K', gc'⟩ := fo.gc (B₀ + 1) (by omega)
  have hK := gc.hK
  exact ⟨B₀ + 1, _, by omega, union_level g no mfx fo (Ein := E0 Nd L N) (Ke := max Ke₀ (K + 3)) id hB₀ gc gc'
    (fun h => e0_td h) (fun h => ⟨td0_xc h, td_mono (Nat.zero_le _) h⟩)
    (e0_fuseAt gc (Nat.le_max_right _ _) fun h => e0_td h)
    (fun S => (h₀ S).toU.restrict (fun h => e0_om h) (fun h => e0_om h) id (Nat.le_max_left _ _))⟩

end


/-! Element fusions of types whose literals hold elements that fuse. -/

section
variable {Fn : Term → Prop} {Nd L : List Term} {N : Nat} {exp : Term → Term} {B K K' Ke : Nat}
  (gc : GClass Fn Nd (TD Fn Nd L N B) exp K) (gc' : GClass Fn Nd (TD Fn Nd L N (B + 1)) exp K')
  (ef : OptBase (TD Fn Nd L N B) GW (gdw (TD Fn Nd L N B) Nd exp) Ke) (hKe : K + 3 ≤ Ke) (hKe' : K' + 3 ≤ Ke)
include gc gc' ef hKe hKe'

/-- Fusing a type whose literals hold elements that fuse with a type one depth deeper gives up, or unites them into a
type of that depth. -/
theorem xc_fuse {Ein : Term → Prop} (inty : ∀ {a}, Ein a → TD Fn Nd L N B a)
    (fu : FuseAt Ein (TD Fn Nd L N B) GW (gdw (TD Fn Nd L N B) Nd exp) Ke) {a b : Term} (n : Int) {m : Nat}
    (ha : XC Fn Nd Ein a) (hb : TD Fn Nd L N (B + 1) b) (hm : Ke ≤ m) :
    ∃ r, Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3» (D m) a b (.integer n) = .ok r ∧
      (r = .atom "nil" ∨ (TD Fn Nd L N (B + 1) r ∧ ∀ v, gdw (TD Fn Nd L N (B + 1)) Nd exp r v ↔
        gdw (TD Fn Nd L N (B + 1)) Nd exp a v ∨ gdw (TD Fn Nd L N (B + 1)) Nd exp b v)) := by
  have e0ty : ∀ {a}, Ein a → TD Fn Nd L N B a := inty
  have sub : ∀ {x}, TD Fn Nd L N B x → TD Fn Nd L N (B + 1) x := fun h => Or.inl h
  rcases ha with rfl | mn | ⟨X, rfl, sX⟩
  · exact ⟨_, fuse_term_l _ _ _, Or.inl rfl⟩
  · obtain ⟨k, x, S, rfl⟩ := gc.shape _ mn
    exact ⟨_, fuse_triple_l _ _ _ _ _ _, Or.inl rfl⟩
  rcases gc'.cases hb with rfl | mn | ⟨Y, rfl, -⟩
  · exact ⟨_, fuse_term_r _ _ _, Or.inl rfl⟩
  · obtain ⟨k, x, S, rfl⟩ := gc'.shape _ mn
    exact ⟨_, fuse_triple_r _ _ _ _ _ _, Or.inl rfl⟩
  have sY := td_succ_map gc hb
  have hX : TD Fn Nd L N (B + 1) (.map X) := Or.inr ⟨X, rfl, descrX_mono inty sX⟩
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
      (r = .atom "nil" ∨ (TD Fn Nd L N (B + 1) r ∧ ∀ v, gdw (TD Fn Nd L N (B + 1)) Nd exp r v ↔
        gdw (TD Fn Nd L N (B + 1)) Nd exp (.map X) v ∨ gdw (TD Fn Nd L N (B + 1)) Nd exp (.map Y) v)) := by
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
          ∃ r, x = .ok r ∧ (r = .atom "nil" ∨ (TD Fn Nd L N (B + 1) r ∧ ∀ v,
            gdw (TD Fn Nd L N (B + 1)) Nd exp r v ↔
              gdw (TD Fn Nd L N (B + 1)) Nd exp (.map X) v ∨ gdw (TD Fn Nd L N (B + 1)) Nd exp (.map Y) v)) := by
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
          have sF : DescrC Fn (TField (TD Fn Nd L N B)) (LF (TD Fn Nd L N B))
              (MField (TD Fn Nd L N B)) [(.atom "tuple", .tuple #[.integer k, .atom tB, Term.list l])] :=
            descrC_one (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, tfield_lit gA hl key⟩)))))
          have sXB : DescrC Fn (TField (TD Fn Nd L N B)) (LF (TD Fn Nd L N B))
              (MField (TD Fn Nd L N B)) X := descrX_mono inty sX
          refine ⟨_, ?_, Or.inr ⟨Or.inr ⟨_, rfl, sF⟩, fun w => ?_⟩⟩
          · simp [hsa, hsb, Erlang.erlang.«=:=/2», Lynx.Except.andAlso,
              Erlang.erlang.«and/2», Erlang.erlang.«==/2», Erlang.erlang.«>/2», pc, rr, isMember, hk, nf.1, nf.2]
          · rw [← gdw_transfer_map gc gc' sub sF, ← gdw_transfer_map gc gc' sub sXB,
              ← gdw_transfer_map gc gc' sub sY, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc]
            obtain ⟨⟨name, p⟩, -, ok⟩ := gptW (TD Fn Nd L N B) Nd exp w
            simp only
            by_cases hn : name = "tuple"
            · subst hn
              obtain ⟨v, hv⟩ := ok.2.2.2.1 rfl
              have one : mapLookup [(.atom "tuple", .tuple #[.integer k, .atom tB, Term.list l])] (.atom "tuple") =
                  some (.tuple #[.integer k, .atom tB, Term.list l]) := by simp [mapLookup]
              have hA' : ∀ e ∈ lA, TD Fn Nd L N B e := fun e me => e0ty (elA e me)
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


/-- Fusing a type whose literals hold elements that fuse with a type one depth deeper gives up, or unites them into a
type of that depth, the same at every call depth. -/
theorem xc_fuseAt {Ein : Term → Prop} (inty : ∀ {a}, Ein a → TD Fn Nd L N B a)
    (fu : FuseAt Ein (TD Fn Nd L N B) GW (gdw (TD Fn Nd L N B) Nd exp) Ke) :
    FuseAt (XC Fn Nd Ein) (TD Fn Nd L N (B + 1)) GW (gdw (TD Fn Nd L N (B + 1)) Nd exp) Ke where
  fuseU := fun {a b} n ha hb _ => by
    obtain ⟨r, run, out⟩ := xc_fuse gc gc' ef hKe hKe' inty fu n ha hb (Nat.le_refl _)
    refine ⟨r, fun m hm => ?_, out⟩
    rw [← run]
    rcases ha with rfl | mn | ⟨X, rfl, sX⟩
    · rw [fuse_term_l, fuse_term_l]
    · obtain ⟨k, x, S, rfl⟩ := gc.shape _ mn
      rw [fuse_triple_l, fuse_triple_l]
    rcases gc'.cases hb with rfl | mn | ⟨Y, rfl, -⟩
    · rw [fuse_term_r, fuse_term_r]
    · obtain ⟨k, x, S, rfl⟩ := gc'.shape _ mn
      rw [fuse_triple_r, fuse_triple_r]
    have sY := td_succ_map gc hb
    have hX : TD Fn Nd L N (B + 1) (.map X) := Or.inr ⟨X, rfl, descrX_mono inty sX⟩
    obtain ⟨u, -, urun, -⟩ := eld_union gc' hX hb
    exact fuse_maps_congr ef inty fu (fun t h => fieldC_tuple (sX.fields _ _ h))
      (fun t h => fieldC_tuple (sY.fields _ _ h)) (fun m hm => urun m (by omega)) n hm (Nat.le_refl _)
end


section
variable {Fn : Term → Prop} {Nd : List Term} {exp : Term → Term} {Ty Ty' Tm : Term → Prop} {K K' Ke : Nat}
  (gc : GClass Fn Nd Ty exp K) (gc' : GClass Fn Nd Ty' exp K')
  (ef : OptBase Ty GW (gdw Ty Nd exp) Ke) (hKe' : K' + 3 ≤ Ke)
  (sub : ∀ {x}, Ty x → Ty' x) (tmty : ∀ {a}, Tm a → Ty a)
  (mapIn : ∀ {U}, DescrC Fn (TField Ty) (LF Ty) (MField Tm) U → Ty' (.map U))
  (mapOut : ∀ {Y}, Ty' (.map Y) → DescrC Fn (TField Ty) (LF Ty) (MField Ty) Y)
include gc gc' ef hKe' sub tmty mapIn mapOut

/-- Fusing a type whose tuple and list literals hold elements that fuse with a type of a class holding the maps over
the fields of the first class gives up, or unites them into a type of that class. -/
theorem xc_fuse2 {Ein Em : Term → Prop} (inty : ∀ {a}, Ein a → Ty a) (inm : ∀ {a}, Em a → Tm a)
    (fu : FuseAt Ein Ty GW (gdw Ty Nd exp) Ke) {a b : Term} (n : Int) {m : Nat}
    (ha : XC2 Fn Nd Ein Em a) (hb : Ty' b) (hm : Ke ≤ m) :
    ∃ r, Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3» (D m) a b (.integer n) = .ok r ∧
      (r = .atom "nil" ∨ (Ty' r ∧ ∀ v, gdw Ty' Nd exp r v ↔ gdw Ty' Nd exp a v ∨ gdw Ty' Nd exp b v)) := by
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
          have sF : DescrC Fn (TField (Ty)) (LF (Ty))
              (MField (Ty)) [(.atom "tuple", .tuple #[.integer k, .atom tB, Term.list l])] :=
            descrC_one (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, tfield_lit gA hl key⟩)))))
          have sFm : DescrC Fn (TField Ty) (LF Ty)
              (MField Tm) [(.atom "tuple", .tuple #[.integer k, .atom tB, Term.list l])] :=
            descrC_one (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, tfield_lit gA hl key⟩)))))
          have sXB : DescrC Fn (TField (Ty)) (LF (Ty))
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


/-- Fusing a type whose tuple and list literals hold elements that fuse with a type of a class holding the maps over
the fields of the first class gives up, or unites them into a type of that class, the same at every call depth. -/
theorem xc_fuseAt2 {Ein Em : Term → Prop} (inty : ∀ {a}, Ein a → Ty a) (inm : ∀ {a}, Em a → Tm a)
    (fu : FuseAt Ein Ty GW (gdw Ty Nd exp) Ke) :
    FuseAt (XC2 Fn Nd Ein Em) Ty' GW (gdw Ty' Nd exp) Ke where
  fuseU := fun {a b} n ha hb _ => by
    obtain ⟨r, run, out⟩ := xc_fuse2 gc gc' ef hKe' sub tmty mapIn mapOut inty inm fu n ha hb (Nat.le_refl _)
    refine ⟨r, fun m hm => ?_, out⟩
    rw [← run]
    rcases ha with rfl | mn | ⟨X, rfl, sX⟩
    · rw [fuse_term_l, fuse_term_l]
    · obtain ⟨k, x, S, rfl⟩ := gc.shape _ mn
      rw [fuse_triple_l, fuse_triple_l]
    rcases gc'.cases hb with rfl | mn | ⟨Y, rfl, -⟩
    · rw [fuse_term_r, fuse_term_r]
    · obtain ⟨k, x, S, rfl⟩ := gc'.shape _ mn
      rw [fuse_triple_r, fuse_triple_r]
    have sY := mapOut hb
    have hX : Ty' (.map X) := mapIn (descrX2_mono inty inm sX)
    obtain ⟨u, -, urun, -⟩ := eld_union gc' hX hb
    exact fuse_maps_congr ef inty fu (fun t h => fieldC_tuple (sX.fields _ _ h))
      (fun t h => fieldC_tuple (sY.fields _ _ h)) (fun m hm => urun m (by omega)) n hm (Nat.le_refl _)
end

section
variable {Fn : Term → Prop} {Nd L : List Term} {N K₀ c₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp) (fo : FnOk Fn Nd L N exp c₀)
include g no fo

/-- Element fusions of the nested types of a depth with the types of any deep enough depth. -/
theorem td_fuseAt : ∀ d C, d + c₀ ≤ C → ∃ Ke,
    FuseAt (TD Fn Nd L N d) (TD Fn Nd L N (C + 1)) GW (gdw (TD Fn Nd L N (C + 1)) Nd exp) Ke
  | 0, C, hC => by
    obtain ⟨K, gc⟩ := fo.gc C (by omega)
    obtain ⟨K', gc'⟩ := fo.gc (C + 1) (by omega)
    have ef := fo.ob g no (by omega) gc
    exact ⟨K + K' + 15, (xc_fuseAt gc gc' (ef.mono (by omega)) (by omega) (by omega) (Ein := E0 Nd L N)
      (fun h => e0_td h) (e0_fuseAt gc (Ke := K + K' + 15) (by omega) fun h => e0_td h)).restrict
      (fun h => td0_xc h) (Nat.le_refl _)⟩
  | d + 1, C, h => by
    obtain ⟨C', rfl⟩ : ∃ C', C = C' + 1 := ⟨C - 1, by omega⟩
    obtain ⟨Ke, fu⟩ := td_fuseAt d C' (by omega)
    obtain ⟨K, gc⟩ := fo.gc (C' + 1) (by omega)
    obtain ⟨K', gc'⟩ := fo.gc (C' + 1 + 1) (by omega)
    have ef := fo.ob g no (by omega) gc
    exact ⟨max Ke (K + K' + 15), (xc_fuseAt gc gc' (ef.mono (by omega)) (by omega) (by omega)
      (Ein := TD Fn Nd L N d) (fun h => td_mono (by omega) h) (fu.restrict id (Nat.le_max_left _ _))).restrict
      (fun h => td_xc h) (Nat.le_refl _)⟩

variable (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X) (cov : GroupCovers Nd)
include mfx cov

/-- Optimized unions of the nested types of every depth over a group run at every seen set, from some call depth, and
give types of some depth holding the union of their values. -/
theorem td_opt_union : ∀ d, ∃ B Ke, d + c₀ ≤ B ∧ ∀ S,
    OptUAt (TD Fn Nd L N d) (TD Fn Nd L N d) (TD Fn Nd L N B) GW (gdw (TD Fn Nd L N B) Nd exp) Ke S
  | 0 => let ⟨B, Ke, hB, h⟩ := td0_opt_union g no mfx fo cov; ⟨B, Ke, by omega, h⟩
  | d + 1 => by
    obtain ⟨B, Ke, hB, ih⟩ := td_opt_union d
    obtain ⟨Kf, fu⟩ := td_fuseAt g no fo d B hB
    obtain ⟨K₁, gc₁⟩ := fo.gc B (by omega)
    obtain ⟨K, gc⟩ := fo.gc (B + 1) (by omega)
    obtain ⟨K', gc'⟩ := fo.gc (B + 1 + 1) (by omega)
    exact ⟨B + 1 + 1, _, by omega, union_level g no mfx fo (Ein := TD Fn Nd L N d) (Ke := max Ke Kf)
      (fun h => e0_td h) (by omega) gc gc' (fun h => td_mono (by omega) h) (fun h => ⟨td_xc h, td_mono (by omega) h⟩)
      (fu.restrict id (Nat.le_max_right _ _))
      (fun S => ((ih S).liftG gc₁ gc (fun h => td_mono (by omega) h) (fun h => td_mono (by omega) h)).restrict id id id
        (Nat.le_max_left _ _))⟩

end

end Elixir.STTDescrProofsTest.Nest
