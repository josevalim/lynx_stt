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

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Optimized differences, as a part of the optimized operations. -/

/-- The optimized differences of elements at the seen set `S` (the part of `OptAt` differences need). -/
structure OptDAt (A B E : Term → Prop) (V : Type) (den : Term → V → Prop) (K : Nat) (S : List (Term × Term)) : Prop where
  opt_diffU : ∀ {a b}, A a → B b → ∃ c, E c ∧
    (∀ m, K ≤ m → Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c) ∧
    ∀ v, den c v ↔ den a v ∧ ¬den b v

theorem OptDAt.opt_diff {A B E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat} {S : List (Term × Term)}
    (od : OptDAt A B E V den K S) {a b m} (ha : A a) (hb : B b) (hm : K ≤ m) : ∃ c, E c ∧
    Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c ∧ ∀ v, den c v ↔ den a v ∧ ¬den b v :=
  let ⟨c, hc, run, sem⟩ := od.opt_diffU ha hb; ⟨c, hc, run m hm, sem⟩

theorem OptAt.toD {A B E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat} {S : List (Term × Term)}
    (oa : OptAt A B E V den K S) : OptDAt A B E V den K S := ⟨oa.opt_diffU⟩

theorem OptDAt.restrict {A B E A' B' E' : Term → Prop} {V : Type} {den : Term → V → Prop} {K K' : Nat}
    {S : List (Term × Term)} (oa : OptDAt A B E V den K S) (ha : ∀ {a}, A' a → A a) (hb : ∀ {b}, B' b → B b)
    (he : ∀ {c}, E c → E' c) (le : K ≤ K') : OptDAt A' B' E' V den K' S where
  opt_diffU := fun pa pb => let ⟨c, hc, run, sem⟩ := oa.opt_diffU (ha pa) (hb pb)
    ⟨c, he hc, fun m hm => run m (by omega), sem⟩

/-- The optimized operations from their three parts. -/
theorem OptAt.mk3 {A B E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat} {S : List (Term × Term)}
    (ou : OptUAt A B E V den K S) (oi : OptIAt A B E V den K S) (od : OptDAt A B E V den K S) :
    OptAt A B E V den K S := ⟨ou.opt_unionU, oi.opt_interU, od.opt_diffU⟩

/-! Optimized differences of fields without map literals, over elements whose optimized operations run at every seen
set. -/

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty Ein : Term → Prop} {exp : Term → Term} {K Ke : Nat}
  (gc : GClass Fn Nd Ty exp K) (ef : OptBase Ty GW (gdw Ty Nd exp) Ke) (hKe : K + 3 ≤ Ke)
  (inty : ∀ {a}, Ein a → Ty a)
include gc ef hKe inty

omit ef hKe in
theorem fieldN_up {name : String} {x : Term} (h : FieldC Fn (TField Ein) (LF Ein) (MField TN) name x) :
    FieldC Fn (TField Ty) (LF Ty) (MField Ty) name x :=
  h.monoF id (OField.mono fun _ h => TLit.mono (fun _ h => inty h) h)
    (fun h => h.mono fun _ h => LLit.mono (fun _ h => inty h) h)
    (OField.mono fun _ h => MLit.mono (fun _ h => tn_ty gc h) h)

/-- Optimized differences of fields without map literals, the same at every call depth: list differences call the
operations of the literal elements, tuple differences and map differences of top fields call none. -/
theorem ff_opt_diffU (oa : ∀ S, OptAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) {name : String} {x y : Term}
    (fx : FieldC Fn (TField Ein) (LF Ein) (MField TN) name x)
    (fy : FieldC Fn (TField Ein) (LF Ein) (MField TN) name y)
    (S : List (Term × Term)) :
    ∃ w, (∀ m, Ke + 3 ≤ m → Elixir.Module.Types.Descr.«opt_difference/4» (D m) (.atom name) x y (.map S) = .ok w) ∧
      (kept (.atom name, w) = Bool.true → FieldC Fn (TField Ty) (LF Ty) (MField TN) name w) ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (keptO name w) p = (dn name (some x) p && !dn name (some y) p) := by
  have hK := gc.hK
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨w, run, k, sem⟩ := fieldC_diff (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega)
      (fieldN_up gc inty fx) (fieldN_up gc inty fy)
    exact ⟨w, fun m _ => by rw [opt_diff4_eq _ (Or.inl rfl), ← run]; rfl,
      fun kw => fieldC_nomap (k kw).1 (by decide), sem⟩
  · obtain ⟨w, run, k, sem⟩ := fieldC_diff (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega)
      (fieldN_up gc inty fx) (fieldN_up gc inty fy)
    exact ⟨w, fun m _ => by rw [opt_diff4_eq _ (Or.inr (Or.inl rfl)), ← run]; rfl,
      fun kw => fieldC_nomap (k kw).1 (by decide), sem⟩
  · obtain ⟨w, run, k, sem⟩ := fieldC_diff (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega)
      (fieldN_up gc inty fx) (fieldN_up gc inty fy)
    refine ⟨w, fun m hm => ?_, fun kw => fieldC_nomap (k kw).1 (by decide), sem⟩
    rw [opt_diff4_eq _ (Or.inr (Or.inr rfl)), ← run]
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    exact fun_diff_congr n (Ke + 1) (gc.fn.ops.funF (fieldC_fun (fieldN_up gc inty fx)))
      (gc.fn.ops.funF (fieldC_fun (fieldN_up gc inty fy)))
  · have wx := fieldC_list (fieldN_up gc inty fx)
    have wy := fieldC_list (fieldN_up gc inty fy)
    obtain ⟨w, run, fw, sem⟩ := nl_opt_diffU ef inty (P := LLit Ein) id
      (fieldC_list fx) (fieldC_list fy) S (fun _ _ S' _ _ _ => oa S')
    refine ⟨w, fun m hm => run m (by omega), fun _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩))), fun p ok => ?_⟩
    obtain ⟨v, lv, hv⟩ := ok.2.2.1 rfl
    cases k : kept (.atom "list", w)
    · rw [keptO_false k, dn_none, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv, ← sem v lv,
        dropped_bdd (by rw [kept_name]; exact k) (lf_nz fw), nl_dL_bot]
    · rw [keptO_true k, dn_listL (tyBase gc) fw hv, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv,
        sem v lv]
  · have tx := fieldC_tuple (fieldN_up gc inty fx)
    have ty := fieldC_tuple (fieldN_up gc inty fy)
    obtain ⟨w, run, fw, sem⟩ := opt_tuple_diff_valU ef tx ty
    refine ⟨w, fun m hm => ?_, fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩)))), fun p ok => ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      simpa [Elixir.Module.Types.Descr.«opt_difference/4»] using run n (by omega)
    obtain ⟨v, hv⟩ := ok.2.2.2.1 rfl
    cases k : kept (.atom "tuple", w)
    · rw [keptO_false k, dn_none, dn_tupleT hv, dn_tupleT hv, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (tfield_nz fw), denTF_bot]
    · rw [keptO_true k, dn_tupleT hv, dn_tupleT hv, dn_tupleT hv, sem]
  · obtain ⟨w, run, k, d⟩ := tn_opt_diffU gc ef (fieldC_map fx) (fieldC_map fy) S
    refine ⟨w, fun m hm => ?_, fun kw => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, (k kw).1⟩)))),
      fun p ok => ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      simpa [Elixir.Module.Types.Descr.«opt_difference/4»] using run n (by omega)
    obtain ⟨v, hv⟩ := ok.2.2.2.2.1 rfl
    cases kw : kept (.atom "map", w)
    · rw [keptO_false kw, dn_none, dn_mapW hv, dn_mapW hv, d kw v]
    · rw [keptO_true kw, dn_mapW hv, dn_mapW hv, dn_mapW hv, (k kw).2]

/-- Optimized differences of fields without map literals: list differences call the operations of the literal
elements, tuple differences and map differences of top fields call none. -/
theorem ff_opt_diff (oa : ∀ S, OptAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) {name : String} {x y : Term}
    (fx : FieldC Fn (TField Ein) (LF Ein) (MField TN) name x)
    (fy : FieldC Fn (TField Ein) (LF Ein) (MField TN) name y)
    (S : List (Term × Term)) {m : Nat} (hm : Ke + 3 ≤ m) :
    ∃ w, Elixir.Module.Types.Descr.«opt_difference/4» (D m) (.atom name) x y (.map S) = .ok w ∧
      (kept (.atom name, w) = Bool.true → FieldC Fn (TField Ty) (LF Ty) (MField TN) name w) ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (keptO name w) p = (dn name (some x) p && !dn name (some y) p) :=
  let ⟨w, run, rest⟩ := ff_opt_diffU gc ef hKe inty oa fx fy S; ⟨w, run m hm, rest⟩

end


/-- Optimized differences into a class also give their results in any class containing it. -/
theorem OptDAt.liftG {Fn₁ Fn₂ : Term → Prop} {Nd : List Term} {exp : Term → Term} {Ty₁ Ty₂ : Term → Prop}
    {K₁ K₂ Ke : Nat} (gc₁ : GClass Fn₁ Nd Ty₁ exp K₁) (gc₂ : GClass Fn₂ Nd Ty₂ exp K₂) (sub : ∀ {x}, Ty₁ x → Ty₂ x)
    {A : Term → Prop} (hA : ∀ {a}, A a → Ty₁ a) {S : List (Term × Term)}
    (od : OptDAt A A Ty₁ GW (gdw Ty₁ Nd exp) Ke S) : OptDAt A A Ty₂ GW (gdw Ty₂ Nd exp) Ke S where
  opt_diffU := fun {a b} pa pb => by
    obtain ⟨c, hc, run, sem⟩ := od.opt_diffU pa pb
    refine ⟨c, sub hc, run, fun w => ?_⟩
    rw [← gdw_transferA gc₁ gc₂ sub hc w, sem, gdw_transferA gc₁ gc₂ sub (hA pa) w,
      gdw_transferA gc₁ gc₂ sub (hA pb) w]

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

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Bounds on the literals of BDDs. -/

/-- The literals of a BDD are among at most `n` terms. -/
def LitsLe (n : Nat) (b : Term) : Prop := ∃ U : List Term, U.length ≤ n ∧ Bdd (· ∈ U) b

theorem LitsLe.mono {n n' : Nat} {b : Term} (le : n ≤ n') (h : LitsLe n b) : LitsLe n' b :=
  let ⟨U, l, w⟩ := h
  ⟨U, by omega, w⟩

theorem litsLe_top : LitsLe 0 (.atom "bdd_top") := ⟨[], Nat.le_refl _, Bdd.top⟩
theorem litsLe_bot : LitsLe 0 (.atom "bdd_bot") := ⟨[], Nat.le_refl _, Bdd.bot⟩

theorem litsLe_leaf (k : Int) (x y : Term) : LitsLe 1 (.tuple #[.integer k, x, y]) :=
  ⟨[_], Nat.le_refl _, Bdd.leaf_iff.mpr (List.mem_singleton_self _)⟩

theorem litsLe_leafOrBot {ok : Term → Prop} {t : Term} (h : LeafOrBot ok t) : LitsLe 1 t := by
  rcases h with rfl | ⟨k, x, y, rfl, -⟩
  · exact litsLe_bot.mono (Nat.zero_le _)
  · exact litsLe_leaf k x y

theorem litsLe_leaf_pos {n : Nat} {k : Int} {x y : Term} (h : LitsLe n (.tuple #[.integer k, x, y])) : 1 ≤ n := by
  obtain ⟨U, l, w⟩ := h
  have := Bdd.leaf_iff.mp w
  cases U with
  | nil => simp at this
  | cons _ _ => simp at l; omega

/-- The children of a node have fewer literals: none of them is the node's literal. -/
theorem litsLe_node {n : Nat} {h : Int} {a c u d : Term} (hb : LitsLe n (.tuple #[.integer h, a, c, u, d])) :
    1 ≤ n ∧ LitsLe (n - 1) c ∧ LitsLe (n - 1) u ∧ LitsLe (n - 1) d := by
  obtain ⟨U, l, w⟩ := hb
  obtain ⟨-, aU, wc, wu, wd⟩ := Bdd.node_iff.mp w
  have lt : (U.filter fun t => decide (compare (fuel a t) a t = .lt)).length < U.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨a, aU, by simp⟩
  have sub : ∀ t, Above (· ∈ U) a t → t ∈ U.filter fun t => decide (compare (fuel a t) a t = .lt) :=
    fun t ht => List.mem_filter.mpr ⟨ht.1, by simp [ht.2]⟩
  exact ⟨by omega, ⟨_, by omega, wc.mono sub⟩, ⟨_, by omega, wu.mono sub⟩, ⟨_, by omega, wd.mono sub⟩⟩

/-- A node with the literal and the branches of a node. -/
theorem litsLe_node_bot {n : Nat} {h h' : Int} {a c u d : Term} (hb : LitsLe n (.tuple #[.integer h, a, c, u, d])) :
    LitsLe n (.tuple #[.integer h', a, c, .atom "bdd_bot", d]) := by
  obtain ⟨U, l, w⟩ := hb
  obtain ⟨la, aU, wc, -, wd⟩ := Bdd.node_iff.mp w
  exact ⟨U, l, Bdd.node_iff.mpr ⟨la, aU, wc, Bdd.bot, wd⟩⟩

/-- The results of operations whose results are BDDs of the literals of their operand. -/
theorem litsLe_keep {a r : Term} {n : Nat} (keep : ∀ ok, Bdd ok a → Bdd ok r) (ha : LitsLe n a) : LitsLe n r :=
  let ⟨U, l, w⟩ := ha
  ⟨U, l, keep _ w⟩

/-- The results of operations whose results are BDDs of the literals of their operands. -/
theorem litsLe_op {a b r : Term} {na nb : Nat} (keep : ∀ ok, Bdd ok a → Bdd ok b → Bdd ok r) (ha : LitsLe na a)
    (hb : LitsLe nb b) : LitsLe (na + nb) r := by
  obtain ⟨Ua, la, wa⟩ := ha
  obtain ⟨Ub, lb, wb⟩ := hb
  exact ⟨Ua ++ Ub, by simp; omega,
    keep _ (wa.mono fun _ h => List.mem_append_left _ h) (wb.mono fun _ h => List.mem_append_right _ h)⟩

/-! Optimized differences of map types whose literals climb levels: the comparison of two map literals whose fields
hold elements of a class `Fin` answers with differences and intersections whose fields hold elements of a class `Fd`,
and with unions whose fields hold elements of a class `Fu`; with all three the levels of a family of classes,
`bdd_difference/3` on map BDDs climbs a number of levels bounded by the numbers of literals of its BDDs
(`diff3C_ok`). -/

/-- What a leaf comparison answers, with result leaves of differences and intersections in `okd` and of unions in
`oku`. -/
def CmpOkG (Val : (Term → Bool) → Prop) (okd oku : Term → Prop) (a₁ a₂ type res : Term) : Prop :=
  (res = .atom "disjoint" ∧ ∀ ρ, Val ρ → (ρ a₁ && ρ a₂) = Bool.false) ∨
  (res = .atom "subtype" ∧ ∀ ρ, Val ρ → ρ a₁ = Bool.true → ρ a₂ = Bool.true) ∨
  (∃ ad at', res = .tuple #[.atom "one_key_difference", ad, at'] ∧ LeafOrBot okd ad ∧
    (type ≠ .atom "union" → LeafOrBot okd at') ∧ (type = .atom "union" → LeafOrBot oku at') ∧
    (∀ ρ, Val ρ → eval ρ ad = (ρ a₁ && !ρ a₂)) ∧
    (type = .atom "intersection" → ∀ ρ, Val ρ → eval ρ at' = (ρ a₁ && ρ a₂)) ∧
    (type = .atom "union" → ∀ ρ, Val ρ → eval ρ at' = (ρ a₁ || ρ a₂)) ∧
    (type = .atom "none" → at' = .atom "bdd_bot")) ∨
  res = .atom "none"

theorem leafOrBot_mono {ok ok' : Term → Prop} (h : ∀ {t}, ok t → ok' t) {t : Term} (ht : LeafOrBot ok t) :
    LeafOrBot ok' t := by
  rcases ht with rfl | ⟨k, x, y, rfl, okt⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨k, x, y, rfl, h okt⟩

section
variable {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

/-- Storing a field into the fields of a literal makes a leaf of the literal's maps with that field, a literal of any
class holding the tag, the fields and the stored field. -/
theorem store_leafL (ef : OptBase E V den K) {F : Term → Prop} (inc : ∀ {a}, F a → E a) {tag : Term} (g : TagV F tag)
    {l : List (Term × Term)} (sl : FieldsV F l) (a : String) {d : Term} (hd : FieldValue F d) :
    ∃ (k : Int) (l' : List (Term × Term)), Erlang.orddict.«store/3» (.atom a) d (fieldsTerm l) = .ok (fieldsTerm l') ∧
      Elixir.Module.Types.Descr.«bdd_leaf_new/2» tag (fieldsTerm l') =
        .ok (.tuple #[.integer k, tag, fieldsTerm l']) ∧
      MLit F (.tuple #[.integer k, tag, fieldsTerm l']) ∧
      ∀ w, valM E den w (.tuple #[.integer k, tag, fieldsTerm l']) = Bool.true ↔
        MSemExcept den tag l a w ∧ FieldSem den d (w (.atom a)) := by
  obtain ⟨l', runS, sl', -, look⟩ := store_val a hd sl
  obtain ⟨k, leaf, key⟩ := leaf_new_keyM g (l'.map fun e => .tuple #[e.1, e.2])
  have ne : ¬(tag = .atom "open" ∧ l' = []) := by
    rintro ⟨-, rfl⟩
    have := look a
    simp [mapLookup] at this
  refine ⟨k, l', runS, leaf, ⟨⟨k, tag, l', rfl, g, sl'⟩, fun ⟨_, e⟩ => leaf_not_top ne e, key⟩, fun w => ?_⟩
  rw [valM_leaf ef (FieldsV.mono (fun _ h => inc h) sl') (TagV.mono (fun _ h => inc h) g), msem_store look]

variable {Fin Fd Fu : Term → Prop} (ef : OptBase E V den K) (inD : ∀ {a}, Fin a → Fd a) (inU : ∀ {a}, Fin a → Fu a)
  (dE : ∀ {a}, Fd a → E a) (uE : ∀ {a}, Fu a → E a)
include ef inD inU dE uE

/-- The one-key difference of a literal and another that agrees with it but at one key, with the fields of the
answers in the classes of the field operations' results. -/
theorem one_key_valGU {k₁ : Int} {tag : Term} (g : TagV Fin tag)
    {l : List (Term × Term)} (sl : FieldsV Fin l) (a₂ : Term) {a : String}
    {t₁ t₂ : Term} {o₁ o₂ : Bool} (ht₁ : Fin t₁) (ht₂ : Fin t₂)
    (split : ∀ w, MSem den tag l w ↔ MSemExcept den tag l a w ∧ FieldSem den (.tuple #[t₁, boolAtom o₁]) (w (.atom a)))
    (type : Term) (S : List (Term × Term)) (od : OptDAt Fin Fin Fd V den K S) (oi : OptIAt Fin Fin Fd V den K S)
    (ou : OptUAt Fin Fin Fu V den K S)
    (htype : type = .atom "none" ∨ type = .atom "intersection" ∨ type = .atom "union")
    (rel : ∀ w, MSem den tag l w → (valM E den w a₂ = Bool.true ↔ FieldSem den (.tuple #[t₂, boolAtom o₂]) (w (.atom a))))
    (full : type = .atom "union" → ∀ w, valM E den w a₂ = Bool.true ↔
      MSemExcept den tag l a w ∧ FieldSem den (.tuple #[t₂, boolAtom o₂]) (w (.atom a))) :
    ∃ res, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«opt_map_leaf_one_key_difference/7» (D m) tag (fieldsTerm l) (.atom a)
        (.tuple #[t₁, boolAtom o₁]) (.tuple #[t₂, boolAtom o₂]) type (.map S) = .ok res) ∧
      CmpOkG (ValM E den) (MLit Fd) (MLit Fu) (.tuple #[.integer k₁, tag, fieldsTerm l]) a₂ type res := by
  have iE : ∀ {a}, Fin a → E a := fun h => dE (inD h)
  have v₁ : ∀ w, valM E den w (.tuple #[.integer k₁, tag, fieldsTerm l]) = Bool.true ↔ MSem den tag l w :=
    valM_leaf ef (FieldsV.mono (fun _ h => iE h) sl) (TagV.mono (fun _ h => iE h) g)
  obtain ⟨c, hc, runc, semc⟩ : ∃ c, Fd c ∧ (∀ m, K ≤ m → Elixir.Module.Types.Descr.«field_opt_difference/3» (D m)
      (.tuple #[t₁, boolAtom o₁]) (.tuple #[t₂, boolAtom o₂]) (.map S) = .ok (.tuple #[c, boolAtom (o₁ && !o₂)])) ∧
      ∀ x, FieldSem den (.tuple #[c, boolAtom (o₁ && !o₂)]) x ↔
        FieldSem den (.tuple #[t₁, boolAtom o₁]) x ∧ ¬FieldSem den (.tuple #[t₂, boolAtom o₂]) x := by
    obtain ⟨c, hc, run, sem⟩ := od.opt_diffU ht₁ ht₂
    refine ⟨c, hc, fun m hm => ?_, fieldSem_diff sem⟩
    simp only [Elixir.Module.Types.Descr.«field_opt_difference/3», run m hm]
    cases o₁ <;> cases o₂ <;> simp [boolAtom, Lynx.Except.andAlso, Erlang.erlang.«not/1»]
  obtain ⟨e, rune, seme⟩ := field_empty1_valU ef (dE hc) (o₁ && !o₂)
  cases e
  rotate_left
  · refine ⟨.atom "subtype", fun m hm => ?_, Or.inr (Or.inl ⟨rfl, fun ρ ⟨w, ew⟩ h => ?_⟩)⟩
    · rw [Elixir.Module.Types.Descr.«opt_map_leaf_one_key_difference/7».eq_def]
      simp only [runc m hm, rune m hm, Lynx.Except.ok_bind]
      simp [boolAtom, isMember]
    · subst ew
      have hm₁ := (v₁ w).mp h
      have f₁ := ((split w).mp hm₁).2
      refine (rel w hm₁).mpr (Classical.byContradiction fun nf => ?_)
      exact (seme.mp rfl) (w (.atom a)) ((semc (w (.atom a))).mpr ⟨f₁, nf⟩)
  obtain ⟨kd, ld, runS, leafd, okd, semd⟩ := store_leafL ef dE (TagV.mono (fun _ h => inD h) g)
    (FieldsV.mono (fun _ h => inD h) sl) a (d := .tuple #[c, boolAtom (o₁ && !o₂)]) ⟨c, _, rfl, hc⟩
  have sad : ∀ ρ, ValM E den ρ → eval ρ (.tuple #[.integer kd, tag, fieldsTerm ld]) =
      (ρ (.tuple #[.integer k₁, tag, fieldsTerm l]) && !ρ a₂) := by
    rintro ρ ⟨w, rfl⟩
    rw [eval_leaf]
    apply Bool.eq_iff_iff.mpr
    rw [semd, Bool.and_eq_true, v₁, Bool.not_eq_true', ← Bool.not_eq_true, split, semc]
    constructor
    · rintro ⟨h, f₁, nf₂⟩
      exact ⟨⟨h, f₁⟩, fun r => nf₂ ((rel w ((split w).mpr ⟨h, f₁⟩)).mp r)⟩
    · rintro ⟨⟨h, f₁⟩, nr⟩
      exact ⟨h, f₁, fun f₂ => nr ((rel w ((split w).mpr ⟨h, f₁⟩)).mpr f₂)⟩
  have ad : LeafOrBot (MLit Fd) (.tuple #[.integer kd, tag, fieldsTerm ld]) := Or.inr ⟨kd, _, _, rfl, okd⟩
  rcases htype with rfl | rfl | rfl
  · refine ⟨_, fun m hm => ?_, Or.inr (Or.inr (Or.inl ⟨_, .atom "bdd_bot", rfl, ad, fun _ => Or.inl rfl, fun h => by simp at h,
      sad, fun h => by simp at h, fun h => by simp at h, fun _ => rfl⟩))⟩
    rw [Elixir.Module.Types.Descr.«opt_map_leaf_one_key_difference/7».eq_def]
    simp only [runc m hm, rune m hm, runS, leafd, Lynx.Except.ok_bind]
    simp [boolAtom, isMember]
  · obtain ⟨ci, hci, runi, semi⟩ : ∃ c, Fd c ∧ (∀ m, K ≤ m → Elixir.Module.Types.Descr.«field_opt_intersection/3» (D m)
        (.tuple #[t₁, boolAtom o₁]) (.tuple #[t₂, boolAtom o₂]) (.map S) = .ok (.tuple #[c, boolAtom (o₁ && o₂)])) ∧
        ∀ x, FieldSem den (.tuple #[c, boolAtom (o₁ && o₂)]) x ↔
          FieldSem den (.tuple #[t₁, boolAtom o₁]) x ∧ FieldSem den (.tuple #[t₂, boolAtom o₂]) x := by
      obtain ⟨c, hc, run, sem⟩ := oi.opt_interU ht₁ ht₂
      refine ⟨c, hc, fun m hm => ?_, fieldSem_meet sem⟩
      simp only [Elixir.Module.Types.Descr.«field_opt_intersection/3», run m hm]
      cases o₁ <;> cases o₂ <;> simp [boolAtom, Lynx.Except.andAlso]
    obtain ⟨ei, runei, semei⟩ := field_empty1_valU ef (dE hci) (o₁ && o₂)
    cases ei
    · obtain ⟨ki, li, runSi, leafi, oki, semli⟩ := store_leafL ef dE (TagV.mono (fun _ h => inD h) g)
        (FieldsV.mono (fun _ h => inD h) sl) a (d := .tuple #[ci, boolAtom (o₁ && o₂)]) ⟨ci, _, rfl, hci⟩
      refine ⟨_, fun m hm => ?_, Or.inr (Or.inr (Or.inl ⟨_, _, rfl, ad, fun _ => Or.inr ⟨ki, _, _, rfl, oki⟩,
        fun h => by simp at h, sad, fun _ ρ hρ => ?_, fun h => by simp at h, fun h => by simp at h⟩))⟩
      · rw [Elixir.Module.Types.Descr.«opt_map_leaf_one_key_difference/7».eq_def]
        simp only [runc m hm, rune m hm, runS, leafd, runi m hm, runei m hm, runSi, leafi, Lynx.Except.ok_bind]
        simp [boolAtom, isMember]
      · obtain ⟨w, rfl⟩ := hρ
        rw [eval_leaf]
        apply Bool.eq_iff_iff.mpr
        rw [semli, Bool.and_eq_true, v₁, split, semi]
        constructor
        · rintro ⟨h, f₁, f₂⟩
          exact ⟨⟨h, f₁⟩, (rel w ((split w).mpr ⟨h, f₁⟩)).mpr f₂⟩
        · rintro ⟨⟨h, f₁⟩, r⟩
          exact ⟨h, f₁, (rel w ((split w).mpr ⟨h, f₁⟩)).mp r⟩
    · refine ⟨_, fun m hm => ?_, Or.inr (Or.inr (Or.inl ⟨_, .atom "bdd_bot", rfl, ad, fun _ => Or.inl rfl,
        fun h => by simp at h, sad, fun _ ρ hρ => ?_, fun h => by simp at h, fun h => by simp at h⟩))⟩
      · rw [Elixir.Module.Types.Descr.«opt_map_leaf_one_key_difference/7».eq_def]
        simp only [runc m hm, rune m hm, runS, leafd, runi m hm, runei m hm, Lynx.Except.ok_bind]
        simp [boolAtom, isMember]
      · obtain ⟨w, rfl⟩ := hρ
        symm
        apply Bool.eq_false_iff.mpr
        intro h
        rw [Bool.and_eq_true, v₁] at h
        obtain ⟨h₁, h₂⟩ := h
        have f₁ := ((split w).mp h₁).2
        exact (semei.mp rfl) (w (.atom a)) ((semi (w (.atom a))).mpr ⟨f₁, (rel w h₁).mp h₂⟩)
  · obtain ⟨cu, hcu, runu, semu⟩ := field_opt_union_valUni (o₁ := o₁) (o₂ := o₂) rfl rfl ht₁ ht₂ S
      ou
    obtain ⟨ku, lu, runSu, leafu, oku, semlu⟩ := store_leafL ef uE (TagV.mono (fun _ h => inU h) g)
      (FieldsV.mono (fun _ h => inU h) sl) a (d := .tuple #[cu, boolAtom (o₁ || o₂)]) ⟨cu, _, rfl, hcu⟩
    refine ⟨_, fun m hm => ?_, Or.inr (Or.inr (Or.inl ⟨_, _, rfl, ad, fun h => absurd rfl h, fun _ => Or.inr ⟨ku, _, _, rfl, oku⟩,
      sad, fun h => by simp at h, fun _ ρ hρ => ?_, fun h => by simp at h⟩))⟩
    · rw [Elixir.Module.Types.Descr.«opt_map_leaf_one_key_difference/7».eq_def]
      simp only [runc m hm, rune m hm, runS, leafd, runu m hm, runSu, leafu, Lynx.Except.ok_bind]
      simp [boolAtom, isMember]
    · obtain ⟨w, rfl⟩ := hρ
      rw [eval_leaf]
      apply Bool.eq_iff_iff.mpr
      rw [semlu, Bool.or_eq_true, v₁, split, full rfl w, semu]
      constructor
      · rintro ⟨h, f₁ | f₂⟩
        · exact Or.inl ⟨h, f₁⟩
        · exact Or.inr ⟨h, f₂⟩
      · rintro (⟨h, f₁⟩ | ⟨h, f₂⟩)
        · exact ⟨h, Or.inl f₁⟩
        · exact ⟨h, Or.inr f₂⟩

/-- The one-key difference of a literal and another that agrees with it but at one key, with the fields of the
answers in the classes of the field operations' results. -/
theorem one_key_valG {m : Nat} (hm : K ≤ m) {k₁ : Int} {tag : Term} (g : TagV Fin tag)
    {l : List (Term × Term)} (sl : FieldsV Fin l) (a₂ : Term) {a : String}
    {t₁ t₂ : Term} {o₁ o₂ : Bool} (ht₁ : Fin t₁) (ht₂ : Fin t₂)
    (split : ∀ w, MSem den tag l w ↔ MSemExcept den tag l a w ∧ FieldSem den (.tuple #[t₁, boolAtom o₁]) (w (.atom a)))
    (type : Term) (S : List (Term × Term)) (od : OptDAt Fin Fin Fd V den K S) (oi : OptIAt Fin Fin Fd V den K S)
    (ou : OptUAt Fin Fin Fu V den K S)
    (htype : type = .atom "none" ∨ type = .atom "intersection" ∨ type = .atom "union")
    (rel : ∀ w, MSem den tag l w → (valM E den w a₂ = Bool.true ↔ FieldSem den (.tuple #[t₂, boolAtom o₂]) (w (.atom a))))
    (full : type = .atom "union" → ∀ w, valM E den w a₂ = Bool.true ↔
      MSemExcept den tag l a w ∧ FieldSem den (.tuple #[t₂, boolAtom o₂]) (w (.atom a))) :
    ∃ res, Elixir.Module.Types.Descr.«opt_map_leaf_one_key_difference/7» (D m) tag (fieldsTerm l) (.atom a)
        (.tuple #[t₁, boolAtom o₁]) (.tuple #[t₂, boolAtom o₂]) type (.map S) = .ok res ∧
      CmpOkG (ValM E den) (MLit Fd) (MLit Fu) (.tuple #[.integer k₁, tag, fieldsTerm l]) a₂ type res :=
  let ⟨res, run, cmp⟩ := one_key_valGU ef inD inU dE uE g sl a₂ ht₁ ht₂ split type S od oi ou htype rel full
  ⟨res, run m hm, cmp⟩

/-- `opt_map_leaf_difference/4` compares map literals soundly, with the fields of the answers in the classes of the
field operations' results. -/
theorem map_leaf_cmpGU (fT : Fin (.atom "term")) (fN : Fin (.map [])) (a₁ a₂ type : Term)
    (S : List (Term × Term)) (od : OptDAt Fin Fin Fd V den K S) (oi : OptIAt Fin Fin Fd V den K S)
    (ou : OptUAt Fin Fin Fu V den K S) (ht : TypeOk type) (h₁ : MLit Fin a₁) (h₂ : MLit Fin a₂) :
    ∃ res, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«opt_map_leaf_difference/4» (D m) a₁ a₂ type (.map S) = .ok res) ∧
      CmpOkG (ValM E den) (MLit Fd) (MLit Fu) a₁ a₂ type res := by
  have iE : ∀ e, Fin e → E e := fun _ h => dE (inD h)
  obtain ⟨⟨k₁, t₁, l₁, rfl, g₁, s₁⟩, n₁, key₁⟩ := h₁
  obtain ⟨⟨k₂, t₂, l₂, rfl, g₂, s₂⟩, n₂, key₂⟩ := h₂
  have nt₁ : ¬(t₁ = .atom "open" ∧ l₁ = []) := fun ⟨a, b⟩ => n₁ ⟨_, by rw [a, b]; rfl⟩
  have v₁ := valM_leaf ef (k := k₁) (FieldsV.mono iE s₁) (TagV.mono iE g₁)
  have v₂ := valM_leaf ef (k := k₂) (FieldsV.mono iE s₂) (TagV.mono iE g₂)
  by_cases c1 : (t₂ = .atom "open" ∧ ∃ b f, l₂ = [(.atom b, f)]) ∧ type ≠ .atom "union"
  · obtain ⟨⟨rfl, b, f₂, rfl⟩, nu⟩ := c1
    obtain ⟨u₂, o₂, rfl, hu₂⟩ := (s₂.1 (.atom b, f₂) (by simp)).2
    have rel₂ : ∀ w, valM E den w (.tuple #[.integer k₂, .atom "open", fieldsTerm [(.atom b, .tuple #[u₂, boolAtom o₂])]]) =
        Bool.true ↔ FieldSem den (.tuple #[u₂, boolAtom o₂]) (w (.atom b)) := fun w => by rw [v₂, msem_one]
    have e2 : fieldsTerm [(Term.atom b, Term.tuple #[u₂, boolAtom o₂])] =
        .cons (.tuple #[.atom b, .tuple #[u₂, boolAtom o₂]]) .nil := rfl
    have tyc : type = .atom "none" ∨ type = .atom "intersection" := by
      rcases ht with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h nu
    have fnd := find_val b s₁
    cases hl : mapLookup l₁ (.atom b) with
    | none =>
      rw [hl] at fnd
      rcases g₁ with rfl | rfl | ⟨dl, rfl, dv⟩
      · have nn : fieldsTerm l₁ ≠ .nil := fun e => nt₁ ⟨rfl, fieldsTerm_eq_nil.mp e⟩
        refine ⟨.atom "none", fun m hm => ?_, Or.inr (Or.inr (Or.inr rfl))⟩
        rw [Elixir.Module.Types.Descr.«opt_map_leaf_difference/4».eq_def]
        simp only [e2]
        rcases tyc with rfl | rfl <;>
          simp [Erlang.erlang.«/=/2», fnd, Erlang.erlang.«==/2», Lynx.Except.andAlso,
            Erlang.erlang.«not/1», nn, Elixir.Module.Types.Descr.«map_key_tag_to_field/1»]
      · have absent : ∀ w, MSem den (.atom "closed") l₁ w → w (.atom b) = Option.none := fun w h => by
          rcases (fsem_none hl (w (.atom b))).mp (h b) with c | e
          · exact absurd c (by decide)
          · exact e
        cases o₂
        · refine ⟨.atom "disjoint", fun m hm => ?_, Or.inl ⟨rfl, fun ρ ⟨w, e⟩ => ?_⟩⟩
          · rw [Elixir.Module.Types.Descr.«opt_map_leaf_difference/4».eq_def]
            simp only [e2]
            rcases tyc with rfl | rfl <;>
              simp [Erlang.erlang.«/=/2», fnd, Erlang.erlang.«==/2», Lynx.Except.andAlso,
                Erlang.erlang.«not/1», Elixir.Module.Types.Descr.«map_key_tag_to_field/1», boolAtom, isMember]
          · subst e
            apply Bool.eq_false_iff.mpr
            intro h
            rw [Bool.and_eq_true, v₁, rel₂] at h
            rw [absent w h.1, fieldSem_mk] at h
            simp at h
        · refine ⟨.atom "subtype", fun m hm => ?_, Or.inr (Or.inl ⟨rfl, fun ρ ⟨w, e⟩ h => ?_⟩)⟩
          · rw [Elixir.Module.Types.Descr.«opt_map_leaf_difference/4».eq_def]
            simp only [e2]
            rcases tyc with rfl | rfl <;>
              simp [Erlang.erlang.«/=/2», fnd, Erlang.erlang.«==/2», Lynx.Except.andAlso,
                Erlang.erlang.«not/1», Elixir.Module.Types.Descr.«map_key_tag_to_field/1», boolAtom, isMember]
          · subst e
            rw [v₁] at h
            rw [rel₂, absent w h, fieldSem_mk]
            simp
      · -- the default field of the domains at the key meets the field of the negated literal
        have gd : TagV Fin (fieldsTerm dl) := Or.inr (Or.inr ⟨dl, rfl, dv⟩)
        have hu₁ := tagType_valueP fT fN gd "atom"
        have split := msem_split_absent ef (TagV.mono iE gd) hl
        obtain ⟨bd, rund, soundd⟩ := field_disj_boolU ef (f₁ := tagField (fieldsTerm dl))
          ⟨_, Bool.true, rfl, iE _ hu₁⟩ ⟨u₂, o₂, rfl, iE _ hu₂⟩
        have ne : ∀ s, Erlang.erlang.«==/2» (fieldsTerm dl) (.atom s) = .ok (.atom "false") := fun s => by
          simp [Erlang.erlang.«==/2», fieldsTerm_ne_atom, Term.false]
        cases bd
        · obtain ⟨res, run, cmp⟩ := one_key_valGU ef inD inU dE uE gd s₁ (k₁ := k₁) (o₁ := Bool.true)
            (.tuple #[.integer k₂, .atom "open", fieldsTerm [(.atom b, .tuple #[u₂, boolAtom o₂])]]) hu₁ hu₂ split
            type S od oi ou (by rcases tyc with h | h <;> simp [h]) (fun w _ => rel₂ w) (fun h => absurd h nu)
          refine ⟨res, fun m hm => ?_, cmp⟩
          specialize run m hm
          rw [Elixir.Module.Types.Descr.«opt_map_leaf_difference/4».eq_def]
          simp only [e2]
          simp [tagField, boolAtom] at run rund
          rcases tyc with rfl | rfl <;>
            simp [Erlang.erlang.«/=/2», fnd, ne, Lynx.Except.andAlso, key_tag_field gd, tagField,
              rund m hm, boolAtom, run]
        · refine ⟨.atom "disjoint", fun m hm => ?_, Or.inl ⟨rfl, fun ρ ⟨w, e⟩ => ?_⟩⟩
          · rw [Elixir.Module.Types.Descr.«opt_map_leaf_difference/4».eq_def]
            simp only [e2]
            simp [tagField, boolAtom] at rund
            rcases tyc with rfl | rfl <;>
              simp [Erlang.erlang.«/=/2», fnd, ne, Lynx.Except.andAlso, key_tag_field gd, tagField,
                rund m hm, boolAtom]
          · subst e
            apply Bool.eq_false_iff.mpr
            intro h
            rw [Bool.and_eq_true, v₁, rel₂, split] at h
            exact soundd rfl _ h.1.2 h.2
    | some f₁ =>
      rw [hl] at fnd
      obtain ⟨u₁, o₁, ef₁, hu₁⟩ := lookup_fieldValue s₁ hl
      subst ef₁
      obtain ⟨bd, rund, soundd⟩ := field_disj_boolU ef ⟨u₁, o₁, rfl, iE _ hu₁⟩ ⟨u₂, o₂, rfl, iE _ hu₂⟩
      cases bd
      · obtain ⟨res, run, cmp⟩ := one_key_valGU ef inD inU dE uE g₁ s₁ (k₁ := k₁)
          (.tuple #[.integer k₂, .atom "open", fieldsTerm [(.atom b, .tuple #[u₂, boolAtom o₂])]]) hu₁ hu₂
          (msem_split hl) type S od oi ou
          (by rcases tyc with h | h <;> simp [h]) (fun w _ => rel₂ w) (fun h => absurd h nu)
        refine ⟨res, fun m hm => ?_, cmp⟩
        specialize run m hm
        rw [Elixir.Module.Types.Descr.«opt_map_leaf_difference/4».eq_def]
        simp only [e2]
        simp only [boolAtom] at run rund
        rcases g₁ with rfl | rfl | ⟨dl, rfl, -⟩ <;> rcases tyc with rfl | rfl <;>
          simp [Erlang.erlang.«/=/2», fnd, Erlang.erlang.«==/2», Lynx.Except.andAlso,
            Erlang.erlang.«not/1», rund m hm, boolAtom, run, fieldsTerm_ne_atom]
      · refine ⟨.atom "disjoint", fun m hm => ?_, Or.inl ⟨rfl, fun ρ ⟨w, e⟩ => ?_⟩⟩
        · rw [Elixir.Module.Types.Descr.«opt_map_leaf_difference/4».eq_def]
          simp only [e2]
          simp only [boolAtom] at rund
          rcases g₁ with rfl | rfl | ⟨dl, rfl, -⟩ <;> rcases tyc with rfl | rfl <;>
            simp [Erlang.erlang.«/=/2», fnd, Erlang.erlang.«==/2», Lynx.Except.andAlso,
              Erlang.erlang.«not/1», rund m hm, boolAtom, fieldsTerm_ne_atom]
        · subst e
          apply Bool.eq_false_iff.mpr
          intro h
          rw [Bool.and_eq_true, v₁, rel₂, msem_split hl] at h
          exact soundd rfl _ h.1.2 h.2
  · have h : t₂ = .atom "open" → (∃ key f, l₂ = [(key, f)]) → type = .atom "union" := by
      rintro ho ⟨key, f, rfl⟩
      obtain ⟨b, rfl⟩ := (s₂.1 (key, f) (by simp)).1
      exact Classical.byContradiction fun nu => c1 ⟨⟨ho, b, f, rfl⟩, nu⟩
    -- literals with domains have no strategy
    by_cases atoms : ¬∃ x₁ x₂ : String, t₁ = .atom x₁ ∧ t₂ = .atom x₂
    · have hs : ∀ m, K ≤ m → Elixir.Module.Types.Descr.«opt_map_difference_strategy/4» (D m) (fieldsTerm l₁) (fieldsTerm l₂) t₁ t₂ =
          .ok (.atom "none") := by
        intro m _
        rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/4».eq_def]
        simp [atoms_guard g₁ g₂ atoms]
      exact ⟨_, fun m hm => leaf_diff_general h (hs m hm) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), Or.inr (Or.inr (Or.inr rfl))⟩
    obtain ⟨t₁, t₂, rfl, rfl⟩ := Classical.not_not.mp atoms
    have g₁' := g₁.of_atom
    have g₂' := g₂.of_atom
    obtain ⟨st, hs, dres⟩ := dstrat_valU ef g₁' g₂' (FieldsV.mono iE s₁) (FieldsV.mono iE s₂)
    rcases dres with ⟨rfl, s, hd⟩ | ⟨a, p₁, p₂, rfl, et, -, -, la₁, la₂, eqv⟩ | ⟨rfl, sub⟩ | rfl
    · refine ⟨_, fun m hm => leaf_diff_general h (hs m hm) (Or.inl ⟨rfl, rfl⟩), Or.inl ⟨rfl, fun ρ ⟨w, e⟩ => ?_⟩⟩
      subst e
      apply Bool.eq_false_iff.mpr
      intro hh
      rw [Bool.and_eq_true, v₁, v₂] at hh
      exact hd (w (.atom s)) (hh.1 s) (hh.2 s)
    · obtain ⟨u₁, o₁, rfl, hu₁⟩ := lookup_fieldValue s₁ la₁
      obtain ⟨u₂, o₂, rfl, hu₂⟩ := lookup_fieldValue s₂ la₂
      subst et
      have full : ∀ w, valM E den w (.tuple #[.integer k₂, .atom t₁, fieldsTerm l₂]) = Bool.true ↔
          MSemExcept den (.atom t₁) l₁ a w ∧ FieldSem den (.tuple #[u₂, boolAtom o₂]) (w (.atom a)) := by
        intro w
        rw [v₂, msem_split la₂]
        constructor
        · rintro ⟨⟨hs', hd⟩, ha⟩; exact ⟨⟨fun s ne => (eqv s ne t₁ (w (.atom s))).mpr (hs' s ne), hd⟩, ha⟩
        · rintro ⟨⟨hs', hd⟩, ha⟩; exact ⟨⟨fun s ne => (eqv s ne t₁ (w (.atom s))).mp (hs' s ne), hd⟩, ha⟩
      obtain ⟨res, run, cmp⟩ := one_key_valGU ef inD inU dE uE g₁ s₁ (k₁ := k₁) _ hu₁ hu₂ (msem_split la₁) type S
        od oi ou ht (fun w hw => by rw [full w, msem_split la₁] at *; exact ⟨fun h => h.2, fun h => ⟨hw.1, h⟩⟩)
        (fun _ => full)
      exact ⟨res, fun m hm => leaf_diff_general h (hs m hm) (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, run m hm⟩))), cmp⟩
    · refine ⟨_, fun m hm => leaf_diff_general h (hs m hm) (Or.inr (Or.inl ⟨rfl, rfl⟩)), Or.inr (Or.inl ⟨rfl, fun ρ ⟨w, e⟩ hh => ?_⟩)⟩
      subst e
      rw [v₁] at hh
      rw [v₂]
      obtain ⟨v₀⟩ := ef.inhabited
      exact msem_of_atoms v₀ (fun s o => sub s o) hh
    · exact ⟨_, fun m hm => leaf_diff_general h (hs m hm) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), Or.inr (Or.inr (Or.inr rfl))⟩

/-- `opt_map_leaf_difference/4` compares map literals soundly, with the fields of the answers in the classes of the
field operations' results. -/
theorem map_leaf_cmpG (fT : Fin (.atom "term")) (fN : Fin (.map [])) {m : Nat} (hm : K ≤ m) (a₁ a₂ type : Term)
    (S : List (Term × Term)) (od : OptDAt Fin Fin Fd V den K S) (oi : OptIAt Fin Fin Fd V den K S)
    (ou : OptUAt Fin Fin Fu V den K S) (ht : TypeOk type) (h₁ : MLit Fin a₁) (h₂ : MLit Fin a₂) :
    ∃ res, Elixir.Module.Types.Descr.«opt_map_leaf_difference/4» (D m) a₁ a₂ type (.map S) = .ok res ∧
      CmpOkG (ValM E den) (MLit Fd) (MLit Fu) a₁ a₂ type res :=
  let ⟨res, run, cmp⟩ := map_leaf_cmpGU ef inD inU dE uE fT fN a₁ a₂ type S od oi ou ht h₁ h₂
  ⟨res, run m hm, cmp⟩

end

section
variable {E Ein Fr : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

/-- Optimized negations of map types, with the fields of the negated literals in the class of the optimized
differences of the top type and the literals' fields. -/
theorem map_neg_valDU (ef : OptBase E V den K) (inR : ∀ {a}, Ein a → Fr a) (rE : ∀ {a}, Fr a → E a) (k₀ : Int)
    {x : Term} (fx : MField Ein x) (S : List (Term × Term))
    (oe : OptSeen (fun S' => OptDAt (· = .atom "term") Ein Fr V den K S') S "map_difference" (MField Ein)
      (MField Ein)) :
    ∃ w, (∀ m, K + 1 ≤ m →
        Elixir.Module.Types.Descr.«opt_map_difference/3» (D m) (.tuple #[.integer k₀, .atom "open", .nil]) x (.map S) = .ok w) ∧
      (kept (.atom "map", w) = Bool.true → MField Fr w ∧ ∀ v, denMF E den w v = !denMF E den x v) ∧
      (kept (.atom "map", w) = Bool.false → ∀ v, denMF E den x v = Bool.true) ∧
      ∀ n, LitsLe n x → LitsLe (n + 1) w := by
  have inc : ∀ {a}, Ein a → E a := fun h => rE (inR h)
  rcases fx with ⟨k, rfl⟩ | wx
  · exact ⟨.atom "bdd_bot", fun m _ => by unfold Elixir.Module.Types.Descr.«opt_map_difference/3»; rfl,
      fun k => by simp [kept] at k, fun _ v => denMF_top (E := E) (den := den) _ v,
      fun _ _ => litsLe_bot.mono (Nat.zero_le _)⟩
  have wE : Bdd (MLit E) x := wx.mono fun _ => MLit.mono fun _ => inc
  have wR : Bdd (MLit Fr) x := wx.mono fun _ => MLit.mono fun _ => inR
  -- plain negations
  have plain : ∀ (arr : Array Term), x = .tuple arr →
      (∀ k key f, x ≠ .tuple #[k, .atom "open", .cons (.tuple #[key, f]) .nil]) →
      ∃ w, (∀ m, K + 1 ≤ m →
          Elixir.Module.Types.Descr.«opt_map_difference/3» (D m) (.tuple #[.integer k₀, .atom "open", .nil]) x (.map S) = .ok w) ∧
        (kept (.atom "map", w) = Bool.true → MField Fr w ∧ ∀ v, denMF E den w v = !denMF E den x v) ∧
        (kept (.atom "map", w) = Bool.false → ∀ v, denMF E den x v = Bool.true) ∧
        ∀ n, LitsLe n x → LitsLe (n + 1) w := by
    intro arr hx none
    obtain ⟨w, run, keep, sem, nl⟩ := neg_okN wE
    have ww := keep _ wE
    refine ⟨w, fun m _ => by rw [opt_neg_plainK k₀ (D m) _ arr hx (not_top_of_ok wE mlit_not) none, run],
      fun _ => ⟨Or.inr (keep _ wR), fun v => by rw [denMF_bdd ww, denMF_bdd wE, sem _ (valM_resp v)]⟩, fun kw v => ?_,
      fun n h => (litsLe_keep keep h).mono (Nat.le_succ n)⟩
    rw [denMF_bdd wE]
    exact neg_drop (sem _ (valM_resp v)) (drop_bdd ww kw _)
  rcases wx.shape with rfl | rfl | ⟨k, a, b, rfl⟩ | ⟨h, lit, c, u, d, rfl⟩
  · refine ⟨.atom "bdd_bot", fun m _ => ?_, fun k => by simp [kept] at k, fun _ v => by simp [denMF_bdd wE],
      fun _ _ => litsLe_bot.mono (Nat.zero_le _)⟩
    rcases opt_bdd_seen_map S (.atom "map_difference") (.tuple #[.integer k₀, .atom "open", .nil]) (.atom "bdd_top") with seen | ⟨S', ok⟩
    · unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
      simp [seen, Elixir.Module.Types.Descr.«map_difference/2», Elixir.Module.Types.Descr.«bdd_difference/2»,
        Erlang.erlang.«=:=/2»]
    · unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
      simp [ok]
      unfold Elixir.Module.Types.Descr.«bdd_difference/3»
      simp [Elixir.Module.Types.Descr.«bdd_difference/2», Erlang.erlang.«=:=/2»]
  · refine ⟨(.tuple #[.integer k₀, .atom "open", .nil]), fun m _ => ?_, fun _ => ⟨Or.inl ⟨_, rfl⟩, fun v => by simp [denMF_top, denMF_bdd wE]⟩,
      fun k => by simp [kept] at k, fun _ _ => (litsLe_leaf _ _ _).mono (by omega)⟩
    rcases opt_bdd_seen_map S (.atom "map_difference") (.tuple #[.integer k₀, .atom "open", .nil]) (.atom "bdd_bot") with seen | ⟨S', ok⟩
    · unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
      simp [seen, Elixir.Module.Types.Descr.«map_difference/2», Elixir.Module.Types.Descr.«bdd_difference/2»,
        Erlang.erlang.«=:=/2»]
    · unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
      simp [ok]
      unfold Elixir.Module.Types.Descr.«bdd_difference/3»
      simp [Elixir.Module.Types.Descr.«bdd_difference/2», Erlang.erlang.«=:=/2»]
  · obtain ⟨l, rfl, g, sl, nt, -, -⟩ := mlit_leaf (Bdd.leaf_iff.mp wx)
    by_cases one : ∃ key f, a = .atom "open" ∧ l = [(key, f)]
    · obtain ⟨key, f, rfl, rfl⟩ := one
      obtain ⟨a, ka⟩ := (sl.1 (key, f) (by simp)).1
      simp only at ka
      subst ka
      obtain ⟨t, o, eft, ht⟩ := (sl.1 (.atom a, f) (by simp)).2
      simp only at eft
      subst eft
      have fx := denMF_one ef (H := k) (a := a) (f := .tuple #[t, boolAtom o]) ⟨t, o, rfl, inc ht⟩
      rcases opt_bdd_seen_map S (.atom "map_difference") (.tuple #[.integer k₀, .atom "open", .nil])
        (.tuple #[.integer k, .atom "open", fieldsTerm [(.atom a, .tuple #[t, boolAtom o])]]) with seen | ⟨S', ok⟩
      · obtain ⟨w, run, keep, sem, nl⟩ := neg_okN wE
        have ww := keep _ wE
        refine ⟨w, fun m _ => ?_, fun _ => ⟨Or.inr (keep _ wR), fun v => by
          rw [denMF_bdd ww, denMF_bdd wE, sem _ (valM_resp v)]⟩, fun kw v => ?_,
          fun n h => (litsLe_keep keep h).mono (Nat.le_succ n)⟩
        · unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
          simp only [fieldsTerm, List.map, Term.list] at seen ⊢
          simp only [leaf_guard, cons_ne_top3, ite_false]
          simp [seen]
          exact (map_difference_neg (not_top_of_ok wE mlit_not) _ rfl).trans run
        · rw [denMF_bdd wE]
          exact neg_drop (sem _ (valM_resp v)) (drop_bdd ww kw _)
      · obtain ⟨c, hc, runc, semc'⟩ := (oe _ _ S' (Or.inl ⟨_, rfl⟩) (Or.inr wx) ok).opt_diffU rfl ht
        have semc : ∀ v, den c v ↔ ¬den t v := fun v => by simp [semc' v, ef.den_term]
        have fd : ∀ m, K ≤ m → Elixir.Module.Types.Descr.«field_opt_difference/3» (D m) (.tuple #[.atom "term", .atom "true"])
            (.tuple #[t, boolAtom o]) (.map S') = .ok (.tuple #[c, boolAtom (!o)]) := by
          intro m hm
          simp only [Elixir.Module.Types.Descr.«field_opt_difference/3», runc m hm]
          cases o <;> simp [boolAtom, Lynx.Except.andAlso, Erlang.erlang.«not/1»]
        have compl := fieldSem_compl (o := o) semc
        have leafCase : ∃ H : Int, 0 ≤ H ∧
            Elixir.Module.Types.Descr.«bdd_leaf_new/2» (.atom "open") (Term.list [.tuple #[.atom a, .tuple #[c, boolAtom (!o)]]]) =
              .ok (.tuple #[.integer H, .atom "open", fieldsTerm [(.atom a, .tuple #[c, boolAtom (!o)])]]) :=
          leaf_one_open _ _
        obtain ⟨H, hH, leaf⟩ := leafCase
        have leafSem : ∀ v, denMF E den (.tuple #[.integer H, .atom "open", fieldsTerm [(.atom a, .tuple #[c, boolAtom (!o)])]]) v =
            !denMF E den (.tuple #[.integer k, .atom "open", fieldsTerm [(.atom a, .tuple #[t, boolAtom o])]]) v := by
          intro v
          apply Bool.eq_iff_iff.mpr
          rw [denMF_one ef (f := .tuple #[c, boolAtom (!o)]) ⟨c, !o, rfl, rE hc⟩, Bool.not_eq_true', ← Bool.not_eq_true, fx,
            compl]
        have leafNeg : MField Fr (.tuple #[.integer H, .atom "open", fieldsTerm [(.atom a, .tuple #[c, boolAtom (!o)])]]) := by
          refine leaf_field (Or.inl rfl) (fieldsV_one ⟨c, !o, rfl, hc⟩) fun k tag l e => ?_
          obtain ⟨e₁, e₂, -⟩ := tuple3_eq e
          simp only [Term.integer.injEq, Term.atom.injEq] at e₁ e₂
          subst e₁ e₂
          exact ⟨fun h => by simp at h, fun _ _ => hH⟩
        simp only [fieldsTerm, List.map, Term.list] at ok leaf
        cases o
        · simp only [boolAtom, Bool.not_false, ite_true, Bool.false_eq_true, ite_false] at ok leaf fd
          refine ⟨_, fun m hm => ?_, fun _ => ⟨leafNeg, leafSem⟩, fun kw => by simp [kept] at kw,
            fun _ _ => (litsLe_leaf _ _ _).mono (by omega)⟩
          have fd := fd m (by omega)
          unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
          simp only [fieldsTerm, List.map, Term.list] at ok leaf ⊢
          simp only [leaf_guard, cons_ne_top3, ite_false]
          simp [ok, fd, Elixir.Module.Types.Descr.«field_empty?/1», Elixir.Module.Types.Descr.«map_key_tag_to_field/1», boolAtom, isMember, leaf]
        · obtain ⟨b, runb, semb⟩ := ef.empty1U (rE hc)
          simp only [boolAtom, Bool.not_true, ite_true, Bool.false_eq_true, ite_false] at ok leaf fd
          cases b
          · refine ⟨_, fun m hm => ?_, fun _ => ⟨leafNeg, leafSem⟩, fun kw => by simp [kept] at kw,
            fun _ _ => (litsLe_leaf _ _ _).mono (by omega)⟩
            have fd := fd m (by omega)
            have runb := runb m (by omega)
            unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
            simp only [fieldsTerm, List.map, Term.list] at ok leaf ⊢
            simp only [leaf_guard, cons_ne_top3, ite_false]
            simp [ok, fd, Elixir.Module.Types.Descr.«field_empty?/1», Elixir.Module.Types.Descr.«map_key_tag_to_field/1», boolAtom, isMember, leaf,
              runb]
          · refine ⟨.atom "bdd_bot", fun m hm => ?_, fun kw => by simp [kept] at kw, fun _ v => ?_,
              fun _ _ => litsLe_bot.mono (Nat.zero_le _)⟩
            · have fd := fd m (by omega)
              have runb := runb m (by omega)
              unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
              simp only [fieldsTerm, List.map, Term.list] at ok ⊢
              simp only [leaf_guard, cons_ne_top3, ite_false]
              simp [ok, fd, Elixir.Module.Types.Descr.«field_empty?/1», Elixir.Module.Types.Descr.«map_key_tag_to_field/1», boolAtom, isMember, runb]
            · rw [fx, fieldSem_mk]
              cases e : v (.atom a) with
              | none => exact Or.inl ⟨rfl, rfl⟩
              | some y =>
                refine Or.inr ⟨y, rfl, ?_⟩
                exact Classical.byContradiction fun h => (semb.mp rfl) y ((semc y).mpr h)
    · exact plain _ rfl fun k' key f e => one ⟨key, f, by
        simp only [Term.tuple.injEq] at e
        have e₁ := congrArg (fun a : Array Term => a[1]?) e
        have e₂ := congrArg (fun a : Array Term => a[2]?) e
        simp at e₁ e₂
        refine ⟨e₁, ?_⟩
        cases l with
        | nil => simp [fieldsTerm, Term.list] at e₂
        | cons x xs =>
          cases xs with
          | nil =>
            simp [fieldsTerm, Term.list] at e₂ ⊢
            obtain ⟨k₁, k₂⟩ := e₂
            exact Prod.ext k₁ k₂
          | cons y ys => simp [fieldsTerm, Term.list] at e₂⟩
  · exact plain _ rfl fun _ _ _ e => by simp at e

/-- Optimized negations of map types, with the fields of the negated literals in the class of the optimized
differences of the top type and the literals' fields. -/
theorem map_neg_valD (ef : OptBase E V den K) (inR : ∀ {a}, Ein a → Fr a) (rE : ∀ {a}, Fr a → E a) (k₀ : Int)
    {m : Nat} (hm : K + 1 ≤ m) {x : Term} (fx : MField Ein x) (S : List (Term × Term))
    (oe : OptSeen (fun S' => OptDAt (· = .atom "term") Ein Fr V den K S') S "map_difference" (MField Ein)
      (MField Ein)) :
    ∃ w, Elixir.Module.Types.Descr.«opt_map_difference/3» (D m) (.tuple #[.integer k₀, .atom "open", .nil]) x (.map S) = .ok w ∧
      (kept (.atom "map", w) = Bool.true → MField Fr w ∧ ∀ v, denMF E den w v = !denMF E den x v) ∧
      (kept (.atom "map", w) = Bool.false → ∀ v, denMF E den x v = Bool.true) ∧
      ∀ n, LitsLe n x → LitsLe (n + 1) w :=
  let ⟨w, run, rest⟩ := map_neg_valDU ef inR rE k₀ fx S oe; ⟨w, run m hm, rest⟩

end

/-! Differences guided by comparing leaves whose answers all climb levels: the comparison of two leaves of a level
answers with differences, intersections and unions one level higher. Then `bdd_difference/3` climbs at most a number
of levels that only depends on how many literals its two BDDs have (their literals are ordered along every path, so
the number of literals bounds the paths, and the results of the bare operations only have literals of their
operands), and its result has at most a number of literals that only depends on those two numbers. -/

/-- Leaf comparisons of the levels below `M` answer with leaves one level up. -/
def CmpSpecC (Val : (Term → Bool) → Prop) (ok : Nat → Term → Prop) (M : Nat) {ι : Type} (I : ι → Prop)
    (ds : ι → Dispatcher) (cmp : Term) : Prop :=
  ∀ i, i < M → ∀ a₁ a₂ type, TypeOk type → ok i a₁ → ok i a₂ →
    ∃ res, (∀ ix, I ix → (ds ix).pure cmp #[a₁, a₂, type] = .ok res) ∧ CmpOkG Val (ok (i + 1)) (ok (i + 1)) a₁ a₂ type res

/-- What `bdd_difference/3` guarantees, with a bound on the literals of its result. -/
def Diff3C (Val : (Term → Bool) → Prop) (ok : Term → Prop) (t : Nat) {ι : Type} (I : ι → Prop) (ds : ι → Dispatcher)
    (cmp a b : Term) : Prop :=
  ∃ r, (∀ ix, I ix → Elixir.Module.Types.Descr.«bdd_difference/3» (ds ix) a b cmp = .ok r) ∧ Bdd ok r ∧ LitsLe t r ∧
    ∀ ρ, Val ρ → eval ρ r = (eval ρ a && !eval ρ b)

theorem Diff3C.mono {Val : (Term → Bool) → Prop} {ok ok' : Term → Prop} {t t' : Nat} {ι : Type} {I : ι → Prop}
    {ds : ι → Dispatcher} {cmp a b : Term} (h : Diff3C Val ok t I ds cmp a b) (hok : ∀ x, ok x → ok' x) (ht : t ≤ t') :
    Diff3C Val ok' t' I ds cmp a b :=
  let ⟨r, run, w, u, s⟩ := h
  ⟨r, run, w.mono hok, u.mono ht, s⟩

theorem diff3C_plain {Val : (Term → Bool) → Prop} (resp : ∀ ρ, Val ρ → Resp ρ) {ok : Term → Prop} {ι : Type}
    {I : ι → Prop} {ds : ι → Dispatcher}
    {cmp a b : Term} {na nb : Nat} (wa : Bdd ok a) (wb : Bdd ok b) (ua : LitsLe na a) (ub : LitsLe nb b)
    (run : ∀ ix, I ix → Elixir.Module.Types.Descr.«bdd_difference/3» (ds ix) a b cmp =
      Elixir.Module.Types.Descr.«bdd_difference/2» a b) :
    Diff3C Val ok (na + nb) I ds cmp a b := by
  obtain ⟨r, hr, okr, semr⟩ := diff_ok wa wb
  exact ⟨r, fun ix hix => by rw [run ix hix, hr], okr ok wa wb, litsLe_op (fun ok => okr ok) ua ub, fun ρ v => semr ρ (resp ρ v)⟩

/-- How many literals `bdd_difference/3` of a BDD with `n` literals minus a leaf gives at most. -/
def climbT : Nat → Nat
  | 0 => 1
  | n + 1 => n + 2 + 2 * climbT n

theorem climbT_ge : ∀ n, n + 1 ≤ climbT n
  | 0 => by simp [climbT]
  | n + 1 => by have := climbT_ge n; simp only [climbT]; omega

theorem bdd_liftL {ok : Nat → Term → Prop} (mono : ∀ {i t}, ok i t → ok (i + 1) t) {i j : Nat} {b : Term}
    (le : i ≤ j) (w : Bdd (ok i) b) : Bdd (ok j) b :=
  w.mono fun _ h => okL_le (ok := ok) mono le h

section
variable {Val : (Term → Bool) → Prop} {ok : Nat → Term → Prop}
  (resp : ∀ ρ, Val ρ → Resp ρ) (mono : ∀ {i t}, ok i t → ok (i + 1) t)
include resp mono

/-- Leaves minus leaves, one level up. -/
theorem diff3C_leaves {ι : Type} {I : ι → Prop} {ds : ι → Dispatcher} {cmp : Term} {M : Nat}
    (spec : CmpSpecC Val ok M I ds cmp) {i n : Nat}
    (hi : i < M) (k₁ : Int) (x₁ y₁ : Term) (k₂ : Int) (x₂ y₂ : Term)
    (h₁ : ok i (.tuple #[.integer k₁, x₁, y₁])) (h₂ : ok i (.tuple #[.integer k₂, x₂, y₂]))
    (u₁ : LitsLe n (.tuple #[.integer k₁, x₁, y₁])) :
    Diff3C Val (ok (i + 1)) (n + 1) I ds cmp (.tuple #[.integer k₁, x₁, y₁]) (.tuple #[.integer k₂, x₂, y₂]) := by
  obtain ⟨res, run, cmpOk⟩ := spec i hi _ _ (.atom "none") (Or.inl rfl) h₁ h₂
  have w₁ : Bdd (ok (i + 1)) (.tuple #[.integer k₁, x₁, y₁]) := Bdd.leaf_iff.mpr (mono h₁)
  have w₂ : Bdd (ok (i + 1)) (.tuple #[.integer k₂, x₂, y₂]) := Bdd.leaf_iff.mpr (mono h₂)
  have p := litsLe_leaf_pos u₁
  rcases cmpOk with ⟨rfl, disj⟩ | ⟨rfl, sub⟩ | ⟨ad, at', rfl, had, -, -, sad, -, -, -⟩ | rfl
  · refine ⟨_, fun ix hix => ?_, w₁, u₁.mono (by omega), fun ρ v => ?_⟩
    · rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]; simp only [run ix hix, Lynx.Except.ok_bind]; rfl
    · have := disj ρ v
      simp only [eval_leaf] at this ⊢
      revert this; cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k₂, x₂, y₂]) <;> simp
  · refine ⟨_, fun ix hix => ?_, Bdd.bot, litsLe_bot.mono (Nat.zero_le _), fun ρ v => ?_⟩
    · rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]; simp only [run ix hix, Lynx.Except.ok_bind]; rfl
    · have := sub ρ v
      simp only [eval_leaf] at this ⊢
      revert this; cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k₂, x₂, y₂]) <;> simp
  · refine ⟨ad, fun ix hix => ?_, had.bdd, (litsLe_leafOrBot had).mono (by omega),
      fun ρ v => by simp only [eval_leaf]; exact sad ρ v⟩
    rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]; simp only [run ix hix, Lynx.Except.ok_bind]; rfl
  · refine diff3C_plain resp w₁ w₂ u₁ (litsLe_leaf k₂ x₂ y₂) fun ix hix => ?_
    rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]; simp only [run ix hix, Lynx.Except.ok_bind]

/-- BDDs with `n` literals of a level minus leaves of that level climb at most `n` levels, along the dual branches
(where the answers' unions are subtracted). -/
theorem diff3C_left {ι : Type} {I : ι → Prop} {ds : ι → Dispatcher} {cmp : Term} {M : Nat}
    (spec : CmpSpecC Val ok M I ds cmp) :
    ∀ n i, i + n ≤ M → ∀ b₁, Bdd (ok i) b₁ → LitsLe n b₁ → ∀ (k : Int) x y, ok i (.tuple #[.integer k, x, y]) →
      Diff3C Val (ok (i + n)) (climbT n) I ds cmp b₁ (.tuple #[.integer k, x, y]) := by
  intro n
  induction n with
  | zero =>
    intro i _ b₁ w₁ u₁ k x y h₂
    have w₂ : Bdd (ok i) (.tuple #[.integer k, x, y]) := Bdd.leaf_iff.mpr h₂
    rcases w₁.shape with rfl | rfl | ⟨k₁, x₁, y₁, rfl⟩ | ⟨h₁, l₁, c₁, u₁', d₁, rfl⟩
    · exact (diff3C_plain resp w₁ w₂ u₁ (litsLe_leaf k x y) (fun _ _ => d3_top_left _ _ _)).mono (fun _ h => h) (by simp [climbT])
    · exact (diff3C_plain resp w₁ w₂ u₁ (litsLe_leaf k x y) (fun _ _ => d3_bot_left _ _ _)).mono (fun _ h => h) (by simp [climbT])
    · exact absurd (litsLe_leaf_pos u₁) (by omega)
    · exact absurd (litsLe_node u₁).1 (by omega)
  | succ n ih =>
    intro i hi b₁ w₁ ub₁ k x y h₂
    have w₂ : Bdd (ok i) (.tuple #[.integer k, x, y]) := Bdd.leaf_iff.mpr h₂
    have hT := climbT_ge n
    have lup : ∀ {j : Nat} {b : Term}, j ≤ i + (n + 1) → Bdd (ok j) b → Bdd (ok (i + (n + 1))) b :=
      fun le w => bdd_liftL mono le w
    rcases w₁.shape with rfl | rfl | ⟨k₁, x₁, y₁, rfl⟩ | ⟨hh, a₁, c₁, u₁, d₁, rfl⟩
    · exact (diff3C_plain resp w₁ w₂ ub₁ (litsLe_leaf k x y) (fun _ _ => d3_top_left _ _ _)).mono
        (fun _ h => okL_le mono (by omega) h) (by simp only [climbT]; omega)
    · exact (diff3C_plain resp w₁ w₂ ub₁ (litsLe_leaf k x y) (fun _ _ => d3_bot_left _ _ _)).mono
        (fun _ h => okL_le mono (by omega) h) (by simp only [climbT]; omega)
    · exact (diff3C_leaves resp mono spec (by omega) k₁ x₁ y₁ k x y (Bdd.leaf_iff.mp w₁) h₂ ub₁).mono
        (fun _ h => okL_le mono (by omega) h) (by simp only [climbT]; omega)
    obtain ⟨isLeaf, oka, hc, hu, hd⟩ := Bdd.node_iff.mp w₁
    obtain ⟨-, uc, uu, ud⟩ := litsLe_node ub₁
    simp only [Nat.add_sub_cancel] at uc uu ud
    have wc : Bdd (ok i) c₁ := hc.mono fun t ht => ht.1
    have wu : Bdd (ok i) u₁ := hu.mono fun t ht => ht.1
    have wd : Bdd (ok i) d₁ := hd.mono fun t ht => ht.1
    obtain ⟨k₁, x₁, y₁, rfl⟩ := isLeaf
    classical
    let type : Term := .atom (if d₁ = .atom "bdd_bot" then "none" else "union")
    obtain ⟨res, run, cmpOk⟩ := spec i (by omega) _ _ type (by simp only [type]; split <;> simp [TypeOk]) oka h₂
    obtain ⟨ru, hru, okru, uru, semru⟩ := ih i (by omega) u₁ wu uu k x y h₂
    have okru' := lup (by omega) okru
    rcases cmpOk with ⟨rfl, -⟩ | ⟨rfl, sb⟩ | ⟨ad, au, rfl, had, -, hau', sad, -, sau, snone⟩ | rfl
    · obtain ⟨hn, runn⟩ := node_new (.tuple #[.integer k₁, x₁, y₁]) c₁ (.atom "bdd_bot") d₁ ⟨k₁, x₁, y₁, rfl⟩ hc
        (Bdd.bot (ok := ok i)) hd
      have wn : Bdd (ok i) (.tuple #[.integer hn, .tuple #[.integer k₁, x₁, y₁], c₁, .atom "bdd_bot", d₁]) :=
        Bdd.node_iff.mpr ⟨⟨k₁, x₁, y₁, rfl⟩, oka, hc, Bdd.bot, hd⟩
      have un := litsLe_node_bot (h' := hn) ub₁
      obtain ⟨r₂, hr₂, okr₂, semr₂⟩ := diff_ok wn w₂
      have ur₂ := litsLe_op (fun ok => okr₂ ok) un (litsLe_leaf k x y)
      obtain ⟨r, hr, okr, semr⟩ := union_ok okru (okr₂ _ wn w₂)
      refine ⟨r, fun ix hix => ?_, okr _ okru' (lup (by omega) (okr₂ _ wn w₂)),
        (litsLe_op (fun ok => okr ok) uru ur₂).mono (by simp only [climbT]; omega), fun ρ v => ?_⟩
      · have run := run ix hix
        have hru := hru ix hix
        rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
        simp only [eq_bot_atom]
        by_cases e : d₁ = .atom "bdd_bot"
        · simp only [ite_eq_left e, type] at run ⊢; simp [run, hru, runn, hr₂, hr]
        · simp only [ite_eq_right e, type] at run ⊢; simp [run, hru, runn, hr₂, hr]
      · rw [semr ρ (resp ρ v), semru ρ v, semr₂ ρ (resp ρ v)]
        simp only [eval]
        cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k, x, y]) <;> cases eval ρ c₁ <;>
          cases eval ρ u₁ <;> cases eval ρ d₁ <;> rfl
    · obtain ⟨rd, hrd, okrd, urd, semrd⟩ := ih i (by omega) d₁ wd ud k x y h₂
      obtain ⟨r, hr, okr, semr⟩ := union_ok okru okrd
      refine ⟨r, fun ix hix => ?_, okr _ okru' (lup (by omega) okrd),
        (litsLe_op (fun ok => okr ok) uru urd).mono (by simp only [climbT]; omega), fun ρ v => ?_⟩
      · have run := run ix hix
        have hru := hru ix hix
        have hrd := hrd ix hix
        rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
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
    · have wc' : Bdd (ok (i + 1)) c₁ := bdd_liftL mono (by omega) wc
      obtain ⟨ri, hri, okri, semri⟩ := inter_ok had.bdd wc'
      have uri := litsLe_op (fun ok => okri ok) (litsLe_leafOrBot had) (uc.mono (Nat.le_succ n))
      obtain ⟨r₁, hr₁, okr₁, semr₁⟩ := union_ok (okri _ had.bdd wc') okru
      have ur₁ := litsLe_op (fun ok => okr₁ ok) uri uru
      have ok₁ := okr₁ _ (lup (by omega) (okri _ had.bdd wc')) okru'
      obtain ⟨rd, hrd, okrd, urd, semrd⟩ : Diff3C Val (ok (i + (n + 1))) (climbT n) I ds cmp d₁ au := by
        by_cases e : d₁ = .atom "bdd_bot"
        · subst e
          have := snone (by simp [type])
          subst this
          exact (diff3C_plain resp Bdd.bot Bdd.bot litsLe_bot (litsLe_bot) (fun _ _ => d3_bot_left _ _ _)).mono
            (fun _ h => h) (Nat.zero_le _)
        · rcases hau' (by simp [type, e]) with rfl | ⟨k', x', y', rfl, okau⟩
          · exact (diff3C_plain resp (lup (by omega) wd) Bdd.bot ud litsLe_bot (fun _ _ => d3_atom_right _ wd _ _)).mono
              (fun _ h => h) (by omega)
          · exact (ih (i + 1) (by omega) d₁ (bdd_liftL mono (by omega) wd) ud k' x' y' okau).mono
              (fun _ h => okL_le mono (by omega) h) (by omega)
      obtain ⟨r, hr, okr, semr⟩ := union_ok ok₁ okrd
      refine ⟨r, fun ix hix => ?_, okr _ ok₁ okrd, (litsLe_op (fun ok => okr ok) ur₁ urd).mono (by simp only [climbT]; omega),
        fun ρ v => ?_⟩
      · have run := run ix hix
        have hru := hru ix hix
        have hrd := hrd ix hix
        rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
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
    · refine (diff3C_plain resp w₁ w₂ ub₁ (litsLe_leaf k x y) fun ix hix => ?_).mono (fun _ h => okL_le mono (by omega) h)
        (by simp only [climbT]; omega)
      have run := run ix hix
      rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
      simp only [eq_bot_atom]
      by_cases e : d₁ = .atom "bdd_bot"
      · simp only [ite_eq_left e, type] at run ⊢; simp [run]
      · simp only [ite_eq_right e, type] at run ⊢; simp [run]

end

/-- `bdd_difference/3` subtracts BDDs exactly, climbing at most a number of levels that only depends on how many
literals its BDDs have, into a BDD with at most a number of literals that only depends on them too, for the valuations
its leaf comparisons are right about. -/
theorem diff3C_ok : ∀ m n, ∃ c t, ∀ {Val : (Term → Bool) → Prop} {ok : Nat → Term → Prop},
    (∀ ρ, Val ρ → Resp ρ) → (∀ {i t}, ok i t → ok (i + 1) t) → ∀ {ι : Type} (I : ι → Prop) (ds : ι → Dispatcher)
    (cmp : Term) (M : Nat), CmpSpecC Val ok M I ds cmp →
    ∀ i, i + c ≤ M → ∀ b₂, Bdd (ok i) b₂ → LitsLe m b₂ → ∀ b₁, Bdd (ok i) b₁ → LitsLe n b₁ →
      Diff3C Val (ok (i + c)) t I ds cmp b₁ b₂ := by
  intro m
  induction m with
  | zero =>
    intro n
    refine ⟨0, n, fun {Val ok} resp mono {ι} I ds cmp M _ i _ b₂ w₂ u₂ b₁ w₁ u₁ => ?_⟩
    rcases w₂.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h, l, c, u, d', rfl⟩
    · exact (diff3C_plain resp w₁ w₂ u₁ u₂ (fun _ _ => d3_atom_right _ w₁ _ _)).mono (fun _ h => h) (by omega)
    · exact (diff3C_plain resp w₁ w₂ u₁ u₂ (fun _ _ => d3_atom_right _ w₁ _ _)).mono (fun _ h => h) (by omega)
    · exact absurd (litsLe_leaf_pos u₂) (by omega)
    · exact absurd (litsLe_node u₂).1 (by omega)
  | succ m ih =>
    intro n
    obtain ⟨c₁, t₁, h₁⟩ := ih 1
    obtain ⟨c₂, t₂, h₂⟩ := ih t₁
    refine ⟨n + 1 + c₁ + c₂, climbT n + (n + (m + 1)) + 2 * t₂,
      fun {Val ok} resp mono {ι} I ds cmp M spec i hi b₂ w₂ u₂ b₁ w₁ u₁ => ?_⟩
    have lup : ∀ {j : Nat} {b : Term}, j ≤ i + (n + 1 + c₁ + c₂) → Bdd (ok j) b →
        Bdd (ok (i + (n + 1 + c₁ + c₂))) b := fun le w => bdd_liftL mono le w
    have plain : (∀ ix, I ix → Elixir.Module.Types.Descr.«bdd_difference/3» (ds ix) b₁ b₂ cmp =
        Elixir.Module.Types.Descr.«bdd_difference/2» b₁ b₂) →
        Diff3C Val (ok (i + (n + 1 + c₁ + c₂))) (climbT n + (n + (m + 1)) + 2 * t₂) I ds cmp b₁ b₂ :=
      fun run => (diff3C_plain resp w₁ w₂ u₁ u₂ run).mono (fun _ h => okL_le mono (by omega) h) (by omega)
    rcases w₂.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨hh, a₂, c₂', u₂', d₂, rfl⟩
    · exact plain (fun _ _ => d3_atom_right _ w₁ _ _)
    · exact plain (fun _ _ => d3_atom_right _ w₁ _ _)
    · exact (diff3C_left resp mono spec n i (by omega) b₁ w₁ u₁ k x y (Bdd.leaf_iff.mp w₂)).mono
        (fun _ h => okL_le mono (by omega) h) (by omega)
    obtain ⟨isLeaf, oka, hc, hu, hd⟩ := Bdd.node_iff.mp w₂
    obtain ⟨-, uc, uu, ud⟩ := litsLe_node u₂
    simp only [Nat.add_sub_cancel] at uc uu ud
    have wc : ∀ {j}, i ≤ j → Bdd (ok j) c₂' := fun le => bdd_liftL mono le (hc.mono fun t ht => ht.1)
    have wu : ∀ {j}, i ≤ j → Bdd (ok j) u₂' := fun le => bdd_liftL mono le (hu.mono fun t ht => ht.1)
    have wd : ∀ {j}, i ≤ j → Bdd (ok j) d₂ := fun le => bdd_liftL mono le (hd.mono fun t ht => ht.1)
    obtain ⟨k₂, x₂, y₂, rfl⟩ := isLeaf
    rcases w₁.shape with rfl | rfl | ⟨k₁, x₁, y₁, rfl⟩ | ⟨h₁, l₁, c₁', u₁', d₁', rfl⟩
    · exact plain (fun _ _ => d3_top_left _ _ _)
    · exact plain (fun _ _ => d3_bot_left _ _ _)
    rotate_left
    · exact plain (fun _ _ => by rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def])
    have ha₁ : ok i (.tuple #[.integer k₁, x₁, y₁]) := Bdd.leaf_iff.mp w₁
    classical
    let type : Term := .atom (if c₂' = .atom "bdd_top" then "none" else "intersection")
    obtain ⟨res, run, cmpOk⟩ := spec i (by omega) _ _ type (by simp only [type]; split <;> simp [TypeOk]) ha₁ oka
    rcases cmpOk with ⟨rfl, dj⟩ | ⟨rfl, sb⟩ | ⟨ad, ai, rfl, had, hai, -, sad, sai, -, snone⟩ | rfl
    · obtain ⟨r₁, hr₁, okr₁, ur₁, semr₁⟩ := h₁ resp mono I ds cmp M spec i (by omega) d₂ (wd (Nat.le_refl _)) ud _ w₁
        (litsLe_leaf k₁ x₁ y₁)
      obtain ⟨r, hr, okr, ur, semr⟩ := h₂ resp mono I ds cmp M spec (i + c₁) (by omega) u₂' (wu (by omega)) uu _ okr₁ ur₁
      refine ⟨r, fun ix hix => ?_, lup (by omega) okr, ur.mono (by omega), fun ρ v => ?_⟩
      · have run := run ix hix
        have hr₁ := hr₁ ix hix
        have hr := hr ix hix
        rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
        simp only [eq_top_atom]
        by_cases e : c₂' = .atom "bdd_top"
        · simp only [ite_eq_left e, type] at run ⊢; simp [run, hr₁, hr]
        · simp only [ite_eq_right e, type] at run ⊢; simp [run, hr₁, hr]
      · rw [semr ρ v, semr₁ ρ v]
        have := dj ρ v
        simp only [eval_node, eval_leaf] at this ⊢
        revert this
        cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k₂, x₂, y₂]) <;> cases eval ρ c₂' <;>
          cases eval ρ u₂' <;> cases eval ρ d₂ <;> simp
    · obtain ⟨r₁, hr₁, okr₁, ur₁, semr₁⟩ := h₁ resp mono I ds cmp M spec i (by omega) c₂' (wc (Nat.le_refl _)) uc _ w₁
        (litsLe_leaf k₁ x₁ y₁)
      obtain ⟨r, hr, okr, ur, semr⟩ := h₂ resp mono I ds cmp M spec (i + c₁) (by omega) u₂' (wu (by omega)) uu _ okr₁ ur₁
      refine ⟨r, fun ix hix => ?_, lup (by omega) okr, ur.mono (by omega), fun ρ v => ?_⟩
      · have run := run ix hix
        have hr₁ := hr₁ ix hix
        have hr := hr ix hix
        rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
        simp only [eq_top_atom]
        by_cases e : c₂' = .atom "bdd_top"
        · simp only [ite_eq_left e, type] at run ⊢; simp [run, hr₁, hr]
        · simp only [ite_eq_right e, type] at run ⊢; simp [run, hr₁, hr]
      · rw [semr ρ v, semr₁ ρ v]
        have := sb ρ v
        simp only [eval_node, eval_leaf] at this ⊢
        revert this
        cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k₂, x₂, y₂]) <;> cases eval ρ c₂' <;>
          cases eval ρ u₂' <;> cases eval ρ d₂ <;> simp
    · have hai' := hai (by simp only [type]; split <;> simp)
      obtain ⟨r₁, hr₁, okr₁, ur₁, semr₁⟩ := h₁ resp mono I ds cmp M spec (i + 1) (by omega) d₂ (wd (by omega)) ud _ had.bdd
        (litsLe_leafOrBot had)
      obtain ⟨r₂, hr₂, okr₂, ur₂, semr₂⟩ := h₂ resp mono I ds cmp M spec (i + 1 + c₁) (by omega) u₂' (wu (by omega)) uu _ okr₁ ur₁
      obtain ⟨r₃, hr₃, okr₃, ur₃, semr₃⟩ := h₁ resp mono I ds cmp M spec (i + 1) (by omega) c₂' (wc (by omega)) uc _ hai'.bdd
        (litsLe_leafOrBot hai')
      obtain ⟨r₄, hr₄, okr₄, ur₄, semr₄⟩ := h₂ resp mono I ds cmp M spec (i + 1 + c₁) (by omega) u₂' (wu (by omega)) uu _ okr₃ ur₃
      have o₂ := lup (by omega) okr₂
      have o₄ := lup (by omega) okr₄
      obtain ⟨r, hr, okr, semr⟩ := union_ok o₂ o₄
      refine ⟨r, fun ix hix => ?_, okr _ o₂ o₄, (litsLe_op (fun ok => okr ok) ur₂ ur₄).mono (by omega), fun ρ v => ?_⟩
      · have run := run ix hix
        have hr₁ := hr₁ ix hix
        have hr₂ := hr₂ ix hix
        have hr₃ := hr₃ ix hix
        have hr₄ := hr₄ ix hix
        rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
        simp only [eq_top_atom]
        by_cases e : c₂' = .atom "bdd_top"
        · simp only [ite_eq_left e, type] at run ⊢; simp [run, hr₁, hr₂, hr₃, hr₄, hr]
        · simp only [ite_eq_right e, type] at run ⊢; simp [run, hr₁, hr₂, hr₃, hr₄, hr]
      · rw [semr ρ (resp ρ v), semr₂ ρ v, semr₁ ρ v, semr₄ ρ v, semr₃ ρ v, sad ρ v]
        simp only [eval_node, eval_leaf]
        by_cases e : c₂' = .atom "bdd_top"
        · have := snone (by simp [type, e])
          subst this e
          simp only [eval]
          cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k₂, x₂, y₂]) <;>
            cases eval ρ u₂' <;> cases eval ρ d₂ <;> rfl
        · rw [sai (by simp [type, e]) ρ v]
          cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k₂, x₂, y₂]) <;> cases eval ρ c₂' <;>
            cases eval ρ u₂' <;> cases eval ρ d₂ <;> rfl
    · refine plain fun ix hix => ?_
      have run := run ix hix
      rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
      simp only [eq_top_atom]
      by_cases e : c₂' = .atom "bdd_top"
      · simp only [ite_eq_left e, type] at run ⊢; simp [run]
      · simp only [ite_eq_right e, type] at run ⊢; simp [run]

/-- The leaf comparisons of the optimized differences of map types whose literals hold elements of the levels of a
family of classes, whose optimized differences, intersections and unions all climb one level, at the seen sets of the
walks. -/
def LevelOpsC (F : Nat → Term → Prop) (V : Type) (den : Term → V → Prop) (K M : Nat) (S : List (Term × Term)) : Prop :=
  ∀ i, i < M → OptDAt (F i) (F i) (F (i + 1)) V den K S ∧ OptIAt (F i) (F i) (F (i + 1)) V den K S ∧
    OptUAt (F i) (F i) (F (i + 1)) V den K S

theorem LevelOpsC.mono {F : Nat → Term → Prop} {V : Type} {den : Term → V → Prop} {K M M' : Nat}
    {S : List (Term × Term)} (h : LevelOpsC F V den K M S) (le : M' ≤ M) : LevelOpsC F V den K M' S :=
  fun i hi => h i (by omega)

/-- Optimized differences of map types whose literals hold elements of the bottom level of a family of classes, whose
optimized differences, intersections and unions all climb one level: for map types with at most `mx` and `my`
literals, the literals of the difference hold elements of a level `c` and the difference has at most `t` literals, with
`c` and `t` only depending on `mx` and `my`, given the operations of the elements of the levels below `c` at the seen
sets of the walk. -/
theorem opt_map_diff_valC : ∀ mx my : Nat, ∃ c t, ∀ {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}
    (ef : OptBase E V den K) {F : Nat → Term → Prop} (inc : ∀ {i a}, F i a → E a)
    (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
    {x y : Term} (fx : MField (F 0) x) (fy : MField (F 0) y)
    (lx : LitsLe mx x) (ly : LitsLe my y) (S : List (Term × Term))
    (oe : OptSeen (LevelOpsC F V den K c) S "map_difference" (MField (F 0)) (MField (F 0))),
    ∃ w, (∀ n, K ≤ n → Elixir.Module.Types.Descr.«opt_map_difference/3» (D (n + 1)) x y (.map S) = .ok w) ∧
      LitsLe t w ∧
      (kept (.atom "map", w) = Bool.true →
        MField (F c) w ∧ ∀ v, denMF E den w v = (denMF E den x v && !denMF E den y v)) ∧
      (kept (.atom "map", w) = Bool.false → ∀ v, (denMF E den x v && !denMF E den y v) = Bool.false) := by
  intro mx my
  obtain ⟨c₀, t₀, climb⟩ := diff3C_ok my mx
  refine ⟨c₀ + 1, t₀ + (mx + my + 1), fun {E V den K} ef {F} inc mono fT fN {x y} fx fy lx ly S oe => ?_⟩
  have lift : ∀ {i j a}, i ≤ j → F i a → F j a := fun le h => okL_le (ok := F) mono le h
  rcases fy with ⟨k, rfl⟩ | wy
  · exact ⟨.atom "bdd_bot", fun n _ => by unfold Elixir.Module.Types.Descr.«opt_map_difference/3»; rfl,
      litsLe_bot.mono (Nat.zero_le _), fun kw => by simp [kept] at kw, fun _ v => by rw [denMF_top]; simp⟩
  rcases fx with ⟨k₀, rfl⟩ | wx
  · obtain ⟨w, run, k, d, lw⟩ := map_neg_valDU ef (Ein := F 0) (Fr := F (c₀ + 1)) (fun h => lift (Nat.zero_le _) h) inc
      k₀ (Or.inr wy) S
      (fun a b S' pa pb run => ((oe a b S' pa pb run) 0 (by omega)).1.restrict (fun h => h ▸ fT 0) id
        (fun h => lift (by omega) h) (Nat.le_refl _))
    exact ⟨w, fun n hn => run (n + 1) (by omega), (lw my ly).mono (by omega), fun kw => ⟨(k kw).1, fun v => by rw [(k kw).2 v, denMF_top]; simp⟩,
      fun kw v => by rw [d kw v]; simp⟩
  have wxV : Bdd (MLit E) x := wx.mono fun _ => MLit.mono fun _ => inc
  have wyV : Bdd (MLit E) y := wy.mono fun _ => MLit.mono fun _ => inc
  have wxM : Bdd (MLit (F (c₀ + 1))) x := wx.mono fun _ => MLit.mono fun _ h => lift (Nat.zero_le _) h
  have wyM : Bdd (MLit (F (c₀ + 1))) y := wy.mono fun _ => MLit.mono fun _ h => lift (Nat.zero_le _) h
  have nx := not_top_of_ok wxV mlit_not
  have ny := not_top_of_ok wyV mlit_not
  by_cases same : ∃ a b c, x = .tuple #[a, b, c] ∧ compareExact (fuel y x) y x = .eq
  · obtain ⟨a, b, c, rfl, e⟩ := same
    exact ⟨.atom "bdd_bot", fun n _ => opt_map_diff_same ny e, litsLe_bot.mono (Nat.zero_le _), fun kw => by simp [kept] at kw, fun _ v => by
      rw [denMF_exact (Or.inr wxV) (Or.inr wyV) e, Bool.and_not_self]⟩
  have ne : ∀ a b c, x = .tuple #[a, b, c] → compareExact (fuel y x) y x ≠ .eq := fun a b c ex e => same ⟨a, b, c, ex, e⟩
  rcases opt_bdd_seen_map S (.atom "map_difference") x y with seen | ⟨S', ok⟩
  · obtain ⟨w, run, fw, sem⟩ := map_diff_val (den := den) (Or.inr wxV) (Or.inr wyV)
    obtain ⟨w', run', fw', -⟩ := map_diff_val (den := den) (Or.inr wxM) (Or.inr wyM)
    have ew : w' = w := by rw [run] at run'; cases run'; rfl
    rw [ew] at fw'
    obtain ⟨w₂, run₂, keep₂, -⟩ := diff_ok wxV wyV
    have ew₂ : w₂ = w := by rw [map_difference_bdd nx ny, run₂] at run; cases run; rfl
    rw [ew₂] at keep₂
    refine ⟨w, fun n _ => by rw [opt_map_seen nx ny ne seen, run], (litsLe_op (fun ok => keep₂ ok) lx ly).mono (by omega),
      fun _ => ⟨fw', sem⟩, fun kw v => ?_⟩
    rw [← sem v]
    rcases fw with ⟨k', rfl⟩ | ww
    · simp [kept] at kw
    · rw [denMF_bdd ww]; exact drop_bdd ww kw _
  · have ops := oe _ _ S' (Or.inr wx) (Or.inr wy) ok
    obtain ⟨r, hr, okr, ur, semr⟩ := climb (Val := ValM E den) (ok := fun i t => MLit (F i) t) valM_respM
      (fun h => MLit.mono (fun _ h => mono h) h) (fun n => K ≤ n) (fun n => D (n + 1))
      (.function false "Elixir.Module.Types.Descr" "-opt_map_difference/3-fun-0-" 3 #[.map S']) c₀
      (fun i hi a₁ a₂ type ht h₁ h₂ => by
        obtain ⟨od, oi, ou⟩ := ops i (by omega)
        obtain ⟨res, run, cmp⟩ := map_leaf_cmpGU ef (Fin := F i) (Fd := F (i + 1)) (Fu := F (i + 1)) (fun h => mono h)
          (fun h => mono h) (fun h => inc h) (fun h => inc h) (fT i) (fN i) a₁ a₂ type S' od oi ou ht h₁ h₂
        refine ⟨res, fun n hn => ?_, cmp⟩
        rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_map_difference/3-fun-0-/3».pure]
        simpa [Elixir.Module.Types.Descr.«-opt_map_difference/3-fun-0-/4»] using run n hn)
      0 (by omega) y wy ly x wx lx
    have okrE : Bdd (MLit E) r := okr.mono fun _ => MLit.mono fun _ => inc
    have okrM : Bdd (MLit (F (c₀ + 1))) r := okr.mono fun _ => MLit.mono fun _ h => lift (by omega) h
    have sem : ∀ v, denMF E den r v = (denMF E den x v && !denMF E den y v) := fun v => by
      rw [denMF_bdd okrE, denMF_bdd wxV, denMF_bdd wyV, semr _ ⟨v, rfl⟩]
    refine ⟨r, fun n hn => by rw [opt_map_ok nx ny ne ok, hr n hn], ur.mono (by omega), fun _ => ⟨Or.inr okrM, sem⟩, fun kw v => ?_⟩
    rw [← sem v, denMF_bdd okrE]; exact drop_bdd okrE kw _


/-! Optimized differences of nested types whose map fields have literals, one depth more, given leveled operations of
their literal elements: the map fields subtract by `opt_map_diff_valC`, the other fields as without map literals. -/

/-- How many levels the optimized difference of map types with at most `mx` and `my` literals climbs. -/
noncomputable def mapClimb (mx my : Nat) : Nat := (opt_map_diff_valC mx my).choose

/-- How many literals the optimized difference of map types with at most `mx` and `my` literals has at most. -/
noncomputable def mapLitsB (mx my : Nat) : Nat := (opt_map_diff_valC mx my).choose_spec.choose

theorem opt_map_diff_climbU (mx my : Nat) {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}
    (ef : OptBase E V den K) {F : Nat → Term → Prop} (inc : ∀ {i a}, F i a → E a)
    (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
    {x y : Term} (fx : MField (F 0) x) (fy : MField (F 0) y)
    (lx : LitsLe mx x) (ly : LitsLe my y) (S : List (Term × Term))
    (oe : OptSeen (LevelOpsC F V den K (mapClimb mx my)) S "map_difference" (MField (F 0)) (MField (F 0))) :
    ∃ w, (∀ n, K ≤ n → Elixir.Module.Types.Descr.«opt_map_difference/3» (D (n + 1)) x y (.map S) = .ok w) ∧
      LitsLe (mapLitsB mx my) w ∧
      (kept (.atom "map", w) = Bool.true →
        MField (F (mapClimb mx my)) w ∧ ∀ v, denMF E den w v = (denMF E den x v && !denMF E den y v)) ∧
      (kept (.atom "map", w) = Bool.false → ∀ v, (denMF E den x v && !denMF E den y v) = Bool.false) :=
  (opt_map_diff_valC mx my).choose_spec.choose_spec ef inc mono fT fN fx fy lx ly S oe

theorem opt_map_diff_climb (mx my : Nat) {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}
    (ef : OptBase E V den K) {F : Nat → Term → Prop} (inc : ∀ {i a}, F i a → E a)
    (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
    {n : Nat} (hn : K ≤ n) {x y : Term} (fx : MField (F 0) x) (fy : MField (F 0) y)
    (lx : LitsLe mx x) (ly : LitsLe my y) (S : List (Term × Term))
    (oe : OptSeen (LevelOpsC F V den K (mapClimb mx my)) S "map_difference" (MField (F 0)) (MField (F 0))) :
    ∃ w, Elixir.Module.Types.Descr.«opt_map_difference/3» (D (n + 1)) x y (.map S) = .ok w ∧
      LitsLe (mapLitsB mx my) w ∧
      (kept (.atom "map", w) = Bool.true →
        MField (F (mapClimb mx my)) w ∧ ∀ v, denMF E den w v = (denMF E den x v && !denMF E den y v)) ∧
      (kept (.atom "map", w) = Bool.false → ∀ v, (denMF E den x v && !denMF E den y v) = Bool.false) :=
  let ⟨w, run, rest⟩ := opt_map_diff_climbU mx my ef inc mono fT fN fx fy lx ly S oe; ⟨w, run n hn, rest⟩

/-- Every literal of a BDD is a leaf. -/
theorem bdd_leafShape {ok : Term → Prop} {b : Term} (wb : Bdd ok b) :
    Bdd (fun t => ∃ (k : Int) (x y : Term), t = .tuple #[.integer k, x, y]) b := by
  refine Bdd.induction (P := fun _ b => Bdd (fun t => ∃ (k : Int) (x y : Term), t = .tuple #[.integer k, x, y]) b)
    ?_ ?_ ?_ ?_ ok b wb
  · intro _; exact Bdd.top
  · intro _; exact Bdd.bot
  · intro _ k x y _; exact Bdd.leaf_iff.mpr ⟨k, x, y, rfl⟩
  · intro _ h lit c u d leaf _ hc hu hd ic iu id
    exact Bdd.node_iff.mpr ⟨leaf, leaf, (Bdd.and ic hc).mono fun t ht => ⟨ht.1, ht.2.2⟩,
      (Bdd.and iu hu).mono fun t ht => ⟨ht.1, ht.2.2⟩, (Bdd.and id hd).mono fun t ht => ⟨ht.1, ht.2.2⟩⟩

/-- BDDs under the deep invariant with literals in `L` have at most as many literals as `L`. -/
theorem hashD_litsLe {N : Nat} {L : List Term} {ok : Term → Prop} {b : Term} (wb : Bdd ok b)
    (hb : HashD N (· ∈ L) b) : LitsLe L.length b :=
  ⟨L, Nat.le_refl _, (bdd_hashD (bdd_leafShape wb) hb).mono fun t ht => lit_mem ht.1 ht.2⟩

/-- Map fields under the deep invariant with literals in `L`. -/
theorem hashD_mfield_lits {N : Nat} {L : List Term} {E : Term → Prop} {x : Term} (fx : MField E x)
    (hx : HashD N (· ∈ L) x) : LitsLe (L.length + 1) x := by
  rcases fx with ⟨k, rfl⟩ | wx
  · exact (litsLe_leaf _ _ _).mono (by omega)
  · exact (hashD_litsLe wx hx).mono (by omega)

/-- Map fields of a class whose BDDs have at most `n` literals. -/
abbrev MFL (Ein : Term → Prop) (n : Nat) (x : Term) : Prop := MField Ein x ∧ LitsLe n x

/-- Fields whose literals hold elements of `Ein`, with map fields of at most `n` literals. -/
abbrev XFL (Fn Ein : Term → Prop) (n : Nat) : String → Term → Prop := FieldC Fn (TField Ein) (LF Ein) (MFL Ein n)

theorem xfl_up {Fn : Term → Prop} {Ein Ty : Term → Prop} (inty : ∀ {a}, Ein a → Ty a) {n : Nat} {name : String} {x : Term}
    (h : XFL Fn Ein n name x) : FieldC Fn (TField Ty) (LF Ty) (MField Ty) name x :=
  h.monoF id (OField.mono fun _ h => TLit.mono (fun _ h => inty h) h)
    (fun h => h.mono fun _ h => LLit.mono (fun _ h => inty h) h)
    (fun h => OField.mono (fun _ h => MLit.mono (fun _ h => inty h) h) h.1)

theorem xfl_xf {Fn : Term → Prop} {Ein : Term → Prop} {n : Nat} {name : String} {x : Term} (h : XFL Fn Ein n name x) : XF Fn Ein name x :=
  h.monoF id id id (fun h => h.1)

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty Ein : Term → Prop} {exp : Term → Term} {K Ke : Nat}
  (gc : GClass Fn Nd Ty exp K) (ef : OptBase Ty GW (gdw Ty Nd exp) Ke) (hKe : K + 3 ≤ Ke)
  (inty : ∀ {a}, Ein a → Ty a) {F : Nat → Term → Prop} (incF : ∀ {i a}, F i a → Ty a)
  (monoF : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (inF : ∀ {a}, Ein a → F 0 a)
include gc ef hKe inty incF monoF fT fN inF

/-- Optimized differences of fields whose map fields have at most `mx` literals, given the optimized operations of
their literal elements at every seen set, and those of the levels the map differences climb. -/
theorem xfl_opt_diffU {mx : Nat} (oa : ∀ S, OptAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S)
    (ops : ∀ S, LevelOpsC F GW (gdw Ty Nd exp) Ke (mapClimb mx mx) S) {name : String} {x y : Term}
    (fx : XFL Fn Ein mx name x) (fy : XFL Fn Ein mx name y) (S : List (Term × Term)) :
    ∃ w, (∀ m, Ke + 3 ≤ m → Elixir.Module.Types.Descr.«opt_difference/4» (D m) (.atom name) x y (.map S) = .ok w) ∧
      (kept (.atom name, w) = Bool.true → FieldC Fn (TField Ty) (LF Ty) (MField Ty) name w ∧
        (name = "map" → LitsLe (mapLitsB mx mx) w)) ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (keptO name w) p = (dn name (some x) p && !dn name (some y) p) := by
  have hK := gc.hK
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨w, run, k, sem⟩ := fieldC_diff (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega)
      (xfl_up inty fx) (xfl_up inty fy)
    exact ⟨w, fun m _ => by rw [opt_diff4_eq _ (Or.inl rfl), ← run]; rfl, fun kw => ⟨(k kw).1, fun h => absurd h (by decide)⟩,
      sem⟩
  · obtain ⟨w, run, k, sem⟩ := fieldC_diff (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega)
      (xfl_up inty fx) (xfl_up inty fy)
    exact ⟨w, fun m _ => by rw [opt_diff4_eq _ (Or.inr (Or.inl rfl)), ← run]; rfl,
      fun kw => ⟨(k kw).1, fun h => absurd h (by decide)⟩, sem⟩
  · obtain ⟨w, run, k, sem⟩ := fieldC_diff (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega)
      (xfl_up inty fx) (xfl_up inty fy)
    exact ⟨w, fun m hm => by
        rw [opt_diff4_eq _ (Or.inr (Or.inr rfl)), ← run]
        obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
        exact fun_diff_congr n (Ke + 1) (gc.fn.ops.funF (fieldC_fun (xfl_up inty fx)))
          (gc.fn.ops.funF (fieldC_fun (xfl_up inty fy))),
      fun kw => ⟨(k kw).1, fun h => absurd h (by decide)⟩, sem⟩
  · have wx := fieldC_list (xfl_up inty fx)
    have wy := fieldC_list (xfl_up inty fy)
    obtain ⟨w, run, fw, sem⟩ := nl_opt_diffU ef inty (P := LLit Ein) id
      (fieldC_list fx) (fieldC_list fy) S (fun _ _ S' _ _ _ => oa S')
    refine ⟨w, fun m hm => run m (by omega), fun _ => ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩))), fun h => absurd h (by decide)⟩,
      fun p ok => ?_⟩
    obtain ⟨v, lv, hv⟩ := ok.2.2.1 rfl
    cases k : kept (.atom "list", w)
    · rw [keptO_false k, dn_none, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv, ← sem v lv,
        dropped_bdd (by rw [kept_name]; exact k) (lf_nz fw), nl_dL_bot]
    · rw [keptO_true k, dn_listL (tyBase gc) fw hv, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv,
        sem v lv]
  · have tx := fieldC_tuple (xfl_up inty fx)
    have ty := fieldC_tuple (xfl_up inty fy)
    obtain ⟨w, run, fw, sem⟩ := opt_tuple_diff_valU ef tx ty
    refine ⟨w, fun m hm => by
        obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        simpa [Elixir.Module.Types.Descr.«opt_difference/4»] using run n (by omega),
      fun _ => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩)))), fun h => absurd h (by decide)⟩,
      fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.1 rfl
    cases k : kept (.atom "tuple", w)
    · rw [keptO_false k, dn_none, dn_tupleT hv, dn_tupleT hv, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (tfield_nz fw), denTF_bot]
    · rw [keptO_true k, dn_tupleT hv, dn_tupleT hv, dn_tupleT hv, sem]
  · have mx' := fieldC_map fx
    have my' := fieldC_map fy
    have up : ∀ {z}, MField Ein z → MField (F 0) z := fun h => OField.mono (fun _ h => MLit.mono (fun _ h => inF h) h) h
    obtain ⟨w, run, lw, k, d⟩ := opt_map_diff_climbU mx mx ef incF monoF fT fN (up mx'.1)
      (up my'.1) mx'.2 my'.2 S (fun _ _ S' _ _ _ => ops S')
    have down : ∀ {z}, MField (F (mapClimb mx mx)) z → MField Ty z :=
      fun h => OField.mono (fun _ h => MLit.mono (fun _ h => incF h) h) h
    refine ⟨w, fun m hm => by
        obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        simpa [Elixir.Module.Types.Descr.«opt_difference/4»] using run n (by omega),
      fun kw => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, down (k kw).1⟩)))), fun _ => lw⟩, fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.2.1 rfl
    cases kw : kept (.atom "map", w)
    · rw [keptO_false kw, dn_none, dn_mapW hv, dn_mapW hv, d kw v]
    · rw [keptO_true kw, dn_mapW hv, dn_mapW hv, dn_mapW hv, (k kw).2]

/-- Optimized differences of fields whose map fields have at most `mx` literals, given the optimized operations of
their literal elements at every seen set, and those of the levels the map differences climb. -/
theorem xfl_opt_diff {mx : Nat} (oa : ∀ S, OptAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S)
    (ops : ∀ S, LevelOpsC F GW (gdw Ty Nd exp) Ke (mapClimb mx mx) S) {name : String} {x y : Term}
    (fx : XFL Fn Ein mx name x) (fy : XFL Fn Ein mx name y) (S : List (Term × Term)) {m : Nat} (hm : Ke + 3 ≤ m) :
    ∃ w, Elixir.Module.Types.Descr.«opt_difference/4» (D m) (.atom name) x y (.map S) = .ok w ∧
      (kept (.atom name, w) = Bool.true → FieldC Fn (TField Ty) (LF Ty) (MField Ty) name w ∧
        (name = "map" → LitsLe (mapLitsB mx mx) w)) ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (keptO name w) p = (dn name (some x) p && !dn name (some y) p) :=
  let ⟨w, run, rest⟩ := xfl_opt_diffU gc ef hKe inty incF monoF fT fN inF oa ops fx fy S; ⟨w, run m hm, rest⟩

end


/-- Types whose literals hold elements of `Ein` and whose map fields have at most `mx` literals. -/
def XCL (Fn : Term → Prop) (Nd : List Term) (Ein : Term → Prop) (mx : Nat) (x : Term) : Prop :=
  XC Fn Nd Ein x ∧ ∀ M, x = .map M → ∀ z, mapLookup M (.atom "map") = some z → LitsLe mx z

/-- Results whose map fields have at most `t` literals. -/
def MapLits (t : Nat) (c : Term) : Prop := ∀ M, c = .map M → ∀ z, mapLookup M (.atom "map") = some z → LitsLe t z

theorem MapLits.mono {t t' : Nat} {c : Term} (h : MapLits t c) (le : t ≤ t') : MapLits t' c :=
  fun M e z hz => (h M e z hz).mono le

section
variable {Fn : Term → Prop} {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X)
  {Ein : Term → Prop} (e0in : ∀ {a}, E0 Nd L N a → Ein a)
  {Ty : Term → Prop} {K : Nat} (gc : GClass Fn Nd Ty exp K)
include g no mfx e0in gc

/-- Types whose map fields have at most `mx` literals, for `mx` above the literals of the group, unfold to maps whose
map fields have at most `mx` literals. -/
theorem xcl_unfT {mx : Nat} (hmx : L.length + 1 ≤ mx) {a : Term} (ha : XCL Fn Nd Ein mx a) (tya : Ty a) :
    ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧ DescrC Fn (TField Ein) (LF Ein) (MFL Ein mx) A ∧
      (∀ w, gdw Ty Nd exp a w ↔ gdw Ty Nd exp (.map A) w) := by
  obtain ⟨A, uA, sA, eA⟩ := xc_unfT g no mfx gc.ftop e0in gc ha.1 tya
  have lits : ∀ z, mapLookup A (.atom "map") = some z → LitsLe mx z := by
    intro z hz
    have fromOM : ∀ {a'}, OM Nd L N a' → (∀ m, 3 ≤ m → Unf (D m) a' A) → LitsLe mx z := fun {a'} h u => by
      obtain ⟨A', uA', sA', hA'⟩ := om_unf g no mfx h
      obtain rfl := unf_det (uA' 3 (Nat.le_refl _)) (u 3 (Nat.le_refl _))
      exact (hashD_mfield_lits (fieldC_map ((omap_descr sA').fields _ z hz))
        (hashD_mapLookup (hashD_map.mp hA') hz)).mono hmx
    rcases ha.1 with rfl | mn | ⟨M, rfl, -⟩
    · exact fromOM ⟨.atom _, Or.inl rfl⟩ uA
    · exact fromOM ⟨(g.nodes _ mn).2.2.1, Or.inr (Or.inl mn)⟩ uA
    · obtain rfl := unf_det (uA 3 (Nat.le_refl _)) (Or.inr (Or.inl rfl))
      exact ha.2 _ rfl z hz
  refine ⟨A, uA, ⟨sA.keys, fun name z hz => ?_⟩, eA⟩
  rcases sA.fields name z hz with ⟨rfl, b⟩ | ⟨rfl, a⟩ | ⟨rfl, f⟩ | ⟨rfl, l⟩ | ⟨rfl, t⟩ | ⟨rfl, m⟩
  · exact Or.inl ⟨rfl, b⟩
  · exact Or.inr (Or.inl ⟨rfl, a⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, f⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, l⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, t⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, m, lits z hz⟩))))

variable {Ke : Nat} (ef : OptBase Ty GW (gdw Ty Nd exp) Ke) (hKe : K + 3 ≤ Ke) (inty : ∀ {a}, Ein a → Ty a)
  {F : Nat → Term → Prop} (incF : ∀ {i a}, F i a → Ty a) (monoF : ∀ {i a}, F i a → F (i + 1) a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map [])) (inF : ∀ {a}, Ein a → F 0 a)
include ef hKe inty incF monoF fT fN inF

/-- Optimized differences of types whose literals hold elements of `Ein` and whose map fields have at most `mx`
literals, given the optimized operations of the literal elements at every seen set and those of the levels the map
differences climb: their results' map fields have a number of literals that only depends on `mx`. -/
theorem xcl_opt_diff {mx : Nat} (hmx : L.length + 1 ≤ mx) (oa : ∀ S, OptAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S)
    (ops : ∀ S, LevelOpsC F GW (gdw Ty Nd exp) Ke (mapClimb mx mx) S) {a b : Term}
    (ha : XCL Fn Nd Ein mx a) (hb : XCL Fn Nd Ein mx b) (tya : Ty a) (tyb : Ty b)
    (S : List (Term × Term)) {m : Nat} (hm : Ke + 5 ≤ m) :
    ∃ c, ResC Fn Ty c ∧ MapLits (mapLitsB mx mx + mx) c ∧
      Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∧ ¬gdw Ty Nd exp b w := by
  have hK := gc.hK
  have tt := fun (w : GW) => gden_term (E := Ty) (exp := exp) (term_notin gc) w.1
  by_cases tb : b = .atom "term"
  · subst tb
    refine ⟨_, Or.inl gc.ops.none, fun M e z hz => ?_, opt_diff_term_r _ _ _,
      fun w => ⟨fun h => absurd h (gdw_none gc w), fun h => absurd (tt w) h.2⟩⟩
    simp only [Term.map.injEq] at e; subst e; simp [mapLookup] at hz
  by_cases nb : Term.compare (Term.fuel b (.map [])) b (.map []) = .eq
  · have e := xc_ne_none no hb.1 tb nb
    subst e
    exact ⟨a, Or.inl tya, fun M e z hz => (ha.2 M e z hz).mono (by omega), opt_diff_none_r _ tb nb,
      fun w => ⟨fun h => ⟨h, gdw_none gc w⟩, fun h => h.1⟩⟩
  obtain ⟨A, uA, sA, eA⟩ := xcl_unfT g no mfx e0in gc hmx ha tya
  obtain ⟨B, uB, sB, eB⟩ := xcl_unfT g no mfx e0in gc hmx hb tyb
  by_cases nB : B = []
  · subst nB
    have nb' : ∀ w, ¬gdw Ty Nd exp b w := fun w h => gdw_none gc w ((eB w).mp h)
    rw [unf_opt_diff_nil _ (uA m (by omega)) (uB m (by omega)) tb nb sA.static]
    by_cases ta : a = .atom "term"
    · subst ta
      refine ⟨_, Or.inl gc.ops.term, (fun M e => by simp at e : MapLits _ (.atom "term")), by simp,
        fun w => ⟨fun h => ⟨h, nb' w⟩, fun h => h.1⟩⟩
    · refine ⟨.map A, Or.inr ⟨A, rfl, descrX_mono inty (by exact ⟨sA.keys, fun name x hx =>
          xfl_xf (sA.fields name x hx)⟩)⟩, fun M e z hz => ?_, by simp [ta],
        fun w => ⟨fun h => ⟨(eA w).mpr h, nb' w⟩, fun h => (eA w).mp h.1⟩⟩
      simp only [Term.map.injEq] at e; subst e
      exact (fieldC_map (sA.fields _ z hz)).2.mono (by omega)
  obtain ⟨n', rfl⟩ : ∃ n', m = n' + 2 := ⟨m - 2, by omega⟩
  obtain ⟨O, fold, kO, fO, semO⟩ := diff_gen2
    (Fc := fun name w => FieldC Fn (TField Ty) (LF Ty) (MField Ty) name w ∧
      (name = "map" → LitsLe (mapLitsB mx mx + mx) w)) sA.keys
    (fun name x hx => ⟨xfl_up inty (sA.fields name x hx), fun h => by
      subst h; exact (fieldC_map (sA.fields _ x hx)).2.mono (by omega)⟩) n' (optDFn (.map S))
    (fun q x y => Elixir.Module.Types.Descr.«opt_difference/4» (D n') q x y (.map S)) sB.keys
    (fun q x y => by
      rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_difference/3-anonymous-0-/3».pure]
      simp only [Elixir.Module.Types.Descr.«-opt_difference/3-anonymous-0-/4»])
    (fun name x y hx hy => by
      obtain ⟨w, run, k, sem⟩ := xfl_opt_diff gc ef hKe inty incF monoF fT fN inF oa ops (sA.fields name x hx)
        (sB.fields name y hy) S (m := n') (by omega)
      exact ⟨w, run, fun kw => ⟨(k kw).1, fun h => ((k kw).2 h).mono (by omega)⟩, sem⟩)
  refine ⟨.map O, Or.inr ⟨O, rfl, ⟨kO, fun name u hu => (fO name u hu).1⟩⟩, fun M e z hz => ?_, ?_, fun w => ?_⟩
  · simp only [Term.map.injEq] at e; subst e
    exact (fO "map" z hz).2 rfl
  · rw [unf_opt_diff _ (uA _ (by omega)) (uB _ (by omega)) tb nb nB sA.static sB.static]
    simp [Erlang.maps.«fold/3»]
    simpa using fold
  · rw [eA, eB, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc, semO _ _ (gptW _ _ _ w).2.2]
    simp [Bool.and_eq_true]

/-- Optimized differences of types whose literals hold elements of `Ein` and whose map fields have at most `mx`
literals, the same at every call depth. -/
theorem xcl_opt_diffU {mx : Nat} (hmx : L.length + 1 ≤ mx) (oa : ∀ S, OptAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S)
    (ops : ∀ S, LevelOpsC F GW (gdw Ty Nd exp) Ke (mapClimb mx mx) S) {a b : Term}
    (ha : XCL Fn Nd Ein mx a) (hb : XCL Fn Nd Ein mx b) (tya : Ty a) (tyb : Ty b)
    (S : List (Term × Term)) :
    ∃ c, ResC Fn Ty c ∧ MapLits (mapLitsB mx mx + mx) c ∧
      (∀ m, Ke + 5 ≤ m → Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c) ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∧ ¬gdw Ty Nd exp b w := by
  obtain ⟨c, hc, lc, run₀, sem⟩ := xcl_opt_diff g no mfx e0in gc ef hKe inty incF monoF fT fN inF hmx oa ops ha hb
    tya tyb S (Nat.le_refl _)
  refine ⟨c, hc, lc, fun m hm => ?_, sem⟩
  rw [← run₀]
  have hK := gc.hK
  obtain ⟨A, uA, sA, -⟩ := xcl_unfT g no mfx e0in gc hmx ha tya
  obtain ⟨B, uB, sB, -⟩ := xcl_unfT g no mfx e0in gc hmx hb tyb
  let gf : Term → Term → Term → Term := fun q x y =>
    match Elixir.Module.Types.Descr.«opt_difference/4» (D (Ke + 3)) q x y (.map S) with
    | .ok w => w | .error _ => .nil
  refine unf_diff_congr (K := Ke + 3) uA uB sA.static sB.static (.map S) gf (fun k hk q x y hx hy => ?_)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨name, -, rfl⟩ := sA.keys q (by simp [hx])
  obtain ⟨u, r, -⟩ := xfl_opt_diffU gc ef hKe inty incF monoF fT fN inF oa ops (sA.fields name x hx)
    (sB.fields name y hy) S
  rw [r k hk]
  simp [gf, r (Ke + 3) (Nat.le_refl _)]

end

theorem LevelOpsC.fuel {F : Nat → Term → Prop} {V : Type} {den : Term → V → Prop} {K K' M : Nat}
    {S : List (Term × Term)} (h : LevelOpsC F V den K M S) (le : K ≤ K') : LevelOpsC F V den K' M S :=
  fun i hi => let ⟨d, n, u⟩ := h i hi
    ⟨d.restrict id id id le, n.restrict id id id le, u.restrict id id id le⟩

section
variable {Fn : Term → Prop} {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X) {c₀ : Nat}
  (fo : FnOk Fn Nd L N exp c₀)

include no in
/-- Hashed types of one depth more hold hashed types of their depth, and their map fields have at most as many
literals as the literals of the group, and one more. -/
theorem tdh_xcl {d : Nat} {a : Term}
    (ha : TDHF Fn Nd L N (d + 1) a) : XCL Fn Nd (TDHF Fn Nd L N d) (L.length + 1) a := by
  refine ⟨?_, fun M e z hz => ?_⟩
  · rcases td_xc ha.1 with h | h | ⟨M, rfl, sM⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨M, rfl, descrX_mono (fun h => h) (descrC_hashD sM ha.2)⟩)
  subst e
  rcases td_xc ha.1 with h | h | ⟨M', e, sM⟩
  · cases h
  · obtain ⟨k, x, S, e⟩ := no.shape _ h; cases e
  · simp only [Term.map.injEq] at e; subst e
    exact hashD_mfield_lits (fieldC_map (sM.fields _ z hz)) (hashD_mapLookup (hashD_map.mp ha.2) hz)

include g no mfx fo

/-- One depth more: optimized differences of the hashed nested types run at every seen set, one depth deeper, given
the optimized operations of their (hashed) literal elements at every seen set, and the optimized operations of the
levels of a family of classes above them, at every seen set, as far as their map differences climb (`mapClimb` of the
bound on the literals of hashed map fields). -/
theorem diff_level_map {d C K K' Ke : Nat} (hC : c₀ ≤ C)
    (gc : GClass Fn Nd (TD Fn Nd L N C) exp K) (gc' : GClass Fn Nd (TD Fn Nd L N (C + 1)) exp K')
    (le : d + 1 ≤ C) {F : Nat → Term → Prop} (incF : ∀ {i a}, F i a → TD Fn Nd L N C a)
    (monoF : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
    (inF : ∀ {a}, TDHF Fn Nd L N d a → F 0 a)
    (oa : ∀ S, OptAt (TDHF Fn Nd L N d) (TDHF Fn Nd L N d) (TD Fn Nd L N C) GW
      (gdw (TD Fn Nd L N C) Nd exp) Ke S)
    (ops : ∀ S, LevelOpsC F GW (gdw (TD Fn Nd L N C) Nd exp) Ke (mapClimb (L.length + 1) (L.length + 1)) S)
    (S : List (Term × Term)) :
    OptDAt (TDHF Fn Nd L N (d + 1)) (TDHF Fn Nd L N (d + 1)) (TD Fn Nd L N (C + 1)) GW
      (gdw (TD Fn Nd L N (C + 1)) Nd exp) (max Ke (K + 15) + 5) S where
  opt_diffU := fun {a b} pa pb => by
    have ef := (fo.ob g no hC gc).mono (Nat.le_max_right Ke (K + 15))
    have oa' := fun S => (oa S).restrict id id id (Nat.le_max_left Ke (K + 15))
    have ops' := fun S => (ops S).fuel (Nat.le_max_left Ke (K + 15))
    have inty : ∀ {a}, TDHF Fn Nd L N d a → TD Fn Nd L N C a := fun h => td_mono (by omega) h.1
    have ty : ∀ {a}, TDHF Fn Nd L N (d + 1) a → TD Fn Nd L N C a := fun h => td_mono le h.1
    obtain ⟨c, hc, -, run, sem⟩ := xcl_opt_diffU g no mfx (Ein := TDHF Fn Nd L N d) (fun h => ⟨e0_td h, (e0_om h).1⟩) gc ef
      (by omega) inty incF monoF fT fN inF (Nat.le_refl _) oa' ops' (tdh_xcl no pa) (tdh_xcl no pb)
      (ty pa) (ty pb) S
    have sub : ∀ {x}, TD Fn Nd L N C x → TD Fn Nd L N (C + 1) x := fun h => Or.inl h
    refine ⟨c, (resc_up gc gc' hc).1, run, fun w => ?_⟩
    rw [(resc_up gc gc' hc).2, sem, gdw_transferA gc gc' sub (ty pa) w, gdw_transferA gc gc' sub (ty pb) w]

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The nested types over a group whose map literals only hold the top and empty types, at every depth, are closed
under the optimized operations: the results of the optimized unions, intersections and differences of such types are
such types again (one depth deeper). They are the first level of the map-literal stratification of the optimized
difference: the leveled operations of the literal elements of the maps of depth-0 types. -/

/-- The nested types over a group whose map literals hold only the top and empty types, by depth: the group's own types
without map literals at depth zero, and maps whose tuple and list literals hold types of the depth below and whose map
literals hold the top and empty types. -/
def TDN (Nd L : List Term) (N : Nat) : Nat → Term → Prop
  | 0 => OM Nd L N
  | n + 1 => fun x => TDN Nd L N n x ∨ MapC2 FunTop (TDN Nd L N n) TN x

/-- A class whose types are among the types of a semantic class, closed under the plain operations, is a semantic
class. -/
theorem gclass_restrict {Nd : List Term} {exp : Term → Term} {Ty P : Term → Prop} {K : Nat}
    (gc : GClass FunTop Nd Ty exp K) (sub : ∀ {x}, P x → Ty x) (pt : P (.atom "term")) (pn : P (.map []))
    (pnode : ∀ n ∈ Nd, P n) (pexp : ∀ n ∈ Nd, P (exp n))
    (cases : ∀ {x}, P x → x = .atom "term" ∨ x ∈ Nd ∨
      ∃ M, x = .map M ∧ DescrC FunTop (TField P) (LF P) (MField P) M)
    (inter : ∀ {a b c}, P a → P b → (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) →
      P c)
    (union : ∀ {a b c}, P a → P b → (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c) → P c)
    (diff : ∀ {a b c}, P a → P b → (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c) →
      P c)
    (tail : ∀ {e e'}, P e → (∀ m, K ≤ m → Elixir.Module.Types.Descr.«list_tail_unfold/1» (D m) e = .ok e') → P e') :
    GClass FunTop Nd P exp K := by
  have inter' : ∀ {a b}, P a → P b → ∃ c, P c ∧ ∀ m, K ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c := fun ha hb =>
    let ⟨c, _, run⟩ := gc.inter (sub ha) (sub hb)
    ⟨c, inter ha hb run, run⟩
  exact {
    fn := funTop_class
    shape := gc.shape
    distinct := gc.distinct
    expd := fun nd mn => ⟨pexp nd mn, (gc.expd nd mn).2⟩
    run := gc.run
    cases := cases
    node := pnode
    hK := gc.hK
    inter := inter'
    union := fun ha hb => let ⟨c, _, run⟩ := gc.union (sub ha) (sub hb); ⟨c, union ha hb run, run⟩
    diff := fun ha hb => let ⟨c, _, run⟩ := gc.diff (sub ha) (sub hb); ⟨c, diff ha hb run, run⟩
    ops := ElemOk.restrict gc.ops sub pt pn inter'
    jops := ElemDisj.restrict gc.jops sub
    tail := fun he => let ⟨e', run, _⟩ := gc.tail (sub he); ⟨e', run, tail he run⟩ }

/-- The facts the optimized operations need hold of any semantic subclass of a class that has them (closed under
the plain operations from a lower call depth), for the same values. -/
theorem OptBase.restrictG {Nd : List Term} {exp : Term → Term} {Ty Tm : Term → Prop} {V : Type} {den : Term → V → Prop}
    {K Km : Nat} (ef : OptBase Ty V den K) (gcm : GClass FunTop Nd Tm exp Km) (sub : ∀ {a}, Tm a → Ty a)
    (le : Km ≤ K) : OptBase Tm V den K where
  term := gcm.ops.term
  den_term := ef.den_term
  static := fun h => ef.static (sub h)
  inhabited := ef.inhabited
  resp := fun he he' c d => ef.resp (sub he) (sub he') c d
  union := fun ha hb => by
    obtain ⟨c, hc, run⟩ := gcm.union ha hb
    obtain ⟨c', -, run', sem⟩ := ef.union (sub ha) (sub hb)
    have e := (run K le).symm.trans (run' K (Nat.le_refl _)); cases e
    exact ⟨c, hc, run', sem⟩
  inter := fun ha hb => by
    obtain ⟨c, hc, run⟩ := gcm.inter ha hb
    obtain ⟨c', -, run', sem⟩ := ef.inter (sub ha) (sub hb)
    have e := (run K le).symm.trans (run' K (Nat.le_refl _)); cases e
    exact ⟨c, hc, run', sem⟩
  diff := fun ha hb => by
    obtain ⟨c, hc, run⟩ := gcm.diff ha hb
    obtain ⟨c', -, run', sem⟩ := ef.diff (sub ha) (sub hb)
    have e := (run K le).symm.trans (run' K (Nat.le_refl _)); cases e
    exact ⟨c, hc, run', sem⟩
  empty := fun S h => ef.empty S (sub h)
  sub := fun ha hb => ef.sub (sub ha) (sub hb)
  disj := fun ha hb => ef.disj (sub ha) (sub hb)
  esub := fun S ha hb => ef.esub S (sub ha) (sub hb)
  gsub := fun S ha hb => ef.gsub S (sub ha) (sub hb)
  none := gcm.ops.none
  pos := ef.pos

section
variable {Nd L : List Term} {N : Nat}

theorem tn_e0 {a : Term} (h : TN a) : E0 Nd L N a := by
  rcases h with rfl | rfl
  · exact ⟨.atom _, Or.inl (Or.inl rfl)⟩
  · exact e0_none

theorem tdn_succ {n : Nat} {x : Term} (h : TDN Nd L N n x) : TDN Nd L N (n + 1) x := Or.inl h

theorem tdn_le {n : Nat} : ∀ k {x : Term}, TDN Nd L N n x → TDN Nd L N (n + k) x
  | 0, _, h => h
  | k + 1, _, h => tdn_succ (tdn_le k h)

theorem tdn_mono {n n' : Nat} (le : n ≤ n') {x : Term} (h : TDN Nd L N n x) : TDN Nd L N n' x := by
  have := tdn_le (n' - n) h
  rwa [Nat.add_sub_cancel' le] at this

theorem om_tdn {n : Nat} {x : Term} (h : OM Nd L N x) : TDN Nd L N n x := by
  simpa using tdn_le n (show TDN Nd L N 0 x from h)

theorem e0_tdn {n : Nat} {x : Term} (h : E0 Nd L N x) : TDN Nd L N n x := om_tdn (e0_om h)

theorem tn_tdn {n : Nat} {x : Term} (h : TN x) : TDN Nd L N n x := e0_tdn (tn_e0 h)

theorem descr2_mono {E E' Em Em' : Term → Prop} (sub : ∀ {a}, E a → E' a) (subm : ∀ {a}, Em a → Em' a)
    {M : List (Term × Term)} (sM : DescrC FunTop (TField E) (LF E) (MField Em) M) :
    DescrC FunTop (TField E') (LF E') (MField Em') M :=
  sM.monoF id (OField.mono fun _ h => TLit.mono (fun _ h => sub h) h)
    (fun h => h.mono fun _ h => LLit.mono (fun _ h => sub h) h) (OField.mono fun _ h => MLit.mono (fun _ h => subm h) h)

theorem tdn_td : ∀ {n : Nat} {x : Term}, TDN Nd L N n x → TD FunTop Nd L N n x
  | 0, _, h => om_td h
  | _ + 1, _, h => by
    rcases h with h | ⟨M, rfl, sM⟩
    · exact Or.inl (tdn_td h)
    · exact Or.inr ⟨M, rfl, descr2_mono tdn_td (fun h => tdn_td (tn_tdn h)) sM⟩

/-- A type of some depth is the group's own type without map literals, or a map over fields of that depth. -/
theorem tdn_cases : ∀ {n : Nat} {x : Term}, TDN Nd L N (n + 1) x →
    OM Nd L N x ∨ MapC2 FunTop (TDN Nd L N n) TN x
  | 0, _, h => h
  | n + 1, _, h => by
    rcases h with h | ⟨M, rfl, sM⟩
    · rcases tdn_cases h with h | ⟨M, rfl, sM⟩
      · exact Or.inl h
      · exact Or.inr ⟨M, rfl, descr2_mono tdn_succ id sM⟩
    · exact Or.inr ⟨M, rfl, sM⟩

/-- Maps whose tuple and list literals hold types of some depth and whose map literals hold the top and empty types
are types one depth deeper. -/
theorem tdn_map {n : Nat} {M : List (Term × Term)} (sM : DescrC FunTop (TField (TDN Nd L N n)) (LF (TDN Nd L N n))
    (MField TN) M) : TDN Nd L N (n + 1) (.map M) := Or.inr ⟨M, rfl, sM⟩

theorem omap_tdn {n : Nat} {M : List (Term × Term)} (sM : OMap Nd L N M) :
    DescrC FunTop (TField (TDN Nd L N n)) (LF (TDN Nd L N n)) (MField TN) M :=
  descr2_mono (fun h => e0_tdn h) (fun h => h.elim) sM

end

section
variable {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X)
include g no

omit g in
theorem tdn_shape {n : Nat} {a : Term} (h : TDN Nd L N n a) : a = .atom "term" ∨ (∃ X, a = .map X) ∨ IsNode a := by
  cases n with
  | zero =>
    rcases h.2 with rfl | mn | ⟨X, rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (no.shape a mn))
    · exact Or.inr (Or.inl ⟨X, rfl⟩)
  | succ n =>
    rcases tdn_cases h with h | ⟨X, rfl, -⟩
    · rcases h.2 with rfl | mn | ⟨X, rfl, -⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (no.shape a mn))
      · exact Or.inr (Or.inl ⟨X, rfl⟩)
    · exact Or.inr (Or.inl ⟨X, rfl⟩)

include mfx

/-- The group's own types without map literals unfold to maps of their fields. -/
theorem om_unfC2 {a : Term} (ha : OM Nd L N a) :
    UnfC2 FunTop (E0 Nd L N) (fun _ => False) a :=
  let ⟨A, uA, sA, _⟩ := om_unf g no mfx ha; ⟨A, uA, sA⟩

theorem tdn_unfC2 {n : Nat} {a : Term} (ha : TDN Nd L N (n + 1) a) (nt : a ≠ .atom "term") :
    UnfC2 FunTop (TDN Nd L N n) TN a := by
  rcases tdn_cases ha with h | ⟨M, rfl, sM⟩
  · obtain ⟨A, uA, sA, -⟩ := om_unf g no mfx h
    exact ⟨A, uA, omap_tdn sA⟩
  · exact ⟨M, fun m _ => Or.inr (Or.inl rfl), sM⟩

omit g no mfx in
theorem om_term : OM Nd L N (.atom "term") := ⟨.atom _, Or.inl rfl⟩

omit g no mfx in
theorem tdn_term {n : Nat} : TDN Nd L N n (.atom "term") := om_tdn (om_term)

/-- The nested types whose map literals only hold the top and empty types make a semantic class at every depth. -/
theorem tdn_gclass : ∀ n, ∃ K, GClass FunTop Nd (TDN Nd L N n) exp K := by
  intro n
  obtain ⟨K, gc, -⟩ := gclass_depth g no n
  have hK := gc.hK
  have ft : FunTop funTopT := rfl
  have fc : FunCOps 1 FunTop True := (funTop_class (E := TDN Nd L N n)).ops
  have pexp : ∀ nd ∈ Nd, TDN Nd L N n (exp nd) := fun nd mn => by
    refine om_tdn ⟨exp_hashD g no mn, ?_⟩
    rcases mfx nd mn with h | ⟨X, h, sX⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨X, h, sX⟩)
  have pnode : ∀ nd ∈ Nd, TDN Nd L N n nd := fun nd mn => om_tdn ⟨(g.nodes nd mn).2.2.1, Or.inr (Or.inl mn)⟩
  have tdh : ∀ {x}, TDN Nd L N n x → TD FunTop Nd L N n x := fun h => tdn_td h
  -- unfoldings and shapes of the elements, by depth
  cases n with
  | zero =>
    have et : E0 Nd L N (.atom "term") := e0_term g
    have sh := fun {a} (h : E0 Nd L N a) => e0_shape no h
    have unf : ∀ {a}, OM Nd L N a → a ≠ .atom "term" → UnfC2 FunTop (E0 Nd L N) (fun _ => False) a :=
      fun h _ => om_unfC2 g no mfx h
    have toOM : ∀ {c}, TD FunTop Nd L N 0 c → MapC2 FunTop (E0 Nd L N) (fun _ => False) c → OM Nd L N c :=
      fun hc ⟨C, e, sC⟩ => ⟨hc.1, Or.inr (Or.inr ⟨C, e, sC⟩)⟩
    refine ⟨K, gclass_restrict gc tdh (om_term) (e0_om e0_none) pnode pexp (fun {x} h => ?_)
      (fun {a b c} ha hb run => ?_) (fun {a b c} ha hb run => ?_) (fun {a b c} ha hb run => ?_)
      (fun {e e'} he run => ?_)⟩
    · rcases h.2 with h' | mn | ⟨M, rfl, sM⟩
      · exact Or.inl h'
      · exact Or.inr (Or.inl mn)
      · exact Or.inr (Or.inr ⟨M, rfl, descr2_mono (fun h => e0_om h) (fun h => h.elim) sM⟩)
    · obtain ⟨c', hc, run'⟩ := gc.inter (tdh ha) (tdh hb)
      have e := (run K (Nat.le_refl _)).symm.trans (run' K (Nat.le_refl _)); cases e
      rcases closed_inter2 et sh fc (by omega) (unf ha) (unf hb) run with rfl | rfl | mc
      · exact ha
      · exact hb
      · exact toOM hc mc
    · obtain ⟨c', hc, run'⟩ := gc.union (tdh ha) (tdh hb)
      have e := (run K (Nat.le_refl _)).symm.trans (run' K (Nat.le_refl _)); cases e
      rcases closed_union2 et sh fc (by omega) (unf ha) (unf hb) (fun nt ne => eld_ne_none gc (tdh ha) nt ne)
        (fun nt ne => eld_ne_none gc (tdh hb) nt ne) run with rfl | rfl | rfl | mc
      · exact ha
      · exact hb
      · exact om_term
      · exact toOM hc mc
    · obtain ⟨c', hc, run'⟩ := gc.diff (tdh ha) (tdh hb)
      have e := (run K (Nat.le_refl _)).symm.trans (run' K (Nat.le_refl _)); cases e
      rcases closed_diff2 et sh fc ft (by omega) (unf ha) (unf hb) run with rfl | rfl | mc
      · exact ha
      · exact om_term
      · exact toOM hc mc
    · obtain ⟨e'', run', he''⟩ := gc.tail (tdh he)
      have e := (run K (Nat.le_refl _)).symm.trans (run' K (Nat.le_refl _)); cases e
      obtain ⟨e₂, run₂, mc⟩ := closed_tail2 et sh ft (unf he)
      have e := (run K (Nat.le_refl _)).symm.trans (run₂ K (by omega)); cases e
      exact toOM he'' mc
  | succ n =>
    have et : TDN Nd L N n (.atom "term") := tdn_term
    have sh := fun {a} (h : TDN Nd L N n a) => tdn_shape no h
    have unf : ∀ {a}, TDN Nd L N (n + 1) a → a ≠ .atom "term" → UnfC2 FunTop (TDN Nd L N n) TN a :=
      fun h nt => tdn_unfC2 g no mfx h nt
    refine ⟨K, gclass_restrict gc tdh (tdn_term) (e0_tdn e0_none) pnode pexp (fun {x} h => ?_)
      (fun {a b c} ha hb run => ?_) (fun {a b c} ha hb run => ?_) (fun {a b c} ha hb run => ?_)
      (fun {e e'} he run => ?_)⟩
    · rcases tdn_cases h with h' | ⟨M, rfl, sM⟩
      · rcases h'.2 with h'' | mn | ⟨M, rfl, sM⟩
        · exact Or.inl h''
        · exact Or.inr (Or.inl mn)
        · exact Or.inr (Or.inr ⟨M, rfl, descr2_mono (fun h => e0_tdn h) (fun h => h.elim) sM⟩)
      · exact Or.inr (Or.inr ⟨M, rfl, descr2_mono tdn_succ (fun h => tn_tdn h) sM⟩)
    · rcases closed_inter2 et sh fc (by omega) (unf ha) (unf hb) run with rfl | rfl | ⟨C, rfl, sC⟩
      · exact ha
      · exact hb
      · exact tdn_map sC
    · rcases closed_union2 et sh fc (by omega) (unf ha) (unf hb) (fun nt ne => eld_ne_none gc (tdh ha) nt ne)
        (fun nt ne => eld_ne_none gc (tdh hb) nt ne) run with rfl | rfl | rfl | ⟨C, rfl, sC⟩
      · exact ha
      · exact hb
      · exact tdn_term
      · exact tdn_map sC
    · rcases closed_diff2 et sh fc ft (by omega) (unf ha) (unf hb) run with rfl | rfl | ⟨C, rfl, sC⟩
      · exact ha
      · exact tdn_term
      · exact tdn_map sC
    · obtain ⟨e₂, run₂, ⟨C, rfl, sC⟩⟩ := closed_tail2 et sh ft (unf he)
      have e := (run K (Nat.le_refl _)).symm.trans (run₂ K (by omega)); cases e
      exact tdn_map sC

end

/-! Changing the semantic class of the values of optimized operations. -/

section
variable {Fn₁ Fn₂ : Term → Prop} {Nd : List Term} {exp : Term → Term} {Ty₁ Ty₂ : Term → Prop} {K₁ K₂ : Nat}
  (gc₁ : GClass Fn₁ Nd Ty₁ exp K₁) (gc₂ : GClass Fn₂ Nd Ty₂ exp K₂) (sub : ∀ {x}, Ty₁ x → Ty₂ x)
include gc₁ gc₂ sub

theorem optAt_den {A E : Term → Prop} (hA : ∀ {a}, A a → Ty₁ a) (hE : ∀ {a}, E a → Ty₁ a) {Ke : Nat}
    {S : List (Term × Term)} (oa : OptAt A A E GW (gdw Ty₁ Nd exp) Ke S) : OptAt A A E GW (gdw Ty₂ Nd exp) Ke S := by
  have tr := fun {x} (hx : Ty₁ x) w => gdw_transferA gc₁ gc₂ sub hx w
  refine ⟨fun {a b} pa pb => ?_, fun {a b} pa pb => ?_, fun {a b} pa pb => ?_⟩
  · obtain ⟨c, hc, run, sem⟩ := oa.opt_unionU pa pb
    exact ⟨c, hc, run, fun w => by rw [← tr (hE hc), sem, tr (hA pa), tr (hA pb)]⟩
  · obtain ⟨c, hc, run, sem⟩ := oa.opt_interU pa pb
    exact ⟨c, hc, run, fun w => by rw [← tr (hE hc), sem, tr (hA pa), tr (hA pb)]⟩
  · obtain ⟨c, hc, run, sem⟩ := oa.opt_diffU pa pb
    exact ⟨c, hc, run, fun w => by rw [← tr (hE hc), sem, tr (hA pa), tr (hA pb)]⟩

theorem optAt_lift {A : Term → Prop} (hA : ∀ {a}, A a → Ty₁ a) {Ke : Nat} {S : List (Term × Term)}
    (oa : OptAt A A Ty₁ GW (gdw Ty₁ Nd exp) Ke S) : OptAt A A Ty₂ GW (gdw Ty₂ Nd exp) Ke S :=
  (optAt_den gc₁ gc₂ sub hA id oa).restrict id id sub (Nat.le_refl _)

end

/-! The optimized operations of the nested types whose map literals only hold the top and empty types. -/

section
variable {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X) (cov : GroupCovers Nd)
include g no

theorem tdn_tyT (n : Nat) (T : List (Term × Term)) (t : Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T)) :
    TDN Nd L N n (.map T) := by
  obtain ⟨T', t', sT⟩ := unfC2_term (Fn := FunTop) (Em := fun _ => False) (e0_term g) (fun h => e0_shape no h) rfl
  rw [t] at t'; cases t'
  exact om_tdn ⟨g.term T t, Or.inr (Or.inr ⟨T, rfl, sT⟩)⟩

omit g no in
theorem tdn_xc0 {a : Term} (h : TDN Nd L N 0 a) : XC2 FunTop Nd (E0 Nd L N) TN a := by
  rcases h.2 with rfl | mn | ⟨M, rfl, sM⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl mn)
  · exact Or.inr (Or.inr ⟨M, rfl, descrX2_mono id (fun h => h.elim) sM⟩)

omit g no in
theorem tdn_xc {n : Nat} {a : Term} (h : TDN Nd L N (n + 1) a) : XC2 FunTop Nd (TDN Nd L N n) TN a := by
  rcases tdn_cases h with h | ⟨M, rfl, sM⟩
  · rcases h.2 with rfl | mn | ⟨M, rfl, sM⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl mn)
    · exact Or.inr (Or.inr ⟨M, rfl, descrX2_mono (fun h => e0_tdn h) (fun h => h.elim) sM⟩)
  · exact Or.inr (Or.inr ⟨M, rfl, sM⟩)

omit g no in
theorem tdn_mapOut {C K : Nat} (gc : GClass FunTop Nd (TDN Nd L N C) exp K) {Y : List (Term × Term)}
    (h : TDN Nd L N (C + 1) (.map Y)) :
    DescrC FunTop (TField (TDN Nd L N C)) (LF (TDN Nd L N C)) (MField (TDN Nd L N C)) Y := by
  rcases h with h | ⟨Y', e, sY⟩
  · rcases gc.cases h with h' | mn | ⟨Y', e, sY⟩
    · cases h'
    · exact absurd mn (map_notin gc Y)
    · cases e; exact sY
  · cases e; exact descrX2_mono id (fun h => tn_tdn h) sY

include mfx cov

/-- Optimized operations of the group's own types without map literals give nested types whose map literals only
hold the top and empty types. -/
theorem opt_totalN : ∃ B Ke, ∀ S,
    OptAt (OM Nd L N) (OM Nd L N) (TDN Nd L N B) GW (gdw (TDN Nd L N B) Nd exp) Ke S :=
  opt_totalG g no mfx cov (tdn_gclass g no mfx) (tdn_tyT g no) (fun _ {_} h => om_tdn h) (fun _ {_} h => tdn_succ h)
    (fun _ {_} sU => tdn_map sU)

/-- Element fusions of the nested types whose map literals only hold the top and empty types, of a depth with those
of any deeper depth. -/
theorem tdn_fuseAt : ∀ d C, d ≤ C → ∃ Ke,
    FuseAt (TDN Nd L N d) (TDN Nd L N (C + 1)) GW (gdw (TDN Nd L N (C + 1)) Nd exp) Ke
  | 0, C, _ => by
    obtain ⟨K, gc⟩ := tdn_gclass g no mfx C
    obtain ⟨K', gc'⟩ := tdn_gclass g no mfx (C + 1)
    have ef := class_optBase gc (tdn_tyT g no C) cov
    exact ⟨K + K' + 15, (xc_fuseAt2 gc gc' (ef.mono (by omega)) (by omega) (fun h => tdn_succ h) (fun h => tn_tdn h)
      (fun sU => tdn_map sU) (fun h => tdn_mapOut gc h) (Ein := E0 Nd L N) (Em := TN) (fun h => e0_tdn h) id
      (e0_fuseAt gc (Ke := K + K' + 15) (by omega) fun h => e0_tdn h)).restrict (fun h => tdn_xc0 h) (Nat.le_refl _)⟩
  | d + 1, C, h => by
    obtain ⟨C', rfl⟩ : ∃ C', C = C' + 1 := ⟨C - 1, by omega⟩
    obtain ⟨Ke, fu⟩ := tdn_fuseAt d C' (by omega)
    obtain ⟨K, gc⟩ := tdn_gclass g no mfx (C' + 1)
    obtain ⟨K', gc'⟩ := tdn_gclass g no mfx (C' + 1 + 1)
    have ef := class_optBase gc (tdn_tyT g no (C' + 1)) cov
    exact ⟨max Ke (K + K' + 15), (xc_fuseAt2 gc gc' (ef.mono (by omega)) (by omega) (fun h => tdn_succ h)
      (fun h => tn_tdn h) (fun sU => tdn_map sU) (fun h => tdn_mapOut gc h) (Ein := TDN Nd L N d) (Em := TN)
      (fun h => tdn_mono (by omega) h) id (fu.restrict id (Nat.le_max_left _ _))).restrict
      (fun h => tdn_xc h) (Nat.le_refl _)⟩

end

/-! Optimized differences of the nested types whose map literals only hold the top and empty types, one depth
more. -/

section
variable {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X)
include g no mfx

variable {Ty : Term → Prop} {K Ke : Nat} (gc : GClass FunTop Nd Ty exp K)

include gc in
theorem tdn_unfT {n : Nat} {a : Term} (ha : TDN Nd L N (n + 1) a) (tya : Ty a) :
    ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧ DescrC FunTop (TField (TDN Nd L N n)) (LF (TDN Nd L N n)) (MField TN) A ∧
      (∀ w, gdw Ty Nd exp a w ↔ gdw Ty Nd exp (.map A) w) := by
  obtain ⟨A, uA, sA⟩ : ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧
      DescrC FunTop (TField (TDN Nd L N n)) (LF (TDN Nd L N n)) (MField TN) A := by
    rcases tdn_cases ha with h | ⟨M, rfl, sM⟩
    · obtain ⟨A, uA, sA, -⟩ := om_unf g no mfx h
      exact ⟨A, uA, omap_tdn sA⟩
    · exact ⟨M, fun m _ => Or.inr (Or.inl rfl), sM⟩
  obtain ⟨A', uA', -, eA⟩ := eld_unfTF gc tya
  obtain rfl := unf_det (uA' 3 (Nat.le_refl _)) (uA 3 (Nat.le_refl _))
  exact ⟨A', uA, sA, eA⟩

variable (ef : OptBase Ty GW (gdw Ty Nd exp) Ke) (hKe : K + 3 ≤ Ke)
include gc ef hKe

/-- Optimized differences of the nested types whose map literals only hold the top and empty types, one depth more,
given the optimized operations of the depth below at every seen set. -/
theorem tdn_opt_diff {n : Nat} (inty : ∀ {a}, TDN Nd L N n a → Ty a)
    (oa : ∀ S, OptAt (TDN Nd L N n) (TDN Nd L N n) Ty GW (gdw Ty Nd exp) Ke S) {a b : Term}
    (ha : TDN Nd L N (n + 1) a) (hb : TDN Nd L N (n + 1) b) (tya : Ty a) (tyb : Ty b)
    (S : List (Term × Term)) {m : Nat} (hm : Ke + 5 ≤ m) :
    ∃ c, ResC2 FunTop Ty TN c ∧ Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∧ ¬gdw Ty Nd exp b w := by
  have hK := gc.hK
  have tt := fun (w : GW) => gden_term (E := Ty) (exp := exp) (term_notin gc) w.1
  by_cases tb : b = .atom "term"
  · subst tb
    exact ⟨_, Or.inl gc.ops.none, opt_diff_term_r _ _ _,
      fun w => ⟨fun h => absurd h (gdw_none gc w), fun h => absurd (tt w) h.2⟩⟩
  by_cases nb : Term.compare (Term.fuel b (.map [])) b (.map []) = .eq
  · have e := xc2_ne_none no (tdn_xc hb) tb nb
    subst e
    exact ⟨a, Or.inl tya, opt_diff_none_r _ tb nb, fun w => ⟨fun h => ⟨h, gdw_none gc w⟩, fun h => h.1⟩⟩
  obtain ⟨A, uA, sA, eA⟩ := tdn_unfT g no mfx gc ha tya
  obtain ⟨B, uB, sB, eB⟩ := tdn_unfT g no mfx gc hb tyb
  by_cases nB : B = []
  · subst nB
    have nb' : ∀ w, ¬gdw Ty Nd exp b w := fun w h => gdw_none gc w ((eB w).mp h)
    rw [unf_opt_diff_nil _ (uA m (by omega)) (uB m (by omega)) tb nb sA.static]
    by_cases ta : a = .atom "term"
    · subst ta
      refine ⟨_, Or.inl gc.ops.term, by simp, fun w => ⟨fun h => ⟨h, nb' w⟩, fun h => h.1⟩⟩
    · refine ⟨.map A, Or.inr ⟨A, rfl, descrX2_mono inty id sA⟩, by simp [ta],
        fun w => ⟨fun h => ⟨(eA w).mpr h, nb' w⟩, fun h => (eA w).mp h.1⟩⟩
  obtain ⟨n', rfl⟩ : ∃ n', m = n' + 2 := ⟨m - 2, by omega⟩
  obtain ⟨O, fold, kO, fO, semO⟩ := diff_gen2 (Fc := FieldC FunTop (TField Ty) (LF Ty) (MField TN)) sA.keys
    (fun name x hx => xf2_up inty id (sA.fields name x hx)) n' (optDFn (.map S))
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

/-- Optimized differences of the nested types whose map literals only hold the top and empty types, one depth more,
the same at every call depth. -/
theorem tdn_opt_diffU {n : Nat} (inty : ∀ {a}, TDN Nd L N n a → Ty a)
    (oa : ∀ S, OptAt (TDN Nd L N n) (TDN Nd L N n) Ty GW (gdw Ty Nd exp) Ke S) {a b : Term}
    (ha : TDN Nd L N (n + 1) a) (hb : TDN Nd L N (n + 1) b) (tya : Ty a) (tyb : Ty b)
    (S : List (Term × Term)) :
    ∃ c, ResC2 FunTop Ty TN c ∧
      (∀ m, Ke + 5 ≤ m → Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c) ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∧ ¬gdw Ty Nd exp b w := by
  obtain ⟨c, hc, run₀, sem⟩ := tdn_opt_diff g no mfx gc ef hKe inty oa ha hb tya tyb S (Nat.le_refl _)
  refine ⟨c, hc, fun m hm => ?_, sem⟩
  rw [← run₀]
  have hK := gc.hK
  obtain ⟨A, uA, sA, -⟩ := tdn_unfT g no mfx gc ha tya
  obtain ⟨B, uB, sB, -⟩ := tdn_unfT g no mfx gc hb tyb
  let gf : Term → Term → Term → Term := fun q x y =>
    match Elixir.Module.Types.Descr.«opt_difference/4» (D (Ke + 3)) q x y (.map S) with
    | .ok w => w | .error _ => .nil
  refine unf_diff_congr (K := Ke + 3) uA uB sA.static sB.static (.map S) gf (fun k hk q x y hx hy => ?_)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨name, -, rfl⟩ := sA.keys q (by simp [hx])
  obtain ⟨u, r, -⟩ := ff_opt_diffU gc ef hKe inty oa (sA.fields name x hx) (sB.fields name y hy) S
  rw [r k hk]
  simp [gf, r (Ke + 3) (Nat.le_refl _)]

end

section
variable {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X) (cov : GroupCovers Nd)
include g no mfx cov

/-- One depth more: optimized differences of the nested types whose map literals only hold the top and empty types,
whose literal elements' optimized operations run at every seen set, also run at every seen set. -/
theorem diff_levelN {n C K K' Ke : Nat} (gc : GClass FunTop Nd (TDN Nd L N C) exp K)
    (gc' : GClass FunTop Nd (TDN Nd L N (C + 1)) exp K') (le : n + 1 ≤ C)
    (oa : ∀ S, OptAt (TDN Nd L N n) (TDN Nd L N n) (TDN Nd L N C) GW (gdw (TDN Nd L N C) Nd exp) Ke S)
    (S : List (Term × Term)) :
    OptDAt (TDN Nd L N (n + 1)) (TDN Nd L N (n + 1)) (TDN Nd L N (C + 1)) GW
      (gdw (TDN Nd L N (C + 1)) Nd exp) (max Ke (K + 15) + 5) S where
  opt_diffU := fun {a b} pa pb => by
    have ef := (class_optBase gc (tdn_tyT g no C) cov).mono (Nat.le_max_right Ke (K + 15))
    have oa' := fun S => (oa S).restrict id id id (Nat.le_max_left Ke (K + 15))
    have inty : ∀ {a}, TDN Nd L N n a → TDN Nd L N C a := fun h => tdn_mono (by omega) h
    have ty : ∀ {a}, TDN Nd L N (n + 1) a → TDN Nd L N C a := fun h => tdn_mono le h
    obtain ⟨c, hc, run, sem⟩ := tdn_opt_diffU g no mfx gc ef (by omega) inty oa' pa pb (ty pa) (ty pb) S
    have sub : ∀ {x}, TDN Nd L N C x → TDN Nd L N (C + 1) x := fun h => tdn_succ h
    have up := resc2_up gc gc' sub (fun h => tn_tdn h) (fun sU => tdn_map sU) hc
    refine ⟨c, up.1, run, fun w => ?_⟩
    rw [up.2, sem, gdw_transferA gc gc' sub (ty pa) w, gdw_transferA gc gc' sub (ty pb) w]

/-- The nested types over a group whose map literals only hold the top and empty types are closed under the optimized
operations: at every depth, from some call depth, at every seen set, their optimized unions, intersections and
differences run and give such types of some depth, holding the union, intersection or difference of their values. -/
theorem tdn_opt_total : ∀ d, ∃ B Ke, d ≤ B ∧ ∀ S,
    OptAt (TDN Nd L N d) (TDN Nd L N d) (TDN Nd L N B) GW (gdw (TDN Nd L N B) Nd exp) Ke S
  | 0 => by
    obtain ⟨B, Ke, h⟩ := opt_totalN g no mfx cov
    exact ⟨B, Ke, Nat.zero_le _, h⟩
  | d + 1 => by
    obtain ⟨B, Ke, hB, ih⟩ := tdn_opt_total d
    obtain ⟨Kf, fu⟩ := tdn_fuseAt g no mfx cov d B hB
    obtain ⟨K₁, gc₁⟩ := tdn_gclass g no mfx B
    obtain ⟨K, gc⟩ := tdn_gclass g no mfx (B + 1)
    obtain ⟨K', gc'⟩ := tdn_gclass g no mfx (B + 1 + 1)
    have ihL : ∀ S, OptAt (TDN Nd L N d) (TDN Nd L N d) (TDN Nd L N (B + 1)) GW
        (gdw (TDN Nd L N (B + 1)) Nd exp) Ke S :=
      fun S => optAt_lift gc₁ gc (fun h => tdn_succ h) (fun h => tdn_mono hB h) (ih S)
    have inty : ∀ {a}, TDN Nd L N d a → TDN Nd L N (B + 1) a := fun h => tdn_mono (by omega) h
    have hX : ∀ {a}, TDN Nd L N (d + 1) a → XC2 FunTop Nd (TDN Nd L N d) TN a ∧ TDN Nd L N (B + 1) a :=
      fun h => ⟨tdn_xc h, tdn_mono (by omega) h⟩
    have tn := fun (K : Nat) S => tn_optAt (V := GW) (den := gdw (TDN Nd L N (B + 1)) Nd exp)
      (fun w => gden_term (term_notin gc) w.1) (gdw_none gc) K S
    have ui := union_level2 g no mfx (Ein := TDN Nd L N d) (Em := TN) (Tm := TN) (Ke := max Ke Kf)
      (fun h => e0_tdn h) gc gc' (class_optBase gc (tdn_tyT g no (B + 1)) cov) (fun h => tdn_succ h) (fun sU => tdn_map sU)
      (fun ef => tn_base gc ef) inty id (fun h => tn_tdn h) hX (fu.restrict id (Nat.le_max_right _ _))
      (fun S => (tn _ S).toU)
    have ii := inter_level2 g no mfx (Ein := TDN Nd L N d) (Em := TN) (Tm := TN) (Ke := Ke)
      (fun h => e0_tdn h) gc gc' (class_optBase gc (tdn_tyT g no (B + 1)) cov) (fun h => tdn_succ h) (fun sU => tdn_map sU)
      (fun ef => tn_base gc ef) inty id (fun h => tn_tdn h) tn_term tn_none hX
      (fun S => (ihL S).toI) (fun S => (tn _ S).toI)
    have dd := diff_levelN g no mfx cov gc gc' (by omega) ihL
    refine ⟨B + 1 + 1, max (max Ke Kf) (K + 15) + 5, by omega, fun S => OptAt.mk3 ((ui S).restrict id id id
      (Nat.le_refl _)) ((ii S).restrict id id id ?_) ((dd S).restrict id id id ?_)⟩
    · have := Nat.le_max_left Ke Kf; omega
    · have := Nat.le_max_left Ke Kf; omega

end

/-! Optimized differences of the depth-0 types under the deep invariant, whose map literals hold basic types and nodes:
their map differences climb along the nested types whose map literals only hold the top and empty types. -/

section
variable {Fn : Term → Prop} {Nd L : List Term} {N K₀ c₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X) (cov : GroupCovers Nd)
  (fo : FnOk Fn Nd L N exp c₀)
include g no mfx cov fo

/-- The leveled operations of the nested types whose map literals only hold the top and empty types: a family of
classes, from the basic types and nodes up, whose optimized operations climb one class, for any number of levels, with
their values in any class of types deep enough. -/
theorem tdn_levels (M : Nat) : ∃ C₀ Kl, ∃ F : Nat → Term → Prop, (∀ {i a}, F i a → F (i + 1) a) ∧
    (∀ i, F i (.atom "term")) ∧ (∀ i, F i (.map [])) ∧ (∀ {a}, E0 Nd L N a → F 0 a) ∧
    ∀ C, C₀ ≤ C → (∀ {i a}, F i a → TD Fn Nd L N C a) ∧
      ∀ S, LevelOpsC F GW (gdw (TD Fn Nd L N C) Nd exp) Kl M S := by
  have h := tdn_opt_total g no mfx cov
  let Bf : Nat → Nat := fun d => (h d).choose
  let Kf : Nat → Nat := fun d => (h d).choose_spec.choose
  have hle : ∀ d, d ≤ Bf d := fun d => (h d).choose_spec.choose_spec.1
  have hops : ∀ d S, OptAt (TDN Nd L N d) (TDN Nd L N d) (TDN Nd L N (Bf d)) GW (gdw (TDN Nd L N (Bf d)) Nd exp)
      (Kf d) S := fun d => (h d).choose_spec.choose_spec.2
  let lv : Nat → Nat := fun i => Nat.rec 0 (fun _ b => Bf b) i
  have lv_succ : ∀ i, lv (i + 1) = Bf (lv i) := fun _ => rfl
  have lv_step : ∀ i, lv i ≤ lv (i + 1) := fun i => by rw [lv_succ]; exact hle _
  have lv_mono : ∀ {i j}, i ≤ j → lv i ≤ lv j := fun {i j} le => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => exact Nat.le_trans (ih (by omega)) (lv_step _)
  let km : Nat → Nat := fun i => Nat.rec 0 (fun j acc => max acc (Kf (lv j))) i
  have km_le : ∀ {i j}, i < j → Kf (lv i) ≤ km j := fun {i j} lt => by
    induction j with
    | zero => omega
    | succ j ih =>
      show Kf (lv i) ≤ max (km j) (Kf (lv j))
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
      · exact Nat.le_trans (ih lt) (Nat.le_max_left _ _)
      · exact Nat.le_max_right _ _
  refine ⟨max (lv M) c₀, km M, fun i => TDN Nd L N (lv (min i M)), fun {i a} h => tdn_mono (lv_mono (by omega)) h,
    fun _ => tdn_term, fun _ => e0_tdn e0_none, fun h => e0_tdn h, fun C hC => ⟨fun h => ?_, fun S i hi => ?_⟩⟩
  · exact td_mono (Nat.le_trans (lv_mono (Nat.min_le_right _ _)) (by omega)) (td_monoF fo.ftop (tdn_td h))
  · have e₁ : min i M = i := Nat.min_eq_left (by omega)
    have e₂ : min (i + 1) M = i + 1 := Nat.min_eq_left (by omega)
    show OptDAt (TDN Nd L N (lv (min i M))) (TDN Nd L N (lv (min i M))) (TDN Nd L N (lv (min (i + 1) M))) GW _ _ S ∧
      OptIAt (TDN Nd L N (lv (min i M))) (TDN Nd L N (lv (min i M))) (TDN Nd L N (lv (min (i + 1) M))) GW _ _ S ∧
      OptUAt (TDN Nd L N (lv (min i M))) (TDN Nd L N (lv (min i M))) (TDN Nd L N (lv (min (i + 1) M))) GW _ _ S
    rw [e₁, e₂, lv_succ]
    obtain ⟨K₁, gc₁⟩ := tdn_gclass g no mfx (Bf (lv i))
    obtain ⟨K₂, gc₂⟩ := fo.gc C (by omega)
    have sub : ∀ {x}, TDN Nd L N (Bf (lv i)) x → TD Fn Nd L N C x := fun h =>
      td_mono (Nat.le_trans (by rw [← lv_succ]; exact lv_mono (show i + 1 ≤ M by omega)) (by omega))
        (td_monoF fo.ftop (tdn_td h))
    have oa := (optAt_den gc₁ gc₂ sub (fun h => tdn_mono (hle _) h) id (hops (lv i) S)).restrict id id id
      (km_le hi)
    exact ⟨oa.toD, oa.toI, oa.toU⟩

omit g mfx cov fo in
/-- Depth-0 types under the deep invariant hold basic types and nodes, and their map fields have at most as many
literals as the literals of the group, and one more. -/
theorem tdh0_xcl {a : Term} (ha : TDHF Fn Nd L N 0 a) : XCL Fn Nd (E0 Nd L N) (L.length + 1) a := by
  refine ⟨td0_xc ha.1, fun M e z hz => ?_⟩
  subst e
  rcases td0_xc ha.1 with h | h | ⟨M', e, sM⟩
  · cases h
  · obtain ⟨k, x, S, e⟩ := no.shape _ h; cases e
  · simp only [Term.map.injEq] at e; subst e
    exact hashD_mfield_lits (fieldC_map (sM.fields _ z hz)) (hashD_mapLookup (hashD_map.mp ha.2) hz)

/-- Optimized differences of the depth-0 types under the deep invariant (whose map literals may hold basic types and
nodes) run at every seen set, from some call depth, and give types of some depth holding the difference of their
values. -/
theorem tdh0_opt_diff : ∃ B Ke, c₀ ≤ B ∧ ∀ S,
    OptDAt (TDHF Fn Nd L N 0) (TDHF Fn Nd L N 0) (TD Fn Nd L N B) GW (gdw (TD Fn Nd L N B) Nd exp) Ke S := by
  obtain ⟨C₁, Kl, F, monoF, fT, fN, inF, lev⟩ := tdn_levels g no mfx cov fo (mapClimb (L.length + 1) (L.length + 1))
  obtain ⟨B₀, Ke₀, hB₀, h₀⟩ := opt_totalF g no mfx fo cov
  let C := max C₁ B₀
  obtain ⟨incF, ops⟩ := lev C (Nat.le_max_left _ _)
  obtain ⟨K₀', gc₀⟩ := fo.gc B₀ hB₀
  obtain ⟨K, gc⟩ := fo.gc C (by omega)
  obtain ⟨K', gc'⟩ := fo.gc (C + 1) (by omega)
  have oa : ∀ S, OptAt (E0 Nd L N) (E0 Nd L N) (TD Fn Nd L N C) GW (gdw (TD Fn Nd L N C) Nd exp) Ke₀ S :=
    fun S => ((h₀ S).restrict (fun h => e0_om h) (fun h => e0_om h) id (Nat.le_refl _)).liftG gc₀ gc
      (fun h => td_mono (Nat.le_max_right _ _) h) (fun h => e0_td h) (fun h => e0_td h)
  let Ke := max (max Ke₀ Kl) (K + 15)
  refine ⟨C + 1, Ke + 5, by omega, fun S => ⟨fun {a b} pa pb => ?_⟩⟩
  have ef := (fo.ob g no (by omega) gc).mono (Nat.le_max_right (max Ke₀ Kl) (K + 15))
  have oa' := fun S => (oa S).restrict id id id
    (Nat.le_trans (Nat.le_max_left Ke₀ Kl) (Nat.le_max_left _ (K + 15)))
  have ops' := fun S => (ops S).fuel (Nat.le_trans (Nat.le_max_right Ke₀ Kl) (Nat.le_max_left _ (K + 15)))
  have ty : ∀ {a}, TDHF Fn Nd L N 0 a → TD Fn Nd L N C a := fun h => td_mono (Nat.zero_le _) h.1
  obtain ⟨c, hc, -, run, sem⟩ := xcl_opt_diffU g no mfx (Ein := E0 Nd L N) id gc ef (by omega) (fun h => e0_td h)
    incF monoF fT fN inF (Nat.le_refl _) oa' ops' (tdh0_xcl no pa) (tdh0_xcl no pb)
    (ty pa) (ty pb) S
  have sub : ∀ {x}, TD Fn Nd L N C x → TD Fn Nd L N (C + 1) x := fun h => Or.inl h
  refine ⟨c, (resc_up gc gc' hc).1, run, fun w => ?_⟩
  rw [(resc_up gc gc' hc).2, sem, gdw_transferA gc gc' sub (ty pa) w, gdw_transferA gc gc' sub (ty pb) w]

/-- Optimized unions, intersections and differences of the depth-0 types under the deep invariant (the top type, the
nodes, and maps whose tuple, list and map literals hold basic types and nodes) run at every seen set, from some call
depth, and give types of some depth holding the union, intersection or difference of their values. -/
theorem tdh0_opt_total : ∃ B Ke, c₀ ≤ B ∧ ∀ S,
    OptAt (TDHF Fn Nd L N 0) (TDHF Fn Nd L N 0) (TD Fn Nd L N B) GW (gdw (TD Fn Nd L N B) Nd exp) Ke S := by
  obtain ⟨Bu, Ku, hBu, hu⟩ := td_opt_union g no fo mfx cov 0
  obtain ⟨Bi, Ki, hBi, hi⟩ := td_opt_inter g no mfx fo cov 0
  obtain ⟨Bd, Kd, hBd, hd⟩ := tdh0_opt_diff g no mfx cov fo
  let B := max (max Bu Bi) Bd
  obtain ⟨K, gc⟩ := fo.gc B (by omega)
  obtain ⟨Ku', gcu⟩ := fo.gc Bu (by omega)
  obtain ⟨Ki', gci⟩ := fo.gc Bi (by omega)
  obtain ⟨Kd', gcd⟩ := fo.gc Bd hBd
  have h0 : ∀ {a}, TDHF Fn Nd L N 0 a → TD Fn Nd L N 0 a := fun h => h.1
  refine ⟨B, max (max Ku Ki) Kd, by omega, fun S => OptAt.mk3 ?_ ?_ ?_⟩
  · exact ((hu S).liftG gcu gc (fun h => td_mono (by omega) h) (fun h => td_mono (Nat.zero_le _) h)).restrict h0 h0 id
      (by omega)
  · exact ((hi S).liftG gci gc (fun h => td_mono (by omega) h) (fun h => td_mono (Nat.zero_le _) h)).restrict h0 h0 id
      (by omega)
  · exact ((hd S).liftG gcd gc (fun h => td_mono (by omega) h) (fun h => td_mono (Nat.zero_le _) h.1)).restrict id id id
      (by omega)

end

/-! The optimized operations of the hashed nested types of every depth, given the leveled operations of the elements
of their map literals: what remains of the optimized differences is a family of classes for each depth, from the
hashed types of that depth up, whose optimized operations climb one class (as `tdn_levels` gives below depth 0). -/

/-- Leveled operations above the hashed nested types of depth `d`: for any number of levels, a family of classes from
the hashed types of depth `d` up, whose optimized operations climb one class, with their values in any class of types
deep enough. -/
def TDHLevels (Fn : Term → Prop) (Nd L : List Term) (N : Nat) (exp : Term → Term) (d : Nat) : Prop :=
  ∀ M, ∃ C₀ Kl, ∃ F : Nat → Term → Prop, (∀ {i a}, F i a → F (i + 1) a) ∧
    (∀ i, F i (.atom "term")) ∧ (∀ i, F i (.map [])) ∧ (∀ {a}, TDHF Fn Nd L N d a → F 0 a) ∧
    ∀ C, C₀ ≤ C → (∀ {i a}, F i a → TD Fn Nd L N C a) ∧
      ∀ S, LevelOpsC F GW (gdw (TD Fn Nd L N C) Nd exp) Kl M S

section
variable {Fn : Term → Prop} {Nd L : List Term} {N K₀ c₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X) (cov : GroupCovers Nd)
  (fo : FnOk Fn Nd L N exp c₀)
include g no mfx cov fo

/-- Optimized unions, intersections and differences of the hashed nested types of every depth run at every seen set,
from some call depth, and give types of some depth holding the union, intersection or difference of their values,
given leveled operations above the hashed types of every depth. -/
theorem tdh_opt_total_of (lev : ∀ d, TDHLevels Fn Nd L N exp d) : ∀ d, ∃ B Ke, d ≤ B ∧ c₀ ≤ B ∧ ∀ S,
    OptAt (TDHF Fn Nd L N d) (TDHF Fn Nd L N d) (TD Fn Nd L N B) GW (gdw (TD Fn Nd L N B) Nd exp) Ke S
  | 0 => let ⟨B, Ke, hB, h⟩ := tdh0_opt_total g no mfx cov fo; ⟨B, Ke, Nat.zero_le _, hB, h⟩
  | d + 1 => by
    obtain ⟨B, Ke, hB, hcB, ih⟩ := tdh_opt_total_of lev d
    obtain ⟨C₀, Kl, F, monoF, fT, fN, inF, levF⟩ := lev d (mapClimb (L.length + 1) (L.length + 1))
    let C := max (max C₀ B) (d + 1)
    obtain ⟨incF, ops⟩ := levF C (by omega)
    obtain ⟨KB, gcB⟩ := fo.gc B hcB
    obtain ⟨K, gc⟩ := fo.gc C (by omega)
    obtain ⟨K', gc'⟩ := fo.gc (C + 1) (by omega)
    have oa : ∀ S, OptAt (TDHF Fn Nd L N d) (TDHF Fn Nd L N d) (TD Fn Nd L N C) GW (gdw (TD Fn Nd L N C) Nd exp)
        (max Ke Kl) S :=
      fun S => ((ih S).liftG gcB gc (fun h => td_mono (by omega) h) (fun h => td_mono hB h.1)
        (fun h => td_mono hB h.1)).restrict id id id (Nat.le_max_left _ _)
    have dd := diff_level_map g no mfx fo (by omega : c₀ ≤ C) gc gc' (by omega) incF monoF fT fN inF oa
      (fun S => (ops S).fuel (Nat.le_max_right Ke Kl))
    obtain ⟨Bu, Ku, hBu, hu⟩ := td_opt_union g no fo mfx cov (d + 1)
    obtain ⟨Bi, Ki, hBi, hi⟩ := td_opt_inter g no mfx fo cov (d + 1)
    let B' := max (max Bu Bi) (C + 1)
    obtain ⟨K₂, gc₂⟩ := fo.gc B' (by omega)
    obtain ⟨Ku', gcu⟩ := fo.gc Bu (by omega)
    obtain ⟨Ki', gci⟩ := fo.gc Bi (by omega)
    have h1 : ∀ {a}, TDHF Fn Nd L N (d + 1) a → TD Fn Nd L N (d + 1) a := fun h => h.1
    refine ⟨B', max (max Ku Ki) (max (max Ke Kl) (K + 15) + 5), by omega, by omega, fun S => OptAt.mk3 ?_ ?_ ?_⟩
    · exact ((hu S).liftG gcu gc₂ (fun h => td_mono (by omega) h) (fun h => td_mono (by omega) h)).restrict h1 h1 id
        (by omega)
    · exact ((hi S).liftG gci gc₂ (fun h => td_mono (by omega) h) (fun h => td_mono (by omega) h)).restrict h1 h1 id
        (by omega)
    · exact ((dd S).liftG gc' gc₂ (fun h => td_mono (by omega) h) (fun h => td_mono (by omega) h.1)).restrict id id id
        (by omega)

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Bounds on the literals of the results of the optimized unions and intersections of map fields: they keep the
literals of their operands, but for literals they build from a pair of leaves, one per pair. -/

/-- The literals of `r` are among those of `x` and `y`, or `r` is a single leaf. -/
def KeepL (x y r : Term) : Prop :=
  (∀ ok : Term → Prop, OField ok x → OField ok y → OField ok r) ∨ ∃ (k : Int) (tg f : Term), r = .tuple #[.integer k, tg, f]

theorem litsLe_ofield {n : Nat} {x : Term} (h : LitsLe n x) : ∃ U : List Term, U.length ≤ n ∧ OField (· ∈ U) x :=
  let ⟨U, l, w⟩ := h; ⟨U, l, Or.inr w⟩

theorem ofield_litsLe {U : List Term} {x : Term} (h : OField (· ∈ U) x) : LitsLe (U.length + 1) x := by
  rcases h with ⟨k, rfl⟩ | w
  · exact (litsLe_leaf _ _ _).mono (by omega)
  · exact ⟨U, by omega, w⟩

theorem KeepL.lits {x y r : Term} (h : KeepL x y r) {nx ny : Nat} (lx : LitsLe nx x) (ly : LitsLe ny y) :
    LitsLe (nx + ny + 1) r := by
  rcases h with k | ⟨k, tg, f, rfl⟩
  · obtain ⟨U, lU, oU⟩ := litsLe_ofield lx
    obtain ⟨V, lV, oV⟩ := litsLe_ofield ly
    have := ofield_litsLe (k (· ∈ U ++ V) (OField.mono (fun _ h => List.mem_append_left _ h) oU)
      (OField.mono (fun _ h => List.mem_append_right _ h) oV))
    exact this.mono (by simp; omega)
  · exact (litsLe_leaf _ _ _).mono (by omega)

variable {E Ein : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

theorem opt_map_union_lits (ef : OptBase E V den K) (inc : ∀ {a}, Ein a → E a) {m : Nat} (hm : K + 2 ≤ m)
    {x y : Term} (hx₀ : MField Ein x) (hy₀ : MField Ein y) (S : List (Term × Term))
    (oe : OptSeen (OptUAt Ein Ein E V den K) S "map_union" (MLit Ein) (MLit Ein)) :
    ∃ r, Elixir.Module.Types.Descr.«opt_map_union/3» (D m) x y (.map S) = .ok r ∧ MField E r ∧
      KeepL x y r ∧
      ∀ w, denMF E den r w = (denMF E den x w || denMF E den y w) := by
  have up : ∀ t, MLit Ein t → MLit E t := fun _ => MLit.mono fun _ => inc
  have hx : MField E x := OField.mono up hx₀
  have hy : MField E y := OField.mono up hy₀
  obtain ⟨r₀, run₀, f₀, k₀, sem₀⟩ := map_union_field hx hy
  by_cases leaves : (∃ a b c, x = .tuple #[a, b, c]) ∧ (∃ a b c, y = .tuple #[a, b, c])
  · obtain ⟨⟨a₁, b₁, c₁, rfl⟩, ⟨a₂, b₂, c₂, rfl⟩⟩ := leaves
    obtain ⟨k₁, l₁, rfl, rfl, g₁₀, s₁₀, el₁⟩ := leafE hx₀
    obtain ⟨k₂, l₂, rfl, rfl, g₂₀, s₂₀, el₂⟩ := leafE hy₀
    have g₁ := TagV.mono (fun _ => inc) g₁₀
    have g₂ := TagV.mono (fun _ => inc) g₂₀
    have s₁ := FieldsV.mono (fun _ => inc) s₁₀
    have s₂ := FieldsV.mono (fun _ => inc) s₂₀
    by_cases n₁ : b₁ = .atom "open" ∧ l₁ = []
    · obtain ⟨rfl, rfl⟩ := n₁
      refine ⟨_, by unfold Elixir.Module.Types.Descr.«opt_map_union/3»; rfl, hx, Or.inl fun _ ox _ => ox, fun w => ?_⟩
      have top := denMF_top (E := E) (den := den) (.integer k₁) w
      simp only [fieldsTerm, Term.list, List.map] at top ⊢
      rw [top]; rfl
    by_cases n₂ : b₂ = .atom "open" ∧ l₂ = []
    · obtain ⟨rfl, rfl⟩ := n₂
      refine ⟨_, ?_, hy, Or.inl fun _ _ oy => oy, fun w => ?_⟩
      · unfold Elixir.Module.Types.Descr.«opt_map_union/3»
        split
        · rename_i heq; exact (leaf_not_top n₁ heq).elim
        · simp_all
        · rename_i h; exact (h (.integer k₂) (by simp [fieldsTerm, Term.list])).elim
      · have top := denMF_top (E := E) (den := den) (.integer k₂) w
        simp only [fieldsTerm, Term.list, List.map] at top ⊢
        rw [top]; simp
    have w₁ : Bdd (MLit E) (.tuple #[.integer k₁, b₁, fieldsTerm l₁]) :=
      hx.resolve_left fun ⟨k, e⟩ => leaf_not_top n₁ e
    have w₂ : Bdd (MLit E) (.tuple #[.integer k₂, b₂, fieldsTerm l₂]) :=
      hy.resolve_left fun ⟨k, e⟩ => leaf_not_top n₂ e
    by_cases same : compareExact (fuel (.tuple #[.integer k₂, b₂, fieldsTerm l₂]) (.tuple #[.integer k₁, b₁, fieldsTerm l₁])) (.tuple #[.integer k₂, b₂, fieldsTerm l₂]) (.tuple #[.integer k₁, b₁, fieldsTerm l₁]) = .eq
    · refine ⟨_, ?_, hx, Or.inl fun _ ox _ => ox, fun w => by rw [denMF_exact hx hy same, Bool.or_self]⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_left (by simpa using same)]
      rfl
    rcases opt_bdd_seen_map S (.atom "map_union") (.tuple #[.integer k₁, b₁, fieldsTerm l₁])
      (.tuple #[.integer k₂, b₂, fieldsTerm l₂]) with seen | ⟨S', ok⟩
    · refine ⟨r₀, ?_, f₀, Or.inl fun ok => k₀ ok, sem₀⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_right (by simpa using same)]
      simp [seen, run₀]
    have d₁ := fun w => denMF_leaf ef (k := k₁) s₁ g₁ w
    have d₂ := fun w => denMF_leaf ef (k := k₂) s₂ g₂ w
    -- leaves with domains are unioned as BDDs
    by_cases atoms : ¬∃ t₁ t₂ : String, b₁ = .atom t₁ ∧ b₂ = .atom t₂
    · refine ⟨r₀, ?_, f₀, Or.inl fun ok => k₀ ok, sem₀⟩
      rw [← run₀, map_union_bdd (not_top_of_ok w₁ mlit_not) (not_top_of_ok w₂ mlit_not)]
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_right (by simpa using same)]
      simp [ok, atoms_guard g₁ g₂ atoms]
    obtain ⟨t₁, t₂, rfl, rfl⟩ := Classical.not_not.mp atoms
    replace g₁ := g₁.of_atom
    replace g₂ := g₂.of_atom
    obtain ⟨st, run, strat⟩ := strat_val ef inc (m := m) (by omega) (field_sub_ok ef (m := m) (by omega)) g₁ g₂ s₁₀ s₂₀
      (fieldsV_elem s₁₀) (fieldsV_elem s₂₀) S'
      (oe _ _ S' (Bdd.leaf_iff.mp (hx₀.resolve_left fun ⟨k, e⟩ => leaf_not_top n₁ e))
        (Bdd.leaf_iff.mp (hy₀.resolve_left fun ⟨k, e⟩ => leaf_not_top n₂ e)) ok)
    rcases strat with ⟨key, v₁, v₂, f, l, rfl, rf, rs, sl, el, sem⟩ | ⟨rfl, sub⟩ | ⟨rfl, sub⟩ | rfl
    · obtain ⟨len, ⟨s, rfl, ls, look⟩, sem⟩ := sem
      obtain ⟨k, hk, key⟩ := leaf_new_key t₁ g₁ (l.map fun e => .tuple #[e.1, e.2])
      have nt : ¬(Term.atom t₁ = .atom "open" ∧ l = []) := by
        rintro ⟨-, rfl⟩
        cases l₁ with
        | nil => simp [mapLookup] at ls
        | cons _ _ => simp at len
      refine ⟨.tuple #[.integer k, .atom t₁, fieldsTerm l], ?_, leaf_field (TagV.atom g₁) sl key,
        Or.inr ⟨k, _, _, rfl⟩, fun w => ?_⟩
      · unfold Elixir.Module.Types.Descr.«opt_map_union/3»
        split
        · rename_i heq; exact (leaf_not_top n₁ heq).elim
        · rename_i heq _; exact (leaf_not_top n₂ heq).elim
        simp only [leaf_guard]
        rw [ite_eq_right (by simpa using same)]
        have hk' : Elixir.Module.Types.Descr.«bdd_leaf_new/2» (.atom t₁) (fieldsTerm l) =
            .ok (.tuple #[.integer k, .atom t₁, fieldsTerm l]) := hk
        simp [ok, run, Erlang.erlang.«is_atom/1», Lynx.Except.andAlso, rf, rs, hk']
      · apply Bool.eq_iff_iff.mpr
        rw [Bool.or_eq_true, denMF_leaf ef sl (TagV.atom g₁) w, d₁, d₂]
        exact sem w
    · refine ⟨_, ?_, hy, Or.inl fun _ _ oy => oy, fun w => ?_⟩
      · unfold Elixir.Module.Types.Descr.«opt_map_union/3»
        split
        · rename_i heq; exact (leaf_not_top n₁ heq).elim
        · rename_i heq _; exact (leaf_not_top n₂ heq).elim
        simp only [leaf_guard]
        rw [ite_eq_right (by simpa using same)]
        simp [ok, run, Erlang.erlang.«is_atom/1», Lynx.Except.andAlso]
      · apply Bool.eq_iff_iff.mpr
        rw [Bool.or_eq_true, d₁, d₂]
        exact ⟨Or.inr, fun h => h.elim (sub w) id⟩
    · refine ⟨_, ?_, hx, Or.inl fun _ ox _ => ox, fun w => ?_⟩
      · unfold Elixir.Module.Types.Descr.«opt_map_union/3»
        split
        · rename_i heq; exact (leaf_not_top n₁ heq).elim
        · rename_i heq _; exact (leaf_not_top n₂ heq).elim
        simp only [leaf_guard]
        rw [ite_eq_right (by simpa using same)]
        simp [ok, run, Erlang.erlang.«is_atom/1», Lynx.Except.andAlso]
      · apply Bool.eq_iff_iff.mpr
        rw [Bool.or_eq_true, d₁, d₂]
        exact ⟨Or.inl, fun h => h.elim id (sub w)⟩
    · obtain ⟨r, hr, okr, semr⟩ := union_ok w₁ w₂
      refine ⟨r, ?_, Or.inr (okr _ w₁ w₂), Or.inl fun ok ox oy => ?_, fun w => ?_⟩
      · unfold Elixir.Module.Types.Descr.«opt_map_union/3»
        split
        · rename_i heq; exact (leaf_not_top n₁ heq).elim
        · rename_i heq _; exact (leaf_not_top n₂ heq).elim
        simp only [leaf_guard]
        rw [ite_eq_right (by simpa using same)]
        simp [ok, run, Erlang.erlang.«is_atom/1», Lynx.Except.andAlso, hr]
      · rcases ox with ⟨k', e⟩ | ox
        · exact absurd e (leaf_not_top n₁)
        rcases oy with ⟨k', e⟩ | oy
        · exact absurd e (leaf_not_top n₂)
        exact Or.inr (okr _ ox oy)
      · rw [denMF_bdd (okr _ w₁ w₂), denMF_bdd w₁, denMF_bdd w₂, semr _ (valM_resp w)]
  -- A leaf and a node: the node is walked to unite the leaf into it.
  have walk : ∀ {a b : Term}, MField E a → Bdd (MLit E) b → (∃ (k : Int) (tg f : Term), a = .tuple #[.integer k, tg, f]) →
      (∃ h lit c u e, b = .tuple #[h, lit, c, u, e]) →
      (∃ r, Elixir.Module.Types.Descr.«opt_map_union/3» (D m) a b (.map S) = .ok r ∧ MField E r ∧
        KeepL a b r ∧
        ∀ w, denMF E den r w = (denMF E den a w || denMF E den b w)) ∧
      (∃ r, Elixir.Module.Types.Descr.«opt_map_union/3» (D m) b a (.map S) = .ok r ∧ MField E r ∧
        KeepL b a r ∧
        ∀ w, denMF E den r w = (denMF E den b w || denMF E den a w)) := by
    rintro a b ha wb ⟨k, tag, f, rfl⟩ ⟨h, lit, c, u, e, rfl⟩
    obtain ⟨k, l₁, ek, rfl, g₁, s₁, el₁⟩ := leafE ha
    cases ek
    by_cases n₁ : tag = .atom "open" ∧ l₁ = []
    · obtain ⟨rfl, rfl⟩ := n₁
      have top := fun w => denMF_top (E := E) (den := den) (.integer k) w
      simp only [fieldsTerm, Term.list, List.map] at top ha ⊢
      refine ⟨⟨_, by unfold Elixir.Module.Types.Descr.«opt_map_union/3»; rfl, ha, Or.inl fun _ oa _ => oa,
        fun w => by rw [top]; rfl⟩, ⟨_, ?_, ha, Or.inl fun _ _ oa => oa, fun w => by rw [top]; simp⟩⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · exfalso; simp_all
      · simp_all [pure, Except.pure]
      · rename_i h₂; exact (h₂ _ rfl).elim
    have wa : Bdd (MLit E) (.tuple #[.integer k, tag, fieldsTerm l₁]) :=
      ha.resolve_left fun ⟨k, e⟩ => leaf_not_top n₁ e
    have ma := Bdd.leaf_iff.mp wa
    obtain ⟨r, run, keep, sem⟩ := union_leaf_spec (d := D m)
      (fn := .function false "Elixir.Module.Types.Descr" "opt_map_union_leaf" 2 #[]) (Q := MLit E)
      (R := fun ρ => ∃ w, ρ = valM E den w) (fun ρ ⟨w, e⟩ => e ▸ valM_resp w) ⟨k, _, _, rfl⟩
      (fun a' ma' la' => map_union_leaf_spec ef (by omega) ma a' ma' la') _ _ wb (fun _ h => h)
    have wr := keep _ wb ma
    have ok_r : ∀ ok : Term → Prop, OField ok (.tuple #[.integer k, tag, fieldsTerm l₁]) →
        OField ok (.tuple #[h, lit, c, u, e]) → OField ok r := by
      intro ok oa ob
      rcases oa with ⟨k', e'⟩ | oa
      · exact absurd e' (leaf_not_top n₁)
      rcases ob with ⟨k', e'⟩ | ob
      · simp at e'
      exact Or.inr (keep ok ob (Bdd.leaf_iff.mp oa))
    have sem_r : ∀ w, denMF E den r w = (denMF E den (.tuple #[h, lit, c, u, e]) w ||
        denMF E den (.tuple #[.integer k, tag, fieldsTerm l₁]) w) := fun w => by
      rw [denMF_bdd wr, sem _ ⟨w, rfl⟩, denMF_bdd wb, denMF_bdd wa, eval_leaf]
    exact ⟨⟨r, by rw [opt_map_union_leaf_node _ (fun _ => leaf_not_top n₁)]; exact run, Or.inr wr,
        Or.inl fun ok oa ob => ok_r ok oa ob, fun w => by rw [sem_r, Bool.or_comm]⟩,
      ⟨r, by rw [opt_map_union_node_leaf _ (fun _ => leaf_not_top n₁)]; exact run, Or.inr wr,
        Or.inl fun ok ob oa => ok_r ok oa ob, sem_r⟩⟩
  by_cases ln : (∃ (k : Int) (tg f : Term), x = .tuple #[.integer k, tg, f]) ∧ ∃ h lit c u e, y = .tuple #[h, lit, c, u, e]
  · exact (walk hx (hy.resolve_left fun ⟨k, e⟩ => by obtain ⟨h, lit, c, u, e', rfl⟩ := ln.2; simp at e) ln.1 ln.2).1
  by_cases nl : (∃ h lit c u e, x = .tuple #[h, lit, c, u, e]) ∧ ∃ (k : Int) (tg f : Term), y = .tuple #[.integer k, tg, f]
  · exact (walk hy (hx.resolve_left fun ⟨k, e⟩ => by obtain ⟨h, lit, c, u, e', rfl⟩ := nl.1; simp at e) nl.2 nl.1).2
  -- Anything else is a plain union.
  have leafI : ∀ {z : Term}, MField E z → (∃ a b c, z = .tuple #[a, b, c]) → ∃ (k : Int) (tg f : Term), z = .tuple #[.integer k, tg, f] := by
    rintro z hz ⟨a, b, c, rfl⟩
    obtain ⟨k, l, rfl, -⟩ := leafE hz
    exact ⟨k, b, c, rfl⟩
  refine ⟨r₀, ?_, f₀, Or.inl fun ok => k₀ ok, sem₀⟩
  rw [opt_map_union_fallback _ _ _ _ (by
      by_cases h : ∃ a b c, x = .tuple #[a, b, c]
      · exact Or.inr fun a b c e => leaves ⟨h, a, b, c, e⟩
      · exact Or.inl fun a b c e => h ⟨a, b, c, e⟩) (by
      by_cases h : ∃ a b c, x = .tuple #[a, b, c]
      · exact Or.inr fun a b c e f ey => ln ⟨leafI hx h, a, b, c, e, f, ey⟩
      · exact Or.inl fun a b c e => h ⟨a, b, c, e⟩) (by
      by_cases h : ∃ a b c, y = .tuple #[a, b, c]
      · exact Or.inl fun a b c e f ex => nl ⟨⟨a, b, c, e, f, ex⟩, leafI hy h⟩
      · exact Or.inr fun a b c e => h ⟨a, b, c, e⟩)]
  exact run₀


/-- The results of a function on the literals of a list have their literals in one list. -/
theorem lits_collect {c : Nat} {P : Term → Prop} {Q : Term → Term → Prop} :
    ∀ U : List Term, (∀ a ∈ U, P a → ∃ r, Q a r ∧ LitsLe c r) →
      ∃ W : List Term, W.length ≤ c * U.length ∧ ∀ a ∈ U, P a → ∃ r, Q a r ∧ Bdd (· ∈ W) r
  | [], _ => ⟨[], by simp, fun a h => by simp at h⟩
  | a :: U, h => by
    obtain ⟨W, lW, hW⟩ := lits_collect U (fun b hb pb => h b (List.mem_cons_of_mem _ hb) pb)
    by_cases pa : P a
    · obtain ⟨r, q, V, lV, wV⟩ := h a (List.mem_cons_self ..) pa
      refine ⟨V ++ W, by simp only [List.length_append, List.length_cons, Nat.mul_succ]; omega, fun b hb pb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨r, q, wV.mono fun _ h => List.mem_append_left _ h⟩
      · obtain ⟨r', q', w'⟩ := hW b hb pb
        exact ⟨r', q', w'.mono fun _ h => List.mem_append_right _ h⟩
    · refine ⟨W, by simp only [List.length_cons, Nat.mul_succ]; omega, fun b hb pb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd pb pa
      · exact hW b hb pb

/-- Optimized intersections of two map leaves have at most two literals. -/
theorem leaf_inter_lits (ef : OptBase E V den K) (inc : ∀ {a}, Ein a → E a) (tin : Ein (.atom "term"))
    (nin : Ein (.map [])) {m : Nat} (hm : K + 2 ≤ m) {k₁ k₂ : Int} {a₁ b₁ a₂ b₂ : Term}
    (lx₀ : MLit Ein (.tuple #[.integer k₁, a₁, b₁])) (ly₀ : MLit Ein (.tuple #[.integer k₂, a₂, b₂]))
    (S : List (Term × Term)) (oe : OptSeen (OptIAt Ein Ein E V den K) S "map_intersection" (MLit Ein) (MLit Ein)) :
    ∃ r, Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) (.tuple #[.integer k₁, a₁, b₁])
        (.tuple #[.integer k₂, a₂, b₂]) (.map S) = .ok r ∧ LitsLe 2 r := by
  have lx := MLit.mono (fun _ => inc) lx₀
  have ly := MLit.mono (fun _ => inc) ly₀
  obtain ⟨l₁, rfl, g₁₀, s₁₀, n₁, -, c₁⟩ := mlit_leaf lx₀
  obtain ⟨l₂, rfl, g₂₀, s₂₀, n₂, -, c₂⟩ := mlit_leaf ly₀
  by_cases same : compareExact (fuel (.tuple #[.integer k₂, a₂, fieldsTerm l₂]) (.tuple #[.integer k₁, a₁, fieldsTerm l₁])) (.tuple #[.integer k₂, a₂, fieldsTerm l₂]) (.tuple #[.integer k₁, a₁, fieldsTerm l₁]) = .eq
  · exact ⟨_, opt_map_inter_sameG n₁ n₂ same, (litsLe_leaf _ _ _).mono (by omega)⟩
  rcases opt_bdd_seen_map S (.atom "map_intersection") (.tuple #[.integer k₁, a₁, fieldsTerm l₁])
      (.tuple #[.integer k₂, a₂, fieldsTerm l₂]) with seen | ⟨S', ok⟩
  · have wx := Bdd.leaf_iff.mpr lx
    have wy := Bdd.leaf_iff.mpr ly
    obtain ⟨r, hr, keep, -⟩ := inter_ok wx wy
    exact ⟨r, by rw [(opt_map_inter_leavesG n₁ n₂ same).1 seen, map_intersection_bdd (not_top_of_ok wx mlit_not)
      (not_top_of_ok wy mlit_not), hr], litsLe_op (fun ok => keep ok) (litsLe_leaf _ _ _) (litsLe_leaf _ _ _)⟩
  rw [(opt_map_inter_leavesG n₁ n₂ same).2 _ ok]
  rcases literal_valI ef.mopsE ef.mdopsE ef.msemZ.sound (Kf := K + 1) (show K + 1 + 1 ≤ m by omega) (by omega)
    inc tin nin (opt_ifun S' (oe _ _ S' lx₀ ly₀ ok)) (S := []) rfl g₁₀ g₂₀ s₁₀ s₂₀ with ⟨tR, l, run, gR, sl, sem⟩ | ⟨disj, run⟩
  · obtain ⟨k, hk, key⟩ := leaf_new_keyM gR (l.map fun e => .tuple #[e.1, e.2])
    have hk' : Elixir.Module.Types.Descr.«bdd_leaf_new/2» tR (fieldsTerm l) =
        .ok (.tuple #[.integer k, tR, fieldsTerm l]) := hk
    refine ⟨.tuple #[.integer k, tR, fieldsTerm l], ?_, (litsLe_leaf _ _ _).mono (by omega)⟩
    simp only [optMapIFun] at run
    simp [Elixir.Module.Types.Descr.«opt_map_leaf_intersection/3», run, hk']
  · refine ⟨.atom "bdd_bot", ?_, litsLe_bot.mono (Nat.zero_le _)⟩
    simp only [optMapIFun] at run
    simp [Elixir.Module.Types.Descr.«opt_map_leaf_intersection/3», run, Lynx.Except.tryWith,
      Lynx.Exception.classTerm, Lynx.Exception.reason]

/-- Pushing an open map literal below closed literals keeps the literals of both. -/
theorem push_lits (ef : OptBase E V den K) {m : Nat} (hm : K + 1 ≤ m) {H : Int} {lo : List (Term × Term)}
    (hL : MLit E (.tuple #[.integer H, .atom "open", fieldsTerm lo])) (hH : 0 ≤ H) {b : Term} (wb : Bdd (MLit E) b) :
    ∃ r, Elixir.Module.Types.Descr.«bdd_open_leaf_intersection/3» (D m) b (.tuple #[.integer H, .atom "open", fieldsTerm lo])
        (.function false "Elixir.Module.Types.Descr" "map_closed_subtype_of_open?" 2 #[]) = .ok r ∧
      ∀ U : List Term, Bdd (· ∈ U) b → Bdd (· ∈ .tuple #[.integer H, .atom "open", fieldsTerm lo] :: U) r := by
  obtain ⟨n, rfl, hn⟩ := succ_of_le hm
  have so : FieldsV E lo := by
    obtain ⟨⟨_, _, l', e, -, sl'⟩, -⟩ := hL
    obtain ⟨-, -, e₂⟩ := tuple3_eq e
    rwa [fieldsTerm_inj e₂]
  have gen := open_leaf_ok (Val := fun ρ => ∃ w, ρ = valM E den w) (fun ρ ⟨w, e⟩ => e ▸ valM_resp w)
    (ok := MLit E) (d := D (n + 1)) hL
    (fun k cl h => by
      obtain ⟨l, -, -, -, -, -, kc⟩ := mlit_leaf h
      exact closed_lt_openM (kc rfl) hH cl _)
    (fun k cl h => by
      obtain ⟨⟨k', tag, l, e, -, sl⟩, -⟩ := h
      obtain ⟨-, e₁, e₂⟩ := tuple3_eq e
      subst e₂ e₁
      obtain ⟨c, runc, sound⟩ := cso_val ef (m := n) (by omega) _ l _ (Nat.le_refl _) sl so
      refine ⟨c, by
        rw [Erlang.program.«Elixir.Module.Types.Descr:map_closed_subtype_of_open?/2».pure (external := false)]
        exact runc, fun cc ρ ⟨w, hw⟩ hρ => ?_⟩
      subst hw
      have lit : MapLitV E (.tuple #[.integer k, .atom "closed", fieldsTerm l]) := MapLitV.atom (Or.inr rfl) sl
      have ns := nsem_lit.mp ((valM_iff ef.mopsE ef.mdopsE ef.semR lit).mp hρ)
      exact (valM_iff ef.mopsE ef.mdopsE ef.semR hL.1).mpr (nsem_lit.mpr ⟨fun s => sound cc s _ (ns s), fun k i => Or.inl rfl⟩))
  obtain ⟨r, run, -, -⟩ := gen (MLit E) b wb (fun t h => h)
  refine ⟨r, run, fun U wU => ?_⟩
  obtain ⟨r', run', okr', -⟩ := gen (fun t => t ∈ U ∧ MLit E t) b (Bdd.and wU wb) (fun t h => h.2)
  rw [run] at run'
  cases run'
  exact okr' _ (fun t h => List.mem_cons_of_mem _ h.1) (List.mem_cons_self ..)

/-- Optimized intersections of a BDD of map literals with a closed literal have at most three literals per literal of
the BDD, and one more. -/
theorem closed_lits (ef : OptBase E V den K) (inc : ∀ {a}, Ein a → E a) (tin : Ein (.atom "term"))
    (nin : Ein (.map [])) {m : Nat} (hm : K + 3 ≤ m) {k : Int} {l : List (Term × Term)}
    (ll₀ : MLit Ein (.tuple #[.integer k, .atom "closed", fieldsTerm l])) {b : Term} (wb : Bdd (MLit Ein) b)
    (S : List (Term × Term)) (f : Term)
    (hpure : ∀ n a, (D (n + 1)).pure f #[a, .tuple #[.integer k, .atom "closed", fieldsTerm l]] =
      Elixir.Module.Types.Descr.«opt_map_intersection/3» (D n) a (.tuple #[.integer k, .atom "closed", fieldsTerm l])
        (.map S))
    (oe : OptSeen (OptIAt Ein Ein E V den K) S "map_intersection" (MLit Ein) (MLit Ein)) :
    ∃ r, Elixir.Module.Types.Descr.«bdd_closed_leaf_intersection/3» (D m) b
        (.tuple #[.integer k, .atom "closed", fieldsTerm l]) f = .ok r ∧
      ∀ n, LitsLe n b → LitsLe (3 * n + 1) r := by
  obtain ⟨r, run, -, -⟩ := closed_map_val ef inc tin nin hm ll₀ wb S f hpure oe
  refine ⟨r, run, fun nb ⟨U, lU, wU⟩ => ?_⟩
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show K + 2 + 1 ≤ m by omega)
  obtain ⟨W, lW, hW⟩ := lits_collect (c := 2) (P := MLit Ein)
    (Q := fun a r => (D (n + 1)).pure f #[a, .tuple #[.integer k, .atom "closed", fieldsTerm l]] = .ok r) U
    (fun a _ ha => by
      have ha₀ := ha
      obtain ⟨⟨k', tag', l'', rfl, -, -⟩, -, -⟩ := ha
      obtain ⟨r, run, lr⟩ := leaf_inter_lits ef inc tin nin (m := n) (by omega) ha₀ ll₀ S oe
      exact ⟨r, by rw [hpure]; exact run, lr⟩)
  let W' := Term.tuple #[.integer k, .atom "closed", fieldsTerm l] :: (U ++ W)
  obtain ⟨r', run', wr', -⟩ := closed_leaf_semI (D (n + 1)) f _ (fun t => t ∈ U ∧ MLit Ein t) (· ∈ W')
    (fun t h => List.mem_cons_of_mem _ (List.mem_append_left _ h.1)) (fun _ => False) (fun _ h => h.elim)
    (List.mem_cons_self ..) ⟨k, _, _, rfl⟩
    (fun a ⟨ma, ha⟩ => by
      obtain ⟨r, q, w⟩ := hW a ma ha
      exact ⟨r, q, w.mono fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h), fun _ h => h.elim⟩)
    _ b (Bdd.and wU wb) (fun t h => h)
  rw [run] at run'
  cases run'
  exact ⟨W', by simp only [W', List.length_cons, List.length_append]; omega, wr'⟩

/-- Optimized intersections of map types have a number of literals bounded by those of their operands. -/
theorem opt_map_inter_lits (ef : OptBase E V den K) (inc : ∀ {a}, Ein a → E a) (tin : Ein (.atom "term"))
    (nin : Ein (.map [])) {m : Nat} (hm : K + 3 ≤ m) {x y : Term} (fx : MField Ein x)
    (fy : MField Ein y) (S : List (Term × Term))
    (oe : OptSeen (OptIAt Ein Ein E V den K) S "map_intersection" (MLit Ein) (MLit Ein)) :
    ∃ r, Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) = .ok r ∧
      ∀ nx ny, LitsLe nx x → LitsLe ny y → LitsLe (3 * (nx + ny) + 3) r := by
  have up : ∀ t, MLit Ein t → MLit E t := fun _ => MLit.mono fun _ => inc
  rcases fx with ⟨k, rfl⟩ | wx
  · exact ⟨y, by unfold Elixir.Module.Types.Descr.«opt_map_intersection/3»; rfl, fun _ _ _ ly => ly.mono (by omega)⟩
  rcases fy with ⟨k, rfl⟩ | wy
  · exact ⟨x, opt_map_inter_top_eqG (not_top_of_ok wx mlit_not), fun _ _ lx _ => lx.mono (by omega)⟩
  have wxE : Bdd (MLit E) x := wx.mono up
  have wyE : Bdd (MLit E) y := wy.mono up
  have tx := not_top_of_ok wx mlit_not
  have ty := not_top_of_ok wy mlit_not
  have plain : Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) =
      Elixir.Module.Types.Descr.«map_intersection/2» x y →
      ∃ r, Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) = .ok r ∧
        ∀ nx ny, LitsLe nx x → LitsLe ny y → LitsLe (3 * (nx + ny) + 3) r := by
    intro e
    obtain ⟨r, hr, keep, -⟩ := inter_ok wxE wyE
    exact ⟨r, by rw [e, map_intersection_bdd (not_top_of_ok wxE mlit_not) (not_top_of_ok wyE mlit_not), hr],
      fun _ _ lx ly => (litsLe_op (fun ok => keep ok) lx ly).mono (by omega)⟩
  have plainEq := fun h3 h4 h5 => plain (opt_map_inter_plain_eqG (d := D m) (S := .map S) tx ty h3 h4 h5)
  have xAtom : ∀ {s : String}, x = .atom s → ∃ r, Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) =
      .ok r ∧ ∀ nx ny, LitsLe nx x → LitsLe ny y → LitsLe (3 * (nx + ny) + 3) r := fun e => by
    subst e
    exact plainEq (fun _ _ _ _ _ _ e _ => by cases e) (fun _ _ _ _ _ _ _ _ _ e _ => by cases e)
      (fun _ _ _ _ _ _ _ _ _ _ e => by cases e)
  have yAtom : ∀ {s : String}, y = .atom s → ∃ r, Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) =
      .ok r ∧ ∀ nx ny, LitsLe nx x → LitsLe ny y → LitsLe (3 * (nx + ny) + 3) r := fun e => by
    subst e
    exact plainEq (fun _ _ _ _ _ _ _ e => by cases e) (fun _ _ _ _ _ _ _ _ _ _ e => by cases e)
      (fun _ _ _ _ _ _ _ _ _ e _ => by cases e)
  rcases wx.shape with ex | ex | ⟨k₁, a₁, b₁, rfl⟩ | ⟨h₁, lit₁, c₁, u₁, d₁, rfl⟩
  · exact xAtom ex
  · exact xAtom ex
  all_goals rcases wy.shape with ey | ey | ⟨k₂, a₂, b₂, rfl⟩ | ⟨h₂, lit₂, c₂, u₂, d₂, rfl⟩
  all_goals try exact yAtom ey
  -- two leaves
  · obtain ⟨r, run, lr⟩ := leaf_inter_lits ef inc tin nin (m := m) (by omega) ((Bdd.leaf_iff).mp wx) ((Bdd.leaf_iff).mp wy) S oe
    exact ⟨r, run, fun _ _ _ _ => lr.mono (by omega)⟩
  -- a leaf and a node
  · have lx := (Bdd.leaf_iff).mp wx
    obtain ⟨l, rfl, g, sl, nl, op, -⟩ := mlit_leaf lx
    rcases g with rfl | rfl | ⟨dl, rfl, -⟩
    · have ne : l ≠ [] := fun e => nl ⟨rfl, e⟩
      obtain ⟨r, hr, kr⟩ := push_lits ef (show K + 1 ≤ m by omega) (up _ lx) (op rfl) wyE
      refine ⟨r, ?_, fun _ _ _ ⟨U, lU, wU⟩ => ⟨_, by simp; omega, kr U wU⟩⟩
      rw [opt_map_inter_push_lG (fun e => ne (fieldsTerm_eq_nil.mp e))]
      exact hr
    · obtain ⟨r, run, lr⟩ := closed_lits ef inc tin nin (m := m) hm lx wy S _ (fun n a => by
        rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_map_intersection/3-fun-0-/2».pure]; rfl) oe
      exact ⟨r, by rw [opt_map_inter_closed_lG]; exact run, fun _ _ _ ly => (lr _ ly).mono (by omega)⟩
    · exact plainEq (fun _ _ _ _ _ _ _ e => by simp at e)
        (fun _ tg _ _ _ _ _ _ htg e _ => by
          obtain ⟨-, e₂, -⟩ := tuple3_eq e
          rcases htg with rfl | rfl <;> simp [fieldsTerm_ne_atom] at e₂)
        (fun _ _ _ _ _ _ _ _ _ _ e => by simp at e)
  -- a node and a leaf
  · have ly := (Bdd.leaf_iff).mp wy
    obtain ⟨l, rfl, g, sl, nl, op, -⟩ := mlit_leaf ly
    rcases g with rfl | rfl | ⟨dl, rfl, -⟩
    · have ne : l ≠ [] := fun e => nl ⟨rfl, e⟩
      obtain ⟨r, hr, kr⟩ := push_lits ef (show K + 1 ≤ m by omega) (up _ ly) (op rfl) wxE
      refine ⟨r, ?_, fun _ _ ⟨U, lU, wU⟩ _ => ⟨_, by simp; omega, kr U wU⟩⟩
      rw [opt_map_inter_push_rG (fun e => ne (fieldsTerm_eq_nil.mp e))]
      exact hr
    · obtain ⟨r, run, lr⟩ := closed_lits ef inc tin nin (m := m) hm ly wx S _ (fun n a => by
        rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_map_intersection/3-fun-1-/2».pure]; rfl) oe
      exact ⟨r, by rw [opt_map_inter_closed_rG]; exact run, fun _ _ lx _ => (lr _ lx).mono (by omega)⟩
    · exact plainEq (fun _ _ _ _ _ _ e _ => by simp at e) (fun _ _ _ _ _ _ _ _ _ e _ => by simp at e)
        (fun _ tg _ _ _ _ _ _ htg e _ => by
          obtain ⟨-, e₂, -⟩ := tuple3_eq e
          rcases htg with rfl | rfl <;> simp [fieldsTerm_ne_atom] at e₂)
  -- two nodes
  · exact plainEq (fun _ _ _ _ _ _ e _ => by simp at e) (fun _ _ _ _ _ _ _ _ _ e _ => by simp at e)
      (fun _ _ _ _ _ _ _ _ _ e _ => by simp at e)

/-- Optimized intersections of map types hold the maps of both, with a number of literals bounded by those of their
operands. -/
theorem opt_map_inter_valL (ef : OptBase E V den K) (inc : ∀ {a}, Ein a → E a) (tin : Ein (.atom "term"))
    (nin : Ein (.map [])) {m : Nat} (hm : K + 3 ≤ m) {x y : Term} (fx : MField Ein x)
    (fy : MField Ein y) (S : List (Term × Term))
    (oe : OptSeen (OptIAt Ein Ein E V den K) S "map_intersection" (MLit Ein) (MLit Ein)) :
    ∃ r, Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) = .ok r ∧ MField E r ∧
      (∀ nx ny, LitsLe nx x → LitsLe ny y → LitsLe (3 * (nx + ny) + 3) r) ∧
      ∀ w, denMF E den r w = (denMF E den x w && denMF E den y w) := by
  obtain ⟨r, run, fr, sem⟩ := opt_map_inter_val ef inc tin nin hm fx fy S oe
  obtain ⟨r', run', lr⟩ := opt_map_inter_lits ef inc tin nin hm fx fy S oe
  rw [run] at run'
  cases run'
  exact ⟨r, run, fr, lr, sem⟩

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Optimized operations of fields whose literals hold elements of a class, with map fields of boundedly many
literals: their results' tuple and list literals hold elements of a second class `R` (where the element operations
land), their map literals hold elements of a class of results, and their map fields have boundedly many literals. The
values come from the operations over the semantic class `Ty`, the classes from the same operations run over `R` (the
results are the same terms). -/

/-- A field of a basic kind is a field over any classes. -/
theorem fieldC_basic {Fn TF LF MF TF' LF' MF' : Term → Prop} {name : String} {x : Term} (h : FieldC Fn TF LF MF name x)
    (nl : name ≠ "list") (nt : name ≠ "tuple") (nm : name ≠ "map") : FieldC Fn TF' LF' MF' name x := by
  rcases h with h | h | h | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact absurd rfl nl
  · exact absurd rfl nt
  · exact absurd rfl nm

theorem fieldC_mfl {Fn TF LF MF : Term → Prop} {n : Nat} {name : String} {x : Term} (h : FieldC Fn TF LF MF name x)
    (lits : name = "map" → LitsLe n x) : FieldC Fn TF LF (fun z => MF z ∧ LitsLe n z) name x := by
  rcases h with h | h | h | h | h | ⟨rfl, m⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, m, lits rfl⟩))))


end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The classes of the literals of the results of the optimized operations of list and map fields, when the
operations of their literal elements land in a class `R` of their own, between the literal elements' class `Ein` and
the semantic class `E` (whose `OptBase` gives the checks the walks run): the literals the walks build hold elements of
`R`, the ones they keep elements of `Ein`. The values of the results come from the operations over `E` (the results
are the same terms); these lemmas only follow the classes. -/

section
variable {E Ein R : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- The facts of list literals over a class inside a semantic class holding the top type. -/
theorem OptBase.baseR (ef : OptBase E V den K) (rE : ∀ {a}, R a → E a) (rT : R (.atom "term")) :
    ElemBase R den :=
  ⟨⟨rT, ef.den_term, fun _ _ _ ha hb e h => ef.litOk.resp _ _ _ (rE ha) (rE hb) e h⟩, fun ha => ef.shape (rE ha)⟩

variable (ef : OptBase E V den K) (inR : ∀ {a}, Ein a → R a) (rE : ∀ {a}, R a → E a) (rT : R (.atom "term"))
include ef inR rE rT

omit inR rT in
/-- Optimized intersections of list literals build literals of the elements' intersections. -/
theorem nl_leaf_interC {m : Nat} (hm : K + 1 ≤ m)
    {k₁ k₂ : Int} {a₁ b₁ a₂ b₂ : Term} (ha₁ : Ein a₁) (hb₁ : Ein b₁) (ha₂ : Ein a₂) (hb₂ : Ein b₂)
    (S : List (Term × Term)) (oa : OptIAt Ein Ein R V den K S) :
    ∃ r, Elixir.Module.Types.Descr.«opt_list_leaf_intersection/3» (D m) (.tuple #[.integer k₁, a₁, b₁])
        (.tuple #[.integer k₂, a₂, b₂]) (.map S) = .ok r ∧ LF R r := by
  obtain ⟨n, rfl, hn⟩ := succ_of_le hm
  obtain ⟨a, ea, ra, -⟩ := oa.opt_inter ha₁ ha₂ hn
  obtain ⟨b, eb, rb, -⟩ := oa.opt_inter hb₁ hb₂ hn
  obtain ⟨xa, runa, -⟩ := nl_empty1 ef (m := n + 1) (by omega) (rE ea)
  obtain ⟨xb, runb, -⟩ := nl_empty1 ef (m := n + 1) (by omega) (rE eb)
  obtain ⟨k, leaf⟩ := nl_leaf_new ef (rE ea) (rE eb)
  have unfold : Elixir.Module.Types.Descr.«opt_list_leaf_intersection/3» (D (n + 1)) (.tuple #[.integer k₁, a₁, b₁])
      (.tuple #[.integer k₂, a₂, b₂]) (.map S) =
      if xa then .ok (.atom "bdd_bot") else if xb then .ok (.atom "bdd_bot")
      else .ok (.tuple #[.integer k, a, b]) := by
    unfold Elixir.Module.Types.Descr.«opt_list_leaf_intersection/3»
    have fa : Lynx.Dispatcher.pure (D (n + 1))
        (.function false "Elixir.Module.Types.Descr" "-opt_list_leaf_intersection/3-fun-0-" 2 #[.map S]) #[a₁, a₂] = .ok a := by
      rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_list_leaf_intersection/3-fun-0-/2».pure]
      simpa [Elixir.Module.Types.Descr.«-opt_list_leaf_intersection/3-fun-0-/3»] using ra
    have fb : Lynx.Dispatcher.pure (D (n + 1))
        (.function false "Elixir.Module.Types.Descr" "-opt_list_leaf_intersection/3-fun-0-" 2 #[.map S]) #[b₁, b₂] = .ok b := by
      rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_list_leaf_intersection/3-fun-0-/2».pure]
      simpa [Elixir.Module.Types.Descr.«-opt_list_leaf_intersection/3-fun-0-/3»] using rb
    cases xa <;> cases xb <;>
      simp [Elixir.Module.Types.Descr.«non_empty_intersection!/3», fa, fb, runa, runb, isMember,
        boolAtom, Lynx.Except.tryWith, Lynx.Exception.classTerm, Lynx.Exception.reason, leaf]
  rw [unfold]
  cases xa
  · cases xb
    · exact ⟨_, rfl, Bdd.leaf_iff.mpr ⟨k, a, b, rfl, ea, eb⟩⟩
    · exact ⟨_, rfl, Bdd.bot⟩
  · exact ⟨_, rfl, Bdd.bot⟩

/-- Optimized intersections of list literals build literals of the elements' intersections, or keep literals. -/
theorem nl_oi_leaves_valC {P : Term → Prop}
    (hP : ∀ {t}, P t → LLit Ein t) {m : Nat} (hm : K + 1 ≤ m)
    {x y : Term} (px : Bdd P x) (py : Bdd P y)
    (lx : ∃ k a b, x = .tuple #[k, a, b]) (ly : ∃ k a b, y = .tuple #[k, a, b]) (nx : NoTopL x) (ny : NoTopL y)
    (S : List (Term × Term)) (oe : OptSeen (OptIAt Ein Ein R V den K) S "list_intersection" P P) :
    ∃ r, Elixir.Module.Types.Descr.«opt_list_intersection/3» (D m) x y (.map S) = .ok r ∧ LF R r := by
  have wx₀ : LF Ein x := px.mono fun _ h => hP h
  have wy₀ : LF Ein y := py.mono fun _ h => hP h
  have wx : LF R x := wx₀.mono fun _ => LLit.mono fun _ => inR
  have wy : LF R y := wy₀.mono fun _ => LLit.mono fun _ => inR
  obtain ⟨k₁, a₁, b₁, rfl⟩ := lx
  obtain ⟨k₂, a₂, b₂, rfl⟩ := ly
  obtain ⟨k₁, rfl⟩ := leaf_int wx
  obtain ⟨k₂, rfl⟩ := leaf_int wy
  obtain ⟨k₁', a₁', b₁', e₁, ha₁, hb₁⟩ := Bdd.leaf_iff.mp wx₀
  obtain ⟨-, e₁₂, e₁₃⟩ := tuple3_inj e₁
  subst e₁₂ e₁₃
  obtain ⟨k₂', a₂', b₂', e₂, ha₂, hb₂⟩ := Bdd.leaf_iff.mp wy₀
  obtain ⟨-, e₂₂, e₂₃⟩ := tuple3_inj e₂
  subst e₂₂ e₂₃
  by_cases same : compareExact (fuel (.tuple #[.integer k₂, a₂, b₂]) (.tuple #[.integer k₁, a₁, b₁])) (.tuple #[.integer k₂, a₂, b₂]) (.tuple #[.integer k₁, a₁, b₁]) = .eq
  · exact ⟨_, nl_oi_same nx ny same, wx⟩
  rcases opt_bdd_seen_map S (.atom "list_intersection") (.tuple #[.integer k₁, a₁, b₁])
    (.tuple #[.integer k₂, a₂, b₂]) with seen | ⟨S', ok⟩
  · obtain ⟨r, run, wr, -, -⟩ := nl_bare_inter (ef.baseR rE rT) wx wy
    have r' := run (D m)
    simp only [Elixir.Module.Types.Descr.«bare_intersection/3»] at r'
    exact ⟨r, by rw [(nl_oi_leaves nx ny same).1 seen]; simpa using r', wr⟩
  · obtain ⟨r, run, wr⟩ := nl_leaf_interC ef rE hm ha₁ hb₁ ha₂ hb₂ S'
      (oe _ _ S' (Bdd.leaf_iff.mp px) (Bdd.leaf_iff.mp py) ok)
    exact ⟨r, by rw [(nl_oi_leaves nx ny same).2 _ ok, run], wr⟩

/-- Optimized intersections of a list BDD with a list literal, intersecting literals eagerly. -/
theorem nl_oi_closedC {P : Term → Prop}
    (hP : ∀ {t}, P t → LLit Ein t) {m : Nat} (hm : K + 2 ≤ m)
    {b leaf : Term} (wb : Bdd P b)
    (pl : Bdd P leaf) (ll : ∃ k a c, leaf = .tuple #[k, a, c]) (nl : NoTopL leaf) (S : List (Term × Term)) (f : Term)
    (hpure : ∀ n a, (D (n + 1)).pure f #[a, leaf] =
      Elixir.Module.Types.Descr.«opt_list_intersection/3» (D n) a leaf (.map S))
    (oe : OptSeen (OptIAt Ein Ein R V den K) S "list_intersection" P P) :
    ∃ r, Elixir.Module.Types.Descr.«bdd_closed_leaf_intersection/3» (D m) b leaf f = .ok r ∧ LF R r := by
  have wl₀ : LF Ein leaf := pl.mono fun _ h => hP h
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show K + 1 + 1 ≤ m by omega)
  have up : ∀ t, LLit Ein t → LLit R t := fun _ => LLit.mono fun _ => inR
  have wl : LF R leaf := wl₀.mono up
  obtain ⟨k, a', c, rfl⟩ := ll
  obtain ⟨k, rfl⟩ := leaf_int wl
  have lk : IsLeaf (.tuple #[.integer k, a', c]) := ⟨k, _, _, rfl⟩
  have hf : ∀ a, P a → ∃ r, (D (n + 1)).pure f #[a, .tuple #[.integer k, a', c]] = .ok r ∧ Bdd (LLit R) r ∧
      ∀ ρ, (fun _ => False : (Term → Bool) → Prop) ρ → eval ρ r = (ρ a && ρ (.tuple #[.integer k, a', c])) := by
    intro a ha
    rw [hpure]
    have ha₀ := ha
    obtain ⟨ka, aa, ba, rfl, -, -⟩ := hP ha
    by_cases ta : ∃ k', Term.tuple #[.integer ka, aa, ba] = .tuple #[k', .atom "term", .atom "term"]
    · obtain ⟨k', e⟩ := ta
      rw [e]
      exact ⟨.tuple #[.integer k, a', c], nl_oi_top_l, wl, fun _ h => h.elim⟩
    · obtain ⟨r, run, wr⟩ := nl_oi_leaves_valC ef inR rE rT hP (m := n) (by omega) (Bdd.leaf_iff.mpr ha₀) pl
        ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩ (fun k e => ta ⟨k, e⟩) nl S oe
      exact ⟨r, run, wr, fun _ h => h.elim⟩
  obtain ⟨r, run, wr, -⟩ := closed_leaf_semI (D (n + 1)) f _ P (LLit R) (fun t h => up t (hP h))
    (fun _ => False) (fun _ h => h.elim) (Bdd.leaf_iff.mp wl) lk hf P b wb (fun _ h => h)
  exact ⟨r, run, wr⟩

/-- Optimized intersections of list fields: their literals are kept or hold the elements' intersections. -/
theorem nl_opt_interC {P : Term → Prop}
    (hP : ∀ {t}, P t → LLit Ein t) {m : Nat} (hm : K + 2 ≤ m)
    {x y : Term} (px : Bdd P x) (py : Bdd P y) (S : List (Term × Term))
    (oe : OptSeen (OptIAt Ein Ein R V den K) S "list_intersection" P P) :
    ∃ r, Elixir.Module.Types.Descr.«opt_intersection/4» (D m) (.atom "list") x y (.map S) = .ok r ∧ LF R r := by
  have wx₀ : LF Ein x := px.mono fun _ h => hP h
  have wy₀ : LF Ein y := py.mono fun _ h => hP h
  have wx : LF R x := wx₀.mono fun _ => LLit.mono fun _ => inR
  have wy : LF R y := wy₀.mono fun _ => LLit.mono fun _ => inR
  simp only [Elixir.Module.Types.Descr.«opt_intersection/4»]
  have plain : Elixir.Module.Types.Descr.«opt_list_intersection/3» (D m) x y (.map S) =
      Elixir.Module.Types.Descr.«list_intersection/2» x y → ∃ r,
      Elixir.Module.Types.Descr.«opt_list_intersection/3» (D m) x y (.map S) = .ok r ∧ LF R r := by
    intro e
    obtain ⟨r, run, wr, -, -⟩ := nl_bare_inter (ef.baseR rE rT) wx wy
    exact ⟨r, by rw [e]; simpa [Elixir.Module.Types.Descr.«bare_intersection/3»] using run (D m), wr⟩
  by_cases tx : ∃ k, x = .tuple #[k, .atom "term", .atom "term"]
  · obtain ⟨k, rfl⟩ := tx
    exact ⟨y, nl_oi_top_l, wy⟩
  have nx : NoTopL x := fun k e => tx ⟨k, e⟩
  by_cases ty : ∃ k, y = .tuple #[k, .atom "term", .atom "term"]
  · obtain ⟨k, rfl⟩ := ty
    exact ⟨x, nl_oi_top_r nx, wx⟩
  have ny : NoTopL y := fun k e => ty ⟨k, e⟩
  by_cases lx : ∃ k a b, x = .tuple #[k, a, b]
  · by_cases ly : ∃ k a b, y = .tuple #[k, a, b]
    · exact nl_oi_leaves_valC ef inR rE rT hP (by omega) px py lx ly nx ny S oe
    rcases wy.shape with ey | ey | ⟨k₂, a₂, b₂, ey⟩ | ⟨h₂, lit₂, c₂, u₂, d₂, rfl⟩
    · obtain ⟨k, a, b, rfl⟩ := lx; subst ey; exact plain (nl_oi_leaf_atom nx)
    · obtain ⟨k, a, b, rfl⟩ := lx; subst ey; exact plain (nl_oi_leaf_atom nx)
    · exact absurd ⟨_, _, _, ey⟩ ly
    obtain ⟨k, a, b, rfl⟩ := lx
    obtain ⟨r, run, wr⟩ := nl_oi_closedC ef inR rE rT hP hm py px ⟨_, _, _, rfl⟩ nx S _ (fun n a => by
      rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_list_intersection/3-fun-0-/2».pure]; rfl) oe
    exact ⟨r, by rw [nl_oi_leaf_node nx]; exact run, wr⟩
  by_cases ly : ∃ k a b, y = .tuple #[k, a, b]
  · rcases wx.shape with ex | ex | ⟨k₁, a₁, b₁, ex⟩ | ⟨h₁, lit₁, c₁, u₁, d₁, rfl⟩
    · obtain ⟨k, a, b, rfl⟩ := ly; subst ex; exact plain (nl_oi_atom_leaf ny)
    · obtain ⟨k, a, b, rfl⟩ := ly; subst ex; exact plain (nl_oi_atom_leaf ny)
    · exact absurd ⟨_, _, _, ex⟩ lx
    obtain ⟨k, a, b, rfl⟩ := ly
    obtain ⟨r, run, wr⟩ := nl_oi_closedC ef inR rE rT hP hm px py ⟨_, _, _, rfl⟩ ny S _ (fun n a => by
      rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_list_intersection/3-fun-1-/2».pure]; rfl) oe
    exact ⟨r, by rw [nl_oi_node_leaf ny]; exact run, wr⟩
  exact plain (nl_oi_plain' nx ny (fun k a b e => lx ⟨k, a, b, e⟩) (fun k a b e => ly ⟨k, a, b, e⟩))

omit inR rE rT in
/-- `opt_list_leaf_difference/3` only answers whether literals are disjoint. -/
theorem nl_list_cmpC {n : Nat} (hn : K ≤ n) (a₁ a₂ type : Term) (h₁ : LLit E a₁) (h₂ : LLit E a₂) :
    ∃ res, (D (n + 1)).pure (.function false "Elixir.Module.Types.Descr" "opt_list_leaf_difference" 3 #[])
      #[a₁, a₂, type] = .ok res ∧ (res = .atom "none" ∨ res = .atom "disjoint") := by
  obtain ⟨k₁, l₁, t₁, rfl, hl₁, ht₁⟩ := h₁
  obtain ⟨k₂, l₂, t₂, rfl, hl₂, ht₂⟩ := h₂
  rw [Erlang.program.«Elixir.Module.Types.Descr:opt_list_leaf_difference/3».pure]
  obtain ⟨b₁, hb₁, -⟩ := ef.disj hl₁ hl₂
  obtain ⟨b₂, hb₂, -⟩ := ef.disj ht₁ ht₂
  have r₁ := hb₁ n hn
  have r₂ := hb₂ n hn
  cases b₁
  · cases b₂
    · refine ⟨.atom "none", ?_, Or.inl rfl⟩
      rw [Elixir.Module.Types.Descr.«opt_list_leaf_difference/3».eq_def]
      simp [r₁, r₂, boolAtom, Lynx.Except.orElse, isMember]
    · refine ⟨.atom "disjoint", ?_, Or.inr rfl⟩
      rw [Elixir.Module.Types.Descr.«opt_list_leaf_difference/3».eq_def]
      simp [r₁, r₂, boolAtom, Lynx.Except.orElse, isMember]
  · refine ⟨.atom "disjoint", ?_, Or.inr rfl⟩
    rw [Elixir.Module.Types.Descr.«opt_list_leaf_difference/3».eq_def]
    simp [r₁, boolAtom, Lynx.Except.orElse, isMember]

/-- Optimized differences of list fields: their literals are kept or hold the elements' differences. -/
theorem nl_opt_diffC {P : Term → Prop}
    (hP : ∀ {t}, P t → LLit Ein t) {m : Nat} (hm : K + 1 ≤ m)
    {x y : Term} (px : Bdd P x) (py : Bdd P y) (S : List (Term × Term))
    (oe : OptSeen (OptDAt Ein Ein R V den K) S "list_difference" P P) :
    ∃ w, Elixir.Module.Types.Descr.«opt_difference/4» (D m) (.atom "list") x y (.map S) = .ok w ∧ LF R w := by
  have wx₀ : LF Ein x := px.mono fun _ h => hP h
  have wy₀ : LF Ein y := py.mono fun _ h => hP h
  have wx : LF R x := wx₀.mono fun _ => LLit.mono fun _ => inR
  have wy : LF R y := wy₀.mono fun _ => LLit.mono fun _ => inR
  obtain ⟨n, rfl, hn⟩ := succ_of_le hm
  simp only [Elixir.Module.Types.Descr.«opt_difference/4»]
  have spec : ∀ a₁ a₂ type, TypeOk type → LLit R a₁ → LLit R a₂ →
      ∃ res, (D (n + 1)).pure optListCmp #[a₁, a₂, type] = .ok res ∧
        CmpOk (fun _ => False) (LLit R) a₁ a₂ type res := fun a₁ a₂ type _ h₁ h₂ => by
    obtain ⟨res, run, hres⟩ := nl_list_cmpC ef hn a₁ a₂ type (LLit.mono (fun _ => rE) h₁) (LLit.mono (fun _ => rE) h₂)
    refine ⟨res, run, ?_⟩
    rcases hres with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl ⟨rfl, fun _ h => h.elim⟩
  have viaDiff3 : Elixir.Module.Types.Descr.«opt_list_difference/3» (D (n + 1)) x y (.map S) =
      Elixir.Module.Types.Descr.«bdd_difference/3» (D (n + 1)) x y optListCmp → ∃ w,
      Elixir.Module.Types.Descr.«opt_list_difference/3» (D (n + 1)) x y (.map S) = .ok w ∧ LF R w := by
    intro e
    obtain ⟨r, hr, okr, -⟩ := diff3_ok (fun _ h => h.elim) spec _ y wy (fun _ h => h) x wx
    exact ⟨r, by rw [e, hr], okr⟩
  have viaBare : Elixir.Module.Types.Descr.«opt_list_difference/3» (D (n + 1)) x y (.map S) =
      Elixir.Module.Types.Descr.«list_difference/2» x y → ∃ w,
      Elixir.Module.Types.Descr.«opt_list_difference/3» (D (n + 1)) x y (.map S) = .ok w ∧ LF R w := by
    intro e
    obtain ⟨w, run, ww, -, -⟩ := nl_bare_diff (ef.baseR rE rT) wx wy
    exact ⟨w, by rw [e]; simpa [Elixir.Module.Types.Descr.«bare_difference/3»] using run (D (n + 1)), ww⟩
  have same : ∀ {k a b : Term}, x = .tuple #[k, a, b] → compareExact (fuel y x) y x = .eq → ∃ w,
      Elixir.Module.Types.Descr.«opt_list_difference/3» (D (n + 1)) x y (.map S) = .ok w ∧ LF R w := by
    rintro k a b rfl e
    exact ⟨_, opt_list_same e, Bdd.bot⟩
  by_cases tx : ∃ k, x = .tuple #[k, .atom "term", .atom "term"]
  · obtain ⟨k, rfl⟩ := tx
    by_cases e : compareExact (fuel y (.tuple #[k, .atom "term", .atom "term"])) y (.tuple #[k, .atom "term", .atom "term"]) = .eq
    · exact same rfl e
    obtain ⟨k', rfl⟩ := leaf_int wx
    obtain ⟨r, hr, okr, -⟩ := neg_ok wy
    exact ⟨r, by rw [opt_list_top, ite_eq_right e, hr], okr _ wy⟩
  have nt : ∀ k, x ≠ .tuple #[k, .atom "term", .atom "term"] := fun k e => tx ⟨k, e⟩
  by_cases leaves : (∃ k a b, x = .tuple #[k, a, b]) ∧ ∃ k a b, y = .tuple #[k, a, b]
  rotate_left
  · exact viaDiff3 (opt_list_other nt leaves)
  obtain ⟨⟨k₁, l₁, t₁, rfl⟩, ⟨k₂, l₂, t₂, rfl⟩⟩ := leaves
  obtain ⟨k₁, rfl⟩ := leaf_int wx
  obtain ⟨k₂, rfl⟩ := leaf_int wy
  obtain ⟨k₁', l₁', t₁', e₁, hl₁', ht₁'⟩ := Bdd.leaf_iff.mp wx₀
  obtain ⟨-, e₁₂, e₁₃⟩ := tuple3_inj e₁
  subst e₁₂ e₁₃
  obtain ⟨k₂', l₂', t₂', e₂, hl₂', ht₂'⟩ := Bdd.leaf_iff.mp wy₀
  obtain ⟨-, e₂₂, e₂₃⟩ := tuple3_inj e₂
  subst e₂₂ e₂₃
  have hl₁ := rE (inR hl₁')
  have ht₁ := rE (inR ht₁')
  have hl₂ := rE (inR hl₂')
  have ht₂ := rE (inR ht₂')
  have ntop : ¬(l₁ = .atom "term" ∧ t₁ = .atom "term") := fun ⟨a, b⟩ => nt _ (by rw [a, b])
  by_cases e : compareExact (fuel (.tuple #[.integer k₂, l₂, t₂]) (.tuple #[.integer k₁, l₁, t₁])) (.tuple #[.integer k₂, l₂, t₂]) (.tuple #[.integer k₁, l₁, t₁]) = .eq
  · exact same rfl e
  obtain ⟨c₁, hc₁, -⟩ := ef.sub hl₁ hl₂
  obtain ⟨c₂, hc₂, -⟩ := ef.sub ht₁ ht₂
  have r₁ := hc₁ (n + 1) (by omega)
  have r₂ := hc₂ (n + 1) (by omega)
  obtain ⟨L₁, L₂, L₃, L₄⟩ := opt_list_leaves (d := D (n + 1)) (S := .map S) (k₁ := .integer k₁) (k₂ := .integer k₂)
    (t₂ := t₂) ntop e
  cases c₁
  · exact viaDiff3 (L₁ r₁)
  cases c₂
  · rcases opt_bdd_seen_map S (.atom "list_difference") (.tuple #[.integer k₁, l₁, t₁])
        (.tuple #[.integer k₂, l₂, t₂]) with seen | ⟨S', ok⟩
    · exact viaBare (L₃ r₁ r₂ seen)
    obtain ⟨c, hc, run, -⟩ := (oe _ _ S' (Bdd.leaf_iff.mp px) (Bdd.leaf_iff.mp py) ok).opt_diff ht₁' ht₂'
      (show K ≤ n + 1 by omega)
    obtain ⟨k, leaf⟩ := nl_leaf_new ef hl₁ (rE hc)
    exact ⟨.tuple #[.integer k, l₁, c], by rw [L₄ _ r₁ r₂ ok, run]; exact leaf,
      Bdd.leaf_iff.mpr ⟨k, l₁, c, rfl, inR hl₁', hc⟩⟩
  · exact ⟨.atom "bdd_bot", L₂ r₁ r₂, Bdd.bot⟩

end

section
variable {E Ein R : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}
  (ef : OptBase E V den K) (inR : ∀ {a}, Ein a → R a) (rE : ∀ {a}, R a → E a)
include ef inR rE

/-- `opt_map_union_strategy/5` on literals of value maps, with the merged field in the class of the elements'
unions. -/
theorem strat_valC {m : Nat} (hm : K ≤ m) {sub : Term}
    (hsub : SubOk E den (D m) sub) {t₁ t₂ : String} (g₁ : t₁ = "open" ∨ t₁ = "closed")
    (g₂ : t₂ = "open" ∨ t₂ = "closed") {l₁ l₂ : List (Term × Term)} (s₁₀ : FieldsV Ein l₁) (s₂₀ : FieldsV Ein l₂)
    (e₁ : ElemFields Ein l₁) (e₂ : ElemFields Ein l₂) (S : List (Term × Term)) (oa : OptUAt Ein Ein R V den K S) :
    ∃ st, Elixir.Module.Types.Descr.«opt_map_union_strategy/6» (D m) (fieldsTerm l₁) (fieldsTerm l₂) (.atom t₁)
      (.atom t₂) (.atom "all_equal") sub = .ok st ∧ StratM R den m S t₁ t₂ l₁ l₂ st := by
  have s₁ := FieldsV.mono (fun _ h => rE (inR h)) s₁₀
  have s₂ := FieldsV.mono (fun _ h => rE (inR h)) s₂₀
  have s₁R := FieldsV.mono (fun _ h => inR h) s₁₀
  obtain ⟨st, run, mres⟩ := mwalk ef hsub t₁ t₂ g₁ g₂ _ l₁ l₂ [] [] (.atom "all_equal") (Nat.le_refl _)
    (by simpa using s₁) (by simpa using s₂) (by simp) (Or.inl ⟨rfl, fun s tag o => Iff.rfl⟩)
  simp only [List.nil_append] at mres
  refine ⟨st, by simpa using run, ?_⟩
  · rcases mres with ⟨a, p₁, p₂, rfl, et, hp₁, hp₂, la₁, la₂, eqv⟩ | ⟨rfl, sub⟩ | ⟨rfl, sub⟩ | rfl
    · subst et
      obtain ⟨x₁, mx₁, ex₁⟩ := lookup_mem la₁
      obtain ⟨x₂, mx₂, ex₂⟩ := lookup_mem la₂
      obtain ⟨u₁, o₁, eu₁, hu₁⟩ := e₁ x₁ mx₁
      obtain ⟨u₂, o₂, eu₂, hu₂⟩ := e₂ x₂ mx₂
      rw [ex₁] at eu₁
      rw [ex₂] at eu₂
      obtain ⟨t, ht, runF, semF⟩ := field_opt_union_valU (show K ≤ m by omega) eu₁ eu₂ hu₁ hu₂ S oa
      obtain ⟨l', runS, sl', mem, look⟩ := store_val a ⟨t, o₁ || o₂, rfl, ht⟩ s₁R
      obtain ⟨l'', runS', len⟩ := store_len a ⟨t, o₁ || o₂, rfl, ht⟩ s₁R (by rw [la₁]; rfl)
      have ll : l' = l'' := by rw [runS] at runS'; exact fieldsTerm_inj (Except.ok.inj runS')
      subst ll
      refine Or.inl ⟨_, _, _, _, l', rfl, runF, runS, sl', fun e me => ?_, len,
        ⟨a, rfl, by rw [la₁]; simp, fun s' ne => by rw [look s', ite_eq_right ne]⟩, fun w => ?_⟩
      · rcases mem e me with rfl | me
        · exact ⟨t, _, rfl, ht⟩
        · obtain ⟨t', o', h', ht'⟩ := e₁ e me
          exact ⟨t', o', h', inR ht'⟩
      · have fs : ∀ s o, FSem den (.atom t₁) l' s o ↔ if a = s then FieldSem den (.tuple #[t, boolAtom (o₁ || o₂)]) o
            else FSem den (.atom t₁) l₁ s o := by
          intro s o
          unfold FSem TagSem
          rw [look s]
          by_cases e : a = s <;> simp [e]
        have at₁ : ∀ o, FSem den (.atom t₁) l₁ a o ↔ FieldSem den p₁ o := fun o => by unfold FSem TagSem; rw [la₁]
        have at₂ : ∀ o, FSem den (.atom t₁) l₂ a o ↔ FieldSem den p₂ o := fun o => by unfold FSem TagSem; rw [la₂]
        constructor
        · intro h
          have ha := (fs a (w (.atom a))).mp (h a)
          rw [ite_eq_left rfl, semF] at ha
          rcases ha with ha | ha
          · left
            refine ⟨fun s => ?_, h.doms⟩
            by_cases e : a = s
            · subst e; exact (at₁ _).mpr ha
            · have := (fs s (w (.atom s))).mp (h s); rwa [ite_eq_right e] at this
          · right
            refine ⟨fun s => ?_, h.doms⟩
            by_cases e : a = s
            · subst e; exact (at₂ _).mpr ha
            · have := (fs s (w (.atom s))).mp (h s); rw [ite_eq_right e] at this
              exact (eqv s (Ne.symm e) t₁ (w (.atom s))).mp this
        · intro h
          refine ⟨fun s => ?_, fun k i => h.elim (fun h => h.doms k i) (fun h => h.doms k i)⟩
          rw [fs]
          by_cases e : a = s
          · subst e; rw [ite_eq_left rfl, semF]
            rcases h with h | h
            · exact Or.inl ((at₁ _).mp (h a))
            · exact Or.inr ((at₂ _).mp (h a))
          · rw [ite_eq_right e]
            rcases h with h | h
            · exact h s
            · exact (eqv s (Ne.symm e) t₁ (w (.atom s))).mpr (h s)
    · obtain ⟨v⟩ := ef.inhabited
      exact Or.inr (Or.inl ⟨rfl, fun w h₁ => msem_of_atoms v (fun s o => sub s o) h₁⟩)
    · obtain ⟨v⟩ := ef.inhabited
      exact Or.inr (Or.inr (Or.inl ⟨rfl, fun w h₂ => msem_of_atoms v (fun s o => sub s o) h₂⟩))
    · exact Or.inr (Or.inr (Or.inr rfl))

/-- Optimized unions of map types: their literals are kept, or merge one into the other at one key with the
elements' union there. -/
theorem opt_map_union_semC {m : Nat} (hm : K + 2 ≤ m)
    {x y : Term} (hx₀ : MField Ein x) (hy₀ : MField Ein y) (S : List (Term × Term))
    (oe : OptSeen (OptUAt Ein Ein R V den K) S "map_union" (MLit Ein) (MLit Ein)) :
    ∃ r, Elixir.Module.Types.Descr.«opt_map_union/3» (D m) x y (.map S) = .ok r ∧ MField R r := by
  have up : ∀ t, MLit Ein t → MLit R t := fun _ => MLit.mono fun _ => inR
  have upE : ∀ t, MLit R t → MLit E t := fun _ => MLit.mono fun _ => rE
  have hx : MField R x := OField.mono up hx₀
  have hy : MField R y := OField.mono up hy₀
  obtain ⟨r₀, run₀, f₀, -, -⟩ := map_union_field (den := den) hx hy
  by_cases leaves : (∃ a b c, x = .tuple #[a, b, c]) ∧ (∃ a b c, y = .tuple #[a, b, c])
  · obtain ⟨⟨a₁, b₁, c₁, rfl⟩, ⟨a₂, b₂, c₂, rfl⟩⟩ := leaves
    obtain ⟨k₁, l₁, rfl, rfl, g₁₀, s₁₀, el₁⟩ := leafE hx₀
    obtain ⟨k₂, l₂, rfl, rfl, g₂₀, s₂₀, el₂⟩ := leafE hy₀
    by_cases n₁ : b₁ = .atom "open" ∧ l₁ = []
    · obtain ⟨rfl, rfl⟩ := n₁
      exact ⟨_, by unfold Elixir.Module.Types.Descr.«opt_map_union/3»; rfl, hx⟩
    by_cases n₂ : b₂ = .atom "open" ∧ l₂ = []
    · obtain ⟨rfl, rfl⟩ := n₂
      refine ⟨_, ?_, hy⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · simp_all
      · rename_i h; exact (h (.integer k₂) (by simp [fieldsTerm, Term.list])).elim
    have w₁ : Bdd (MLit R) (.tuple #[.integer k₁, b₁, fieldsTerm l₁]) :=
      hx.resolve_left fun ⟨k, e⟩ => leaf_not_top n₁ e
    have w₂ : Bdd (MLit R) (.tuple #[.integer k₂, b₂, fieldsTerm l₂]) :=
      hy.resolve_left fun ⟨k, e⟩ => leaf_not_top n₂ e
    by_cases same : compareExact (fuel (.tuple #[.integer k₂, b₂, fieldsTerm l₂]) (.tuple #[.integer k₁, b₁, fieldsTerm l₁])) (.tuple #[.integer k₂, b₂, fieldsTerm l₂]) (.tuple #[.integer k₁, b₁, fieldsTerm l₁]) = .eq
    · refine ⟨_, ?_, hx⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_left (by simpa using same)]
      rfl
    rcases opt_bdd_seen_map S (.atom "map_union") (.tuple #[.integer k₁, b₁, fieldsTerm l₁])
      (.tuple #[.integer k₂, b₂, fieldsTerm l₂]) with seen | ⟨S', ok⟩
    · refine ⟨r₀, ?_, f₀⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_right (by simpa using same)]
      simp [seen, run₀]
    by_cases atoms : ¬∃ t₁ t₂ : String, b₁ = .atom t₁ ∧ b₂ = .atom t₂
    · refine ⟨r₀, ?_, f₀⟩
      rw [← run₀, map_union_bdd (not_top_of_ok w₁ mlit_not) (not_top_of_ok w₂ mlit_not)]
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_right (by simpa using same)]
      simp [ok, atoms_guard g₁₀ g₂₀ atoms]
    obtain ⟨t₁, t₂, rfl, rfl⟩ := Classical.not_not.mp atoms
    have g₁ := g₁₀.of_atom
    have g₂ := g₂₀.of_atom
    obtain ⟨st, run, strat⟩ := strat_valC ef inR rE (m := m) (by omega) (field_sub_ok ef (m := m) (by omega)) g₁ g₂
      s₁₀ s₂₀ (fieldsV_elem s₁₀) (fieldsV_elem s₂₀) S'
      (oe _ _ S' (Bdd.leaf_iff.mp (hx₀.resolve_left fun ⟨k, e⟩ => leaf_not_top n₁ e))
        (Bdd.leaf_iff.mp (hy₀.resolve_left fun ⟨k, e⟩ => leaf_not_top n₂ e)) ok)
    rcases strat with ⟨key, v₁, v₂, f, l, rfl, rf, rs, sl, el, sem⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | rfl
    · obtain ⟨len, ⟨s, rfl, ls, look⟩, -⟩ := sem
      obtain ⟨k, hk, key⟩ := leaf_new_key t₁ g₁ (l.map fun e => .tuple #[e.1, e.2])
      refine ⟨.tuple #[.integer k, .atom t₁, fieldsTerm l], ?_, leaf_field (TagV.atom g₁) sl key⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_right (by simpa using same)]
      have hk' : Elixir.Module.Types.Descr.«bdd_leaf_new/2» (.atom t₁) (fieldsTerm l) =
          .ok (.tuple #[.integer k, .atom t₁, fieldsTerm l]) := hk
      simp [ok, run, Erlang.erlang.«is_atom/1», Lynx.Except.andAlso, rf, rs, hk']
    · refine ⟨_, ?_, hy⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_right (by simpa using same)]
      simp [ok, run, Erlang.erlang.«is_atom/1», Lynx.Except.andAlso]
    · refine ⟨_, ?_, hx⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_right (by simpa using same)]
      simp [ok, run, Erlang.erlang.«is_atom/1», Lynx.Except.andAlso]
    · obtain ⟨r, hr, okr, -⟩ := union_ok w₁ w₂
      refine ⟨r, ?_, Or.inr (okr _ w₁ w₂)⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_right (by simpa using same)]
      simp [ok, run, Erlang.erlang.«is_atom/1», Lynx.Except.andAlso, hr]
  -- A leaf and a node: the node is walked to unite the leaf into it.
  have walk : ∀ {a b : Term}, MField R a → Bdd (MLit R) b → (∃ (k : Int) (tg f : Term), a = .tuple #[.integer k, tg, f]) →
      (∃ h lit c u e, b = .tuple #[h, lit, c, u, e]) →
      (∃ r, Elixir.Module.Types.Descr.«opt_map_union/3» (D m) a b (.map S) = .ok r ∧ MField R r) ∧
      (∃ r, Elixir.Module.Types.Descr.«opt_map_union/3» (D m) b a (.map S) = .ok r ∧ MField R r) := by
    rintro a b ha wb ⟨k, tag, f, rfl⟩ ⟨h, lit, c, u, e, rfl⟩
    obtain ⟨k, l₁, ek, rfl, g₁, s₁, el₁⟩ := leafE ha
    cases ek
    by_cases n₁ : tag = .atom "open" ∧ l₁ = []
    · obtain ⟨rfl, rfl⟩ := n₁
      simp only [fieldsTerm, Term.list, List.map] at ha ⊢
      refine ⟨⟨_, by unfold Elixir.Module.Types.Descr.«opt_map_union/3»; rfl, ha⟩, ⟨_, ?_, ha⟩⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · exfalso; simp_all
      · simp_all [pure, Except.pure]
      · rename_i h₂; exact (h₂ _ rfl).elim
    have wa : Bdd (MLit R) (.tuple #[.integer k, tag, fieldsTerm l₁]) :=
      ha.resolve_left fun ⟨k, e⟩ => leaf_not_top n₁ e
    have ma := Bdd.leaf_iff.mp wa
    obtain ⟨r, run, keep, -⟩ := union_leaf_spec (d := D m)
      (fn := .function false "Elixir.Module.Types.Descr" "opt_map_union_leaf" 2 #[]) (Q := MLit E)
      (R := fun _ => False) (fun _ h => h.elim) ⟨k, _, _, rfl⟩
      (fun a' ma' la' => by
        obtain ⟨r, run, hr⟩ := map_union_leaf_spec (den := den) ef (m := m) (by omega) (upE _ ma) a' ma' la'
        refine ⟨r, run, ?_⟩
        rcases hr with h | ⟨h, -⟩ | ⟨h, -⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨h, fun _ h => h.elim⟩)
        · exact Or.inr (Or.inr ⟨h, fun _ h => h.elim⟩)) _ _ wb (fun t h => upE t h)
    have wr := keep _ wb ma
    exact ⟨⟨r, by rw [opt_map_union_leaf_node _ (fun _ => leaf_not_top n₁)]; exact run, Or.inr wr⟩,
      ⟨r, by rw [opt_map_union_node_leaf _ (fun _ => leaf_not_top n₁)]; exact run, Or.inr wr⟩⟩
  by_cases ln : (∃ (k : Int) (tg f : Term), x = .tuple #[.integer k, tg, f]) ∧ ∃ h lit c u e, y = .tuple #[h, lit, c, u, e]
  · exact (walk hx (hy.resolve_left fun ⟨k, e⟩ => by obtain ⟨h, lit, c, u, e', rfl⟩ := ln.2; simp at e) ln.1 ln.2).1
  by_cases nl : (∃ h lit c u e, x = .tuple #[h, lit, c, u, e]) ∧ ∃ (k : Int) (tg f : Term), y = .tuple #[.integer k, tg, f]
  · exact (walk hy (hx.resolve_left fun ⟨k, e⟩ => by obtain ⟨h, lit, c, u, e', rfl⟩ := nl.1; simp at e) nl.2 nl.1).2
  have leafI : ∀ {z : Term}, MField R z → (∃ a b c, z = .tuple #[a, b, c]) → ∃ (k : Int) (tg f : Term), z = .tuple #[.integer k, tg, f] := by
    rintro z hz ⟨a, b, c, rfl⟩
    obtain ⟨k, l, rfl, -⟩ := leafE hz
    exact ⟨k, b, c, rfl⟩
  refine ⟨r₀, ?_, f₀⟩
  rw [opt_map_union_fallback _ _ _ _ (by
      by_cases h : ∃ a b c, x = .tuple #[a, b, c]
      · exact Or.inr fun a b c e => leaves ⟨h, a, b, c, e⟩
      · exact Or.inl fun a b c e => h ⟨a, b, c, e⟩) (by
      by_cases h : ∃ a b c, x = .tuple #[a, b, c]
      · exact Or.inr fun a b c e f ey => ln ⟨leafI hx h, a, b, c, e, f, ey⟩
      · exact Or.inl fun a b c e => h ⟨a, b, c, e⟩) (by
      by_cases h : ∃ a b c, y = .tuple #[a, b, c]
      · exact Or.inl fun a b c e f ex => nl ⟨⟨a, b, c, e, f, ex⟩, leafI hy h⟩
      · exact Or.inr fun a b c e => h ⟨a, b, c, e⟩)]
  exact run₀

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Map literal intersections with the results in a class `R` of their own: the fields they build hold the elements'
intersections (of `R`) or kept elements, and their domains hold the plain intersections of the literals' domain
values, which `bi` puts in `R`; the checks they run come from the semantic class `E`. Copies of the literal
intersections of `MapLiteralIntersections` with the result class separated from the class of the checks. -/

section
variable {E P R : Term → Prop} {K : Nat} {V : Type} {den : Term → V → Prop} {Safe : List (Term × Term) → Prop}

theorem meet_runIG (ops : ElemOk E K) (_dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {Kf m : Nat} (hK : Kf ≤ m) (hm : K ≤ m) {ifun : Term} (_inc : ∀ {a}, P a → R a) (rE : ∀ {a}, R a → E a) (hI : IFunI P R den Kf ifun) {S : List (Term × Term)}
    (hS : Safe S) {t₁ t₂ : Term} (h₁ : P t₁) (h₂ : P t₂) :
    ∃ c b, R c ∧ (∀ x, den c x ↔ den t₁ x ∧ den t₂ x) ∧
      Lynx.Dispatcher.pure (D m) ifun #[t₁, t₂] = .ok c ∧
      Elixir.Module.Types.Descr.«empty_seen?/2» (D m) c (.map S) = .ok (boolAtom b) ∧
      (b = Bool.true → ∀ x, ¬den c x) := by
  obtain ⟨c, hc, sem, run⟩ := hI m hK t₁ t₂ h₁ h₂
  obtain ⟨b, hb⟩ := ops.empty (rE hc) S
  exact ⟨c, b, hc, sem, run, hb m hm, fun h => by subst h; exact esem.sound (rE hc) hS hm (hb m hm)⟩

theorem closed_valIG (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {Kf m : Nat} (hK : Kf ≤ m) (hm : K ≤ m) {ifun : Term} (inc : ∀ {a}, P a → R a) (rE : ∀ {a}, R a → E a) (hI : IFunI P R den Kf ifun) {S : List (Term × Term)}
    (hS : Safe S) : ∀ N (l₁ l₂ : List (Term × Term)), l₁.length + l₂.length ≤ N → FieldsV P l₁ → FieldsV P l₂ →
      InterV R den (Elixir.Module.Types.Descr.«map_literal_intersection_closed/4» (D m) (fieldsTerm l₁) (fieldsTerm l₂)
        ifun (.map S)) (.atom "closed") (.atom "closed") (.atom "closed") l₁ l₂ l₂ := by
  have tailCase : ∀ (l₁ l₂ : List (Term × Term)), FieldsV P l₁ → FieldsV P l₂ → (l₁ = [] ∨ l₂ = []) →
      InterV R den (Elixir.Module.Types.Descr.«map_literal_intersection_closed/4» (D m) (fieldsTerm l₁) (fieldsTerm l₂)
        ifun (.map S)) (.atom "closed") (.atom "closed") (.atom "closed") l₁ l₂ l₂ := by
    intro l₁ l₂ h₁ h₂ empty
    have hb := closed_tails m l₁ l₂ h₁ h₂
    generalize ha₁ : (l₁.map fun e => Term.tuple #[e.1, e.2]).any (fun x => !optFlag x) = a₁ at hb
    generalize ha₂ : (l₂.map fun e => Term.tuple #[e.1, e.2]).any (fun x => !optFlag x) = a₂ at hb
    have absent : ∀ (l : List (Term × Term)), l = [] → ∀ s o, FSem den (.atom "closed") l s o → o = Option.none := by
      rintro l rfl s o h
      rw [fsem_none (by simp [mapLookup])] at h
      simpa using h
    cases a₁ <;> cases a₂
    · left
      have o₁ := (any_optFlag h₁).mp ha₁
      have o₂ := (any_optFlag h₂).mp ha₂
      refine ⟨[], ?_, ⟨by simp, by simp⟩, by simp, fun s o => ?_⟩
      · unfold Elixir.Module.Types.Descr.«map_literal_intersection_closed/4»
        rcases empty with rfl | rfl
        · cases l₂ <;> simp [fieldsTerm] at hb ⊢ <;> simp [hb]
        · cases l₁ <;> simp [fieldsTerm] at hb ⊢ <;> simp [hb]
      · constructor
        · intro h
          rw [absent [] rfl s o h]
          exact ⟨fsem_optional o₁ s, fsem_optional o₂ s⟩
        · rintro ⟨g₁, g₂⟩
          have : o = Option.none := by
            rcases empty with rfl | rfl
            · exact absent [] rfl s o g₁
            · exact absent [] rfl s o g₂
          subst this
          exact fsem_absent (by simp [mapLookup])
    all_goals
      right
      refine ⟨?_, ?_⟩
      rotate_left
      · unfold Elixir.Module.Types.Descr.«map_literal_intersection_closed/4»
        rcases empty with rfl | rfl
        · cases l₂ <;> simp only [fieldsTerm, List.map_nil, List.map_cons] at hb ⊢ <;>
            simp [Term.list, hb, boolAtom, isMember]
        · cases l₁ <;> simp only [fieldsTerm, List.map_nil, List.map_cons] at hb ⊢ <;>
            simp [Term.list, hb, boolAtom, isMember]
    · obtain ⟨e, me, t, s, he, ek⟩ := any_required h₂ ha₂
      have : l₁ = [] := by rcases empty with h | rfl; exact h; simp at me
      exact ⟨s, fun o ⟨g₁, g₂⟩ => fsem_required h₂ me he ek (by rwa [absent l₁ this s o g₁] at g₂)⟩
    all_goals
      obtain ⟨e, me, t, s, he, ek⟩ := any_required h₁ ha₁
      have : l₂ = [] := by rcases empty with rfl | h; simp at me; exact h
      exact ⟨s, fun o ⟨g₁, g₂⟩ => fsem_required h₁ me he ek (by rwa [absent l₂ this s o g₂] at g₁)⟩
  intro N
  induction N with
  | zero =>
    intro l₁ l₂ size h₁ h₂
    exact tailCase l₁ l₂ h₁ h₂ (Or.inl (List.eq_nil_of_length_eq_zero (by omega)))
  | succ N ih =>
    intro l₁ l₂ size h₁ h₂
    match l₁, l₂ with
    | [], l₂ => exact tailCase [] l₂ h₁ h₂ (Or.inl rfl)
    | x :: xs, [] => exact tailCase (x :: xs) [] h₁ h₂ (Or.inr rfl)
    | (k₁, v₁) :: xs, (k₂, v₂) :: ys =>
      obtain ⟨a, rfl⟩ := (h₁.1 _ List.mem_cons_self).1
      obtain ⟨b, rfl⟩ := (h₂.1 _ List.mem_cons_self).1
      obtain ⟨t₁, o₁, rfl, f₁⟩ := (h₁.1 _ List.mem_cons_self).2
      obtain ⟨t₂, o₂, rfl, f₂⟩ := (h₂.1 _ List.mem_cons_self).2
      have sx := fieldsV_tail h₁
      have sy := fieldsV_tail h₂
      have hx := fieldsV_head h₁
      have hy := fieldsV_head h₂
      simp only [List.length_cons] at size
      rcases cmp : Term.compare (Term.fuel (.atom a) (.atom b)) (.atom a) (.atom b)
      · have above : ∀ e ∈ (Term.atom b, Term.tuple #[t₂, boolAtom o₂]) :: ys, Term.compare (Term.fuel (.atom a) e.1) (.atom a) e.1 = .lt := by
          intro e me
          rcases List.mem_cons.mp me with rfl | me
          · exact cmp
          · exact cmp_lt_trans cmp (hy e me)
        have absent₂ := lookup_above above
        cases o₁
        · right
          refine ⟨⟨a, fun o ⟨g₁, g₂⟩ => ?_⟩, ?_⟩
          · rw [fsem_none absent₂] at g₂
            rw [fsem_cons_self, fieldSem_mk] at g₁
            rcases g₁ with ⟨-, h⟩ | ⟨x, hx, -⟩
            · cases h
            · simp [hx] at g₂
          · unfold Elixir.Module.Types.Descr.«map_literal_intersection_closed/4»
            simp [fieldsTerm, Erlang.erlang.«</2», cmp, boolAtom, isMember]
        · rcases ih xs _ (by simp; omega) sx h₂ with ⟨l, run, sl, keys, sem⟩ | ⟨disj, run⟩
          · left
            refine ⟨l, ?_, sl, fun e me => ?_, fun s o => ?_⟩
            · unfold Elixir.Module.Types.Descr.«map_literal_intersection_closed/4»
              simpa [fieldsTerm, Lynx.Except.guard, Erlang.erlang.«</2», cmp, boolAtom, isMember] using run
            · obtain ⟨e', me', ee⟩ := keys e me
              exact ⟨e', by simp [me'], ee⟩
            · by_cases e : a = s
              · subst e
                rw [sem, fsem_cons_self, fsem_none (lookup_above hx), fsem_none absent₂, fieldSem_mk]
                constructor
                · rintro ⟨h, -⟩; exact ⟨Or.inl ⟨by simpa using h, rfl⟩, h⟩
                · rintro ⟨-, h⟩; exact ⟨h, h⟩
              · rw [sem, fsem_cons_ne e]
          · right
            refine ⟨disj_cons₁ h₁ above disj, ?_⟩
            unfold Elixir.Module.Types.Descr.«map_literal_intersection_closed/4»
            simpa [fieldsTerm, Lynx.Except.guard, Erlang.erlang.«</2», cmp, boolAtom, isMember] using run
      · have ab : a = b := Std.compare_eq_iff_eq.mp (by rw [← atoms_cmp]; exact cmp)
        subst ab
        obtain ⟨c, bc, lc, semc, disp, emp, empSem⟩ := meet_runIG ops dops esem hK hm inc rE hI hS f₁ f₂
        have notLt : ¬(Term.compare (Term.fuel (.atom a) (.atom a)) (.atom a) (.atom a)).isLT = Bool.true := by simp
        have notGt : ¬(Term.compare (Term.fuel (.atom a) (.atom a)) (.atom a) (.atom a)).isGT = Bool.true := by simp
        by_cases thrown : (o₁ && o₂) = Bool.false ∧ bc = Bool.true
        · obtain ⟨o, rfl⟩ := thrown
          right
          refine ⟨⟨a, fun o' ⟨g₁, g₂⟩ => ?_⟩, ?_⟩
          · rw [fsem_cons_self] at g₁ g₂
            exact meet_field_empty semc o (empSem rfl) o' ⟨g₁, g₂⟩
          · unfold Elixir.Module.Types.Descr.«map_literal_intersection_closed/4»
            cases o₁ <;> cases o₂ <;> simp at o <;>
              simp [fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», boolAtom,
                isMember, Lynx.Except.andAlso, disp, emp]
        · rcases ih xs ys (by omega) sx sy with ⟨l, run, sl, keys, sem⟩ | ⟨disj, run⟩
          · left
            refine ⟨(.atom a, .tuple #[c, boolAtom (o₁ && o₂)]) :: l, ?_, ?_, fun e me => ?_, fun s o => ?_⟩
            · unfold Elixir.Module.Types.Descr.«map_literal_intersection_closed/4»
              simp only [fieldsTerm] at run
              cases o₁ <;> cases o₂ <;> cases bc <;> simp at thrown <;>
                simp [fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», boolAtom,
                  isMember, Lynx.Except.andAlso, disp, emp, run]
            · refine fieldsV_cons ⟨a, rfl⟩ ⟨c, _, rfl, lc⟩ sl fun e me => ?_
              obtain ⟨e', me', ee⟩ := keys e me
              rw [ee]
              exact hy e' me'
            · rcases List.mem_cons.mp me with rfl | me
              · exact ⟨_, List.mem_cons_self, rfl⟩
              · obtain ⟨e', me', ee⟩ := keys e me
                exact ⟨e', by simp [me'], ee⟩
            · by_cases e : a = s
              · subst e
                rw [fsem_cons_self, fsem_cons_self, fsem_cons_self]
                exact meet_field_sem semc o
              · rw [fsem_cons_ne e, fsem_cons_ne e, fsem_cons_ne e, sem]
          · right
            refine ⟨disj_both h₁ h₂ disj, ?_⟩
            unfold Elixir.Module.Types.Descr.«map_literal_intersection_closed/4»
            simp only [fieldsTerm] at run
            cases o₁ <;> cases o₂ <;> cases bc <;> simp at thrown <;>
              simp [fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», boolAtom,
                isMember, Lynx.Except.andAlso, disp, emp, run]
      · have cmp' : Term.compare (Term.fuel (.atom b) (.atom a)) (.atom b) (.atom a) = .lt := Lynx.Term.compare_gt_iff_lt.mp cmp
        have above : ∀ e ∈ (Term.atom a, Term.tuple #[t₁, boolAtom o₁]) :: xs, Term.compare (Term.fuel (.atom b) e.1) (.atom b) e.1 = .lt := by
          intro e me
          rcases List.mem_cons.mp me with rfl | me
          · exact cmp'
          · exact cmp_lt_trans cmp' (hx e me)
        have absent₁ := lookup_above above
        cases o₂
        · right
          refine ⟨⟨b, fun o ⟨g₁, g₂⟩ => ?_⟩, ?_⟩
          · rw [fsem_none absent₁] at g₁
            rw [fsem_cons_self, fieldSem_mk] at g₂
            rcases g₂ with ⟨-, h⟩ | ⟨x, hx, -⟩
            · cases h
            · simp [hx] at g₁
          · unfold Elixir.Module.Types.Descr.«map_literal_intersection_closed/4»
            simp [fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp, boolAtom, isMember]
        · rcases ih _ ys (by simp; omega) h₁ sy with ⟨l, run, sl, keys, sem⟩ | ⟨disj, run⟩
          · left
            refine ⟨l, ?_, sl, fun e me => ?_, fun s o => ?_⟩
            · unfold Elixir.Module.Types.Descr.«map_literal_intersection_closed/4»
              simpa [fieldsTerm, Lynx.Except.guard, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp, boolAtom,
                isMember] using run
            · obtain ⟨e', me', ee⟩ := keys e me
              exact ⟨e', by simp [me'], ee⟩
            · by_cases e : b = s
              · subst e
                rw [sem, fsem_cons_self, fsem_none (lookup_above hy), fsem_none absent₁, fieldSem_mk]
                constructor
                · rintro ⟨h, -⟩; exact ⟨h, Or.inl ⟨by simpa using h, rfl⟩⟩
                · rintro ⟨h, -⟩; exact ⟨h, h⟩
              · rw [sem, fsem_cons_ne e]
          · right
            refine ⟨disj_cons₂ h₂ above disj, ?_⟩
            unfold Elixir.Module.Types.Descr.«map_literal_intersection_closed/4»
            simpa [fieldsTerm, Lynx.Except.guard, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp, boolAtom,
              isMember] using run

theorem open_closed_valIG (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {Kf m : Nat} (hK : Kf ≤ m) (hm : K ≤ m) {ifun : Term} (inc : ∀ {a}, P a → R a) (rE : ∀ {a}, R a → E a) (hI : IFunI P R den Kf ifun)
    {S : List (Term × Term)} (hS : Safe S) : ∀ N (l₁ l₂ : List (Term × Term)), l₁.length + l₂.length ≤ N →
      FieldsV P l₁ → FieldsV P l₂ →
      InterV R den (Elixir.Module.Types.Descr.«map_literal_intersection_open_closed/4» (D m) (fieldsTerm l₁)
        (fieldsTerm l₂) ifun (.map S)) (.atom "open") (.atom "closed") (.atom "closed") l₁ l₂ l₂ := by
  have tailCase : ∀ (l₁ l₂ : List (Term × Term)), FieldsV P l₁ → FieldsV P l₂ → (l₁ = [] ∨ l₂ = []) →
      InterV R den (Elixir.Module.Types.Descr.«map_literal_intersection_open_closed/4» (D m) (fieldsTerm l₁)
        (fieldsTerm l₂) ifun (.map S)) (.atom "open") (.atom "closed") (.atom "closed") l₁ l₂ l₂ := by
    intro l₁ l₂ h₁ h₂ empty
    have hb := all_list (D m) _ _ _ (fun x => optFlag x) _ (optional_list (E := P) (D m) _ _
      (Erlang.program.«Elixir.Module.Types.Descr:-map_literal_intersection_open_closed/4-fun-0-/1».pure m)
      (fun o => o) open_closed_fun l₁ fun e me => (h₁.1 e me).2)
    cases b : (l₁.map fun e => Term.tuple #[e.1, e.2]).all (fun x => optFlag x)
    · right
      refine ⟨?_, ?_⟩
      · have : (l₁.map fun e => Term.tuple #[e.1, e.2]).any (fun x => !optFlag x) = Bool.true := by
          simpa [List.all_eq_true, List.any_eq_true] using b
        obtain ⟨e, me, t, s, he, ek⟩ := any_required h₁ this
        have : l₂ = [] := by rcases empty with rfl | h; simp at me; exact h
        subst this
        refine ⟨s, fun o ⟨g₁, g₂⟩ => fsem_required (den := den) (tag := "open") h₁ me he ek ?_⟩
        rw [fsem_nil] at g₂
        rcases g₂ with h | h
        · exact absurd h (by decide)
        · rwa [h] at g₁
      · rw [b] at hb
        unfold Elixir.Module.Types.Descr.«map_literal_intersection_open_closed/4»
        rcases empty with rfl | rfl
        · cases l₂ <;> simp [fieldsTerm] at hb ⊢ <;> simp [hb]
        · cases l₁ <;> simp [fieldsTerm] at hb ⊢ <;> simp [hb]
    · left
      have opt := (all_optFlag h₁).mp b
      refine ⟨l₂, ?_, FieldsV.mono (fun _ => inc) h₂, fun e me => ⟨e, me, rfl⟩, fun s o => ?_⟩
      · rw [b] at hb
        unfold Elixir.Module.Types.Descr.«map_literal_intersection_open_closed/4»
        rcases empty with rfl | rfl
        · cases l₂ <;> simp [fieldsTerm] at hb ⊢ <;> simp [hb]
        · cases l₁ <;> simp [fieldsTerm] at hb ⊢ <;> simp [hb]
      · refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
        rcases empty with rfl | rfl
        · exact fsem_nil.mpr (Or.inl rfl)
        · rw [fsem_nil] at h
          rcases h with h | h
          · exact absurd h (by decide)
          · rw [h]; exact fsem_optional opt s
  intro N
  induction N with
  | zero =>
    intro l₁ l₂ size h₁ h₂
    exact tailCase l₁ l₂ h₁ h₂ (Or.inl (List.eq_nil_of_length_eq_zero (by omega)))
  | succ N ih =>
    intro l₁ l₂ size h₁ h₂
    match l₁, l₂ with
    | [], l₂ => exact tailCase [] l₂ h₁ h₂ (Or.inl rfl)
    | x :: xs, [] => exact tailCase (x :: xs) [] h₁ h₂ (Or.inr rfl)
    | (k₁, v₁) :: xs, (k₂, v₂) :: ys =>
      obtain ⟨a, rfl⟩ := (h₁.1 _ List.mem_cons_self).1
      obtain ⟨b, rfl⟩ := (h₂.1 _ List.mem_cons_self).1
      obtain ⟨t₁, o₁, rfl, f₁⟩ := (h₁.1 _ List.mem_cons_self).2
      obtain ⟨t₂, o₂, rfl, f₂⟩ := (h₂.1 _ List.mem_cons_self).2
      have sx := fieldsV_tail h₁
      have sy := fieldsV_tail h₂
      have hx := fieldsV_head h₁
      have hy := fieldsV_head h₂
      simp only [List.length_cons] at size
      rcases cmp : Term.compare (Term.fuel (.atom a) (.atom b)) (.atom a) (.atom b)
      · have above : ∀ e ∈ (Term.atom b, Term.tuple #[t₂, boolAtom o₂]) :: ys, Term.compare (Term.fuel (.atom a) e.1) (.atom a) e.1 = .lt := by
          intro e me
          rcases List.mem_cons.mp me with rfl | me
          · exact cmp
          · exact cmp_lt_trans cmp (hy e me)
        have absent₂ := lookup_above above
        cases o₁
        · right
          refine ⟨⟨a, fun o ⟨g₁, g₂⟩ => ?_⟩, ?_⟩
          · rw [fsem_none absent₂] at g₂
            rw [fsem_cons_self, fieldSem_mk] at g₁
            rcases g₁ with ⟨-, h⟩ | ⟨x, hx, -⟩
            · cases h
            · simp [hx] at g₂
          · unfold Elixir.Module.Types.Descr.«map_literal_intersection_open_closed/4»
            simp [fieldsTerm, Erlang.erlang.«</2», cmp, boolAtom, isMember]
        · rcases ih xs _ (by simp; omega) sx h₂ with ⟨l, run, sl, keys, sem⟩ | ⟨disj, run⟩
          · left
            refine ⟨l, ?_, sl, fun e me => ?_, fun s o => ?_⟩
            · unfold Elixir.Module.Types.Descr.«map_literal_intersection_open_closed/4»
              simpa [fieldsTerm, Lynx.Except.guard, Erlang.erlang.«</2», cmp, boolAtom, isMember] using run
            · obtain ⟨e', me', ee⟩ := keys e me
              exact ⟨e', by simp [me'], ee⟩
            · by_cases e : a = s
              · subst e
                rw [sem, fsem_cons_self, fsem_none (lookup_above hx), fsem_none absent₂, fieldSem_mk]
                constructor
                · rintro ⟨-, h⟩; exact ⟨Or.inl ⟨by simpa using h, rfl⟩, h⟩
                · rintro ⟨-, h⟩; exact ⟨Or.inl rfl, h⟩
              · rw [sem, fsem_cons_ne e]
          · right
            refine ⟨disj_cons₁ h₁ above disj, ?_⟩
            unfold Elixir.Module.Types.Descr.«map_literal_intersection_open_closed/4»
            simpa [fieldsTerm, Lynx.Except.guard, Erlang.erlang.«</2», cmp, boolAtom, isMember] using run
      · have ab : a = b := Std.compare_eq_iff_eq.mp (by rw [← atoms_cmp]; exact cmp)
        subst ab
        obtain ⟨c, bc, lc, semc, disp, emp, empSem⟩ := meet_runIG ops dops esem hK hm inc rE hI hS f₁ f₂
        have notLt : ¬(Term.compare (Term.fuel (.atom a) (.atom a)) (.atom a) (.atom a)).isLT = Bool.true := by simp
        have notGt : ¬(Term.compare (Term.fuel (.atom a) (.atom a)) (.atom a) (.atom a)).isGT = Bool.true := by simp
        by_cases thrown : (o₁ && o₂) = Bool.false ∧ bc = Bool.true
        · obtain ⟨o, rfl⟩ := thrown
          right
          refine ⟨⟨a, fun o' ⟨g₁, g₂⟩ => ?_⟩, ?_⟩
          · rw [fsem_cons_self] at g₁ g₂
            exact meet_field_empty semc o (empSem rfl) o' ⟨g₁, g₂⟩
          · unfold Elixir.Module.Types.Descr.«map_literal_intersection_open_closed/4»
            cases o₁ <;> cases o₂ <;> simp at o <;>
              simp [fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», boolAtom,
                isMember, Lynx.Except.andAlso, disp, emp]
        · rcases ih xs ys (by omega) sx sy with ⟨l, run, sl, keys, sem⟩ | ⟨disj, run⟩
          · left
            refine ⟨(.atom a, .tuple #[c, boolAtom (o₁ && o₂)]) :: l, ?_, ?_, fun e me => ?_, fun s o => ?_⟩
            · unfold Elixir.Module.Types.Descr.«map_literal_intersection_open_closed/4»
              simp only [fieldsTerm] at run
              cases o₁ <;> cases o₂ <;> cases bc <;> simp at thrown <;>
                simp [fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», boolAtom,
                  isMember, Lynx.Except.andAlso, disp, emp, run]
            · refine fieldsV_cons ⟨a, rfl⟩ ⟨c, _, rfl, lc⟩ sl fun e me => ?_
              obtain ⟨e', me', ee⟩ := keys e me
              rw [ee]
              exact hy e' me'
            · rcases List.mem_cons.mp me with rfl | me
              · exact ⟨_, List.mem_cons_self, rfl⟩
              · obtain ⟨e', me', ee⟩ := keys e me
                exact ⟨e', by simp [me'], ee⟩
            · by_cases e : a = s
              · subst e
                rw [fsem_cons_self, fsem_cons_self, fsem_cons_self]
                exact meet_field_sem semc o
              · rw [fsem_cons_ne e, fsem_cons_ne e, fsem_cons_ne e, sem]
          · right
            refine ⟨disj_both h₁ h₂ disj, ?_⟩
            unfold Elixir.Module.Types.Descr.«map_literal_intersection_open_closed/4»
            simp only [fieldsTerm] at run
            cases o₁ <;> cases o₂ <;> cases bc <;> simp at thrown <;>
              simp [fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», boolAtom,
                isMember, Lynx.Except.andAlso, disp, emp, run]
      · have cmp' : Term.compare (Term.fuel (.atom b) (.atom a)) (.atom b) (.atom a) = .lt := Lynx.Term.compare_gt_iff_lt.mp cmp
        have above : ∀ e ∈ (Term.atom a, Term.tuple #[t₁, boolAtom o₁]) :: xs, Term.compare (Term.fuel (.atom b) e.1) (.atom b) e.1 = .lt := by
          intro e me
          rcases List.mem_cons.mp me with rfl | me
          · exact cmp'
          · exact cmp_lt_trans cmp' (hx e me)
        have absent₁ := lookup_above above
        rcases ih _ ys (by simp; omega) h₁ sy with ⟨l, run, sl, keys, sem⟩ | ⟨disj, run⟩
        · left
          refine ⟨(.atom b, .tuple #[t₂, boolAtom o₂]) :: l, ?_, ?_, fun e me => ?_, fun s o => ?_⟩
          · unfold Elixir.Module.Types.Descr.«map_literal_intersection_open_closed/4»
            simp [fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp] at run ⊢
            simp [run]
          · refine fieldsV_cons ⟨b, rfl⟩ ⟨t₂, _, rfl, inc f₂⟩ sl fun e me => ?_
            obtain ⟨e', me', ee⟩ := keys e me
            rw [ee]
            exact hy e' me'
          · rcases List.mem_cons.mp me with rfl | me
            · exact ⟨_, by simp, rfl⟩
            · obtain ⟨e', me', ee⟩ := keys e me
              exact ⟨e', by simp [me'], ee⟩
          · by_cases e : b = s
            · subst e
              rw [fsem_cons_self, fsem_cons_self, fsem_none absent₁]
              exact ⟨fun h => ⟨Or.inl rfl, h⟩, fun h => h.2⟩
            · rw [fsem_cons_ne e, fsem_cons_ne e, sem]
        · right
          refine ⟨disj_cons₂ h₂ above disj, ?_⟩
          unfold Elixir.Module.Types.Descr.«map_literal_intersection_open_closed/4»
          simp [fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp] at run ⊢
          simp [run]

/-- Domains intersect kind by kind, dropping the kinds whose intersection is empty. -/
theorem domain_fields_valG (ops : ElemOk E K) (_dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {m : Nat} (hm : K ≤ m)
    (inc : ∀ {a}, P a → R a) (rE : ∀ {a}, R a → E a) (bi : ∀ {a b c}, P a → P b → (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) → R c)
    {S : List (Term × Term)} (hS : Safe S) : ∀ N (l₁ l₂ : List (Term × Term)), l₁.length + l₂.length ≤ N →
      DomsV P l₁ → DomsV P l₂ → ∃ l : List (Term × Term),
        Elixir.Module.Types.Descr.«map_domain_intersection_fields/3» (D m) (fieldsTerm l₁) (fieldsTerm l₂) (.map S) =
          .ok (fieldsTerm l) ∧ DomsV R l ∧ (∀ e ∈ l, ∃ e' ∈ l₁, e.1 = e'.1) ∧
        ∀ (s : String) v, (∃ T, mapLookup l (.atom s) = some T ∧ den T v) ↔
          (∃ T, mapLookup l₁ (.atom s) = some T ∧ den T v) ∧ (∃ T, mapLookup l₂ (.atom s) = some T ∧ den T v) := by
  intro N
  induction N with
  | zero =>
    intro l₁ l₂ size _ _
    have : l₁ = [] ∧ l₂ = [] := by constructor <;> (apply List.eq_nil_of_length_eq_zero; omega)
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨[], by rw [Elixir.Module.Types.Descr.«map_domain_intersection_fields/3».eq_def]; simp [fieldsTerm, Term.list],
      ⟨by simp, by simp⟩, by simp, fun s v => by simp [mapLookup]⟩
  | succ N ih =>
    intro l₁ l₂ size d₁ d₂
    have tail : ∀ {x : Term × Term} {xs : List (Term × Term)}, DomsV P (x :: xs) → DomsV P xs :=
      fun d => ⟨fun e me => d.1 e (List.mem_cons_of_mem _ me), (List.pairwise_cons.mp d.2).2⟩
    match l₁, l₂ with
    | [], l₂ =>
      exact ⟨[], by rw [Elixir.Module.Types.Descr.«map_domain_intersection_fields/3».eq_def]; cases l₂ <;> simp [fieldsTerm, Term.list],
        ⟨by simp, by simp⟩, by simp, fun s v => by simp [mapLookup]⟩
    | x :: xs, [] =>
      exact ⟨[], by rw [Elixir.Module.Types.Descr.«map_domain_intersection_fields/3».eq_def]; simp [fieldsTerm, Term.list],
        ⟨by simp, by simp⟩, by simp, fun s v => by simp [mapLookup]⟩
    | (k₁, T₁) :: xs, (k₂, T₂) :: ys =>
      obtain ⟨⟨a, rfl, -⟩, E₁⟩ := d₁.1 _ List.mem_cons_self
      obtain ⟨⟨b, rfl, -⟩, E₂⟩ := d₂.1 _ List.mem_cons_self
      have h₁ := (List.pairwise_cons.mp d₁.2).1
      have h₂ := (List.pairwise_cons.mp d₂.2).1
      simp only [List.length_cons] at size
      -- lookups at a key below every key of a list find nothing
      have below : ∀ {c : String} {zs : List (Term × Term)}, (∀ z ∈ zs, Term.compare (Term.fuel (.atom c) z.1) (.atom c) z.1 = .lt) →
          ∀ T v, ¬(mapLookup zs (.atom c) = some T ∧ den T v) := fun hz T v ⟨h, _⟩ => by
        rw [lookup_above hz] at h; cases h
      rcases cmp : Term.compare (Term.fuel (.atom a) (.atom b)) (.atom a) (.atom b)
      · obtain ⟨l, run, dl, keys, sem⟩ := ih xs ((.atom b, T₂) :: ys) (by simp; omega) (tail d₁) d₂
        refine ⟨l, ?_, dl, fun e me => ?_, fun s v => ?_⟩
        · rw [Elixir.Module.Types.Descr.«map_domain_intersection_fields/3».eq_def, ← run]
          simp [fieldsTerm, Term.list, Erlang.erlang.«</2», cmp]
        · obtain ⟨e', me', ee⟩ := keys e me; exact ⟨e', List.mem_cons_of_mem _ me', ee⟩
        · by_cases as : a = s
          · subst as
            have nb : ∀ z ∈ (Term.atom b, T₂) :: ys, Term.compare (Term.fuel (.atom a) z.1) (.atom a) z.1 = .lt := fun z mz => by
              rcases List.mem_cons.mp mz with rfl | mz
              · exact cmp
              · exact cmp_lt_trans cmp (h₂ z mz)
            rw [sem]
            constructor
            · rintro ⟨-, T, h, hv⟩; exact absurd ⟨h, hv⟩ (below nb T v)
            · rintro ⟨-, T, h, hv⟩; exact absurd ⟨h, hv⟩ (below nb T v)
          · have e₁ : mapLookup ((.atom a, T₁) :: xs) (.atom s) = mapLookup xs (.atom s) := by
              rw [lookup_cons_atom, ite_eq_right as]
            rw [e₁]; exact sem s v
      · have ab : a = b := Std.compare_eq_iff_eq.mp (by rw [← atoms_cmp]; exact cmp)
        subst ab
        obtain ⟨c, hc, inter⟩ := ops.inter (rE (inc E₁)) (rE (inc E₂))
        have semc := esem.inter (rE (inc E₁)) (rE (inc E₂)) hm (inter m hm)
        obtain ⟨bc, empty⟩ := ops.empty hc S
        have semE : bc = Bool.true → ∀ v, ¬den c v := fun h => by subst h; exact esem.sound hc hS hm (empty m hm)
        obtain ⟨l, run, dl, keys, sem⟩ := ih xs ys (by omega) (tail d₁) (tail d₂)
        have r := run
        simp only [fieldsTerm] at r
        have rest : ∀ z ∈ l, Term.compare (Term.fuel (.atom a) z.1) (.atom a) z.1 = .lt := fun z mz => by
          obtain ⟨e', me', ee⟩ := keys z mz; rw [ee]; exact h₁ e' me'
        cases bc
        · refine ⟨(.atom a, c) :: l, ?_, ⟨fun e me => ?_, List.pairwise_cons.mpr ⟨rest, dl.2⟩⟩, fun e me => ?_,
            fun s v => ?_⟩
          · rw [Elixir.Module.Types.Descr.«map_domain_intersection_fields/3».eq_def]
            simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2»,
              inter m hm, empty m hm, boolAtom, isMember, r]
          · rcases List.mem_cons.mp me with rfl | me
            · exact ⟨(d₁.1 _ List.mem_cons_self).1.imp fun _ h => h, bi E₁ E₂ inter⟩
            · exact dl.1 e me
          · rcases List.mem_cons.mp me with rfl | me
            · exact ⟨_, List.mem_cons_self, rfl⟩
            · obtain ⟨e', me', ee⟩ := keys e me; exact ⟨e', List.mem_cons_of_mem _ me', ee⟩
          · by_cases as : a = s
            · subst as
              simp only [lookup_cons_atom]
              simp [semc]
            · have e₁ : mapLookup ((.atom a, T₁) :: xs) (.atom s) = mapLookup xs (.atom s) := by
                rw [lookup_cons_atom, ite_eq_right as]
              have e₂ : mapLookup ((.atom a, T₂) :: ys) (.atom s) = mapLookup ys (.atom s) := by
                rw [lookup_cons_atom, ite_eq_right as]
              have e₀ : mapLookup ((.atom a, c) :: l) (.atom s) = mapLookup l (.atom s) := by
                rw [lookup_cons_atom, ite_eq_right as]
              rw [e₀, e₁, e₂]; exact sem s v
        · refine ⟨l, ?_, dl, fun e me => ?_, fun s v => ?_⟩
          · rw [Elixir.Module.Types.Descr.«map_domain_intersection_fields/3».eq_def]
            simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2»,
              inter m hm, empty m hm, boolAtom, isMember, r]
          · obtain ⟨e', me', ee⟩ := keys e me; exact ⟨e', List.mem_cons_of_mem _ me', ee⟩
          · by_cases as : a = s
            · subst as
              have l₁' : mapLookup ((.atom a, T₁) :: xs) (.atom a) = some T₁ := by simp [lookup_cons_atom]
              have l₂' : mapLookup ((.atom a, T₂) :: ys) (.atom a) = some T₂ := by simp [lookup_cons_atom]
              rw [l₁', l₂']
              constructor
              · rintro ⟨T, h, hv⟩; exact absurd ⟨h, hv⟩ (below rest T v)
              · rintro ⟨⟨_, e₁, hv₁⟩, ⟨_, e₂, hv₂⟩⟩
                cases e₁; cases e₂
                exact absurd ((semc v).mpr ⟨hv₁, hv₂⟩) (semE rfl v)
            · have e₁ : mapLookup ((.atom a, T₁) :: xs) (.atom s) = mapLookup xs (.atom s) := by
                rw [lookup_cons_atom, ite_eq_right as]
              have e₂ : mapLookup ((.atom a, T₂) :: ys) (.atom s) = mapLookup ys (.atom s) := by
                rw [lookup_cons_atom, ite_eq_right as]
              rw [e₁, e₂]; exact sem s v
      · have cmp' : Term.compare (Term.fuel (.atom b) (.atom a)) (.atom b) (.atom a) = .lt := Lynx.Term.compare_gt_iff_lt.mp cmp
        obtain ⟨l, run, dl, keys, sem⟩ := ih ((.atom a, T₁) :: xs) ys (by simp; omega) d₁ (tail d₂)
        refine ⟨l, ?_, dl, keys, fun s v => ?_⟩
        · have r := run
          simp only [fieldsTerm] at r
          rw [Elixir.Module.Types.Descr.«map_domain_intersection_fields/3».eq_def]
          simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp]
          exact r
        · by_cases bs : b = s
          · subst bs
            have na : ∀ z ∈ (Term.atom a, T₁) :: xs, Term.compare (Term.fuel (.atom b) z.1) (.atom b) z.1 = .lt := fun z mz => by
              rcases List.mem_cons.mp mz with rfl | mz
              · exact cmp'
              · exact cmp_lt_trans cmp' (h₁ z mz)
            rw [sem]
            constructor
            · rintro ⟨⟨T, h, hv⟩, -⟩; exact absurd ⟨h, hv⟩ (below na T v)
            · rintro ⟨⟨T, h, hv⟩, -⟩; exact absurd ⟨h, hv⟩ (below na T v)
          · have e₂ : mapLookup ((.atom b, T₂) :: ys) (.atom s) = mapLookup ys (.atom s) := by
              rw [lookup_cons_atom, ite_eq_right bs]
            rw [e₂]; exact sem s v

theorem domain_inter_valG (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {m : Nat} (hm : K ≤ m)
    (inc : ∀ {a}, P a → R a) (rE : ∀ {a}, R a → E a) (bi : ∀ {a b c}, P a → P b → (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) → R c)
    {S : List (Term × Term)} (hS : Safe S) {t₁ t₂ : Term} (g₁ : TagV P t₁) (g₂ : TagV P t₂) :
    ∃ tR, Elixir.Module.Types.Descr.«map_domain_intersection/3» (D m) t₁ t₂ (.map S) = .ok tR ∧ TagV R tR ∧
      ∀ (kind : String) o, TagSem den tR kind o ↔ TagSem den t₁ kind o ∧ TagSem den t₂ kind o := by
  have hnone := (sem_none ops dops esem).2
  have closedL : ∀ t, ∀ kind (o : Option V), TagSem den (.atom "closed") kind o ↔ TagSem den (.atom "closed") kind o ∧ TagSem den t kind o :=
    fun t kind o => ⟨fun h => ⟨h, by rw [tagSem_closed'.mp h]; exact tagSem_none _ _⟩, fun h => h.1⟩
  rcases g₁ with rfl | rfl | ⟨dl₁, rfl, d₁⟩
  · refine ⟨t₂, ?_, TagV.mono (fun _ h => inc h) g₂, fun kind o => ⟨fun h => ⟨Or.inl rfl, h⟩, fun h => h.2⟩⟩
    rw [Elixir.Module.Types.Descr.«map_domain_intersection/3».eq_def]
    rcases g₂ with rfl | rfl | ⟨dl₂, rfl, _⟩ <;> simp [fieldsTerm_ne_atom]
  · exact ⟨_, by rw [Elixir.Module.Types.Descr.«map_domain_intersection/3».eq_def]; simp, Or.inr (Or.inl rfl), closedL t₂⟩
  · rcases g₂ with rfl | rfl | ⟨dl₂, rfl, d₂⟩
    · exact ⟨_, by rw [Elixir.Module.Types.Descr.«map_domain_intersection/3».eq_def]; simp [fieldsTerm_ne_atom],
        TagV.mono (fun _ h => inc h) (Or.inr (Or.inr ⟨dl₁, rfl, d₁⟩)), fun kind o => ⟨fun h => ⟨h, Or.inl rfl⟩, fun h => h.1⟩⟩
    · exact ⟨_, by rw [Elixir.Module.Types.Descr.«map_domain_intersection/3».eq_def]; simp [fieldsTerm_ne_atom],
        Or.inr (Or.inl rfl), fun kind o => (closedL (fieldsTerm dl₁) kind o).trans And.comm⟩
    · obtain ⟨l, run, dl, -, sem⟩ := domain_fields_valG ops dops esem hm inc rE bi hS _ dl₁ dl₂ (Nat.le_refl _) d₁ d₂
      have step : Elixir.Module.Types.Descr.«map_domain_intersection/3» (D m) (fieldsTerm dl₁) (fieldsTerm dl₂)
          (.map S) = (match fieldsTerm l with
            | .nil => Except.ok (Term.atom "closed")
            | t => Except.ok t) := by
        have ne₁ := fieldsTerm_ne_atom dl₁
        have ne₂ := fieldsTerm_ne_atom dl₂
        have r := run
        generalize fieldsTerm dl₁ = T₁ at r ne₁
        generalize fieldsTerm dl₂ = T₂ at r ne₂
        rw [Elixir.Module.Types.Descr.«map_domain_intersection/3».eq_def]
        split
        · exact absurd rfl (ne₁ "closed")
        · exact absurd rfl (ne₂ "closed")
        · exact absurd rfl (ne₁ "open")
        · exact absurd rfl (ne₂ "open")
        · simp only [r]
          cases fieldsTerm l <;> rfl
      have both : ∀ kind o, (TagSem den (fieldsTerm dl₁) kind o ∧ TagSem den (fieldsTerm dl₂) kind o) ↔
          (o = Option.none ∨ ∃ v T, o = some v ∧ mapLookup l (.atom kind) = some T ∧ den T v) := by
        intro kind o
        rw [tagSem_dom_iff hnone, tagSem_dom_iff hnone]
        rcases o with _ | v
        · simp
        · have := sem kind v
          simp only [reduceCtorEq, false_or, Option.some.injEq] at this ⊢
          simp only [exists_and_left, exists_eq_left'] at this ⊢
          exact this.symm
      cases l with
      | nil =>
        refine ⟨_, by rw [step]; rfl, Or.inr (Or.inl rfl), fun kind o => ?_⟩
        rw [both, tagSem_closed']
        simp [mapLookup]
      | cons x xs =>
        refine ⟨_, by rw [step]; simp [fieldsTerm, Term.list], Or.inr (Or.inr ⟨x :: xs, rfl, dl⟩), fun kind o => ?_⟩
        rw [both, tagSem_dom_iff hnone]

theorem merge_fun_valIG (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {Kf n : Nat} (hK : Kf ≤ n) (hn : K ≤ n) {ifun : Term} (inc : ∀ {a}, P a → R a) (rE : ∀ {a}, R a → E a) (hI : IFunI P R den Kf ifun) {S : List (Term × Term)}
    (hS : Safe S) (key : Term) {t₁ t₂ : Term} (f₁ : P t₁) (f₂ : P t₂) (o₁ o₂ : Bool) :
    ∃ c, R c ∧ (∀ x, den c x ↔ den t₁ x ∧ den t₂ x) ∧
      ((Elixir.Module.Types.Descr.«-map_literal_intersection/6-fun-0-/5» (D n) ifun (.map S) key
          (.tuple #[t₁, boolAtom o₁]) (.tuple #[t₂, boolAtom o₂]) = .ok (.tuple #[c, boolAtom (o₁ && o₂)])) ∨
       (((o₁ && o₂) = Bool.false ∧ ∀ x, ¬den c x) ∧
        Elixir.Module.Types.Descr.«-map_literal_intersection/6-fun-0-/5» (D n) ifun (.map S) key
          (.tuple #[t₁, boolAtom o₁]) (.tuple #[t₂, boolAtom o₂]) = .error (Exception.throw (.atom "empty")))) := by
  obtain ⟨c, bc, lc, semc, disp, emp, empSem⟩ := meet_runIG ops dops esem hK hn inc rE hI hS f₁ f₂
  refine ⟨c, lc, semc, ?_⟩
  by_cases thrown : (o₁ && o₂) = Bool.false ∧ bc = Bool.true
  · obtain ⟨o, rfl⟩ := thrown
    right
    refine ⟨⟨o, empSem rfl⟩, ?_⟩
    unfold Elixir.Module.Types.Descr.«-map_literal_intersection/6-fun-0-/5»
    cases o₁ <;> cases o₂ <;> simp at o <;>
      simp [boolAtom, Lynx.Except.andAlso, disp, emp, isMember]
  · left
    unfold Elixir.Module.Types.Descr.«-map_literal_intersection/6-fun-0-/5»
    cases o₁ <;> cases o₂ <;> cases bc <;> simp at thrown <;>
      simp [boolAtom, Lynx.Except.andAlso, disp, emp, isMember]

/-- `orddict:merge/3` of open literals on value maps. -/
theorem merge_valIG (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {Kf n : Nat} (hK : Kf ≤ n) (hn : K ≤ n) {ifun : Term} (inc : ∀ {a}, P a → R a) (rE : ∀ {a}, R a → E a) (hI : IFunI P R den Kf ifun) {S : List (Term × Term)}
    (hS : Safe S) : ∀ N (l₁ l₂ : List (Term × Term)), l₁.length + l₂.length ≤ N → FieldsV P l₁ → FieldsV P l₂ →
      InterV R den (Erlang.orddict.«merge/3» (D (n + 1)) (mergeFunV ifun S) (fieldsTerm l₁) (fieldsTerm l₂))
        (Term.atom "open") (Term.atom "open") (Term.atom "open") l₁ l₂ (l₁ ++ l₂) := by
  intro N
  induction N with
  | zero =>
    intro l₁ l₂ size h₁ h₂
    have : l₁ = [] ∧ l₂ = [] := by constructor <;> (apply List.eq_nil_of_length_eq_zero; omega)
    obtain ⟨rfl, rfl⟩ := this
    left
    refine ⟨[], ?_, FieldsV.mono (fun _ => inc) h₁, by simp, fun s o => by simp [fsem_nil]⟩
    unfold Erlang.orddict.«merge/3»
    simp [fieldsTerm, mergeFunV, Erlang.erlang.«is_function/2»]
  | succ N ih =>
    intro l₁ l₂ size h₁ h₂
    match l₁, l₂ with
    | [], l₂ =>
      left
      refine ⟨l₂, ?_, FieldsV.mono (fun _ => inc) h₂, fun e me => ⟨e, by simp [me], rfl⟩, fun s o => by simp [fsem_nil]⟩
      unfold Erlang.orddict.«merge/3»
      cases l₂ <;> simp [fieldsTerm, mergeFunV, Erlang.erlang.«is_function/2»]
    | x :: xs, [] =>
      left
      refine ⟨x :: xs, ?_, FieldsV.mono (fun _ => inc) h₁, fun e me => ⟨e, by simp at me ⊢; exact me, rfl⟩, fun s o => by simp [fsem_nil]⟩
      unfold Erlang.orddict.«merge/3»
      simp [fieldsTerm, mergeFunV, Erlang.erlang.«is_function/2»]
    | (k₁, v₁) :: xs, (k₂, v₂) :: ys =>
      obtain ⟨a, rfl⟩ := (h₁.1 _ List.mem_cons_self).1
      obtain ⟨b, rfl⟩ := (h₂.1 _ List.mem_cons_self).1
      obtain ⟨t₁, o₁, rfl, f₁⟩ := (h₁.1 _ List.mem_cons_self).2
      obtain ⟨t₂, o₂, rfl, f₂⟩ := (h₂.1 _ List.mem_cons_self).2
      have sx := fieldsV_tail h₁
      have sy := fieldsV_tail h₂
      have hx := fieldsV_head h₁
      have hy := fieldsV_head h₂
      simp only [List.length_cons] at size
      rcases cmp : Term.compare (Term.fuel (.atom a) (.atom b)) (.atom a) (.atom b)
      · have above : ∀ e ∈ (Term.atom b, Term.tuple #[t₂, boolAtom o₂]) :: ys, Term.compare (Term.fuel (.atom a) e.1) (.atom a) e.1 = .lt := by
          intro e me
          rcases List.mem_cons.mp me with rfl | me
          · exact cmp
          · exact cmp_lt_trans cmp (hy e me)
        rcases ih xs _ (by simp; omega) sx h₂ with ⟨l, run, sl, keys, sem⟩ | ⟨disj, run⟩
        · left
          refine ⟨(.atom a, .tuple #[t₁, boolAtom o₁]) :: l, ?_, ?_, fun e me => ?_, fun s o => ?_⟩
          · unfold Erlang.orddict.«merge/3»
            simp [fieldsTerm, Erlang.erlang.«</2», cmp] at run ⊢
            simp [run]
          · refine fieldsV_cons ⟨a, rfl⟩ ⟨t₁, _, rfl, inc f₁⟩ sl fun e me => ?_
            obtain ⟨e', me', ee⟩ := keys e me
            rw [ee]
            rcases List.mem_append.mp me' with m' | m'
            · exact hx e' m'
            · exact above e' m'
          · rcases List.mem_cons.mp me with rfl | me
            · exact ⟨_, by simp, rfl⟩
            · obtain ⟨e', me', ee⟩ := keys e me
              exact ⟨e', by rcases List.mem_append.mp me' with h | h <;> simp [h], ee⟩
          · by_cases e : a = s
            · subst e
              rw [fsem_cons_self, fsem_cons_self, fsem_none (lookup_above above)]
              exact ⟨fun h => ⟨h, Or.inl rfl⟩, fun h => h.1⟩
            · rw [fsem_cons_ne e, fsem_cons_ne e, sem]
        · right
          refine ⟨disj_cons₁ h₁ above disj, ?_⟩
          unfold Erlang.orddict.«merge/3»
          simp [fieldsTerm, Erlang.erlang.«</2», cmp] at run ⊢
          simp [run]
      · have ab : a = b := Std.compare_eq_iff_eq.mp (by rw [← atoms_cmp]; exact cmp)
        subst ab
        obtain ⟨c, lc, semc, lam | ⟨thrown, lam⟩⟩ := merge_fun_valIG ops dops esem hK hn inc rE hI hS (.atom a) f₁ f₂ o₁ o₂
        · rcases ih xs ys (by omega) sx sy with ⟨l, run, sl, keys, sem⟩ | ⟨disj, run⟩
          · left
            refine ⟨(.atom a, .tuple #[c, boolAtom (o₁ && o₂)]) :: l, ?_, ?_, fun e me => ?_, fun s o => ?_⟩
            · unfold Erlang.orddict.«merge/3»
              simp [fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», mergeFunV,
                Erlang.program.«Elixir.Module.Types.Descr:-map_literal_intersection/6-fun-0-/3».pure] at run ⊢
              simp [lam, run]
            · refine fieldsV_cons ⟨a, rfl⟩ ⟨c, _, rfl, lc⟩ sl fun e me => ?_
              obtain ⟨e', me', ee⟩ := keys e me
              rw [ee]
              rcases List.mem_append.mp me' with m' | m'
              · exact hx e' m'
              · exact hy e' m'
            · rcases List.mem_cons.mp me with rfl | me
              · exact ⟨_, List.mem_cons_self, rfl⟩
              · obtain ⟨e', me', ee⟩ := keys e me
                exact ⟨e', by rcases List.mem_append.mp me' with h | h <;> simp [h], ee⟩
            · by_cases e : a = s
              · subst e
                rw [fsem_cons_self, fsem_cons_self, fsem_cons_self]
                exact meet_field_sem semc o
              · rw [fsem_cons_ne e, fsem_cons_ne e, fsem_cons_ne e, sem]
          · right
            refine ⟨disj_both h₁ h₂ disj, ?_⟩
            unfold Erlang.orddict.«merge/3»
            simp [fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», mergeFunV,
              Erlang.program.«Elixir.Module.Types.Descr:-map_literal_intersection/6-fun-0-/3».pure] at run ⊢
            simp [lam, run]
        · right
          refine ⟨⟨a, fun o' ⟨g₁, g₂⟩ => ?_⟩, ?_⟩
          · rw [fsem_cons_self] at g₁ g₂
            exact meet_field_empty semc thrown.1 thrown.2 o' ⟨g₁, g₂⟩
          · unfold Erlang.orddict.«merge/3»
            simp [fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», mergeFunV,
              Erlang.program.«Elixir.Module.Types.Descr:-map_literal_intersection/6-fun-0-/3».pure]
            simp [lam]
      · have cmp' : Term.compare (Term.fuel (.atom b) (.atom a)) (.atom b) (.atom a) = .lt := Lynx.Term.compare_gt_iff_lt.mp cmp
        have above : ∀ e ∈ (Term.atom a, Term.tuple #[t₁, boolAtom o₁]) :: xs, Term.compare (Term.fuel (.atom b) e.1) (.atom b) e.1 = .lt := by
          intro e me
          rcases List.mem_cons.mp me with rfl | me
          · exact cmp'
          · exact cmp_lt_trans cmp' (hx e me)
        rcases ih _ ys (by simp; omega) h₁ sy with ⟨l, run, sl, keys, sem⟩ | ⟨disj, run⟩
        · left
          refine ⟨(.atom b, .tuple #[t₂, boolAtom o₂]) :: l, ?_, ?_, fun e me => ?_, fun s o => ?_⟩
          · unfold Erlang.orddict.«merge/3»
            simp [fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp] at run ⊢
            simp [run]
          · refine fieldsV_cons ⟨b, rfl⟩ ⟨t₂, _, rfl, inc f₂⟩ sl fun e me => ?_
            obtain ⟨e', me', ee⟩ := keys e me
            rw [ee]
            rcases List.mem_append.mp me' with m' | m'
            · exact above e' m'
            · exact hy e' m'
          · rcases List.mem_cons.mp me with rfl | me
            · exact ⟨_, by simp, rfl⟩
            · obtain ⟨e', me', ee⟩ := keys e me
              exact ⟨e', by simp only [List.mem_append, List.mem_cons] at me'; rcases me' with (h | h) | h <;> simp [h], ee⟩
          · by_cases e : b = s
            · subst e
              rw [fsem_cons_self, fsem_cons_self, fsem_none (lookup_above above)]
              exact ⟨fun h => ⟨Or.inl rfl, h⟩, fun h => h.2⟩
            · rw [fsem_cons_ne e, fsem_cons_ne e, sem]
        · right
          refine ⟨disj_cons₂ h₂ above disj, ?_⟩
          unfold Erlang.orddict.«merge/3»
          simp [fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp] at run ⊢
          simp [run]

theorem merge_defaults_valIG (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {Kf n : Nat} (hK : Kf ≤ n) (hn : K ≤ n) {ifun : Term} (inc : ∀ {a}, P a → R a) (rE : ∀ {a}, R a → E a) (pT : P (.atom "term")) (pN : P (.map [])) (hI : IFunI P R den Kf ifun)
    {S : List (Term × Term)} (hS : Safe S) {t₁ t₂ tR : Term} (g₁ : TagV P t₁) (g₂ : TagV P t₂)
    (htag : ∀ o, TagSem den tR "atom" o ↔ TagSem den t₁ "atom" o ∧ TagSem den t₂ "atom" o) :
    ∀ N (l₁ l₂ : List (Term × Term)), l₁.length + l₂.length ≤ N → FieldsV P l₁ → FieldsV P l₂ →
      InterV R den (Elixir.Module.Types.Descr.«fields_merge_with_defaults/5» (D (n + 1)) (fieldsTerm l₁) (tagField t₁)
        (fieldsTerm l₂) (tagField t₂) (mergeFunV₁ ifun S)) t₁ t₂ tR l₁ l₂ (l₁ ++ l₂) := by
  have df₁ : tagField t₁ = .tuple #[tagType t₁ "atom", boolAtom Bool.true] := rfl
  have df₂ : tagField t₂ = .tuple #[tagType t₂ "atom", boolAtom Bool.true] := rfl
  have E₁ := tagType_valueP pT pN g₁ "atom"
  have E₂ := tagType_valueP pT pN g₂ "atom"
  have dsem₁ : ∀ {l : List (Term × Term)} {s : String}, mapLookup l (.atom s) = Option.none → ∀ o,
      FSem den t₁ l s o ↔ FieldSem den (.tuple #[tagType t₁ "atom", boolAtom Bool.true]) o := fun h o => by
    rw [← df₁, fieldSem_tagV ops dops esem (TagV.mono (fun _ h => rE (inc h)) g₁)]; simp only [FSem, h]
  have dsem₂ : ∀ {l : List (Term × Term)} {s : String}, mapLookup l (.atom s) = Option.none → ∀ o,
      FSem den t₂ l s o ↔ FieldSem den (.tuple #[tagType t₂ "atom", boolAtom Bool.true]) o := fun h o => by
    rw [← df₂, fieldSem_tagV ops dops esem (TagV.mono (fun _ h => rE (inc h)) g₂)]; simp only [FSem, h]
  -- a key of the first literal only, meeting the default field of the second
  have stepL : ∀ (a : String) (u₁ : Term) (p₁ : Bool) (xs l₂ : List (Term × Term)),
      P u₁ → FieldsV P ((.atom a, .tuple #[u₁, boolAtom p₁]) :: xs) → FieldsV P l₂ →
      (∀ e ∈ l₂, Term.compare (Term.fuel (.atom a) e.1) (.atom a) e.1 = .lt) →
      InterV R den (Elixir.Module.Types.Descr.«fields_merge_with_defaults/5» (D (n + 1)) (fieldsTerm xs) (tagField t₁)
        (fieldsTerm l₂) (tagField t₂) (mergeFunV₁ ifun S)) t₁ t₂ tR xs l₂ (xs ++ l₂) →
      InterV R den (Elixir.Module.Types.Descr.«-map_literal_intersection/6-fun-0-/5» (D n) ifun (.map S) (.atom a)
          (.tuple #[u₁, boolAtom p₁]) (tagField t₂) >>= fun c =>
        Elixir.Module.Types.Descr.«fields_merge_with_defaults/5» (D (n + 1)) (fieldsTerm xs) (tagField t₁)
          (fieldsTerm l₂) (tagField t₂) (mergeFunV₁ ifun S) >>= fun t => pure (Term.cons (.tuple #[.atom a, c]) t))
        t₁ t₂ tR ((Term.atom a, Term.tuple #[u₁, boolAtom p₁]) :: xs) l₂ (((Term.atom a, Term.tuple #[u₁, boolAtom p₁]) :: xs) ++ l₂) := by
    intro a u₁ p₁ xs l₂ f₁ h₁ h₂ above ih
    obtain ⟨c, lc, semc, lam | ⟨thrown, lam⟩⟩ := merge_fun_valIG ops dops esem hK hn inc rE hI hS (.atom a) f₁ E₂ p₁ Bool.true <;>
      rw [← df₂] at lam
    · rcases ih with ⟨l, run, sl, keys, sem⟩ | ⟨disj, run⟩
      · left
        refine ⟨(.atom a, .tuple #[c, boolAtom (p₁ && Bool.true)]) :: l, by simp [lam, run, fieldsTerm_cons], ?_,
          fun e me => ?_, fun s o => ?_⟩
        · refine fieldsV_cons ⟨a, rfl⟩ ⟨c, _, rfl, lc⟩ sl fun e me => ?_
          obtain ⟨e', me', ee⟩ := keys e me
          rw [ee]
          rcases List.mem_append.mp me' with m' | m'
          · exact fieldsV_head h₁ e' m'
          · exact above e' m'
        · rcases List.mem_cons.mp me with rfl | me
          · exact ⟨_, List.mem_cons_self, rfl⟩
          · obtain ⟨e', me', ee⟩ := keys e me
            exact ⟨e', List.mem_cons_of_mem _ me', ee⟩
        · by_cases e : a = s
          · subst e
            rw [fsem_cons_self, fsem_cons_self, dsem₂ (lookup_above above)]
            exact meet_field_sem semc o
          · rw [fsem_cons_ne e, fsem_cons_ne e, sem]
      · right
        exact ⟨disj_cons₁ h₁ above disj, by simp [lam, run]⟩
    · right
      refine ⟨⟨a, fun o ⟨g₁', g₂'⟩ => meet_field_empty semc thrown.1 thrown.2 o
        ⟨(fsem_cons_self _ _ _ _ _).mp g₁', (dsem₂ (lookup_above above) o).mp g₂'⟩⟩, by simp [lam]⟩
  -- a key of the second literal only, meeting the default field of the first
  have stepR : ∀ (b : String) (u₂ : Term) (p₂ : Bool) (l₁ ys : List (Term × Term)),
      P u₂ → FieldsV P l₁ → FieldsV P ((.atom b, .tuple #[u₂, boolAtom p₂]) :: ys) →
      (∀ e ∈ l₁, Term.compare (Term.fuel (.atom b) e.1) (.atom b) e.1 = .lt) →
      InterV R den (Elixir.Module.Types.Descr.«fields_merge_with_defaults/5» (D (n + 1)) (fieldsTerm l₁) (tagField t₁)
        (fieldsTerm ys) (tagField t₂) (mergeFunV₁ ifun S)) t₁ t₂ tR l₁ ys (l₁ ++ ys) →
      InterV R den (Elixir.Module.Types.Descr.«-map_literal_intersection/6-fun-0-/5» (D n) ifun (.map S) (.atom b)
          (tagField t₁) (.tuple #[u₂, boolAtom p₂]) >>= fun c =>
        Elixir.Module.Types.Descr.«fields_merge_with_defaults/5» (D (n + 1)) (fieldsTerm l₁) (tagField t₁)
          (fieldsTerm ys) (tagField t₂) (mergeFunV₁ ifun S) >>= fun t => pure (Term.cons (.tuple #[.atom b, c]) t))
        t₁ t₂ tR l₁ ((Term.atom b, Term.tuple #[u₂, boolAtom p₂]) :: ys) (l₁ ++ (Term.atom b, Term.tuple #[u₂, boolAtom p₂]) :: ys) := by
    intro b u₂ p₂ l₁ ys f₂ h₁ h₂ above ih
    obtain ⟨c, lc, semc, lam | ⟨thrown, lam⟩⟩ := merge_fun_valIG ops dops esem hK hn inc rE hI hS (.atom b) E₁ f₂ Bool.true p₂ <;>
      rw [← df₁] at lam
    · rcases ih with ⟨l, run, sl, keys, sem⟩ | ⟨disj, run⟩
      · left
        refine ⟨(.atom b, .tuple #[c, boolAtom (Bool.true && p₂)]) :: l, by simp [lam, run, fieldsTerm_cons], ?_,
          fun e me => ?_, fun s o => ?_⟩
        · refine fieldsV_cons ⟨b, rfl⟩ ⟨c, _, rfl, lc⟩ sl fun e me => ?_
          obtain ⟨e', me', ee⟩ := keys e me
          rw [ee]
          rcases List.mem_append.mp me' with m' | m'
          · exact above e' m'
          · exact fieldsV_head h₂ e' m'
        · rcases List.mem_cons.mp me with rfl | me
          · exact ⟨(.atom b, .tuple #[u₂, boolAtom p₂]), by simp, rfl⟩
          · obtain ⟨e', me', ee⟩ := keys e me
            exact ⟨e', by rcases List.mem_append.mp me' with h | h <;> simp [h], ee⟩
        · by_cases e : b = s
          · subst e
            rw [fsem_cons_self, fsem_cons_self, dsem₁ (lookup_above above)]
            exact meet_field_sem semc o
          · rw [fsem_cons_ne e, fsem_cons_ne e, sem]
      · right
        exact ⟨disj_cons₂ h₂ above disj, by simp [lam, run]⟩
    · right
      refine ⟨⟨b, fun o ⟨g₁', g₂'⟩ => meet_field_empty semc thrown.1 thrown.2 o
        ⟨(dsem₁ (lookup_above above) o).mp g₁', (fsem_cons_self _ _ _ _ _).mp g₂'⟩⟩, by simp [lam]⟩
  have lk : ∀ s : String, mapLookup ([] : List (Term × Term)) (.atom s) = Option.none := fun s => by simp [mapLookup]
  intro N
  induction N with
  | zero =>
    intro l₁ l₂ size _ _
    have : l₁ = [] ∧ l₂ = [] := by constructor <;> (apply List.eq_nil_of_length_eq_zero; omega)
    obtain ⟨rfl, rfl⟩ := this
    left
    refine ⟨[], ?_, ⟨by simp, by simp⟩, by simp, fun s o => by simp only [FSem, lk]; exact htag o⟩
    rw [Elixir.Module.Types.Descr.«fields_merge_with_defaults/5».eq_def]; simp [fieldsTerm, Term.list]
  | succ N ih =>
    intro l₁ l₂ size h₁ h₂
    match l₁, l₂ with
    | [], [] =>
      left
      refine ⟨[], ?_, ⟨by simp, by simp⟩, by simp, fun s o => by simp only [FSem, lk]; exact htag o⟩
      rw [Elixir.Module.Types.Descr.«fields_merge_with_defaults/5».eq_def]; simp [fieldsTerm, Term.list]
    | [], (k₂, v₂) :: ys =>
      obtain ⟨b, rfl⟩ := (h₂.1 _ List.mem_cons_self).1
      obtain ⟨u₂, p₂, rfl, f₂⟩ := (h₂.1 _ List.mem_cons_self).2
      have r := stepR b u₂ p₂ [] ys f₂ h₁ h₂ (by simp) (ih [] ys (by simp at size ⊢; omega) h₁ (fieldsV_tail h₂))
      rw [Elixir.Module.Types.Descr.«fields_merge_with_defaults/5».eq_def]
      simpa [fieldsTerm, Term.list, merge_fun₁_call] using r
    | (k₁, v₁) :: xs, [] =>
      obtain ⟨a, rfl⟩ := (h₁.1 _ List.mem_cons_self).1
      obtain ⟨u₁, p₁, rfl, f₁⟩ := (h₁.1 _ List.mem_cons_self).2
      have r := stepL a u₁ p₁ xs [] f₁ h₁ h₂ (by simp) (ih xs [] (by simp at size ⊢; omega) (fieldsV_tail h₁) h₂)
      rw [Elixir.Module.Types.Descr.«fields_merge_with_defaults/5».eq_def]
      simpa [fieldsTerm, Term.list, merge_fun₁_call] using r
    | (k₁, v₁) :: xs, (k₂, v₂) :: ys =>
      obtain ⟨a, rfl⟩ := (h₁.1 _ List.mem_cons_self).1
      obtain ⟨b, rfl⟩ := (h₂.1 _ List.mem_cons_self).1
      obtain ⟨u₁, p₁, rfl, f₁⟩ := (h₁.1 _ List.mem_cons_self).2
      obtain ⟨u₂, p₂, rfl, f₂⟩ := (h₂.1 _ List.mem_cons_self).2
      have sx := fieldsV_tail h₁
      have sy := fieldsV_tail h₂
      simp only [List.length_cons] at size
      rcases cmp : Term.compare (Term.fuel (.atom a) (.atom b)) (.atom a) (.atom b)
      · have above : ∀ e ∈ (Term.atom b, Term.tuple #[u₂, boolAtom p₂]) :: ys, Term.compare (Term.fuel (.atom a) e.1) (.atom a) e.1 = .lt := by
          intro e me
          rcases List.mem_cons.mp me with rfl | me
          · exact cmp
          · exact cmp_lt_trans cmp (fieldsV_head h₂ e me)
        have r := stepL a u₁ p₁ xs _ f₁ h₁ h₂ above (ih xs _ (by simp; omega) sx h₂)
        rw [Elixir.Module.Types.Descr.«fields_merge_with_defaults/5».eq_def]
        simpa [fieldsTerm, Term.list, merge_fun₁_call, Erlang.erlang.«</2», cmp] using r
      · have ab : a = b := Std.compare_eq_iff_eq.mp (by rw [← atoms_cmp]; exact cmp)
        subst ab
        obtain ⟨c, lc, semc, lam | ⟨thrown, lam⟩⟩ := merge_fun_valIG ops dops esem hK hn inc rE hI hS (.atom a) f₁ f₂ p₁ p₂
        · rcases ih xs ys (by omega) sx sy with ⟨l, run, sl, keys, sem⟩ | ⟨disj, run⟩
          · left
            refine ⟨(.atom a, .tuple #[c, boolAtom (p₁ && p₂)]) :: l, ?_, ?_, fun e me => ?_, fun s o => ?_⟩
            · rw [Elixir.Module.Types.Descr.«fields_merge_with_defaults/5».eq_def]
              simp [fieldsTerm, Term.list, merge_fun₁_call, Erlang.erlang.«</2», Erlang.erlang.«>/2»] at run ⊢
              simp [lam, run]
            · refine fieldsV_cons ⟨a, rfl⟩ ⟨c, _, rfl, lc⟩ sl fun e me => ?_
              obtain ⟨e', me', ee⟩ := keys e me
              rw [ee]
              rcases List.mem_append.mp me' with m' | m'
              · exact fieldsV_head h₁ e' m'
              · exact fieldsV_head h₂ e' m'
            · rcases List.mem_cons.mp me with rfl | me
              · exact ⟨_, List.mem_cons_self, rfl⟩
              · obtain ⟨e', me', ee⟩ := keys e me
                exact ⟨e', by rcases List.mem_append.mp me' with h | h <;> simp [h], ee⟩
            · by_cases e : a = s
              · subst e
                rw [fsem_cons_self, fsem_cons_self, fsem_cons_self]
                exact meet_field_sem semc o
              · rw [fsem_cons_ne e, fsem_cons_ne e, fsem_cons_ne e, sem]
          · right
            refine ⟨disj_both h₁ h₂ disj, ?_⟩
            rw [Elixir.Module.Types.Descr.«fields_merge_with_defaults/5».eq_def]
            simp [fieldsTerm, Term.list, merge_fun₁_call, Erlang.erlang.«</2», Erlang.erlang.«>/2»] at run ⊢
            simp [lam, run]
        · right
          refine ⟨⟨a, fun o ⟨g₁', g₂'⟩ => ?_⟩, ?_⟩
          · rw [fsem_cons_self] at g₁' g₂'
            exact meet_field_empty semc thrown.1 thrown.2 o ⟨g₁', g₂'⟩
          · rw [Elixir.Module.Types.Descr.«fields_merge_with_defaults/5».eq_def]
            simp [fieldsTerm, Term.list, merge_fun₁_call, Erlang.erlang.«</2», Erlang.erlang.«>/2»]
            simp [lam]
      · have cmp' : Term.compare (Term.fuel (.atom b) (.atom a)) (.atom b) (.atom a) = .lt := Lynx.Term.compare_gt_iff_lt.mp cmp
        have above : ∀ e ∈ (Term.atom a, Term.tuple #[u₁, boolAtom p₁]) :: xs, Term.compare (Term.fuel (.atom b) e.1) (.atom b) e.1 = .lt := by
          intro e me
          rcases List.mem_cons.mp me with rfl | me
          · exact cmp'
          · exact cmp_lt_trans cmp' (fieldsV_head h₁ e me)
        have r := stepR b u₂ p₂ _ ys f₂ h₁ h₂ above (ih _ ys (by simp; omega) h₁ sy)
        rw [Elixir.Module.Types.Descr.«fields_merge_with_defaults/5».eq_def]
        simpa [fieldsTerm, Term.list, merge_fun₁_call, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp] using r

/-- Map literal intersections on value maps: a literal of the maps of both, or `:empty` when they share none. -/
theorem literal_valIG (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {Kf m : Nat} (hK : Kf + 1 ≤ m) (hm : K + 1 ≤ m) {ifun : Term} (inc : ∀ {a}, P a → R a) (rE : ∀ {a}, R a → E a) (pT : P (.atom "term")) (pN : P (.map [])) (hI : IFunI P R den Kf ifun) (bi : ∀ {a b c}, P a → P b → (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) → R c)
    {S : List (Term × Term)} (hS : Safe S) {t₁ t₂ : Term} (g₁ : TagV P t₁) (g₂ : TagV P t₂)
    {l₁ l₂ : List (Term × Term)} (h₁ : FieldsV P l₁) (h₂ : FieldsV P l₂) :
    LitInterV R den (Elixir.Module.Types.Descr.«map_literal_intersection/6» (D m) t₁ (fieldsTerm l₁) t₂
      (fieldsTerm l₂) ifun (.map S)) t₁ t₂ l₁ l₂ := by
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show 1 ≤ m by omega)
  have hK' : Kf ≤ n + 1 := by omega
  have general : (∀ s₁ s₂, ¬(t₁ = .atom s₁ ∧ t₂ = .atom s₂)) → LitInterV R den
      (Elixir.Module.Types.Descr.«map_literal_intersection/6» (D (n + 1)) t₁ (fieldsTerm l₁) t₂ (fieldsTerm l₂)
        ifun (.map S)) t₁ t₂ l₁ l₂ := by
    intro notAtoms
    obtain ⟨tR, runT, gR, semT⟩ := domain_inter_valG ops dops esem (show K ≤ n + 1 by omega) inc rE bi hS g₁ g₂
    have merged := (merge_defaults_valIG ops dops esem (show Kf ≤ n by omega) (by omega) inc rE pT pN hI hS g₁ g₂ (semT "atom") _ l₁ l₂
      (Nat.le_refl _) h₁ h₂).lit gR semT
    unfold Elixir.Module.Types.Descr.«map_literal_intersection/6»
    split <;> try (exfalso; exact notAtoms _ _ ⟨rfl, rfl⟩)
    simpa [key_tag_field g₁, key_tag_field g₂, runT, mergeFunV₁] using merged
  rcases g₁ with rfl | rfl | ⟨dl₁, rfl, -⟩ <;> rcases g₂ with rfl | rfl | ⟨dl₂, rfl, -⟩ <;>
    try exact general (fun _ _ h => fieldsTerm_ne_atom _ _ (by first | exact h.1 | exact h.2))
  all_goals unfold Elixir.Module.Types.Descr.«map_literal_intersection/6»; simp only [pure_bind]
  · exact (merge_valIG ops dops esem (show Kf ≤ n by omega) (by omega) inc rE hI hS _ l₁ l₂ (Nat.le_refl _) h₁ h₂).lit
      (TagV.atom (Or.inl rfl)) (tagSem_atom_meet (by simp))
  · exact (open_closed_valIG ops dops esem hK' (by omega) inc rE hI hS _ l₁ l₂ (Nat.le_refl _) h₁ h₂).lit
      (TagV.atom (Or.inr rfl)) (tagSem_atom_meet (by simp))
  · exact LitInterV.swap ((open_closed_valIG ops dops esem hK' (by omega) inc rE hI hS _ l₂ l₁ (Nat.le_refl _) h₂ h₁).lit
      (TagV.atom (Or.inr rfl)) (tagSem_atom_meet (by simp)))
  · exact (closed_valIG ops dops esem hK' (by omega) inc rE hI hS _ l₁ l₂ (Nat.le_refl _) h₁ h₂).lit
      (TagV.atom (Or.inr rfl)) (tagSem_atom_meet (by simp))

end

/-! Optimized intersections of map fields, with the elements' intersections in a class `R`: their literals are kept,
or meet two literals, holding the elements' intersections and the plain intersections of domain values. -/

section
variable {E Ein R : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}
  (ef : OptBase E V den K) (inR : ∀ {a}, Ein a → R a) (rE : ∀ {a}, R a → E a)
  (tin : Ein (.atom "term")) (nin : Ein (.map []))
  (bi : ∀ {a b c}, Ein a → Ein b → (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) →
    R c)
include ef inR rE tin nin bi

/-- Optimized intersections of map literals. -/
theorem leaf_interC {m : Nat} (hm : K + 2 ≤ m) {k₁ k₂ : Int} {a₁ b₁ a₂ b₂ : Term}
    (lx₀ : MLit Ein (.tuple #[.integer k₁, a₁, b₁])) (ly₀ : MLit Ein (.tuple #[.integer k₂, a₂, b₂]))
    (S : List (Term × Term)) (oe : OptSeen (OptIAt Ein Ein R V den K) S "map_intersection" (MLit Ein) (MLit Ein)) :
    ∃ r, Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) (.tuple #[.integer k₁, a₁, b₁])
        (.tuple #[.integer k₂, a₂, b₂]) (.map S) = .ok r ∧ MField R r := by
  have lx := MLit.mono (fun _ => inR) lx₀
  have ly := MLit.mono (fun _ => inR) ly₀
  obtain ⟨l₁, rfl, g₁₀, s₁₀, n₁, -, c₁⟩ := mlit_leaf lx₀
  obtain ⟨l₂, rfl, g₂₀, s₂₀, n₂, -, c₂⟩ := mlit_leaf ly₀
  by_cases same : compareExact (fuel (.tuple #[.integer k₂, a₂, fieldsTerm l₂]) (.tuple #[.integer k₁, a₁, fieldsTerm l₁])) (.tuple #[.integer k₂, a₂, fieldsTerm l₂]) (.tuple #[.integer k₁, a₁, fieldsTerm l₁]) = .eq
  · exact ⟨_, opt_map_inter_sameG n₁ n₂ same, Or.inr (Bdd.leaf_iff.mpr lx)⟩
  rcases opt_bdd_seen_map S (.atom "map_intersection") (.tuple #[.integer k₁, a₁, fieldsTerm l₁])
      (.tuple #[.integer k₂, a₂, fieldsTerm l₂]) with seen | ⟨S', ok⟩
  · obtain ⟨r, hr, fr, -⟩ := inter_plainM (den := den) (Bdd.leaf_iff.mpr lx) (Bdd.leaf_iff.mpr ly)
    exact ⟨r, by rw [(opt_map_inter_leavesG n₁ n₂ same).1 seen, hr], fr⟩
  rw [(opt_map_inter_leavesG n₁ n₂ same).2 _ ok]
  rcases literal_valIG ef.mopsE ef.mdopsE ef.msemZ.sound (Kf := K + 1) (show K + 1 + 1 ≤ m by omega) (by omega)
    inR rE tin nin (opt_ifun S' (oe _ _ S' lx₀ ly₀ ok)) bi (S := []) rfl g₁₀ g₂₀ s₁₀ s₂₀ with
    ⟨tR, l, run, gR, sl, -⟩ | ⟨-, run⟩
  · obtain ⟨k, hk, key⟩ := leaf_new_keyM gR (l.map fun e => .tuple #[e.1, e.2])
    have hk' : Elixir.Module.Types.Descr.«bdd_leaf_new/2» tR (fieldsTerm l) =
        .ok (.tuple #[.integer k, tR, fieldsTerm l]) := hk
    refine ⟨.tuple #[.integer k, tR, fieldsTerm l], ?_, leaf_field gR sl key⟩
    simp only [optMapIFun] at run
    simp [Elixir.Module.Types.Descr.«opt_map_leaf_intersection/3», run, hk']
  · refine ⟨.atom "bdd_bot", ?_, Or.inr Bdd.bot⟩
    simp only [optMapIFun] at run
    simp [Elixir.Module.Types.Descr.«opt_map_leaf_intersection/3», run, Lynx.Except.tryWith,
      Lynx.Exception.classTerm, Lynx.Exception.reason]

omit inR tin nin bi in
/-- Pushing an open map literal below closed literals keeps literals. -/
theorem push_open_mapC {m : Nat} (hm : K + 1 ≤ m) {H : Int} {lo : List (Term × Term)}
    (hL : MLit R (.tuple #[.integer H, .atom "open", fieldsTerm lo])) (hH : 0 ≤ H) {b : Term} (wb : Bdd (MLit R) b) :
    ∃ r, Elixir.Module.Types.Descr.«bdd_open_leaf_intersection/3» (D m) b (.tuple #[.integer H, .atom "open", fieldsTerm lo])
        (.function false "Elixir.Module.Types.Descr" "map_closed_subtype_of_open?" 2 #[]) = .ok r ∧ MField R r := by
  obtain ⟨n, rfl, hn⟩ := succ_of_le hm
  have upE : ∀ t, MLit R t → MLit E t := fun _ => MLit.mono fun _ => rE
  have so : FieldsV E lo := by
    obtain ⟨⟨_, _, l', e, -, sl'⟩, -⟩ := upE _ hL
    obtain ⟨-, -, e₂⟩ := tuple3_eq e
    rwa [fieldsTerm_inj e₂]
  obtain ⟨r, run, okr, -⟩ := open_leaf_ok (Val := fun _ => False) (fun _ h => h.elim)
    (ok := MLit E) (d := D (n + 1)) (upE _ hL)
    (fun k cl h => by
      obtain ⟨l, -, -, -, -, -, kc⟩ := mlit_leaf h
      exact closed_lt_openM (kc rfl) hH cl _)
    (fun k cl h => by
      obtain ⟨⟨k', tag, l, e, -, sl⟩, -⟩ := h
      obtain ⟨-, e₁, e₂⟩ := tuple3_eq e
      subst e₂ e₁
      obtain ⟨c, runc, -⟩ := cso_val (den := den) ef (m := n) (by omega) _ l _ (Nat.le_refl _) sl so
      exact ⟨c, by
        rw [Erlang.program.«Elixir.Module.Types.Descr:map_closed_subtype_of_open?/2».pure (external := false)]
        exact runc, fun _ _ h => h.elim⟩)
    (MLit R) b wb upE
  exact ⟨r, run, Or.inr (okr (MLit R) (fun t h => h) hL)⟩

/-- Optimized intersections of a BDD of map literals with a closed literal, intersecting literals eagerly. -/
theorem closed_map_valC {m : Nat} (hm : K + 3 ≤ m) {k : Int} {l : List (Term × Term)}
    (ll₀ : MLit Ein (.tuple #[.integer k, .atom "closed", fieldsTerm l])) {b : Term} (wb : Bdd (MLit Ein) b)
    (S : List (Term × Term)) (f : Term)
    (hpure : ∀ n a, (D (n + 1)).pure f #[a, .tuple #[.integer k, .atom "closed", fieldsTerm l]] =
      Elixir.Module.Types.Descr.«opt_map_intersection/3» (D n) a (.tuple #[.integer k, .atom "closed", fieldsTerm l])
        (.map S))
    (oe : OptSeen (OptIAt Ein Ein R V den K) S "map_intersection" (MLit Ein) (MLit Ein)) :
    ∃ r, Elixir.Module.Types.Descr.«bdd_closed_leaf_intersection/3» (D m) b
        (.tuple #[.integer k, .atom "closed", fieldsTerm l]) f = .ok r ∧ Bdd (MLit R) r := by
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show K + 2 + 1 ≤ m by omega)
  have up : ∀ t, MLit Ein t → MLit R t := fun _ => MLit.mono fun _ => inR
  have upE : ∀ t, MLit Ein t → MLit E t := fun _ => MLit.mono fun _ h => rE (inR h)
  have ll := up _ ll₀
  have oeE : OptSeen (OptIAt Ein Ein E V den K) S "map_intersection" (MLit Ein) (MLit Ein) :=
    fun a b S' pa pb run => (oe a b S' pa pb run).restrict id id rE (Nat.le_refl _)
  have hf : ∀ a, MLit Ein a → ∃ r, (D (n + 1)).pure f #[a, .tuple #[.integer k, .atom "closed", fieldsTerm l]] = .ok r ∧
      Bdd (MLit R) r ∧ ∀ ρ, (fun _ => False : (Term → Bool) → Prop) ρ →
        eval ρ r = (ρ a && ρ (.tuple #[.integer k, .atom "closed", fieldsTerm l])) := by
    intro a ha
    have ha₀ := ha
    obtain ⟨⟨k', tag', l'', rfl, -, -⟩, -, -⟩ := ha
    obtain ⟨r, run, fr⟩ := leaf_interC ef inR rE tin nin bi (m := n) (by omega) ha₀ ll₀ S oe
    obtain ⟨r', run', -, sr⟩ := leaf_inter ef (fun h => rE (inR h)) tin nin (m := n) (by omega) ha₀ ll₀ S oeE
    rw [run] at run'
    cases run'
    rcases fr with ⟨kt, rfl⟩ | wr
    · exfalso
      have sl' : FieldsV E l := by
        obtain ⟨l₀, e, -, s₀, -, -, -⟩ := mlit_leaf (upE _ ll₀); rwa [fieldsTerm_inj e]
      obtain ⟨w, hw⟩ := closed_not_all ef (k := k) sl'
      have := sr w
      rw [denMF_top, hw, Bool.and_false] at this
      cases this
    · exact ⟨r, by rw [hpure]; exact run, wr, fun _ h => h.elim⟩
  obtain ⟨r, run, wr, -⟩ := closed_leaf_semI (D (n + 1)) f _ (MLit Ein) (MLit R) up (fun _ => False)
    (fun _ h => h.elim) ll ⟨k, _, _, rfl⟩ hf (MLit Ein) b wb (fun _ h => h)
  exact ⟨r, run, wr⟩

/-- Optimized intersections of map types: their literals are kept or meet two literals. -/
theorem opt_map_inter_valC {m : Nat} (hm : K + 3 ≤ m) {x y : Term} (fx : MField Ein x)
    (fy : MField Ein y) (S : List (Term × Term))
    (oe : OptSeen (OptIAt Ein Ein R V den K) S "map_intersection" (MLit Ein) (MLit Ein)) :
    ∃ r, Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) = .ok r ∧ MField R r := by
  have up : ∀ t, MLit Ein t → MLit R t := fun _ => MLit.mono fun _ => inR
  rcases fx with ⟨k, rfl⟩ | wx
  · exact ⟨y, by unfold Elixir.Module.Types.Descr.«opt_map_intersection/3»; rfl, OField.mono up fy⟩
  rcases fy with ⟨k, rfl⟩ | wy
  · exact ⟨x, opt_map_inter_top_eqG (not_top_of_ok wx mlit_not), Or.inr (wx.mono up)⟩
  have wxR : Bdd (MLit R) x := wx.mono up
  have wyR : Bdd (MLit R) y := wy.mono up
  have nx := not_top_of_ok wx mlit_not
  have ny := not_top_of_ok wy mlit_not
  have plain : Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) =
      Elixir.Module.Types.Descr.«map_intersection/2» x y →
      ∃ r, Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) = .ok r ∧ MField R r := by
    intro e
    obtain ⟨r, hr, fr, -⟩ := inter_plainM (den := den) wxR wyR
    exact ⟨r, by rw [e, hr], fr⟩
  have plainEq := fun h3 h4 h5 => plain (opt_map_inter_plain_eqG (d := D m) (S := .map S) nx ny h3 h4 h5)
  have xAtom : ∀ {s : String}, x = .atom s → ∃ r, Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) =
      .ok r ∧ MField R r := fun e => by
    subst e
    exact plainEq (fun _ _ _ _ _ _ e _ => by cases e) (fun _ _ _ _ _ _ _ _ _ e _ => by cases e)
      (fun _ _ _ _ _ _ _ _ _ _ e => by cases e)
  have yAtom : ∀ {s : String}, y = .atom s → ∃ r, Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) =
      .ok r ∧ MField R r := fun e => by
    subst e
    exact plainEq (fun _ _ _ _ _ _ _ e => by cases e) (fun _ _ _ _ _ _ _ _ _ _ e => by cases e)
      (fun _ _ _ _ _ _ _ _ _ e _ => by cases e)
  rcases wx.shape with ex | ex | ⟨k₁, a₁, b₁, rfl⟩ | ⟨h₁, lit₁, c₁, u₁, d₁, rfl⟩
  · exact xAtom ex
  · exact xAtom ex
  all_goals rcases wy.shape with ey | ey | ⟨k₂, a₂, b₂, rfl⟩ | ⟨h₂, lit₂, c₂, u₂, d₂, rfl⟩
  all_goals try exact yAtom ey
  · exact leaf_interC ef inR rE tin nin bi (by omega) ((Bdd.leaf_iff).mp wx) ((Bdd.leaf_iff).mp wy) S oe
  · have lx := (Bdd.leaf_iff).mp wx
    obtain ⟨l, rfl, g, sl, nl, op, -⟩ := mlit_leaf lx
    rcases g with rfl | rfl | ⟨dl, rfl, -⟩
    · have ne : l ≠ [] := fun e => nl ⟨rfl, e⟩
      obtain ⟨r, hr, fr⟩ := push_open_mapC ef rE (show K + 1 ≤ m by omega) (up _ lx) (op rfl) wyR
      refine ⟨r, ?_, fr⟩
      rw [opt_map_inter_push_lG (fun e => ne (fieldsTerm_eq_nil.mp e))]
      exact hr
    · obtain ⟨r, run, wr⟩ := closed_map_valC ef inR rE tin nin bi (m := m) hm lx wy S _ (fun n a => by
        rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_map_intersection/3-fun-0-/2».pure]; rfl) oe
      exact ⟨r, by rw [opt_map_inter_closed_lG]; exact run, Or.inr wr⟩
    · exact plainEq (fun _ _ _ _ _ _ _ e => by simp at e)
        (fun _ tg _ _ _ _ _ _ htg e _ => by
          obtain ⟨-, e₂, -⟩ := tuple3_eq e
          rcases htg with rfl | rfl <;> simp [fieldsTerm_ne_atom] at e₂)
        (fun _ _ _ _ _ _ _ _ _ _ e => by simp at e)
  · have ly := (Bdd.leaf_iff).mp wy
    obtain ⟨l, rfl, g, sl, nl, op, -⟩ := mlit_leaf ly
    rcases g with rfl | rfl | ⟨dl, rfl, -⟩
    · have ne : l ≠ [] := fun e => nl ⟨rfl, e⟩
      obtain ⟨r, hr, fr⟩ := push_open_mapC ef rE (show K + 1 ≤ m by omega) (up _ ly) (op rfl) wxR
      refine ⟨r, ?_, fr⟩
      rw [opt_map_inter_push_rG (fun e => ne (fieldsTerm_eq_nil.mp e))]
      exact hr
    · obtain ⟨r, run, wr⟩ := closed_map_valC ef inR rE tin nin bi (m := m) hm ly wx S _ (fun n a => by
        rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_map_intersection/3-fun-1-/2».pure]; rfl) oe
      exact ⟨r, by rw [opt_map_inter_closed_rG]; exact run, Or.inr wr⟩
    · exact plainEq (fun _ _ _ _ _ _ e _ => by simp at e) (fun _ _ _ _ _ _ _ _ _ e _ => by simp at e)
        (fun _ tg _ _ _ _ _ _ htg e _ => by
          obtain ⟨-, e₂, -⟩ := tuple3_eq e
          rcases htg with rfl | rfl <;> simp [fieldsTerm_ne_atom] at e₂)
  · exact plainEq (fun _ _ _ _ _ _ e _ => by simp at e) (fun _ _ _ _ _ _ _ _ _ e _ => by simp at e)
      (fun _ _ _ _ _ _ _ _ _ e _ => by simp at e)

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Types whose tuple literals hold elements of a class `Et`, whose list literals hold elements of `El`, and whose map
literals hold elements of `Em`, with at most `H` literals in their map fields. Optimized differences only walk list
and map literals (tuple differences only compare literals), so only the elements of these need leveled operations:
tuple literals may hold any nested types. -/

/-- Fields whose tuple, list and map literals hold elements of `Et`, `El` and `Em`, with map fields of at most `H`
literals. -/
abbrev XFL3 (Fn Et El Em : Term → Prop) (H : Nat) : String → Term → Prop := FieldC Fn (TField Et) (LF El) (MFL Em H)

theorem xfl3_mono {Fn : Term → Prop} {Et El Em Et' El' Em' : Term → Prop} (st : ∀ {a}, Et a → Et' a) (sl : ∀ {a}, El a → El' a)
    (sm : ∀ {a}, Em a → Em' a) {H H' : Nat} (le : H ≤ H') {name : String} {x : Term} (h : XFL3 Fn Et El Em H name x) :
    XFL3 Fn Et' El' Em' H' name x :=
  h.monoF id (OField.mono fun _ h => TLit.mono (fun _ h => st h) h)
    (fun h => h.mono fun _ h => LLit.mono (fun _ h => sl h) h)
    (fun h => ⟨OField.mono (fun _ h => MLit.mono (fun _ h => sm h) h) h.1, h.2.mono le⟩)

theorem xfl3_xf {Fn : Term → Prop} {Et El Em Es : Term → Prop} (st : ∀ {a}, Et a → Es a) (sl : ∀ {a}, El a → Es a)
    (sm : ∀ {a}, Em a → Es a) {H : Nat} {name : String} {x : Term} (h : XFL3 Fn Et El Em H name x) : XF Fn Es name x :=
  h.monoF id (OField.mono fun _ h => TLit.mono (fun _ h => st h) h)
    (fun h => h.mono fun _ h => LLit.mono (fun _ h => sl h) h)
    (fun h => OField.mono (fun _ h => MLit.mono (fun _ h => sm h) h) h.1)

/-- Types whose tuple, list and map literals hold elements of `Et`, `El` and `Em`, with map fields of at most `H`
literals. -/
def XCL3 (Fn : Term → Prop) (Nd : List Term) (Et El Em : Term → Prop) (H : Nat) (x : Term) : Prop :=
  x = .atom "term" ∨ x ∈ Nd ∨ ∃ M, x = .map M ∧ DescrC Fn (TField Et) (LF El) (MFL Em H) M

theorem xcl3_mono {Fn : Term → Prop} {Nd : List Term} {Et El Em Et' El' Em' : Term → Prop} (st : ∀ {a}, Et a → Et' a)
    (sl : ∀ {a}, El a → El' a) (sm : ∀ {a}, Em a → Em' a) {H H' : Nat} (le : H ≤ H') {x : Term}
    (h : XCL3 Fn Nd Et El Em H x) : XCL3 Fn Nd Et' El' Em' H' x := by
  rcases h with h | h | ⟨M, rfl, sM⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨M, rfl, ⟨sM.keys, fun name x hx => xfl3_mono st sl sm le (sM.fields name x hx)⟩⟩)

theorem xcl3_term {Fn : Term → Prop} {Nd : List Term} {Et El Em : Term → Prop} {H : Nat} : XCL3 Fn Nd Et El Em H (.atom "term") :=
  Or.inl rfl

theorem xcl3_none {Fn : Term → Prop} {Nd : List Term} {Et El Em : Term → Prop} {H : Nat} : XCL3 Fn Nd Et El Em H (.map []) :=
  Or.inr (Or.inr ⟨[], rfl, ⟨fun q h => by simp [mapLookup] at h, fun _ _ h => by simp [mapLookup] at h⟩⟩)

/-! Optimized operations of fields of three element classes: the values come from the operations over one semantic
input class `Es` holding the three, the classes of the list and map results from the class-separated walks. -/

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty Es Et El Em Rl Rm : Term → Prop} {exp : Term → Term} {K Ke : Nat}
  (gc : GClass Fn Nd Ty exp K) (ef : OptBase Ty GW (gdw Ty Nd exp) Ke) (hKe : K + 3 ≤ Ke)
  (sT : ∀ {a}, Et a → Es a) (sL : ∀ {a}, El a → Es a) (sM : ∀ {a}, Em a → Es a) (inty : ∀ {a}, Es a → Ty a)
  (lR : ∀ {a}, El a → Rl a) (rlT : ∀ {a}, Rl a → Ty a) (mR : ∀ {a}, Em a → Rm a) (rmT : ∀ {a}, Rm a → Ty a)
  (rT : Rl (.atom "term")) (mT : Em (.atom "term")) (mN : Em (.map []))
include gc ef hKe sT sL sM inty lR rlT mR rmT rT mT mN

/-- Optimized intersections of fields of three element classes. -/
theorem xfl3_opt_inter (tin : Es (.atom "term")) (nin : Es (.map []))
    (oi : ∀ S, OptIAt Es Es Ty GW (gdw Ty Nd exp) Ke S) (oiL : ∀ S, OptIAt El El Rl GW (gdw Ty Nd exp) Ke S)
    (oiM : ∀ S, OptIAt Em Em Rm GW (gdw Ty Nd exp) Ke S)
    (biM : ∀ {a b c}, Em a → Em b → (∀ m, Ke ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) →
      Rm c)
    {H : Nat} {name : String} {x y : Term}
    (fx : XFL3 Fn Et El Em H name x) (fy : XFL3 Fn Et El Em H name y) (S : List (Term × Term)) {m : Nat} (hm : Ke + 3 ≤ m) :
    ∃ w, Elixir.Module.Types.Descr.«opt_intersection/4» (D m) (.atom name) x y (.map S) = .ok w ∧
      (kept (.atom name, w) = Bool.true → XFL3 Fn Ty Rl Rm (3 * (H + H) + 3) name w) ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (keptO name w) p = (dn name (some x) p && dn name (some y) p) := by
  obtain ⟨w, run, k, sem⟩ := xf_opt_inter gc ef hKe inty tin nin oi (xfl3_xf sT sL sM fx) (xfl3_xf sT sL sM fy) S hm
  refine ⟨w, run, fun kw => ?_, sem⟩
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fieldC_basic (k kw) (by decide) (by decide) (by decide)
  · exact fieldC_basic (k kw) (by decide) (by decide) (by decide)
  · exact fieldC_basic (k kw) (by decide) (by decide) (by decide)
  · obtain ⟨w', run', fw'⟩ := nl_opt_interC ef lR rlT rT (P := LLit El) id (m := m) (by omega)
      (fieldC_list fx) (fieldC_list fy) S (fun _ _ S' _ _ _ => oiL S')
    rw [run] at run'
    cases run'
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw'⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fieldC_tuple (k kw)⟩))))
  · have e : Elixir.Module.Types.Descr.«opt_intersection/4» (D m) (.atom "map") x y (.map S) =
        Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) := by
      simp [Elixir.Module.Types.Descr.«opt_intersection/4»]
    rw [e] at run
    obtain ⟨w', run', fw'⟩ := opt_map_inter_valC ef mR rmT mT mN biM (m := m) (by omega) (fieldC_map fx).1
      (fieldC_map fy).1 S (fun _ _ S' _ _ _ => oiM S')
    obtain ⟨r, runr, lr⟩ := opt_map_inter_lits ef (fun h => inty (sM h)) mT mN (m := m) (by omega) (fieldC_map fx).1
      (fieldC_map fy).1 S (fun _ _ S' _ _ _ => (oi S').restrict sM sM id (Nat.le_refl _))
    rw [run] at run' runr
    cases run'
    cases runr
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, fw', lr _ _ (fieldC_map fx).2 (fieldC_map fy).2⟩))))

/-- Optimized intersections of fields of three element classes, the same at every call depth. -/
theorem xfl3_opt_interU (tin : Es (.atom "term")) (nin : Es (.map []))
    (oi : ∀ S, OptIAt Es Es Ty GW (gdw Ty Nd exp) Ke S) (oiL : ∀ S, OptIAt El El Rl GW (gdw Ty Nd exp) Ke S)
    (oiM : ∀ S, OptIAt Em Em Rm GW (gdw Ty Nd exp) Ke S)
    (biM : ∀ {a b c}, Em a → Em b → (∀ m, Ke ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) →
      Rm c)
    {H : Nat} {name : String} {x y : Term}
    (fx : XFL3 Fn Et El Em H name x) (fy : XFL3 Fn Et El Em H name y) (S : List (Term × Term)) :
    ∃ w, (∀ m, Ke + 3 ≤ m → Elixir.Module.Types.Descr.«opt_intersection/4» (D m) (.atom name) x y (.map S) = .ok w) ∧
      (kept (.atom name, w) = Bool.true → XFL3 Fn Ty Rl Rm (3 * (H + H) + 3) name w) ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (keptO name w) p = (dn name (some x) p && dn name (some y) p) := by
  obtain ⟨w₀, run₀, -⟩ := xf_opt_interU gc ef hKe inty tin nin oi (xfl3_xf sT sL sM fx) (xfl3_xf sT sL sM fy) S
  obtain ⟨w, run, k, sem⟩ := xfl3_opt_inter gc ef hKe sT sL sM inty lR rlT mR rmT rT mT mN tin nin oi oiL oiM biM
    fx fy S (Nat.le_refl _)
  rw [run₀ _ (Nat.le_refl _)] at run
  cases run
  exact ⟨_, run₀, k, sem⟩

omit mT mN in
/-- Optimized unions of fields of three element classes. -/
theorem xfl3_opt_union (fu : FuseAt Es Ty GW (gdw Ty Nd exp) Ke)
    (ou : ∀ S, OptUAt Es Es Ty GW (gdw Ty Nd exp) Ke S) (ouM : ∀ S, OptUAt Em Em Rm GW (gdw Ty Nd exp) Ke S)
    {H : Nat} {name : String} {x y : Term}
    (fx : XFL3 Fn Et El Em H name x) (fy : XFL3 Fn Et El Em H name y) (S : List (Term × Term)) {m : Nat} (hm : Ke + 3 ≤ m) :
    ∃ u, Elixir.Module.Types.Descr.«opt_union/4» (D m) (.atom name) x y (.map S) = .ok u ∧
      XFL3 Fn Ty Rl Rm (H + H + 1) name u ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (some u) p = (dn name (some x) p || dn name (some y) p) := by
  obtain ⟨w, run, k, sem⟩ := xf_opt_union gc ef hKe inty fu ou (xfl3_xf sT sL sM fx) (xfl3_xf sT sL sM fy) S hm
  refine ⟨w, run, ?_, sem⟩
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fieldC_basic k (by decide) (by decide) (by decide)
  · exact fieldC_basic k (by decide) (by decide) (by decide)
  · exact fieldC_basic k (by decide) (by decide) (by decide)
  · obtain ⟨r, runr, wr, -, -⟩ := nl_bare_union (ef.baseR rlT rT)
      ((fieldC_list fx).mono fun _ h => LLit.mono (fun _ h => lR h) h)
      ((fieldC_list fy).mono fun _ h => LLit.mono (fun _ h => lR h) h)
    have e : Elixir.Module.Types.Descr.«opt_union/4» (D m) (.atom "list") x y (.map S) = .ok r := by
      simpa [Elixir.Module.Types.Descr.«opt_union/4», Elixir.Module.Types.Descr.«bare_union/3»] using runr (D m)
    rw [run] at e
    cases e
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, wr⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fieldC_tuple k⟩))))
  · have e : Elixir.Module.Types.Descr.«opt_union/4» (D m) (.atom "map") x y (.map S) =
        Elixir.Module.Types.Descr.«opt_map_union/3» (D m) x y (.map S) := by
      simp [Elixir.Module.Types.Descr.«opt_union/4»]
    rw [e] at run
    obtain ⟨w', run', fw'⟩ := opt_map_union_semC ef mR rmT (m := m) (by omega) (fieldC_map fx).1 (fieldC_map fy).1 S
      (fun _ _ S' _ _ _ => ouM S')
    obtain ⟨r, runr, -, kr, -⟩ := opt_map_union_lits ef (fun h => inty (sM h)) (m := m) (by omega) (fieldC_map fx).1
      (fieldC_map fy).1 S (fun _ _ S' _ _ _ => (ou S').restrict sM sM id (Nat.le_refl _))
    rw [run] at run' runr
    cases run'
    cases runr
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, fw', kr.lits (fieldC_map fx).2 (fieldC_map fy).2⟩))))

omit mT mN in
/-- Optimized unions of fields of three element classes, the same at every call depth. -/
theorem xfl3_opt_unionU (fu : FuseAt Es Ty GW (gdw Ty Nd exp) Ke)
    (ou : ∀ S, OptUAt Es Es Ty GW (gdw Ty Nd exp) Ke S) (ouM : ∀ S, OptUAt Em Em Rm GW (gdw Ty Nd exp) Ke S)
    {H : Nat} {name : String} {x y : Term}
    (fx : XFL3 Fn Et El Em H name x) (fy : XFL3 Fn Et El Em H name y) (S : List (Term × Term)) :
    ∃ u, (∀ m, Ke + 3 ≤ m → Elixir.Module.Types.Descr.«opt_union/4» (D m) (.atom name) x y (.map S) = .ok u) ∧
      XFL3 Fn Ty Rl Rm (H + H + 1) name u ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (some u) p = (dn name (some x) p || dn name (some y) p) := by
  obtain ⟨w₀, run₀, -⟩ := xf_opt_unionU gc ef hKe inty fu ou (xfl3_xf sT sL sM fx) (xfl3_xf sT sL sM fy) S
  obtain ⟨w, run, k, sem⟩ := xfl3_opt_union gc ef hKe sT sL sM inty lR rlT mR rmT rT fu ou ouM fx fy S
    (Nat.le_refl _)
  rw [run₀ _ (Nat.le_refl _)] at run
  cases run
  exact ⟨_, run₀, k, sem⟩

omit sT sL sM inty mR rmT mT mN rT in
/-- Optimized differences of fields of three element classes, given the operations of the list literals' elements and
the leveled operations of the map literals' elements. -/
theorem xfl3_opt_diff (tty : ∀ {a}, Et a → Ty a) (lty : ∀ {a}, El a → Ty a)
    (efT : OptBase Et GW (gdw Et Nd exp) Ke)
    {F : Nat → Term → Prop} (incF : ∀ {i a}, F i a → Ty a)
    (monoF : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
    (inF : ∀ {a}, Em a → F 0 a) {H : Nat}
    (oaL : ∀ S, OptAt El El Ty GW (gdw Ty Nd exp) Ke S) (odL : ∀ S, OptDAt El El Rl GW (gdw Ty Nd exp) Ke S)
    (rT : Rl (.atom "term"))
    (ops : ∀ S, LevelOpsC F GW (gdw Ty Nd exp) Ke (mapClimb H H) S) {name : String} {x y : Term}
    (fx : XFL3 Fn Et El Em H name x) (fy : XFL3 Fn Et El Em H name y) (S : List (Term × Term)) {m : Nat} (hm : Ke + 3 ≤ m) :
    ∃ w, Elixir.Module.Types.Descr.«opt_difference/4» (D m) (.atom name) x y (.map S) = .ok w ∧
      (kept (.atom name, w) = Bool.true → XFL3 Fn Et Rl (F (mapClimb H H)) (mapLitsB H H) name w) ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (keptO name w) p = (dn name (some x) p && !dn name (some y) p) := by
  have hK := gc.hK
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show Ke + 2 + 1 ≤ m by omega)
  have up : ∀ {name z}, XFL3 Fn Et El Em H name z → FieldC Fn (TField Ty) (LF Ty) (MField Ty) name z :=
    fun h => (xfl3_xf (Es := Ty) tty lty (fun h => incF (inF h)) h)
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨w, run, k, sem⟩ := fieldC_diff (groupOps gc 1) gc.fn.ops (m := n + 1) (by omega) (up fx) (up fy)
    exact ⟨w, by rw [opt_diff4_eq _ (Or.inl rfl)]; exact run, fun kw => fieldC_basic (k kw).1 (by decide) (by decide)
      (by decide), sem⟩
  · obtain ⟨w, run, k, sem⟩ := fieldC_diff (groupOps gc 1) gc.fn.ops (m := n + 1) (by omega) (up fx) (up fy)
    exact ⟨w, by rw [opt_diff4_eq _ (Or.inr (Or.inl rfl))]; exact run,
      fun kw => fieldC_basic (k kw).1 (by decide) (by decide) (by decide), sem⟩
  · obtain ⟨w, run, k, sem⟩ := fieldC_diff (groupOps gc 1) gc.fn.ops (m := n + 1) (by omega) (up fx) (up fy)
    exact ⟨w, by rw [opt_diff4_eq _ (Or.inr (Or.inr rfl))]; exact run,
      fun kw => fieldC_basic (k kw).1 (by decide) (by decide) (by decide), sem⟩
  · have wx := fieldC_list (up fx)
    have wy := fieldC_list (up fy)
    obtain ⟨w, run, -, sem⟩ := nl_opt_diff ef lty (P := LLit El) id (m := n + 1) (by omega)
      (fieldC_list fx) (fieldC_list fy) S (fun _ _ S' _ _ _ => oaL S')
    obtain ⟨w', run', fw'⟩ := nl_opt_diffC ef lR rlT rT (P := LLit El) id (m := n + 1) (by omega)
      (fieldC_list fx) (fieldC_list fy) S (fun _ _ S' _ _ _ => odL S')
    rw [run] at run'
    cases run'
    have fw : LF Ty w := fw'.mono fun _ h => LLit.mono (fun _ h => rlT h) h
    refine ⟨w, run, fun _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw'⟩))), fun p ok => ?_⟩
    obtain ⟨v, lv, hv⟩ := ok.2.2.1 rfl
    cases k : kept (.atom "list", w)
    · rw [keptO_false k, dn_none, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv, ← sem v lv,
        dropped_bdd (by rw [kept_name]; exact k) (lf_nz fw), nl_dL_bot]
    · rw [keptO_true k, dn_listL (tyBase gc) fw hv, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv,
        sem v lv]
  · have tx := fieldC_tuple (up fx)
    have ty := fieldC_tuple (up fy)
    obtain ⟨w, run, fw, sem⟩ := opt_tuple_diff_val ef (show Ke ≤ n by omega) tx ty
    have run₀ : Elixir.Module.Types.Descr.«opt_difference/4» (D (n + 1)) (.atom "tuple") x y (.map S) = .ok w := by
      simpa [Elixir.Module.Types.Descr.«opt_difference/4»] using run
    refine ⟨w, run₀, fun kw => ?_, fun p ok => ?_⟩
    · obtain ⟨w', run', fw', -⟩ := opt_tuple_diff_val efT (show Ke ≤ n by omega) (fieldC_tuple fx) (fieldC_tuple fy)
      rw [run] at run'
      cases run'
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw'⟩))))
    · obtain ⟨v, hv⟩ := ok.2.2.2.1 rfl
      cases k : kept (.atom "tuple", w)
      · rw [keptO_false k, dn_none, dn_tupleT hv, dn_tupleT hv, ← sem,
          dropped_bdd (by rw [kept_name]; exact k) (tfield_nz fw), denTF_bot]
      · rw [keptO_true k, dn_tupleT hv, dn_tupleT hv, dn_tupleT hv, sem]
  · have mx' := fieldC_map fx
    have my' := fieldC_map fy
    have upF : ∀ {z}, MField Em z → MField (F 0) z := fun h => OField.mono (fun _ h => MLit.mono (fun _ h => inF h) h) h
    obtain ⟨w, run, lw, k, d⟩ := opt_map_diff_climb H H ef incF monoF fT fN (show Ke ≤ n by omega) (upF mx'.1)
      (upF my'.1) mx'.2 my'.2 S (fun _ _ S' _ _ _ => ops S')
    refine ⟨w, by simpa [Elixir.Module.Types.Descr.«opt_difference/4»] using run,
      fun kw => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, (k kw).1, lw⟩)))), fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.2.1 rfl
    cases kw : kept (.atom "map", w)
    · rw [keptO_false kw, dn_none, dn_mapW hv, dn_mapW hv, d kw v]
    · rw [keptO_true kw, dn_mapW hv, dn_mapW hv, dn_mapW hv, (k kw).2]

omit sT sL sM inty mR rmT mT mN rT in
/-- Optimized differences of fields of three element classes, the same at every call depth. -/
theorem xfl3_opt_diffU (tty : ∀ {a}, Et a → Ty a) (lty : ∀ {a}, El a → Ty a)
    (efT : OptBase Et GW (gdw Et Nd exp) Ke)
    {F : Nat → Term → Prop} (incF : ∀ {i a}, F i a → Ty a)
    (monoF : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
    (inF : ∀ {a}, Em a → F 0 a) {H : Nat}
    (oaL : ∀ S, OptAt El El Ty GW (gdw Ty Nd exp) Ke S) (odL : ∀ S, OptDAt El El Rl GW (gdw Ty Nd exp) Ke S)
    (rT : Rl (.atom "term"))
    (ops : ∀ S, LevelOpsC F GW (gdw Ty Nd exp) Ke (mapClimb H H) S) {name : String} {x y : Term}
    (fx : XFL3 Fn Et El Em H name x) (fy : XFL3 Fn Et El Em H name y) (S : List (Term × Term)) :
    ∃ w, (∀ m, Ke + 3 ≤ m → Elixir.Module.Types.Descr.«opt_difference/4» (D m) (.atom name) x y (.map S) = .ok w) ∧
      (kept (.atom name, w) = Bool.true → XFL3 Fn Et Rl (F (mapClimb H H)) (mapLitsB H H) name w) ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (keptO name w) p = (dn name (some x) p && !dn name (some y) p) := by
  have hK := gc.hK
  obtain ⟨w, run, k, sem⟩ := xfl3_opt_diff gc ef hKe lR rlT tty lty efT incF monoF fT fN inF oaL odL rT ops fx fy S
    (Nat.le_refl _)
  refine ⟨w, fun m hm => ?_, k, sem⟩
  rw [← run]
  have up : ∀ {name z}, XFL3 Fn Et El Em H name z → FieldC Fn (TField Ty) (LF Ty) (MField Ty) name z :=
    fun h => (xfl3_xf (Es := Ty) tty lty (fun h => incF (inF h)) h)
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [opt_diff4_eq _ (Or.inl rfl), opt_diff4_eq _ (Or.inl rfl)]; rfl
  · rw [opt_diff4_eq _ (Or.inr (Or.inl rfl)), opt_diff4_eq _ (Or.inr (Or.inl rfl))]; rfl
  · rw [opt_diff4_eq _ (Or.inr (Or.inr rfl)), opt_diff4_eq _ (Or.inr (Or.inr rfl))]
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    exact fun_diff_congr n (Ke + 1) (gc.fn.ops.funF (fieldC_fun (up fx))) (gc.fn.ops.funF (fieldC_fun (up fy)))
  · obtain ⟨w', run', -⟩ := nl_opt_diffU (tl := tlw) ef lty (P := LLit El) id (fieldC_list fx) (fieldC_list fy) S
      (fun _ _ S' _ _ _ => oaL S')
    rw [run' m (by omega), run' _ (by omega)]
  · obtain ⟨w', run', -⟩ := opt_tuple_diff_valU ef (fieldC_tuple (up fx)) (fieldC_tuple (up fy))
    have r : ∀ m, Ke + 1 ≤ m → Elixir.Module.Types.Descr.«opt_tuple_difference/2» (D m) x y = .ok w' := fun m hm => by
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      exact run' n (by omega)
    simp [Elixir.Module.Types.Descr.«opt_difference/4», r m (by omega), r (Ke + 3) (by omega)]
  · have upF : ∀ {z}, MField Em z → MField (F 0) z := fun h => OField.mono (fun _ h => MLit.mono (fun _ h => inF h) h) h
    obtain ⟨w', run', -⟩ := opt_map_diff_climbU H H ef incF monoF fT fN (upF (fieldC_map fx).1) (upF (fieldC_map fy).1)
      (fieldC_map fx).2 (fieldC_map fy).2 S (fun _ _ S' _ _ _ => ops S')
    have r : ∀ m, Ke + 1 ≤ m → Elixir.Module.Types.Descr.«opt_map_difference/3» (D m) x y (.map S) = .ok w' :=
      fun m hm => by
        obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        exact run' n (by omega)
    simp [Elixir.Module.Types.Descr.«opt_difference/4», r m (by omega), r (Ke + 3) (by omega)]

end

/-- Results of the optimized operations of `a` and `b`: one of them, the top or empty type, or maps whose tuple, list
and map literals hold elements of `Rt`, `Rl` and `Rm`, with map fields of at most `H` literals. -/
def ResL3 (Fn : Term → Prop) (Rt Rl Rm : Term → Prop) (H : Nat) (a b c : Term) : Prop :=
  c = a ∨ c = b ∨ c = .atom "term" ∨ c = .map [] ∨ ∃ U, c = .map U ∧ DescrC Fn (TField Rt) (LF Rl) (MFL Rm H) U

theorem resL3_xcl {Fn : Term → Prop} {Nd : List Term} {Tt Tl Tm Rt Rl Rm : Term → Prop} {H H' : Nat} (st : ∀ {a}, Rt a → Tt a)
    (sl : ∀ {a}, Rl a → Tl a) (sm : ∀ {a}, Rm a → Tm a) (le : H ≤ H') {a b c : Term}
    (ha : XCL3 Fn Nd Tt Tl Tm H' a) (hb : XCL3 Fn Nd Tt Tl Tm H' b) (hc : ResL3 Fn Rt Rl Rm H a b c) : XCL3 Fn Nd Tt Tl Tm H' c := by
  rcases hc with rfl | rfl | rfl | rfl | ⟨U, rfl, sU⟩
  · exact ha
  · exact hb
  · exact xcl3_term
  · exact xcl3_none
  · exact Or.inr (Or.inr ⟨U, rfl, ⟨sU.keys, fun name x hx => xfl3_mono st sl sm le (sU.fields name x hx)⟩⟩)

section
variable {Fn : Term → Prop} {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X)
  {Et El Em : Term → Prop} (e0t : ∀ {a}, E0 Nd L N a → Et a) (e0l : ∀ {a}, E0 Nd L N a → El a)
  {Ty : Term → Prop} {K : Nat} (gc : GClass Fn Nd Ty exp K)
include g no mfx e0t e0l gc

/-- Types of three element classes, with map fields of at most `H` literals for `H` above the literals of the group,
unfold to maps of the same classes. -/
theorem xcl3_unfT {H : Nat} (hH : L.length + 1 ≤ H) {a : Term} (ha : XCL3 Fn Nd Et El Em H a) (tya : Ty a) :
    ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧ DescrC Fn (TField Et) (LF El) (MFL Em H) A ∧
      (∀ w, gdw Ty Nd exp a w ↔ gdw Ty Nd exp (.map A) w) := by
  have fromOM : ∀ {a'}, OM Nd L N a' → ∃ A, (∀ m, 3 ≤ m → Unf (D m) a' A) ∧
      DescrC Fn (TField Et) (LF El) (MFL Em H) A := fun {a'} h => by
    obtain ⟨A, uA, sA, hA⟩ := om_unf g no mfx h
    refine ⟨A, uA, ⟨sA.keys, fun name z hz => ?_⟩⟩
    rcases sA.fields name z hz with ⟨rfl, b⟩ | ⟨rfl, a⟩ | ⟨rfl, f⟩ | ⟨rfl, l⟩ | ⟨rfl, t⟩ | ⟨rfl, m⟩
    · exact Or.inl ⟨rfl, b⟩
    · exact Or.inr (Or.inl ⟨rfl, a⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, gc.ftop f⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, l.mono fun _ h => LLit.mono (fun _ h => e0l h) h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, OField.mono (fun _ h => TLit.mono (fun _ h => e0t h) h) t⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, mftop_mfield m,
        (hashD_mfield_lits (E := fun _ => False) m (hashD_mapLookup (hashD_map.mp hA) hz)).mono hH⟩))))
  obtain ⟨A, uA, sA⟩ : ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧ DescrC Fn (TField Et) (LF El) (MFL Em H) A := by
    rcases ha with rfl | mn | ⟨M, rfl, sM⟩
    · exact fromOM ⟨.atom _, Or.inl rfl⟩
    · exact fromOM ⟨(g.nodes _ mn).2.2.1, Or.inr (Or.inl mn)⟩
    · exact ⟨M, fun m _ => Or.inr (Or.inl rfl), sM⟩
  obtain ⟨A', uA', -, eA⟩ := eld_unfTF gc tya
  obtain rfl := unf_det (uA' 3 (Nat.le_refl _)) (uA 3 (Nat.le_refl _))
  exact ⟨A', uA, sA, eA⟩

omit g mfx e0t e0l gc in
theorem xcl3_ne_none {H : Nat} {a : Term} (ha : XCL3 Fn Nd Et El Em H a) (nt : a ≠ .atom "term")
    (c : Term.compare (Term.fuel a (.map [])) a (.map []) = .eq) : a = .map [] := by
  rcases ha with rfl | mn | ⟨M, rfl, -⟩
  · exact absurd rfl nt
  · obtain ⟨k, x, S, rfl⟩ := no.shape _ mn; exact absurd c triple_ne_none
  · by_cases e : M = []
    · rw [e]
    · exact absurd c (map_ne_none e)

variable {Es Rl Rm : Term → Prop} {Ke : Nat} (ef : OptBase Ty GW (gdw Ty Nd exp) Ke) (hKe : K + 3 ≤ Ke)
  (sT : ∀ {a}, Et a → Es a) (sL : ∀ {a}, El a → Es a) (sM : ∀ {a}, Em a → Es a) (inty : ∀ {a}, Es a → Ty a)
  (lR : ∀ {a}, El a → Rl a) (rlT : ∀ {a}, Rl a → Ty a) (mR : ∀ {a}, Em a → Rm a) (rmT : ∀ {a}, Rm a → Ty a)
  (rT : Rl (.atom "term")) (mT : Em (.atom "term")) (mN : Em (.map []))
include ef hKe sT sL sM inty lR rlT mR rmT rT mT mN

/-- Optimized intersections of types of three element classes. -/
theorem xcl3_opt_inter (tin : Es (.atom "term")) (nin : Es (.map []))
    (oi : ∀ S, OptIAt Es Es Ty GW (gdw Ty Nd exp) Ke S) (oiL : ∀ S, OptIAt El El Rl GW (gdw Ty Nd exp) Ke S)
    (oiM : ∀ S, OptIAt Em Em Rm GW (gdw Ty Nd exp) Ke S)
    (biM : ∀ {a b c}, Em a → Em b → (∀ m, Ke ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) →
      Rm c)
    {H : Nat} (hH : L.length + 1 ≤ H) {a b : Term} (ha : XCL3 Fn Nd Et El Em H a) (hb : XCL3 Fn Nd Et El Em H b)
    (tya : Ty a) (tyb : Ty b) (S : List (Term × Term)) {m : Nat} (hm : Ke + 5 ≤ m) :
    ∃ c, ResL3 Fn Ty Rl Rm (3 * (H + H) + 3) a b c ∧
      Elixir.Module.Types.Descr.«opt_intersection/3» (D m) a b (.map S) = .ok c ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∧ gdw Ty Nd exp b w := by
  have hK := gc.hK
  have tt := fun (w : GW) => gden_term (E := Ty) (exp := exp) (term_notin gc) w.1
  by_cases ta : a = .atom "term"
  · subst ta
    exact ⟨b, Or.inr (Or.inl rfl), opt_inter_term_l _ _ _, fun w => ⟨fun h => ⟨tt w, h⟩, fun h => h.2⟩⟩
  by_cases tb : b = .atom "term"
  · subst tb
    exact ⟨a, Or.inl rfl, opt_inter_term_r _ _ _, fun w => ⟨fun h => ⟨h, tt w⟩, fun h => h.1⟩⟩
  obtain ⟨A, uA, sA, eA⟩ := xcl3_unfT g no mfx e0t e0l gc hH ha tya
  obtain ⟨B, uB, sB, eB⟩ := xcl3_unfT g no mfx e0t e0l gc hH hb tyb
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show Ke + 4 + 1 ≤ m by omega)
  have fl := fun {name : String} {x y : Term} (hx : XFL3 Fn Et El Em H name x) (hy : XFL3 Fn Et El Em H name y) =>
    xfl3_opt_inter gc ef hKe sT sL sM inty lR rlT mR rmT rT mT mN tin nin oi oiL oiM biM hx hy S (m := n) (by omega)
  obtain ⟨I, run, look, keysI⟩ := opt_inter_lookup n A B (.map S) sA.static sB.static (fun q x y hx hy => by
    obtain ⟨name, -, rfl⟩ := sA.keys q (by simp [hx])
    obtain ⟨u, run, -⟩ := fl (sA.fields name x hx) (sB.fields name y hy)
    exact ⟨u, run⟩)
  obtain ⟨kI, fI, semI⟩ := inter_gen2 (Fc := XFL3 Fn Ty Rl Rm (3 * (H + H) + 3)) (R := B)
    sA.keys (fun q x y => Elixir.Module.Types.Descr.«opt_intersection/4» (D n) q x y (.map S))
    (fun name => ⟨(look name).1, (look name).2.1, fun x y w hx hy r => by rw [(look name).2.2 x y w hx hy r]; rfl⟩)
    keysI (fun name x y hx hy => fl (sA.fields name x hx) (sB.fields name y hy))
  refine ⟨.map I, Or.inr (Or.inr (Or.inr (Or.inr ⟨I, rfl, ⟨kI, fI⟩⟩))), ?_, fun w => ?_⟩
  · rw [unf_opt_inter _ (uA _ (by omega)) (uB _ (by omega)) ta tb]; exact run
  · rw [eA, eB, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc, semI _ _ (gptW _ _ _ w).2.2, Bool.and_eq_true]

/-- Optimized intersections of types of three element classes, the same at every call depth. -/
theorem xcl3_opt_interU (tin : Es (.atom "term")) (nin : Es (.map []))
    (oi : ∀ S, OptIAt Es Es Ty GW (gdw Ty Nd exp) Ke S) (oiL : ∀ S, OptIAt El El Rl GW (gdw Ty Nd exp) Ke S)
    (oiM : ∀ S, OptIAt Em Em Rm GW (gdw Ty Nd exp) Ke S)
    (biM : ∀ {a b c}, Em a → Em b → (∀ m, Ke ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) →
      Rm c)
    {H : Nat} (hH : L.length + 1 ≤ H) {a b : Term} (ha : XCL3 Fn Nd Et El Em H a) (hb : XCL3 Fn Nd Et El Em H b)
    (tya : Ty a) (tyb : Ty b) (S : List (Term × Term)) :
    ∃ c, ResL3 Fn Ty Rl Rm (3 * (H + H) + 3) a b c ∧
      (∀ m, Ke + 5 ≤ m → Elixir.Module.Types.Descr.«opt_intersection/3» (D m) a b (.map S) = .ok c) ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∧ gdw Ty Nd exp b w := by
  obtain ⟨c, hc, run₀, sem⟩ := xcl3_opt_inter g no mfx e0t e0l gc ef hKe sT sL sM inty lR rlT mR rmT rT mT mN tin nin oi
    oiL oiM biM hH ha hb tya tyb S (Nat.le_refl _)
  refine ⟨c, hc, fun m hm => ?_, sem⟩
  rw [← run₀]
  have hK := gc.hK
  obtain ⟨A, uA, sA, -⟩ := xcl3_unfT g no mfx e0t e0l gc hH ha tya
  obtain ⟨B, uB, sB, -⟩ := xcl3_unfT g no mfx e0t e0l gc hH hb tyb
  let gf : Term → Term → Term → Term := fun q x y =>
    match Elixir.Module.Types.Descr.«opt_intersection/4» (D (Ke + 3)) q x y (.map S) with
    | .ok w => w | .error _ => .nil
  refine unf_inter_congr (K := Ke + 3) uA uB sA.static sB.static (.map S) gf (fun k hk q x y hx hy => ?_)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨name, -, rfl⟩ := sA.keys q (by simp [hx])
  obtain ⟨u, r, -⟩ := xfl3_opt_interU gc ef hKe sT sL sM inty lR rlT mR rmT rT mT mN tin nin oi oiL oiM biM
    (sA.fields name x hx) (sB.fields name y hy) S
  rw [r k hk]
  simp [gf, r (Ke + 3) (Nat.le_refl _)]

omit mT mN in
/-- Optimized unions of types of three element classes. -/
theorem xcl3_opt_union (fu : FuseAt Es Ty GW (gdw Ty Nd exp) Ke)
    (ou : ∀ S, OptUAt Es Es Ty GW (gdw Ty Nd exp) Ke S) (ouM : ∀ S, OptUAt Em Em Rm GW (gdw Ty Nd exp) Ke S)
    (tty : ∀ {a}, Et a → Ty a)
    {H : Nat} (hH : L.length + 1 ≤ H) {a b : Term} (ha : XCL3 Fn Nd Et El Em H a) (hb : XCL3 Fn Nd Et El Em H b)
    (tya : Ty a) (tyb : Ty b) (S : List (Term × Term)) {m : Nat} (hm : Ke + 5 ≤ m) :
    ∃ c, ResL3 Fn Ty Rl Rm (H + H + 1) a b c ∧ Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map S) = .ok c ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∨ gdw Ty Nd exp b w := by
  have hK := gc.hK
  have tt := fun (w : GW) => gden_term (E := Ty) (exp := exp) (term_notin gc) w.1
  by_cases ta : a = .atom "term"
  · subst ta
    exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), opt_union_term_left _ _ _, fun w => ⟨fun _ => Or.inl (tt w), fun _ => tt w⟩⟩
  by_cases tb : b = .atom "term"
  · subst tb
    exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), opt_union_term_r _ _ _, fun w => ⟨fun _ => Or.inr (tt w), fun _ => tt w⟩⟩
  by_cases na : Term.compare (Term.fuel a (.map [])) a (.map []) = .eq
  · have e := xcl3_ne_none no ha ta na
    subst e
    exact ⟨b, Or.inr (Or.inl rfl), opt_union_none_l _ ta tb na,
      fun w => ⟨Or.inr, fun h => h.elim (fun h' => absurd h' (gdw_none gc w)) id⟩⟩
  by_cases nb : Term.compare (Term.fuel b (.map [])) b (.map []) = .eq
  · have e := xcl3_ne_none no hb tb nb
    subst e
    exact ⟨a, Or.inl rfl, opt_union_none_r _ ta tb na nb,
      fun w => ⟨Or.inl, fun h => h.elim id (fun h' => absurd h' (gdw_none gc w))⟩⟩
  obtain ⟨A, uA, sA, eA⟩ := xcl3_unfT g no mfx e0t e0l gc hH ha tya
  obtain ⟨B, uB, sB, eB⟩ := xcl3_unfT g no mfx e0t e0l gc hH hb tyb
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show Ke + 4 + 1 ≤ m by omega)
  have fl := fun {name : String} {x y : Term} (hx : XFL3 Fn Et El Em H name x) (hy : XFL3 Fn Et El Em H name y) =>
    xfl3_opt_union gc ef hKe sT sL sM inty lR rlT mR rmT rT fu ou ouM hx hy S (m := n) (by omega)
  obtain ⟨U, run, look, keysU⟩ := opt_merge_lookup n A B (.map S) (fun q x y hx hy => by
    obtain ⟨name, -, rfl⟩ := sA.keys q (by simp [hx])
    obtain ⟨u, run, -⟩ := fl (sA.fields name x hx) (sB.fields name y hy)
    exact ⟨u, run⟩)
  obtain ⟨kU, fU, semU⟩ := union_gen2 (Fc := XFL3 Fn Ty Rl Rm (H + H + 1)) sA.keys
    (fun name x hx => xfl3_mono tty lR mR (by omega) (sA.fields name x hx)) sB.keys
    (fun name x hx => xfl3_mono tty lR mR (by omega) (sB.fields name x hx))
    (fun q x y => Elixir.Module.Types.Descr.«opt_union/4» (D n) q x y (.map S)) look keysU
    (fun name x y hx hy => fl (sA.fields name x hx) (sB.fields name y hy))
  refine ⟨.map U, Or.inr (Or.inr (Or.inr (Or.inr ⟨U, rfl, ⟨kU, fU⟩⟩))), ?_, fun w => ?_⟩
  · rw [unf_opt_union _ (uA _ (by omega)) (uB _ (by omega)) ta tb na nb sA.static sB.static]; exact run
  · rw [eA, eB, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc, semU _ _ (gptW _ _ _ w).2.2, Bool.or_eq_true]

omit mT mN in
/-- Optimized unions of types of three element classes, the same at every call depth. -/
theorem xcl3_opt_unionU (fu : FuseAt Es Ty GW (gdw Ty Nd exp) Ke)
    (ou : ∀ S, OptUAt Es Es Ty GW (gdw Ty Nd exp) Ke S) (ouM : ∀ S, OptUAt Em Em Rm GW (gdw Ty Nd exp) Ke S)
    (tty : ∀ {a}, Et a → Ty a)
    {H : Nat} (hH : L.length + 1 ≤ H) {a b : Term} (ha : XCL3 Fn Nd Et El Em H a) (hb : XCL3 Fn Nd Et El Em H b)
    (tya : Ty a) (tyb : Ty b) (S : List (Term × Term)) :
    ∃ c, ResL3 Fn Ty Rl Rm (H + H + 1) a b c ∧ (∀ m, Ke + 5 ≤ m → Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map S) = .ok c) ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∨ gdw Ty Nd exp b w := by
  obtain ⟨c, hc, run₀, sem⟩ := xcl3_opt_union g no mfx e0t e0l gc ef hKe sT sL sM inty lR rlT mR rmT rT fu ou ouM tty
    hH ha hb tya tyb S (Nat.le_refl _)
  refine ⟨c, hc, fun m hm => ?_, sem⟩
  rw [← run₀]
  have hK := gc.hK
  obtain ⟨A, uA, sA, -⟩ := xcl3_unfT g no mfx e0t e0l gc hH ha tya
  obtain ⟨B, uB, sB, -⟩ := xcl3_unfT g no mfx e0t e0l gc hH hb tyb
  let gf : Term → Term → Term → Term := fun q x y =>
    match Elixir.Module.Types.Descr.«opt_union/4» (D (Ke + 3)) q x y (.map S) with
    | .ok w => w | .error _ => .nil
  refine unf_union_congr (K := Ke + 3) uA uB sA.static sB.static (.map S) gf (fun k hk q x y hx hy => ?_)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨name, -, rfl⟩ := sA.keys q (by simp [hx])
  obtain ⟨u, r, -⟩ := xfl3_opt_unionU gc ef hKe sT sL sM inty lR rlT mR rmT rT fu ou ouM
    (sA.fields name x hx) (sB.fields name y hy) S
  rw [r k hk]
  simp [gf, r (Ke + 3) (Nat.le_refl _)]

omit sT sL sM inty mR rmT mT mN in
/-- Optimized differences of types of three element classes, given the operations of the list literals' elements and
the leveled operations of the map literals' elements. -/
theorem xcl3_opt_diff (tty : ∀ {a}, Et a → Ty a) (lty : ∀ {a}, El a → Ty a)
    (efT : OptBase Et GW (gdw Et Nd exp) Ke)
    {F : Nat → Term → Prop} (incF : ∀ {i a}, F i a → Ty a)
    (monoF : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
    (inF : ∀ {a}, Em a → F 0 a) {H : Nat} (hH : L.length + 1 ≤ H)
    (oaL : ∀ S, OptAt El El Ty GW (gdw Ty Nd exp) Ke S) (odL : ∀ S, OptDAt El El Rl GW (gdw Ty Nd exp) Ke S)
    (ops : ∀ S, LevelOpsC F GW (gdw Ty Nd exp) Ke (mapClimb H H) S) {a b : Term}
    (ha : XCL3 Fn Nd Et El Em H a) (hb : XCL3 Fn Nd Et El Em H b) (tya : Ty a) (tyb : Ty b)
    (S : List (Term × Term)) {m : Nat} (hm : Ke + 5 ≤ m) :
    ∃ c, ResL3 Fn Et Rl (F (mapClimb H H)) (mapLitsB H H + H) a b c ∧
      Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∧ ¬gdw Ty Nd exp b w := by
  have hK := gc.hK
  have tt := fun (w : GW) => gden_term (E := Ty) (exp := exp) (term_notin gc) w.1
  have inFc : ∀ {a}, Em a → F (mapClimb H H) a := fun h => okL_le monoF (Nat.zero_le _) (inF h)
  by_cases tb : b = .atom "term"
  · subst tb
    exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), opt_diff_term_r _ _ _,
      fun w => ⟨fun h => absurd h (gdw_none gc w), fun h => absurd (tt w) h.2⟩⟩
  by_cases nb : Term.compare (Term.fuel b (.map [])) b (.map []) = .eq
  · have e := xcl3_ne_none no hb tb nb
    subst e
    exact ⟨a, Or.inl rfl, opt_diff_none_r _ tb nb, fun w => ⟨fun h => ⟨h, gdw_none gc w⟩, fun h => h.1⟩⟩
  obtain ⟨A, uA, sA, eA⟩ := xcl3_unfT g no mfx e0t e0l gc hH ha tya
  obtain ⟨B, uB, sB, eB⟩ := xcl3_unfT g no mfx e0t e0l gc hH hb tyb
  by_cases nB : B = []
  · subst nB
    have nb' : ∀ w, ¬gdw Ty Nd exp b w := fun w h => gdw_none gc w ((eB w).mp h)
    rw [unf_opt_diff_nil _ (uA m (by omega)) (uB m (by omega)) tb nb sA.static]
    by_cases ta : a = .atom "term"
    · subst ta
      exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by simp, fun w => ⟨fun h => ⟨h, nb' w⟩, fun h => h.1⟩⟩
    · exact ⟨.map A, Or.inr (Or.inr (Or.inr (Or.inr ⟨A, rfl, ⟨sA.keys, fun name x hx =>
          xfl3_mono id lR inFc (by omega) (sA.fields name x hx)⟩⟩))), by simp [ta],
        fun w => ⟨fun h => ⟨(eA w).mpr h, nb' w⟩, fun h => (eA w).mp h.1⟩⟩
  obtain ⟨n', rfl⟩ : ∃ n', m = n' + 2 := ⟨m - 2, by omega⟩
  obtain ⟨O, fold, kO, fO, semO⟩ := diff_gen2
    (Fc := XFL3 Fn Et Rl (F (mapClimb H H)) (mapLitsB H H + H)) sA.keys
    (fun name x hx => xfl3_mono id lR inFc (by omega) (sA.fields name x hx)) n' (optDFn (.map S))
    (fun q x y => Elixir.Module.Types.Descr.«opt_difference/4» (D n') q x y (.map S)) sB.keys
    (fun q x y => by
      rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_difference/3-anonymous-0-/3».pure]
      simp only [Elixir.Module.Types.Descr.«-opt_difference/3-anonymous-0-/4»])
    (fun name x y hx hy => by
      obtain ⟨w, run, k, sem⟩ := xfl3_opt_diff gc ef hKe lR rlT tty lty efT incF monoF fT fN inF oaL odL rT ops
        (sA.fields name x hx) (sB.fields name y hy) S (m := n') (by omega)
      exact ⟨w, run, fun kw => xfl3_mono id id id (by omega) (k kw), sem⟩)
  refine ⟨.map O, Or.inr (Or.inr (Or.inr (Or.inr ⟨O, rfl, ⟨kO, fO⟩⟩))), ?_, fun w => ?_⟩
  · rw [unf_opt_diff _ (uA _ (by omega)) (uB _ (by omega)) tb nb nB sA.static sB.static]
    simp [Erlang.maps.«fold/3»]
    simpa using fold
  · rw [eA, eB, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc, semO _ _ (gptW _ _ _ w).2.2]
    simp [Bool.and_eq_true]

omit sT sL sM inty mR rmT mT mN in
/-- Optimized differences of types of three element classes, the same at every call depth. -/
theorem xcl3_opt_diffU (tty : ∀ {a}, Et a → Ty a) (lty : ∀ {a}, El a → Ty a)
    (efT : OptBase Et GW (gdw Et Nd exp) Ke)
    {F : Nat → Term → Prop} (incF : ∀ {i a}, F i a → Ty a)
    (monoF : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
    (inF : ∀ {a}, Em a → F 0 a) {H : Nat} (hH : L.length + 1 ≤ H)
    (oaL : ∀ S, OptAt El El Ty GW (gdw Ty Nd exp) Ke S) (odL : ∀ S, OptDAt El El Rl GW (gdw Ty Nd exp) Ke S)
    (ops : ∀ S, LevelOpsC F GW (gdw Ty Nd exp) Ke (mapClimb H H) S) {a b : Term}
    (ha : XCL3 Fn Nd Et El Em H a) (hb : XCL3 Fn Nd Et El Em H b) (tya : Ty a) (tyb : Ty b)
    (S : List (Term × Term)) :
    ∃ c, ResL3 Fn Et Rl (F (mapClimb H H)) (mapLitsB H H + H) a b c ∧
      (∀ m, Ke + 5 ≤ m → Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c) ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∧ ¬gdw Ty Nd exp b w := by
  obtain ⟨c, hc, run₀, sem⟩ := xcl3_opt_diff g no mfx e0t e0l gc ef hKe lR rlT rT tty lty efT incF monoF fT fN inF hH
    oaL odL ops ha hb tya tyb S (Nat.le_refl _)
  refine ⟨c, hc, fun m hm => ?_, sem⟩
  rw [← run₀]
  have hK := gc.hK
  obtain ⟨A, uA, sA, -⟩ := xcl3_unfT g no mfx e0t e0l gc hH ha tya
  obtain ⟨B, uB, sB, -⟩ := xcl3_unfT g no mfx e0t e0l gc hH hb tyb
  let gf : Term → Term → Term → Term := fun q x y =>
    match Elixir.Module.Types.Descr.«opt_difference/4» (D (Ke + 3)) q x y (.map S) with
    | .ok w => w | .error _ => .nil
  refine unf_diff_congr (K := Ke + 3) uA uB sA.static sB.static (.map S) gf (fun k hk q x y hx hy => ?_)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨name, -, rfl⟩ := sA.keys q (by simp [hx])
  obtain ⟨u, r, -⟩ := xfl3_opt_diffU gc ef hKe lR rlT tty lty efT incF monoF fT fN inF oaL odL rT ops
    (sA.fields name x hx) (sB.fields name y hy) S
  rw [r k hk]
  simp [gf, r (Ke + 3) (Nat.le_refl _)]

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Plain intersections of types of three element classes: they keep the literals of their operands, so their map
fields have at most as many literals as both operands' together. -/

section
variable {E : Term → Prop}

/-- Plain unions of map fields keep their literals. -/
theorem bare_map_union_keep {x y w : Term} (fx : MField E x) (fy : MField E y) {d : Dispatcher}
    (run : Elixir.Module.Types.Descr.«bare_union/3» d (.atom "map") x y = .ok w) :
    ∀ ok : Term → Prop, OField ok x → OField ok y → OField ok w := by
  obtain ⟨r, run', -, keep, -⟩ := map_union_field (den := fun (_ : Term) (_ : Unit) => True) fx fy
  have e : Elixir.Module.Types.Descr.«bare_union/3» d (.atom "map") x y = .ok r := by
    simpa [Elixir.Module.Types.Descr.«bare_union/3»] using run'
  rw [e] at run
  cases run
  exact keep

/-- Plain intersections of map fields keep their literals. -/
theorem bare_map_inter_keep {x y w : Term} (fx : MField E x) (fy : MField E y) {d : Dispatcher}
    (run : Elixir.Module.Types.Descr.«bare_intersection/3» d (.atom "map") x y = .ok w) :
    ∀ ok : Term → Prop, OField ok x → OField ok y → OField ok w := by
  have run' : Elixir.Module.Types.Descr.«map_intersection/2» x y = .ok w := by
    simpa [Elixir.Module.Types.Descr.«bare_intersection/3»] using run
  intro ok ox oy
  rcases fx with ⟨k, rfl⟩ | wx
  · have e : Elixir.Module.Types.Descr.«map_intersection/2» (.tuple #[.integer k, .atom "open", .nil]) y = .ok y := by
      unfold Elixir.Module.Types.Descr.«map_intersection/2»; rfl
    rw [e] at run'; cases run'; exact oy
  have nx := not_top_of_ok wx mlit_not
  have oxB : Bdd ok x := ox.resolve_left fun ⟨k, e⟩ => nx _ e
  rcases fy with ⟨k, rfl⟩ | wy
  · have e : Elixir.Module.Types.Descr.«map_intersection/2» x (.tuple #[.integer k, .atom "open", .nil]) = .ok x := by
      unfold Elixir.Module.Types.Descr.«map_intersection/2»
      split
      · exact (nx _ rfl).elim
      · simp_all
      · rename_i h₁ h₂; exact (h₂ _ rfl).elim
    rw [e] at run'; cases run'; exact ox
  have ny := not_top_of_ok wy mlit_not
  have oyB : Bdd ok y := oy.resolve_left fun ⟨k, e⟩ => ny _ e
  obtain ⟨r, hr, okr, -⟩ := inter_ok wx wy
  rw [map_intersection_bdd nx ny, hr] at run'
  cases run'
  exact Or.inr (okr _ oxB oyB)

/-- Plain differences of map fields keep their literals. -/
theorem bare_map_diff_keep {x y w : Term} (fx : MField E x) (fy : MField E y) {d : Dispatcher}
    (run : Elixir.Module.Types.Descr.«bare_difference/3» d (.atom "map") x y = .ok w) :
    ∀ ok : Term → Prop, OField ok x → OField ok y → OField ok w := by
  have run' : Elixir.Module.Types.Descr.«map_difference/2» x y = .ok w := by
    simpa [Elixir.Module.Types.Descr.«bare_difference/3»] using run
  intro ok ox oy
  rcases fy with ⟨k, rfl⟩ | wy
  · have e : Elixir.Module.Types.Descr.«map_difference/2» x (.tuple #[.integer k, .atom "open", .nil]) =
        .ok (.atom "bdd_bot") := by unfold Elixir.Module.Types.Descr.«map_difference/2»; rfl
    rw [e] at run'; cases run'; exact Or.inr Bdd.bot
  have ny := not_top_of_ok wy mlit_not
  have oyB : Bdd ok y := oy.resolve_left fun ⟨k, e⟩ => ny _ e
  rcases fx with ⟨kt, rfl⟩ | wx
  · rcases wy.shape with rfl | rfl | ⟨k', a, b, rfl⟩ | ⟨h, lit, c, u, dd, rfl⟩
    · have e : Elixir.Module.Types.Descr.«map_difference/2» (.tuple #[.integer kt, .atom "open", .nil])
          (.atom "bdd_top") = .ok (.atom "bdd_bot") := by
        unfold Elixir.Module.Types.Descr.«map_difference/2»; simp [diff_leaf_top]
      rw [e] at run'; cases run'; exact Or.inr Bdd.bot
    · have e : Elixir.Module.Types.Descr.«map_difference/2» (.tuple #[.integer kt, .atom "open", .nil])
          (.atom "bdd_bot") = .ok (.tuple #[.integer kt, .atom "open", .nil]) := by
        unfold Elixir.Module.Types.Descr.«map_difference/2»; simp [diff_leaf_bot]
      rw [e] at run'; cases run'; exact ox
    all_goals
      obtain ⟨r, hr, keep, -⟩ := neg_ok wy
      rw [map_difference_neg ny _ rfl, hr] at run'
      cases run'
      exact Or.inr (keep _ oyB)
  · have nx := not_top_of_ok wx mlit_not
    have oxB : Bdd ok x := ox.resolve_left fun ⟨k, e⟩ => nx _ e
    obtain ⟨r, hr, keep, -⟩ := diff_ok wx wy
    rw [map_difference_bdd nx ny, hr] at run'
    cases run'
    exact Or.inr (keep _ oxB oyB)

/-- Map fields whose literals are among `U`. -/
abbrev MFU (E : Term → Prop) (U : List Term) (x : Term) : Prop := MField E x ∧ OField (· ∈ U) x

/-- The plain operations of map fields whose literals are among `U`. -/
theorem mapOpsU {V : Type} {den : Term → V → Prop} (K : Nat) (U : List Term) :
    KindOps K "map" (MFU E U) (ValMN E den) where
  resp := (mapOps (E := E) (den := den) K).resp
  wit := (mapOps (E := E) (den := den) K).wit
  top := fun t ht => by
    obtain ⟨f, l, s⟩ := (mapOps (E := E) (den := den) K).top t ht
    refine ⟨⟨f, ?_⟩, l, s⟩
    rcases ht with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨-, rfl⟩ <;> try simp at h
    exact Or.inl ⟨_, rfl⟩
  congr := fun fx fx' e p hp => (mapOps (E := E) (den := den) K).congr fx.1 fx'.1 e p hp
  union := fun fx fy => by
    obtain ⟨w, run, fw, sem, le⟩ := (mapOps (E := E) (den := den) K).union fx.1 fy.1
    exact ⟨w, run, ⟨fw, bare_map_union_keep fx.1 fy.1 (run K (Nat.le_refl _)) _ fx.2 fy.2⟩, sem, le⟩
  inter := fun fx fy => by
    obtain ⟨w, run, k, sem⟩ := (mapOps (E := E) (den := den) K).inter fx.1 fy.1
    exact ⟨w, run, fun kw => ⟨⟨(k kw).1, bare_map_inter_keep fx.1 fy.1 (run K (Nat.le_refl _)) _ fx.2 fy.2⟩,
      (k kw).2⟩, sem⟩
  diff := fun fx fy => by
    obtain ⟨w, run, k, sem⟩ := (mapOps (E := E) (den := den) K).diff fx.1 fy.1
    exact ⟨w, run, fun kw => ⟨⟨(k kw).1, bare_map_diff_keep fx.1 fy.1 (run K (Nat.le_refl _)) _ fx.2 fy.2⟩,
      (k kw).2⟩, sem⟩

end

/-- The plain operations of fields of three element classes, with map fields whose literals are among `U`. -/
theorem shapeOps3 {Et El Em : Term → Prop} (et : Et (.atom "term")) (el : El (.atom "term"))
    (shape : ∀ {a}, El a → a = .atom "term" ∨ (∃ X, a = .map X) ∨ IsNode a) (K : Nat) (U : List Term) :
    KindsOps K (TField Et) (LF El) (MFU Em U) (ValT Et (fun (_ : Term) (_ : Unit) => True))
      (ValLN El (fun (_ : Term) (_ : Unit) => True) (fun _ => False)) (ValMN Em (fun (_ : Term) (_ : Unit) => True)) :=
  ⟨tupleOps K ⟨et, fun _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩,
    listOps K { term := el, den_term := fun _ => trivial, resp := fun _ _ _ _ _ _ _ => trivial, shape := shape }
      ⟨⟨[()], ()⟩, by simp, fun h => h⟩,
    mapOpsU K U⟩

section
variable {Fn : Term → Prop} {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X)
  {Et El Em : Term → Prop} (e0t : ∀ {a}, E0 Nd L N a → Et a) (e0l : ∀ {a}, E0 Nd L N a → El a)
  {Ty : Term → Prop} {K : Nat} (gc : GClass Fn Nd Ty exp K)
include g no mfx e0t e0l gc

/-- Plain intersections of types of three element classes are such types, with at most as many map literals as both
operands together. -/
theorem xcl3_bare_inter (et : Et (.atom "term")) (el : El (.atom "term"))
    (shape : ∀ {a}, El a → a = .atom "term" ∨ (∃ X, a = .map X) ∨ IsNode a)
    {H : Nat} (hH : L.length + 1 ≤ H) {a b c : Term} (ha : XCL3 Fn Nd Et El Em H a) (hb : XCL3 Fn Nd Et El Em H b)
    (tya : Ty a) (tyb : Ty b) {K' : Nat} (hK' : 3 ≤ K')
    (runc : ∀ m, K' ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) :
    XCL3 Fn Nd Et El Em (H + H + 1) c := by
  have up : ∀ {x}, XCL3 Fn Nd Et El Em H x → XCL3 Fn Nd Et El Em (H + H + 1) x := fun h => xcl3_mono id id id (by omega) h
  by_cases ta : a = .atom "term"
  · subst ta
    have e := (runc K' (Nat.le_refl _)).symm.trans (by unfold Elixir.Module.Types.Descr.«bare_intersection/2»; rfl)
    cases e; exact up hb
  by_cases tb : b = .atom "term"
  · subst tb
    have e := (runc K' (Nat.le_refl _)).symm.trans (inter_term_right _ _)
    cases e; exact up ha
  obtain ⟨A, uA, sA, -⟩ := xcl3_unfT g no mfx e0t e0l gc hH ha tya
  obtain ⟨B, uB, sB, -⟩ := xcl3_unfT g no mfx e0t e0l gc hH hb tyb
  have lits : ∀ {X : List (Term × Term)}, DescrC Fn (TField Et) (LF El) (MFL Em H) X →
      ∃ U : List Term, U.length ≤ H ∧ ∀ z, mapLookup X (.atom "map") = some z → OField (· ∈ U) z := by
    intro X sX
    cases hz : mapLookup X (.atom "map") with
    | none => exact ⟨[], by simp, fun z h => by cases h⟩
    | some z =>
      obtain ⟨U, lU, wU⟩ := (fieldC_map (sX.fields "map" z hz)).2
      exact ⟨U, lU, fun z' h => by cases h; exact Or.inr wU⟩
  obtain ⟨UA, lA, hUA⟩ := lits sA
  obtain ⟨UB, lB, hUB⟩ := lits sB
  have toU : ∀ {X : List (Term × Term)} {U' : List Term}, DescrC Fn (TField Et) (LF El) (MFL Em H) X →
      (∀ z, mapLookup X (.atom "map") = some z → OField (· ∈ U') z) →
      DescrC Fn (TField Et) (LF El) (MFU Em U') X := by
    intro X U' sX hU
    refine ⟨sX.keys, fun name z hz => ?_⟩
    rcases sX.fields name z hz with ⟨rfl, f⟩ | ⟨rfl, f⟩ | ⟨rfl, f⟩ | ⟨rfl, f⟩ | ⟨rfl, f⟩ | ⟨rfl, f⟩
    · exact Or.inl ⟨rfl, f⟩
    · exact Or.inr (Or.inl ⟨rfl, f⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, f⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, f.1, hU z hz⟩))))
  have sA' := toU (U' := UA ++ UB) sA fun z hz => OField.mono (fun _ h => List.mem_append_left _ h) (hUA z hz)
  have sB' := toU (U' := UA ++ UB) sB fun z hz => OField.mono (fun _ h => List.mem_append_right _ h) (hUB z hz)
  have fc : FunCOps 1 Fn True := gc.fn.ops
  obtain ⟨I, runI, sI, -⟩ := descr_inter (FV := fun _ _ => True) (shapeOps3 (Em := Em) et el shape 1 (UA ++ UB)) fc
    (m := K' + 2) (by omega) sA' sB'
  have h1 : Elixir.Module.Types.Descr.«bare_intersection/2» (D (K' + 3)) a b = .ok (.map I) := by
    rw [unf_inter _ (uA _ (by omega)) (uB _ (by omega)) ta tb]; exact runI
  have e := (runc (K' + 3) (by omega)).symm.trans h1
  cases e
  refine Or.inr (Or.inr ⟨I, rfl, ⟨sI.keys, fun name z hz => ?_⟩⟩)
  rcases sI.fields name z hz with ⟨rfl, f⟩ | ⟨rfl, f⟩ | ⟨rfl, f⟩ | ⟨rfl, f⟩ | ⟨rfl, f⟩ | ⟨rfl, f⟩
  · exact Or.inl ⟨rfl, f⟩
  · exact Or.inr (Or.inl ⟨rfl, f⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, f⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f⟩))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, f.1, ?_⟩))))
    exact (ofield_litsLe f.2).mono (by simp; omega)

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Towers of element classes: families of classes, each inside the nested types of some depth, whose optimized
operations land one class up at every seen set, and whose plain intersections too (map literals of domains intersect
their values plainly). The nested types whose map literals only hold the top and empty types make one; types whose
tuple literals hold nested types, and whose list and map literals hold elements of a tower, with boundedly many map
literals, make another one above it. By induction on the depth, the hashed nested types of every depth start a tower,
which gives the leveled operations above them. -/

/-- A tower of element classes over a group. -/
structure Tw (Fn : Term → Prop) (Nd L : List Term) (N : Nat) (exp : Term → Term) (G : Nat → Term → Prop) : Prop where
  mono : ∀ {i a}, G i a → G (i + 1) a
  term : ∀ i, G i (.atom "term")
  base : ∀ {a}, TDN Nd L N 0 a → G 0 a
  dep : ∀ i, ∃ c, ∀ {a}, G i a → TD Fn Nd L N c a
  ops : ∀ i, ∃ C₀ Kd, ∀ C, C₀ ≤ C → ∀ S,
    OptAt (G i) (G i) (G (i + 1)) GW (gdw (TD Fn Nd L N C) Nd exp) Kd S
  bi : ∀ i, ∃ Kb, ∀ {a b c m}, G i a → G i b → Kb ≤ m →
    Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c → G (i + 1) c

section
variable {Fn : Term → Prop} {Nd L : List Term} {N : Nat} {exp : Term → Term} {G : Nat → Term → Prop}

theorem Tw.le (tw : Tw Fn Nd L N exp G) {i j : Nat} (le : i ≤ j) {a : Term} (h : G i a) : G j a :=
  okL_le (ok := G) tw.mono le h

theorem Tw.e0 (tw : Tw Fn Nd L N exp G) (i : Nat) {a : Term} (h : E0 Nd L N a) : G i a :=
  tw.le (Nat.zero_le _) (tw.base (e0_tdn h))

theorem Tw.none (tw : Tw Fn Nd L N exp G) (i : Nat) : G i (.map []) := tw.e0 i e0_none

/-- The operations of the classes of a tower from `j` on, for `M` classes, from a common depth and call depth. -/
theorem Tw.upto (tw : Tw Fn Nd L N exp G) (j : Nat) : ∀ M, ∃ C₀ Kd, ∀ C, C₀ ≤ C → ∀ S, ∀ i, i < M →
    OptAt (G (j + i)) (G (j + i)) (G (j + i + 1)) GW (gdw (TD Fn Nd L N C) Nd exp) Kd S
  | 0 => ⟨0, 0, fun _ _ _ i hi => absurd hi (Nat.not_lt_zero _)⟩
  | M + 1 => by
    obtain ⟨C₀, K₀, h₀⟩ := tw.upto j M
    obtain ⟨C₁, K₁, h₁⟩ := tw.ops (j + M)
    refine ⟨max C₀ C₁, max K₀ K₁, fun C hC S i hi => ?_⟩
    by_cases lt : i < M
    · exact (h₀ C (by omega) S i lt).restrict id id id (Nat.le_max_left _ _)
    · obtain rfl : i = M := by omega
      exact (h₁ C (by omega) S).restrict id id id (Nat.le_max_right _ _)

/-- The leveled operations of a tower from `j` on, for `M` levels: the classes from `j`, stopped at `j + M`. -/
theorem Tw.levels (tw : Tw Fn Nd L N exp G) (j M : Nat) : ∃ C₀ Kd, ∀ C, C₀ ≤ C → ∀ S,
    LevelOpsC (fun i => G (j + min i M)) GW (gdw (TD Fn Nd L N C) Nd exp) Kd M S := by
  obtain ⟨C₀, Kd, h⟩ := tw.upto j M
  refine ⟨C₀, Kd, fun C hC S i hi => ?_⟩
  have e₁ : min i M = i := Nat.min_eq_left (by omega)
  have e₂ : min (i + 1) M = i + 1 := Nat.min_eq_left (by omega)
  show OptDAt (G (j + min i M)) (G (j + min i M)) (G (j + min (i + 1) M)) GW _ _ S ∧
    OptIAt (G (j + min i M)) (G (j + min i M)) (G (j + min (i + 1) M)) GW _ _ S ∧
    OptUAt (G (j + min i M)) (G (j + min i M)) (G (j + min (i + 1) M)) GW _ _ S
  rw [e₁, e₂, ← Nat.add_assoc]
  have oa := h C hC S i hi
  exact ⟨oa.toD, oa.toI, oa.toU⟩

end

/-- Results over classes inside a semantic class are results over the semantic class. -/
theorem resL3_resc {Fn Ty Rt Rl Rm : Term → Prop} {H : Nat} (st : ∀ {a}, Rt a → Ty a) (sl : ∀ {a}, Rl a → Ty a)
    (sm : ∀ {a}, Rm a → Ty a) (tt : Ty (.atom "term")) (tn : Ty (.map [])) {a b c : Term} (ha : Ty a) (hb : Ty b)
    (hc : ResL3 Fn Rt Rl Rm H a b c) : ResC Fn Ty c := by
  rcases hc with rfl | rfl | rfl | rfl | ⟨U, rfl, sU⟩
  · exact Or.inl ha
  · exact Or.inl hb
  · exact Or.inl tt
  · exact Or.inl tn
  · exact Or.inr ⟨U, rfl, ⟨sU.keys, fun name x hx => xfl3_xf (Es := Ty) st sl sm (sU.fields name x hx)⟩⟩

/-- Types of a tower's class `j` with tuple literals of depth `C` and at most `H` map literals. -/
abbrev XT (Fn : Term → Prop) (Nd L : List Term) (N : Nat) (G : Nat → Term → Prop) (j H C : Nat) : Term → Prop :=
  XCL3 Fn Nd (TD Fn Nd L N C) (G j) (G j) H

section
variable {Fn : Term → Prop} {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)

include g in
/-- Types of three element classes inside the nested types of depth `C` are nested types of depth `C + 1`. -/
theorem xcl3_td {Et El Em : Term → Prop} {C H : Nat} (st : ∀ {a}, Et a → TD Fn Nd L N C a)
    (sl : ∀ {a}, El a → TD Fn Nd L N C a) (sm : ∀ {a}, Em a → TD Fn Nd L N C a) {a : Term}
    (h : XCL3 Fn Nd Et El Em H a) : TD Fn Nd L N (C + 1) a := by
  rcases h with rfl | mn | ⟨M, rfl, sM⟩
  · exact td_term
  · exact e0_td ⟨(g.nodes _ mn).2.2.1, Or.inr mn⟩
  · exact Or.inr ⟨M, rfl, ⟨sM.keys, fun name x hx => xfl3_xf (Es := TD Fn Nd L N C) st sl sm
      (sM.fields name x hx)⟩⟩

/-- Types whose literals hold elements of `Q` are types of three element classes holding `Q`. -/
theorem xcl_xcl3 {Q Et El Em : Term → Prop} (st : ∀ {a}, Q a → Et a) (sl : ∀ {a}, Q a → El a)
    (sm : ∀ {a}, Q a → Em a) {H : Nat} {a : Term} (h : XCL Fn Nd Q H a) : XCL3 Fn Nd Et El Em H a := by
  rcases h with ⟨h | mn | ⟨M, rfl, sM⟩, lits⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl mn)
  · refine Or.inr (Or.inr ⟨M, rfl, ⟨sM.keys, fun name x hx => ?_⟩⟩)
    rcases sM.fields name x hx with ⟨rfl, f⟩ | ⟨rfl, f⟩ | ⟨rfl, f⟩ | ⟨rfl, f⟩ | ⟨rfl, f⟩ | ⟨rfl, f⟩
    · exact Or.inl ⟨rfl, f⟩
    · exact Or.inr (Or.inl ⟨rfl, f⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, f⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f.mono fun _ h => LLit.mono (fun _ h => sl h) h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, OField.mono (fun _ h => TLit.mono (fun _ h => st h) h) f⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, OField.mono (fun _ h => MLit.mono (fun _ h => sm h) h) f,
        lits M rfl x hx⟩))))

variable (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X) (cov : GroupCovers Nd)
  {c₀ : Nat} (fo : FnOk Fn Nd L N exp c₀)
include g no mfx cov fo

/-- One level of the tower above a tower: the optimized operations of the types of class `j` with tuple literals of
depth `C` and at most `H` map literals land in such types of a later class, a larger bound and a deeper depth, with
their values in any class of nested types deep enough. -/
theorem xcl3_step {G : Nat → Term → Prop} (tw : Tw Fn Nd L N exp G) (j H C : Nat) (hH : L.length + 1 ≤ H)
    (hC : ∀ {a}, G j a → TD Fn Nd L N C a) (hC0 : c₀ ≤ C) :
    ∃ j' H' C' C₀ Ke, j + 1 ≤ j' ∧ H + H + 1 ≤ H' ∧ C ≤ C' ∧ (∀ {a}, G j' a → TD Fn Nd L N C' a) ∧
      ∀ C'', C₀ ≤ C'' → ∀ S,
        OptAt (XT Fn Nd L N G j H C) (XT Fn Nd L N G j H C) (XT Fn Nd L N G j' H' C') GW
          (gdw (TD Fn Nd L N C'') Nd exp) Ke S := by
  obtain ⟨Cl, Kl, lev⟩ := tw.levels j (mapClimb H H)
  obtain ⟨Cl₀, Kl₀, ops₀⟩ := tw.ops j
  obtain ⟨cM, hcM⟩ := tw.dep (j + mapClimb H H + 1)
  obtain ⟨Bi, Ki, hBi, hi⟩ := td_opt_inter g no mfx fo cov C
  obtain ⟨Bu, Ku, hBu, hu⟩ := td_opt_union g no fo mfx cov C
  obtain ⟨Kb, hbi⟩ := tw.bi j
  obtain ⟨C', hC₁, hC₂, hC₃, hC₄, hC₅, hC₆⟩ : ∃ C', Cl ≤ C' ∧ Cl₀ ≤ C' ∧ cM ≤ C' ∧ Bi ≤ C' ∧ Bu ≤ C' ∧
      C + c₀ ≤ C' :=
    ⟨Cl + Cl₀ + cM + Bi + Bu + C + c₀, by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨Kf, fuT⟩ := td_fuseAt g no fo C C' hC₆
  obtain ⟨K, gc⟩ := fo.gc (C' + 1) (by omega)
  obtain ⟨KC, gcC⟩ := fo.gc C hC0
  obtain ⟨KBi, gcBi⟩ := fo.gc Bi (by omega)
  obtain ⟨KBu, gcBu⟩ := fo.gc Bu (by omega)
  have hK := gc.hK
  obtain ⟨Ke, k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈⟩ : ∃ Ke, Kl ≤ Ke ∧ Kl₀ ≤ Ke ∧ Ki ≤ Ke ∧ Ku ≤ Ke ∧ Kf ≤ Ke ∧
      K + 15 ≤ Ke ∧ KC + 15 ≤ Ke ∧ Kb ≤ Ke :=
    ⟨Kl + Kl₀ + Ki + Ku + Kf + K + KC + Kb + 15, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega⟩
  -- the semantic class and its facts
  have ef : OptBase (TD Fn Nd L N (C' + 1)) GW (gdw (TD Fn Nd L N (C' + 1)) Nd exp) Ke :=
    (fo.ob g no (by omega) gc).mono k₆
  have efT : OptBase (TD Fn Nd L N C) GW (gdw (TD Fn Nd L N C) Nd exp) Ke :=
    (fo.ob g no hC0 gcC).mono k₇
  have toTy : ∀ {i a}, i ≤ j + mapClimb H H + 1 → G i a → TD Fn Nd L N (C' + 1) a :=
    fun le h => td_mono (by omega) (hcM (tw.le le h))
  have inty : ∀ {a}, TD Fn Nd L N C a → TD Fn Nd L N (C' + 1) a := fun h => td_mono (by omega) h
  have oi : ∀ S, OptIAt (TD Fn Nd L N C) (TD Fn Nd L N C) (TD Fn Nd L N (C' + 1)) GW
      (gdw (TD Fn Nd L N (C' + 1)) Nd exp) Ke S := fun S =>
    ((hi S).liftG gcBi gc (fun h => td_mono (by omega) h) (fun h => td_mono (by omega) h)).restrict id id id k₃
  have ou : ∀ S, OptUAt (TD Fn Nd L N C) (TD Fn Nd L N C) (TD Fn Nd L N (C' + 1)) GW
      (gdw (TD Fn Nd L N (C' + 1)) Nd exp) Ke S := fun S =>
    ((hu S).liftG gcBu gc (fun h => td_mono (by omega) h) (fun h => td_mono (by omega) h)).restrict id id id k₄
  have fu : FuseAt (TD Fn Nd L N C) (TD Fn Nd L N (C' + 1)) GW (gdw (TD Fn Nd L N (C' + 1)) Nd exp) Ke :=
    fuT.restrict id k₅
  -- the operations of the elements of class `j`
  have oL : ∀ S, OptAt (G j) (G j) (G (j + 1)) GW (gdw (TD Fn Nd L N (C' + 1)) Nd exp) Ke S := fun S =>
    (ops₀ (C' + 1) (by omega) S).restrict id id id k₂
  have oaL : ∀ S, OptAt (G j) (G j) (TD Fn Nd L N (C' + 1)) GW (gdw (TD Fn Nd L N (C' + 1)) Nd exp) Ke S :=
    fun S => (oL S).restrict id id (fun h => toTy (by omega) h) (Nat.le_refl _)
  have biM : ∀ {a b c}, G j a → G j b →
      (∀ m, Ke ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) → G (j + 1) c :=
    fun ha hb run => hbi ha hb (show Kb ≤ Ke + Kb by omega) (run (Ke + Kb) (by omega))
  -- the leveled operations of the map literals' elements
  let F : Nat → Term → Prop := fun i => G (j + min i (mapClimb H H))
  have incF : ∀ {i a}, F i a → TD Fn Nd L N (C' + 1) a := fun h => toTy (by omega) h
  have monoF : ∀ {i a}, F i a → F (i + 1) a := fun h => tw.le (by omega) h
  have ops : ∀ S, LevelOpsC F GW (gdw (TD Fn Nd L N (C' + 1)) Nd exp) Ke (mapClimb H H) S :=
    fun S => (lev (C' + 1) (by omega) S).fuel k₁
  have inF : ∀ {a}, G j a → F 0 a := fun h => by
    show G (j + min 0 (mapClimb H H)) _
    rw [Nat.zero_min, Nat.add_zero]; exact h
  have e0t : ∀ {a}, E0 Nd L N a → TD Fn Nd L N C a := fun h => e0_td h
  have e0l : ∀ {a}, E0 Nd L N a → G j a := fun h => tw.e0 j h
  have tyX : ∀ {a}, XT Fn Nd L N G j H C a → TD Fn Nd L N (C' + 1) a :=
    fun h => td_mono (by omega) (xcl3_td g id hC hC h)
  let j' := j + mapClimb H H + 1
  let H' := 3 * (H + H) + 3 + (mapLitsB H H + H)
  have upX : ∀ {a}, XT Fn Nd L N G j H C a → XT Fn Nd L N G j' H' (C' + 1) a :=
    fun h => xcl3_mono inty (fun h => tw.le (by omega) h) (fun h => tw.le (by omega) h) (by omega) h
  obtain ⟨K', gc'⟩ := fo.gc (C' + 1 + 1) (by omega)
  refine ⟨j', H', C' + 1, C' + 1 + 1, Ke + 5, by omega, by omega, by omega, fun h => toTy (Nat.le_refl _) h,
    fun C'' hC'' S => OptAt.mk3 ⟨fun {a b} pa pb => ?_⟩ ⟨fun {a b} pa pb => ?_⟩
      ⟨fun {a b} pa pb => ?_⟩⟩
  all_goals obtain ⟨K₂, gc₂⟩ := fo.gc C'' (by omega)
  all_goals have tr := fun {x} (hx : TD Fn Nd L N (C' + 1) x) w =>
    gdw_transferA gc gc₂ (fun h => td_mono (show C' + 1 ≤ C'' by omega) h) hx w
  all_goals have tr' := fun {x} (hx : TD Fn Nd L N (C' + 1 + 1) x) w =>
    gdw_transferA gc' gc₂ (fun h => td_mono (show C' + 1 + 1 ≤ C'' by omega) h) hx w
  · obtain ⟨c, hc, run, sem⟩ := xcl3_opt_unionU g no mfx e0t e0l gc ef (by omega) (Es := TD Fn Nd L N C) id hC hC
      inty tw.mono (fun h => toTy (by omega) h) tw.mono (fun h => toTy (by omega) h) (tw.term _) fu ou
      (fun S => (oL S).toU) inty hH pa pb (tyX pa) (tyX pb) S
    have xc := resL3_xcl id (fun h => tw.le (by omega) h) (fun h => tw.le (by omega) h) (by omega) (upX pa) (upX pb) hc
    obtain ⟨tc, ec⟩ := resc_up gc gc' (resL3_resc (Ty := TD Fn Nd L N (C' + 1)) id (fun h => toTy (by omega) h)
      (fun h => toTy (by omega) h) (tt := td_term) (tn := td_none) (ha := tyX pa) (hb := tyX pb) (hc := hc))
    exact ⟨c, xc, run, fun w => by rw [← tr' tc, ec, sem, tr (tyX pa), tr (tyX pb)]⟩
  · obtain ⟨c, hc, run, sem⟩ := xcl3_opt_interU g no mfx e0t e0l gc ef (by omega) (Es := TD Fn Nd L N C) id hC hC
      inty tw.mono (fun h => toTy (by omega) h) tw.mono (fun h => toTy (by omega) h) (tw.term _) (tw.term _)
      (tw.none _) td_term td_none oi (fun S => (oL S).toI) (fun S => (oL S).toI) biM hH pa pb (tyX pa)
      (tyX pb) S
    have xc := resL3_xcl id (fun h => tw.le (by omega) h) (fun h => tw.le (by omega) h) (by omega) (upX pa) (upX pb) hc
    obtain ⟨tc, ec⟩ := resc_up gc gc' (resL3_resc (Ty := TD Fn Nd L N (C' + 1)) id (fun h => toTy (by omega) h)
      (fun h => toTy (by omega) h) (tt := td_term) (tn := td_none) (ha := tyX pa) (hb := tyX pb) (hc := hc))
    exact ⟨c, xc, run, fun w => by rw [← tr' tc, ec, sem, tr (tyX pa), tr (tyX pb)]⟩
  · obtain ⟨c, hc, run, sem⟩ := xcl3_opt_diffU g no mfx e0t e0l gc ef (by omega) tw.mono (fun h => toTy (by omega) h)
      (tw.term _) inty (fun h => toTy (by omega) h) efT (F := F) incF monoF (fun _ => tw.term _) (fun _ => tw.none _) inF hH
      oaL (fun S => (oL S).toD) ops pa pb (tyX pa) (tyX pb) S
    have xc := resL3_xcl inty (fun h => tw.le (by omega) h) (fun h => tw.le (by omega) h) (by omega) (upX pa) (upX pb)
      hc
    obtain ⟨tc, ec⟩ := resc_up gc gc' (resL3_resc (Ty := TD Fn Nd L N (C' + 1)) inty (fun h => toTy (by omega) h)
      (fun h => incF h) (tt := td_term) (tn := td_none) (ha := tyX pa) (hb := tyX pb) (hc := hc))
    exact ⟨c, xc, run, fun w => by rw [← tr' tc, ec, sem, tr (tyX pa), tr (tyX pb)]⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The towers by depth: the nested types whose map literals only hold the top and empty types make the first one,
each tower gives the next one (`tower_step`), and the hashed nested types of depth `d` start the `d + 1`-th one. Their
classes give the leveled operations above the hashed types of every depth (`tdh_levels`), hence the optimized
operations of the hashed nested types of every depth, differences included (`tdh_opt_total`, `env_opt_all`). -/

/-- Maps with the same lookups as a map of three element classes are maps of those classes. -/
theorem xcl3_lookup_congr {Fn : Term → Prop} {Nd : List Term} {Et El Em : Term → Prop} {H : Nat}
    (hn : ∀ X : List (Term × Term), Term.map X ∉ Nd) {A B : List (Term × Term)} (h : XCL3 Fn Nd Et El Em H (.map B))
    (e : ∀ q, mapLookup A q = mapLookup B q) : XCL3 Fn Nd Et El Em H (.map A) := by
  rcases h with h | h | ⟨M, h, sM⟩
  · cases h
  · exact absurd h (hn B)
  · cases h; exact Or.inr (Or.inr ⟨A, rfl, sM.congr e⟩)

/-- Under a deep invariant, the group's nodes are not maps. -/
theorem group_map_notin {Nd L : List Term} {N K₀ : Nat} (g : GroupOk Nd L N K₀) (X : List (Term × Term)) :
    Term.map X ∉ Nd := fun m => by
  obtain ⟨x, y, z, e⟩ := (g.nodes _ m).1; cases e

section
variable {Fn : Term → Prop} {Nd L : List Term} {N K₀ c₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X) (cov : GroupCovers Nd)
  (fo : FnOk Fn Nd L N exp c₀)
include g no mfx cov fo

/-- The nested types whose map literals only hold the top and empty types make a tower. -/
theorem tdn_tower : ∃ G, Tw Fn Nd L N exp G := by
  have h := tdn_opt_total g no mfx cov
  let Bf : Nat → Nat := fun d => (h d).choose
  let Kf : Nat → Nat := fun d => (h d).choose_spec.choose
  have hle : ∀ d, d ≤ Bf d := fun d => (h d).choose_spec.choose_spec.1
  have hops : ∀ d S, OptAt (TDN Nd L N d) (TDN Nd L N d) (TDN Nd L N (Bf d)) GW (gdw (TDN Nd L N (Bf d)) Nd exp)
      (Kf d) S := fun d => (h d).choose_spec.choose_spec.2
  let lv : Nat → Nat := fun i => Nat.rec 0 (fun _ b => Bf b) i
  have lv_succ : ∀ i, lv (i + 1) = Bf (lv i) := fun _ => rfl
  refine ⟨fun i => TDN Nd L N (lv i), {
    mono := fun {i a} h => by show TDN Nd L N (lv (i + 1)) a; rw [lv_succ]; exact tdn_mono (hle _) h
    term := fun _ => tdn_term
    base := fun h => h
    dep := fun i => ⟨lv i, fun h => td_monoF fo.ftop (tdn_td h)⟩
    ops := fun i => ⟨max (Bf (lv i)) c₀, Kf (lv i), fun C hC S => ?_⟩
    bi := fun i => ?_ }⟩
  · obtain ⟨K₁, gc₁⟩ := tdn_gclass g no mfx (Bf (lv i))
    obtain ⟨K₂, gc₂⟩ := fo.gc C (by omega)
    have sub : ∀ {x}, TDN Nd L N (Bf (lv i)) x → TD Fn Nd L N C x := fun h =>
      td_mono (by omega) (td_monoF fo.ftop (tdn_td h))
    show OptAt (TDN Nd L N (lv i)) (TDN Nd L N (lv i)) (TDN Nd L N (lv (i + 1))) GW _ _ S
    rw [lv_succ]
    exact optAt_den gc₁ gc₂ sub (fun h => tdn_mono (hle _) h) id (hops (lv i) S)
  · obtain ⟨K, gc⟩ := tdn_gclass g no mfx (lv i)
    refine ⟨K, fun {a b c m} ha hb hm run => ?_⟩
    obtain ⟨c', hc', run'⟩ := gc.inter ha hb
    rw [run' m hm] at run
    cases run
    show TDN Nd L N (lv (i + 1)) c
    rw [lv_succ]
    exact tdn_mono (hle _) hc'

/-- Above a tower, the types whose tuple literals hold nested types and whose list and map literals hold elements of
the tower's classes, with boundedly many map literals, make a tower, starting from the types whose literals hold
elements of a class `Q` inside the tower's first class, with at most as many map literals as the group's, and one
more. -/
theorem tower_step {G : Nat → Term → Prop} (tw : Tw Fn Nd L N exp G) {Q : Term → Prop} {C₁ : Nat}
    (qG : ∀ {a}, Q a → G 0 a) (qT : ∀ {a}, Q a → TD Fn Nd L N C₁ a) :
    ∃ G', Tw Fn Nd L N exp G' ∧ (∀ {a}, XCL Fn Nd Q (L.length + 1) a → G' 0 a) ∧
      ∀ i {A B : List (Term × Term)}, G' i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → G' i (.map A) := by
  obtain ⟨cd, hcd⟩ := tw.dep 0
  let Inv : Nat × Nat × Nat → Prop := fun p => L.length + 1 ≤ p.2.1 ∧ c₀ ≤ p.2.2 ∧ ∀ {a}, G p.1 a → TD Fn Nd L N p.2.2 a
  have hs : ∀ p : Nat × Nat × Nat, ∃ q : Nat × Nat × Nat, ∃ C₀ Ke : Nat, Inv p → Inv q ∧ p.1 + 1 ≤ q.1 ∧
      p.2.1 + p.2.1 + 1 ≤ q.2.1 ∧ p.2.2 ≤ q.2.2 ∧ ∀ C'', C₀ ≤ C'' → ∀ S,
        OptAt (XT Fn Nd L N G p.1 p.2.1 p.2.2) (XT Fn Nd L N G p.1 p.2.1 p.2.2) (XT Fn Nd L N G q.1 q.2.1 q.2.2) GW
          (gdw (TD Fn Nd L N C'') Nd exp) Ke S := by
    intro p
    by_cases hp : Inv p
    · obtain ⟨j', H', C', C₀, Ke, h₁, h₂, h₃, h₄, h⟩ := xcl3_step g no mfx cov fo tw p.1 p.2.1 p.2.2 hp.1 hp.2.2
        hp.2.1
      exact ⟨(j', H', C'), C₀, Ke, fun _ => ⟨⟨by simp only; omega, by simp only; omega, h₄⟩, h₁, h₂, h₃, h⟩⟩
    · exact ⟨p, 0, 0, fun h => absurd h hp⟩
  let nx : Nat × Nat × Nat → Nat × Nat × Nat := fun p => (hs p).choose
  have hspec := fun p => (hs p).choose_spec.choose_spec.choose_spec
  let p₀ : Nat × Nat × Nat := (0, L.length + 1, max (max C₁ cd) c₀)
  let sq : Nat → Nat × Nat × Nat := fun i => Nat.rec p₀ (fun _ p => nx p) i
  have sq_succ : ∀ i, sq (i + 1) = nx (sq i) := fun _ => rfl
  have inv : ∀ i, Inv (sq i) := by
    intro i
    induction i with
    | zero => exact ⟨Nat.le_refl _, Nat.le_max_right _ _, fun h => td_mono (show cd ≤ max (max C₁ cd) c₀ by omega) (hcd h)⟩
    | succ i ih => rw [sq_succ]; exact (hspec _ ih).1
  have step : ∀ i, Inv (nx (sq i)) ∧ (sq i).1 + 1 ≤ (nx (sq i)).1 ∧
      (sq i).2.1 + (sq i).2.1 + 1 ≤ (nx (sq i)).2.1 ∧ (sq i).2.2 ≤ (nx (sq i)).2.2 ∧ ∀ C'',
        (hs (sq i)).choose_spec.choose ≤ C'' → ∀ S,
        OptAt (XT Fn Nd L N G (sq i).1 (sq i).2.1 (sq i).2.2) (XT Fn Nd L N G (sq i).1 (sq i).2.1 (sq i).2.2)
          (XT Fn Nd L N G (nx (sq i)).1 (nx (sq i)).2.1 (nx (sq i)).2.2) GW (gdw (TD Fn Nd L N C'') Nd exp)
          (hs (sq i)).choose_spec.choose_spec.choose S := fun i => hspec (sq i) (inv i)
  refine ⟨fun i => XT Fn Nd L N G (sq i).1 (sq i).2.1 (sq i).2.2, {
    mono := fun {i a} h => ?_
    term := fun _ => xcl3_term
    base := fun {a} h => ?_
    dep := fun i => ⟨(sq i).2.2 + 1, fun h => xcl3_td g id (inv i).2.2 (inv i).2.2 h⟩
    ops := fun i => ⟨(hs (sq i)).choose_spec.choose, (hs (sq i)).choose_spec.choose_spec.choose,
      fun C hC S => by
        show OptAt _ _ (XT Fn Nd L N G (sq (i + 1)).1 (sq (i + 1)).2.1 (sq (i + 1)).2.2) GW _ _ S
        rw [sq_succ]; exact (step i).2.2.2.2 C hC S⟩
    bi := fun i => ?_ }, fun {a} h => ?_, fun i {A B} h e => xcl3_lookup_congr (group_map_notin g) h e⟩
  · show XT Fn Nd L N G (sq (i + 1)).1 (sq (i + 1)).2.1 (sq (i + 1)).2.2 a
    rw [sq_succ]
    obtain ⟨-, l₁, l₂, l₃, -⟩ := step i
    exact xcl3_mono (fun h => td_mono l₃ h) (fun h => tw.le (by omega) h) (fun h => tw.le (by omega) h) (by omega) h
  · exact xcl_xcl3 (fun h => e0_td h) (fun h => tw.e0 _ h) (fun h => tw.e0 _ h) (tdh0_xcl no ⟨om_tdF fo.ftop h, h.1⟩)
  · obtain ⟨KC, gcC⟩ := fo.gc ((sq i).2.2 + 1) (by have := (inv i).2.1; omega)
    obtain ⟨KT, gcT⟩ := fo.gc (sq i).2.2 (inv i).2.1
    have hK := gcC.hK
    refine ⟨KC, fun {a b c m} ha hb hm run => ?_⟩
    have ty : ∀ {x}, XT Fn Nd L N G (sq i).1 (sq i).2.1 (sq i).2.2 x → TD Fn Nd L N ((sq i).2.2 + 1) x :=
      fun h => xcl3_td g id (inv i).2.2 (inv i).2.2 h
    obtain ⟨c', -, run'⟩ := gcC.inter (ty ha) (ty hb)
    rw [run' m hm] at run
    cases run
    have xc := xcl3_bare_inter g no mfx (fun h => e0_td h) (fun h => tw.e0 _ h) gcC (Em := G (sq i).1)
      td_term (tw.term _) (fun h => (tyBase gcT).shape ((inv i).2.2 h)) (inv i).1 ha hb (ty ha) (ty hb) hK run'
    show XT Fn Nd L N G (sq (i + 1)).1 (sq (i + 1)).2.1 (sq (i + 1)).2.2 c
    rw [sq_succ]
    obtain ⟨-, l₁, l₂, l₃, -⟩ := step i
    exact xcl3_mono (fun h => td_mono l₃ h) (fun h => tw.le (by omega) h) (fun h => tw.le (by omega) h) (by omega) xc
  · exact xcl_xcl3 (fun h => td_mono (show C₁ ≤ max (max C₁ cd) c₀ by omega) (qT h)) qG qG h

/-- The hashed nested types of every depth start a tower. -/
theorem tdh_towers : ∀ d, ∃ G, Tw Fn Nd L N exp G ∧ (∀ {a}, TDHF Fn Nd L N d a → G 0 a) ∧
    ∀ i {A B : List (Term × Term)}, G i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → G i (.map A)
  | 0 => by
    obtain ⟨G, tw⟩ := tdn_tower g no mfx cov fo
    obtain ⟨G', tw', h, cg⟩ := tower_step g no mfx cov fo tw (Q := E0 Nd L N) (C₁ := 0) (fun h => tw.e0 0 h)
      (fun h => e0_td h)
    exact ⟨G', tw', fun ha => h (tdh0_xcl no ha), cg⟩
  | d + 1 => by
    obtain ⟨G, tw, hd, -⟩ := tdh_towers d
    obtain ⟨G', tw', h, cg⟩ := tower_step g no mfx cov fo tw (Q := TDHF Fn Nd L N d) (C₁ := d) hd (fun h => h.1)
    exact ⟨G', tw', fun ha => h (tdh_xcl no ha), cg⟩

/-- Leveled operations above the hashed nested types of every depth. -/
theorem tdh_levels : ∀ d, TDHLevels Fn Nd L N exp d := by
  intro d M
  obtain ⟨G, tw, hd, -⟩ := tdh_towers g no mfx cov fo d
  obtain ⟨C₀, Kd, lev⟩ := tw.levels 0 M
  obtain ⟨cM, hcM⟩ := tw.dep (0 + M)
  refine ⟨max C₀ cM, Kd, fun i => G (0 + min i M), fun h => tw.le (by omega) h, fun _ => tw.term _,
    fun _ => tw.none _, fun {a} h => ?_, fun C hC => ⟨fun h => td_mono (by omega) (hcM (tw.le (by omega) h)),
      fun S => lev C (by omega) S⟩⟩
  show G (0 + min 0 M) a
  rw [Nat.zero_min]
  exact hd h

/-- Optimized unions, intersections and differences of the hashed nested types of every depth run at every seen set,
from some call depth, and give types of some depth holding the union, intersection or difference of their values. -/
theorem tdhF_opt_total : ∀ d, ∃ B Ke, d ≤ B ∧ c₀ ≤ B ∧ ∀ S,
    OptAt (TDHF Fn Nd L N d) (TDHF Fn Nd L N d) (TD Fn Nd L N B) GW (gdw (TD Fn Nd L N B) Nd exp) Ke S :=
  tdh_opt_total_of g no mfx cov fo (tdh_levels g no mfx cov fo)

end

end Elixir.STTDescrProofsTest.Nest
