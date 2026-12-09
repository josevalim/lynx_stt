module

public import Erlang.program
public import RecOptLits

@[expose] public section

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

section
variable {Nd : List Term} {Ty Ein R : Term → Prop} {exp : Term → Term} {K KR Ke : Nat}
  (gc : GClass FunTop Nd Ty exp K) (ef : OptBase Ty GW (gdw Ty Nd exp) Ke) (hKe : K + 3 ≤ Ke)
  (inty : ∀ {a}, Ein a → Ty a)
  (gcR : GClass FunTop Nd R exp KR) (efR : OptBase R GW (gdw R Nd exp) Ke) (hKeR : KR + 3 ≤ Ke)
  (inR : ∀ {a}, Ein a → R a)
include gc ef hKe inty gcR efR hKeR inR

/-- Optimized intersections of fields with boundedly many map literals. -/
theorem xfl_opt_interR (tin : Ein (.atom "term")) (nin : Ein (.map []))
    (oi : ∀ S, OptIAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) (oiR : ∀ S, OptIAt Ein Ein R GW (gdw R Nd exp) Ke S)
    {H : Nat} {name : String} {x y : Term}
    (fx : XFL Ein H name x) (fy : XFL Ein H name y) (S : List (Term × Term)) {m : Nat} (hm : Ke + 3 ≤ m) :
    ∃ w, Elixir.Module.Types.Descr.«opt_intersection/4» (D m) (.atom name) x y (.map S) = .ok w ∧
      (kept (.atom name, w) = Bool.true → FieldC FunTop (TField R) (LF R) (MFL R (3 * (H + H) + 3)) name w) ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (keptO name w) p = (dn name (some x) p && dn name (some y) p) := by
  obtain ⟨w, run, -, sem⟩ := xf_opt_inter2 gc ef hKe inty ef inty id tin nin oi oi (xfl_xf fx) (xfl_xf fy) S hm
  obtain ⟨w', run', k', -⟩ := xf_opt_inter2 gcR efR hKeR inR efR inR id tin nin oiR oiR (xfl_xf fx) (xfl_xf fy) S hm
  rw [run] at run'
  cases run'
  refine ⟨w, run, fun kw => fieldC_mfl (k' kw) fun e => ?_, sem⟩
  subst e
  obtain ⟨r, runr, lr⟩ := opt_map_inter_lits ef inty tin nin (m := m) (by omega) (fieldC_map fx).1 (fieldC_map fy).1 S
    (fun _ _ S' _ _ _ => oi S')
  have e : Elixir.Module.Types.Descr.«opt_intersection/4» (D m) (.atom "map") x y (.map S) =
      Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) := by
    simp [Elixir.Module.Types.Descr.«opt_intersection/4»]
  rw [e, runr] at run
  cases run
  exact lr _ _ (fieldC_map fx).2 (fieldC_map fy).2

/-- Optimized unions of fields with boundedly many map literals. -/
theorem xfl_opt_unionR (fu : FuseAt Ein Ty GW (gdw Ty Nd exp) Ke) (fuR : FuseAt Ein R GW (gdw R Nd exp) Ke)
    (ou : ∀ S, OptUAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) (ouR : ∀ S, OptUAt Ein Ein R GW (gdw R Nd exp) Ke S)
    {H : Nat} {name : String} {x y : Term}
    (fx : XFL Ein H name x) (fy : XFL Ein H name y) (S : List (Term × Term)) {m : Nat} (hm : Ke + 3 ≤ m) :
    ∃ u, Elixir.Module.Types.Descr.«opt_union/4» (D m) (.atom name) x y (.map S) = .ok u ∧
      FieldC FunTop (TField R) (LF R) (MFL R (H + H + 1)) name u ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (some u) p = (dn name (some x) p || dn name (some y) p) := by
  obtain ⟨w, run, -, sem⟩ := xf_opt_union2 gc ef hKe inty ef inty id fu ou (xfl_xf fx) (xfl_xf fy) S hm
  obtain ⟨w', run', k', -⟩ := xf_opt_union2 gcR efR hKeR inR efR inR id fuR ouR (xfl_xf fx) (xfl_xf fy) S hm
  rw [run] at run'
  cases run'
  refine ⟨w, run, fieldC_mfl k' fun e => ?_, sem⟩
  subst e
  obtain ⟨r, runr, -, kr, -⟩ := opt_map_union_lits ef inty (m := m) (by omega) (fieldC_map fx).1 (fieldC_map fy).1 S
    (fun _ _ S' _ _ _ => ou S')
  have e : Elixir.Module.Types.Descr.«opt_union/4» (D m) (.atom "map") x y (.map S) =
      Elixir.Module.Types.Descr.«opt_map_union/3» (D m) x y (.map S) := by
    simp [Elixir.Module.Types.Descr.«opt_union/4»]
  rw [e, runr] at run
  cases run
  exact kr.lits (fieldC_map fx).2 (fieldC_map fy).2

omit gcR hKeR in
/-- Optimized differences of fields with boundedly many map literals, given the leveled operations of the map
literals' elements. -/
theorem xfl_opt_diffR {F : Nat → Term → Prop} (incF : ∀ {i a}, F i a → Ty a)
    (monoF : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
    (inF : ∀ {a}, Ein a → F 0 a) {H : Nat}
    (oa : ∀ S, OptAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) (oaR : ∀ S, OptAt Ein Ein R GW (gdw R Nd exp) Ke S)
    (ops : ∀ S, LevelOpsC F GW (gdw Ty Nd exp) Ke (mapClimb H H) S) {name : String} {x y : Term}
    (fx : XFL Ein H name x) (fy : XFL Ein H name y) (S : List (Term × Term)) {m : Nat} (hm : Ke + 3 ≤ m) :
    ∃ w, Elixir.Module.Types.Descr.«opt_difference/4» (D m) (.atom name) x y (.map S) = .ok w ∧
      (kept (.atom name, w) = Bool.true →
        FieldC FunTop (TField R) (LF R) (MFL (F (mapClimb H H)) (mapLitsB H H)) name w) ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (keptO name w) p = (dn name (some x) p && !dn name (some y) p) := by
  obtain ⟨w, run, k, sem⟩ := xfl_opt_diff gc ef hKe inty incF monoF fT fN inF oa ops fx fy S hm
  refine ⟨w, run, fun kw => ?_, sem⟩
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show Ke + 2 + 1 ≤ m by omega)
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fieldC_basic (k kw).1 (by decide) (by decide) (by decide)
  · exact fieldC_basic (k kw).1 (by decide) (by decide) (by decide)
  · exact fieldC_basic (k kw).1 (by decide) (by decide) (by decide)
  · obtain ⟨w', run', fw', -⟩ := nl_opt_diff (tl := fun _ => True) efR inR (P := LLit Ein) id (m := n + 1) (by omega)
      (fieldC_list fx) (fieldC_list fy) S (fun _ _ S' _ _ _ => oaR S')
    rw [run] at run'
    cases run'
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw'⟩)))
  · have up : ∀ {z}, TField Ein z → TField R z := fun h => OField.mono (fun _ h => TLit.mono (fun _ h => inR h) h) h
    obtain ⟨w', run', fw', -⟩ := opt_tuple_diff_val efR (show Ke ≤ n by omega) (up (fieldC_tuple fx))
      (up (fieldC_tuple fy))
    have e : Elixir.Module.Types.Descr.«opt_difference/4» (D (n + 1)) (.atom "tuple") x y (.map S) =
        Elixir.Module.Types.Descr.«opt_tuple_difference/2» (D (n + 1)) x y := by
      simp [Elixir.Module.Types.Descr.«opt_difference/4»]
    rw [e, run'] at run
    cases run
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw'⟩))))
  · have mx' := fieldC_map fx
    have my' := fieldC_map fy
    have up : ∀ {z}, MField Ein z → MField (F 0) z := fun h => OField.mono (fun _ h => MLit.mono (fun _ h => inF h) h) h
    obtain ⟨w', run', lw, k', -⟩ := opt_map_diff_climb H H ef incF monoF fT fN (show Ke ≤ n by omega) (up mx'.1)
      (up my'.1) mx'.2 my'.2 S (fun _ _ S' _ _ _ => ops S')
    have e : Elixir.Module.Types.Descr.«opt_difference/4» (D (n + 1)) (.atom "map") x y (.map S) =
        Elixir.Module.Types.Descr.«opt_map_difference/3» (D (n + 1)) x y (.map S) := by
      simp [Elixir.Module.Types.Descr.«opt_difference/4»]
    rw [e, run'] at run
    cases run
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, (k' kw).1, lw⟩))))

end

/-- Fields whose literals hold elements of a class, with at most `H` map literals, are fields over any larger classes
with any larger bound. -/
theorem xfl_mono {Ein R Rm : Term → Prop} (inR : ∀ {a}, Ein a → R a) (inm : ∀ {a}, Ein a → Rm a) {H H' : Nat}
    (le : H ≤ H') {name : String} {x : Term} (h : XFL Ein H name x) : FieldC FunTop (TField R) (LF R) (MFL Rm H') name x :=
  h.monoF id (OField.mono fun _ h => TLit.mono (fun _ h => inR h) h)
    (fun h => h.mono fun _ h => LLit.mono (fun _ h => inR h) h)
    (fun h => ⟨OField.mono (fun _ h => MLit.mono (fun _ h => inm h) h) h.1, h.2.mono le⟩)

/-- Results of the optimized operations of `a` and `b`: one of them, the top or empty type, or maps whose tuple and list
literals hold elements of `R`, whose map literals hold elements of `Rm`, and whose map fields have at most `H`
literals. -/
def ResL (R Rm : Term → Prop) (H : Nat) (a b c : Term) : Prop :=
  c = a ∨ c = b ∨ c = .atom "term" ∨ c = .map [] ∨ ∃ U, c = .map U ∧ DescrC FunTop (TField R) (LF R) (MFL Rm H) U

section
variable {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X)
  {Ein : Term → Prop} (e0in : ∀ {a}, E0 Nd L N a → Ein a)
  {Ty R : Term → Prop} {K KR Ke : Nat} (gc : GClass FunTop Nd Ty exp K) (ef : OptBase Ty GW (gdw Ty Nd exp) Ke)
  (hKe : K + 3 ≤ Ke) (inty : ∀ {a}, Ein a → Ty a)
  (gcR : GClass FunTop Nd R exp KR) (efR : OptBase R GW (gdw R Nd exp) Ke) (hKeR : KR + 3 ≤ Ke)
  (inR : ∀ {a}, Ein a → R a)
include g no mfx e0in gc ef hKe inty gcR efR hKeR inR

/-- Optimized intersections of types whose literals hold elements of `Ein` and whose map fields have at most `H`
literals. -/
theorem xcl_opt_interR (tin : Ein (.atom "term")) (nin : Ein (.map []))
    (oi : ∀ S, OptIAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) (oiR : ∀ S, OptIAt Ein Ein R GW (gdw R Nd exp) Ke S)
    {H : Nat} (hH : L.length + 1 ≤ H) {a b : Term} (ha : XCL Nd Ein H a) (hb : XCL Nd Ein H b) (tya : Ty a)
    (tyb : Ty b) (S : List (Term × Term)) {m : Nat} (hm : Ke + 5 ≤ m) :
    ∃ c, ResL R R (3 * (H + H) + 3) a b c ∧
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
  obtain ⟨A, uA, sA, eA⟩ := xcl_unfT g no mfx e0in gc hH ha tya
  obtain ⟨B, uB, sB, eB⟩ := xcl_unfT g no mfx e0in gc hH hb tyb
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show Ke + 4 + 1 ≤ m by omega)
  obtain ⟨I, run, look, keysI⟩ := opt_inter_lookup n A B (.map S) sA.static sB.static (fun q x y hx hy => by
    obtain ⟨name, -, rfl⟩ := sA.keys q (by simp [hx])
    obtain ⟨u, run, -⟩ := xfl_opt_interR gc ef hKe inty gcR efR hKeR inR tin nin oi oiR (sA.fields name x hx)
      (sB.fields name y hy) S (m := n) (by omega)
    exact ⟨u, run⟩)
  obtain ⟨kI, fI, semI⟩ := inter_gen2 (Fc := FieldC FunTop (TField R) (LF R) (MFL R (3 * (H + H) + 3))) (R := B)
    sA.keys (fun q x y => Elixir.Module.Types.Descr.«opt_intersection/4» (D n) q x y (.map S))
    (fun name => ⟨(look name).1, (look name).2.1, fun x y w hx hy r => by rw [(look name).2.2 x y w hx hy r]; rfl⟩)
    keysI
    (fun name x y hx hy => xfl_opt_interR gc ef hKe inty gcR efR hKeR inR tin nin oi oiR (sA.fields name x hx)
      (sB.fields name y hy) S (m := n) (by omega))
  refine ⟨.map I, Or.inr (Or.inr (Or.inr (Or.inr ⟨I, rfl, ⟨kI, fI⟩⟩))), ?_, fun w => ?_⟩
  · rw [unf_opt_inter _ (uA _ (by omega)) (uB _ (by omega)) ta tb]; exact run
  · rw [eA, eB, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc, semI _ _ (gptW _ _ _ w).2.2, Bool.and_eq_true]

/-- Optimized unions of types whose literals hold elements of `Ein` and whose map fields have at most `H` literals. -/
theorem xcl_opt_unionR (fu : FuseAt Ein Ty GW (gdw Ty Nd exp) Ke) (fuR : FuseAt Ein R GW (gdw R Nd exp) Ke)
    (ou : ∀ S, OptUAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) (ouR : ∀ S, OptUAt Ein Ein R GW (gdw R Nd exp) Ke S)
    {H : Nat} (hH : L.length + 1 ≤ H) {a b : Term} (ha : XCL Nd Ein H a) (hb : XCL Nd Ein H b) (tya : Ty a)
    (tyb : Ty b) (S : List (Term × Term)) {m : Nat} (hm : Ke + 5 ≤ m) :
    ∃ c, ResL R R (H + H + 1) a b c ∧ Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map S) = .ok c ∧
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
  · have e := xc_ne_none no ha.1 ta na
    subst e
    exact ⟨b, Or.inr (Or.inl rfl), opt_union_none_l _ ta tb na,
      fun w => ⟨Or.inr, fun h => h.elim (fun h' => absurd h' (gdw_none gc w)) id⟩⟩
  by_cases nb : Term.compare (Term.fuel b (.map [])) b (.map []) = .eq
  · have e := xc_ne_none no hb.1 tb nb
    subst e
    exact ⟨a, Or.inl rfl, opt_union_none_r _ ta tb na nb,
      fun w => ⟨Or.inl, fun h => h.elim id (fun h' => absurd h' (gdw_none gc w))⟩⟩
  obtain ⟨A, uA, sA, eA⟩ := xcl_unfT g no mfx e0in gc hH ha tya
  obtain ⟨B, uB, sB, eB⟩ := xcl_unfT g no mfx e0in gc hH hb tyb
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show Ke + 4 + 1 ≤ m by omega)
  obtain ⟨U, run, look, keysU⟩ := opt_merge_lookup n A B (.map S) (fun q x y hx hy => by
    obtain ⟨name, -, rfl⟩ := sA.keys q (by simp [hx])
    obtain ⟨u, run, -⟩ := xfl_opt_unionR gc ef hKe inty gcR efR hKeR inR fu fuR ou ouR (sA.fields name x hx)
      (sB.fields name y hy) S (m := n) (by omega)
    exact ⟨u, run⟩)
  obtain ⟨kU, fU, semU⟩ := union_gen2 (Fc := FieldC FunTop (TField R) (LF R) (MFL R (H + H + 1))) sA.keys
    (fun name x hx => xfl_mono inR inR (by omega) (sA.fields name x hx)) sB.keys
    (fun name x hx => xfl_mono inR inR (by omega) (sB.fields name x hx))
    (fun q x y => Elixir.Module.Types.Descr.«opt_union/4» (D n) q x y (.map S)) look keysU
    (fun name x y hx hy => xfl_opt_unionR gc ef hKe inty gcR efR hKeR inR fu fuR ou ouR (sA.fields name x hx)
      (sB.fields name y hy) S (m := n) (by omega))
  refine ⟨.map U, Or.inr (Or.inr (Or.inr (Or.inr ⟨U, rfl, ⟨kU, fU⟩⟩))), ?_, fun w => ?_⟩
  · rw [unf_opt_union _ (uA _ (by omega)) (uB _ (by omega)) ta tb na nb sA.static sB.static]; exact run
  · rw [eA, eB, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc, semU _ _ (gptW _ _ _ w).2.2, Bool.or_eq_true]

omit gcR hKeR in
/-- Optimized differences of types whose literals hold elements of `Ein` and whose map fields have at most `H`
literals, given the leveled operations of their map literals' elements. -/
theorem xcl_opt_diffR {F : Nat → Term → Prop} (incF : ∀ {i a}, F i a → Ty a)
    (monoF : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
    (inF : ∀ {a}, Ein a → F 0 a) {H : Nat} (hH : L.length + 1 ≤ H)
    (oa : ∀ S, OptAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S) (oaR : ∀ S, OptAt Ein Ein R GW (gdw R Nd exp) Ke S)
    (ops : ∀ S, LevelOpsC F GW (gdw Ty Nd exp) Ke (mapClimb H H) S) {a b : Term}
    (ha : XCL Nd Ein H a) (hb : XCL Nd Ein H b) (tya : Ty a) (tyb : Ty b)
    (S : List (Term × Term)) {m : Nat} (hm : Ke + 5 ≤ m) :
    ∃ c, ResL R (F (mapClimb H H)) (mapLitsB H H + H) a b c ∧
      Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∧ ¬gdw Ty Nd exp b w := by
  have hK := gc.hK
  have tt := fun (w : GW) => gden_term (E := Ty) (exp := exp) (term_notin gc) w.1
  have inFc : ∀ {a}, Ein a → F (mapClimb H H) a := fun h => okL_le monoF (Nat.zero_le _) (inF h)
  by_cases tb : b = .atom "term"
  · subst tb
    exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), opt_diff_term_r _ _ _,
      fun w => ⟨fun h => absurd h (gdw_none gc w), fun h => absurd (tt w) h.2⟩⟩
  by_cases nb : Term.compare (Term.fuel b (.map [])) b (.map []) = .eq
  · have e := xc_ne_none no hb.1 tb nb
    subst e
    exact ⟨a, Or.inl rfl, opt_diff_none_r _ tb nb, fun w => ⟨fun h => ⟨h, gdw_none gc w⟩, fun h => h.1⟩⟩
  obtain ⟨A, uA, sA, eA⟩ := xcl_unfT g no mfx e0in gc hH ha tya
  obtain ⟨B, uB, sB, eB⟩ := xcl_unfT g no mfx e0in gc hH hb tyb
  by_cases nB : B = []
  · subst nB
    have nb' : ∀ w, ¬gdw Ty Nd exp b w := fun w h => gdw_none gc w ((eB w).mp h)
    rw [unf_opt_diff_nil _ (uA m (by omega)) (uB m (by omega)) tb nb sA.static]
    by_cases ta : a = .atom "term"
    · subst ta
      exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by simp, fun w => ⟨fun h => ⟨h, nb' w⟩, fun h => h.1⟩⟩
    · exact ⟨.map A, Or.inr (Or.inr (Or.inr (Or.inr ⟨A, rfl, ⟨sA.keys, fun name x hx =>
          xfl_mono inR inFc (by omega) (sA.fields name x hx)⟩⟩))), by simp [ta],
        fun w => ⟨fun h => ⟨(eA w).mpr h, nb' w⟩, fun h => (eA w).mp h.1⟩⟩
  obtain ⟨n', rfl⟩ : ∃ n', m = n' + 2 := ⟨m - 2, by omega⟩
  obtain ⟨O, fold, kO, fO, semO⟩ := diff_gen2
    (Fc := FieldC FunTop (TField R) (LF R) (MFL (F (mapClimb H H)) (mapLitsB H H + H))) sA.keys
    (fun name x hx => xfl_mono inR inFc (by omega) (sA.fields name x hx)) n' (optDFn (.map S))
    (fun q x y => Elixir.Module.Types.Descr.«opt_difference/4» (D n') q x y (.map S)) sB.keys
    (fun q x y => by
      rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_difference/3-anonymous-0-/3».pure]
      simp only [Elixir.Module.Types.Descr.«-opt_difference/3-anonymous-0-/4»])
    (fun name x y hx hy => by
      obtain ⟨w, run, k, sem⟩ := xfl_opt_diffR gc ef hKe inty efR inR incF monoF fT fN inF oa oaR ops
        (sA.fields name x hx) (sB.fields name y hy) S (m := n') (by omega)
      exact ⟨w, run, fun kw => (k kw).monoF id id id (fun h => ⟨h.1, h.2.mono (by omega)⟩), sem⟩)
  refine ⟨.map O, Or.inr (Or.inr (Or.inr (Or.inr ⟨O, rfl, ⟨kO, fO⟩⟩))), ?_, fun w => ?_⟩
  · rw [unf_opt_diff _ (uA _ (by omega)) (uB _ (by omega)) tb nb nB sA.static sB.static]
    simp [Erlang.maps.«fold/3»]
    simpa using fold
  · rw [eA, eB, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc, semO _ _ (gptW _ _ _ w).2.2]
    simp [Bool.and_eq_true]

end

/-! The map-literal stratification, first level: types whose literals hold nested types whose map literals only hold the
top and empty types, with boundedly many map literals. Their optimized operations land in such types again (with
more depth and a larger bound), so they make leveled families above the hashed types of depth zero. -/

theorem xcl_mono {Nd : List Term} {T T' : Term → Prop} (sub : ∀ {a}, T a → T' a) {H H' : Nat} (le : H ≤ H') {a : Term}
    (h : XCL Nd T H a) : XCL Nd T' H' a :=
  ⟨XC.mono sub h.1, fun M e z hz => (h.2 M e z hz).mono le⟩

theorem xcl_term {Nd : List Term} {T : Term → Prop} {H : Nat} : XCL Nd T H (.atom "term") :=
  ⟨Or.inl rfl, fun M e => by cases e⟩

theorem xcl_none {Nd : List Term} {T : Term → Prop} {H : Nat} : XCL Nd T H (.map []) :=
  ⟨Or.inr (Or.inr ⟨[], rfl, ⟨fun q h => by simp [mapLookup] at h, fun _ _ h => by simp [mapLookup] at h⟩⟩),
    fun M e z hz => by simp only [Term.map.injEq] at e; subst e; simp [mapLookup] at hz⟩

/-- Results of the optimized operations of two types of a class are types of the class, when the classes of their
literals and their bound are inside the class's. -/
theorem resL_xcl {Nd : List Term} {T R Rm : Term → Prop} {H H' : Nat} (inR : ∀ {a}, R a → T a)
    (inm : ∀ {a}, Rm a → T a) (le : H ≤ H') {a b c : Term} (ha : XCL Nd T H' a) (hb : XCL Nd T H' b)
    (hc : ResL R Rm H a b c) : XCL Nd T H' c := by
  rcases hc with rfl | rfl | rfl | rfl | ⟨U, rfl, sU⟩
  · exact ha
  · exact hb
  · exact xcl_term
  · exact xcl_none
  · refine ⟨Or.inr (Or.inr ⟨U, rfl, ⟨sU.keys, fun name x hx => (sU.fields name x hx).monoF id
      (OField.mono fun _ h => TLit.mono (fun _ h => inR h) h) (fun h => h.mono fun _ h => LLit.mono (fun _ h => inR h) h)
      (fun h => OField.mono (fun _ h => MLit.mono (fun _ h => inm h) h) h.1)⟩⟩), fun M e z hz => ?_⟩
    simp only [Term.map.injEq] at e; subst e
    exact (fieldC_map (sU.fields _ z hz)).2.mono le

section
variable {Ty₁ Ty₂ A E : Term → Prop} {Nd : List Term} {exp : Term → Term} {K₁ K₂ Ke : Nat}
  {S : List (Term × Term)} (gc₁ : GClass FunTop Nd Ty₁ exp K₁) (gc₂ : GClass FunTop Nd Ty₂ exp K₂)
  (sub : ∀ {x}, Ty₁ x → Ty₂ x) (hA : ∀ {a}, A a → Ty₁ a) (hE : ∀ {a}, E a → Ty₁ a)
include gc₁ gc₂ sub hA hE

theorem optDAt_den (oa : OptDAt A A E GW (gdw Ty₁ Nd exp) Ke S) : OptDAt A A E GW (gdw Ty₂ Nd exp) Ke S where
  opt_diff := fun {a b m} pa pb hm => by
    have tr := fun {x} (hx : Ty₁ x) w => gdw_transfer gc₁ gc₂ sub hx w
    obtain ⟨c, hc, run, sem⟩ := oa.opt_diff pa pb hm
    exact ⟨c, hc, run, fun w => by rw [← tr (hE hc), sem, tr (hA pa), tr (hA pb)]⟩

theorem optIAt_den (oa : OptIAt A A E GW (gdw Ty₁ Nd exp) Ke S) : OptIAt A A E GW (gdw Ty₂ Nd exp) Ke S where
  opt_inter := fun {a b m} pa pb hm => by
    have tr := fun {x} (hx : Ty₁ x) w => gdw_transfer gc₁ gc₂ sub hx w
    obtain ⟨c, hc, run, sem⟩ := oa.opt_inter pa pb hm
    exact ⟨c, hc, run, fun w => by rw [← tr (hE hc), sem, tr (hA pa), tr (hA pb)]⟩

theorem optUAt_den (oa : OptUAt A A E GW (gdw Ty₁ Nd exp) Ke S) : OptUAt A A E GW (gdw Ty₂ Nd exp) Ke S where
  opt_union := fun {a b m} pa pb hm => by
    have tr := fun {x} (hx : Ty₁ x) w => gdw_transfer gc₁ gc₂ sub hx w
    obtain ⟨c, hc, run, sem⟩ := oa.opt_union pa pb hm
    exact ⟨c, hc, run, fun w => by rw [← tr (hE hc), sem, tr (hA pa), tr (hA pb)]⟩

end

section
variable {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X) (cov : GroupCovers Nd)

include g in
/-- Types whose literals hold nested types of depth `n` are nested types of depth `n + 1`. -/
theorem xcl_td {n H : Nat} {a : Term} (h : XCL Nd (TDN Nd L N n) H a) : TD FunTop Nd L N (n + 1) a := by
  rcases h.1 with rfl | mn | ⟨M, rfl, sM⟩
  · exact tdn_td (n := n + 1) tdn_term
  · exact tdn_td (n := n + 1) (om_tdn ⟨(g.nodes _ mn).2.2.1, Or.inr (Or.inl mn)⟩)
  · exact Or.inr ⟨M, rfl, descrX_mono (fun h => tdn_td h) sM⟩

include g no mfx cov

/-- The leveled operations of the nested types whose map literals only hold the top and empty types, from any depth: a
family of such classes, from the given depth up, whose optimized operations climb one class, for any number of levels,
with their values in any class of types deep enough. -/
theorem tdn_levelsFrom (n M : Nat) : ∃ C₀ Kl, ∃ F : Nat → Term → Prop, ∃ G : Nat → Nat,
    (∀ {i a}, F i a → F (i + 1) a) ∧ (∀ i, F i (.atom "term")) ∧ (∀ i, F i (.map [])) ∧
    (∀ {a}, TDN Nd L N n a → F 0 a) ∧ (∀ {i a}, F i a → TDN Nd L N (G i) a) ∧
    ∀ C, C₀ ≤ C → (∀ {i a}, F i a → TD FunTop Nd L N C a) ∧
      ∀ S, LevelOpsC F GW (gdw (TD FunTop Nd L N C) Nd exp) Kl M S := by
  have h := tdn_opt_total g no mfx cov
  let Bf : Nat → Nat := fun d => (h d).choose
  let Kf : Nat → Nat := fun d => (h d).choose_spec.choose
  have hle : ∀ d, d ≤ Bf d := fun d => (h d).choose_spec.choose_spec.1
  have hops : ∀ d S, OptAt (TDN Nd L N d) (TDN Nd L N d) (TDN Nd L N (Bf d)) GW (gdw (TDN Nd L N (Bf d)) Nd exp)
      (Kf d) S := fun d => (h d).choose_spec.choose_spec.2
  let lv : Nat → Nat := fun i => Nat.rec n (fun _ b => Bf b) i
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
  refine ⟨lv M, km M, fun i => TDN Nd L N (lv (min i M)), fun i => lv (min i M),
    fun {i a} h => tdn_mono (lv_mono (by omega)) h, fun _ => tdn_term, fun _ => e0_tdn e0_none,
    fun {a} h => by show TDN Nd L N (lv (min 0 M)) a; rw [Nat.zero_min]; exact h, fun h => h,
    fun C hC => ⟨fun h => ?_, fun S i hi => ?_⟩⟩
  · exact td_mono (Nat.le_trans (lv_mono (Nat.min_le_right _ _)) hC) (tdn_td h)
  · have e₁ : min i M = i := Nat.min_eq_left (by omega)
    have e₂ : min (i + 1) M = i + 1 := Nat.min_eq_left (by omega)
    show OptDAt (TDN Nd L N (lv (min i M))) (TDN Nd L N (lv (min i M))) (TDN Nd L N (lv (min (i + 1) M))) GW _ _ S ∧
      OptIAt (TDN Nd L N (lv (min i M))) (TDN Nd L N (lv (min i M))) (TDN Nd L N (lv (min (i + 1) M))) GW _ _ S ∧
      OptUAt (TDN Nd L N (lv (min i M))) (TDN Nd L N (lv (min i M))) (TDN Nd L N (lv (min (i + 1) M))) GW _ _ S
    rw [e₁, e₂, lv_succ]
    obtain ⟨K₁, gc₁⟩ := tdn_gclass g no mfx (Bf (lv i))
    obtain ⟨K₂, gc₂, -⟩ := gclass_depth g no C
    have sub : ∀ {x}, TDN Nd L N (Bf (lv i)) x → TD FunTop Nd L N C x := fun h =>
      td_mono (Nat.le_trans (by rw [← lv_succ]; exact lv_mono (show i + 1 ≤ M by omega)) hC) (tdn_td h)
    have oa := (optAt_den gc₁ gc₂ sub (fun h => tdn_mono (hle _) h) id (hops (lv i) S)).restrict id id id
      (km_le hi)
    exact ⟨oa.toD, oa.toI, oa.toU⟩

/-- One level of the first map-literal stratum: the optimized operations of types whose literals hold nested types of
depth `n` whose map literals only hold the top and empty types, with at most `H` map literals, give such types of some
depth `n'` with at most `H'` map literals, with their values in any class of types deep enough. -/
theorem xcl_step (n H : Nat) (hH : L.length + 1 ≤ H) : ∃ n' H' C₀ Ke, n ≤ n' ∧ H ≤ H' ∧ ∀ C, C₀ ≤ C → ∀ S,
    OptDAt (XCL Nd (TDN Nd L N n) H) (XCL Nd (TDN Nd L N n) H) (XCL Nd (TDN Nd L N n') H') GW
      (gdw (TD FunTop Nd L N C) Nd exp) Ke S ∧
    OptIAt (XCL Nd (TDN Nd L N n) H) (XCL Nd (TDN Nd L N n) H) (XCL Nd (TDN Nd L N n') H') GW
      (gdw (TD FunTop Nd L N C) Nd exp) Ke S ∧
    OptUAt (XCL Nd (TDN Nd L N n) H) (XCL Nd (TDN Nd L N n) H) (XCL Nd (TDN Nd L N n') H') GW
      (gdw (TD FunTop Nd L N C) Nd exp) Ke S := by
  obtain ⟨B, Kb, hB, ob⟩ := tdn_opt_total g no mfx cov n
  obtain ⟨Kf, fuN⟩ := tdn_fuseAt g no mfx cov n B hB
  obtain ⟨C₁, Kl, F, G, monoF, fT, fN, inF, inG, lev⟩ := tdn_levelsFrom g no mfx cov n (mapClimb H H)
  obtain ⟨n', hn₁, hn₂⟩ : ∃ n', B + 1 ≤ n' ∧ G (mapClimb H H) ≤ n' := ⟨_, Nat.le_max_left _ _, Nat.le_max_right _ _⟩
  obtain ⟨C', hC₁, hC₂, hC₃⟩ : ∃ C', C₁ ≤ C' ∧ n' + 1 ≤ C' ∧ n ≤ C' := ⟨C₁ + n' + 1 + n, by omega, by omega, by omega⟩
  obtain ⟨Kt, fuT⟩ := td_fuseAt g no cov n C' hC₃
  obtain ⟨K, gc, -⟩ := gclass_depth g no (C' + 1)
  obtain ⟨KB, gcB⟩ := tdn_gclass g no mfx B
  obtain ⟨KR, gcR⟩ := tdn_gclass g no mfx (B + 1)
  obtain ⟨incF, ops⟩ := lev (C' + 1) (by omega)
  obtain ⟨Ke, k₁, k₂, k₃, k₄, k₅, k₆⟩ : ∃ Ke, Kb ≤ Ke ∧ Kf ≤ Ke ∧ Kt ≤ Ke ∧ Kl ≤ Ke ∧ K + 15 ≤ Ke ∧ KR + 15 ≤ Ke :=
    ⟨Kb + Kf + Kt + Kl + K + KR + 15, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have ef : OptBase (TD FunTop Nd L N (C' + 1)) GW (gdw (TD FunTop Nd L N (C' + 1)) Nd exp) Ke :=
    (class_optBase gc (td_tyT g no (C' + 1)) cov).mono k₅
  have efR : OptBase (TDN Nd L N (B + 1)) GW (gdw (TDN Nd L N (B + 1)) Nd exp) Ke :=
    (class_optBase gcR (tdn_tyT g no (B + 1)) cov).mono k₆
  have inty : ∀ {a}, TDN Nd L N n a → TD FunTop Nd L N (C' + 1) a := fun h => td_mono (by omega) (tdn_td h)
  have inR : ∀ {a}, TDN Nd L N n a → TDN Nd L N (B + 1) a := fun h => tdn_mono (by omega) h
  have subB : ∀ {x}, TDN Nd L N B x → TD FunTop Nd L N (C' + 1) x := fun h => td_mono (by omega) (tdn_td h)
  have oa : ∀ S, OptAt (TDN Nd L N n) (TDN Nd L N n) (TD FunTop Nd L N (C' + 1)) GW
      (gdw (TD FunTop Nd L N (C' + 1)) Nd exp) Ke S := fun S =>
    (optAt_lift gcB gc subB (fun h => tdn_mono hB h) (ob S)).restrict id id id k₁
  have oaR : ∀ S, OptAt (TDN Nd L N n) (TDN Nd L N n) (TDN Nd L N (B + 1)) GW
      (gdw (TDN Nd L N (B + 1)) Nd exp) Ke S := fun S =>
    (optAt_lift gcB gcR (fun h => tdn_succ h) (fun h => tdn_mono hB h) (ob S)).restrict id id id k₁
  have fu : FuseAt (TDN Nd L N n) (TD FunTop Nd L N (C' + 1)) GW (gdw (TD FunTop Nd L N (C' + 1)) Nd exp) Ke :=
    fuT.restrict (fun h => tdn_td h) k₃
  have fuR : FuseAt (TDN Nd L N n) (TDN Nd L N (B + 1)) GW (gdw (TDN Nd L N (B + 1)) Nd exp) Ke :=
    fuN.restrict id k₂
  have ops' := fun S => (ops S).fuel k₄
  have hK := gc.hK
  have hKR := gcR.hK
  have hX : ∀ {k Hk a}, k + 1 ≤ C' + 1 → XCL Nd (TDN Nd L N k) Hk a → TD FunTop Nd L N (C' + 1) a :=
    fun le h => td_mono le (xcl_td g h)
  have up : ∀ {a}, XCL Nd (TDN Nd L N n) H a → XCL Nd (TDN Nd L N n') (3 * (H + H) + 3 + (mapLitsB H H + H)) a :=
    fun h => xcl_mono (fun h => tdn_mono (by omega) h) (by omega) h
  have inRn : ∀ {a}, TDN Nd L N (B + 1) a → TDN Nd L N n' a := fun h => tdn_mono hn₁ h
  refine ⟨n', 3 * (H + H) + 3 + (mapLitsB H H + H), C' + 1, Ke + 5, by omega, by omega, fun C hC S =>
    ⟨⟨fun {a b m} pa pb hm => ?_⟩, ⟨fun {a b m} pa pb hm => ?_⟩, ⟨fun {a b m} pa pb hm => ?_⟩⟩⟩
  all_goals obtain ⟨K₂, gc₂, -⟩ := gclass_depth g no C
  all_goals have tr := fun {x} (hx : TD FunTop Nd L N (C' + 1) x) w => gdw_transfer gc gc₂ (fun h => td_mono hC h) hx w
  · obtain ⟨c, hc, run, sem⟩ := xcl_opt_diffR g no mfx (Ein := TDN Nd L N n) (fun h => e0_tdn h) gc ef (by omega) inty
      efR inR incF monoF fT fN inF hH oa oaR ops' pa pb (hX (by omega) pa) (hX (by omega) pb) S (by omega)
    have xc := resL_xcl inRn (fun h => tdn_mono hn₂ (inG h)) (by omega) (up pa) (up pb) hc
    exact ⟨c, xc, run, fun w => by
      rw [← tr (hX (by omega) xc), sem, tr (hX (by omega) pa), tr (hX (by omega) pb)]⟩
  · obtain ⟨c, hc, run, sem⟩ := xcl_opt_interR g no mfx (Ein := TDN Nd L N n) (fun h => e0_tdn h) gc ef (by omega) inty
      gcR efR (by omega) inR tdn_term (e0_tdn e0_none) (fun S => (oa S).toI) (fun S => (oaR S).toI) hH pa pb
      (hX (by omega) pa) (hX (by omega) pb) S (by omega)
    have xc := resL_xcl inRn inRn (by omega) (up pa) (up pb) hc
    exact ⟨c, xc, run, fun w => by
      rw [← tr (hX (by omega) xc), sem, tr (hX (by omega) pa), tr (hX (by omega) pb)]⟩
  · obtain ⟨c, hc, run, sem⟩ := xcl_opt_unionR g no mfx (Ein := TDN Nd L N n) (fun h => e0_tdn h) gc ef (by omega) inty
      gcR efR (by omega) inR fu fuR (fun S => (oa S).toU) (fun S => (oaR S).toU) hH pa pb
      (hX (by omega) pa) (hX (by omega) pb) S (by omega)
    have xc := resL_xcl inRn inRn (by omega) (up pa) (up pb) hc
    exact ⟨c, xc, run, fun w => by
      rw [← tr (hX (by omega) xc), sem, tr (hX (by omega) pa), tr (hX (by omega) pb)]⟩

end

section
variable {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X) (cov : GroupCovers Nd)
include g no mfx cov

/-- Leveled operations above the hashed nested types of depth zero: the classes of types whose literals hold nested
types whose map literals only hold the top and empty types, with boundedly many map literals, by level. -/
theorem tdh_levels0 : TDHLevels Nd L N exp 0 := by
  intro M
  have hs : ∀ p : Nat × Nat, ∃ q : Nat × Nat, ∃ C₀ Ke : Nat, L.length + 1 ≤ p.2 → p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧
      ∀ C, C₀ ≤ C → ∀ S,
        OptDAt (XCL Nd (TDN Nd L N p.1) p.2) (XCL Nd (TDN Nd L N p.1) p.2) (XCL Nd (TDN Nd L N q.1) q.2) GW
          (gdw (TD FunTop Nd L N C) Nd exp) Ke S ∧
        OptIAt (XCL Nd (TDN Nd L N p.1) p.2) (XCL Nd (TDN Nd L N p.1) p.2) (XCL Nd (TDN Nd L N q.1) q.2) GW
          (gdw (TD FunTop Nd L N C) Nd exp) Ke S ∧
        OptUAt (XCL Nd (TDN Nd L N p.1) p.2) (XCL Nd (TDN Nd L N p.1) p.2) (XCL Nd (TDN Nd L N q.1) q.2) GW
          (gdw (TD FunTop Nd L N C) Nd exp) Ke S := by
    intro p
    by_cases hH : L.length + 1 ≤ p.2
    · obtain ⟨n', H', C₀, Ke, h₁, h₂, h⟩ := xcl_step g no mfx cov p.1 p.2 hH
      exact ⟨(n', H'), C₀, Ke, fun _ => ⟨h₁, h₂, h⟩⟩
    · exact ⟨p, 0, 0, fun h => absurd h hH⟩
  let nx : Nat × Nat → Nat × Nat := fun p => (hs p).choose
  let c0 : Nat × Nat → Nat := fun p => (hs p).choose_spec.choose
  let k0 : Nat × Nat → Nat := fun p => (hs p).choose_spec.choose_spec.choose
  have hspec := fun p => (hs p).choose_spec.choose_spec.choose_spec
  let sq : Nat → Nat × Nat := fun i => Nat.rec (0, L.length + 1) (fun _ p => nx p) i
  have sq_succ : ∀ i, sq (i + 1) = nx (sq i) := fun _ => rfl
  have inv : ∀ i, L.length + 1 ≤ (sq i).2 := by
    intro i
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => rw [sq_succ]; exact Nat.le_trans ih (hspec _ ih).2.1
  have step : ∀ i, (sq i).1 ≤ (sq (i + 1)).1 ∧ (sq i).2 ≤ (sq (i + 1)).2 := fun i => by
    rw [sq_succ]; exact ⟨(hspec _ (inv i)).1, (hspec _ (inv i)).2.1⟩
  have sq_mono : ∀ {i j}, i ≤ j → (sq i).1 ≤ (sq j).1 ∧ (sq i).2 ≤ (sq j).2 := fun {i j} le => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    induction k with
    | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | succ k ih =>
      have := ih (by omega)
      have := step (i + k)
      rw [← Nat.add_assoc]
      exact ⟨by omega, by omega⟩
  let cm : Nat → Nat := fun i => Nat.rec 0 (fun j acc => max acc (c0 (sq j))) i
  have cm_le : ∀ {i j}, i < j → c0 (sq i) ≤ cm j := fun {i j} lt => by
    induction j with
    | zero => omega
    | succ j ih =>
      show c0 (sq i) ≤ max (cm j) (c0 (sq j))
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
      · exact Nat.le_trans (ih lt) (Nat.le_max_left _ _)
      · exact Nat.le_max_right _ _
  let km : Nat → Nat := fun i => Nat.rec 0 (fun j acc => max acc (k0 (sq j))) i
  have km_le : ∀ {i j}, i < j → k0 (sq i) ≤ km j := fun {i j} lt => by
    induction j with
    | zero => omega
    | succ j ih =>
      show k0 (sq i) ≤ max (km j) (k0 (sq j))
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
      · exact Nat.le_trans (ih lt) (Nat.le_max_left _ _)
      · exact Nat.le_max_right _ _
  refine ⟨max (cm M) ((sq M).1 + 1), km M, fun i => XCL Nd (TDN Nd L N (sq (min i M)).1) (sq (min i M)).2,
    fun {i a} h => ?_, fun _ => xcl_term, fun _ => xcl_none, fun {a} h => ?_, fun C hC => ⟨fun {i a} h => ?_,
      fun S i hi => ?_⟩⟩
  · have le := sq_mono (show min i M ≤ min (i + 1) M by omega)
    exact xcl_mono (fun h => tdn_mono le.1 h) le.2 h
  · show XCL Nd (TDN Nd L N (sq (min 0 M)).1) (sq (min 0 M)).2 a
    rw [Nat.zero_min]
    exact xcl_mono (fun h => e0_tdn h) (Nat.le_refl _) (tdh0_xcl no h)
  · have le := sq_mono (Nat.min_le_right i M)
    exact td_mono (by have := Nat.le_max_right (cm M) ((sq M).1 + 1); omega) (xcl_td g h)
  · have e₁ : min i M = i := Nat.min_eq_left (by omega)
    have e₂ : min (i + 1) M = i + 1 := Nat.min_eq_left (by omega)
    show OptDAt (XCL Nd (TDN Nd L N (sq (min i M)).1) (sq (min i M)).2)
        (XCL Nd (TDN Nd L N (sq (min i M)).1) (sq (min i M)).2)
        (XCL Nd (TDN Nd L N (sq (min (i + 1) M)).1) (sq (min (i + 1) M)).2) GW _ _ S ∧
      OptIAt (XCL Nd (TDN Nd L N (sq (min i M)).1) (sq (min i M)).2)
        (XCL Nd (TDN Nd L N (sq (min i M)).1) (sq (min i M)).2)
        (XCL Nd (TDN Nd L N (sq (min (i + 1) M)).1) (sq (min (i + 1) M)).2) GW _ _ S ∧
      OptUAt (XCL Nd (TDN Nd L N (sq (min i M)).1) (sq (min i M)).2)
        (XCL Nd (TDN Nd L N (sq (min i M)).1) (sq (min i M)).2)
        (XCL Nd (TDN Nd L N (sq (min (i + 1) M)).1) (sq (min (i + 1) M)).2) GW _ _ S
    rw [e₁, e₂, sq_succ]
    have hC' : c0 (sq i) ≤ C := Nat.le_trans (cm_le hi) (Nat.le_trans (Nat.le_max_left _ _) hC)
    obtain ⟨d, n, u⟩ := (hspec (sq i) (inv i)).2.2 C hC' S
    exact ⟨d.restrict id id id (km_le hi), n.restrict id id id (km_le hi), u.restrict id id id (km_le hi)⟩

/-- Optimized unions, intersections and differences of the hashed nested types of every depth up to `D` run at every
seen set, from some call depth, and give types of some depth holding the union, intersection or difference of their
values, given leveled operations above the hashed types of every depth below `D`. -/
theorem tdh_opt_total_upto (D : Nat) (lev : ∀ d, d < D → TDHLevels Nd L N exp d) : ∀ d, d ≤ D → ∃ B Ke, d ≤ B ∧
    ∀ S, OptAt (TDH Nd L N d) (TDH Nd L N d) (TD FunTop Nd L N B) GW (gdw (TD FunTop Nd L N B) Nd exp) Ke S
  | 0, _ => let ⟨B, Ke, h⟩ := tdh0_opt_total g no mfx cov; ⟨B, Ke, Nat.zero_le _, h⟩
  | d + 1, hd => by
    obtain ⟨B, Ke, hB, ih⟩ := tdh_opt_total_upto D lev d (by omega)
    obtain ⟨C₀, Kl, F, monoF, fT, fN, inF, levF⟩ := lev d (by omega) (mapClimb (L.length + 1) (L.length + 1))
    let C := max (max C₀ B) (d + 1)
    obtain ⟨incF, ops⟩ := levF C (by omega)
    obtain ⟨Kd, gcd, -⟩ := gclass_depth g no d
    obtain ⟨KB, gcB, -⟩ := gclass_depth g no B
    obtain ⟨K, gc, -⟩ := gclass_depth g no C
    obtain ⟨K', gc', -⟩ := gclass_depth g no (C + 1)
    have oa : ∀ S, OptAt (TDH Nd L N d) (TDH Nd L N d) (TD FunTop Nd L N C) GW (gdw (TD FunTop Nd L N C) Nd exp)
        (max Ke Kl) S :=
      fun S => (optAt_lift gcB gc (fun h => td_mono (by omega) h) (fun h => td_mono hB h.1) (ih S)).restrict id id id
        (Nat.le_max_left _ _)
    have dd := diff_level_map g no mfx cov gcd gc gc' (by omega) incF monoF fT fN inF oa
      (fun S => (ops S).fuel (Nat.le_max_right Ke Kl))
    obtain ⟨Bu, Ku, hBu, hu⟩ := td_opt_union g no mfx cov (d + 1)
    obtain ⟨Bi, Ki, hBi, hi⟩ := td_opt_inter g no mfx cov (d + 1)
    let B' := max (max Bu Bi) (C + 1)
    obtain ⟨K₂, gc₂, -⟩ := gclass_depth g no B'
    obtain ⟨Ku', gcu, -⟩ := gclass_depth g no Bu
    obtain ⟨Ki', gci, -⟩ := gclass_depth g no Bi
    have h1 : ∀ {a}, TDH Nd L N (d + 1) a → TD FunTop Nd L N (d + 1) a := fun h => h.1
    refine ⟨B', max (max Ku Ki) (max (max Ke Kl) (K + 15) + 5), by omega, fun S => OptAt.mk3 ?_ ?_ ?_⟩
    · exact (optU_lift gcu gc₂ (by omega) (fun h => td_mono (by omega) h) (hu S)).restrict h1 h1 id (by omega)
    · exact (optI_lift gci gc₂ (by omega) (fun h => td_mono (by omega) h) (hi S)).restrict h1 h1 id (by omega)
    · exact (optD_lift gc' gc₂ (by omega) (fun h => td_mono (by omega) h.1) (dd S)).restrict id id id (by omega)

/-- Optimized unions, intersections and differences of the hashed nested types of depth one (whose map literals may
hold depth-0 types with map literals of their own) run at every seen set, from some call depth, and give types of some
depth holding the union, intersection or difference of their values. -/
theorem tdh1_opt_total : ∃ B Ke, 1 ≤ B ∧ ∀ S,
    OptAt (TDH Nd L N 1) (TDH Nd L N 1) (TD FunTop Nd L N B) GW (gdw (TD FunTop Nd L N B) Nd exp) Ke S :=
  tdh_opt_total_upto g no mfx cov 1 (fun d hd => by
    obtain rfl : d = 0 := by omega
    exact tdh_levels0 g no mfx cov) 1 (Nat.le_refl _)

end

/-! Groups of contractive equations without function constructors. -/

section
variable {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk False S A) {n : Term} (hn : VarOf S n)
include env hn

/-- Contractive equations without function constructors, whose arguments compare equal only when equal: for any
finitely many given terms, there is a deep invariant covering them under which there are leveled operations above the
hashed nested types of depth zero, and the optimized unions, intersections and differences of the hashed nested types of
depth at most one give types of some depth, from some call depth, at every seen set. -/
theorem env_opt_one (dis : ArgsDistinct A n) (extra : List Term) :
    ∃ L N, (∀ t ∈ extra, HashD N (· ∈ L) t) ∧ TDHLevels (groupNodes k S A n) L N nodeExp 0 ∧
      ∀ d, d ≤ 1 → ∃ B Ke, d ≤ B ∧ ∀ S',
        OptAt (TDH (groupNodes k S A n) L N d) (TDH (groupNodes k S A n) L N d)
          (TD FunTop (groupNodes k S A n) L N B) GW
          (gdw (TD FunTop (groupNodes k S A n) L N B) (groupNodes k S A n) nodeExp) Ke S' := by
  obtain ⟨L, N, g, hx⟩ := group_ok_ext (k := k) env hn extra
  have no := nodesOk_of env hn dis g
  have mfx := group_mfx env hn g
  have cov := env_covers (k := k) env hn
  have lev := tdh_levels0 g no mfx cov
  exact ⟨L, N, hx, lev, tdh_opt_total_upto g no mfx cov 1 (fun d hd => by
    obtain rfl : d = 0 := by omega
    exact lev)⟩

end

end Elixir.STTDescrProofsTest.Nest
