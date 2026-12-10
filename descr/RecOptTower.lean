module

public import Erlang.program
public import RecOptResI

@[expose] public section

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
