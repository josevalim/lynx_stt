module

public import Erlang.program
public import RecOptTowerB

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Towers of element classes: families of classes, each inside the nested types of some depth, whose optimized
operations land one class up at every seen set, and whose plain intersections too (map literals of domains intersect
their values plainly). The nested types whose map literals only hold the top and empty types make one; types whose
tuple literals hold nested types, and whose list and map literals hold elements of a tower, with boundedly many map
literals, make another one above it. By induction on the depth, the hashed nested types of every depth start a tower,
which gives the leveled operations above them. -/

/-- A tower of element classes over a group. -/
structure Tw (Nd L : List Term) (N : Nat) (exp : Term → Term) (G : Nat → Term → Prop) : Prop where
  mono : ∀ {i a}, G i a → G (i + 1) a
  term : ∀ i, G i (.atom "term")
  base : ∀ {a}, TDN Nd L N 0 a → G 0 a
  dep : ∀ i, ∃ c, ∀ {a}, G i a → TD FunTop Nd L N c a
  ops : ∀ i, ∃ C₀ Kd, ∀ C, C₀ ≤ C → ∀ S,
    OptAt (G i) (G i) (G (i + 1)) GW (gdw (TD FunTop Nd L N C) Nd exp) Kd S
  bi : ∀ i, ∃ Kb, ∀ {a b c m}, G i a → G i b → Kb ≤ m →
    Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c → G (i + 1) c

section
variable {Nd L : List Term} {N : Nat} {exp : Term → Term} {G : Nat → Term → Prop}

theorem Tw.le (tw : Tw Nd L N exp G) {i j : Nat} (le : i ≤ j) {a : Term} (h : G i a) : G j a :=
  okL_le (ok := G) tw.mono le h

theorem Tw.e0 (tw : Tw Nd L N exp G) (i : Nat) {a : Term} (h : E0 Nd L N a) : G i a :=
  tw.le (Nat.zero_le _) (tw.base (e0_tdn h))

theorem Tw.none (tw : Tw Nd L N exp G) (i : Nat) : G i (.map []) := tw.e0 i e0_none

/-- The operations of the classes of a tower from `j` on, for `M` classes, from a common depth and call depth. -/
theorem Tw.upto (tw : Tw Nd L N exp G) (j : Nat) : ∀ M, ∃ C₀ Kd, ∀ C, C₀ ≤ C → ∀ S, ∀ i, i < M →
    OptAt (G (j + i)) (G (j + i)) (G (j + i + 1)) GW (gdw (TD FunTop Nd L N C) Nd exp) Kd S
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
theorem Tw.levels (tw : Tw Nd L N exp G) (j M : Nat) : ∃ C₀ Kd, ∀ C, C₀ ≤ C → ∀ S,
    LevelOpsC (fun i => G (j + min i M)) GW (gdw (TD FunTop Nd L N C) Nd exp) Kd M S := by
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
theorem resL3_resc {Ty Rt Rl Rm : Term → Prop} {H : Nat} (st : ∀ {a}, Rt a → Ty a) (sl : ∀ {a}, Rl a → Ty a)
    (sm : ∀ {a}, Rm a → Ty a) (tt : Ty (.atom "term")) (tn : Ty (.map [])) {a b c : Term} (ha : Ty a) (hb : Ty b)
    (hc : ResL3 Rt Rl Rm H a b c) : ResC Ty c := by
  rcases hc with rfl | rfl | rfl | rfl | ⟨U, rfl, sU⟩
  · exact Or.inl ha
  · exact Or.inl hb
  · exact Or.inl tt
  · exact Or.inl tn
  · exact Or.inr ⟨U, rfl, ⟨sU.keys, fun name x hx => xfl3_xf (Es := Ty) st sl sm (sU.fields name x hx)⟩⟩

/-- Types of a tower's class `j` with tuple literals of depth `C` and at most `H` map literals. -/
abbrev XT (Nd L : List Term) (N : Nat) (G : Nat → Term → Prop) (j H C : Nat) : Term → Prop :=
  XCL3 Nd (TD FunTop Nd L N C) (G j) (G j) H

section
variable {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)

include g in
/-- Types of three element classes inside the nested types of depth `C` are nested types of depth `C + 1`. -/
theorem xcl3_td {Et El Em : Term → Prop} {C H : Nat} (st : ∀ {a}, Et a → TD FunTop Nd L N C a)
    (sl : ∀ {a}, El a → TD FunTop Nd L N C a) (sm : ∀ {a}, Em a → TD FunTop Nd L N C a) {a : Term}
    (h : XCL3 Nd Et El Em H a) : TD FunTop Nd L N (C + 1) a := by
  rcases h with rfl | mn | ⟨M, rfl, sM⟩
  · exact om_td om_term
  · exact om_td ⟨(g.nodes _ mn).2.2.1, Or.inr (Or.inl mn)⟩
  · exact Or.inr ⟨M, rfl, ⟨sM.keys, fun name x hx => xfl3_xf (Es := TD FunTop Nd L N C) st sl sm
      (sM.fields name x hx)⟩⟩

/-- Types whose literals hold elements of `Q` are types of three element classes holding `Q`. -/
theorem xcl_xcl3 {Q Et El Em : Term → Prop} (st : ∀ {a}, Q a → Et a) (sl : ∀ {a}, Q a → El a)
    (sm : ∀ {a}, Q a → Em a) {H : Nat} {a : Term} (h : XCL Nd Q H a) : XCL3 Nd Et El Em H a := by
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
include g no mfx cov

/-- One level of the tower above a tower: the optimized operations of the types of class `j` with tuple literals of
depth `C` and at most `H` map literals land in such types of a later class, a larger bound and a deeper depth, with
their values in any class of nested types deep enough. -/
theorem xcl3_step {G : Nat → Term → Prop} (tw : Tw Nd L N exp G) (j H C : Nat) (hH : L.length + 1 ≤ H)
    (hC : ∀ {a}, G j a → TD FunTop Nd L N C a) :
    ∃ j' H' C' C₀ Ke, j + 1 ≤ j' ∧ H + H + 1 ≤ H' ∧ C ≤ C' ∧ (∀ {a}, G j' a → TD FunTop Nd L N C' a) ∧
      ∀ C'', C₀ ≤ C'' → ∀ S,
        OptAt (XT Nd L N G j H C) (XT Nd L N G j H C) (XT Nd L N G j' H' C') GW
          (gdw (TD FunTop Nd L N C'') Nd exp) Ke S := by
  obtain ⟨Cl, Kl, lev⟩ := tw.levels j (mapClimb H H)
  obtain ⟨Cl₀, Kl₀, ops₀⟩ := tw.ops j
  obtain ⟨cM, hcM⟩ := tw.dep (j + mapClimb H H + 1)
  obtain ⟨Bi, Ki, hBi, hi⟩ := td_opt_inter g no mfx cov C
  obtain ⟨Bu, Ku, hBu, hu⟩ := td_opt_union g no mfx cov C
  obtain ⟨Kb, hbi⟩ := tw.bi j
  obtain ⟨C', hC₁, hC₂, hC₃, hC₄, hC₅, hC₆⟩ : ∃ C', Cl ≤ C' ∧ Cl₀ ≤ C' ∧ cM ≤ C' ∧ Bi ≤ C' ∧ Bu ≤ C' ∧ C ≤ C' :=
    ⟨Cl + Cl₀ + cM + Bi + Bu + C, by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨Kf, fuT⟩ := td_fuseAt g no cov C C' hC₆
  obtain ⟨K, gc, -⟩ := gclass_depth g no (C' + 1)
  obtain ⟨KC, gcC, -⟩ := gclass_depth g no C
  obtain ⟨KBi, gcBi, -⟩ := gclass_depth g no Bi
  obtain ⟨KBu, gcBu, -⟩ := gclass_depth g no Bu
  have hK := gc.hK
  obtain ⟨Ke, k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈⟩ : ∃ Ke, Kl ≤ Ke ∧ Kl₀ ≤ Ke ∧ Ki ≤ Ke ∧ Ku ≤ Ke ∧ Kf ≤ Ke ∧
      K + 15 ≤ Ke ∧ KC + 15 ≤ Ke ∧ Kb ≤ Ke :=
    ⟨Kl + Kl₀ + Ki + Ku + Kf + K + KC + Kb + 15, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega⟩
  -- the semantic class and its facts
  have ef : OptBase (TD FunTop Nd L N (C' + 1)) GW (gdw (TD FunTop Nd L N (C' + 1)) Nd exp) Ke :=
    (class_optBase gc (td_tyT g no (C' + 1)) cov).mono k₆
  have efT : OptBase (TD FunTop Nd L N C) GW (gdw (TD FunTop Nd L N C) Nd exp) Ke :=
    (class_optBase gcC (td_tyT g no C) cov).mono k₇
  have toTy : ∀ {i a}, i ≤ j + mapClimb H H + 1 → G i a → TD FunTop Nd L N (C' + 1) a :=
    fun le h => td_mono (by omega) (hcM (tw.le le h))
  have inty : ∀ {a}, TD FunTop Nd L N C a → TD FunTop Nd L N (C' + 1) a := fun h => td_mono (by omega) h
  have oi : ∀ S, OptIAt (TD FunTop Nd L N C) (TD FunTop Nd L N C) (TD FunTop Nd L N (C' + 1)) GW
      (gdw (TD FunTop Nd L N (C' + 1)) Nd exp) Ke S := fun S =>
    (optI_lift gcBi gc (by omega) (fun h => td_mono hBi h) (hi S)).restrict id id id k₃
  have ou : ∀ S, OptUAt (TD FunTop Nd L N C) (TD FunTop Nd L N C) (TD FunTop Nd L N (C' + 1)) GW
      (gdw (TD FunTop Nd L N (C' + 1)) Nd exp) Ke S := fun S =>
    (optU_lift gcBu gc (by omega) (fun h => td_mono hBu h) (hu S)).restrict id id id k₄
  have fu : FuseAt (TD FunTop Nd L N C) (TD FunTop Nd L N (C' + 1)) GW (gdw (TD FunTop Nd L N (C' + 1)) Nd exp) Ke :=
    fuT.restrict id k₅
  -- the operations of the elements of class `j`
  have oL : ∀ S, OptAt (G j) (G j) (G (j + 1)) GW (gdw (TD FunTop Nd L N (C' + 1)) Nd exp) Ke S := fun S =>
    (ops₀ (C' + 1) (by omega) S).restrict id id id k₂
  have oaL : ∀ S, OptAt (G j) (G j) (TD FunTop Nd L N (C' + 1)) GW (gdw (TD FunTop Nd L N (C' + 1)) Nd exp) Ke S :=
    fun S => (oL S).restrict id id (fun h => toTy (by omega) h) (Nat.le_refl _)
  have biM : ∀ {a b c}, G j a → G j b →
      (∀ m, Ke ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) → G (j + 1) c :=
    fun ha hb run => hbi ha hb (show Kb ≤ Ke + Kb by omega) (run (Ke + Kb) (by omega))
  -- the leveled operations of the map literals' elements
  let F : Nat → Term → Prop := fun i => G (j + min i (mapClimb H H))
  have incF : ∀ {i a}, F i a → TD FunTop Nd L N (C' + 1) a := fun h => toTy (by omega) h
  have monoF : ∀ {i a}, F i a → F (i + 1) a := fun h => tw.le (by omega) h
  have ops : ∀ S, LevelOpsC F GW (gdw (TD FunTop Nd L N (C' + 1)) Nd exp) Ke (mapClimb H H) S :=
    fun S => (lev (C' + 1) (by omega) S).fuel k₁
  have inF : ∀ {a}, G j a → F 0 a := fun h => by
    show G (j + min 0 (mapClimb H H)) _
    rw [Nat.zero_min, Nat.add_zero]; exact h
  have e0t : ∀ {a}, E0 Nd L N a → TD FunTop Nd L N C a := fun h => e0_td h
  have e0l : ∀ {a}, E0 Nd L N a → G j a := fun h => tw.e0 j h
  have tyX : ∀ {a}, XT Nd L N G j H C a → TD FunTop Nd L N (C' + 1) a :=
    fun h => td_mono (by omega) (xcl3_td g id hC hC h)
  let j' := j + mapClimb H H + 1
  let H' := 3 * (H + H) + 3 + (mapLitsB H H + H)
  have upX : ∀ {a}, XT Nd L N G j H C a → XT Nd L N G j' H' (C' + 1) a :=
    fun h => xcl3_mono inty (fun h => tw.le (by omega) h) (fun h => tw.le (by omega) h) (by omega) h
  obtain ⟨K', gc', -⟩ := gclass_depth g no (C' + 1 + 1)
  refine ⟨j', H', C' + 1, C' + 1 + 1, Ke + 5, by omega, by omega, by omega, fun h => toTy (Nat.le_refl _) h,
    fun C'' hC'' S => OptAt.mk3 ⟨fun {a b m} pa pb hm => ?_⟩ ⟨fun {a b m} pa pb hm => ?_⟩
      ⟨fun {a b m} pa pb hm => ?_⟩⟩
  all_goals obtain ⟨K₂, gc₂, -⟩ := gclass_depth g no C''
  all_goals have tr := fun {x} (hx : TD FunTop Nd L N (C' + 1) x) w =>
    gdw_transfer gc gc₂ (fun h => td_mono (show C' + 1 ≤ C'' by omega) h) hx w
  all_goals have tr' := fun {x} (hx : TD FunTop Nd L N (C' + 1 + 1) x) w =>
    gdw_transfer gc' gc₂ (fun h => td_mono (show C' + 1 + 1 ≤ C'' by omega) h) hx w
  · obtain ⟨c, hc, run, sem⟩ := xcl3_opt_union g no mfx e0t e0l gc ef (by omega) (Es := TD FunTop Nd L N C) id hC hC
      inty tw.mono (fun h => toTy (by omega) h) tw.mono (fun h => toTy (by omega) h) (tw.term _) fu ou
      (fun S => (oL S).toU) inty hH pa pb (tyX pa) (tyX pb) S (by omega)
    have xc := resL3_xcl id (fun h => tw.le (by omega) h) (fun h => tw.le (by omega) h) (by omega) (upX pa) (upX pb) hc
    obtain ⟨tc, ec⟩ := resc_up gc gc' (resL3_resc (Ty := TD FunTop Nd L N (C' + 1)) id (fun h => toTy (by omega) h)
      (fun h => toTy (by omega) h) (tt := om_td om_term) (tn := om_td (e0_om e0_none)) (ha := tyX pa) (hb := tyX pb) (hc := hc))
    exact ⟨c, xc, run, fun w => by rw [← tr' tc, ec, sem, tr (tyX pa), tr (tyX pb)]⟩
  · obtain ⟨c, hc, run, sem⟩ := xcl3_opt_inter g no mfx e0t e0l gc ef (by omega) (Es := TD FunTop Nd L N C) id hC hC
      inty tw.mono (fun h => toTy (by omega) h) tw.mono (fun h => toTy (by omega) h) (tw.term _) (tw.term _)
      (tw.none _) (om_td om_term) (e0_td e0_none) oi (fun S => (oL S).toI) (fun S => (oL S).toI) biM hH pa pb (tyX pa)
      (tyX pb) S (by omega)
    have xc := resL3_xcl id (fun h => tw.le (by omega) h) (fun h => tw.le (by omega) h) (by omega) (upX pa) (upX pb) hc
    obtain ⟨tc, ec⟩ := resc_up gc gc' (resL3_resc (Ty := TD FunTop Nd L N (C' + 1)) id (fun h => toTy (by omega) h)
      (fun h => toTy (by omega) h) (tt := om_td om_term) (tn := om_td (e0_om e0_none)) (ha := tyX pa) (hb := tyX pb) (hc := hc))
    exact ⟨c, xc, run, fun w => by rw [← tr' tc, ec, sem, tr (tyX pa), tr (tyX pb)]⟩
  · obtain ⟨c, hc, run, sem⟩ := xcl3_opt_diff g no mfx e0t e0l gc ef (by omega) tw.mono (fun h => toTy (by omega) h)
      (tw.term _) inty (fun h => toTy (by omega) h) efT (F := F) incF monoF (fun _ => tw.term _) (fun _ => tw.none _) inF hH
      oaL (fun S => (oL S).toD) ops pa pb (tyX pa) (tyX pb) S (by omega)
    have xc := resL3_xcl inty (fun h => tw.le (by omega) h) (fun h => tw.le (by omega) h) (by omega) (upX pa) (upX pb)
      hc
    obtain ⟨tc, ec⟩ := resc_up gc gc' (resL3_resc (Ty := TD FunTop Nd L N (C' + 1)) inty (fun h => toTy (by omega) h)
      (fun h => incF h) (tt := om_td om_term) (tn := om_td (e0_om e0_none)) (ha := tyX pa) (hb := tyX pb) (hc := hc))
    exact ⟨c, xc, run, fun w => by rw [← tr' tc, ec, sem, tr (tyX pa), tr (tyX pb)]⟩

end

end Elixir.STTDescrProofsTest.Nest
