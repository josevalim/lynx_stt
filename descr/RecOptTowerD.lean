module

public import Erlang.program
public import RecOptTowerC

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The towers by depth: the nested types whose map literals only hold the top and empty types make the first one,
each tower gives the next one (`tower_step`), and the hashed nested types of depth `d` start the `d + 1`-th one. Their
classes give the leveled operations above the hashed types of every depth (`tdh_levels`), hence the optimized
operations of the hashed nested types of every depth, differences included (`tdh_opt_total`, `env_opt_all`). -/

section
variable {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X) (cov : GroupCovers Nd)
include g no mfx cov

/-- The nested types whose map literals only hold the top and empty types make a tower. -/
theorem tdn_tower : ∃ G, Tw Nd L N exp G := by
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
    dep := fun i => ⟨lv i, fun h => tdn_td h⟩
    ops := fun i => ⟨Bf (lv i), Kf (lv i), fun C hC S => ?_⟩
    bi := fun i => ?_ }⟩
  · obtain ⟨K₁, gc₁⟩ := tdn_gclass g no mfx (Bf (lv i))
    obtain ⟨K₂, gc₂, -⟩ := gclass_depth g no C
    have sub : ∀ {x}, TDN Nd L N (Bf (lv i)) x → TD FunTop Nd L N C x := fun h => td_mono hC (tdn_td h)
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
theorem tower_step {G : Nat → Term → Prop} (tw : Tw Nd L N exp G) {Q : Term → Prop} {C₁ : Nat}
    (qG : ∀ {a}, Q a → G 0 a) (qT : ∀ {a}, Q a → TD FunTop Nd L N C₁ a) :
    ∃ G', Tw Nd L N exp G' ∧ ∀ {a}, XCL Nd Q (L.length + 1) a → G' 0 a := by
  obtain ⟨c₀, hc₀⟩ := tw.dep 0
  let Inv : Nat × Nat × Nat → Prop := fun p => L.length + 1 ≤ p.2.1 ∧ ∀ {a}, G p.1 a → TD FunTop Nd L N p.2.2 a
  have hs : ∀ p : Nat × Nat × Nat, ∃ q : Nat × Nat × Nat, ∃ C₀ Ke : Nat, Inv p → Inv q ∧ p.1 + 1 ≤ q.1 ∧
      p.2.1 + p.2.1 + 1 ≤ q.2.1 ∧ p.2.2 ≤ q.2.2 ∧ ∀ C'', C₀ ≤ C'' → ∀ S,
        OptAt (XT Nd L N G p.1 p.2.1 p.2.2) (XT Nd L N G p.1 p.2.1 p.2.2) (XT Nd L N G q.1 q.2.1 q.2.2) GW
          (gdw (TD FunTop Nd L N C'') Nd exp) Ke S := by
    intro p
    by_cases hp : Inv p
    · obtain ⟨j', H', C', C₀, Ke, h₁, h₂, h₃, h₄, h⟩ := xcl3_step g no mfx cov tw p.1 p.2.1 p.2.2 hp.1 hp.2
      exact ⟨(j', H', C'), C₀, Ke, fun _ => ⟨⟨by simp only; omega, h₄⟩, h₁, h₂, h₃, h⟩⟩
    · exact ⟨p, 0, 0, fun h => absurd h hp⟩
  let nx : Nat × Nat × Nat → Nat × Nat × Nat := fun p => (hs p).choose
  have hspec := fun p => (hs p).choose_spec.choose_spec.choose_spec
  let p₀ : Nat × Nat × Nat := (0, L.length + 1, max C₁ c₀)
  let sq : Nat → Nat × Nat × Nat := fun i => Nat.rec p₀ (fun _ p => nx p) i
  have sq_succ : ∀ i, sq (i + 1) = nx (sq i) := fun _ => rfl
  have inv : ∀ i, Inv (sq i) := by
    intro i
    induction i with
    | zero => exact ⟨Nat.le_refl _, fun h => td_mono (Nat.le_max_right _ _) (hc₀ h)⟩
    | succ i ih => rw [sq_succ]; exact (hspec _ ih).1
  have step : ∀ i, Inv (nx (sq i)) ∧ (sq i).1 + 1 ≤ (nx (sq i)).1 ∧
      (sq i).2.1 + (sq i).2.1 + 1 ≤ (nx (sq i)).2.1 ∧ (sq i).2.2 ≤ (nx (sq i)).2.2 ∧ ∀ C'',
        (hs (sq i)).choose_spec.choose ≤ C'' → ∀ S,
        OptAt (XT Nd L N G (sq i).1 (sq i).2.1 (sq i).2.2) (XT Nd L N G (sq i).1 (sq i).2.1 (sq i).2.2)
          (XT Nd L N G (nx (sq i)).1 (nx (sq i)).2.1 (nx (sq i)).2.2) GW (gdw (TD FunTop Nd L N C'') Nd exp)
          (hs (sq i)).choose_spec.choose_spec.choose S := fun i => hspec (sq i) (inv i)
  refine ⟨fun i => XT Nd L N G (sq i).1 (sq i).2.1 (sq i).2.2, {
    mono := fun {i a} h => ?_
    term := fun _ => xcl3_term
    base := fun {a} h => ?_
    dep := fun i => ⟨(sq i).2.2 + 1, fun h => xcl3_td g id (inv i).2 (inv i).2 h⟩
    ops := fun i => ⟨(hs (sq i)).choose_spec.choose, (hs (sq i)).choose_spec.choose_spec.choose,
      fun C hC S => by
        show OptAt _ _ (XT Nd L N G (sq (i + 1)).1 (sq (i + 1)).2.1 (sq (i + 1)).2.2) GW _ _ S
        rw [sq_succ]; exact (step i).2.2.2.2 C hC S⟩
    bi := fun i => ?_ }, fun {a} h => ?_⟩
  · show XT Nd L N G (sq (i + 1)).1 (sq (i + 1)).2.1 (sq (i + 1)).2.2 a
    rw [sq_succ]
    obtain ⟨-, l₁, l₂, l₃, -⟩ := step i
    exact xcl3_mono (fun h => td_mono l₃ h) (fun h => tw.le (by omega) h) (fun h => tw.le (by omega) h) (by omega) h
  · exact xcl_xcl3 (fun h => e0_td h) (fun h => tw.e0 _ h) (fun h => tw.e0 _ h) (tdh0_xcl no (om_tdh h))
  · obtain ⟨KC, gcC, -⟩ := gclass_depth g no ((sq i).2.2 + 1)
    obtain ⟨KT, gcT, -⟩ := gclass_depth g no (sq i).2.2
    have hK := gcC.hK
    refine ⟨KC, fun {a b c m} ha hb hm run => ?_⟩
    have ty : ∀ {x}, XT Nd L N G (sq i).1 (sq i).2.1 (sq i).2.2 x → TD FunTop Nd L N ((sq i).2.2 + 1) x :=
      fun h => xcl3_td g id (inv i).2 (inv i).2 h
    obtain ⟨c', -, run'⟩ := gcC.inter (ty ha) (ty hb)
    rw [run' m hm] at run
    cases run
    have xc := xcl3_bare_inter g no mfx (fun h => e0_td h) (fun h => tw.e0 _ h) gcC (Em := G (sq i).1)
      (om_td om_term) (tw.term _) (fun h => (tyBase gcT).shape ((inv i).2 h)) (inv i).1 ha hb (ty ha) (ty hb) hK run'
    show XT Nd L N G (sq (i + 1)).1 (sq (i + 1)).2.1 (sq (i + 1)).2.2 c
    rw [sq_succ]
    obtain ⟨-, l₁, l₂, l₃, -⟩ := step i
    exact xcl3_mono (fun h => td_mono l₃ h) (fun h => tw.le (by omega) h) (fun h => tw.le (by omega) h) (by omega) xc
  · exact xcl_xcl3 (fun h => td_mono (Nat.le_max_left _ _) (qT h)) qG qG h

/-- The hashed nested types of every depth start a tower. -/
theorem tdh_towers : ∀ d, ∃ G, Tw Nd L N exp G ∧ ∀ {a}, TDH Nd L N d a → G 0 a
  | 0 => by
    obtain ⟨G, tw⟩ := tdn_tower g no mfx cov
    obtain ⟨G', tw', h⟩ := tower_step g no mfx cov tw (Q := E0 Nd L N) (C₁ := 0) (fun h => tw.e0 0 h)
      (fun h => e0_td h)
    exact ⟨G', tw', fun ha => h (tdh0_xcl no ha)⟩
  | d + 1 => by
    obtain ⟨G, tw, hd⟩ := tdh_towers d
    obtain ⟨Kd, gcd, -⟩ := gclass_depth g no d
    obtain ⟨G', tw', h⟩ := tower_step g no mfx cov tw (Q := TDH Nd L N d) (C₁ := d) hd (fun h => h.1)
    exact ⟨G', tw', fun ha => h (tdh_xcl no gcd ha)⟩

/-- Leveled operations above the hashed nested types of every depth. -/
theorem tdh_levels : ∀ d, TDHLevels Nd L N exp d := by
  intro d M
  obtain ⟨G, tw, hd⟩ := tdh_towers g no mfx cov d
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
theorem tdh_opt_total : ∀ d, ∃ B Ke, d ≤ B ∧ ∀ S,
    OptAt (TDH Nd L N d) (TDH Nd L N d) (TD FunTop Nd L N B) GW (gdw (TD FunTop Nd L N B) Nd exp) Ke S :=
  tdh_opt_total_of g no mfx cov (tdh_levels g no mfx cov)

end

/-! Groups of contractive equations without function constructors. -/

section
variable {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk False S A) {n : Term} (hn : VarOf S n)
include env hn

/-- Contractive equations without function constructors, whose arguments compare equal only when equal: for any
finitely many given terms, there is a deep invariant covering them under which there are leveled operations above the
hashed nested types of every depth, and the optimized unions, intersections and differences of the hashed nested types
of every depth give types of some depth, from some call depth, at every seen set. -/
theorem env_opt_all (dis : ArgsDistinct A n) (extra : List Term) :
    ∃ L N, (∀ t ∈ extra, HashD N (· ∈ L) t) ∧ (∀ d, TDHLevels (groupNodes k S A n) L N nodeExp d) ∧
      ∀ d, ∃ B Ke, d ≤ B ∧ ∀ S',
        OptAt (TDH (groupNodes k S A n) L N d) (TDH (groupNodes k S A n) L N d)
          (TD FunTop (groupNodes k S A n) L N B) GW
          (gdw (TD FunTop (groupNodes k S A n) L N B) (groupNodes k S A n) nodeExp) Ke S' := by
  obtain ⟨L, N, g, hx⟩ := group_ok_ext (k := k) env hn extra
  have no := nodesOk_of env hn dis g
  have mfx := group_mfx env hn g
  have cov := env_covers (k := k) env hn
  exact ⟨L, N, hx, tdh_levels g no mfx cov, tdh_opt_total g no mfx cov⟩

end

end Elixir.STTDescrProofsTest.Nest
