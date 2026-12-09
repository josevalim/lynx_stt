module

public import Erlang.program
public import RecGroupLaws

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The set laws on static types hold for every recursive node: the plain operations on the types with arrows of a
group are types of the group with exact semantics (`eld_inter`, `eld_union`, `eld_diff`), and the public checks on
them are exact at the empty seen set. -/

section
variable {Nd L : List Term} {N d K : Nat} (pk : GPkg Nd L N d K)
include pk

/-- The unfoldings of types with arrows of a group are types with arrows of the group. -/
theorem g_unf_in {a : Term} {A : List (Term × Term)} (ha : TDA Nd L N d a) (uA : ∀ m, 3 ≤ m → Unf (D m) a A) :
    TDA Nd L N d (.map A) := by
  rcases uA 3 (Nat.le_refl _) with ⟨-, t⟩ | rfl | ⟨⟨x, y, z, rfl⟩, r, ra, rr⟩
  · exact pk.tyT _ t
  · exact ha
  · rcases rr with ⟨-, t⟩ | rfl
    · exact pk.tyT _ t
    · rcases pk.gc.cases ha with h | mn | ⟨M, h, -⟩
      · cases h
      · rw [pk.gc.run _ mn 3 (Nat.le_refl _)] at ra
        rw [← Except.ok.inj ra]
        exact (pk.gc.expd _ mn).1
      · cases h

/-- Maps of the types with arrows of a group are static. -/
theorem g_static {c : Term} (hc : TDA Nd L N d c) (Y : List (Term × Term)) (e : c = .map Y) :
    mapLookup Y (.atom "dynamic") = Option.none := by
  subst e
  rcases pk.gc.cases hc with h | h | ⟨M, h, sM⟩
  · cases h
  · exact absurd h (map_notin pk.gc Y)
  · cases h; exact sM.static

/-- `subtype?/2` on types with arrows of a group is exact. -/
theorem g_sub2 {a b : Term} (ha : TDA Nd L N d a) (hb : TDA Nd L N d b) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (boolAtom (bp (GSub Nd L N d a b))) := by
  rw [sub2_eq]; exact g_sub3 pk ha hb hm

/-- `equal?/2` on types with arrows of a group checks inclusion both ways. -/
theorem g_eq {a b : Term} (ha : TDA Nd L N d a) (hb : TDA Nd L N d b) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«equal?/2» (D m) a b =
      .ok (boolAtom (bp (GSub Nd L N d a b) && bp (GSub Nd L N d b a))) := by
  have r₁ := g_sub2 pk ha hb hm
  have r₂ := g_sub2 pk hb ha hm
  by_cases c : Term.compare (Term.fuel a b) a b = .eq
  · rw [bp_true.mpr (show GSub Nd L N d a b from fun w => (g_resp pk ha hb c w).mp),
      bp_true.mpr (show GSub Nd L N d b a from fun w => (g_resp pk ha hb c w).mpr)]
    simp [Elixir.Module.Types.Descr.«equal?/2», Lynx.Except.orElse, Erlang.erlang.«==/2», c, Term.true]
  · simp [Elixir.Module.Types.Descr.«equal?/2», Lynx.Except.orElse, Lynx.Except.andAlso, Erlang.erlang.«==/2», c,
      Term.false, r₁, r₂]
    cases bp (GSub Nd L N d a b) <;> rfl

theorem g_eq_true {a b : Term} (ha : TDA Nd L N d a) (hb : TDA Nd L N d b) {m : Nat} (hm : K ≤ m)
    (h : ∀ w, GDen Nd L N d a w ↔ GDen Nd L N d b w) :
    Elixir.Module.Types.Descr.«equal?/2» (D m) a b = .ok (.atom "true") := by
  rw [g_eq pk ha hb hm, bp_true.mpr (show GSub Nd L N d a b from fun w => (h w).mp),
    bp_true.mpr (show GSub Nd L N d b a from fun w => (h w).mpr)]; rfl

/-- `disjoint?/2` on types with arrows of a group is exact. -/
theorem g_disj2 {a b : Term} (ha : TDA Nd L N d a) (hb : TDA Nd L N d b) {m : Nat} (hm : K + 3 ≤ m) :
    Elixir.Module.Types.Descr.«disjoint?/2» (D m) a b =
      .ok (boolAtom (bp (∀ w, GDen Nd L N d a w → GDen Nd L N d b w → False))) := by
  have hK := pk.gc.hK
  have tt := fun w => (tyBase pk.gc).den_term w
  by_cases ta : a = .atom "term"
  · subst ta
    rw [disj2_term_l, g_empty1 pk hb (by omega)]
    exact congrArg (fun x => Except.ok (boolAtom x))
      (bp_congr ⟨fun h w _ d => h w d, fun h w d => h w (tt w) d⟩)
  by_cases tb : b = .atom "term"
  · subst tb
    rw [disj2_term_r, g_empty1 pk ha (by omega)]
    exact congrArg (fun x => Except.ok (boolAtom x))
      (bp_congr ⟨fun h w d _ => h w d, fun h w d => h w d (tt w)⟩)
  obtain ⟨A, uA, sA, eA⟩ := eld_unf pk.gc ha ta
  obtain ⟨B, uB, sB, eB⟩ := eld_unf pk.gc hb tb
  have hA := g_unf_in pk ha uA
  have hB := g_unf_in pk hb uB
  obtain ⟨s, rs⟩ := pk.gc.jops.disj hA hB []
  have run : Elixir.Module.Types.Descr.«disjoint_seen?/3» (D m) (.map A) (.map B) (.map []) = .ok (boolAtom s) :=
    rs m (by omega)
  rw [disj2_unf _ (uA m (by omega)) (uB m (by omega)) ta tb (g_static pk ha) (g_static pk hb) sA.static sB.static,
    disj2_maps _ sA.static sB.static, run, bool_bp (pk.ex.2.1.disj hA hB rfl (by omega) run)]
  exact congrArg (fun x => Except.ok (boolAtom x)) (bp_congr
    ⟨fun h w da db => h w ((eA w).mp da) ((eB w).mp db), fun h w da db => h w ((eA w).mpr da) ((eB w).mpr db)⟩)

/-- Negations of types with arrows of a group are types with arrows of the group holding the other values. -/
theorem g_neg {a : Term} (ha : TDA Nd L N d a) :
    ∃ c, TDA Nd L N d c ∧ (∀ m, K + 3 ≤ m → Elixir.Module.Types.Descr.«bare_negation/1» (D m) a = .ok c) ∧
      ∀ w, GDen Nd L N d c w ↔ ¬GDen Nd L N d a w := by
  have tt := fun w => (tyBase pk.gc).den_term w
  rcases (tyBase pk.gc).shape ha with rfl | ⟨X, rfl⟩ | ⟨k, x, S', rfl⟩
  · exact ⟨.map [], pk.gc.ops.none, fun m _ => by unfold Elixir.Module.Types.Descr.«bare_negation/1»; rfl,
      fun w => ⟨fun h => absurd h (gdw_none pk.gc w), fun h => absurd (tt w) h⟩⟩
  all_goals
    obtain ⟨c, hc, run, sem⟩ := eld_diff pk.gc (tda_term d) ha
    exact ⟨c, hc, fun m hm => by unfold Elixir.Module.Types.Descr.«bare_negation/1»; exact run m hm,
      fun w => (sem w).trans ⟨fun h => h.2, fun h => ⟨tt w, h⟩⟩⟩


/-! The laws on static types. -/

/-- A type is a subtype of another exactly when their difference is empty. -/
theorem g_sub_diff {a b : Term} (ha : TDA Nd L N d a) (hb : TDA Nd L N d b) :
    ∃ c s, ∀ m, K + 3 ≤ m → Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (boolAtom s) ∧
      Elixir.Module.Types.Descr.«empty?/1» (D m) c = .ok (boolAtom s) := by
  obtain ⟨c, hc, run, sem⟩ := eld_diff pk.gc ha hb
  refine ⟨c, _, fun m hm => ⟨run m hm, g_sub2 pk ha hb (by omega), ?_⟩⟩
  rw [g_empty1 pk hc (by omega)]
  exact congrArg (fun x => Except.ok (boolAtom x)) (bp_congr
    ⟨fun h w hw => Classical.byContradiction fun n => h w ((sem w).mpr ⟨hw, n⟩),
      fun h w hw => ((sem w).mp hw).2 (h w ((sem w).mp hw).1)⟩)

/-- A type is the union of its difference with another type and its intersection with it. -/
theorem g_partition {a b : Term} (ha : TDA Nd L N d a) (hb : TDA Nd L N d b) :
    ∃ c₁ c₂ c, ∀ m, K + 3 ≤ m → Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c₁ ∧
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c₂ ∧
      Elixir.Module.Types.Descr.«bare_union/2» (D m) c₁ c₂ = .ok c ∧
      Elixir.Module.Types.Descr.«equal?/2» (D m) c a = .ok (.atom "true") := by
  obtain ⟨c₁, h₁, r₁, s₁⟩ := eld_diff pk.gc ha hb
  obtain ⟨c₂, h₂, r₂, s₂⟩ := eld_inter pk.gc ha hb
  obtain ⟨c, hc, r, s⟩ := eld_union pk.gc h₁ h₂
  refine ⟨c₁, c₂, c, fun m hm => ⟨r₁ m hm, r₂ m hm, r m hm, g_eq_true pk hc ha (by omega) fun w => ?_⟩⟩
  dsimp only [GDen]
  rw [s, s₁, s₂]
  exact ⟨fun h => h.elim And.left And.left, fun h => (Classical.em (GDen Nd L N d b w)).elim
    (fun h' => Or.inr ⟨h, h'⟩) (fun h' => Or.inl ⟨h, h'⟩)⟩

/-- A difference is disjoint from the type it removes. -/
theorem g_diff_disj {a b : Term} (ha : TDA Nd L N d a) (hb : TDA Nd L N d b) :
    ∃ c, ∀ m, K + 3 ≤ m → Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c ∧
      Elixir.Module.Types.Descr.«disjoint?/2» (D m) c b = .ok (.atom "true") := by
  obtain ⟨c, hc, run, sem⟩ := eld_diff pk.gc ha hb
  refine ⟨c, fun m hm => ⟨run m hm, ?_⟩⟩
  rw [g_disj2 pk hc hb hm, bp_true.mpr fun w h₁ h₂ => ((sem w).mp h₁).2 h₂]; rfl

/-- Negating a type twice gives it back. -/
theorem g_neg_neg {a : Term} (ha : TDA Nd L N d a) :
    ∃ c₁ c₂, ∀ m, K + 3 ≤ m → Elixir.Module.Types.Descr.«bare_negation/1» (D m) a = .ok c₁ ∧
      Elixir.Module.Types.Descr.«bare_negation/1» (D m) c₁ = .ok c₂ ∧
      Elixir.Module.Types.Descr.«equal?/2» (D m) c₂ a = .ok (.atom "true") := by
  obtain ⟨c₁, h₁, r₁, s₁⟩ := g_neg pk ha
  obtain ⟨c₂, h₂, r₂, s₂⟩ := g_neg pk h₁
  exact ⟨c₁, c₂, fun m hm => ⟨r₁ m hm, r₂ m hm, g_eq_true pk h₂ ha (by omega) fun w => by
    rw [s₂, s₁]; exact Classical.not_not⟩⟩

end

/-- The laws on static types with a recursive node: for any inputs, the group of the node at one level deeper than
the depth of the laws is exact, and the static types of the laws among the inputs are types with arrows of the group. -/
theorem group_static_inputs {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) (ins : List Term) : ∃ (Nd L : List Term) (N K : Nat), GPkg Nd L N (n + 1) K ∧ ∀ a ∈ ins, Canonical a →
      «arrows_static?/2» a (.tuple #[.integer n, node]) = .ok (.atom "true") → TDA Nd L N (n + 1) a := by
  obtain ⟨Nd, L, N, mt, hx, pk⟩ := recursive_group_pkg cn rn ins
  obtain ⟨K, p⟩ := pk (n + 1)
  exact ⟨Nd, L, N, K, p, fun a ma ca h => (arrows_static_tda cn mt n h ca (hx a ma)).1⟩

end Elixir.STTDescrProofsTest.Nest
