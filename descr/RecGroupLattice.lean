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

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Plain unions and intersections of the gradual types of a group: they unite and intersect both bounds. The static
part and the dynamic part of a result look up as the plain operation on the static parts and on the dynamic parts of
the operands, which are types with arrows of the group, so the result is a gradual type of the group too. -/

/-- Types with arrows of a group are closed under maps with the same lookups, under the deep invariant. -/
theorem tda_lookup_congr {Nd L : List Term} {N : Nat} (hn : ∀ X : List (Term × Term), Term.map X ∉ Nd) :
    ∀ {n : Nat} {A B : List (Term × Term)}, TDA Nd L N n (.map B) → (∀ q, mapLookup A q = mapLookup B q) →
      HashD N (· ∈ L) (.map A) → TDA Nd L N n (.map A)
  | 0, A, B, h, e, hA => by
    obtain ⟨⟨-, h⟩, -⟩ := h
    refine ⟨⟨hA, ?_⟩, hA⟩
    rcases h with h | h | ⟨M, h, sM⟩
    · cases h
    · exact absurd h (hn B)
    · cases h; exact Or.inr (Or.inr ⟨A, rfl, sM.congr e⟩)
  | n + 1, A, B, h, e, hA => by
    rcases h with h | ⟨⟨C, h, sC⟩, -⟩
    · exact Or.inl (tda_lookup_congr hn h e hA)
    · cases h; exact Or.inr ⟨⟨A, rfl, sC.congr e⟩, hA⟩

/-- The lookups of `U` merge those of `A` and `B` with `f`. -/
def MergeR (f : Term → Term → Term → Except Exception Term) (A B U : List (Term × Term)) : Prop :=
  ∀ q, (mapLookup B q = none → mapLookup U q = mapLookup A q) ∧
    (∀ y, mapLookup B q = some y → mapLookup A q = none → mapLookup U q = some y) ∧
    (∀ x y u, mapLookup A q = some x → mapLookup B q = some y → f q x y = .ok u → mapLookup U q = some u)

section
variable {f : Term → Term → Term → Except Exception Term}

/-- Merges of the same maps look up the same values. -/
theorem mergeR_lookup {A B U U' : List (Term × Term)} (h : MergeR f A B U) (h' : MergeR f A B U')
    (calls : ∀ q x y, mapLookup A q = some x → mapLookup B q = some y → ∃ u, f q x y = .ok u) (q : Term) :
    mapLookup U q = mapLookup U' q := by
  obtain ⟨h₁, h₂, h₃⟩ := h q
  obtain ⟨h₁', h₂', h₃'⟩ := h' q
  cases hB : mapLookup B q with
  | none => rw [h₁ hB, h₁' hB]
  | some y =>
    cases hA : mapLookup A q with
    | none => rw [h₂ y hB hA, h₂' y hB hA]
    | some x =>
      obtain ⟨u, ru⟩ := calls q x y hA hB
      rw [h₃ x y u hA hB ru, h₃' x y u hA hB ru]

/-- Merges look up the merged values other than the dynamic part. -/
theorem mergeR_rmDyn {A B U : List (Term × Term)} (h : MergeR f A B U) : MergeR f (rmDyn A) (rmDyn B) (rmDyn U) := by
  intro q
  simp only [lookup_rmDyn]
  by_cases e : compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") = .eq
  · simp [e]
  · simp only [e, ite_false]; exact h q

end

theorem lower_static {X : List (Term × Term)} (h : mapLookup X (.atom "dynamic") = none) : lower (.map X) = .map X := by
  simp [lower, rmDyn_static h]

theorem upper_static {X : List (Term × Term)} (h : mapLookup X (.atom "dynamic") = none) : upper (.map X) = .map X := by
  simp [upper, h]

/-- Aligned maps hold the upper bound as their dynamic part. -/
theorem align_dyn (X : List (Term × Term)) : mapLookup (alignT X) (.atom "dynamic") = some (upper (.map X)) := by
  unfold alignT
  cases h : mapLookup X (.atom "dynamic") with
  | none => simp only; rw [mapLookup_append, h, upper_static h]; simp [mapLookup]
  | some w => simp [upper, h]

/-- Aligned maps look up the fields of the map other than the dynamic part. -/
theorem align_lookup (X : List (Term × Term)) {q : Term}
    (ne : compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") ≠ .eq) :
    mapLookup (alignT X) q = mapLookup (rmDyn X) q := by
  rw [← rmDyn_alignT X, lookup_rmDyn, ite_eq_right_iff.mpr (fun h => absurd h ne)]

theorem dyn_union_term_l (d : Dispatcher) (b f : Term) :
    Elixir.Module.Types.Descr.«dynamic_union/3» d (.atom "term") b f = .ok (.atom "term") := by
  unfold Elixir.Module.Types.Descr.«dynamic_union/3»; rfl

theorem dyn_union_term_r (d : Dispatcher) (A : List (Term × Term)) (f : Term) :
    Elixir.Module.Types.Descr.«dynamic_union/3» d (.map A) (.atom "term") f = .ok (.atom "term") := by
  unfold Elixir.Module.Types.Descr.«dynamic_union/3»; rfl

theorem dyn_union_maps (d : Dispatcher) (A B : List (Term × Term)) (f : Term) :
    Elixir.Module.Types.Descr.«dynamic_union/3» d (.map A) (.map B) f =
      Elixir.Module.Types.Descr.«symmetrical_merge/3» d (.map A) (.map B) f := by
  unfold Elixir.Module.Types.Descr.«dynamic_union/3»; simp

/-- The lookups of `I` intersect those of `A` and `B` with `f`, keeping the non-empty values. -/
def InterR (f : Term → Term → Term → Except Exception Term) (A B I : List (Term × Term)) : Prop :=
  ∀ q, (mapLookup A q = none → mapLookup I q = none) ∧ (mapLookup B q = none → mapLookup I q = none) ∧
    (∀ x y u, mapLookup A q = some x → mapLookup B q = some y → f q x y = .ok u →
      mapLookup I q = if kept (q, u) then some u else none)

section
variable {f : Term → Term → Term → Except Exception Term}

/-- Intersections of the same maps look up the same values. -/
theorem interR_lookup {A B I I' : List (Term × Term)} (h : InterR f A B I) (h' : InterR f A B I')
    (calls : ∀ q x y, mapLookup A q = some x → mapLookup B q = some y → ∃ u, f q x y = .ok u) (q : Term) :
    mapLookup I q = mapLookup I' q := by
  obtain ⟨h₁, h₂, h₃⟩ := h q
  obtain ⟨h₁', h₂', h₃'⟩ := h' q
  cases hA : mapLookup A q with
  | none => rw [h₁ hA, h₁' hA]
  | some x =>
    cases hB : mapLookup B q with
    | none => rw [h₂ hB, h₂' hB]
    | some y =>
      obtain ⟨u, ru⟩ := calls q x y hA hB
      rw [h₃ x y u hA hB ru, h₃' x y u hA hB ru]

/-- Intersections look up the intersected values other than the dynamic part. -/
theorem interR_rmDyn {A B I : List (Term × Term)} (h : InterR f A B I) : InterR f (rmDyn A) (rmDyn B) (rmDyn I) := by
  intro q
  simp only [lookup_rmDyn]
  by_cases e : compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") = .eq
  · simp [e]
  · simp only [e, ite_false]; exact h q

end

/-- Intersections of static maps intersect them field by field. -/
theorem inter_run_static (d : Dispatcher) {X Y : List (Term × Term)} (sX : mapLookup X (.atom "dynamic") = none)
    (sY : mapLookup Y (.atom "dynamic") = none) :
    Elixir.Module.Types.Descr.«bare_intersection/2» d (.map X) (.map Y) =
      Elixir.Module.Types.Descr.«symmetrical_intersection/3» d (.map X) (.map Y)
        (.function false "Elixir.Module.Types.Descr" "bare_intersection" 3 #[]) := by
  unfold Elixir.Module.Types.Descr.«bare_intersection/2»
  simp [getMapKeys_single, sX, sY]

/-- The dynamic part of an intersection: dropped when empty. -/
theorem bare_inter_dyn_of (d : Dispatcher) {x y c : Term}
    (run : Elixir.Module.Types.Descr.«dynamic_intersection/3» d x y
      (.function false "Elixir.Module.Types.Descr" "bare_intersection" 3 #[]) = .ok c)
    (hc : c = .atom "term" ∨ ∃ C, c = .map C) :
    Elixir.Module.Types.Descr.«bare_intersection/3» d (.atom "dynamic") x y = .ok (dynZero c) := by
  unfold Elixir.Module.Types.Descr.«bare_intersection/3»
  rcases hc with rfl | ⟨C, rfl⟩
  · have c : Term.compare (Term.fuel (.atom "term") (.map [])) (.atom "term") (.map []) ≠ .eq := by
      rw [compare_step]; simp [Compare.compareStep]
    simp [run, Erlang.erlang.«==/2», dynZero, c]
  · cases C <;> simp [run, Erlang.erlang.«==/2», dynZero]

/-- Intersections of the dynamic parts of gradual types intersect them as static types. -/
theorem dyn_inter_static (d : Dispatcher) {a b : Term}
    (ha : a = .atom "term" ∨ ∃ A, a = .map A ∧ mapLookup A (.atom "dynamic") = none)
    (hb : b = .atom "term" ∨ ∃ B, b = .map B ∧ mapLookup B (.atom "dynamic") = none) :
    Elixir.Module.Types.Descr.«dynamic_intersection/3» d a b
      (.function false "Elixir.Module.Types.Descr" "bare_intersection" 3 #[]) =
        Elixir.Module.Types.Descr.«bare_intersection/2» d a b := by
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · rw [inter_term_left]; unfold Elixir.Module.Types.Descr.«dynamic_intersection/3»; rfl
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · rw [inter_term_right]; unfold Elixir.Module.Types.Descr.«dynamic_intersection/3»; rfl
  unfold Elixir.Module.Types.Descr.«dynamic_intersection/3» Elixir.Module.Types.Descr.«bare_intersection/2»
  simp [getMapKeys_single, sA, sB]

/-- Differences of the static parts of gradual types subtract them as static types. -/
theorem dyn_diff_static (d : Dispatcher) {a b : Term}
    (ha : a = .atom "term" ∨ ∃ A, a = .map A ∧ mapLookup A (.atom "dynamic") = none)
    (hb : b = .atom "term" ∨ ∃ B, b = .map B ∧ mapLookup B (.atom "dynamic") = none) :
    Elixir.Module.Types.Descr.«dynamic_difference/3» d a b
      (.function false "Elixir.Module.Types.Descr" "bare_difference" 3 #[]) =
        Elixir.Module.Types.Descr.«bare_difference/2» d a b := by
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · have c : Term.compare (Term.fuel (.atom "term") (.map [])) (.atom "term") (.map []) ≠ .eq := by
      rw [compare_step]; simp [Compare.compareStep]
    rw [diff_term_right]
    unfold Elixir.Module.Types.Descr.«dynamic_difference/3»
    simp [Erlang.erlang.«==/2», c]
  by_cases nB : B = []
  · subst nB
    rw [diff_nil_r]
    unfold Elixir.Module.Types.Descr.«dynamic_difference/3»
    simp [Erlang.erlang.«==/2»]
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · obtain ⟨T, term, -⟩ := unfolded_term_fields
    rw [diff_term_dyn _ term nB sB]
    rw [Elixir.Module.Types.Descr.«dynamic_difference/3».eq_def, Elixir.Module.Types.Descr.«dynamic_difference/3».eq_def]
    simp [Erlang.erlang.«==/2», map_ne_none nB, unfold_term, term, unfold_map]
  · exact (diff_maps_dyn _ sA sB nB).symm

theorem hashD_put_dyn {N : Nat} {Lf : Term → Prop} {S : List (Term × Term)} {w : Term} (hS : HashD N Lf (.map S))
    (hw : HashD N Lf w) : HashD N Lf (.map (S ++ [(.atom "dynamic", w)])) := by
  refine hashD_map.mpr fun e me => ?_
  rcases List.mem_append.mp me with h | h
  · exact hashD_map.mp hS e h
  · simp only [List.mem_singleton] at h
    subst h
    exact ⟨.atom _, hw, keyB_atom⟩

section
variable {Nd L : List Term} {N d K : Nat}

theorem GG.hash {a : Term} (ga : GG Nd L N d a) : HashD N (· ∈ L) a := by
  rcases ga with ⟨ha, -⟩ | ⟨X, Dy, rfl, -, -, -, -, h, -⟩
  · exact tda_hashD ha
  · exact h

/-- Static maps of the gradual types of a group are types with arrows. -/
theorem GG.static {X : List (Term × Term)} (ga : GG Nd L N d (.map X)) (h : mapLookup X (.atom "dynamic") = none) :
    TDA Nd L N d (.map X) := by
  rcases ga with ⟨ha, -⟩ | ⟨X', Dy, e, hD, -⟩
  · exact ha
  · cases e; rw [h] at hD; cases hD

/-- The bounds of the gradual types of a group are the top type or maps. -/
theorem GG.lo_shape {a : Term} (ga : GG Nd L N d a) : lower a = .atom "term" ∨ ∃ A, lower a = .map A := by
  rcases ga.shape with rfl | ⟨X, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩

theorem GG.up_shape {a : Term} (ga : GG Nd L N d a) : upper a = .atom "term" ∨ ∃ A, upper a = .map A := by
  rcases ga with ⟨-, rfl | ⟨A, rfl, sA⟩⟩ | ⟨X, Dy, rfl, hD, -, -, -, -, sh⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨A, upper_static sA⟩
  · rw [upper_dyn hD]; exact sh

theorem gg_term : GG Nd L N d (.atom "term") := Or.inl ⟨tda_term d, Or.inl rfl⟩

variable (pk : GPkg Nd L N d K)
include pk

theorem g_descr {X : List (Term × Term)} (h : TDA Nd L N d (.map X)) :
    DescrC (FunA (TDA Nd L N d)) (TField (TDA Nd L N d)) (LF (TDA Nd L N d)) (MField (TDA Nd L N d)) X := by
  rcases pk.gc.cases h with h | mn | ⟨M, e, sM⟩
  · cases h
  · exact absurd mn (map_notin pk.gc X)
  · cases e; exact sM

theorem g_union_calls {A B : List (Term × Term)}
    (sA : DescrC (FunA (TDA Nd L N d)) (TField (TDA Nd L N d)) (LF (TDA Nd L N d)) (MField (TDA Nd L N d)) A)
    (sB : DescrC (FunA (TDA Nd L N d)) (TField (TDA Nd L N d)) (LF (TDA Nd L N d)) (MField (TDA Nd L N d)) B)
    {k : Nat} (hk : 2 ≤ k) : ∀ q x y, mapLookup A q = some x → mapLookup B q = some y →
      ∃ u, Elixir.Module.Types.Descr.«bare_union/3» (D k) q x y = .ok u := by
  intro q x y hx hy
  obtain ⟨name, -, rfl⟩ := sA.keys q (by simp [hx])
  obtain ⟨u, run, -⟩ := fieldC_union (FV := FVal (TDA Nd L N d) (gdw (TDA Nd L N d) Nd nodeExp))
    (groupOps pk.gc 1) pk.gc.fn.ops hk (sA.fields name x hx) (sB.fields name y hy)
  exact ⟨u, run⟩

/-- Unions of maps of the types with arrows of a group, with their lookups. -/
theorem g_union_maps {A B : List (Term × Term)} (hA : TDA Nd L N d (.map A)) (hB : TDA Nd L N d (.map B)) {k : Nat}
    (hk : K + 2 ≤ k) :
    ∃ U, Elixir.Module.Types.Descr.«bare_union/2» (D (k + 1)) (.map A) (.map B) = .ok (.map U) ∧
      MergeR (Elixir.Module.Types.Descr.«bare_union/3» (D k)) A B U ∧ TDA Nd L N d (.map U) ∧
      ∀ w, GDen Nd L N d (.map U) w ↔ GDen Nd L N d (.map A) w ∨ GDen Nd L N d (.map B) w := by
  have hK := pk.gc.hK
  have sA := g_descr pk hA
  have sB := g_descr pk hB
  obtain ⟨U, run, look⟩ := union_any k A B sA.static sB.static
    (fun q h => let ⟨n, _, e⟩ := sB.keys q h; ⟨n, e⟩) (g_union_calls pk sA sB (by omega))
  obtain ⟨c, hc, run', sem⟩ := eld_union pk.gc hA hB
  have e := (run' (k + 1) (by omega)).symm.trans run
  cases e
  exact ⟨U, run, look, hc, sem⟩

/-- Unions of the dynamic parts of gradual types of a group: the top type or a map looking up as the union of the
dynamic parts. -/
theorem g_dyn_union {a b : Term} (ha : TDA Nd L N d a) (hb : TDA Nd L N d b)
    (sa : a = .atom "term" ∨ ∃ A, a = .map A) (sb : b = .atom "term" ∨ ∃ B, b = .map B) {k : Nat} (hk : K + 2 ≤ k) :
    ∃ u c, Elixir.Module.Types.Descr.«dynamic_union/3» (D (k + 1)) a b
        (.function false "Elixir.Module.Types.Descr" "bare_union" 3 #[]) = .ok u ∧
      Elixir.Module.Types.Descr.«bare_union/2» (D (k + 1)) a b = .ok c ∧ TDA Nd L N d c ∧
      (∀ w, GDen Nd L N d c w ↔ GDen Nd L N d a w ∨ GDen Nd L N d b w) ∧
      ((u = .atom "term" ∧ c = .atom "term") ∨ ∃ V C, u = .map V ∧ c = .map C ∧ ∀ q, mapLookup V q = mapLookup C q) := by
  have hK := pk.gc.hK
  obtain ⟨c, hc, run, sem⟩ := eld_union pk.gc ha hb
  rcases sa with rfl | ⟨A, rfl⟩
  · exact ⟨_, _, dyn_union_term_l _ _ _, run _ (by omega), hc, sem, Or.inl ⟨rfl, by
      have := (run (k + 1) (by omega)).symm.trans (union_term_l _ _); cases this; rfl⟩⟩
  rcases sb with rfl | ⟨B, rfl⟩
  · exact ⟨_, _, dyn_union_term_r _ _ _, run _ (by omega), hc, sem, Or.inl ⟨rfl, by
      have := (run (k + 1) (by omega)).symm.trans (union_term_r _ _); cases this; rfl⟩⟩
  have sA := g_descr pk ha
  have sB := g_descr pk hb
  have calls := g_union_calls pk sA sB (k := k) (by omega)
  obtain ⟨V, rV, lV⟩ := merge_gen (D (k + 1)) "Elixir.Module.Types.Descr" "bare_union" #[]
    (Elixir.Module.Types.Descr.«bare_union/3» (D k))
    (fun q v₁ v₂ => Erlang.program.«Elixir.Module.Types.Descr:bare_union/3».pure k q v₁ v₂) A B
    (fun q h => let ⟨n, _, e⟩ := sB.keys q h; ⟨n, e⟩) calls
  obtain ⟨U, rU, lU, -, -⟩ := g_union_maps pk ha hb hk
  have e := (run (k + 1) (by omega)).symm.trans rU
  cases e
  exact ⟨_, _, by rw [dyn_union_maps]; exact rV, rU, hc, sem,
    Or.inr ⟨V, U, rfl, rfl, mergeR_lookup lV lU calls⟩⟩


/-- Plain unions of gradual types of a group unite both bounds. -/
theorem gg_union {a b : Term} (ga : GG Nd L N d a) (gb : GG Nd L N d b) {m : Nat} (hm : K + 4 ≤ m) :
    ∃ c, Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c ∧ GG Nd L N d c ∧
      (∀ w, GDen Nd L N d (lower c) w ↔ GDen Nd L N d (lower a) w ∨ GDen Nd L N d (lower b) w) ∧
      (∀ w, GDen Nd L N d (upper c) w ↔ GDen Nd L N d (upper a) w ∨ GDen Nd L N d (upper b) w) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hK := pk.gc.hK
  have tt := fun w => (tyBase pk.gc).den_term w
  have nn := fun w => gdw_none pk.gc w
  rcases ga.shape with rfl | ⟨X, rfl⟩
  · exact ⟨_, union_term_l _ _, gg_term, fun w => ⟨fun _ => Or.inl (tt w), fun _ => tt w⟩,
      fun w => ⟨fun _ => Or.inl (tt w), fun _ => tt w⟩⟩
  rcases gb.shape with rfl | ⟨Y, rfl⟩
  · exact ⟨_, union_term_r _ _, gg_term, fun w => ⟨fun _ => Or.inr (tt w), fun _ => tt w⟩,
      fun w => ⟨fun _ => Or.inr (tt w), fun _ => tt w⟩⟩
  by_cases nX : X = []
  · subst nX
    exact ⟨_, union_nil_l _ _, gb, fun w => ⟨Or.inr, fun h => h.elim (fun h => absurd h (nn w)) id⟩,
      fun w => ⟨Or.inr, fun h => h.elim (fun h => absurd h (nn w)) id⟩⟩
  by_cases nY : Y = []
  · subst nY
    exact ⟨_, union_nil_r _ _, ga, fun w => ⟨Or.inl, fun h => h.elim id (fun h => absurd h (nn w))⟩,
      fun w => ⟨Or.inl, fun h => h.elim id (fun h => absurd h (nn w))⟩⟩
  by_cases st : mapLookup X (.atom "dynamic") = none ∧ mapLookup Y (.atom "dynamic") = none
  · obtain ⟨U, run, -, hU, sem⟩ := g_union_maps pk (ga.static st.1) (gb.static st.2) (k := k + 1) (by omega)
    have sU := g_static pk hU U rfl
    rw [lower_static st.1, lower_static st.2, upper_static st.1, upper_static st.2]
    exact ⟨_, run, Or.inl ⟨hU, Or.inr ⟨U, rfl, sU⟩⟩, by rw [lower_static sU]; exact sem,
      by rw [upper_static sU]; exact sem⟩
  have g : (mapLookup X (.atom "dynamic")).isSome ∨ (mapLookup Y (.atom "dynamic")).isSome := by
    cases hX : mapLookup X (.atom "dynamic") <;> cases hY : mapLookup Y (.atom "dynamic") <;> simp_all
  have lX : TDA Nd L N d (.map (rmDyn X)) := ga.lo
  have lY : TDA Nd L N d (.map (rmDyn Y)) := gb.lo
  have uX := ga.up
  have uY := gb.up
  have sX := g_descr pk lX
  have sY := g_descr pk lY
  have calls : ∀ q x y, mapLookup (alignT X) q = some x → mapLookup (alignT Y) q = some y →
      ∃ u, Elixir.Module.Types.Descr.«bare_union/3» (D (k + 1)) q x y = .ok u := by
    intro q x y hx hy
    by_cases e : compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") = .eq
    · obtain rfl := (compareExact_eq_atom q _).mp e
      rw [align_dyn] at hx hy; cases hx; cases hy
      obtain ⟨u, -, ru, -⟩ := g_dyn_union pk uX uY ga.up_shape gb.up_shape (k := k) (by omega)
      exact ⟨u, by rw [bare_union_dyn]; exact ru⟩
    · rw [align_lookup X e] at hx; rw [align_lookup Y e] at hy
      exact g_union_calls pk sX sY (by omega) q x y hx hy
  have keysY : ∀ q, (mapLookup (alignT Y) q).isSome → ∃ n, q = .atom n := by
    intro q h
    by_cases e : compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") = .eq
    · exact ⟨"dynamic", (compareExact_eq_atom q _).mp e⟩
    · rw [align_lookup Y e] at h; obtain ⟨n, -, e'⟩ := sY.keys q h; exact ⟨n, e'⟩
  obtain ⟨U, rU, lU⟩ := merge_gen (D (k + 2)) "Elixir.Module.Types.Descr" "bare_union" #[]
    (Elixir.Module.Types.Descr.«bare_union/3» (D (k + 1)))
    (fun q v₁ v₂ => Erlang.program.«Elixir.Module.Types.Descr:bare_union/3».pure (k + 1) q v₁ v₂)
    (alignT X) (alignT Y) keysY calls
  have run : Elixir.Module.Types.Descr.«bare_union/2» (D (k + 2)) (.map X) (.map Y) = .ok (.map U) :=
    (union_run_grad _ nX nY g).trans rU
  have hU : HashD N (· ∈ L) (.map U) :=
    retD_iff.mp (bare_maps_hashD (Lf := (· ∈ L)) pk.hN pk.leaf (k + 2) ga.hash gb.hash).1 _ run
  -- the static part looks up as the union of the static parts
  obtain ⟨Ul, -, lUl, hUl, sUl⟩ := g_union_maps pk lX lY (k := k + 1) (by omega)
  have lookL : ∀ q, mapLookup (rmDyn U) q = mapLookup Ul q := by
    have m₁ := mergeR_rmDyn lU
    rw [rmDyn_alignT, rmDyn_alignT] at m₁
    exact mergeR_lookup m₁ lUl (g_union_calls pk sX sY (by omega))
  have tL := tda_lookup_congr (map_notin pk.gc) hUl lookL (hashD_rmDyn hU)
  have eL : ∀ w, GDen Nd L N d (.map (rmDyn U)) w ↔ GDen Nd L N d (.map Ul) w := gdw_lookup_congr pk.gc lookL
  -- the dynamic part looks up as the union of the dynamic parts
  obtain ⟨Du, Cu, rDu, -, hCu, sCu, shp⟩ := g_dyn_union pk uX uY ga.up_shape gb.up_shape (k := k) (by omega)
  have dU : mapLookup U (.atom "dynamic") = some Du :=
    (lU _).2.2 _ _ _ (align_dyn X) (align_dyn Y) (by rw [bare_union_dyn]; exact rDu)
  have hDu := hashD_of_lookup hU dU
  have tDu : TDA Nd L N d Du ∧ (∀ w, GDen Nd L N d Du w ↔ GDen Nd L N d Cu w) ∧
      (Du = .atom "term" ∨ ∃ B, Du = .map B) := by
    rcases shp with ⟨rfl, rfl⟩ | ⟨V, C, rfl, rfl, e⟩
    · exact ⟨hCu, fun _ => Iff.rfl, Or.inl rfl⟩
    · exact ⟨tda_lookup_congr (map_notin pk.gc) hCu e hDu, gdw_lookup_congr pk.gc e, Or.inr ⟨V, rfl⟩⟩
  have lo : ∀ w, GDen Nd L N d (lower (.map U)) w ↔
      GDen Nd L N d (lower (.map X)) w ∨ GDen Nd L N d (lower (.map Y)) w := fun w => (eL w).trans (sUl w)
  have up : ∀ w, GDen Nd L N d (upper (.map U)) w ↔
      GDen Nd L N d (upper (.map X)) w ∨ GDen Nd L N d (upper (.map Y)) w := fun w => by
    rw [upper_dyn dU]; exact (tDu.2.1 w).trans (sCu w)
  refine ⟨_, run, Or.inr ⟨U, Du, rfl, dU, tL, tDu.1, fun w h => ?_, hU, tDu.2.2⟩, lo, up⟩
  have := (up w).mpr (((lo w).mp h).imp (ga.inv w) (gb.inv w))
  rwa [upper_dyn dU] at this


theorem g_inter_calls {A B : List (Term × Term)}
    (sA : DescrC (FunA (TDA Nd L N d)) (TField (TDA Nd L N d)) (LF (TDA Nd L N d)) (MField (TDA Nd L N d)) A)
    (sB : DescrC (FunA (TDA Nd L N d)) (TField (TDA Nd L N d)) (LF (TDA Nd L N d)) (MField (TDA Nd L N d)) B)
    {k : Nat} (hk : 2 ≤ k) : ∀ q x y, mapLookup A q = some x → mapLookup B q = some y →
      ∃ u, Elixir.Module.Types.Descr.«bare_intersection/3» (D k) q x y = .ok u := by
  intro q x y hx hy
  obtain ⟨name, -, rfl⟩ := sA.keys q (by simp [hx])
  obtain ⟨u, run, -⟩ := fieldC_inter (FV := FVal (TDA Nd L N d) (gdw (TDA Nd L N d) Nd nodeExp))
    (groupOps pk.gc 1) pk.gc.fn.ops hk (sA.fields name x hx) (sB.fields name y hy)
  exact ⟨u, run⟩

/-- Intersections of maps of the types with arrows of a group, with their lookups. -/
theorem g_inter_maps {A B : List (Term × Term)} (hA : TDA Nd L N d (.map A)) (hB : TDA Nd L N d (.map B)) {k : Nat}
    (hk : K + 2 ≤ k) :
    ∃ I, Elixir.Module.Types.Descr.«bare_intersection/2» (D (k + 1)) (.map A) (.map B) = .ok (.map I) ∧
      InterR (Elixir.Module.Types.Descr.«bare_intersection/3» (D k)) A B I ∧ TDA Nd L N d (.map I) ∧
      ∀ w, GDen Nd L N d (.map I) w ↔ GDen Nd L N d (.map A) w ∧ GDen Nd L N d (.map B) w := by
  have hK := pk.gc.hK
  have sA := g_descr pk hA
  have sB := g_descr pk hB
  obtain ⟨I, run, look⟩ := intersect_gen k "Elixir.Module.Types.Descr" "bare_intersection" #[]
    (Elixir.Module.Types.Descr.«bare_intersection/3» (D k))
    (fun q v₁ v₂ => Erlang.program.«Elixir.Module.Types.Descr:bare_intersection/3».pure k q v₁ v₂) A B
    (fun q h => let ⟨n, _, e⟩ := sA.keys q h; ⟨n, e⟩) (g_inter_calls pk sA sB (by omega))
  rw [← inter_run_static _ sA.static sB.static] at run
  obtain ⟨c, hc, run', sem⟩ := eld_inter pk.gc hA hB
  have e := (run' (k + 1) (by omega)).symm.trans run
  cases e
  exact ⟨I, run, look, hc, sem⟩

/-- Plain intersections of gradual types of a group intersect both bounds. -/
theorem gg_inter {a b : Term} (ga : GG Nd L N d a) (gb : GG Nd L N d b) {m : Nat} (hm : K + 4 ≤ m) :
    ∃ c, Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c ∧ GG Nd L N d c ∧
      (∀ w, GDen Nd L N d (lower c) w ↔ GDen Nd L N d (lower a) w ∧ GDen Nd L N d (lower b) w) ∧
      (∀ w, GDen Nd L N d (upper c) w ↔ GDen Nd L N d (upper a) w ∧ GDen Nd L N d (upper b) w) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hK := pk.gc.hK
  have tt := fun w => (tyBase pk.gc).den_term w
  have nn := fun w => gdw_none pk.gc w
  rcases ga.shape with rfl | ⟨X, rfl⟩
  · exact ⟨_, inter_term_left _ _, gb, fun w => ⟨fun h => ⟨tt w, h⟩, And.right⟩,
      fun w => ⟨fun h => ⟨tt w, h⟩, And.right⟩⟩
  rcases gb.shape with rfl | ⟨Y, rfl⟩
  · exact ⟨_, inter_term_right _ _, ga, fun w => ⟨fun h => ⟨h, tt w⟩, And.left⟩,
      fun w => ⟨fun h => ⟨h, tt w⟩, And.left⟩⟩
  by_cases st : mapLookup X (.atom "dynamic") = none ∧ mapLookup Y (.atom "dynamic") = none
  · obtain ⟨I, run, -, hI, sem⟩ := g_inter_maps pk (ga.static st.1) (gb.static st.2) (k := k + 1) (by omega)
    have sI := g_static pk hI I rfl
    rw [lower_static st.1, lower_static st.2, upper_static st.1, upper_static st.2]
    exact ⟨_, run, Or.inl ⟨hI, Or.inr ⟨I, rfl, sI⟩⟩, by rw [lower_static sI]; exact sem,
      by rw [upper_static sI]; exact sem⟩
  have g : (mapLookup X (.atom "dynamic")).isSome ∨ (mapLookup Y (.atom "dynamic")).isSome := by
    cases hX : mapLookup X (.atom "dynamic") <;> cases hY : mapLookup Y (.atom "dynamic") <;> simp_all
  have lX : TDA Nd L N d (.map (rmDyn X)) := ga.lo
  have lY : TDA Nd L N d (.map (rmDyn Y)) := gb.lo
  have uX := ga.up
  have uY := gb.up
  have sX := g_descr pk lX
  have sY := g_descr pk lY
  have stat : ∀ {c}, TDA Nd L N d c → (c = .atom "term" ∨ ∃ A, c = .map A) →
      c = .atom "term" ∨ ∃ A, c = .map A ∧ mapLookup A (.atom "dynamic") = none := by
    intro c hc sh
    rcases sh with rfl | ⟨A, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨A, rfl, g_static pk hc A rfl⟩
  -- the dynamic part is the intersection of the dynamic parts
  obtain ⟨Di, hDi, rDi, sDi⟩ := eld_inter pk.gc uX uY
  have rDi' : Elixir.Module.Types.Descr.«dynamic_intersection/3» (D (k + 1)) (upper (.map X)) (upper (.map Y))
      (.function false "Elixir.Module.Types.Descr" "bare_intersection" 3 #[]) = .ok Di := by
    rw [dyn_inter_static _ (stat uX ga.up_shape) (stat uY gb.up_shape)]; exact rDi _ (by omega)
  have shDi : Di = .atom "term" ∨ ∃ C, Di = .map C := by
    have r := rDi (k + 1) (by omega)
    rcases ga.up_shape with e | ⟨P, e⟩
    · rw [e, inter_term_left] at r; cases r
      exact gb.up_shape
    rcases gb.up_shape with e' | ⟨Q, e'⟩
    · rw [e', inter_term_right] at r; cases r
      exact Or.inr ⟨P, e⟩
    rw [e] at uX; rw [e'] at uY
    obtain ⟨C, rC, -⟩ := g_inter_maps pk uX uY (k := k) (by omega)
    rw [e, e', rC] at r; cases r
    exact Or.inr ⟨C, rfl⟩
  have calls : ∀ q x y, mapLookup (alignT X) q = some x → mapLookup (alignT Y) q = some y →
      ∃ u, Elixir.Module.Types.Descr.«bare_intersection/3» (D (k + 1)) q x y = .ok u := by
    intro q x y hx hy
    by_cases e : compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") = .eq
    · obtain rfl := (compareExact_eq_atom q _).mp e
      rw [align_dyn] at hx hy; cases hx; cases hy
      exact ⟨_, bare_inter_dyn_of _ rDi' shDi⟩
    · rw [align_lookup X e] at hx; rw [align_lookup Y e] at hy
      exact g_inter_calls pk sX sY (by omega) q x y hx hy
  have keysX : ∀ q, (mapLookup (alignT X) q).isSome → ∃ n, q = .atom n := by
    intro q h
    by_cases e : compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") = .eq
    · exact ⟨"dynamic", (compareExact_eq_atom q _).mp e⟩
    · rw [align_lookup X e] at h; obtain ⟨n, -, e'⟩ := sX.keys q h; exact ⟨n, e'⟩
  obtain ⟨I, rI, lI⟩ := intersect_gen (k + 1) "Elixir.Module.Types.Descr" "bare_intersection" #[]
    (Elixir.Module.Types.Descr.«bare_intersection/3» (D (k + 1)))
    (fun q v₁ v₂ => Erlang.program.«Elixir.Module.Types.Descr:bare_intersection/3».pure (k + 1) q v₁ v₂)
    (alignT X) (alignT Y) keysX calls
  have run : Elixir.Module.Types.Descr.«bare_intersection/2» (D (k + 2)) (.map X) (.map Y) = .ok (.map I) :=
    (inter_run_grad _ g).trans rI
  have hI : HashD N (· ∈ L) (.map I) :=
    retD_iff.mp (bare_maps_hashD (Lf := (· ∈ L)) pk.hN pk.leaf (k + 2) ga.hash gb.hash).2.1 _ run
  -- the static part looks up as the intersection of the static parts
  obtain ⟨Il, -, lIl, hIl, sIl⟩ := g_inter_maps pk lX lY (k := k + 1) (by omega)
  have lookL : ∀ q, mapLookup (rmDyn I) q = mapLookup Il q := by
    have m₁ := interR_rmDyn lI
    rw [rmDyn_alignT, rmDyn_alignT] at m₁
    exact interR_lookup m₁ lIl (g_inter_calls pk sX sY (by omega))
  have tL := tda_lookup_congr (map_notin pk.gc) hIl lookL (hashD_rmDyn hI)
  have eL : ∀ w, GDen Nd L N d (.map (rmDyn I)) w ↔ GDen Nd L N d (.map Il) w := gdw_lookup_congr pk.gc lookL
  have lo : ∀ w, GDen Nd L N d (lower (.map I)) w ↔
      GDen Nd L N d (lower (.map X)) w ∧ GDen Nd L N d (lower (.map Y)) w := fun w => (eL w).trans (sIl w)
  have dI := (lI _).2.2 _ _ _ (align_dyn X) (align_dyn Y) (bare_inter_dyn_of _ rDi' shDi)
  by_cases z : Di = .map []
  · -- the dynamic parts do not meet, so the result is static and empty
    subst z
    have none : mapLookup I (.atom "dynamic") = none := by rw [dI]; simp [dynZero, kept]
    have empty : ∀ w, ¬(GDen Nd L N d (upper (.map X)) w ∧ GDen Nd L N d (upper (.map Y)) w) := fun w h =>
      nn w ((sDi w).mpr h)
    have lo' := lo
    rw [lower_static none] at lo'
    refine ⟨_, run, Or.inl ⟨by rw [← rmDyn_static none]; exact tL, Or.inr ⟨I, rfl, none⟩⟩, lo, fun w => ?_⟩
    rw [upper_static none, lo']
    exact ⟨fun h => absurd ⟨ga.inv w h.1, gb.inv w h.2⟩ (empty w), fun h => absurd h (empty w)⟩
  · have kD : dynZero Di = Di := by
      rcases shDi with rfl | ⟨C, rfl⟩
      · rfl
      · cases C
        · exact absurd rfl z
        · rfl
    have keep : kept (.atom "dynamic", Di) = Bool.true := by
      rcases shDi with rfl | ⟨C, rfl⟩ <;> simp [kept]
    have hD : mapLookup I (.atom "dynamic") = some Di := by rw [dI, kD]; simp [keep]
    have up : ∀ w, GDen Nd L N d (upper (.map I)) w ↔
        GDen Nd L N d (upper (.map X)) w ∧ GDen Nd L N d (upper (.map Y)) w := fun w => by
      rw [upper_dyn hD]; exact sDi w
    refine ⟨_, run, Or.inr ⟨I, Di, rfl, hD, tL, hDi, fun w h => ?_, hI, shDi⟩, lo, up⟩
    have := (up w).mpr (((lo w).mp h).imp (ga.inv w) (gb.inv w))
    rwa [upper_dyn hD] at this


/-- Differences of types with arrows of a group that are the top type or maps are the top type or maps. -/
theorem g_diff_shape {a b c : Term} (ha : TDA Nd L N d a) (hb : TDA Nd L N d b)
    (sa : a = .atom "term" ∨ ∃ A, a = .map A)
    (run : ∀ m, K + 3 ≤ m → Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c) :
    c = .atom "term" ∨ ∃ C, c = .map C := by
  have hK := pk.gc.hK
  have unf : ∀ {x}, TDA Nd L N d x → x ≠ .atom "term" →
      UnfC (FunA (TDA Nd L N d)) (TDA Nd L N d) x := fun hx nt =>
    let ⟨A, uA, sA, _⟩ := eld_unf pk.gc hx nt; ⟨A, uA, sA⟩
  rcases closed_diff (K := K + 3) (tda_term d) (fun h => (tyBase pk.gc).shape h) pk.gc.fn.ops funA_top
    (by omega) (unf ha) (unf hb) run with rfl | rfl | ⟨C, rfl, -⟩
  · exact sa
  · exact Or.inl rfl
  · exact Or.inr ⟨C, rfl⟩

/-- Putting a dynamic part that includes the static one: a gradual type of a group with these bounds. -/
theorem g_put_dyn {sp dp : Term} (hs : TDA Nd L N d sp) (hd : TDA Nd L N d dp)
    (ss : sp = .atom "term" ∨ ∃ S, sp = .map S) (sd : dp = .atom "term" ∨ ∃ B, dp = .map B)
    (inv : GSub Nd L N d sp dp) :
    ∃ c, Elixir.Module.Types.Descr.«put_dynamic/2» sp dp = .ok c ∧ GG Nd L N d c ∧
      (∀ w, GDen Nd L N d (lower c) w ↔ GDen Nd L N d sp w) ∧ (∀ w, GDen Nd L N d (upper c) w ↔ GDen Nd L N d dp w) := by
  have tt := fun w => (tyBase pk.gc).den_term w
  rcases ss with rfl | ⟨S, rfl⟩
  · exact ⟨_, by unfold Elixir.Module.Types.Descr.«put_dynamic/2»; rfl, gg_term, fun w => Iff.rfl,
      fun w => ⟨fun _ => inv w (tt w), fun _ => tt w⟩⟩
  have st := g_static pk hs S rfl
  have gS : GG Nd L N d (.map S) := Or.inl ⟨hs, Or.inr ⟨S, rfl, st⟩⟩
  by_cases e₁ : Term.compare (Term.fuel (.map S) dp) (.map S) dp = .eq
  · refine ⟨_, ?_, gS, fun w => by rw [lower_static st], fun w => by rw [upper_static st]; exact g_resp pk hs hd e₁ w⟩
    unfold Elixir.Module.Types.Descr.«put_dynamic/2»
    simp [Erlang.erlang.«==/2», e₁]
  by_cases e₂ : Term.compare (Term.fuel dp (.map [])) dp (.map []) = .eq
  · have none : ∀ w, ¬GDen Nd L N d dp w := fun w h => gdw_none pk.gc w ((g_resp pk hd pk.gc.ops.none e₂ w).mp h)
    refine ⟨_, ?_, Or.inl ⟨pk.gc.ops.none, Or.inr ⟨[], rfl, rfl⟩⟩,
      fun w => ⟨fun h => absurd h (gdw_none pk.gc w), fun h => absurd (inv w h) (none w)⟩,
      fun w => ⟨fun h => absurd h (gdw_none pk.gc w), fun h => absurd h (none w)⟩⟩
    unfold Elixir.Module.Types.Descr.«put_dynamic/2»
    simp [Erlang.erlang.«==/2», e₁, e₂]
  have hD : mapLookup (S ++ [(.atom "dynamic", dp)]) (.atom "dynamic") = some dp := by
    rw [mapLookup_append, st]; simp [mapLookup]
  have eS : rmDyn (S ++ [(.atom "dynamic", dp)]) = S := by rw [rmDyn_append_dyn, rmDyn_static st]
  refine ⟨_, ?_, Or.inr ⟨_, dp, rfl, hD, by rw [eS]; exact hs, hd, by rw [eS]; exact inv,
    hashD_put_dyn (tda_hashD hs) (tda_hashD hd), sd⟩, fun w => by simp only [lower]; rw [eS],
    fun w => by rw [upper_dyn hD]⟩
  unfold Elixir.Module.Types.Descr.«put_dynamic/2»
  simp [Erlang.erlang.«==/2», e₁, e₂, Erlang.maps.«put/3», mapPut_of_lookup_none st]

/-- Plain differences of gradual types of a group subtract the upper bound of the second type from the lower bound of
the first, and the lower bound of the second from the upper bound of the first. -/
theorem gg_diff {a b : Term} (ga : GG Nd L N d a) (gb : GG Nd L N d b) {m : Nat} (hm : K + 4 ≤ m) :
    ∃ c, Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c ∧ GG Nd L N d c ∧
      (∀ w, GDen Nd L N d (lower c) w ↔ GDen Nd L N d (lower a) w ∧ ¬GDen Nd L N d (upper b) w) ∧
      (∀ w, GDen Nd L N d (upper c) w ↔ GDen Nd L N d (upper a) w ∧ ¬GDen Nd L N d (lower b) w) := by
  have hK := pk.gc.hK
  have tt := fun w => (tyBase pk.gc).den_term w
  have nn := fun w => gdw_none pk.gc w
  have stat : ∀ {c}, TDA Nd L N d c → (c = .atom "term" ∨ ∃ A, c = .map A) →
      c = .atom "term" ∨ ∃ A, c = .map A ∧ mapLookup A (.atom "dynamic") = none := by
    intro c hc sh
    rcases sh with rfl | ⟨A, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨A, rfl, g_static pk hc A rfl⟩
  rcases gb.shape with rfl | ⟨Y, rfl⟩
  · exact ⟨_, diff_term_right _ _, Or.inl ⟨pk.gc.ops.none, Or.inr ⟨[], rfl, rfl⟩⟩,
      fun w => ⟨fun h => absurd h (nn w), fun h => absurd (tt w) h.2⟩,
      fun w => ⟨fun h => absurd h (nn w), fun h => absurd (tt w) h.2⟩⟩
  by_cases nY : Y = []
  · subst nY
    exact ⟨a, diff_nil_r _ _, ga, fun w => ⟨fun h => ⟨h, nn w⟩, And.left⟩, fun w => ⟨fun h => ⟨h, nn w⟩, And.left⟩⟩
  by_cases st : (a = .atom "term" ∨ ∃ X, a = .map X ∧ mapLookup X (.atom "dynamic") = none) ∧
      mapLookup Y (.atom "dynamic") = none
  · have ta : TDA Nd L N d a := by
      rcases st.1 with rfl | ⟨X, rfl, sX⟩
      · exact tda_term d
      · exact ga.static sX
    obtain ⟨c, hc, run, sem⟩ := eld_diff pk.gc ta (gb.static st.2)
    have la : lower a = a ∧ upper a = a := by
      rcases st.1 with rfl | ⟨X, rfl, sX⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨lower_static sX, upper_static sX⟩
    have sc := stat hc (g_diff_shape pk ta (gb.static st.2) ga.shape run)
    have lc : lower c = c ∧ upper c = c := by
      rcases sc with rfl | ⟨C, rfl, sC⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨lower_static sC, upper_static sC⟩
    refine ⟨c, run m (by omega), Or.inl ⟨hc, sc⟩, fun w => ?_, fun w => ?_⟩
    · rw [lc.1, la.1, upper_static st.2]; exact sem w
    · rw [lc.2, la.2, lower_static st.2]; exact sem w
  have g : (∃ X, a = .map X ∧ (mapLookup X (.atom "dynamic")).isSome) ∨ (mapLookup Y (.atom "dynamic")).isSome := by
    rcases ga.shape with rfl | ⟨X, rfl⟩
    · cases hY : mapLookup Y (.atom "dynamic")
      · exact absurd ⟨Or.inl rfl, hY⟩ st
      · exact Or.inr rfl
    · cases hX : mapLookup X (.atom "dynamic") <;> cases hY : mapLookup Y (.atom "dynamic")
      · exact absurd ⟨Or.inr ⟨X, rfl, hX⟩, hY⟩ st
      · exact Or.inr rfl
      · exact Or.inl ⟨X, rfl, by rw [hX]; rfl⟩
      · exact Or.inl ⟨X, rfl, by rw [hX]; rfl⟩
  have la := ga.lo
  have ua := ga.up
  have lb := gb.lo
  have ub := gb.up
  obtain ⟨dp, hdp, rdp, sdp⟩ := eld_diff pk.gc ua lb
  obtain ⟨sp, hsp, rsp, ssp⟩ := eld_diff pk.gc la ub
  obtain ⟨c, rc, gc, lc, uc⟩ := g_put_dyn pk hsp hdp (g_diff_shape pk la ub ga.lo_shape rsp)
    (g_diff_shape pk ua lb ga.up_shape rdp) fun w h => by
      have h' := (ssp w).mp h
      exact (sdp w).mpr ⟨ga.inv w h'.1, fun h'' => h'.2 (gb.inv w h'')⟩
  refine ⟨c, ?_, gc, fun w => (lc w).trans (ssp w), fun w => (uc w).trans (sdp w)⟩
  rw [diff_run_grad _ nY ga.shape g, dyn_diff_static _ (stat ua ga.up_shape) (stat lb gb.lo_shape),
    dyn_diff_static _ (stat la ga.lo_shape) (stat ub gb.up_shape), rdp m (by omega), rsp m (by omega)]
  simpa using rc

/-- Plain negations of gradual types of a group negate both bounds, crossing them. -/
theorem gg_neg {a : Term} (ga : GG Nd L N d a) {m : Nat} (hm : K + 4 ≤ m) :
    ∃ c, Elixir.Module.Types.Descr.«bare_negation/1» (D m) a = .ok c ∧ GG Nd L N d c ∧
      (∀ w, GDen Nd L N d (lower c) w ↔ ¬GDen Nd L N d (upper a) w) ∧
      (∀ w, GDen Nd L N d (upper c) w ↔ ¬GDen Nd L N d (lower a) w) := by
  have tt := fun w => (tyBase pk.gc).den_term w
  rcases ga.shape with rfl | ⟨X, rfl⟩
  · exact ⟨_, by unfold Elixir.Module.Types.Descr.«bare_negation/1»; rfl,
      Or.inl ⟨pk.gc.ops.none, Or.inr ⟨[], rfl, rfl⟩⟩,
      fun w => ⟨fun h => absurd h (gdw_none pk.gc w), fun h => absurd (tt w) h⟩,
      fun w => ⟨fun h => absurd h (gdw_none pk.gc w), fun h => absurd (tt w) h⟩⟩
  obtain ⟨c, run, gc, lc, uc⟩ := gg_diff pk gg_term ga hm
  exact ⟨c, by unfold Elixir.Module.Types.Descr.«bare_negation/1»; exact run, gc,
    fun w => (lc w).trans ⟨fun h => h.2, fun h => ⟨tt w, h⟩⟩, fun w => (uc w).trans ⟨fun h => h.2, fun h => ⟨tt w, h⟩⟩⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The lattice laws hold for the gradual types of every recursive group: plain unions and intersections unite and
intersect both bounds (`gg_union`, `gg_inter`), and the public checks compare the bounds exactly. -/

section
variable {Nd L : List Term} {N d K : Nat}

/-- Gradual types of a group have upper bounds. -/
theorem GG.ub {a : Term} (ga : GG Nd L N d a) : UB a := by
  rcases ga with ⟨-, rfl | ⟨A, rfl, sA⟩⟩ | ⟨X, Dy, rfl, hD, -, -, -, -, sh⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨A, rfl, fun Dy h => by rw [sA] at h; cases h⟩
  · exact Or.inr ⟨X, rfl, fun Dy' h => by rw [hD] at h; cases h; exact sh⟩

variable (pk : GPkg Nd L N d K)
include pk

/-- The shapes of the gradual types of a group: the top type, static maps, maps whose dynamic part is the top type,
and maps whose dynamic part is a static map. -/
theorem gg_cases {a : Term} (ga : GG Nd L N d a) :
    a = .atom "term" ∨ (∃ X, a = .map X ∧ mapLookup X (.atom "dynamic") = none) ∨
      (∃ X, a = .map X ∧ mapLookup X (.atom "dynamic") = some (.atom "term")) ∨
      ∃ X Y, a = .map X ∧ mapLookup X (.atom "dynamic") = some (.map Y) ∧ mapLookup Y (.atom "dynamic") = none := by
  rcases ga with ⟨-, rfl | ⟨A, rfl, sA⟩⟩ | ⟨X, Dy, rfl, hD, -, tD, -, -, sh⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨A, rfl, sA⟩)
  · rcases sh with rfl | ⟨B, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨X, rfl, hD⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨X, B, rfl, hD, g_static pk tD B rfl⟩))

/-- Emptiness of a gradual type of a group checks its dynamic part. -/
theorem gg_empty_upper (d' : Dispatcher) {a : Term} (ga : GG Nd L N d a) :
    Elixir.Module.Types.Descr.«empty?/1» d' a = Elixir.Module.Types.Descr.«empty?/1» d' (upper a) := by
  rcases gg_cases pk ga with rfl | ⟨X, rfl, h⟩ | ⟨X, rfl, h⟩ | ⟨X, Y, rfl, h, hY⟩
  · rfl
  · simp [upper, h]
  · simp only [upper, h, Option.getD_some, empty_map_seen]
    rw [Elixir.Module.Types.Descr.«empty_seen?/2».eq_def]
    simp [getMapKeys_single, h, Elixir.Module.Types.Descr.«empty?/1»]
  · simp only [upper, h, Option.getD_some, empty_map_seen]
    conv => lhs; rw [Elixir.Module.Types.Descr.«empty_seen?/2».eq_def]
    conv => rhs; rw [Elixir.Module.Types.Descr.«empty_seen?/2».eq_def]
    simp [getMapKeys_single, h, hY]

/-- Disjointness of gradual types of a group checks their dynamic parts. -/
theorem gg_disj_upper (d' : Dispatcher) {a b : Term} (ga : GG Nd L N d a) (gb : GG Nd L N d b) :
    Elixir.Module.Types.Descr.«disjoint?/2» d' a b =
      Elixir.Module.Types.Descr.«disjoint?/2» d' (upper a) (upper b) := by
  have ea := gg_empty_upper pk d' ga
  have eb := gg_empty_upper pk d' gb
  rcases gg_cases pk ga with rfl | ⟨X, rfl, h⟩ | ⟨X, rfl, h⟩ | ⟨X, X', rfl, h, h'⟩ <;>
    rcases gg_cases pk gb with rfl | ⟨Y, rfl, k⟩ | ⟨Y, rfl, k⟩ | ⟨Y, Y', rfl, k, k'⟩ <;>
    simp only [upper, Option.getD_some, Option.getD_none, *] at ea eb ⊢ <;>
    unfold Elixir.Module.Types.Descr.«disjoint?/2» <;>
    simp [getMapKeys_single, upper_term, *]

theorem gg_empty1 {a : Term} (ga : GG Nd L N d a) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«empty?/1» (D m) a = .ok (boolAtom (bp (∀ w, ¬GDen Nd L N d (upper a) w))) := by
  rw [gg_empty_upper pk _ ga]; exact g_empty1 pk ga.up hm

theorem gg_disj2 {a b : Term} (ga : GG Nd L N d a) (gb : GG Nd L N d b) {m : Nat} (hm : K + 3 ≤ m) :
    Elixir.Module.Types.Descr.«disjoint?/2» (D m) a b =
      .ok (boolAtom (bp (∀ w, GDen Nd L N d (upper a) w → GDen Nd L N d (upper b) w → False))) := by
  rw [gg_disj_upper pk _ ga gb]; exact g_disj2 pk ga.up gb.up hm

/-- Gradual types of a group with the same bounds are equal. -/
theorem gg_eq_true {a b : Term} (ga : GG Nd L N d a) (gb : GG Nd L N d b) {m : Nat} (hm : K ≤ m)
    (lo : ∀ w, GDen Nd L N d (lower a) w ↔ GDen Nd L N d (lower b) w)
    (up : ∀ w, GDen Nd L N d (upper a) w ↔ GDen Nd L N d (upper b) w) :
    Elixir.Module.Types.Descr.«equal?/2» (D m) a b = .ok (.atom "true") := by
  rw [gg_equal pk ga gb hm,
    bp_true.mpr (show GSub Nd L N d (lower a) (lower b) ∧ GSub Nd L N d (upper a) (upper b) from
      ⟨fun w => (lo w).mp, fun w => (up w).mp⟩),
    bp_true.mpr (show GSub Nd L N d (lower b) (lower a) ∧ GSub Nd L N d (upper b) (upper a) from
      ⟨fun w => (lo w).mpr, fun w => (up w).mpr⟩)]
  rfl

/-- Gradual types of a group are subtypes of others whose bounds include theirs. -/
theorem gg_sub_true {a b : Term} (ga : GG Nd L N d a) (gb : GG Nd L N d b) {m : Nat} (hm : K ≤ m)
    (lo : GSub Nd L N d (lower a) (lower b)) (up : GSub Nd L N d (upper a) (upper b)) :
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true") := by
  rw [gg_sub pk ga gb hm, bp_true.mpr ⟨lo, up⟩]; rfl

/-! The laws. -/

theorem gg_union_comm {a b : Term} (ga : GG Nd L N d a) (gb : GG Nd L N d b) {m : Nat} (hm : K + 4 ≤ m) :
    ∃ c₁ c₂, Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c₁ ∧
      Elixir.Module.Types.Descr.«bare_union/2» (D m) b a = .ok c₂ ∧
      Elixir.Module.Types.Descr.«equal?/2» (D m) c₁ c₂ = .ok (.atom "true") := by
  obtain ⟨c₁, r₁, g₁, l₁, u₁⟩ := gg_union pk ga gb hm
  obtain ⟨c₂, r₂, g₂, l₂, u₂⟩ := gg_union pk gb ga hm
  exact ⟨c₁, c₂, r₁, r₂, gg_eq_true pk g₁ g₂ (by omega) (fun w => by rw [l₁, l₂]; exact or_comm)
    (fun w => by rw [u₁, u₂]; exact or_comm)⟩

theorem gg_inter_comm {a b : Term} (ga : GG Nd L N d a) (gb : GG Nd L N d b) {m : Nat} (hm : K + 4 ≤ m) :
    ∃ c₁ c₂, Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c₁ ∧
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) b a = .ok c₂ ∧
      Elixir.Module.Types.Descr.«equal?/2» (D m) c₁ c₂ = .ok (.atom "true") := by
  obtain ⟨c₁, r₁, g₁, l₁, u₁⟩ := gg_inter pk ga gb hm
  obtain ⟨c₂, r₂, g₂, l₂, u₂⟩ := gg_inter pk gb ga hm
  exact ⟨c₁, c₂, r₁, r₂, gg_eq_true pk g₁ g₂ (by omega) (fun w => by rw [l₁, l₂]; exact and_comm)
    (fun w => by rw [u₁, u₂]; exact and_comm)⟩

theorem gg_union_assoc {a b c : Term} (ga : GG Nd L N d a) (gb : GG Nd L N d b) (gc : GG Nd L N d c) {m : Nat}
    (hm : K + 4 ≤ m) :
    ∃ c₁ c₂ c₃ c₄, Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c₁ ∧
      Elixir.Module.Types.Descr.«bare_union/2» (D m) c₁ c = .ok c₂ ∧
      Elixir.Module.Types.Descr.«bare_union/2» (D m) b c = .ok c₃ ∧
      Elixir.Module.Types.Descr.«bare_union/2» (D m) a c₃ = .ok c₄ ∧
      Elixir.Module.Types.Descr.«equal?/2» (D m) c₂ c₄ = .ok (.atom "true") := by
  obtain ⟨c₁, r₁, g₁, l₁, u₁⟩ := gg_union pk ga gb hm
  obtain ⟨c₂, r₂, g₂, l₂, u₂⟩ := gg_union pk g₁ gc hm
  obtain ⟨c₃, r₃, g₃, l₃, u₃⟩ := gg_union pk gb gc hm
  obtain ⟨c₄, r₄, g₄, l₄, u₄⟩ := gg_union pk ga g₃ hm
  exact ⟨c₁, c₂, c₃, c₄, r₁, r₂, r₃, r₄, gg_eq_true pk g₂ g₄ (by omega)
    (fun w => by rw [l₂, l₁, l₄, l₃]; exact or_assoc) (fun w => by rw [u₂, u₁, u₄, u₃]; exact or_assoc)⟩

theorem gg_inter_assoc {a b c : Term} (ga : GG Nd L N d a) (gb : GG Nd L N d b) (gc : GG Nd L N d c) {m : Nat}
    (hm : K + 4 ≤ m) :
    ∃ c₁ c₂ c₃ c₄, Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c₁ ∧
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) c₁ c = .ok c₂ ∧
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) b c = .ok c₃ ∧
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a c₃ = .ok c₄ ∧
      Elixir.Module.Types.Descr.«equal?/2» (D m) c₂ c₄ = .ok (.atom "true") := by
  obtain ⟨c₁, r₁, g₁, l₁, u₁⟩ := gg_inter pk ga gb hm
  obtain ⟨c₂, r₂, g₂, l₂, u₂⟩ := gg_inter pk g₁ gc hm
  obtain ⟨c₃, r₃, g₃, l₃, u₃⟩ := gg_inter pk gb gc hm
  obtain ⟨c₄, r₄, g₄, l₄, u₄⟩ := gg_inter pk ga g₃ hm
  exact ⟨c₁, c₂, c₃, c₄, r₁, r₂, r₃, r₄, gg_eq_true pk g₂ g₄ (by omega)
    (fun w => by rw [l₂, l₁, l₄, l₃]; exact and_assoc) (fun w => by rw [u₂, u₁, u₄, u₃]; exact and_assoc)⟩

theorem gg_union_idem {a : Term} (ga : GG Nd L N d a) {m : Nat} (hm : K + 4 ≤ m) :
    ∃ c, Elixir.Module.Types.Descr.«bare_union/2» (D m) a a = .ok c ∧
      Elixir.Module.Types.Descr.«equal?/2» (D m) c a = .ok (.atom "true") := by
  obtain ⟨c, r, g, l, u⟩ := gg_union pk ga ga hm
  exact ⟨c, r, gg_eq_true pk g ga (by omega) (fun w => by rw [l]; exact or_self_iff)
    (fun w => by rw [u]; exact or_self_iff)⟩

theorem gg_inter_idem {a : Term} (ga : GG Nd L N d a) {m : Nat} (hm : K + 4 ≤ m) :
    ∃ c, Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a a = .ok c ∧
      Elixir.Module.Types.Descr.«equal?/2» (D m) c a = .ok (.atom "true") := by
  obtain ⟨c, r, g, l, u⟩ := gg_inter pk ga ga hm
  exact ⟨c, r, gg_eq_true pk g ga (by omega) (fun w => by rw [l]; exact and_self_iff)
    (fun w => by rw [u]; exact and_self_iff)⟩

theorem gg_union_absorb {a b : Term} (ga : GG Nd L N d a) (gb : GG Nd L N d b) {m : Nat} (hm : K + 4 ≤ m) :
    ∃ c₁ c₂, Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c₁ ∧
      Elixir.Module.Types.Descr.«bare_union/2» (D m) a c₁ = .ok c₂ ∧
      Elixir.Module.Types.Descr.«equal?/2» (D m) c₂ a = .ok (.atom "true") := by
  obtain ⟨c₁, r₁, g₁, l₁, u₁⟩ := gg_inter pk ga gb hm
  obtain ⟨c₂, r₂, g₂, l₂, u₂⟩ := gg_union pk ga g₁ hm
  exact ⟨c₁, c₂, r₁, r₂, gg_eq_true pk g₂ ga (by omega)
    (fun w => by rw [l₂, l₁]; exact ⟨fun h => h.elim id And.left, Or.inl⟩)
    (fun w => by rw [u₂, u₁]; exact ⟨fun h => h.elim id And.left, Or.inl⟩)⟩

theorem gg_inter_absorb {a b : Term} (ga : GG Nd L N d a) (gb : GG Nd L N d b) {m : Nat} (hm : K + 4 ≤ m) :
    ∃ c₁ c₂, Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c₁ ∧
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a c₁ = .ok c₂ ∧
      Elixir.Module.Types.Descr.«equal?/2» (D m) c₂ a = .ok (.atom "true") := by
  obtain ⟨c₁, r₁, g₁, l₁, u₁⟩ := gg_union pk ga gb hm
  obtain ⟨c₂, r₂, g₂, l₂, u₂⟩ := gg_inter pk ga g₁ hm
  exact ⟨c₁, c₂, r₁, r₂, gg_eq_true pk g₂ ga (by omega)
    (fun w => by rw [l₂, l₁]; exact ⟨And.left, fun h => ⟨h, Or.inl h⟩⟩)
    (fun w => by rw [u₂, u₁]; exact ⟨And.left, fun h => ⟨h, Or.inl h⟩⟩)⟩

theorem gg_union_distrib {t a b : Term} (gt : GG Nd L N d t) (ga : GG Nd L N d a) (gb : GG Nd L N d b) {m : Nat}
    (hm : K + 4 ≤ m) :
    ∃ c₁ c₂ c₃ c₄ c₅, Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c₁ ∧
      Elixir.Module.Types.Descr.«bare_union/2» (D m) t c₁ = .ok c₂ ∧
      Elixir.Module.Types.Descr.«bare_union/2» (D m) t a = .ok c₃ ∧
      Elixir.Module.Types.Descr.«bare_union/2» (D m) t b = .ok c₄ ∧
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) c₃ c₄ = .ok c₅ ∧
      Elixir.Module.Types.Descr.«equal?/2» (D m) c₂ c₅ = .ok (.atom "true") := by
  obtain ⟨c₁, r₁, g₁, l₁, u₁⟩ := gg_inter pk ga gb hm
  obtain ⟨c₂, r₂, g₂, l₂, u₂⟩ := gg_union pk gt g₁ hm
  obtain ⟨c₃, r₃, g₃, l₃, u₃⟩ := gg_union pk gt ga hm
  obtain ⟨c₄, r₄, g₄, l₄, u₄⟩ := gg_union pk gt gb hm
  obtain ⟨c₅, r₅, g₅, l₅, u₅⟩ := gg_inter pk g₃ g₄ hm
  exact ⟨c₁, c₂, c₃, c₄, c₅, r₁, r₂, r₃, r₄, r₅, gg_eq_true pk g₂ g₅ (by omega)
    (fun w => by rw [l₂, l₁, l₅, l₃, l₄]; exact or_and_left) (fun w => by rw [u₂, u₁, u₅, u₃, u₄]; exact or_and_left)⟩

theorem gg_inter_distrib {t a b : Term} (gt : GG Nd L N d t) (ga : GG Nd L N d a) (gb : GG Nd L N d b) {m : Nat}
    (hm : K + 4 ≤ m) :
    ∃ c₁ c₂ c₃ c₄ c₅, Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c₁ ∧
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) t c₁ = .ok c₂ ∧
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) t a = .ok c₃ ∧
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) t b = .ok c₄ ∧
      Elixir.Module.Types.Descr.«bare_union/2» (D m) c₃ c₄ = .ok c₅ ∧
      Elixir.Module.Types.Descr.«equal?/2» (D m) c₂ c₅ = .ok (.atom "true") := by
  obtain ⟨c₁, r₁, g₁, l₁, u₁⟩ := gg_union pk ga gb hm
  obtain ⟨c₂, r₂, g₂, l₂, u₂⟩ := gg_inter pk gt g₁ hm
  obtain ⟨c₃, r₃, g₃, l₃, u₃⟩ := gg_inter pk gt ga hm
  obtain ⟨c₄, r₄, g₄, l₄, u₄⟩ := gg_inter pk gt gb hm
  obtain ⟨c₅, r₅, g₅, l₅, u₅⟩ := gg_union pk g₃ g₄ hm
  exact ⟨c₁, c₂, c₃, c₄, c₅, r₁, r₂, r₃, r₄, r₅, gg_eq_true pk g₂ g₅ (by omega)
    (fun w => by rw [l₂, l₁, l₅, l₃, l₄]; exact and_or_left) (fun w => by rw [u₂, u₁, u₅, u₃, u₄]; exact and_or_left)⟩

/-- A type is a subtype of another exactly when their union is the other. -/
theorem gg_sub_union {a b : Term} (ga : GG Nd L N d a) (gb : GG Nd L N d b) {m : Nat} (hm : K + 4 ≤ m) :
    ∃ c s, Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (boolAtom s) ∧
      Elixir.Module.Types.Descr.«equal?/2» (D m) c b = .ok (boolAtom s) := by
  obtain ⟨c, run, gc, lc, uc⟩ := gg_union pk ga gb hm
  refine ⟨c, _, run, gg_sub pk ga gb (by omega), ?_⟩
  rw [gg_equal pk gc gb (by omega), bp_and]
  refine congrArg (fun x => Except.ok (boolAtom x)) (bp_congr ?_)
  simp only [GSub, lc, uc]
  constructor
  · intro h; exact ⟨fun v hv => h.1.1 v (Or.inl hv), fun v hv => h.1.2 v (Or.inl hv)⟩
  · intro h
    exact ⟨⟨fun v hv => hv.elim (h.1 v) id, fun v hv => hv.elim (h.2 v) id⟩, fun v hv => Or.inr hv,
      fun v hv => Or.inr hv⟩

/-- A type is a subtype of another exactly when their intersection is the first. -/
theorem gg_sub_inter {a b : Term} (ga : GG Nd L N d a) (gb : GG Nd L N d b) {m : Nat} (hm : K + 4 ≤ m) :
    ∃ c s, Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (boolAtom s) ∧
      Elixir.Module.Types.Descr.«equal?/2» (D m) c a = .ok (boolAtom s) := by
  obtain ⟨c, run, gc, lc, uc⟩ := gg_inter pk ga gb hm
  refine ⟨c, _, run, gg_sub pk ga gb (by omega), ?_⟩
  rw [gg_equal pk gc ga (by omega), bp_and]
  refine congrArg (fun x => Except.ok (boolAtom x)) (bp_congr ?_)
  simp only [GSub, lc, uc]
  constructor
  · intro h; exact ⟨fun v hv => (h.2.1 v hv).2, fun v hv => (h.2.2 v hv).2⟩
  · intro h
    exact ⟨⟨fun v hv => hv.1, fun v hv => hv.1⟩, fun v hv => ⟨hv, h.1 v hv⟩, fun v hv => ⟨hv, h.2 v hv⟩⟩

/-- Intersections are subtypes of their arguments. -/
theorem gg_inter_sub {a b : Term} (ga : GG Nd L N d a) (gb : GG Nd L N d b) {m : Nat} (hm : K + 4 ≤ m) :
    ∃ c, Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) c a = .ok (.atom "true") ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) c b = .ok (.atom "true") := by
  obtain ⟨c, run, gc, lc, uc⟩ := gg_inter pk ga gb hm
  exact ⟨c, run, gg_sub_true pk gc ga (by omega) (fun w h => ((lc w).mp h).1) (fun w h => ((uc w).mp h).1),
    gg_sub_true pk gc gb (by omega) (fun w h => ((lc w).mp h).2) (fun w h => ((uc w).mp h).2)⟩

/-- Unions are supertypes of their arguments. -/
theorem gg_union_sup {a b : Term} (ga : GG Nd L N d a) (gb : GG Nd L N d b) {m : Nat} (hm : K + 4 ≤ m) :
    ∃ c, Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) a c = .ok (.atom "true") ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) b c = .ok (.atom "true") := by
  obtain ⟨c, run, gc, lc, uc⟩ := gg_union pk ga gb hm
  exact ⟨c, run, gg_sub_true pk ga gc (by omega) (fun w h => (lc w).mpr (Or.inl h)) (fun w h => (uc w).mpr (Or.inl h)),
    gg_sub_true pk gb gc (by omega) (fun w h => (lc w).mpr (Or.inr h)) (fun w h => (uc w).mpr (Or.inr h))⟩

/-- Disjointness of gradual types is the emptiness of their intersection. -/
theorem gg_disj_empty {a b : Term} (ga : GG Nd L N d a) (gb : GG Nd L N d b) {m : Nat} (hm : K + 4 ≤ m) :
    ∃ c s, Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c ∧
      Elixir.Module.Types.Descr.«disjoint?/2» (D m) a b = .ok (boolAtom s) ∧
      Elixir.Module.Types.Descr.«empty?/1» (D m) c = .ok (boolAtom s) := by
  obtain ⟨c, run, gc, -, uc⟩ := gg_inter pk ga gb hm
  refine ⟨c, _, run, gg_disj2 pk ga gb (by omega), ?_⟩
  rw [gg_empty1 pk gc (by omega)]
  exact congrArg (fun x => Except.ok (boolAtom x)) (bp_congr
    ⟨fun h w h₁ h₂ => h w ((uc w).mpr ⟨h₁, h₂⟩), fun h w hw => h w ((uc w).mp hw).1 ((uc w).mp hw).2⟩)


/-- `compatible?/2` on gradual types of a group checks that the static part of the left type is included in the
dynamic part of the right one and that the two meet. -/
theorem gg_compatible {l r : Term} (gl : GG Nd L N d l) (gr : GG Nd L N d r) {m : Nat} (hm : K + 3 ≤ m) :
    ∃ b : Bool, Elixir.Module.Types.Descr.«compatible?/2» (D m) l r = .ok (boolAtom b) ∧
      Lynx.Except.andAlso (Elixir.Module.Types.Descr.«subtype?/2» (D m) (lower l) (upper r))
        (do
          let j ← Elixir.Module.Types.Descr.«disjoint?/2» (D m) l r
          Erlang.erlang.«not/1» j) true = .ok (boolAtom b) := by
  have ll := gl.lo
  have ur := gr.up
  have eE := g_empty1 pk ll (m := m) (by omega)
  have eS : Elixir.Module.Types.Descr.«subtype_static?/2» (D m) (lower l) (upper r) =
      .ok (boolAtom (bp (GSub Nd L N d (lower l) (upper r)))) := g_sstat pk ll ur (by omega)
  have hc := compat_run (D m) gl.shape gr.ub eE eS (g_disj2 pk gl.up ur hm)
  rw [hc]
  simp only [gg_disj2 pk gl gr hm, g_sub2 pk ll ur (m := m) (by omega), Lynx.Except.ok_bind]
  by_cases he : ∀ w, ¬GDen Nd L N d (lower l) w
  · rw [bp_true.mpr he, bp_true.mpr (show GSub Nd L N d (lower l) (upper r) from fun w h => absurd h (he w))]
    refine ⟨_, rfl, ?_⟩
    cases bp (∀ w, GDen Nd L N d (upper l) w → GDen Nd L N d (upper r) w → False) <;>
      simp [boolAtom, Lynx.Except.andAlso, Erlang.erlang.«not/1»]
  · rw [bp_false.mpr he]
    refine ⟨_, rfl, ?_⟩
    by_cases hs : GSub Nd L N d (lower l) (upper r)
    · have meet : ¬∀ w, GDen Nd L N d (upper l) w → GDen Nd L N d (upper r) w → False := fun h => by
        obtain ⟨w, hw⟩ := Classical.not_forall.mp he
        exact h w (gl.inv w (Classical.not_not.mp hw)) (hs w (Classical.not_not.mp hw))
      rw [bp_true.mpr hs, bp_false.mpr meet]
      simp [boolAtom, Lynx.Except.andAlso, Erlang.erlang.«not/1»]
    · rw [bp_false.mpr hs]
      simp [boolAtom, Lynx.Except.andAlso]


/-! Precision of gradual types of a group: lower bounds shrink and upper bounds grow. -/

theorem gg_precise_true {a b : Term} (ga : GG Nd L N d a) (gb : GG Nd L N d b) {m : Nat} (hm : K ≤ m)
    (lo : GSub Nd L N d (lower b) (lower a)) (up : GSub Nd L N d (upper a) (upper b)) :
    «precise?/2» (D m) a b = .ok (.atom "true") := by
  unfold «precise?/2»
  simp only [lower_bound_run ga.shape, lower_bound_run gb.shape, upper_bound_run ga.ub, upper_bound_run gb.ub,
    Lynx.Except.ok_bind, g_sub2 pk gb.lo ga.lo hm, g_sub2 pk ga.up gb.up hm, bp_true.mpr lo, bp_true.mpr up]
  rfl

theorem gg_precise_ok {a b : Term} (ga : GG Nd L N d a) (gb : GG Nd L N d b) {m : Nat} (hm : K ≤ m)
    (h : «precise?/2» (D m) a b = .ok (.atom "true")) :
    GSub Nd L N d (lower b) (lower a) ∧ GSub Nd L N d (upper a) (upper b) := by
  unfold «precise?/2» at h
  simp only [lower_bound_run ga.shape, lower_bound_run gb.shape, upper_bound_run ga.ub, upper_bound_run gb.ub,
    Lynx.Except.ok_bind, g_sub2 pk gb.lo ga.lo hm, g_sub2 pk ga.up gb.up hm] at h
  constructor <;> apply bp_true.mp <;>
    cases e₁ : bp (GSub Nd L N d (lower b) (lower a)) <;> cases e₂ : bp (GSub Nd L N d (upper a) (upper b)) <;>
    simp_all [boolAtom, Lynx.Except.andAlso]

section
variable {m : Nat} (hm : K + 4 ≤ m) {a b a₂ b₂ : Term} (ga : GG Nd L N d a) (gb : GG Nd L N d b)
  (ga₂ : GG Nd L N d a₂) (gb₂ : GG Nd L N d b₂)
  (pa : «precise?/2» (D m) a a₂ = .ok (.atom "true")) (pb : «precise?/2» (D m) b b₂ = .ok (.atom "true"))
include hm ga gb ga₂ gb₂ pa pb

theorem gg_union_prec : ∃ c c₂, Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c ∧
    Elixir.Module.Types.Descr.«bare_union/2» (D m) a₂ b₂ = .ok c₂ ∧ «precise?/2» (D m) c c₂ = .ok (.atom "true") := by
  obtain ⟨la, ua⟩ := gg_precise_ok pk ga ga₂ (by omega) pa
  obtain ⟨lb, ub⟩ := gg_precise_ok pk gb gb₂ (by omega) pb
  obtain ⟨c, rc, gc, lc, uc⟩ := gg_union pk ga gb hm
  obtain ⟨c₂, rc₂, gc₂, lc₂, uc₂⟩ := gg_union pk ga₂ gb₂ hm
  refine ⟨c, c₂, rc, rc₂, gg_precise_true pk gc gc₂ (by omega) (fun w h => ?_) (fun w h => ?_)⟩
  · exact (lc w).mpr (((lc₂ w).mp h).imp (la w) (lb w))
  · exact (uc₂ w).mpr (((uc w).mp h).imp (ua w) (ub w))

theorem gg_inter_prec : ∃ c c₂, Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c ∧
    Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a₂ b₂ = .ok c₂ ∧
    «precise?/2» (D m) c c₂ = .ok (.atom "true") := by
  obtain ⟨la, ua⟩ := gg_precise_ok pk ga ga₂ (by omega) pa
  obtain ⟨lb, ub⟩ := gg_precise_ok pk gb gb₂ (by omega) pb
  obtain ⟨c, rc, gc, lc, uc⟩ := gg_inter pk ga gb hm
  obtain ⟨c₂, rc₂, gc₂, lc₂, uc₂⟩ := gg_inter pk ga₂ gb₂ hm
  refine ⟨c, c₂, rc, rc₂, gg_precise_true pk gc gc₂ (by omega) (fun w h => ?_) (fun w h => ?_)⟩
  · exact (lc w).mpr (((lc₂ w).mp h).imp (la w) (lb w))
  · exact (uc₂ w).mpr (((uc w).mp h).imp (ua w) (ub w))

theorem gg_diff_prec : ∃ c c₂, Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c ∧
    Elixir.Module.Types.Descr.«bare_difference/2» (D m) a₂ b₂ = .ok c₂ ∧
    «precise?/2» (D m) c c₂ = .ok (.atom "true") := by
  obtain ⟨la, ua⟩ := gg_precise_ok pk ga ga₂ (by omega) pa
  obtain ⟨lb, ub⟩ := gg_precise_ok pk gb gb₂ (by omega) pb
  obtain ⟨c, rc, gc, lc, uc⟩ := gg_diff pk ga gb hm
  obtain ⟨c₂, rc₂, gc₂, lc₂, uc₂⟩ := gg_diff pk ga₂ gb₂ hm
  refine ⟨c, c₂, rc, rc₂, gg_precise_true pk gc gc₂ (by omega) (fun w h => ?_) (fun w h => ?_)⟩
  · obtain ⟨h₁, h₂⟩ := (lc₂ w).mp h
    exact (lc w).mpr ⟨la w h₁, fun h' => h₂ (ub w h')⟩
  · obtain ⟨h₁, h₂⟩ := (uc w).mp h
    exact (uc₂ w).mpr ⟨ua w h₁, fun h' => h₂ (lb w h')⟩

omit gb gb₂ pb in
theorem gg_neg_prec : ∃ c c₂, Elixir.Module.Types.Descr.«bare_negation/1» (D m) a = .ok c ∧
    Elixir.Module.Types.Descr.«bare_negation/1» (D m) a₂ = .ok c₂ ∧ «precise?/2» (D m) c c₂ = .ok (.atom "true") := by
  obtain ⟨la, ua⟩ := gg_precise_ok pk ga ga₂ (by omega) pa
  obtain ⟨c, rc, gc, lc, uc⟩ := gg_neg pk ga hm
  obtain ⟨c₂, rc₂, gc₂, lc₂, uc₂⟩ := gg_neg pk ga₂ hm
  refine ⟨c, c₂, rc, rc₂, gg_precise_true pk gc gc₂ (by omega) (fun w h => ?_) (fun w h => ?_)⟩
  · exact (lc w).mpr fun h' => (lc₂ w).mp h (ua w h')
  · exact (uc₂ w).mpr fun h' => (uc w).mp h (la w h')

end

end

end Elixir.STTDescrProofsTest.Nest
