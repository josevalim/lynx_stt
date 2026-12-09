module

public import Erlang.program
public import RecGroupGradual

@[expose] public section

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
