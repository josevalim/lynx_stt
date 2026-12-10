module

public import Erlang.program
public import RecGroupGUpdUKA

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The optimized union `map_update_unchecked/4` builds on a gradual map type, of a static result and a dynamic one
whose map fields are at a level of the classes: its upper bound unites both, one level up. -/

section
variable {V : Type}

/-- A type with no map field or a single one, whose maps are in a set, as the exact maps of its fields. -/
theorem mapsDL_of_ylsUK {E Ty : Term → Prop} {den : Term → V → Prop} {Y : Term} {S : MW V → Prop}
    (h : MapsYLS E Ty den Y S) : ∃ (Yl : List (Term × Term)) (S' : MW V → Prop), Y = .map Yl ∧
      MapsDL E Ty den Yl S' ∧ ∀ w, S' w → S w := by
  rcases h with rfl | ⟨r, rfl, fr, sr⟩
  · exact ⟨[], fun _ => False, rfl, mapsDL_nil fun _ h => h, fun _ h => h.elim⟩
  · exact ⟨_, fun w => denMF Ty den r w = Bool.true, rfl, mapsDL_field fr fun _ => Iff.rfl, sr⟩

/-- The fields of a map type whose only field is a map field of a class. -/
theorem descrC_mapsDLUK {Fn E Ty : Term → Prop} {den : Term → V → Prop} {U : List (Term × Term)} {S : MW V → Prop}
    (h : MapsDL E Ty den U S) (inc : ∀ {a}, E a → Ty a) : DescrC Fn (TField Ty) (LF Ty) (MField Ty) U :=
  ⟨fun q hq => ⟨"map", by simp [names], h.1 q hq⟩, fun name x hx => by
    have e := h.1 (.atom name) (by rw [hx]; rfl)
    simp only [Term.atom.injEq] at e
    subst e
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, OField.mono (fun _ h => MLit.mono (fun _ h => inc h) h)
      (h.2.1 x hx)⟩))))⟩

end

section
variable {Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S)
include obT mono sub fT fN ops

/-- The union of the dynamic parts of two map types whose fields are map fields of a level: one level up, uniting
their maps. -/
theorem dyn_unionUK {j : Nat} (hj : j < M) {k : Nat} (hk : K + 2 ≤ k) {A B : List (Term × Term)}
    {S₁ S₂ : MW V → Prop} (hA : MapsDL (F j) Ty den A S₁) (hB : MapsDL (F j) Ty den B S₂) :
    ∃ U, Elixir.Module.Types.Descr.«dynamic_union/3» (D (k + 1)) (.map A) (.map B) (ouDGO (.map [])) = .ok (.map U) ∧
      MapsDL (F (j + 1)) Ty den U (fun w => S₁ w ∨ S₂ w) := by
  rw [dyn_union_maps]
  have keysB : ∀ q, (mapLookup B q).isSome → ∃ n, q = .atom n := fun q h => ⟨"map", hB.1 q h⟩
  obtain ⟨U, rU, lU⟩ := merge_gen (D (k + 1)) "Elixir.Module.Types.Descr" "-opt_union/4-fun-0-" #[.map []]
    (fun q x y => Elixir.Module.Types.Descr.«opt_union/4» (D k) q x y (.map []))
    (fun q x y => ouD_callGO k (.map []) q x y) A B keysB (fun q x y hx hy => by
      have := hA.1 q (by rw [hx]; rfl); subst this
      obtain ⟨u, ru, -, -⟩ := mfield_unionL obT mono sub fT fN ops hj (hA.2.1 x hx) (hB.2.1 y hy)
      exact ⟨u, ru k hk⟩)
  refine ⟨U, rU, fun q hq => ?_, fun c hc => ?_, fun w => ?_⟩
  · obtain ⟨l₁, l₂, -⟩ := lU q
    cases hy : mapLookup B q with
    | none => rw [l₁ hy] at hq; exact hA.1 q hq
    | some y => exact hB.1 q (by rw [hy]; rfl)
  · obtain ⟨l₁, l₂, l₃⟩ := lU (.atom "map")
    cases hx : mapLookup A (.atom "map") with
    | none =>
      cases hy : mapLookup B (.atom "map") with
      | none => rw [l₁ hy, hx] at hc; cases hc
      | some y => rw [l₂ y hy hx] at hc; cases hc; exact mfield_lvl mono (Nat.le_succ _) (hB.2.1 _ hy)
    | some x =>
      cases hy : mapLookup B (.atom "map") with
      | none => rw [l₁ hy, hx] at hc; cases hc; exact mfield_lvl mono (Nat.le_succ _) (hA.2.1 _ hx)
      | some y =>
        obtain ⟨u, ru, fu, -⟩ := mfield_unionL obT mono sub fT fN ops hj (hA.2.1 x hx) (hB.2.1 y hy)
        rw [l₃ x y u hx hy (ru k hk)] at hc; cases hc; exact fu
  · obtain ⟨l₁, l₂, l₃⟩ := lU (.atom "map")
    show _ ↔ S₁ w ∨ S₂ w
    rw [← hA.2.2 w, ← hB.2.2 w]
    cases hx : mapLookup A (.atom "map") with
    | none =>
      cases hy : mapLookup B (.atom "map") with
      | none => simp [l₁ hy, hx]
      | some y => simp [l₂ y hy hx]
    | some x =>
      cases hy : mapLookup B (.atom "map") with
      | none => simp [l₁ hy, hx]
      | some y =>
        obtain ⟨u, ru, fu, su⟩ := mfield_unionL obT mono sub fT fN ops hj (hA.2.1 x hx) (hB.2.1 y hy)
        simp [l₃ x y u hx hy (ru k hk), su]

/-- The optimized union of a static map type and a map type with only a dynamic part, whose fields are map fields of
a level: a gradual map type whose dynamic part is a map type uniting both, one level up. -/
theorem opt_union_dynUK {j : Nat} (hj : j < M) {k : Nat} (hk : K + 2 ≤ k) {A B : List (Term × Term)}
    {S₁ S₂ : MW V → Prop} (hA : MapsDL (F j) Ty den A S₁) (hB : MapsDL (F j) Ty den B S₂) {R : Term}
    (run : Elixir.Module.Types.Descr.«opt_union/2» (D (k + 2)) (.map A) (.map [(.atom "dynamic", .map B)]) = .ok R) :
    ∃ U U', R = .map U ∧ mapLookup U (.atom "dynamic") = some (.map U') ∧
      MapsDL (F (j + 1)) Ty den U' (fun w => S₁ w ∨ S₂ w) := by
  rw [show Elixir.Module.Types.Descr.«opt_union/2» (D (k + 2)) (.map A) (.map [(.atom "dynamic", .map B)]) =
    Elixir.Module.Types.Descr.«opt_union/3» (D (k + 2)) (.map A) (.map [(.atom "dynamic", .map B)]) (.map []) from rfl]
    at run
  by_cases nA : A = []
  · subst nA
    rw [opt_union_nil_l] at run
    cases run
    have e₁ : ∀ w, ¬S₁ w := fun w h => by
      obtain ⟨c, hc, -⟩ := (hA.2.2 w).mpr h; simp [mapLookup] at hc
    refine ⟨_, B, rfl, by simp [mapLookup], ⟨hB.1, fun c hc => mfield_lvl mono (Nat.le_succ _) (hB.2.1 c hc),
      fun w => (hB.2.2 w).trans ⟨Or.inr, fun h => h.elim (fun h => absurd h (e₁ w)) id⟩⟩⟩
  · have nB : [(Term.atom "dynamic", Term.map B)] ≠ [] := by simp
    rw [opt_union_run_grad _ _ nA nB (Or.inr (by simp [mapLookup]))] at run
    have aB : alignT [(Term.atom "dynamic", Term.map B)] = [(Term.atom "dynamic", Term.map B)] := by
      simp [alignT, mapLookup]
    rw [aB] at run
    have keys : ∀ q, (mapLookup [(Term.atom "dynamic", Term.map B)] q).isSome → ∃ n, q = .atom n := by
      intro q h
      by_cases e : compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") = .eq
      · exact ⟨"dynamic", (compareExact_eq_atom q _).mp e⟩
      · simp [mapLookup, equalExact_eq_decide, e] at h
    obtain ⟨U', rU', mU'⟩ := dyn_unionUK obT mono sub fT fN ops hj hk hA hB
    have sA : mapLookup A (.atom "dynamic") = none := mapsDL_static hA
    have aA : mapLookup (alignT A) (.atom "dynamic") = some (.map A) := by
      rw [align_dyn, upper_static sA]
    obtain ⟨U, rU, lU⟩ := merge_gen (D (k + 2)) "Elixir.Module.Types.Descr" "-opt_union/3-anonymous-0-" #[.map []]
      (fun q x y => Elixir.Module.Types.Descr.«opt_union/4» (D (k + 1)) q x y (.map []))
      (fun q x y => ouF_callGO (k + 1) (.map []) q x y) _ _ keys (fun q x y hx hy => by
        have hq : q = .atom "dynamic" := by
          by_cases e : compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") = .eq
          · exact (compareExact_eq_atom q _).mp e
          · simp [mapLookup, equalExact_eq_decide, e] at hy
        subst hq
        rw [aA] at hx; cases hx
        simp [mapLookup] at hy; subst hy
        exact ⟨_, by rw [opt_union_dyn]; exact rU'⟩)
    rw [rU] at run
    cases run
    refine ⟨U, U', rfl, ?_, mU'⟩
    exact (lU (.atom "dynamic")).2.2 _ (.map B) _ aA (by simp [mapLookup]) (by rw [opt_union_dyn]; exact rU')

end

end Elixir.STTDescrProofsTest.Nest
