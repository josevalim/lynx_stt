module

public import Erlang.program
public import RecGroupReplaceLaws

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `tuple_delete_at/2` keeps the order of precision on the gradual types of a group, for any recursive node: it gives a
map exactly when the lower bound holds only tuples longer than the index and the upper bound one (`DelOk`), which less
precise types keep, and the bounds of the results are the deletions from the bounds. -/

/-- A value of the top type that is not a tuple. -/
theorem term_not_tup {Nd L : List Term} {N d : Nat} (h : ∀ w, GDen Nd L N d (.atom "term") w → ∃ u, w = gwTup u)
    {K : Nat} (pk : GPkg Nd L N d K) : False := by
  obtain ⟨u, e⟩ := h ⟨.atm .nil, wf_atm _⟩ ((tyBase pk.gc).den_term _)
  have := congrArg Subtype.val e
  simp [gwTup] at this

/-- Deleting from less precise gradual tuples of a group gives a map, and less precise results. -/
theorem g_delete_precise {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple tuple₂ : Term} (ct : Canonical tuple) (ct₂ : Canonical tuple₂) (i : Nat) :
    ∃ B, ∀ m, B ≤ m →
      «arrows_gradual?/2» (D m) tuple (.tuple #[.integer n, node]) = .ok (.atom "true") →
      «arrows_gradual?/2» (D m) tuple₂ (.tuple #[.integer n, node]) = .ok (.atom "true") →
      «precise?/2» (D m) tuple tuple₂ = .ok (.atom "true") →
      ∀ R, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) tuple (.integer i) = .ok (.map R) →
      ∃ R₂, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) tuple₂ (.integer i) = .ok (.map R₂) ∧
        «precise?/2» (D m) (.map R) (.map R₂) = .ok (.atom "true") := by
  obtain ⟨k, rk, key⟩ := tszG_run (i + 1)
  have rk' : Elixir.Module.Types.Descr.«tuple_of_size_at_least/1» (.integer ((i : Int) + 1)) =
      .ok (tszG k (i + 1)) := by simpa using rk
  let X₀ : List (Term × Term) := mapsOf tuple
  let X₂₀ : List (Term × Term) := mapsOf tuple₂
  obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_del_setupXC cn rn
    ([tuple, tuple₂] ++ (delNames X₀ i k ++ delNames X₂₀ i k))
  have hA : ∀ a ∈ [tuple, tuple₂], HashD N (· ∈ L) a := fun a ma => hx a (List.mem_append_left _ ma)
  have hB : ∀ a ∈ delNames X₀ i k, HashD N (· ∈ L) a := fun a ma =>
    hx a (List.mem_append_right _ (List.mem_append_left _ ma))
  have hB₂ : ∀ a ∈ delNames X₂₀ i k, HashD N (· ∈ L) a := fun a ma =>
    hx a (List.mem_append_right _ (List.mem_append_right _ ma))
  rcases gg_or cn mt pkL n ct (hA _ (by simp)) with ⟨B, nb⟩ | gT
  · exact ⟨B, fun m hm h => absurd h (nb m hm)⟩
  rcases gg_or cn mt pkL n ct₂ (hA _ (by simp)) with ⟨B, nb⟩ | gT₂
  · exact ⟨B, fun m hm _ h => absurd h (nb m hm)⟩
  obtain ⟨K₀, pl₀⟩ := pkL n
  rcases gT.shape with rfl | ⟨X, rfl⟩
  · refine ⟨0, fun m _ _ _ _ R h => ?_⟩
    rw [Elixir.Module.Types.Descr.«tuple_delete_at/2».eq_def] at h
    simp at h
  obtain ⟨Bd, Bj, iff₁, del₁⟩ := g_del_any pkL unf lev gT i rk' key hB
  rcases gT₂.shape with rfl | ⟨X₂, rfl⟩
  · -- The top type is less precise only than types whose lower bound is the top type: no map.
    refine ⟨Bd + K₀, fun m hm _ _ pr R run => ?_⟩
    obtain ⟨lo, -⟩ := gg_precise_ok pl₀.pk gT gT₂ (by omega) pr
    have ok := (iff₁ m (by omega)).mp ⟨R, run⟩
    exact (term_not_tup (fun w hw => let ⟨u, e, _⟩ := ok.1 w (lo w hw); ⟨u, e⟩) pl₀.pk).elim
  obtain ⟨Bd₂, Bj₂, iff₂, del₂⟩ := g_del_any pkL unf lev gT₂ i rk' key hB₂
  obtain ⟨K₁, pl₁⟩ := pkL (Bj + Bj₂ + n)
  refine ⟨Bd + Bd₂ + K₀ + K₁, fun m hm _ _ pr R run => ?_⟩
  obtain ⟨lo, up⟩ := gg_precise_ok pl₀.pk gT gT₂ (by omega) pr
  have ok₁ : DelOk Nd L N (n + 1) X i := (iff₁ m (by omega)).mp ⟨R, run⟩
  have ok₂ : DelOk Nd L N (n + 1) X₂ i :=
    ⟨fun w hw => ok₁.1 w (lo w hw), let ⟨u, hu, l⟩ := ok₁.2; ⟨u, up _ hu, l⟩⟩
  obtain ⟨R₂, run₂⟩ := (iff₂ m (by omega)).mpr ok₂
  obtain ⟨-, -, -, sem₁⟩ := del₁ R ⟨m, by omega, run⟩
  obtain ⟨-, -, -, sem₂⟩ := del₂ R₂ ⟨m, by omega, run₂⟩
  obtain ⟨g₁, l₁, u₁⟩ := sem₁ (Bj + Bj₂ + n + 1) (by omega)
  obtain ⟨g₂, l₂, u₂⟩ := sem₂ (Bj + Bj₂ + n + 1) (by omega)
  refine ⟨R₂, run₂, gg_precise_true pl₁.pk g₁ g₂ (by omega) (fun w hw => ?_) (fun w hw => ?_)⟩
  · rw [l₂] at hw
    rw [l₁]
    obtain ⟨u, rfl, v₁, y, v₂, e, len, h⟩ := hw
    exact ⟨u, rfl, v₁, y, v₂, e, len, lo _ h⟩
  · rw [u₁] at hw
    rw [u₂]
    obtain ⟨u, rfl, v₁, y, v₂, e, len, h⟩ := hw
    exact ⟨u, rfl, v₁, y, v₂, e, len, up _ h⟩

end Elixir.STTDescrProofsTest.Nest
