module

public import Erlang.program
public import RecSem

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Emptiness checks of a recursive group are sound: by induction on the size of values, a check that answers true
under a seen set whose keys hold no values below a size finds no values below that size. The walks of the kinds are
instantiated with the values below the size, `GWB s`. -/

/-- The size of a value. -/
noncomputable def sz (w : GW) : Nat := sizeOf w.1

/-- Values below a size. -/
abbrev GWB (s : Nat) : Type := {w : GW // sz w < s}

/-- A value below a size, or a given one otherwise. -/
noncomputable def liftB {s : Nat} (d : GWB s) (w : GW) : GWB s :=
  if hw : sz w < s then ⟨w, hw⟩ else d

theorem liftB_val {s : Nat} (d : GWB s) {w : GW} (hw : sz w < s) : (liftB d w).1 = w := by
  simp [liftB, hw]

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K) (no : NodesOk Nd L N exp)
include g no

/-- The checks on the semantic element types of a group run from some call depth. -/
theorem eld_ops : ∃ K', K + 3 ≤ K' ∧ ElemOk (ELd Nd L N) K' ∧ ElemDiff (ELd Nd L N) K' ∧
    ElemDisj (ELd Nd L N) K' := by
  obtain ⟨ops, jops⟩ := totOk_elemOk (group_totOk g)
  generalize K + 14 * ((univ Nd L N).length + 1) = K' at ops jops
  refine ⟨K' + K + 3, by omega, ⟨⟨.atom _, Or.inl rfl⟩, fun ha hb => ?_, fun ha S _ => ?_, ?_, by omega,
    fun ha hb S _ => ?_, fun ha hb S _ => ?_⟩, ⟨fun ha hb => ?_⟩, ⟨fun ha hb S _ => ?_⟩⟩
  · obtain ⟨c, hc, run, -⟩ := eld_inter g no ha hb
    exact ⟨c, hc, fun m hm => run m (by omega)⟩
  · obtain ⟨b, run⟩ := ops.empty (eld_el ha) S
    exact ⟨b, fun m hm => run m (by omega)⟩
  · exact ⟨hashD_map.mpr fun e me => by simp at me,
      Or.inr (Or.inr ⟨[], rfl, ⟨fun q h => by simp [mapLookup] at h, fun name w h => by simp [mapLookup] at h⟩⟩)⟩
  · obtain ⟨b, run⟩ := ops.sub (eld_el ha) (eld_el hb) S
    exact ⟨b, fun m hm => run m (by omega)⟩
  · obtain ⟨b, run⟩ := ops.gsub (eld_el ha) (eld_el hb) S
    exact ⟨b, fun m hm => run m (by omega)⟩
  · obtain ⟨c, hc, run, -⟩ := eld_diff g no ha hb
    exact ⟨c, hc, fun m hm => run m (by omega)⟩
  · exact (jops.disj (eld_el ha) (eld_el hb) S).mono (by omega)

/-- The plain operations on the values below a size. -/
theorem semB (s : Nat) {K' : Nat} (hK : K + 3 ≤ K') :
    ElemSemOps (ELd Nd L N) K' (GWB s) (fun a w => gdw (E0 Nd L N) Nd exp a w.1) where
  term := fun w => gden_term (term_notin no) w.1.1
  inter := fun {a b c m} ha hb hm run w => by
    obtain ⟨c', -, run', sem⟩ := eld_inter g no ha hb
    rw [run' m (by omega)] at run; cases run
    exact sem w.1
  diff := fun {a b c m} ha hb hm run w => by
    obtain ⟨c', -, run', sem⟩ := eld_diff g no ha hb
    rw [run' m (by omega)] at run; cases run
    exact sem w.1
  resp := fun he he' c d => gdw_resp no he he' c _ d

end

end Elixir.STTDescrProofsTest.Nest
