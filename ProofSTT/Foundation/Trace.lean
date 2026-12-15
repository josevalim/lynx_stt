import ProofSTT.Foundation.Ordinary

/-!
Comparison with finite observations. Failure has an error edge, divergence
has no edge, and the static universal input marker is not a runtime value.
Each finite family of arrow tests has one simultaneous finite sample.
-/
namespace ProofSTT.Foundation
open Ty

namespace Trace

def observes (f : Val) (x : Val) : Option Val → Prop
  | none => Execution.Fails (.call f x)
  | some y => (Cmd.call f x).Runs y

def Sample (f : Val) (g : Graph Val) : Prop :=
  ∀ i o, (i,o) ∈ g → ∃ x, i = some x ∧ observes f x o

theorem pointwise (f : Val) (A B : VTy) :
    ordinary A B f ↔ callable f ∧
      ∀ x o, A x → observes f x o → Graph.returns B o := by
  constructor
  · intro h
    refine ⟨h.1,fun x o m => ?_⟩
    cases o with
    | none => exact (h.2 x m).1
    | some y => exact (h.2 x m).2 y
  · rintro ⟨h,k⟩
    exact ⟨h,fun x m => ⟨k x none m, fun y => k x (some y) m⟩⟩

theorem all_samples (f : Val) (A B : VTy) :
    ordinary A B f ↔ callable f ∧ ∀ g, Sample f g → Graph.arrow A B g := by
  rw [pointwise]
  apply and_congr_right
  intro _
  constructor
  · intro h g s i o m
    obtain ⟨x,rfl,p⟩ := s i o m
    exact fun k => h x o k p
  · intro h x o m k
    have s : Sample f [(some x,o)] := by
      intro i v z
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp z)
      exact ⟨x,rfl,k⟩
    exact h _ s _ _ (.head _) m

theorem deterministic {g : Graph Val} {f : Val} (s : Sample f g)
    {i a b} (m : (i,a) ∈ g) (k : (i,b) ∈ g) : a = b := by
  obtain ⟨x,rfl,h⟩ := s _ _ m
  obtain ⟨y,e,w⟩ := s _ _ k
  cases e
  cases a <;> cases b
  · rfl
  · exact (Execution.success_no_error w h).elim
  · exact (Execution.success_no_error h w).elim
  · exact congrArg some (Cmd.deterministic h w)

abbrev Tests := List (VTy × VTy)

theorem finite {f : Val} (hf : callable f) (ts : Tests) :
    ∃ g, Sample f g ∧ g.length ≤ ts.length ∧
      ∀ A B, (A,B) ∈ ts → (ordinary A B f ↔ Graph.arrow A B g) := by
  have build : ∃ g, Sample f g ∧ g.length ≤ ts.length ∧
      ∀ A B, (A,B) ∈ ts → Graph.arrow A B g → ordinary A B f := by
    induction ts with
    | nil => exact ⟨[],by simp [Sample],by simp,by simp⟩
    | cons t ts ih =>
      obtain ⟨A,B⟩ := t
      obtain ⟨g,u,l,k⟩ := ih
      by_cases good : ordinary A B f
      · refine ⟨g,u,by simp; omega,?_⟩
        intro C D m h
        rcases List.mem_cons.mp m with e|w
        · cases e; exact good
        · exact k _ _ w h
      · have violation : ∃ x o, A x ∧ observes f x o ∧ ¬Graph.returns B o := by
          apply Classical.byContradiction
          intro n
          exact good ((pointwise ..).mpr ⟨hf,fun x o a r => Classical.byContradiction
            fun p => n ⟨x,o,a,r,p⟩⟩)
        obtain ⟨x,o,m,r,n⟩ := violation
        refine ⟨(some x,o)::g,?_,by simpa using l,?_⟩
        · intro i o m
          rcases List.mem_cons.mp m with e|w
          · cases e; exact ⟨_,rfl,r⟩
          · exact u _ _ w
        · intro C D t h
          rcases List.mem_cons.mp t with e|w
          · cases e; exact (n (h _ _ (.head _) m)).elim
          · exact k _ _ w (fun _ _ z => h _ _ (.tail _ z))
  obtain ⟨g,u,l,k⟩ := build
  exact ⟨g,u,l,fun A B m => ⟨fun h => ((all_samples ..).mp h).2 _ u,k _ _ m⟩⟩

theorem single_arrow {A B C D : VTy} (h : Graph.arrow A B ⊑ Graph.arrow C D) :
    ordinary A B ⊑ ordinary C D :=
  ordinary.mono (Graph.arrow_sub.mp h).1 (Graph.arrow_sub.mp h).2

/-- At fixed input type the only discrepancy in codomain inclusion
is the empty-domain case. The captured value need not be a constant
in the source type language. -/
theorem codomain (A B D : VTy) :
    ordinary A B ⊑ ordinary A D ↔ (∃ x, A x) → B ⊑ D := by
  constructor
  · rintro sub ⟨x,u⟩ y m
    let f := Val.closure (.var 1) [y]
    have r (v : Val) : (Cmd.call f v).Runs y := ⟨2,rfl⟩
    have t : ordinary A B f := ⟨trivial,fun v _ => ⟨Execution.success_no_error (r v),
      fun _ h => Cmd.deterministic (r v) h ▸ m⟩⟩
    exact ((sub _ t).2 x u).2 y (r _)
  · intro h f m
    exact ⟨m.1,fun x u => ⟨(m.2 x u).1,fun y r => h ⟨x,u⟩ y ((m.2 x u).2 y r)⟩⟩

theorem probe_gap :
    ordinary empty any ⊑ ordinary empty empty ∧
    ¬Graph.arrow (D := Val) empty any ⊑ Graph.arrow empty empty := by
  constructor
  · rw [ordinary.empty_domain,ordinary.empty_domain]; exact Ty.refl _
  · intro h; exact (Graph.arrow_sub.mp h).2 .nil trivial

theorem empty_observation (f : Val) (h : callable f) :
    (∀ g, Sample f g → g = []) ↔ ∀ x, Execution.Diverges (.call f x) := by
  constructor
  · intro k x
    have p : ordinary (one x) empty f :=
      (all_samples ..).mpr ⟨h,fun g s => (k g s).symm ▸ Graph.vacuous _ _⟩
    exact ((ordinary.diverges ..).mp p).2
  · intro d g s
    cases g with
    | nil => rfl
    | cons t ts =>
      obtain ⟨i,o⟩ := t
      obtain ⟨x,_,u⟩ := s _ _ (.head _)
      have k := (Execution.diverges_iff ..).mp (d x)
      cases o with
      | none => exact (k.1 u).elim
      | some y => exact (k.2 ⟨y,u⟩).elim

end Trace
end ProofSTT.Foundation
