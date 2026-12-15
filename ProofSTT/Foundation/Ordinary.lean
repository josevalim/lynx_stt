import ProofSTT.Foundation.Execution

/-!
Ordinary, partial-correctness arrows. A callable may diverge on an input
in its domain. A runtime error violates the contract, even at codomain ⊤.
-/
namespace ProofSTT.Foundation
open Ty Execution

def ordinary (A B : VTy) : VTy := fun f =>
  callable f ∧ ∀ x, A x →
    ¬ Fails (.call f x) ∧ ∀ y, (Cmd.call f x).Runs y → B y

def successfulDomain (f : Val) : VTy := fun x => ∃ y, (Cmd.call f x).Runs y
def successfulRange (f : Val) : VTy := fun y => ∃ x, (Cmd.call f x).Runs y

namespace ordinary
variable {A B C E : VTy} {f x y : Val}

theorem mono (d : C ⊑ A) (c : B ⊑ E) : ordinary A B ⊑ ordinary C E :=
  fun _ h => ⟨h.1,fun v p => ⟨(h.2 v (d v p)).1,fun w u => c w ((h.2 v (d v p)).2 w u)⟩⟩

theorem empty_domain (B : VTy) : ordinary empty B = callable :=
  Ty.ext (fun _ h => h.1) (fun _ h => ⟨h,fun _ e => False.elim e⟩)

theorem one_iff (f x : Val) (B : VTy) :
    ordinary (one x) B f ↔ callable f ∧ ¬ Fails (.call f x) ∧
      ∀ y, (Cmd.call f x).Runs y → B y :=
  ⟨fun h => ⟨h.1,h.2 x rfl⟩,fun h => ⟨h.1,by rintro _ rfl; exact h.2⟩⟩

theorem allows (f x : Val) (B : VTy) :
    ordinary (one x) B f ↔ callable f ∧
      (Diverges (.call f x) ∨ (Cmd.call f x).Has B) := by
  rw [one_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h
    rcases trichotomy (.call f x) with ⟨y,r⟩|r|r
    · exact .inr ⟨y,r,h.2 y r⟩
    · exact (h.1 r).elim
    · exact .inl r
  · rintro (d|s)
    · rw [diverges_iff] at d
      exact ⟨d.1,fun y r => (d.2 ⟨y,r⟩).elim⟩
    · exact ⟨by obtain ⟨_,r,_⟩ := s; exact success_no_error r,fun _ r => s.result r⟩

theorem diverges (f x : Val) :
    ordinary (one x) empty f ↔ callable f ∧ Diverges (.call f x) := by
  simp [allows,Cmd.Has,empty]

theorem fails (h : callable f) : ¬ ordinary (one x) any f ↔ Fails (.call f x) := by
  simp [one_iff,h,any]

theorem success_callable (h : (Cmd.call f x).Runs y) : callable f := by
  obtain ⟨n,k⟩ := h
  cases f <;> try trivial
  all_goals cases n <;> simp [Cmd.run, Cmd.layer] at k

theorem success (f x : Val) (B : VTy) :
    ordinary (one x) B f ∧ ¬ ordinary (one x) empty f ↔ (Cmd.call f x).Has B := by
  rw [allows,diverges]
  constructor
  · rintro ⟨⟨c,h⟩,n⟩
    exact h.resolve_left (fun d => n ⟨c,d⟩)
  · rintro h
    obtain ⟨y,r,m⟩ := h
    exact ⟨⟨success_callable r,Or.inr ⟨y,r,m⟩⟩,fun m => (diverges_iff _).mp m.2 |>.2 ⟨y,r⟩⟩

theorem refine (A B : VTy) :
    ordinary A B ⋒ (∼ₜ (fun f => ∃ x, A x ∧ ordinary (one x) empty f)) = (A ⇛ B) := by
  apply Ty.ext
  · rintro f ⟨k,n⟩
    refine ⟨k.1,?_⟩
    intro x h
    exact (success ..).mp ⟨(one_iff ..).mpr ⟨k.1,k.2 x h⟩, fun m => n ⟨x,h,m⟩⟩
  · rintro f ⟨k,h⟩
    constructor
    · exact ⟨k,fun x m => ((one_iff ..).mp ((success ..).mpr (h x m)).1).2⟩
    · rintro ⟨x,m,p⟩
      exact ((success ..).mpr (h x m)).2 p

theorem total_sub (A B : VTy) : (A ⇛ B) ⊑ ordinary A B := by
  rw [← refine]
  exact fun _ h => h.1

theorem strict (A B : VTy) (h : ∃ v, A v) : ¬ordinary A B ⊑ (A ⇛ B) := by
  intro sub
  have k : ordinary A B forever := by
    refine ⟨trivial,fun v _ => ?_⟩
    exact ((one_iff ..).mp ((allows forever v B).mpr ⟨trivial,.inl (forever_diverges v)⟩)).2
  obtain ⟨v,u⟩ := h
  obtain ⟨y,p,_⟩ := (sub _ k).2 v u
  exact ((diverges_iff _).mp (forever_diverges v)).2 ⟨y,p⟩

end ordinary
end ProofSTT.Foundation
