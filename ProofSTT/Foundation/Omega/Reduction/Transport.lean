import ProofSTT.Foundation.Omega.Reduction.Laws

/-! Transport of the original operations along a change of names.
The arrow uses only the runtime component, which is fixed pointwise.
-/
namespace ProofSTT.Foundation.Omega.Reduction
open Term Ty

def adjust (p : Obj → Obj) (ρ : Env) := fun i => pull p (ρ i)

theorem adjust_push (p) (ρ : Env) (X) :
    adjust p (push X ρ) = push (pull p X) (adjust p ρ) := by
  funext k; cases k <;> rfl

theorem adjust_empty (p) : adjust p emptyEnv = emptyEnv := rfl
theorem adjust_up (p X ρ t) :
    eval (adjust p (push X ρ)) (Term.up t) = eval (adjust p ρ) t := by
  rw [adjust_push,eval_up]

namespace Symmetry

variable {p} (k : Symmetry p)
include k

theorem pull_one (x) : pull p (one (p x)) = one x :=
  funext fun _ => propext ⟨fun h => k.inj h,congrArg p⟩

theorem pull_runtime (v) : pull p (one (Omega.runtime v)) = one (Omega.runtime v) := by
  simpa only [k.runtime] using k.pull_one (Omega.runtime v)

theorem pull_onto (A) : pull p (image p A) = A := by
  funext z; apply propext
  constructor
  · rintro ⟨x,m,e⟩; rwa [k.inj e]
  · exact fun m => ⟨_,m,rfl⟩

theorem row_pair {x a b} (e : p x = .pair a b) :
    ∃ u v, x = .pair u v ∧ a = p u ∧ b = p v := by
  obtain ⟨u,rfl⟩ := k.onto a
  obtain ⟨v,rfl⟩ := k.onto b
  exact ⟨u,v,k.inj (e.trans (k.pair ..).symm),rfl,rfl⟩

theorem pull_prod (A B) : pull p (product A B) = product (pull p A) (pull p B) := by
  funext x; apply propext
  constructor
  · intro h
    change product A B (p x) at h
    cases e : p x <;> rw [e] at h <;> try contradiction
    obtain ⟨u,v,rfl,rfl,rfl⟩ := k.row_pair e
    exact h
  · intro h
    cases x <;> try contradiction
    rw [pull,k.pair]
    exact h

theorem pull_zero (A) : slice 0 (pull p A) = slice 0 A := by
  funext v
  change A (p (Omega.runtime v)) = _
  rw [k.runtime]; rfl

theorem pull_ground (A : Hierarchy.SetAt 0) : pull p (spread A) = spread A := by
  funext z; apply propext
  constructor
  · rintro ⟨x,m,e⟩; exact ⟨x,m,k.inj (e.trans (k.runtime x).symm)⟩
  · rintro ⟨x,m,rfl⟩; exact ⟨x,m,k.runtime _⟩

theorem pull_arrow (A B) : pull p (arrow A B) = arrow (pull p A) (pull p B) := by
  rw [arrow,arrow,k.pull_ground,k.pull_zero,k.pull_zero]

theorem sub (A B : Subset) : pull p A ⊑ pull p B ↔ A ⊑ B := by
  constructor
  · intro h z
    obtain ⟨x,rfl⟩ := k.onto z
    exact h x
  · exact fun h x => h (p x)

theorem adjust_single (ρ : Env) (x) :
    adjust p (push (one (p x)) ρ) = push (one x) (adjust p ρ) := by
  rw [adjust_push,k.pull_one]

end Symmetry
end ProofSTT.Foundation.Omega.Reduction
