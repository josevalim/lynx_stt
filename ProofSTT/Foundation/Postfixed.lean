import ProofSTT.Foundation.Recursive

/-!
Greatest fixed points from the same type quantifier. The union of
post-fixed points is defined for all bodies. A recursive equation
requires monotonicity evidence, exactly as with the least fixed point.
-/
namespace ProofSTT.Foundation
open Ty

namespace T

def nu (b : T) := ex (whenTrue (inc (.var 0) b) (.var 0))

theorem eval_nu (op : Arrow) (ρ : Model) (b : T) (v : Val) :
    eval op ρ b.nu v ↔ ∃ X, X ⊑ eval op (push X ρ) b ∧ X v := by
  simp only [nu,eval_ex,eval_when,eval_inc,eval_var,push,exists_eq_left]

theorem den_nu (ρ : Model) (b : T) (v : Val) :
    b.nu.den ρ v ↔ ∃ X, X ⊑ b.den (push X ρ) ∧ X v := eval_nu ..

theorem scoped_nu {n} {b : T} (h : b.scopedAt (n+1)) : b.nu.scopedAt n := by
  simp [nu,ex,whenTrue,inc,notP,squash,truth,diff,nil,up,rename,scopedAt,h]

theorem up_nu (b : T) : b.nu.up = b.under.nu := rfl

theorem coinduct (ρ : Model) {b : T} {I : VTy} (k : I ⊑ b.den (push I ρ)) :
    I ⊑ b.nu.den ρ :=
  fun _ m => (den_nu ..).mpr ⟨_,k,m⟩

theorem nu_fixed (ρ : Model) {b : T} (h : b.MonotoneAt ρ) :
    b.nu.den ρ = (b.inst b.nu).den ρ := by
  rw [den_inst]
  have k : b.nu.den ρ ⊑ b.den (push (b.nu.den ρ) ρ) := by
    intro x m
    obtain ⟨_,l,p⟩ := (den_nu ..).mp m
    exact h (coinduct ρ l) _ (l x p)
  exact Ty.ext k (coinduct ρ (h k))

def corecursive? (b : T) := if b.positive then some b.nu else none

theorem corecursive_sound (ρ : Model) {b t : T} (h : b.corecursive? = some t) :
    t.den ρ = (b.inst t).den ρ ∧ ∀ X, X ⊑ b.den (push X ρ) → X ⊑ t.den ρ := by
  unfold corecursive? at h
  split at h
  · cases h; exact ⟨nu_fixed ρ (mono ‹b.positive› ρ),fun _ => coinduct ρ⟩
  · contradiction

end T

end ProofSTT.Foundation
