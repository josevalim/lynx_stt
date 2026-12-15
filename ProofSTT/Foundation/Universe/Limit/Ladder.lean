import ProofSTT.Foundation.Universe.Limit.Pairing

/-!
Recover all rank numbers and their objects uniformly. Only the index
is a numeral. The individual domains are generally uncountable.
-/
namespace ProofSTT.Foundation.Universe.Limit
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Hierarchy (Domain SetAt Tier)
universe u

def layer := Term.join (.prod truth region)
  (.iUnion numbers (.prod (.prod truth (.var 0))
    (above (.var 0) (Term.fiber (.var 1) (.var 0)))))
def ladder := mu layer
def rankAt (j : Term) := Term.fiber ladder j
def mixedTy := hull (.iUnion numbers (rankAt (.var 0)))

theorem layer_positive : layer.positive := by decide +kernel
theorem ladder_valid : ladder.valid 0 := by decide +kernel
theorem mixed_valid : mixedTy.valid 0 := by decide +kernel
theorem rank_valid {j : Term} {n} (h : j.valid n) : (rankAt j).valid n :=
  fiber_valid (Term.weaken ladder_valid (Nat.zero_le n)) h

def rows : Subset.{u} := fun z => ∃ i x, level i x ∧ z = node (num i) x

theorem at_row (i) : fiber.{u} rows (num i) = level i := by
  funext x; simp [fiber,rows]

variable (ρ : Env.{u}) (X : Subset.{u}) (z : Obj.{u})

theorem layer_eq :
    eval (push X ρ) layer z ↔
      (∃ x, level 0 x ∧ z = node (num 0) x) ∨
      ∃ i x, successor i (fiber X (num i)) x ∧ z = node (num (i+1)) x := by
  have t (i : Nat) :
      eval (push (one (num i)) (push X ρ)) (above (.var 0) (Term.fiber (.var 1) (.var 0))) =
      successor i (fiber X (num i)) := by
    rw [eval_above (i := i) rfl]
    apply congrArg (successor i)
    funext y; exact propext (eval_fiber _ _ _ rfl)
  rw [layer,eval_join,eval_prod,eval_truth,eval_region,join,eval_union,eval_numbers]
  apply or_congr
  · exact ⟨by rintro ⟨_,x,rfl,rfl,h⟩; exact ⟨x,h,rfl⟩,
      by rintro ⟨x,h,rfl⟩; exact ⟨_,_,rfl,rfl,h⟩⟩
  · constructor
    · rintro ⟨_,⟨i,rfl⟩,h⟩
      rw [eval_prod,eval_prod,eval_truth,eval_var,push,product_one,t] at h
      obtain ⟨_,x,rfl,rfl,e⟩ := h
      exact ⟨i,x,e,rfl⟩
    · rintro ⟨i,x,h,rfl⟩
      refine ⟨_,num_in i,?_⟩
      rw [eval_prod,eval_prod,eval_truth,eval_var,push,product_one,t]
      exact at_node.mpr ⟨rfl,h⟩

theorem ladder_eq : eval ρ ladder = rows := by
  apply Ty.ext
  · apply mu_least
    intro z h
    rcases (layer_eq ..).mp h with ⟨x,p,rfl⟩|⟨i,x,p,rfl⟩
    · exact ⟨0,x,p,rfl⟩
    · rw [at_row,rank_step] at p
      exact ⟨i+1,x,p,rfl⟩
  · rintro _ ⟨i,x,p,rfl⟩
    apply (eval_mu ..).mpr
    intro Y k
    induction i generalizing x with
    | zero => exact k _ ((layer_eq ..).mpr (.inl ⟨x,p,rfl⟩))
    | succ i ih =>
      rw [← rank_step] at p
      have m : level i ⊑ fiber Y (num i) := ih
      exact k _ ((layer_eq ..).mpr (.inr ⟨i,x,successor_mono i m x p,rfl⟩))

theorem rank_eq {ρ : Env.{u}} {j : Term} {i} (h : eval ρ j = one (num i)) :
    eval ρ (rankAt j) = level i := by
  funext x; rw [rankAt,eval_fiber _ _ _ h,ladder_eq,← at_row i]; rfl

theorem mixed_eq : eval ρ mixedTy = carrier := by
  rw [mixedTy,eval_hull,← mixed]
  apply congrArg Pairing
  funext x; apply propext
  rw [eval_union,eval_numbers]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,k⟩
    rw [rank_eq (i := i) rfl] at k; exact ⟨i,k⟩
  · rintro ⟨i,k⟩; exact ⟨_,num_in i,by rwa [rank_eq (i := i) rfl]⟩

end ProofSTT.Foundation.Universe.Limit
