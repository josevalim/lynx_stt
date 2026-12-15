import ProofSTT.Foundation.Universe.Relative.Transport

/-! Binding and substitution for evaluations on a hereditary domain. -/
namespace ProofSTT.Foundation.Universe.Relative
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Strata
open Reduction (Relation pull direct Frame Symmetry label)
universe u

variable {ρ : Env.{u}} {a b d p j : Term}

variable {A B D U V : Subset.{u}} {x y : Obj.{u}}
variable (c : Hereditary U)

theorem agree_on {n : Nat} {σ : Env.{u}} (s : a.valid n)
    (e : ∀ i, i < n → ρ i = σ i) : within D ρ a = within D σ a := by
  have t : valid (n+1) (.var 0) := by simp [valid]
  have h : ∀ i, i < n+1 → push D ρ i = push D σ i := by
    rintro (_|i) k
    · rfl
    · exact e i (Nat.lt_of_succ_lt_succ k)
  have k := scope_eq (restrict_valid t (Term.valid_up s)) h
  rwa [eval_restrict,eval_restrict,eval_var,eval_var,push,push,local_up,local_up] at k

theorem closed (s : a.valid 0) (ρ σ : Env.{u}) : within D ρ a = within D σ a :=
  agree_on s (fun _ k => (Nat.not_lt_zero _ k).elim)

theorem agree {σ : Env.{u}} (m : ∀ i, D ⋒ ρ i = D ⋒ σ i) (t : Term) :
    within D ρ t = within D σ t := by
  have shift {ρ σ : Env.{u}} (h : ∀ i, D ⋒ ρ i = D ⋒ σ i) (X) :
      ∀ i, D ⋒ push X ρ i = D ⋒ push X σ i := by
    rintro (_|i); exact rfl; exact h i
  induction t generalizing ρ σ <;> simp only [within,m]
  case iUnion a b l r => simp only [l m,fun X => r (shift m X)]
  case all b ih => simp only [fun X => ih (shift m X)]
  all_goals first | (rename_i l r; rw [l m,r m]) | (rename_i h; rw [h m])

include c in
theorem subst (ρ : Env.{u}) (s) (a : Term) :
    within (domain U) ρ (a.bind s) =
      within (domain U) (fun i => within (domain U) ρ (s i)) a := by
  have shift (X) (ρ : Env.{u}) (s : Nat → Term) (t : Term) :
      within (domain U) (fun i => within (domain U) (push X ρ) (Term.liftSub s i)) t =
      within (domain U) (push X (fun i => within (domain U) ρ (s i))) t := by
    apply agree
    rintro (_|i)
    · exact mask (A := domain U ⋒ X) (fun _ h => h.1)
    · rw [Term.liftSub,Foundation.push,local_up,push]
  induction a generalizing ρ s <;> simp only [Term.bind,within]
  case var i => exact (mask (bound c.toClosed ρ (s i))).symm
  case iUnion a b l r => simp only [l,r,shift]
  case all b ih => simp only [ih,shift]
  all_goals first | (rename_i l r; rw [l,r]) | (rename_i h; rw [h])

end ProofSTT.Foundation.Universe.Relative
