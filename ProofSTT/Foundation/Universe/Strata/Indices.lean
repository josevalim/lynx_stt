import ProofSTT.Foundation.Universe.Strata.Syntax

/-!
Numeral-indexed universes. The pointwise equations use a relation
variable, so they also determine the answer for levels that are too
large to be values in the ambient universe.
-/
namespace ProofSTT.Foundation.Universe.Strata
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
universe u

variable {ρ : Env.{u}} {a b d p j : Term}

def law (r : Term) := Term.meet (eqv (Term.fiber r truth) (inner 0))
  (every numbers (eqv (Term.fiber r.up (.prod truth (.var 0)))
    (nextTy (Term.fiber r.up (.var 0)))))

def towerAt (j : Term) := ex (select (law (.var 0)) (Term.fiber (.var 0) j.up))
def limitTy := leastTy (.iUnion numbers (towerAt (.var 0)))
def unbounded := every numbers (small (towerAt (.var 0)))

def Solution (R : Subset.{u}) : Prop :=
  fiber R (num 0) = stage 0 ∧
  ∀ i, fiber R (num (i+1)) = successor (fiber R (num i))

theorem Solution.exact {R : Subset.{u}} (p : Solution R) (i : Nat) :
    fiber R (num i) = stage i := by
  induction i with
  | zero => exact p.1
  | succ i ih => rw [p.2,ih]; rfl

theorem solve : ∃ R : Subset.{u}, Solution R := by
  let R : Subset.{u} := fun y => ∃ i : Nat, ∃ x, y = node (num i) x ∧ stage i x
  have t (i : Nat) : fiber R (num i) = stage i := by
    funext x; simp [R,fiber,and_assoc]
  refine ⟨R,t 0,fun i => ?_⟩
  rw [t,t]; rfl

theorem row {x : Obj.{u}} (e : eval ρ j = one x) (t : Term) :
    eval ρ (Term.fiber t j) = fiber (eval ρ t) x := by
  funext y; exact propext (eval_fiber _ _ _ e)

theorem holds_law : holds ρ (law d) ↔ Solution (eval ρ d) := by
  have s (i : Nat) : eval (push (one (num i)) ρ) (.prod truth (.var 0)) = one (num (i+1)) :=
    product_one (runtime .nil) (num i)
  have z : eval ρ truth = one (num 0) := rfl
  have t (i) : eval (push (one (num i)) ρ) (.var 0) = one (num i) := rfl
  simp only [law,holds_both,holds_eqv,eval_inner,holds_every,eval_numbers,row z,Solution]
  apply and_congr_right
  intro _
  constructor
  · intro h i
    have e := h _ (num_in i)
    rwa [row (s i),eval_next,row (t i),eval_up] at e
  · rintro h _ ⟨i,rfl⟩
    rw [row (s i),eval_next,row (t i),eval_up,h]

theorem eval_at {i} (e : eval ρ j = one (num i)) :
    eval ρ (towerAt j) = stage i := by
  have t (R : Subset.{u}) : eval (push R ρ) j.up = one (num i) := (eval_up _ _ _).trans e
  funext y
  simp only [towerAt,eval_ex,eval_select,holds_law,row (t _),eval_var,push]
  apply propext
  constructor
  · rintro ⟨_,h,q⟩; rwa [h.exact] at q
  · intro h
    obtain ⟨R,p⟩ := solve.{u}
    exact ⟨_,p,by rwa [p.exact]⟩

theorem eval_limit : eval ρ limitTy = limit := by
  rw [limitTy,eval_least]
  apply congrArg least
  funext y; apply propext
  rw [eval_union,eval_numbers]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,h⟩
    exact ⟨stage i,⟨i,rfl⟩,by rwa [eval_at (i := i) rfl] at h⟩
  · rintro ⟨_,⟨i,rfl⟩,h⟩
    exact ⟨_,num_in i,by rwa [eval_at (i := i) rfl]⟩

theorem holds_unbounded : holds ρ unbounded ↔ ∀ i, Supports.{u} i := by
  rw [unbounded,holds_every,eval_numbers]
  constructor
  · intro h i
    cases i with
    | zero => exact ground
    | succ i =>
      have e := holds_small _ _ |>.mp (h _ (num_in i))
      rwa [eval_at (i := i) rfl,← supports_iff] at e
  · rintro h _ ⟨i,rfl⟩
    rw [holds_small,eval_at (i := i) rfl,← supports_iff]; exact h _

theorem limit_valid : limitTy.valid 0 := by decide +kernel
theorem unbounded_valid : unbounded.valid 0 := by decide +kernel

end ProofSTT.Foundation.Universe.Strata
