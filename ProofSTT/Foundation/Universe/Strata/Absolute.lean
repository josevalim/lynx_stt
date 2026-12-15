import ProofSTT.Foundation.Universe.Strata.Relative

/-!
Every operation, including full type quantification and boxing, is
absolute when moving a domain to a larger ambient model. Intersecting
the box with the old domain prevents creation of new names.
-/
namespace ProofSTT.Foundation.Universe.Strata
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
universe u

variable {ρ : Env.{u}} {a b d p j : Term}

variable {A B D U : Subset.{u}} {x : Obj.{u}}

theorem higher_inclusion : higherSet A ⊑ higherSet B ↔ A ⊑ B :=
  ⟨fun h _ p => at_higher.mp (h _ (at_higher.mpr p)),higher_mono⟩

theorem higher_box_iff : boxes (higherSet A) (higher x) ↔ boxes A x := by
  refine ⟨fun h => ?_,higher_boxes⟩
  have t := (lower_closed codes_closed).names x ⟨_,h⟩
  have e := contents_eq h
  rw [higher_contents] at e
  have k : contents x = A := by simpa only [lower_higher] using congrArg lowerSet e
  rw [← k]; exact box_contents t

theorem lift_eq {C : Subset.{u+1}} (h : C ⊑ higherSet D)
    (e : ∀ x, C (higher x) ↔ A x) : higherSet A = C := by
  apply Ty.ext
  · rintro _ ⟨x,p,rfl⟩; exact (e x).mpr p
  · intro y p; obtain ⟨x,_,rfl⟩ := h _ p; exact at_higher.mpr ((e x).mp p)

theorem higher_slice : slice (higherSet A) = slice A := by
  funext x; apply propext; unfold slice; rw [← higher_runtime.{u},at_higher]

def raise (ρ : Env.{u}) : Env.{u+1} := fun i => higherSet (ρ i)
theorem raise_push (X : Subset.{u}) : raise (push X ρ) = push (higherSet X) (raise ρ) := by
  funext i; cases i <;> rfl

theorem absolute (c : Hereditary U) (ρ : Env.{u}) (t : Term) :
    higherSet (within (domain U) ρ t) =
      within (domain (higherSet U)) (raise ρ) t := by
  induction t generalizing ρ with
  | bot => exact higher_empty
  | lit v => rw [within,within,higher_point,higher_runtime]
  | var i =>
    rw [← higher_universe,within,within]
    exact lift_eq (D := domain U) (fun _ h => h.1)
      (by intro x; simp only [Ty.meet,raise,at_higher])
  | prod a b l r => rw [within,within,higher_product,l,r]
  | arr a b l r => rw [within,within,← l,← r,arrow,arrow,higher_spread,higher_slice,higher_slice]
  | join a b l r | meet a b l r =>
    apply lift_eq (D := domain U) (by rw [higher_universe]; exact bound c.raised.toClosed _ _)
    intro x; simp only [within,← l,← r,Ty.join,Ty.meet,at_higher]
  | neg a ih | box a ih =>
    apply lift_eq (D := domain U) (by rw [higher_universe]; exact bound c.raised.toClosed _ _)
    intro x; rw [within,within,← ih,← higher_universe]
    simp only [Ty.meet,Ty.neg,higher_box_iff,at_higher]
  | iUnion a b l r =>
    apply lift_eq (D := domain U) (by rw [higher_universe]; exact bound c.raised.toClosed _ _)
    intro x
    rw [within,within,← l]
    have m (y) := r (push (one y) ρ)
    simp only [raise_push,higher_point] at m
    constructor
    · rintro ⟨_,⟨y,h,rfl⟩,k⟩; rw [← m,at_higher] at k; exact ⟨_,h,k⟩
    · rintro ⟨y,h,k⟩; exact ⟨_,at_higher.mpr h,by rwa [← m,at_higher]⟩
  | all b ih =>
    apply lift_eq (D := domain U) (by rw [higher_universe]; exact bound c.raised.toClosed _ _)
    intro x
    have m (X) := ih (push X ρ)
    simp only [raise_push] at m
    rw [within,within]
    constructor
    · intro h X t
      have k := h (higherSet X) (by rw [← higher_universe]; exact higher_mono t)
      rwa [← m,at_higher] at k
    · intro h X t
      rw [← higher_universe] at t
      rw [← higher_lower t,← m,at_higher]; exact h _ (lower_sub t)

theorem host_transfer (ρ : Env.{u}) (a : Term) :
    higherSet (eval ρ a) =
      within (higherSet.{u} any) (raise ρ) a := by
  simpa only [← higher_universe,outer,within_all] using absolute outer_hereditary ρ a

theorem stage_transfer {i} (h : Supports.{u} i) (ρ : Env.{u}) (a : Term) :
    higherSet (eval ρ (model (inner i) a)) = eval (raise ρ) (model (inner i) a) := by
  simp only [eval_model,eval_inner,absolute (hereditary i),higher_stage h]

end ProofSTT.Foundation.Universe.Strata
