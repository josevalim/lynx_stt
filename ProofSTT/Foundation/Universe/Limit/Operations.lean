import ProofSTT.Foundation.Universe.Limit.Ladder

/-! Interpretation of Boolean operations, arrows, ordered pairs
and the entire family of old rank-indexed boxes. -/
namespace ProofSTT.Foundation.Universe.Limit
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Hierarchy (Domain SetAt Tier)
universe u

def lift (A : Omega.Subset) : Subset.{u} := follow send A
def lower (A : Subset.{u}) : Omega.Subset := A ∘ send

variable {A B : Omega.Subset} {x : Omega.Obj} {C : Subset.{u}}

@[simp] theorem lift_send : lift.{u} A (send x) ↔ A x := follow_at send_inj
@[simp] theorem lower_lift (A) : lower.{u} (lift A) = A := by funext x; exact propext lift_send

theorem lift_sub : lift.{u} A ⊑ lift B ↔ A ⊑ B := by
  refine ⟨fun h x p => lift_send.mp (h _ (lift_send.mpr p)),?_⟩
  rintro h _ ⟨x,p,rfl⟩; exact ⟨x,h _ p,rfl⟩

theorem lift_lower (C : Subset.{u}) : lift (lower C) = carrier ⋒ C := by
  apply Ty.ext
  · rintro _ ⟨x,h,rfl⟩; exact ⟨⟨x,trivial,rfl⟩,h⟩
  · rintro _ ⟨⟨x,_,rfl⟩,h⟩; exact ⟨x,h,rfl⟩

@[simp] theorem lower_one (x) : lower.{u} (one (send x)) = one x := by
  funext y; simp [lower,one]

theorem onCarrier {D : Subset.{u}} (p : D ⊑ carrier) (h : ∀ x, D (send x) ↔ A x) :
    D = lift A := by
  apply Ty.ext
  · intro y k
    obtain ⟨x,_,rfl⟩ := p _ k
    exact lift_send.mpr ((h x).mp k)
  · rintro _ ⟨x,k,rfl⟩; exact (h x).mpr k

theorem lift_into (A) : lift.{u} A ⊑ carrier := by
  rintro _ ⟨x,_,rfl⟩; exact ⟨x,trivial,rfl⟩

theorem lift_prod (A B) : product.{u} (lift A) (lift B) = lift (Omega.product A B) := by
  apply Ty.ext
  · rintro _ ⟨_,_,rfl,⟨x,p,rfl⟩,⟨y,q,rfl⟩⟩
    exact ⟨.pair x y,⟨p,q⟩,rfl⟩
  · rintro _ ⟨x,p,rfl⟩
    cases x with
    | pair x y => exact at_node.mpr ⟨lift_send.mpr p.1,lift_send.mpr p.2⟩
    | _ => contradiction

theorem lift_spread (A : VTy) : lift.{u} (Omega.spread (i := 0) A) = spread A := by
  apply Ty.ext
  · rintro _ ⟨_,⟨x,h,rfl⟩,rfl⟩; exact ⟨x,h,send_runtime x⟩
  · rintro _ ⟨v,h,rfl⟩; exact ⟨_,⟨_,h,rfl⟩,(send_runtime _).symm⟩

theorem lift_slice (A) : slice.{u} (lift A) = Omega.slice 0 A := by
  funext x
  change lift A (runtime x) = A (Omega.runtime x)
  rw [← send_runtime]; exact propext lift_send

theorem lift_arrow (A B) : arrow.{u} (lift A) (lift B) = lift (Omega.arrow A B) := by
  rw [arrow,Omega.arrow,lift_slice,lift_slice,lift_spread]

theorem lift_rank (i) (A) :
    level.{u} i ⋒ lift A = follow (embed i) (Omega.slice i A) := by
  have t (v : Domain i) : lift.{u} A (embed i v) ↔ A (Omega.embed i v) := by
    rw [← send_embed]; exact lift_send
  apply Ty.ext
  · rintro _ ⟨⟨v,_,rfl⟩,k⟩; exact ⟨v,(t v).mp k,rfl⟩
  · rintro _ ⟨v,k,rfl⟩; exact ⟨⟨v,trivial,rfl⟩,(t v).mpr k⟩

def component (s : Term) :=
  Term.iUnion numbers (.prod (.var 0) (.box (.meet (rankAt (.var 0)) s.up)))

theorem component_valid {n} {s : Term} (h : s.valid n) : (component s).valid n := by
  have u := Term.weaken numbers_valid (Nat.zero_le n)
  have v : (rankAt (.var 0)).valid (n+1) := rank_valid (by simp [valid])
  simp [component,valid,h,u,v]

theorem eval_component {ρ : Env.{u}} {s} (h : eval ρ s = lift A) :
    eval ρ (component s) = lift (Omega.boxes A) := by
  have t (i : Nat) :
      eval (push (one (num i)) ρ) (.prod (.var 0) (.box (.meet (rankAt (.var 0)) s.up))) =
      one (send (.box i (Omega.slice i A))) := by
    rw [eval_prod,eval_box,eval_meet,rank_eq (i := i) rfl,eval_up,h,lift_rank,
      boxed (follows _ _).witness,eval_var,push,product_one]; rfl
  unfold component
  rw [eval_iu,eval_numbers]
  apply Ty.ext
  · rintro z ⟨_,⟨i,rfl⟩,p⟩; exact ⟨_,⟨i,rfl⟩,(congrFun (t i) z).mp p⟩
  · rintro _ ⟨_,⟨i,rfl⟩,rfl⟩; exact ⟨_,num_in i,(congrFun (t i) _).mpr rfl⟩

end ProofSTT.Foundation.Universe.Limit
