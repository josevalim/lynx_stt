import ProofSTT.Foundation.Universe.Relative.Frame

/-! The induced bijection respects the boundary of the domain. -/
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
variable {R : Relation.{u}} (w : Local U R)
include c

theorem image_name {I : Type u} {f : I → Obj.{u}} {p : Reduction.Endo.{u}}
    (k : Function.Injective p) (e : ∀ i, domain U (p (f i)) ↔ domain U (f i)) :
    InU U (image (p ∘ f)) ↔ InU U (image f) := by
  constructor
  · intro h
    have t : Size.Fits (image f) (image (p ∘ f)) := by
      refine ⟨fun x => ⟨p x.val,?_⟩,fun a b d => Subtype.ext (k (congrArg Subtype.val d))⟩
      obtain ⟨_,i,rfl⟩ := x
      exact ⟨i,rfl⟩
    refine t.cover c.toClosed h ?_
    rintro _ ⟨i,rfl⟩
    exact (e i).mp (inhabit c.toClosed h _ ⟨i,rfl⟩)
  · intro h
    have d := c.union (B := fun x => one (p x)) h (by
      rintro _ ⟨i,rfl⟩; exact (e i).mpr (inhabit c.toClosed h _ ⟨i,rfl⟩))
    apply c.down d
    rintro _ ⟨i,rfl⟩; exact ⟨_,⟨i,rfl⟩,rfl⟩

include w

theorem preserves (x : Obj.{u}) :
    domain U ((ambient c w).permute x) ↔ domain U x := by
  induction x using structural with
  | l v h => rw [(ambient c w).leaf]
  | p a b l r => rw [(ambient c w).pair,c.at_pair,c.at_pair,l,r]
  | g I f ih =>
    rw [recognized c w ((ambient c w).family f),c.at_code (isGroup f)]
    exact image_name c (ambient c w).inj ih

theorem represents (A : Subset.{u}) :
    pull (ambient c w).permute (tag U R A) =
      domain U ⋒ boxes (pull (ambient c w).permute A) := by
  let m := ambient c w
  rw [← m.representation]
  funext x; apply propext
  constructor
  · rintro ⟨h,e⟩
    exact ⟨(preserves c w x).mp (code c.toClosed h),c.names _ h,by
      rw [enlarge,ite_eq_left h]; exact e⟩
  · rintro ⟨k,t,h⟩
    have p := c.recognize ((preserves c w _).mpr k) t
    rw [enlarge,ite_eq_left p] at h; exact ⟨p,h⟩

end ProofSTT.Foundation.Universe.Relative
