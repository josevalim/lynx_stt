import ProofSTT.Foundation.Universe.Reduction.Frame

/-!
For any solution of the naming conditions, structural recursion
defines an isomorphism that fixes every runtime value pointwise.
-/
namespace ProofSTT.Foundation.Universe.Reduction
open Ty
universe u

abbrev Endo := Obj.{u} → Obj.{u}

def pull (p : Endo.{u}) (A : Subset.{u}) : Subset.{u} := fun x => A (p x)
def direct (p : Endo.{u}) (A : Subset.{u}) : Subset.{u} := fun y => ∃ x, A x ∧ y = p x

structure Symmetry (p : Endo.{u}) : Prop where
  inj : Function.Injective p
  onto : Function.Surjective p
  runtime : ∀ v, p (Universe.runtime v) = Universe.runtime v
  pair : ∀ x y, p (node x y) = node (p x) (p y)

namespace Frame

variable {R : Relation.{u}} (c : Frame R) {x y : Obj.{u}} {A : Subset.{u}}
include c

noncomputable def permute (x) := c.present (rep x)

theorem at_name (s) : c.permute (name s) = c.present s := (c.present_eq ..).mpr (rep_name _)

theorem pair (x y) : c.permute (node x y) = node (c.permute x) (c.permute y) :=
  c.at_name _

theorem leaf (a h) : c.permute (atom a h) = atom a h := c.at_name _

theorem runtime (v) : c.permute (Universe.runtime v) = Universe.runtime v := by
  cases v with
  | cons a b => rw [Universe.runtime,c.pair,runtime a,runtime b]
  | _ => exact c.leaf ..

theorem inj : Function.Injective c.permute := by
  intro x y e
  have t := name_eq.mpr ((c.present_eq ..).mp e)
  simpa only [name_rep] using t

theorem family {I : Type u} (f : I → Obj.{u}) :
    label R (image (c.permute ∘ f)) (c.permute (group f)) := by
  rw [group,c.at_name]
  exact c.present_group _

theorem onto : Function.Surjective c.permute := by
  let D : Subset.{u} := fun z => ∃ x, c.permute x = z
  suffices grow R D ⊑ D from fun y => c.generated D this y trivial
  rintro z (⟨a,_,rfl⟩|⟨_,_,rfl,⟨x,rfl⟩,⟨y,rfl⟩⟩|⟨t,k⟩)
  · exact ⟨_,c.runtime a⟩
  · exact ⟨_,c.pair x y⟩
  · have s := c.bound z t
    have d (i : s.Index) := k (s.enum i) (s.member i)
    let f (i) := Classical.choose (d i)
    have m : c.permute ∘ f = s.enum := funext fun i => Classical.choose_spec (d i)
    refine ⟨_,c.unique (c.family f) ⟨t,?_⟩⟩
    rw [m]; exact s.presentation

theorem symmetry : Symmetry c.permute := ⟨c.inj,c.onto,c.runtime,c.pair⟩

theorem group_reflected (h : codes (c.permute x)) : codes x := by
  obtain ⟨A,t⟩ := h
  induction x using structural with
  | l a h => rw [c.leaf] at t; exact (box_atom t).elim
  | p a b => rw [c.pair] at t; exact (box_node t).elim
  | g I f => exact ⟨_,isGroup f⟩

theorem contents_at (k : codes x) :
    pull c.permute (R (c.permute x)) = contents x := by
  obtain ⟨_,I,f,_,rfl⟩ := k
  rw [contents_group,(c.family f).2]
  funext y; apply propext
  exact ⟨by rintro ⟨i,e⟩; exact ⟨i,c.inj e⟩,by rintro ⟨i,rfl⟩; exact ⟨i,rfl⟩⟩

theorem representation (A : Subset.{u}) :
    pull c.permute (label R A) = boxes (pull c.permute A) := by
  apply Ty.ext
  · rintro x ⟨h,rfl⟩
    rw [c.contents_at (c.group_reflected h)]
    exact box_contents (c.group_reflected h)
  · intro x k
    have h : codes x := ⟨_,k⟩
    refine ⟨?_,?_⟩
    · obtain ⟨_,_,_,rfl⟩ := k; exact (c.family _).1
    · funext y
      obtain ⟨z,rfl⟩ := c.onto y
      exact congrFun ((c.contents_at h).trans (contents_eq k)) z

end Frame
end ProofSTT.Foundation.Universe.Reduction
