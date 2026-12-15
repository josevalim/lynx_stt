import ProofSTT.Foundation.Universe.Size.Syntax

/-!
A proposed assignment of contents to the abstract leaves. The
conditions are stated independently of the specific names chosen.
Existence and uniqueness refer only to the abstract leaves.
-/
namespace ProofSTT.Foundation.Universe.Reduction
open Ty
universe u

abbrev Relation := Obj.{u} → Subset.{u}

def label (R : Relation.{u}) (A : Subset.{u}) : Subset.{u} :=
  fun x => codes x ∧ R x = A

def grow (R : Relation.{u}) (D : Subset.{u}) :=
  spread any ⋓ (product D D ⋓ (fun x => codes x ∧ R x ⊑ D))

structure Frame (R : Relation.{u}) : Prop where
  bound : ∀ x, codes x → IsSmall (R x)
  full : ∀ A, IsSmall A → ∃ x, label R A = one x
  generated : ∀ D, grow R D ⊑ D → any ⊑ D

theorem standard_label (A : Subset.{u}) : label contents A = boxes A := by
  apply Ty.ext
  · rintro x ⟨k,rfl⟩; exact box_contents k
  · exact fun _ h => ⟨⟨_,h⟩,contents_eq h⟩

theorem standard : Frame.{u} contents where
  bound _ h := box_small (box_contents h)
  full _ h := ⟨_,(standard_label _).trans (boxed h.witness)⟩
  generated D k x _ := by
    induction x using structural with
    | l a h => exact k _ (.inl ⟨a,trivial,atom_runtime a h⟩)
    | p a b l r => exact k _ (.inr (.inl (at_node.mpr ⟨l trivial,r trivial⟩)))
    | g I f ih =>
      apply k; right; right
      refine ⟨⟨_,isGroup _⟩,?_⟩
      rw [contents_group]
      rintro _ ⟨i,rfl⟩; exact ih i trivial

namespace Frame

variable {R : Relation.{u}} (c : Frame R) {x y : Obj.{u}} {A : Subset.{u}}
include c

theorem unique (k : label R A x) (h : label R A y) : x = y := by
  obtain ⟨t,e⟩ := c.full _ (k.2 ▸ c.bound _ k.1)
  exact ((congrFun e _).mp k : x = t).trans ((congrFun e _).mp h : y = t).symm

noncomputable def pick (p : IsSmall A) := Classical.choose (c.full A p)
theorem picked (p : IsSmall A) : label R A (c.pick p) :=
  (congrFun (Classical.choose_spec (c.full A p)) _).mpr rfl

theorem pick_eq {B} (p : IsSmall A) (q : IsSmall B) : c.pick p = c.pick q ↔ A = B := by
  refine ⟨fun h => ?_,by rintro rfl; rfl⟩
  rw [← (c.picked p).2,← (c.picked q).2,h]

noncomputable def present : Shape.{u} → Obj.{u}
  | .leaf a h => atom a h
  | .pair a b => node (present a) (present b)
  | .family _ f => c.pick (IsSmall.of_image (fun i => present (f i)))

theorem present_group {I : Type u} (f : I → Shape.{u}) :
    label R (image (fun i => c.present (f i))) (c.present (.family I f)) := c.picked _

theorem present_eq (a b : Shape.{u}) :
    c.present a = c.present b ↔ Shape.same a b := by
  induction a generalizing b with
  | leaf a h =>
    cases b with
    | leaf => exact name_eq
    | pair => exact ⟨fun e => (atom_node e).elim,fun e => e.elim⟩
    | family _ f =>
      obtain ⟨_,k⟩ := (c.present_group f).1
      exact ⟨fun e => (box_atom (e.symm ▸ k)).elim,fun e => e.elim⟩
  | pair a v p q =>
    cases b with
    | leaf => exact ⟨fun e => (node_atom e).elim,fun e => e.elim⟩
    | pair => rw [present,present,node_eq,p,q]; rfl
    | family _ f =>
      obtain ⟨_,k⟩ := (c.present_group f).1
      exact ⟨fun e => (box_node (e.symm ▸ k)).elim,fun e => e.elim⟩
  | family I f ih =>
    obtain ⟨_,k⟩ := (c.present_group f).1
    cases b with
    | leaf => exact ⟨fun e => (box_atom (e ▸ k)).elim,fun e => e.elim⟩
    | pair => exact ⟨fun e => (box_node (e ▸ k)).elim,fun e => e.elim⟩
    | family J g =>
      rw [present,present,c.pick_eq]
      constructor
      · intro h
        constructor
        · intro i
          obtain ⟨j,e⟩ := (congrFun h _).mp ⟨i,rfl⟩
          exact ⟨j,(ih ..).mp e⟩
        · intro j
          obtain ⟨i,e⟩ := (congrFun h _).mpr ⟨j,rfl⟩
          exact ⟨i,(ih ..).mp e.symm⟩
      · intro h
        apply Ty.ext
        · rintro _ ⟨i,rfl⟩; obtain ⟨j,e⟩ := h.1 i; exact ⟨j,(ih ..).mpr e⟩
        · rintro _ ⟨j,rfl⟩; obtain ⟨i,e⟩ := h.2 j; exact ⟨i,((ih ..).mpr e).symm⟩

end Frame
end ProofSTT.Foundation.Universe.Reduction
