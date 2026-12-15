import ProofSTT.Foundation.Universe.Size.Comparison

/-!
Each collection has a small type of children. Give them distinct
indices from D when possible. The two positions of a pair use runtime
tags and require no assumptions about D.
-/
namespace ProofSTT.Foundation.Universe.Size
open Ty
universe u

variable {A D S : Subset.{u}} {x y z p d l : Obj.{u}}

def token := Val.atom "set"

def Edge (D : Subset.{u}) (x d y : Obj.{u}) :=
  (∃ a b, x = node a b ∧
    ((d = runtime .nil ∧ y = a) ∨ (d = runtime token ∧ y = b))) ∨
  (∃ (f : Fits (contents x) D) (p : contents x y),
    d = (Classical.choose f ⟨y,p⟩).val)

theorem at_pair {a b} : Edge D (node a b) d y ↔
    (d = runtime .nil ∧ y = a) ∨ (d = runtime token ∧ y = b) := by
  constructor
  · rintro (⟨_,_,e,k⟩|⟨_,h,_⟩)
    · obtain ⟨rfl,rfl⟩ := node_eq.mp e; exact k
    · rw [contents_node] at h; contradiction
  · exact fun k => .inl ⟨_,_,rfl,k⟩

theorem at_code (h : codes x) : Edge D x d y ↔
    ∃ (f : Fits (contents x) D) (p : contents x y),
      d = (Classical.choose f ⟨y,p⟩).val := by
  refine ⟨?_,Or.inr⟩
  rintro (⟨_,_,rfl,_⟩|k)
  · obtain ⟨_,p⟩ := h; exact (box_node p).elim
  · exact k

theorem Edge.at_left (D : Subset.{u}) (a b) :
    Edge D (node a b) (runtime .nil) a := at_pair.mpr (.inl ⟨rfl,rfl⟩)
theorem Edge.at_right (D : Subset.{u}) (a b) :
    Edge D (node a b) (runtime token) b := at_pair.mpr (.inr ⟨rfl,rfl⟩)

theorem Edge.member (h : codes x) (q : Edge D x d y) : contents x y := by
  obtain ⟨_,p,_⟩ := (at_code h).mp q; exact p

theorem Edge.det (k : Edge D x d y) (m : Edge D x d z) : y = z := by
  induction x using structural with
  | l a h =>
    rcases k with ⟨_,_,e,_⟩|⟨_,p,_⟩
    · exact (atom_node e).elim
    · rw [contents_atom] at p; contradiction
  | p a b =>
    rcases at_pair.mp k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases at_pair.mp m with ⟨e,rfl⟩|⟨e,rfl⟩ <;> first | rfl | cases runtime_inj e
  | g I f =>
    have c : codes (group f) := ⟨_,isGroup _⟩
    obtain ⟨p,h,rfl⟩ := (at_code c).mp k
    obtain ⟨_,q,e⟩ := (at_code c).mp m
    exact congrArg Subtype.val (Classical.choose_spec p (a₁ := ⟨y,h⟩)
      (a₂ := ⟨z,q⟩) (Subtype.ext e))

theorem Edge.symbol (k : Edge D x d y) : (D ⋓ spread any) d := by
  rcases k with ⟨_,_,_,⟨rfl,_⟩|⟨rfl,_⟩⟩|⟨f,p,rfl⟩
  · exact .inr ⟨_,trivial,rfl⟩
  · exact .inr ⟨_,trivial,rfl⟩
  · exact .inl (Classical.choose f ⟨_,p⟩).property

structure Bounded (S D : Subset.{u}) : Prop where
  pair : ∀ {x y}, S (node x y) → S x ∧ S y
  descend : ∀ {x}, S x → contents x ⊑ S
  branch : ∀ {x}, S x → Fits (contents x) D

theorem Bounded.reaches (h : Bounded S D) (m : S x) (k : contents x y) :
    ∃ d, Edge D x d y := ⟨_,.inr ⟨h.branch m,k,rfl⟩⟩

theorem bounded_top (p : ¬IsSmall D) : Bounded any D where
  pair _ := ⟨trivial,trivial⟩
  descend _ _ _ := trivial
  branch {x} _ := by
    apply Fits.large _ p
    induction x using structural with
    | l => rw [contents_atom]; exact IsSmall.bot
    | p => rw [contents_node]; exact IsSmall.bot
    | g => rw [contents_group]; exact IsSmall.of_image _

end ProofSTT.Foundation.Universe.Size
