import ProofSTT.Foundation.Omega.Domain

/-!
Semantic conditions for an anonymous presentation of the finite
levels. Only a partition of the leaves and a binary relation are
needed. The next modules express all the conditions without boxes.
-/
namespace ProofSTT.Foundation.Omega.Reduction
open Ty
open Hierarchy (Domain SetAt Tier)

def Atom : Subset
  | .pair _ _ => False
  | _ => True

def Row := Obj → Subset
def Layers := Nat → Subset

def names (L : Layers) (E : Row) (i : Nat) (X : Subset) : Subset :=
  fun z => Atom z ∧ L (i+1) z ∧ E z = X

structure Tower (L : Layers) (E : Row) : Prop where
  zero : L 0 = carrier 0
  covers : ∀ z, Atom z → ∃ i, L i z
  unique : ∀ i j z, L i z → L j z → i = j
  pairs : ∀ i x y, L i (.pair x y) ↔ L i x ∧ L i y
  bounded : ∀ i z, Atom z → L (i+1) z → E z ⊑ L i
  full : ∀ i X, X ⊑ L i → ∃ z, names L E i X = one z

theorem atom_has_level {x} (h : Atom x) : ∃ i, carrier i x := by
  cases x with
  | base v k =>
    refine ⟨0,v,?_⟩
    cases v <;> first | contradiction | rfl
  | box i X => exact ⟨i+1,Hierarchy.box X,rfl⟩
  | pair => contradiction

theorem atom_above {i x} (h : Atom x) (m : carrier (i+1) x) :
    ∃ X : SetAt i, x = .box i X := by
  obtain ⟨x,rfl⟩ := m
  change Tier (Domain i) at x
  cases x with
  | box X => exact ⟨X,rfl⟩
  | pair => contradiction

theorem pair_level (i x y) :
    carrier i (.pair x y) ↔ carrier i x ∧ carrier i y := by
  constructor
  · rintro ⟨v,e⟩
    cases i with
    | zero =>
      change Val at v
      cases v <;> try contradiction
      rename_i a b
      exact ⟨⟨a,(Obj.pair.inj e).1⟩,b,(Obj.pair.inj e).2⟩
    | succ i =>
      change Tier (Domain i) at v
      cases v with
      | box => contradiction
      | pair a b => exact ⟨⟨a,(Obj.pair.inj e).1⟩,b,(Obj.pair.inj e).2⟩
  · rintro ⟨⟨a,rfl⟩,b,rfl⟩
    exact ⟨_,(embed_pair i a b).symm⟩

theorem standard_names {X : Subset} {i} (m : X ⊑ carrier i) :
    names carrier contents i X = one (.box i (slice i X)) := by
  funext z; apply propext
  constructor
  · rintro ⟨h,k,rfl⟩
    obtain ⟨Y,rfl⟩ := atom_above h k
    rw [contents,slice_spread]; rfl
  · rintro rfl
    exact ⟨trivial,belongs (Hierarchy.box _),spread_slice m⟩

theorem standard : Tower carrier contents where
  zero := rfl
  covers _ := atom_has_level
  unique _ _ _ := Omega.unique
  pairs := pair_level
  bounded := by
    intro i z h k
    obtain ⟨X,rfl⟩ := atom_above h k
    exact spread_in X
  full _ _ m := ⟨_,standard_names m⟩

/-- A coding at one level, independent of the actual choice of labels. -/
structure Frame {α : Type} (f : α → Obj) (A : Subset) : Prop where
  inj : Function.Injective f
  into : ∀ x, A (f x)
  onto : ∀ z, A z → ∃ x, z = f x

def image {α : Type} (f : α → Obj) (X : Ty α) : Subset :=
  fun z => ∃ x, X x ∧ z = f x

namespace Frame
variable {α : Type} {f : α → Obj} {A : Subset} (k : Frame f A)
include k

theorem image_in (X : Ty α) : image f X ⊑ A := by
  rintro _ ⟨x,_,rfl⟩; exact k.into x

theorem at_image (X : Ty α) (x : α) : image f X (f x) ↔ X x := by
  constructor
  · rintro ⟨y,m,e⟩; rwa [k.inj e]
  · exact fun m => ⟨x,m,rfl⟩

theorem image_inj : Function.Injective (image f) := by
  intro X Y e
  funext x; exact propext ((k.at_image ..).symm.trans (by rw [e,k.at_image]))

theorem restore {X} (m : X ⊑ A) : image f (fun x => X (f x)) = X := by
  funext z; apply propext
  constructor
  · rintro ⟨x,u,rfl⟩; exact u
  · intro h
    obtain ⟨x,rfl⟩ := k.onto z (m z h)
    exact ⟨_,h,rfl⟩

end Frame
end ProofSTT.Foundation.Omega.Reduction
