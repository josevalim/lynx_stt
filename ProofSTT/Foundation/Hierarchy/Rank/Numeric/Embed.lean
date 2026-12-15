import ProofSTT.Foundation.Hierarchy.Rank.Strict

/-!
Numerical re-encoding *at the same levels*. The image has a smaller
ambient carrier at each rank. In particular complement and quantification
over all sets will need to be relativized. Higher boxes name exact
images, including the empty set.
-/
namespace ProofSTT.Foundation.Hierarchy.Rank.Numeric
open Ty

variable {α : Type} {i : Nat}

def image (f : α → α) (A : Ty α) : Ty α := fun y => ∃ x, A x ∧ y = f x
def rangeOf (f : α → α) : Ty α := fun y => ∃ x, y = f x

theorem image_at {f : α → α} (inj : ∀ {x y}, f x = f y → x = y) (A : Ty α) (x : α) :
    image f A (f x) ↔ A x := by
  constructor
  · rintro ⟨y,m,e⟩; rwa [inj e]
  · exact fun m => ⟨x,m,rfl⟩

theorem image_inj {f : α → α} (inj : ∀ {x y}, f x = f y → x = y)
    {A B : Ty α} (h : image f A = image f B) : A = B := by
  funext x; apply propext; rw [← image_at inj A x,h,image_at inj]

theorem bounded_image (f : α → α) (A : Ty α) :
    A ⊑ rangeOf f ↔ ∃ B, A = image f B := by
  constructor
  · intro l
    refine ⟨fun x => A (f x),Ty.ext ?_ ?_⟩
    · intro z m
      obtain ⟨x,rfl⟩ := l z m
      exact ⟨x,m,rfl⟩
    · rintro _ ⟨x,m,rfl⟩; exact m
  · rintro ⟨B,rfl⟩ _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩

def tree (f : α → α) : Tier α → Tier α
  | .box A => .box (image f A)
  | .pair l r => .pair (tree f l) (tree f r)

theorem tree_inj {f : α → α} (inj : ∀ {x y}, f x = f y → x = y)
    {x y : Tier α} (h : tree f x = tree f y) : x = y := by
  induction x generalizing y with
  | box A =>
    cases y with
    | box B => exact congrArg Tier.box (image_inj inj (Tier.box.inj h))
    | pair => contradiction
  | pair a b l r =>
    cases y with
    | box => contradiction
    | pair x y =>
      obtain ⟨u,v⟩ := Tier.pair.inj h
      rw [l u,r v]

def name : (i : Nat) → Domain i → Domain i
  | 0 => fun v => Algebra.T.encode (Algebra.Upper.value v)
  | i+1 => tree (name i)

theorem injective {x y : Domain i} (h : name i x = name i y) : x = y := by
  induction i with
  | zero => exact (Algebra.Upper.value_eq ..).mp (Algebra.Vector.injective h)
  | succ i ih => exact tree_inj (@ih) h

abbrev pushSet (A : SetAt i) := image (name i) A
abbrev good (i : Nat) := rangeOf (name i)
def convert (ρ : Assignment) : Assignment := fun l i => pushSet (ρ l i)

theorem at_name (A : SetAt i) (x : Domain i) : pushSet A (name i x) ↔ A x :=
  image_at injective A x

@[simp] theorem push_one (x : Domain i) : pushSet (one x) = one (name i x) := by
  funext z; simp [pushSet,image,one]

@[simp] theorem push_empty : pushSet (i := i) empty = empty := by
  funext z; simp [pushSet,image,empty]

theorem push_slot (A : SetAt i) (j) : pushSet (slot A j) = slot (pushSet A) j := by
  by_cases h : i = j
  · subst j; simp
  · simp [slot,h]

theorem convert_add (ρ : Assignment) (A : SetAt i) :
    convert (add A ρ) = add (pushSet A) (convert ρ) := by
  funext l j; cases l with
  | zero => exact push_slot A j
  | succ => rfl

theorem convert_zero : convert zero = zero := by
  funext l j; exact push_empty

theorem push_join (A B : SetAt i) : pushSet A ⋓ pushSet B = pushSet (A ⋓ B) := by
  funext z; apply propext
  constructor
  · rintro (⟨x,m,rfl⟩|⟨x,m,rfl⟩)
    · exact ⟨x,.inl m,rfl⟩
    · exact ⟨x,.inr m,rfl⟩
  · rintro ⟨x,m|m,rfl⟩
    · exact .inl ⟨x,m,rfl⟩
    · exact .inr ⟨x,m,rfl⟩

theorem push_meet (A B : SetAt i) : pushSet A ⋒ pushSet B = pushSet (A ⋒ B) := by
  funext z; apply propext
  constructor
  · rintro ⟨⟨x,m,rfl⟩,q⟩; exact ⟨x,⟨m,(at_name ..).mp q⟩,rfl⟩
  · rintro ⟨x,⟨m,q⟩,rfl⟩; exact ⟨⟨x,m,rfl⟩,⟨x,q,rfl⟩⟩

theorem push_neg (A : SetAt i) : good i ⋒ ∼ₜ pushSet A = pushSet (∼ₜ A) := by
  funext z; apply propext
  constructor
  · rintro ⟨⟨x,rfl⟩,n⟩; exact ⟨x,mt (at_name ..).mpr n,rfl⟩
  · rintro ⟨x,n,rfl⟩; exact ⟨⟨x,rfl⟩,mt (at_name ..).mp n⟩

theorem push_box (A : SetAt i) : one (box (pushSet A)) = pushSet (one (box A)) :=
  (push_one (i := i+1) (box A)).symm

theorem push_prod (A B : SetAt (i+1)) :
    product (pushSet A) (pushSet B) = pushSet (product A B) := by
  funext z; apply propext
  constructor
  · rintro ⟨_,_,rfl,⟨x,m,rfl⟩,y,q,rfl⟩
    exact ⟨_,⟨x,y,rfl,m,q⟩,rfl⟩
  · rintro ⟨_,⟨x,y,rfl,m,q⟩,rfl⟩
    exact ⟨_,_,rfl,⟨x,m,rfl⟩,⟨y,q,rfl⟩⟩

end ProofSTT.Foundation.Hierarchy.Rank.Numeric
