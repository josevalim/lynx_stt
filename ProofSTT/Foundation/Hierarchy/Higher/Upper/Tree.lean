import ProofSTT.Foundation.Hierarchy.Higher.Upper.Arithmetic

/-!
A concrete finite-type representation of each domain. Rank-zero codes
are numbers. At a successor rank, two special rows distinguish a leaf
and give its contents. All later rows interleave the two subtrees of a
pair. This includes the empty leaf and distinguishes it from a pair.
-/
namespace ProofSTT.Foundation.Hierarchy.Higher.Reverse
open Ty

@[reducible] def shape : Nat → Kind
  | 0 => .num
  | i+1 => .fn .num (.fn (shape i) .prop)

abbrev Code (i : Nat) := (shape i).meaning
abbrev predKind (i : Nat) := Kind.fn (shape i) .prop

def leaf {α : Type} (p : α → Prop) (n : Nat) (x : α) := n = 0 ∨ n = 1 ∧ p x
def fork {α : Type} (l r : Nat → α → Prop) (n : Nat) (x : α) :=
  ∃ k, (n = 2*k+2 ∧ l k x) ∨ (n = 2*k+3 ∧ r k x)

section Trees
variable {α β : Type} {l r : Nat → α → Prop}

theorem left_iff (k : Nat) (x : α) : fork l r (2*k+2) x ↔ l k x := by
  constructor
  · rintro ⟨j,⟨h,m⟩|⟨h,_⟩⟩
    · rwa [show k = j by omega]
    · omega
  · exact fun h => ⟨k,.inl ⟨rfl,h⟩⟩

theorem right_iff (k : Nat) (x : α) : fork l r (2*k+3) x ↔ r k x := by
  constructor
  · rintro ⟨j,⟨h,_⟩|⟨h,m⟩⟩
    · omega
    · rwa [show k = j by omega]
  · exact fun h => ⟨k,.inr ⟨rfl,h⟩⟩

theorem leaf_ne (d : α) (p : α → Prop) : leaf p ≠ fork l r := by
  intro h
  have t : fork l r 0 d := by rw [← h]; exact .inl rfl
  obtain ⟨_,⟨k,_⟩|⟨k,_⟩⟩ := t <;> omega

def tree (e : α → β) : Tier α → Nat → β → Prop
  | .box X => leaf (fun z => ∃ x, z = e x ∧ X x)
  | .pair x y => fork (tree e x) (tree e y)

theorem tree_inj (e : α → β) (d : β) (inj : ∀ {x y}, e x = e y → x = y)
    {x y : Tier α} (h : tree e x = tree e y) : x = y := by
  induction x generalizing y with
  | box X =>
    cases y with
    | pair => exact (leaf_ne d _ h).elim
    | box Y =>
      apply congrArg Tier.box
      funext a
      have u := congrFun (congrFun h 1) (e a)
      have eq (b : α) : e a = e b ↔ a = b := ⟨fun h => inj h,congrArg e⟩
      simpa [tree,leaf,eq] using u
  | pair a b l r =>
    cases y with
    | box => exact (leaf_ne d _ h.symm).elim
    | pair u v =>
      congr 1
      · apply l; funext n x
        have k := congrFun (congrFun h (2*n+2)) x
        simpa only [tree,left_iff] using k
      · apply r; funext n x
        have k := congrFun (congrFun h (2*n+3)) x
        simpa only [tree,right_iff] using k

end Trees

def encode : (i : Nat) → Domain i → Code i
  | 0 => Algebra.Upper.value
  | i+1 => tree (encode i)

def defaultCode : (i : Nat) → Code i
  | 0 => Nat.zero
  | _+1 => fun _ _ => False

theorem encode_inj (i : Nat) {x y : Domain i} (h : encode i x = encode i y) : x = y := by
  induction i with
  | zero => exact (Algebra.Upper.value_eq ..).mp h
  | succ i ih => exact tree_inj (encode i) (defaultCode i) (fun u => ih u) h

def validCode (i : Nat) (z : Code i) := ∃ x, z = encode i x
def extend {i} (X : SetAt i) (z : Code i) := ∃ x, z = encode i x ∧ X x
def restrict {i} (P : Code i → Prop) : SetAt i := fun x => P (encode i x)

theorem recover {i} (X : SetAt i) : restrict (extend X) = X := by
  funext x; apply propext
  exact ⟨by rintro ⟨y,e,m⟩; rw [encode_inj _ e]; exact m,fun m => ⟨x,rfl,m⟩⟩

theorem canonical {i} (P : Code i → Prop) (z : Code i) :
    extend (restrict P) z ↔ validCode i z ∧ P z :=
  ⟨by rintro ⟨x,rfl,m⟩; exact ⟨⟨x,rfl⟩,m⟩,by rintro ⟨⟨x,rfl⟩,m⟩; exact ⟨x,rfl,m⟩⟩

theorem encode_leaf {i} (X : SetAt i) :
    encode (i+1) (Hierarchy.box X) = leaf (extend X) := rfl

theorem encode_fork {i} (x y : Domain (i+1)) :
    encode (i+1) (node (i+1) x y) = fork (encode _ x) (encode _ y) := rfl

end ProofSTT.Foundation.Hierarchy.Higher.Reverse
