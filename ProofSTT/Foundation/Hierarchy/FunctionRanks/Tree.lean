import ProofSTT.Foundation.Hierarchy.Universes

/-!
A successor value can be stored in a *single* subset of the preceding
domain. Its tree is finite but a leaf may itself carry an arbitrary
set. The left and right tags and the internal-node marker are definable
at all ranks. This encoding makes no choice of a well-order.
-/
namespace ProofSTT.Foundation.Hierarchy.FunctionRanks
open Ty

variable (k : Nat)

def mark := Universes.point k true
def tag (side : Bool) (x : Domain k) := node k (Universes.point k side) x

theorem mark_ne (s x) : mark k ≠ tag k s x := by
  cases k <;> intro e <;> cases e

theorem tag_inj (s t x y) : tag k s x = tag k t y ↔ s = t ∧ x = y := by
  rw [tag,tag,node_inj]
  have e := Universes.apart k
  cases s <;> cases t <;> simp [e,Ne.symm e]

def tagged (s : Bool) (A : SetAt k) := product (i := k) (one (Universes.point k s)) A

theorem tagged_iff (s t : Bool) (A : SetAt k) (x) : tagged k s A (tag k t x) ↔ t = s ∧ A x := by
  unfold tagged tag
  rw [at_node]
  have e := Universes.apart k
  cases s <;> cases t <;> simp [one,e,Ne.symm e]

theorem unmarked (s : Bool) (A : SetAt k) : ¬ tagged k s A (mark k) := by
  rintro ⟨_,x,h,rfl,_⟩
  exact mark_ne k s x h

def fork (A B : SetAt k) := one (mark k) ⋓ tagged k false A ⋓ tagged k true B

theorem left (A B : SetAt k) (x) : fork k A B (tag k false x) ↔ A x := by
  simp [fork,join,one,Ne.symm (mark_ne k false x),tagged_iff]

theorem right (A B : SetAt k) (x) : fork k A B (tag k true x) ↔ B x := by
  simp [fork,join,one,Ne.symm (mark_ne k true x),tagged_iff]

def tree : Tier (Domain k) → SetAt k
  | .box A => tagged k false A
  | .pair x y => fork k (tree x) (tree y)

theorem tree_inj {x y : Domain (k+1)} (e : tree k x = tree k y) : x = y := by
  change Tier (Domain k) at x y
  induction x generalizing y with
  | box A =>
    cases y with
    | box B =>
      apply congrArg Tier.box
      funext z
      have h := congrFun e (tag k false z)
      simpa only [tree,tagged_iff,true_and] using h
    | pair u v =>
      exfalso; apply unmarked k false A
      change tree k (.box A) (mark k)
      rw [e]; exact Or.inl rfl
  | pair a b ha hb =>
    cases y with
    | box B =>
      exfalso; apply unmarked k false B
      change tree k (.box B) (mark k)
      rw [← e]; exact Or.inl rfl
    | pair x y =>
      have l : tree k a = tree k x := by
        funext z
        simpa only [tree,propext (left k _ _ z)] using congrFun e (tag k false z)
      have r : tree k b = tree k y := by
        funext z
        simpa only [tree,propext (right k _ _ z)] using congrFun e (tag k true z)
      rw [ha l,hb r]

end ProofSTT.Foundation.Hierarchy.FunctionRanks
