import ProofSTT.Foundation.Omega.Ladder
import ProofSTT.Foundation.Hierarchy.Promotion

/-!
Countably many finite levels, even with arbitrary finite mixed pairs,
cannot hold all choices of one subset per level as individual objects.
Encode each mixed tree at one sufficiently high homogeneous level, then
diagonalize across the levels simultaneously.
-/
namespace ProofSTT.Foundation.Omega.Size
open Ty
open Hierarchy (Domain SetAt Slot Tier Promotion)

def tag (n : Nat) (v : Val) : SetAt n := one ((Promotion.ofLE (Nat.zero_le n)).point v)
theorem tag_inj (n) {v w} (k : tag n v = tag n w) : v = w :=
  (Promotion.ofLE (Nat.zero_le n)).inj (show tag n w
    ((Promotion.ofLE (Nat.zero_le n)).point v) by rw [← k]; rfl)

def image {i n : Nat} (h : i ≤ n) (X : SetAt i) : SetAt n :=
  fun x => ∃ y, X y ∧ x = (Promotion.ofLE h).point y

theorem image_inj {i n : Nat} (h : i ≤ n) {X Y : SetAt i} (k : image h X = image h Y) :
    X = Y := by
  have inv (Z : SetAt i) (x) : image h Z ((Promotion.ofLE h).point x) ↔ Z x := by
    constructor
    · rintro ⟨y,m,e⟩; rwa [(Promotion.ofLE h).inj e]
    · exact fun m => ⟨x,m,rfl⟩
  funext x; exact propext ((inv X x).symm.trans (by rw [k,inv]))

def pack (n : Nat) : Obj → Tier (Domain n)
  | .base v _ => .box (tag n v)
  | .box i X => .pair (.box (tag n (T.encode i)))
      (.box (if h : i ≤ n then image h X else empty))
  | .pair x y => .pair (.pair (.box empty) (pack n x)) (pack n y)

theorem pack_inj {n : Nat} {x y : Obj} (u : height x ≤ n) (v : height y ≤ n)
    (k : pack n x = pack n y) : x = y := by
  induction x generalizing y with
  | base x h =>
    cases y with
    | base y l =>
      have e := tag_inj n (Tier.box.inj k)
      subst y; rfl
    | _ => contradiction
  | box i X =>
    cases y with
    | box j Y =>
      obtain ⟨p,q⟩ := Tier.pair.inj k
      have l := tag_inj n (Tier.box.inj p)
      obtain rfl : i = j := num_eq.mp (congrArg runtime l)
      have t : i ≤ n := Nat.le_of_succ_le u
      rw [dite_eq_left t,dite_eq_left t] at q
      rw [image_inj t (Tier.box.inj q)]
    | pair => have bad := (Tier.pair.inj k).1; contradiction
    | base => contradiction
  | pair a b l r =>
    cases y with
    | pair c d =>
      obtain ⟨p,q⟩ := Tier.pair.inj k
      rw [height,Nat.max_le] at u v
      rw [l u.1 v.1 (Tier.pair.inj p).2,r u.2 v.2 q]
    | box => have bad := (Tier.pair.inj k).1; contradiction
    | base => contradiction

def encode (x : Obj) : (i : Nat) × Domain i := ⟨height x + 1,pack (height x) x⟩

theorem encode_inj : Function.Injective encode := by
  intro x y h
  have e := Nat.succ.inj (congrArg Sigma.fst h)
  have k : HEq (pack (height x) x) (pack (height y) y) := (Sigma.mk.inj h).2
  rw [← e] at k
  exact pack_inj (Nat.le_refl _) (Nat.le_of_eq e.symm) (eq_of_heq k)

/-- Exercise full quantification at the limit: a single sequence of
subsets can encode any predicate on the entire limit domain. -/
def columns (A : Subset) : Slot := fun i z => ∃ x, A x ∧ encode x = ⟨i,z⟩

theorem recover (A : Subset) (x) : columns A (encode x).1 (encode x).2 ↔ A x :=
  ⟨by rintro ⟨_,m,e⟩; exact encode_inj e ▸ m,fun h => ⟨_,h,rfl⟩⟩

theorem no_enumeration (f : Obj → Slot) : ∃ X, ∀ x, f x ≠ X := by
  obtain ⟨A,h⟩ := Hierarchy.diagonal (fun x y => f x (encode y).1 (encode y).2)
  refine ⟨columns A,fun x k => h x ?_⟩
  funext y; rw [k]; exact propext (recover ..)

theorem no_injection (f : Slot → Obj) : ¬Function.Injective f := by
  intro inj
  let r : Obj → Slot := fun x i z => ∃ X, f X = x ∧ X i z
  obtain ⟨X,h⟩ := no_enumeration r
  apply h (f X)
  funext i z; apply propext
  constructor
  · rintro ⟨Y,e,m⟩; exact inj e ▸ m
  · exact fun m => ⟨X,rfl,m⟩

end ProofSTT.Foundation.Omega.Size
