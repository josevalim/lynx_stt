import ProofSTT.Foundation.Hierarchy.Polymorphism

/-!
Packages Σ A : Uᵢ. decode(A) retain both a type and a point of that
type. All examples quantify over arbitrary types, including the empty
type. In that case there is no value with which to form a package.
-/
namespace ProofSTT.Foundation.Hierarchy
open Term Mixed Promotion

namespace Derive

def pairIn (i j : Nat) (a b x y : Term) (hx hy : Script) : Script :=
  .pair i j (.intro a b x y) :: (hx ++ hy)

def pairOut (i j : Nat) (a b p : Term) (hp : Script) : Script :=
  .pair i j (.elim a b p) :: hp

def pairBeta (i j : Nat) (x y : Term) (hx hy : Script) : Script :=
  .pair i j (.beta x y) :: (hx ++ hy)

def pairEta (i j : Nat) (a b p : Term) (hp : Script) : Script :=
  .pair i j (.eta a b p) :: hp

end Derive

namespace Packages
open Derive

def points (i : Nat) := sum (left (i+1) i) (right (i+1) i) (universeOf i) (decodeSet i (.var 0))

def introduction (i : Nat) : Certificate :=
  let d := universeOf i
  let b := decodeSet i (.var 0)
  let x := Term.var 1
  let y := Term.var 0
  let p := pack (left (i+1) i) (right (i+1) i) x y
  let hx := typedProof (i+1) x d (hyp 2) (hyp 3)
  let hy := typedProof i y (decodeSet i x) (hyp 0) (hyp 1)
  ⟨0,truth,every (i+1) d (every i b (typed (i+1) p (points i))),
    universal (universal (pairIn (i+1) i d b x y hx hy))⟩

def elimination (i : Nat) : Certificate :=
  let z := Term.var 0
  let x := first (left (i+1) i) z
  let y := second (right (i+1) i) z
  let hp := typedProof (i+1) z (points i) (hyp 0) (hyp 1)
  ⟨0,truth,every (i+1) (points i) (.meet (typed (i+1) x (universeOf i))
    (typed i y (decodeSet i x))),
    universal (pairOut (i+1) i (universeOf i) (decodeSet i z) z hp)⟩

def beta (i : Nat) : Certificate :=
  let u := left (i+1) i
  let v := right (i+1) i
  let x := Term.var 1
  let y := Term.var 0
  let p := pack u v x y
  ⟨0,truth,every (i+1) (universeOf i) (every i (decodeSet i y)
      (.meet (eqv (i+1) (first u p) x) (eqv i (second v p) y))),
    universal (universal (pairBeta (i+1) i x y (hyp 2) (hyp 0)))⟩

def eta (i : Nat) : Certificate :=
  let u := left (i+1) i
  let v := right (i+1) i
  let z := Term.var 0
  let hp := typedProof (i+1) z (points i) (hyp 0) (hyp 1)
  ⟨0,truth,every (i+1) (points i) (eqv (i+1) (pack u v (first u z) (second v z)) z),
    universal (pairEta (i+1) i (universeOf i) (decodeSet i z) z hp)⟩

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem checked : (elimination 0).check := by decide +kernel

def examples : List Examples.Checked := [
  ⟨"package",introduction 0,by decide +kernel⟩,
  ⟨"unpack",elimination 0,checked⟩,
  ⟨"pairBeta",beta 1,by decide +kernel⟩,
  ⟨"pairEta",eta 2,by decide +kernel⟩]

end Packages
end ProofSTT.Foundation.Hierarchy
