import ProofSTT.Foundation.Hierarchy.Cantor

/-!
Sample ranked derivations. The second example packages the identity
function for every type at rank i as a single mathematical object. Each
application uses the actual decoded domain and its dependent codomain.
-/
namespace ProofSTT.Foundation.Hierarchy
open Term Mixed Promotion

namespace Derive

def typedProof (i : Nat) (x a : Term) (s m : Script) :=
  both s (reflect i x a m)

def lambdaIn (i j : Nat) (a b t : Term) (s h : Script) : Script :=
  .map i j (.intro a b t) :: (s ++ h)

def lambdaTyped (i j : Nat) (a b t : Term) (s h : Script) :=
  let u := left i j
  let v := right i j
  typedProof (max i j + 1) (lam u v a t) (pi u v a b)
    [.bridge (.boxed (max i j) (sum u v a t))] (lambdaIn i j a b t s h)

def application (i j : Nat) (a b f x : Term) (hf hx : Script) : Script :=
  .map i j (.apply a b f x) :: (hf ++ hx)

def compute (i j : Nat) (a t x : Term) (hx : Script) : Script :=
  .map i j (.beta a t x) :: hx

def eta (i j : Nat) (a b f : Term) (hf : Script) : Script := .map i j (.eta a b f) :: hf

end Derive

namespace Polymorphism
open Derive

def embed := lam (left 0 1) (right 0 1) top (.box (.var 0))

def embedProof := lambdaTyped 0 1 top (universeOf 0) (.box (.var 0))
  [.bridge (.boxed 0 (.var 0))] [.bind (.exR (.var 0)),.order .refl]

def singleton : Certificate :=
  ⟨0,truth,typed 2 embed (pi (left 0 1) (right 0 1) top (universeOf 0)),embedProof⟩

def applyBox : Certificate :=
  ⟨0,truth,typed 1 (app (left 0 1) (right 0 1) embed truth) (universeOf 0),
    Derive.application 0 1 top (universeOf 0) embed truth embedProof
      (typedProof 0 truth top literal [.order .top])⟩

def betaBox : Certificate :=
  ⟨0,truth,eqv 1 (app (left 0 1) (right 0 1) embed truth) (.box truth),
    Derive.compute 0 1 top (.box (.var 0)) truth (typedProof 0 truth top literal [.order .top])⟩

def etaBox : Certificate :=
  ⟨0,truth,eqv 2 (lam (left 0 1) (right 0 1) top
    (app (left 0 1) (right 0 1) embed.up (.var 0))) embed,
    Derive.eta 0 1 top (universeOf 0) embed embedProof⟩

/-- Π A : Uᵢ. Π x : decode(A). {x}. The singleton codomain specifies
the action at every member, including at the empty type. -/
def restricted (i : Nat) := piSpace i (decodeSet i (.var 0)) (.var 0)
def identity (i : Nat) := lam (.id (i := i)) .id (decodeSet i (.var 0)) (.var 0)
def polymorphic (i : Nat) :=
  lam (.id (i := i+1)) .id (universeOf i) (identity i)
def specification (i : Nat) := piSpace (i+1) (universeOf i) (restricted i)

def inner (i : Nat) := lambdaIn i i (decodeSet i (.var 0)) (.var 0) (.var 0) (hyp 0) refl

def parametric (i : Nat) : Certificate :=
  ⟨i+2,polymorphic i,specification i,
    lambdaIn (i+1) (i+1) (universeOf i) (restricted i) (identity i)
      [.bridge (.boxed i (sigma i (decodeSet i (.var 0)) (.var 0)))] (inner i)⟩

/-- Specializing a higher-rank argument to a lower-rank result. -/
def constant (i : Nat) := lam (left (i+1) 0) (right (i+1) 0) (universeOf i) truth

def project (i : Nat) : Certificate :=
  let a := universeOf i
  let x := Term.box top
  ⟨0,truth,eqv 0 (app (left (i+1) 0) (right (i+1) 0) (constant i) x) truth,
    Derive.compute (i+1) 0 a truth x
      (typedProof (i+1) x a [.bridge (.boxed i top)] [.bind (.exR top),.order .refl])⟩

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem checked : (parametric 0).check := by decide +kernel

def examples : List Examples.Checked := [
  ⟨"singleton",singleton,by decide +kernel⟩,
  ⟨"applyBox",applyBox,by decide +kernel⟩,
  ⟨"betaBox",betaBox,by decide +kernel⟩,
  ⟨"etaBox",etaBox,by decide +kernel⟩,
  ⟨"polymorphic",parametric 0,checked⟩,
  ⟨"polymorphicHigh",parametric 2,by decide +kernel⟩,
  ⟨"project",project 1,by decide +kernel⟩]

end Polymorphism
end ProofSTT.Foundation.Hierarchy
