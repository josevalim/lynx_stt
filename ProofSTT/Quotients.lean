import ProofSTT.Deduction

namespace ProofSTT.Math
open Ty
universe u

/-! Unrestricted relations generate their equivalence closure, as in Lean's
Quot. Eliminating a representative requires a checked proof of respect. -/
namespace Classes
variable {A B : Type u} {R : A → A → Prop}
abbrev Class (R : A → A → Prop) := Quot R
def repr (R : A → A → Prop) (a : A) : Class R := Quot.mk R a
def Respects (R : A → A → Prop) (f : A → B) := ∀ x y, R x y → f x = f y
def lift (f : A → B) (d : D.{u} [] (Respects R f)) : Class R → B :=
  Quot.lift f d.check
def beta (f : A → B) (d : D.{u} [] (Respects R f)) (x : A) :
    D.{u} [] (lift f d (repr R x) = f x) := .refl _

/-- Two lifts equal on representatives agree on the quotient. -/
def ext {f g : Class R → B} (d : D.{u} [] (∀ x, f (repr R x) = g (repr R x))) :
    D.{u} [] (f = g) :=
  .funExt (.quotInd (fun q => f q = g q) (fun x => .inst d x))

/-- The inverse image along the quotient map preserves Boolean operations. -/
def pull (R : A → A → Prop) (S : Ty (Class R)) : Ty A := fun x => S (repr R x)
theorem complement (S : Ty (Class R)) : pull R (∼ₜ S) = ∼ₜ (pull R S) := rfl
theorem intersection (S T : Ty (Class R)) : pull R (S ⋒ T) = pull R S ⋒ pull R T := rfl
theorem union (S T : Ty (Class R)) : pull R (S ⋓ T) = pull R S ⋓ pull R T := rfl
theorem order {S T : Ty (Class R)} : pull R S ⊑ pull R T ↔ S ⊑ T := by
  constructor
  · intro h q
    exact Quot.ind (β := fun c => S c → T c) (fun x => h x) q
  · exact fun h x => h (repr R x)
end Classes

namespace Parity
open Classes
def same (a b : Nat) := a % 2 = b % 2
def respect : D.{0} [] (Respects same (fun n => n % 2)) :=
  .gen fun _ => .gen fun _ => .intro .here

def parity := lift (R := same) (fun n => n % 2) respect
def twoFour : D.{0} [] (repr same 2 = repr same 4) :=
  .quotient same 2 4 (.refl _)
def five : D.{0} [] (parity (repr same 5) = 1) := beta _ respect 5
def rewrite : D.{0} [] (parity (repr same 2) = parity (repr same 4)) :=
  .congr parity twoFour
end Parity
end ProofSTT.Math
