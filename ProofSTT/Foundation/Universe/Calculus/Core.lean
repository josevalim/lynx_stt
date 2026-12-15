import ProofSTT.Foundation.Universe.Calculus.Scope

/-! A conservative bridge for small types in the underlying algebra.
A type expression must be named, and a point must be independently
checked against that type before it can enter the source calculus. -/
namespace ProofSTT.Foundation.Universe.Calculus
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u
open Check (levels declarations)
open Sorts (hasSort productAt lambdaAt applyAt imax motiveAt)
open Sequent

variable {Γ : List E} {a b t : Term} {i j h n : Nat}

/-- A source type is a code, including at a declaration boundary. -/
def E.code (a : Term) := E.core (.box a)

def Deriv.coreTerm (p : Fact Γ.length (context h Γ) (hasSort a i))
    (q : Fact Γ.length (context h Γ) (typed t a)) :
    Deriv h Γ (.typed (.core t) (E.code a)) :=
  .coreValue (.coreForm p) (q.weaken p.smallOf.decode.snd.read)

def changePi {Δ : Omega.Check.Context} {x y : Term}
    (e : Fact n Δ (eqv x y)) (v : b.valid (n+1)) :
    Fact n Δ (eqv (piTy x b) (piTy y b)) := by
  let z := Sequent.congruence (piTy (.var 0) b.under)
    (by simp [valid,under_valid v]) e
  have eq (w : Term) : (piTy (.var 0) b.under).inst w = piTy w b := by
    rw [Omega.Term.inst,E.bind_pi,Omega.Term.inst_under]
    rfl
  rw [eq,eq] at z
  exact z

/-- A graph recursor becomes an ordinary applicable source function,
with both domain and dependent codomain decoded explicitly. -/
def Deriv.coreFunction (u : Fact Γ.length (context h Γ) (hasSort a i))
    (v : Fact (Γ.length+1) (Omega.Check.extend (context h Γ) (E.code a).el)
      (hasSort b (j+1))) (r : Fact Γ.length (context h Γ) (typed t (piTy a b))) :
    Deriv h Γ (.typed (.core t) (.pi (j+1) (E.code a) (E.code b))) := by
  let z : Deriv h Γ (.form (E.code a) i) := .coreForm u
  let w : Deriv h (E.code a::Γ) (.form (E.code b) (j+1)) := .coreForm v
  let ty := Deriv.product z w
  have e : Fact Γ.length (context h Γ)
      (eqv (piTy (E.code a).el (E.code b).el) (piTy (E.code a).el b)) :=
    Sequent.productEq (v.smallOf.decode) 1
  let q := e.eqTrans (changePi u.smallOf.decode v.body)
  let d := decodePi (z.compile u.ctx) (w.compile v.ctx)
  exact .coreValue ty (r.weaken (q.snd.read.trans d.snd.read))

end ProofSTT.Foundation.Universe.Calculus
