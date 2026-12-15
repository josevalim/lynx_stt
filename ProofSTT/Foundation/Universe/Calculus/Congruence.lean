import ProofSTT.Foundation.Universe.Calculus.Classes

/-! Congruence under binders. The equality of open bodies needs to
hold only at points of the domain. The proof uses union elimination
and introduction rather than adding a trusted conversion algorithm. -/
namespace ProofSTT.Foundation.Universe
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u
open Check (levels declarations)
open Omega.Term (valid_up valid_inst)

variable {n m k i j : Nat} {Γ Δ Θ Λ : Omega.Check.Context} {a b c d x y t f g p q r : Term}

namespace Sequent

def unionMap (e : Fact (n+1) (Omega.Check.extend Γ a) (eqv b c)) :
    Sequent n Γ (.iUnion a b) (.iUnion a c) := by
  let d := universal e
  apply cut d
  apply unionL
  let v := fresh (d.ctx.cons d.src d.dst) e.ctx.bound
  have k : Fact (n+1) _ (every a (eqv b c)).up := hyp v.ctx 2
  rw [up_every] at k
  have u := k.specialize v
  rw [Omega.Term.here] at u
  have z : c.under.valid (n+2) := by
    have q := k.dst
    simp only [Scope.valid_every,Bool.and_eq_true] at q
    have st : (eqv b.under c.under).valid (n+2) := q.2
    rw [Scope.valid_eqv] at st
    exact (Bool.and_eq_true_iff.mp st).2
  exact unionR (b := c.under) z v (by rw [Omega.Term.here]; exact u.fst.read)

def unionEq (e : Fact (n+1) (Omega.Check.extend Γ a) (eqv b c)) :
    Fact n Γ (eqv (.iUnion a b) (.iUnion a c)) :=
  equal (unionMap e) (unionMap e.symm)

def boxEq (e : Fact n Γ (eqv b c)) : Fact n Γ (eqv (.box b) (.box c)) :=
  congruence (.box (.var 0)) (by simp [valid]) e

def negEq (e : Fact n Γ (eqv b c)) : Fact n Γ (eqv (.neg b) (.neg c)) :=
  congruence (.neg (.var 0)) (by simp [valid]) e

def sumEq (e : Fact (n+1) (Omega.Check.extend Γ a) (eqv b c)) :
    Fact n Γ (eqv (sumTy a b) (sumTy a c)) :=
  unionEq (congruence (.prod (.var 1) (.var 0)) (by simp [valid]) e)

def productEq (e : Fact (n+1) (Omega.Check.extend Γ a) (eqv b c)) (j : Nat) :
    Fact n Γ (eqv (Sorts.productAt j a b) (Sorts.productAt j a c)) := by
  cases j with
  | zero =>
    exact congruence (.meet truth (.var 0)) (by simp [valid,truth]) (negEq (unionEq (negEq e)))
  | succ i =>
    let k (t : Term) := refineBy (powerTy t) (every a.up (single (app (.var 1) (.var 0))))
    have q := congruence (refineBy (powerTy (.var 0))
      (every a.up.up (single (app (.var 1) (.var 0)))))
      (by simp [refineBy,valid,e.ctx.bound]) (sumEq e)
    have z (x : Term) : (refineBy (powerTy (.var 0))
        (every a.up.up (single (app (.var 1) (.var 0))))).inst x = k x := by
      unfold Omega.Term.inst
      rw [refineBy,Omega.Term.bind,Calculus.E.bind_power]
      change Term.iUnion _ (select
        (every (a.up.up.bind (Omega.Term.liftSub (Foundation.push x Term.var)))
          (single (app (.var 1) (.var 0)))) (.var 0)) = _
      rw [Omega.Term.bind_up]
      change Term.iUnion _ (select (every (a.up.inst x).up _) _) = _
      rw [Omega.Term.inst_up]; rfl
    rw [z,z] at q
    exact q

end Sequent
end ProofSTT.Foundation.Universe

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

variable {Γ Δ : List E} {a b c d t x y f g p q r : E}
  {i j k n h : Nat} {s : Judgment}

/-- The domain of the fresh variable is always El(a), including
for descent where a is a class code. -/
inductive Binding where
  | pi (j : Nat)
  | lam (j : Nat)
  | sigma
  | collapse
  | descend

def Binding.wrap (a t : E) : Binding → E
  | .pi j => .pi j a t
  | .lam j => .lam j a t
  | .sigma => .sigma a t
  | .collapse => .collapse a t
  | .descend => .descend a t

def readEq {x y : Term} {Θ : Omega.Check.Context} (e : Fact n Θ (eqv x y)) :
    Fact n Θ (eqv (readSet x) (readSet y)) := by
  let k := Sequent.congruence (readSet (.var 0)) (by simp [valid]) e
  have z (x : Term) : (readSet (.var 0)).inst x = readSet x := E.bind_read ..
  rw [z,z] at k
  exact k

def bindEq (k : Binding) (e : Equal h (a::Γ) x y) :
    Equal h Γ (k.wrap a x) (k.wrap a y) := by
  change Fact (Γ.length+1) (Omega.Check.extend (context h Γ) a.el) (eqv x.term y.term) at e
  cases k with
  | pi j => exact boxEq (productEq (readEq e) j)
  | lam j =>
    cases j with
    | zero => exact same e.ctx.reset (a := truth) rfl
    | succ j => exact boxEq (sumEq e)
  | sigma => exact boxEq (sumEq (readEq e))
  | collapse | descend => exact unionEq e

end ProofSTT.Foundation.Universe.Calculus
