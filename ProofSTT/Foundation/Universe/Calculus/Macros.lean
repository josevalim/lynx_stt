import ProofSTT.Foundation.Universe.Calculus.Syntax

/-! Substitution on the expansions of the universe macros. -/
namespace ProofSTT.Foundation.Universe.Calculus
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u
open Check (levels declarations)
open Sorts (hasSort productAt lambdaAt applyAt imax motiveAt)

namespace E
open Omega.Term (bind_up bind_id)

variable (x y a b : Term) (s : Nat → Term) (i : Nat)

theorem bind_read : (readSet x).bind s = readSet (x.bind s) := by
  change ex (select (named (x.up.bind (Omega.Term.liftSub s)) (.var 0)) (.var 0)) = _
  rw [bind_up]; rfl

theorem bind_power : (powerTy x).bind s = powerTy (x.bind s) := by
  change ex (select (inc (.var 0) (x.up.bind (Omega.Term.liftSub s))) (.box (.var 0))) = _
  rw [bind_up]; rfl

theorem bind_app : (app x y).bind s = app (x.bind s) (y.bind s) := by
  change collect (inc (.prod (y.up.bind (Omega.Term.liftSub s)) (.var 0))
    ((readSet x).up.bind (Omega.Term.liftSub s))) = _
  rw [bind_up,bind_up,bind_read]; rfl

theorem bind_sum : (sumTy a b).bind s = sumTy (a.bind s) (b.bind (Omega.Term.liftSub s)) := rfl

theorem bind_pi : (piTy a b).bind s = piTy (a.bind s) (b.bind (Omega.Term.liftSub s)) := by
  change refineBy ((powerTy (sumTy a b)).bind s)
    (every (a.up.bind (Omega.Term.liftSub s)) (single (app (.var 1) (.var 0)))) = _
  rw [bind_power,bind_sum,bind_up]; rfl

theorem bind_product :
    (productAt i a b).bind s = productAt i (a.bind s) (b.bind (Omega.Term.liftSub s)) := by
  cases i with
  | zero => rfl
  | succ i => exact bind_pi ..

theorem bind_lambda :
    (lambdaAt i a b).bind s = lambdaAt i (a.bind s) (b.bind (Omega.Term.liftSub s)) := by
  cases i <;> rfl

theorem bind_apply : (applyAt i a b).bind s = applyAt i (a.bind s) (b.bind s) := by
  cases i with
  | zero => rfl
  | succ i => exact bind_app ..

theorem bind_projL : (projL x).bind s = projL (x.bind s) := by
  change collect (squash (.meet (.prod (.var 0) top) (x.up.bind (Omega.Term.liftSub s)))) = _
  rw [bind_up]; rfl

theorem bind_projR : (projR x).bind s = projR (x.bind s) := by
  change collect (squash (.meet (.prod top (.var 0)) (x.up.bind (Omega.Term.liftSub s)))) = _
  rw [bind_up]; rfl

theorem bind_rep :
    (Quotients.rep a b x).bind s = Quotients.rep (a.bind s) (b.bind s) (x.bind s) := by
  let l := Omega.Term.liftSub s
  change Term.box (.meet (a.bind s) (.all (guard (.meet
    (Quotients.invariant (a.up.bind l) (b.up.bind l) (.var 0))
    (inc (x.up.bind l) (.var 0))) (.var 0)))) = _
  rw [bind_up,bind_up,bind_up]
  rfl

theorem bind_quotient : (Quotients.quotient a b).bind s =
    Quotients.quotient (a.bind s) (b.bind s) := by
  rw [Quotients.quotient,Omega.Term.bind,bind_rep,bind_up,bind_up]
  rfl

theorem bind_descend : (Quotients.descend a b).bind s =
    Quotients.descend (a.bind s) (b.bind (Omega.Term.liftSub s)) := by
  rw [Quotients.descend,Omega.Term.bind,bind_read]
  rfl

@[simp] theorem valid_rep (n) : (Quotients.rep a b x).valid n =
    (a.valid n && (b.valid n && x.valid n)) := by
  simp [Quotients.rep,Quotients.block,Quotients.invariant,Omega.Term.guard,top,valid,Bool.and_comm,
    Bool.and_left_comm]

@[simp] theorem valid_quotient (n) : (Quotients.quotient a b).valid n =
    (a.valid n && b.valid n) := by simp [Quotients.quotient,valid]

@[simp] theorem valid_descend (n) : (Quotients.descend a b).valid n =
    (a.valid n && b.valid (n+1)) := by simp [Quotients.descend,valid]

theorem bind_identity : (identity x y).bind s = identity (x.bind s) (y.bind s) := rfl
theorem bind_trunc : (squash x).bind s = squash (x.bind s) := rfl
theorem bind_sort : (Sorts.sort i).bind s = Sorts.sort i :=
  Omega.Term.bind_closed (Sorts.sort_valid 0 i) _
theorem bind_truth : truth.bind s = truth := rfl

theorem from_rename (x : Term) (r) : x.rename r = x.bind (Term.var ∘ r) := by
  rw [← Omega.Term.bind_rename,Omega.Term.bind_id]

theorem lift_vars (r) :
    Term.var ∘ T.liftRen r = Omega.Term.liftSub (Term.var ∘ r) := by
  funext n; cases n <;> rfl

end E
end ProofSTT.Foundation.Universe.Calculus
