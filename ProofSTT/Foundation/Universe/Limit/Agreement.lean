import ProofSTT.Foundation.Universe.Limit.Equations

/-! Any solution gives the same answer on every actual expression.
The clauses are allowed to underdetermine ill-formed runtime codes. -/
namespace ProofSTT.Foundation.Universe.Limit
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Hierarchy (Domain SetAt Tier)
universe u
open Hierarchy.Truth (unary binary)

variable {R : Subset.{u}} (w : Correct R)
include w

theorem Correct.variable {e} (st : Stack e) (l : Nat) :
    get R e (unary 2 (T.encode l)) = lift (lookup e l) := by
  induction st generalizing l with
  | start => rw [lookup_start,w.init]; exact lift_bot.symm
  | @cons e X _ ih =>
    rw [lookup_cons]
    cases l with
    | zero => exact (w.vars e X).1
    | succ l => exact ((w.vars e X).2 _).trans (ih l)

theorem Correct.agrees (t : Term) {e} (st : Stack e) :
    get R e (code t) = lift (Term.eval (lookup e) t) := by
  induction t generalizing e with
  | bot => exact (w.basic e).1.trans lift_bot.symm
  | lit v => exact ((w.basic e).2.1 v).1.trans (lift_lit v).symm
  | var l => exact w.variable st l
  | neg a ih =>
    exact (((w.basic e).2.1 (code a)).2.1).trans (by rw [ih st,lift_not]; rfl)
  | box a ih =>
    exact (((w.basic e).2.1 (code a)).2.2).trans (by rw [ih st,lift_boxes]; rfl)
  | join a b l r =>
    exact ((w.basic e).2.2 (code a) (code b)).1.trans (by rw [l st,r st,lift_join]; rfl)
  | meet a b l r =>
    exact ((w.basic e).2.2 (code a) (code b)).2.1.trans (by rw [l st,r st,lift_meet]; rfl)
  | prod a b l r =>
    exact ((w.basic e).2.2 (code a) (code b)).2.2.1.trans (by rw [l st,r st,lift_prod]; rfl)
  | arr a b l r =>
    exact ((w.basic e).2.2 (code a) (code b)).2.2.2.trans (by rw [l st,r st,lift_arrow]; rfl)
  | all b ih =>
    refine ((w.binders e).1 (code b)).trans ?_
    have d := lift_all (fun X => Term.eval (Foundation.push X (lookup e)) b)
    refine Eq.trans ?_ d.symm
    funext x; apply propext; apply forall_congr'; intro X
    rw [ih (.cons X st),lookup_cons]
  | iUnion a b l r =>
    refine ((w.binders e).2 (code a) (code b)).trans ?_
    have d := lift_union (Term.eval (lookup e) a)
      (fun v => Term.eval (Foundation.push (one v) (lookup e)) b)
    refine Eq.trans ?_ d.symm
    funext x; apply propext; apply exists_congr; intro v
    rw [l st,r (.cons (one v) st),lookup_cons]

end ProofSTT.Foundation.Universe.Limit
