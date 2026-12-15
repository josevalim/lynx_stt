import ProofSTT.Foundation.Universe.Sorts.Proof.Levels

/-! Verified assembly of the data-valued product rules. -/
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
open Sorts (sort hasSort productAt lambdaAt applyAt imax)

def namedPi (h : Fact n Γ (closedTy d)) (u : Fact n Γ (named d a))
    (v : Fact (n+1) (Omega.Check.extend Γ a) (named d.up b)) :
    Fact n Γ (named d (piTy a b)) :=
  three (.formation d (.pi a b)) h u v
    (u.ctx.goal rfl (by simp [u.body,v.body,u.domain]))
    (by simp [Rule.step,Check.Formation.step,Check.claim,Check.Formation.result,Check.Formation.goals,Check.fact,Check.underValue])

def namedSum (h : Fact n Γ (closedTy d)) (u : Fact n Γ (named d a))
    (v : Fact (n+1) (Omega.Check.extend Γ a) (named d.up b)) :
    Fact n Γ (named d (sumTy a b)) :=
  three (.formation d (.sigma a b)) h u v
    (u.ctx.goal rfl (by simp [u.body,v.body,u.domain]))
    (by simp [Rule.step,Check.Formation.step,Check.claim,Check.Formation.result,Check.Formation.goals,Check.fact,Check.underValue])

def piIntro (d : Fact n Γ (small a)) (u : Fact (n+1) (Omega.Check.extend Γ a) (typed t b)) :
    Fact n Γ (typed (lam a t) (piTy a b)) :=
  two (.map (.intro a b t)) d u
    (d.ctx.goal rfl (by simp [u.ctx.bound,u.sub.src,u.sub.dst]))
    (by simp [Rule.step,Check.mapStep,Check.claim,Check.mapTitle,Check.mapGoals,
      Check.fact,Check.underValue])

def piElim (u : Fact n Γ (typed f (piTy a b))) (v : Fact n Γ (typed x a)) :
    Fact n Γ (typed (app f x) (b.inst x)) := by
  have scope := u.sub.dst
  rw [Scope.valid_pi,Bool.and_eq_true] at scope
  exact two (.map (.apply a b f x)) u v
    (u.ctx.goal rfl (by simp [u.sub.src,v.sub.src,valid_inst scope.2 v.sub.src]))
    (by simp [Rule.step,Check.mapStep,Check.claim,Check.mapTitle,Check.mapGoals,
      Check.fact])

def smallGraph (d : Fact n Γ (small a))
    (p : Fact (n+1) (Omega.Check.extend Γ a) (small b))
    (u : Fact (n+1) (Omega.Check.extend Γ a) (typed t b)) :
    Fact n Γ (small (sumTy a t)) := by
  let k := subset (outer p.ctx) p.smallName u.sub
  exact smallOf (namedSum (outer d.ctx) d.smallName k)

def piBeta (d : Fact n Γ (small (sumTy a t))) (v : Fact n Γ (typed x a)) :
    Fact n Γ (eqv (app (lam a t) x) (t.inst x)) := by
  have scope := d.dst
  rw [Scope.valid_small,Scope.valid_sum,Bool.and_eq_true] at scope
  exact two (.map (.beta a t x)) d v
    (d.ctx.goal rfl (by simp [scope,v.sub.src,valid_inst scope.2 v.sub.src]))
    (by simp [Rule.step,Check.mapStep,Check.claim,Check.mapTitle,Check.mapGoals,
      Check.fact])

def piEta (u : Fact n Γ (typed f (piTy a b))) :
    Fact n Γ (eqv (lam a (app f.up (.var 0))) f) := by
  have scope := u.sub.dst
  rw [Scope.valid_pi,Bool.and_eq_true] at scope
  exact one (.map (.eta a b f)) u
    (u.ctx.goal rfl (by simp [scope,u.sub.src,valid]))
    (by simp [Rule.step,Check.mapStep,Check.claim,Check.mapTitle,Check.mapGoals,
      Check.fact])

def piExt (u : Fact n Γ (typed f (piTy a b))) (v : Fact n Γ (typed g (piTy a b)))
    (e : Fact (n+1) (Omega.Check.extend Γ a)
      (eqv (app f.up (.var 0)) (app g.up (.var 0)))) : Fact n Γ (eqv f g) :=
  three (.map (.ext a b f g)) u v e (u.ctx.goal rfl (by simp [u.sub.src,v.sub.src]))
    (by simp [Rule.step,Check.mapStep,Check.claim,Check.mapTitle,Check.mapGoals,
      Check.fact,Check.underValue])

end Sequent
end ProofSTT.Foundation.Universe
