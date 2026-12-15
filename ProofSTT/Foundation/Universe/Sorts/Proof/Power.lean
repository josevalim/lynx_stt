import ProofSTT.Foundation.Universe.Sorts.Proof.Names

/-! Elimination for boxed subsets. The proof obtains a contradiction
from the actual member of the powerset in the counterexample branch. -/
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

theorem up_under (x : Term) : x.up.under = x.up.up := by
  simp only [up,under,Omega.Term.rename_comp]; rfl

theorem up_single (x : Term) : (single x).up = single x.up := by
  change Term.iUnion x.up (inc x.up.under (.var 0)) = _
  rw [up_under]; rfl

theorem up_power (x : Term) : (powerTy x).up = powerTy x.up := by
  change ex (select (inc (.var 0) x.up.under) (.box (.var 0))) = _
  rw [up_under]; rfl

namespace Sequent

def reject (s : Fact n Γ (single a))
    (p : Fact n ((a,b)::(truth,single a)::Γ) .bot) : Sequent n Γ a (.neg b) := by
  let h := p.ctx.tail
  let d := p.ctx.head
  apply cut s
  apply split a b (empty (b := .neg b) (literal p.ctx .nil) p d.1 d.2)
  let v := fresh h (a := diff a b) (Bool.and_eq_true_iff.mpr d)
  have old : Fact (n+1) (Omega.Check.extend ((truth,single a)::Γ) (diff a b)) (single a.up) := by
    rw [← up_single]
    exact hyp v.ctx 2
  exact (unique old v.fst v.sub.fst).trans v.sub.snd

def rejectBox (p : Fact n Γ (small a)) (m : Fact n Γ (typed x (diff a b)))
    (w : Sequent n Γ c b) : Sequent n Γ (.box c) (.neg (.box a)) := by
  let all := p.both (m.both w.reflect)
  let l := p.ctx.cons all.src all.dst
  let sm := (hyp l 0).fst
  let s := sm.smallName.asCode.fst
  let g := (l.cons s.src s.dst).cons (a := .box a) (b := .box c) sm.smallName.asCode.sub.src w.src
  apply cut all
  apply disjoint
  apply reject s
  have r : Sequent n _ (.box a) (.box c) := hyp g 0
  let d := hyp g 2
  let i := d.snd.snd.read
  let v := d.snd.fst
  have j := unbox d.fst r
  exact empty v.fst (contradiction ((v.sub.fst.trans j).trans i) v.sub.snd) rfl rfl

def subsetOfPower (p : Fact n Γ (named (powerTy b) a)) : Sequent n Γ a b := by
  have d := p.domain
  rw [Scope.valid_power] at d
  let h := p.ctx.cons p.src p.dst
  apply cut p
  apply split a b (hyp (h.cons p.body d) 0)
  let v := fresh h (a := diff a b) (by simp [diff,valid,p.body,d])
  have old : Fact (n+1) (Omega.Check.extend ((truth,named (powerTy b) a)::Γ) (diff a b)) (named (powerTy b.up) a.up) := by
    rw [← up_power]
    exact hyp v.ctx 2
  let lit := old.asCode
  have out : Sequent (n+1) (Omega.Check.extend ((truth,named (powerTy b) a)::Γ) (diff a b)) (powerTy b.up) (.neg (.box a.up)) := by
    apply existsL
    apply unionL
    let ctx := v.ctx.lift
    let guard := Term.meet truth (inc (.var 0) b.up.up)
    let z := fresh ctx (a := guard) (by simp [guard,truth,valid,d])
    have m : Fact (n+3) _ (typed (.var 2) (diff a.up.up.up b.up.up.up)) :=
      term (hyp z.ctx 2) (hyp z.ctx 3)
    have u : Fact (n+3) _ (named (powerTy b).up.up.up a.up.up.up) := hyp z.ctx 4
    have e : Fact (n+3) _ (inc (.var 1) b.up.up.up) :=
      (unique (literal z.ctx .nil) z.fst z.sub.fst).trans z.sub.snd
    exact rejectBox u.smallOf m e.read
  exact empty lit.fst (contradiction (refl lit.ctx lit.sub.src) (lit.sub.trans out))
    v.sub.fst.dst v.sub.snd.dst

def ofProp (p : Fact n Γ (Sorts.hasSort a 0)) : Sequent n Γ a truth := subsetOfPower p

end Sequent
end ProofSTT.Foundation.Universe
