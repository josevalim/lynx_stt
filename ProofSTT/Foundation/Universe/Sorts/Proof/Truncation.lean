import ProofSTT.Foundation.Universe.Sorts.Proof.Identity

/-! A computation out of mere existence must be constant on witnesses.
These proofs verify both the side condition and dependent elimination. -/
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
open Sorts (coherent)
open Omega.Term (inst_under inst_up bind_up bind_rename rename_comp here)

theorem up_every (a t : Term) : (every a t).up = every a.up t.under := rfl
theorem up_coherent (a t : Term) : (coherent a t).up = coherent a.up t.under := by
  have l : (t.up).rename (T.liftRen (T.liftRen Nat.succ)) = t.under.up := by
    simp only [up,under,rename_comp]; rfl
  change every a.up (every a.up.under
    (eqv (t.up.rename (T.liftRen (T.liftRen Nat.succ)))
      (t.under.rename (T.liftRen (T.liftRen Nat.succ))))) = _
  rw [up_under,l]
  have r : t.under.rename (T.liftRen (T.liftRen Nat.succ)) = t.under.under := by
    unfold under
    rw [rename_comp,rename_comp]
    apply congrArg (fun r => t.rename r)
    funext i; cases i <;> rfl
  rw [r]; rfl

theorem inst_coherent (a t x : Term) :
    (every a.up (eqv t.up t.under)).inst x = every a (eqv (t.inst x).up t) := by
  change every (a.up.inst x)
    (eqv (t.up.bind (Omega.Term.liftSub (Foundation.push x Term.var)))
      (t.under.bind (Omega.Term.liftSub (Foundation.push x Term.var)))) = _
  rw [inst_up,bind_up,inst_under]; rfl

namespace Sequent

def changePoint (u : Fact n Γ (typed x a)) (e : Fact n Γ (eqv x y)) :
    Fact n Γ (typed y a) := by
  have z := congruence (typed (.var 0) a.up) (by simp [valid,u.sub.dst]) e
  rw [Omega.Term.inst_typed,Omega.Term.inst_typed,inst_up,inst_up] at z
  exact u.trans z.fst.read

def truncBeta (c : Fact n Γ (coherent a t)) (u : Fact n Γ (typed x a)) :
    Fact n Γ (eqv (.iUnion a t) (t.inst x)) := by
  have d := c.specialize u
  rw [inst_coherent] at d
  have h := d.dst
  simp only [Scope.valid_every,Scope.valid_eqv,Omega.Term.valid_up_iff,Bool.and_eq_true] at h
  apply equal _ (unionR h.2.2 u (refl u.ctx h.2.1))
  apply cut d
  apply unionL
  let v := fresh (d.ctx.cons d.src d.dst) u.sub.dst
  have k : Fact (n+1) _ (every a (eqv (t.inst x).up t)).up := hyp v.ctx 2
  rw [up_every] at k
  have z := k.specialize v
  rw [here] at z
  exact z.snd.read

def truncElim (s : b.valid (n+1)) (e : Fact n Γ (typed p (squash a)))
    (k : Fact (n+1) (Omega.Check.extend Γ a) (typed t (b.inst truth).up))
    (c : Fact n Γ (coherent a t)) :
    Fact n Γ (typed (.iUnion a t) (b.inst p)) := by
  let h := squashBound e.ctx k.ctx.bound
  let eq := congruence b s (proofEq h e).symm
  let all := c.both (universal k)
  apply weaken _ eq.fst.read
  apply (truthOf h e).trans
  apply cut all
  apply unionL
  let v := fresh (all.ctx.cons all.src all.dst) k.ctx.bound
  have d : Fact (n+1) _ (.meet (coherent a t).up (every a (typed t (b.inst truth).up)).up) :=
    hyp v.ctx 2
  rw [up_coherent,up_every] at d
  have z := d.snd.specialize v
  have m := truncBeta d.fst v
  rw [here] at z m
  have g : (typed (.iUnion a t) (b.inst truth)).up =
      typed (.iUnion a.up t.under) (b.inst truth).up := by
    rw [typed,up,Omega.Term.rename]
    change Term.meet (single (.iUnion a t)).up _ = _
    rw [up_single]; rfl
  rw [g]
  exact changePoint z m.symm

/-- The factor, computed by the same union as dependent elimination. -/
def factor (c : Fact n Γ (coherent a t)) :
    Fact n Γ (every a (eqv (Term.iUnion a t).up t)) := by
  apply cut c
  apply universal
  have scope := c.dst
  rw [coherent,Scope.valid_every,Bool.and_eq_true] at scope
  let v := fresh (c.ctx.cons c.src c.dst) scope.1
  have d : Fact (n+1) _ (coherent a t).up := hyp v.ctx 2
  rw [up_coherent] at d
  have u := truncBeta d v
  rw [here] at u
  exact u

def coherentOf (e : Fact n Γ (every a (eqv b.up t))) : Fact n Γ (coherent a t) := by
  have scope := e.dst
  rw [Scope.valid_every,Bool.and_eq_true] at scope
  apply cut e
  apply universal
  apply universal
  let v := fresh (e.ctx.cons e.src e.dst) scope.1
  let w := fresh v.ctx (valid_up scope.1)
  have old : Fact (n+2) _ (every a (eqv b.up t)).up.up := hyp w.ctx 4
  have z : Fact (n+2) _ (typed (.var 1) a.up.up) := term (hyp w.ctx 2) (hyp w.ctx 3)
  rw [up_every,up_every] at old
  have u := old.specialize z
  have d := old.specialize w
  rw [here] at d
  have e (x : Term) : x.under.under.inst (.var 1) = x.up := by
    unfold under Omega.Term.inst
    rw [bind_rename,bind_rename]
    have z : (Foundation.push (.var 1) Term.var ∘ T.liftRen Nat.succ) ∘ T.liftRen Nat.succ =
        Term.var ∘ Nat.succ := by
      funext i; cases i <;> rfl
    rw [z,← bind_rename,Omega.Term.bind_id]; rfl
  rw [e] at u
  change Fact (n+2) _ (eqv b.up.under t.under) at d
  rw [up_under] at d
  exact u.symm.eqTrans d

def proofsCohere (h : Sequent (n+1) (Omega.Check.extend Γ a) b truth)
    (u : Fact (n+1) (Omega.Check.extend Γ a) (typed t b)) : Fact n Γ (coherent a t) :=
  coherentOf (b := truth) (universal (proofEq h u).symm)

theorem factors (n : Nat) (Γ : Omega.Check.Context) (a t : Term) :
    Nonempty (Fact n Γ (coherent a t)) ↔
      ∃ b : Term, Nonempty (Fact n Γ (every a (eqv b.up t))) :=
  ⟨fun ⟨h⟩ => ⟨_,⟨factor h⟩⟩,by rintro ⟨_,⟨p⟩⟩; exact ⟨coherentOf p⟩⟩

end Sequent
end ProofSTT.Foundation.Universe
