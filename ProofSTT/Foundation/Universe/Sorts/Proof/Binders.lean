import ProofSTT.Foundation.Universe.Sorts.Proof.Binding

/-! Explicit proof construction under fresh singleton and type binders. -/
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

def fresh (h : Scoped n Γ) (s : a.valid n) :
    Fact (n+1) (Omega.Check.extend Γ a) (typed (.var 0) a.up) :=
  term (hyp (h.extend s) 0) (hyp (h.extend s) 1)

def universal (u : Fact (n+1) (Omega.Check.extend Γ a) b) :
    Fact n Γ (every a b) :=
  (refl u.ctx.reset rfl).both (one (.bind .interR) u
    (u.ctx.reset.goal rfl (by simp [inter,valid,u.ctx.bound,u.dst])) rfl)

def specialize (u : Fact n Γ (every a b)) (v : Fact n Γ (typed x a)) :
    Fact n Γ (b.inst x) := by
  have s := u.dst
  simp only [Scope.valid_every,Bool.and_eq_true] at s
  have k := valid_inst s.2 v.sub.src
  have d : Sequent n Γ (inter a b) (b.inst x) :=
    share v fun w =>
      three (.bind (.interL x)) w.fst w.sub (refl w.ctx k) (w.ctx.goal u.snd.dst k) rfl
  exact u.snd.trans d

def unionL (u : Sequent (n+1) (Omega.Check.extend Γ a) b c.up) :
    Sequent n Γ (.iUnion a b) c :=
  one (.bind .unionL) u (u.ctx.reset.goal (by simp [valid,u.ctx.bound,u.src])
    (by simpa only [Omega.Term.valid_up_iff] using u.dst)) rfl

def unionR (s : b.valid (n+1)) (h : Fact n Γ (typed x a))
    (p : Sequent n Γ c (b.inst x)) : Sequent n Γ c (.iUnion a b) :=
  share (h.both p.reflect) fun w =>
    three (.bind (.unionR x)) w.fst.fst w.fst.sub w.snd.read
      (w.ctx.goal p.src (by simp [valid,h.sub.dst,s])) rfl

def existsL (u : Sequent (n+1) (Omega.Check.liftCtx Γ) b c.up) :
    Sequent n Γ (ex b) c :=
  one (.bind .exL) u (u.ctx.drop.goal (by simp [ex,valid,u.src])
    (by simpa only [Omega.Term.valid_up_iff] using u.dst)) rfl

def existsR (s : b.valid (n+1)) (d : x.valid n) (p : Sequent n Γ c (b.inst x)) :
    Sequent n Γ c (ex b) :=
  one (.bind (.exR x)) p (p.ctx.goal p.src (by simp [ex,valid,s]))
    (by simp [Rule.step,Omega.Check.Binder.step,d,ex])

def selectIntro (u : Fact n Γ p) (v : a.valid n) : Sequent n Γ a (select p a) := by
  have m := term (literal u.ctx .nil) ((refl u.ctx (a := truth) rfl).both u)
  exact unionR (b := a.up) (valid_up v) m
    (by rw [Omega.Term.inst_up]; exact refl u.ctx v)

def squashIntro (u : Fact n Γ (typed x a)) : Fact n Γ (squash a) :=
  unionR (b := truth) rfl u (refl u.ctx rfl)

def squashBound (h : Scoped n Γ) (s : a.valid n) : Sequent n Γ (squash a) truth :=
  unionL (refl (h.extend s) rfl)

def fromProof (h : Fact n Γ p) : Fact n Γ (typed truth p) :=
  term (literal h.ctx .nil) h

def proofEq (h : Sequent n Γ p truth) (d : Fact n Γ (typed x p)) : Fact n Γ (eqv x truth) :=
  share (d.both h.reflect) fun w =>
    let v := w.fst.sub.trans w.snd.read
    equal v (unique (literal w.ctx .nil) w.fst.fst v)

def truthOf (h : Sequent n Γ p truth) (d : Fact n Γ (typed x p)) : Fact n Γ p :=
  share (d.both h.reflect) fun w =>
    let v := w.fst.sub
    (unique (literal w.ctx .nil) w.fst.fst (v.trans w.snd.read)).trans v

def irrelevant (h : Sequent n Γ p truth) (d : Fact n Γ (typed x p)) (e : Fact n Γ (typed y p)) :
    Fact n Γ (eqv x y) :=
  (proofEq h d).eqTrans (proofEq h e).symm

end Sequent
end ProofSTT.Foundation.Universe
