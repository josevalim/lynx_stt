import ProofSTT.Foundation.Universe.Sorts.Proof.Cases

/-! Name formation and implicit size obligations. -/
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

theorem domain (u : Fact n Γ (named d a)) : d.valid n := by
  have h := u.dst; simp only [Scope.valid_named,Bool.and_eq_true] at h; exact h.1
theorem body (u : Fact n Γ (named d a)) : a.valid n := by
  have h := u.dst; simp only [Scope.valid_named,Bool.and_eq_true] at h; exact h.2

def asCode (u : Fact n Γ (named d a)) : Fact n Γ (typed (.box a) d) :=
  one (.naming (.intro d a)) u (u.ctx.goal rfl (by simp [valid,u.domain,u.body]))
    (by simp [Rule.step,Check.Naming.step,Check.claim,Check.Naming.title,Check.Naming.need,Check.fact])

def asName (u : Fact n Γ (typed (.box a) d)) : Fact n Γ (named d a) :=
  squashIntro (u.fst.term (u.sub.both (refl u.ctx u.sub.src)))

def smallOf (u : Fact n Γ (named d a)) : Fact n Γ (small a) :=
  one (.naming (.smallOf d a)) u (u.ctx.goal rfl (by simp [u.body]))
    (by simp [Rule.step,Check.Naming.step,Check.claim,Check.Naming.title,Check.Naming.need,Check.fact])

def smallName (u : Fact n Γ (small a)) : Fact n Γ (named names a) :=
  one (.naming (.asCode a)) u (u.ctx.goal rfl (by
    simp only [Scope.valid_named,← Scope.valid_small a n,u.dst]
    rfl)) (by simp [Rule.step,Check.Naming.step,Check.claim,Check.Naming.title,Check.Naming.need,Check.fact])

def decode (u : Fact n Γ (small a)) : Fact n Γ (eqv (readSet (.box a)) a) :=
  one (.naming (.decode a)) u (u.ctx.goal rfl (by
    have := u.dst; simp at this; simp [valid,this])) (by simp [Rule.step,Check.Naming.step,Check.claim,Check.Naming.title,Check.Naming.need,Check.fact])

def encode (u : Fact n Γ (typed x names)) : Fact n Γ (eqv (.box (readSet x)) x) :=
  one (.naming (.encode x)) u (u.ctx.goal rfl (by simp [valid,u.sub.src]))
    (by simp [Rule.step,Check.Naming.step,Check.claim,Check.Naming.title,Check.Naming.need,Check.fact])

def unbox (u : Fact n Γ (small a)) (e : Sequent n Γ (.box a) (.box b)) : Sequent n Γ a b :=
  two (.derived .unbox) u e (u.ctx.goal e.src e.dst) rfl

def outer (h : Scoped n Γ) : Fact n Γ (closedTy names) :=
  close (.naming .outer) (h.goal rfl (Omega.Term.weaken (n := 0) (by decide) (Nat.zero_le _)))
    (by simp [Rule.step,Check.Naming.step,Check.claim,Check.Naming.title,Check.Naming.need])

def classify (h : Fact n Γ (closedTy d)) (u : Fact n Γ (typed x d)) :
    Fact n Γ (named d (readSet x)) :=
  two (.naming (.read d x)) h u (h.ctx.goal rfl (by simp [u.sub.src,u.sub.dst]))
    (by simp [Rule.step,Check.Naming.step,Check.claim,Check.Naming.title,Check.Naming.need,Check.fact])

def namedLit (h : Fact n Γ (closedTy d)) (s : d.valid n) (v : Val) :
    Fact n Γ (named d (.lit v)) :=
  one (.formation d (.literal v)) h (h.ctx.goal rfl (by simp [s,valid]))
    (by simp [Rule.step,Check.Formation.step,Check.claim,Check.Formation.result,Check.Formation.goals,Check.fact])

def subset (h : Fact n Γ (closedTy d)) (u : Fact n Γ (named d b)) (k : Sequent n Γ a b) :
    Fact n Γ (named d a) :=
  three (.formation d (.sub a b)) h u k (h.ctx.goal rfl (by simp [u.domain,k.src]))
    (by simp [Rule.step,Check.Formation.step,Check.claim,Check.Formation.result,Check.Formation.goals,Check.fact])

def mono (h : Sequent n Γ d b) (u : Fact n Γ (named d a)) :
    Fact n Γ (named b a) :=
  two (.naming (.move d b a)) h.reflect u (u.ctx.goal rfl (by simp [h.dst,u.body]))
    (by simp [Rule.step,Check.Naming.step,Check.claim,Check.Naming.title,Check.Naming.need,Check.fact])

def provedSmall (u : Sequent n Γ a truth) : Fact n Γ (small a) :=
  smallOf (subset (outer u.ctx) (namedLit (outer u.ctx) rfl .nil) u)

def isPower (u : Sequent n Γ a b) : Sequent n Γ (.box a) (powerTy b) := by
  let f := Term.select (inc (.var 0) b.up) (.box (.var 0))
  apply existsR (b := f) (by simp [f,valid,u.dst]) u.src
  change Sequent n Γ (.box a) (select (inc a (b.up.inst a)) (.box a))
  rw [Omega.Term.inst_up]
  exact selectIntro u.reflect u.src

def proposition (u : Sequent n Γ a truth) : Fact n Γ (Sorts.hasSort a 0) :=
  asName (term u.provedSmall.smallName.asCode.fst u.isPower)

end Sequent
end ProofSTT.Foundation.Universe
