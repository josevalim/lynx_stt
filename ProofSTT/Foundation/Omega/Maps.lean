import ProofSTT.Foundation.Omega.Tower

/-! Explicit proof steps for dependent functions selected at a variable rank. -/
namespace ProofSTT.Foundation.Omega.Check
open Term Ty

inductive MapRule where
  | intro (domain family body : Term)
  | apply (domain family f x : Term)
  | beta (domain body x : Term)
  | eta (domain family f : Term)
  | ext (domain family f g : Term)
  deriving Repr

namespace MapRule

def claim (d : Term) : MapRule → Term
  | .intro a b t => typed (lambda d a t) (piSpace d a b)
  | .apply _ b f x => typed (app f x) (.meet d (b.inst x))
  | .beta a t x => eqv (app (lambda d a t) x) (.meet d (t.inst x))
  | .eta a _ f => eqv (lambda d a (app f.up (.var 0))) f
  | .ext _ _ f g => eqv f g

def goals (n : Nat) (Γ : Context) (d : Term) : MapRule → List Goal
  | .intro a b t => [⟨n+1,extend Γ (.meet d a),truth,typed t (.meet d.up b)⟩]
  | .apply a b f x => [⟨n,Γ,truth,typed f (piSpace d a b)⟩,⟨n,Γ,truth,typed x (.meet d a)⟩]
  | .beta a _ x => [⟨n,Γ,truth,typed x (.meet d a)⟩]
  | .eta a b f => [⟨n,Γ,truth,typed f (piSpace d a b)⟩]
  | .ext a b f g => [⟨n,Γ,truth,typed f (piSpace d a b)⟩,⟨n,Γ,truth,typed g (piSpace d a b)⟩,
      ⟨n+1,extend Γ (.meet d a),truth,eqv (app f.up (.var 0)) (app g.up (.var 0))⟩]

def step (j : Term) (r : MapRule) (g : Goal) : Option (List Goal) :=
  if g.lhs = truth ∧ g.rhs = r.claim (rankAt j) then
    some (⟨g.depth,g.ctx,truth,typed j numbers⟩ :: r.goals g.depth g.ctx (rankAt j))
  else none

theorem valid (ρ d) (i : Nat) (n Γ) (r : MapRule) (u : eval ρ d = carrier i)
    (e : Satisfies ρ Γ) (h : Solved (some (r.goals n Γ d))) : holds ρ (r.claim d) := by
  cases r <;> simp only [claim,goals] at h ⊢
  case intro =>
    exact pi_intro u fun _ m => Goal.input ((solved_one ..).mp h) e m
  case apply =>
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    exact pi_elim u (Goal.fact p e) (Goal.fact q e)
  case beta =>
    exact (holds_eqv ..).mpr (lambda_beta u _ (Goal.fact ((solved_one ..).mp h) e))
  case eta =>
    exact (holds_eqv ..).mpr (lambda_eta u (Goal.fact ((solved_one ..).mp h) e))
  case ext =>
    obtain ⟨p,q,k⟩ := (solved_three ..).mp h
    exact (holds_eqv ..).mpr ((funext_iff u (Goal.fact p e) (Goal.fact q e)).mpr
      fun _ m => (holds_eqv ..).mp (Goal.input k e m))

theorem sound (j : Term) (r : MapRule) (g : Goal) (h : Solved (r.step j g)) : g.Valid := by
  obtain ⟨n,Γ,a,b⟩ := g
  simp only [step] at h
  split at h <;> try contradiction
  obtain ⟨rfl,rfl⟩ := ‹a = _ ∧ b = _›
  intro ρ e
  have t : Goal.Valid ⟨n,Γ,truth,typed j numbers⟩ := h _ (.head _)
  obtain ⟨i,u⟩ := rank_exists (Goal.fact t e)
  exact prove (valid _ _ _ n Γ r u e fun k m => h k (.tail _ m))

end MapRule
end ProofSTT.Foundation.Omega.Check
