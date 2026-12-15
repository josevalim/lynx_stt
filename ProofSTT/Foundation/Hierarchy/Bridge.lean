import ProofSTT.Foundation.Hierarchy.Goals
import ProofSTT.Foundation.Hierarchy.Realization
import ProofSTT.Foundation.Transfer

/-! Interactions across levels. Boxing preserves equality in both
directions, not strict inclusion. The graph rule requires a singleton
and a proof of totality. The base rule rechecks the supplied bundle. -/
namespace ProofSTT.Foundation.Hierarchy
open Term Ty

inductive Bridge where
  | literal (v : Val)
  | boxed (level : Nat) (a : Term)
  | paired (level : Nat) (x y : Term)
  | box
  | unbox
  | graph (fn a b : Term)
  | base (bundle : Foundation.Bundle)
  deriving Repr

namespace Bridge

def step (r : Bridge) (g : Goal) : Option (List Goal) :=
  let ⟨Γ,Δ,i,a,b⟩ := g
  match r with
  | .literal v => if i = 0 ∧ a = truth ∧ b = single 0 (.lit v) then some [] else none
  | .boxed j t => if i = 0 ∧ a = truth ∧ b = single (j+1) (.box t) then some [] else none
  | .paired j x y =>
    if i = 0 ∧ a = truth ∧ b = single j (.prod x y) then
      some [⟨Γ,Δ,0,truth,single j x⟩,⟨Γ,Δ,0,truth,single j y⟩]
    else none
  | .box => match i,a,b with
    | j+1,.box x,.box y => some [⟨Γ,Δ,j,x,y⟩,⟨Γ,Δ,j,y,x⟩]
    | _,_,_ => none
  | .unbox => some [⟨Γ,Δ,i+1,.box a,.box b⟩]
  | .graph f x y =>
    if i = 1 ∧ a = asMap f x ∧ b = space 0 x y then
      some [⟨Γ,Δ,0,truth,single 0 f⟩,⟨Γ,Δ,0,f,total x y⟩]
    else none
  | .base c =>
    if i = 0 ∧ a = Term.base c.main.lhs ∧ b = Term.base c.main.rhs ∧ c.check then some [] else none

theorem sound (r : Bridge) (g : Goal) (h : Solved (r.step g)) : g.Valid := by
  obtain ⟨Γ,Δ,i,a,b⟩ := g
  intro ρ e
  change Satisfies ρ Δ at e
  change eval ρ i a ⊑ eval ρ i b
  cases r <;> simp only [step] at h
  case literal v =>
    split at h <;> try contradiction
    obtain ⟨rfl,rfl,rfl⟩ := ‹i = _ ∧ a = _ ∧ b = _›
    exact (one_le ..).mpr ((holds_single ..).mpr ⟨v,rfl⟩)
  case boxed j t =>
    split at h <;> try contradiction
    obtain ⟨rfl,rfl,rfl⟩ := ‹i = _ ∧ a = _ ∧ b = _›
    exact (one_le ..).mpr ((holds_single ..).mpr ⟨_,eval_box ..⟩)
  case paired j x y =>
    split at h <;> try contradiction
    obtain ⟨rfl,rfl,rfl⟩ := ‹i = _ ∧ a = _ ∧ b = _›
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    obtain ⟨u,l⟩ := (holds_single ..).mp (Goal.fact p e)
    obtain ⟨v,r⟩ := (holds_single ..).mp (Goal.fact q e)
    exact (one_le ..).mpr ((holds_single ..).mpr ⟨node j u v,by rw [eval_prod,l,r,product_one]⟩)
  case box =>
    split at h <;> try contradiction
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    exact (extensionality ..).mpr (Ty.ext (p _ e) (q _ e))
  case unbox =>
    rw [(extensionality ..).mp ((solved_one ..).mp h _ e)]
    exact Ty.refl _
  case graph f x y =>
    split at h <;> try contradiction
    obtain ⟨rfl,rfl,rfl⟩ := ‹i = _ ∧ a = _ ∧ b = _›
    obtain ⟨s,u⟩ := (solved_two ..).mp h
    obtain ⟨_,k,p⟩ := Goal.witness s u e
    exact asMap_total _ _ _ k p
  case base c =>
    split at h <;> try contradiction
    obtain ⟨rfl,rfl,rfl,k⟩ := ‹i = _ ∧ a = _ ∧ b = _ ∧ _›
    rw [base_eval,base_eval]
    exact Bundle.sound k _

end Bridge
end ProofSTT.Foundation.Hierarchy
