import ProofSTT.Foundation.Hierarchy.Proof.Instantiation.Binders
import ProofSTT.Foundation.Hierarchy.Proof.Calculation

/-! Closed runtime proofs remain closed. Open realizations and symbolic
calculations transform their terms, leaving execution traces alone. -/
namespace ProofSTT.Foundation.Hierarchy
open Term

theorem Term.bind_space (σ : Nat → Term) (i a b) :
    (space i a b).bind σ = space i (a.bind σ) (b.bind σ) := by
  simp only [space,piSpace,isMap,ex,bind_select,bind_inc,Term.bind,sigma,every,inter,
    bind_single,bind_fiber,bind_under,bind_up]
  rfl

theorem Term.bind_asMap (σ : Nat → Term) (f a) :
    (asMap f a).bind σ = asMap (f.bind σ) (a.bind σ) := by
  simp only [asMap,observed,resultOf,sigma,bind_collect,returns,bind_inc,total,diff,Term.bind,bind_up]
  rfl

theorem Calculation.bind_expand (σ : Nat → Term) (args : List Term) (p : Algebra.Pattern) :
    (expand args p).bind σ = expand (args.map (Term.bind σ)) p := by
  induction p with
  | nil | atom => rfl
  | pair a b l r => rw [expand,Term.bind,l,r]; rfl
  | run p a h => rw [expand,Calculation.bind_apply,h]; rfl
  | var n =>
    rw [expand,expand,List.getElem?_map]
    cases args[n]? <;> rfl

namespace Instantiation
variable {Γ Θ : Scope} {Δ Ξ : Context} {m : Change}

theorem Fits.calculations (f : Fits m Γ Δ Θ Ξ) (args : List Term) :
    Stack (List.replicate args.length m) (Calculation.premises Γ Δ args)
      (Calculation.premises Θ Ξ (args.map (Term.bind m.σ))) := by
  induction args with
  | nil => exact .nil
  | cons a l ih =>
    rw [List.length_cons,List.replicate_succ]
    have e := f.push 0 truth (single 0 a) ih
    rw [bind_single] at e
    exact e

namespace Change
variable (m : Change)

def bridge : Bridge → Bridge
  | .boxed j a => .boxed j (a.bind m.σ)
  | .paired j x y => .paired j (x.bind m.σ) (y.bind m.σ)
  | .graph f x y => .graph (f.bind m.σ) (x.bind m.σ) (y.bind m.σ)
  | r => r

def bridgeKids : Bridge → List Change
  | .literal _ | .boxed .. | .base _ => []
  | .unbox => [m]
  | _ => [m,m]

theorem bridge_ok (r : Bridge) :
    Preserves m r.step (m.bridge r).step (m.bridgeKids r) := by
  intro Γ Δ Θ Ξ i a b gs f h
  cases r <;> simp only [Bridge.step] at h
  case unbox =>
    cases h
    exact ⟨_,rfl,.cons f .nil⟩
  case box =>
    split at h <;> try contradiction
    cases h
    exact ⟨_,rfl,.cons f (.cons f .nil)⟩
  all_goals
    split at h <;> try contradiction
    rename_i c
    cases h
  case base t =>
    obtain ⟨rfl,rfl,rfl,k⟩ := c
    obtain ⟨s,v⟩ := Certificate.sorted ((Certificate.ground_iff t).mpr k)
    refine ⟨[],?_,.nil⟩
    change (base t.main.lhs).valid [] 0 = true at s
    change (base t.main.rhs).valid [] 0 = true at v
    rw [bind_closed s,bind_closed v]
    simp [bridge,Bridge.step,k]
  all_goals obtain ⟨rfl,rfl,rfl⟩ := c
  case paired j x y =>
    refine ⟨_,?_,f.push 0 truth (single j x) (f.one 0 truth (single j y))⟩
    simp [bridge,Bridge.step,bind_single,truth,Term.bind]
  case graph g x y =>
    refine ⟨_,?_,f.push 0 truth (single 0 g) (f.one 0 g (total x y))⟩
    simp [bridge,Bridge.step,bind_space,bind_asMap,bind_single,truth,total,diff,Term.bind]
    rfl
  all_goals
    refine ⟨[],?_,.nil⟩
    simp [bridge,Bridge.step,truth,bind_single,Term.bind]

def calculation : Calculation → Calculation
  | .singleton p x => .singleton p (x.bind m.σ)
  | .reduce l r via args => .reduce l r via (args.map (Term.bind m.σ))

def calculationKids : Calculation → List Change
  | .singleton .. => [m]
  | .reduce _ _ _ args => List.replicate args.length m

open Calculation in
theorem calculation_ok (r : Calculation) :
    Preserves m r.step (m.calculation r).step (m.calculationKids r) := by
  intro Γ Δ Θ Ξ i a b gs f h
  simp only [Calculation.step] at h
  split at h <;> try contradiction
  obtain ⟨rfl,rfl⟩ := ‹i = 0 ∧ a = truth›
  cases r with
  | singleton p x =>
    dsimp only at h
    split at h <;> try contradiction
    rename_i e; subst b; cases h
    refine ⟨_,?_,f.one 0 truth (single 0 x)⟩
    simp [calculation,Calculation.step,bind_single,truth,Term.bind,Calculation.bind_apply]
  | reduce l t via args =>
    dsimp only at h
    split at h <;> try contradiction
    rename_i ok
    split at h <;> try contradiction
    rename_i e; subst b; cases h
    refine ⟨_,?_,f.calculations args⟩
    have q : inRange l t (args.map (Term.bind m.σ)) = inRange l t args := by simp [inRange]
    simp only [calculation,Calculation.step,bind_eqv,bind_expand,q,ok]
    simp [truth,Term.bind]

end Change
end Instantiation
end ProofSTT.Foundation.Hierarchy
