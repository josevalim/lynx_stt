import ProofSTT.Foundation.Behavior.Spinners

/-! Contextual equivalence, productive recursion, and the proof boundary. -/
namespace ProofSTT.Foundation.Behavior.Tests
open Ty Execution T Spinners

set_option maxRecDepth 8192

example : body.positive := rfl
example : (T.arr (.var 0) .bot).corecursive? = none := rfl
example : (T.iUnion .nil (.neg (.var 1))).corecursive? = none := rfl
example : productive.corecursive? = some stream := rfl
example (ρ : Model) : simulation.den ρ = (body.inst simulation).den ρ :=
  nu_fixed ρ (T.mono (by decide) ρ)
example (ρ : Model) (x y : Val) :
    holds ordinary ρ (contextual (.lit x) (.lit y)) ↔ ∀ (t : Expr) (σ : Env),
      Diverges (.eval (x::σ) t) ↔ Diverges (.eval (y::σ) t) :=
  full_abstraction rfl rfl
example (x y : Val) : ordinary (one y) Ty.empty ⊑ ordinary (one x) Ty.empty ↔ Below x y :=
  singleton

-- The two results are themselves the original, unequal closures.
example : Spinners.compare.certificate.check := accepted
example : infinite.certificate.check := infinite.checked rfl rfl
example : force.certificate.check := force.checked rfl rfl
example (σ τ : Env) (x : Val) :
    Match (.call (spin σ) x) (.call (spin τ) x) :=
  (same_in_contexts σ τ).app (Same.refl x)
example (ρ : Model) : ¬holds ordinary ρ (behavioral (.lit (spin [])) (.lit (spin [.nil]))) :=
  different_results ρ (by decide)
example : ¬Thunks.chain.den (fun _ => Ty.empty) Thunks.spin := outside_finite

-- There is no total control primitive for atom comparison in this machine.
example : Same (.atom "a") (.atom "b") :=
  ⟨Behavior.atom (by decide) _, Behavior.atom (by decide) _⟩
example : ¬Same .nil (.atom "a") := by
  intro h; have p := (unfold h.1).shape; contradiction
example : Same (.atom "a") (.cons .nil (.atom "b")) := by
  refine ⟨Behavior.fold ⟨rfl,?_,?_⟩,Behavior.atom (by decide) _⟩
  · rintro a b k t
    cases k
    rcases cases_proper t with h|⟨_,_,h,_⟩ <;> contradiction
  · intro _ r _
    exact ⟨.error,⟨1,rfl⟩,by cases r <;> trivial⟩
example : ¬Same (.atom "a") (.cons .nil .nil) := by
  intro h
  obtain ⟨_,_,k,_⟩ := (unfold h.1).cell _ _ rfl (lists.nil _)
  contradiction

-- A context rule needs the simulation and both singleton proofs.
example : Certificate.check ⟨.arr .nil .bot,.arr (.atom "a") .bot,
    [.call .context,.order (.literal .nil),.order (.literal (.atom "a")),.order .refl]⟩ = false :=
  by decide
example : Certificate.check ⟨.prod .nil .nil,.bot,
    [.call .context,.order (.literal .nil),.order (.literal .nil),.order .refl]⟩ = false := by decide
example : Certificate.check ⟨.prod .nil .nil,simulation,
    [.call .context,.order (.literal .nil),.order (.literal .nil),.order .refl]⟩ := by decide

end ProofSTT.Foundation.Behavior.Tests
