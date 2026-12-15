import ProofSTT.Foundation.Omega.Goals
import ProofSTT.Foundation.Omega.Reduction.Boundary

/-!
Using the exact semantic reduction as a proof conversion. The premise
is checked with no hypotheses, since its assignment may be permuted.
The proof language can still use the original presentation.
-/
namespace ProofSTT.Foundation.Omega.Check
open Term Ty

inductive Presentation where
  | hide (x y : Term)
  | restore
  deriving Repr

namespace Presentation

def step (r : Presentation) (g : Goal) : Option (List Goal) :=
  match r with
  | .hide x y =>
    if g.lhs = truth ∧ g.rhs = Reduction.query x y then
      some [⟨g.depth,[],x,y⟩] else none
  | .restore => some [⟨g.depth,[],truth,Reduction.query g.lhs g.rhs⟩]

theorem sound (r : Presentation) (g : Goal) (h : Solved (r.step g)) : g.Valid := by
  obtain ⟨n,Γ,a,b⟩ := g
  intro ρ _
  change eval ρ a ⊑ eval ρ b
  cases r <;> simp only [step] at h
  case hide x y =>
    split at h <;> try contradiction
    obtain ⟨rfl,rfl⟩ := ‹a = _ ∧ b = _›
    exact (Reduction.validity x y).mpr (fun σ => (solved_one ..).mp h σ (by simp [Satisfies])) ρ
  case restore =>
    exact (Reduction.validity a b).mp (fun σ => (solved_one ..).mp h σ (by simp [Satisfies])) ρ

end Presentation
end ProofSTT.Foundation.Omega.Check
