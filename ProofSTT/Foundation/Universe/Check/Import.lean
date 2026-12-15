import ProofSTT.Foundation.Universe.Limit.Strict
import ProofSTT.Foundation.Universe.Check.Tree
import ProofSTT.Foundation.Universe.Check.Program
import ProofSTT.Foundation.Transfer
import ProofSTT.Foundation.Omega.Kernel

/-!
Direct runtime imports and two imports from the first limit. Check the entire supplied certificate
before translating its endpoints or quoting its inclusion. The latter
uses the one uniform truth expression for all Ω statements.
-/
namespace ProofSTT.Foundation.Universe.Check
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u

inductive Import where
  | runtime (bundle : Bundle)
  | direct (proof : Omega.Certificate)
  | quote (proof : Omega.Certificate)

namespace Import

def test (a b : Term) : Import → Bool
  | .runtime bdl => bdl.check && decide (a = Program.base bdl.main.lhs) &&
      decide (b = Program.base bdl.main.rhs)
  | .direct c => c.check && decide (a = Limit.translate c.lhs) && decide (b = Limit.translate c.rhs)
  | .quote c => c.check && decide (a = .lit (Limit.code (inc c.lhs c.rhs))) &&
      decide (b = Limit.reflects)

def step (r : Import) (g : Omega.Check.Goal) : Option (List Omega.Check.Goal) :=
  if r.test g.lhs g.rhs then some [] else none

theorem sound (r : Import) (g : Omega.Check.Goal) (h : Solved.{u} (r.step g)) : Valid.{u} g := by
  obtain ⟨n,Γ,a,b⟩ := g
  simp only [step] at h
  split at h <;> try contradiction
  rename_i k
  intro ρ _
  change eval ρ a ⊑ eval ρ b
  cases r with
  | runtime bdl =>
    simp [test] at k
    obtain ⟨⟨t,rfl⟩,rfl⟩ := k
    exact (Program.inclusion ..).mpr (Bundle.sound t) ρ
  | direct c =>
    simp [test] at k
    obtain ⟨⟨t,rfl⟩,rfl⟩ := k
    exact (Limit.inclusion ..).mpr (Omega.Certificate.sound t) ρ
  | quote c =>
    simp [test] at k
    obtain ⟨⟨t,rfl⟩,rfl⟩ := k
    obtain ⟨l,r⟩ := Omega.Certificate.sorted t
    rw [eval_lit,one_le]
    exact (Limit.reflects_subtyping ρ l r).mpr (Omega.Certificate.sound t)

end Import
end ProofSTT.Foundation.Universe.Check
