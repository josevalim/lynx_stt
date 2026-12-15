import ProofSTT.Foundation.Universe.Kernel

/-!
Lift arbitrary checked runtime streams into a subtyping question about
the bottom hereditary universe. Check scope before expanding the quoted
body. The only assumption in the output is exposed in its header.
-/
namespace ProofSTT.Foundation.Universe.Certificate
open Ty Check Strata
open Omega (Term)
open Omega.Term (truth inc notP diff squash valid)
universe u

def toReflection (c : Bundle) : Certificate :=
  let a := c.main.lhs
  let b := c.main.rhs
  let op := Reflection.direct (inner 0) a b
  ⟨[inner 0],truth,op.title,[.reflect op,.layer .start,.order (.hyp 0),
    .derived (.internal (Program.base a) (Program.base b)),.lower (.runtime c)]⟩

private theorem starts : valid 0 (stratum (inner 0)) := by decide +kernel
private theorem declared : valid 0 (small (inner 0)) := by decide +kernel
private theorem test_scope (a b) : valid 0 (Reflection.query (inner 0) a b) := by
  have t := Truth.reflects_valid (inner_valid 0)
  simp [Reflection.query,inc,notP,diff,squash,truth,valid,t]

theorem toReflection_iff (c : Bundle) : (toReflection c).check ↔ c.check := by
  have ok : levelsFrom (inner 0) [inner 0] := by decide +kernel
  have easy (a b : Term) (s : valid 0 a) (k : valid 0 b) : valid 0 (inc a b) := by
    simp [inc,notP,diff,squash,truth,valid,s,k]
  have same := test_scope (Program.base c.main.lhs) (Program.base c.main.rhs)
  by_cases k : c.check
  · have s := Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp k).2).1
    have l := Program.base_valid s.1
    have r := Program.base_valid s.2
    have t : valid 0 truth := rfl
    simp [toReflection,check,ok,replay,Rule.step,Import.step,Import.test,k,Omega.Check.Goal.valid,
      l,r,t,easy _ _ l r,declared,starts,same,declarations,Reflection.step,Reflection.title,
      Reflection.ready,Reflection.facts,s.1,s.2,claim,fact,Layer.step,Layer.title,Layer.facts,Layer.need,
      Omega.Check.Order.step,derivedStep,Omega.Check.Derived.step]
  · by_cases h : (Reflection.direct (inner 0) c.main.lhs c.main.rhs).ready
    · simp [toReflection,check,replay,Rule.step,Import.step,Import.test,k,Reflection.step,h,
        Reflection.title,Reflection.facts,claim,fact,Layer.step,Layer.title,Layer.facts,Layer.need,
        Omega.Check.Order.step,derivedStep,Omega.Check.Derived.step,declarations]
    · simp [toReflection,check,replay,Rule.step,k,Reflection.step,h]

def reflect (c : Bundle) : Option Certificate :=
  if c.check then some (toReflection c) else none

theorem reflect_iff (c : Bundle) : (∃ p, reflect c = some p ∧ p.check) ↔ c.check := by
  by_cases k : c.check <;> simp [reflect,k,toReflection_iff]

end ProofSTT.Foundation.Universe.Certificate
