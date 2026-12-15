import ProofSTT.Foundation.Universe.Check.Header
import ProofSTT.Foundation.Universe.Reduction.Boundary

/-!
Expose the size requirement inside a box-free claim. The instructions
still check the original proof, including all universe declarations.
No additional local hypotheses are carried across the change of names.
-/
namespace ProofSTT.Foundation.Universe.Check
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u

theorem declaration_iff (ρ : Env.{u}) {us}
    (h : levelsFrom (inner 0) us) :
    Satisfies ρ (declarations us) ↔ Supports.{u} us.length := by
  refine ⟨?_,declares_zero ρ h⟩
  have lower (i) (vs) (c : levelsFrom (inner i) vs)
      (p : Satisfies ρ (declarations vs)) (m : Supports.{u} i) :
      Supports.{u} (i + vs.length) := by
    induction vs generalizing i with
    | nil => exact m
    | cons s rest ih =>
      simp only [levelsFrom,Bool.and_eq_true,decide_eq_true_eq] at c
      obtain ⟨rfl,k⟩ := c
      have t := (small_inner ρ i).mp (p (truth,small (inner i))
        (List.mem_cons_self ..) (runtime .nil) rfl)
      have q := ih (i+1) k (fun _ x => p _ (List.mem_cons_of_mem _ x)) t
      rwa [List.length_cons,show i+(rest.length+1) = i+1+rest.length from by omega]
  intro p
  simpa using lower 0 us h p ground

def expose (us : List Term) (a b : Term) :=
  Reduction.query truth (imp (requirement us.length) (inc a b))

theorem expose_valid (us) {a b : Term} (p : a.valid 0) (q : b.valid 0) :
    (expose us a b).valid 0 := by
  have ok : valid 0 (requirement (List.length us)) := by
    cases us.length with
    | zero => rfl
    | succ i => exact Bool.and_eq_true_iff.mpr ⟨inner_valid i,rfl⟩
  apply Reduction.valid_query rfl
  simp [imp,notP,diff,inc,squash,truth,valid,p,q,ok]

theorem expose_iff {us : List Term} (h : levelsFrom (inner 0) us) (a b : Term) :
    Valid.{u} ⟨0,[],truth,expose us a b⟩ ↔ Valid.{u} ⟨0,declarations us,a,b⟩ := by
  change (∀ ρ : Env.{u}, Satisfies ρ [] → eval ρ truth ⊑ eval ρ (expose us a b)) ↔
    ∀ ρ : Env.{u}, Satisfies ρ (declarations us) → eval ρ a ⊑ eval ρ b
  have ok (ρ : Env.{u}) : Satisfies ρ [] := by simp [Satisfies]
  simp only [ok,true_implies,expose,Reduction.validity,declaration_iff _ h]
  simp only [eval_truth,one_le]
  exact forall_congr' fun ρ => (holds_imp ..).trans (by rw [required,holds_inc])

inductive Presentation where
  | hide (levels : List Term) (x y : Term)
  | restore (levels : List Term)

namespace Presentation

def step (r : Presentation) (g : Omega.Check.Goal) : Option (List Omega.Check.Goal) :=
  match r with
  | .hide us a b =>
    if levelsFrom (inner 0) us ∧ g.lhs = truth ∧ g.rhs = expose us a b then
      some [⟨0,declarations us,a,b⟩] else none
  | .restore us =>
    if levelsFrom (inner 0) us ∧ g.ctx = declarations us then
      some [⟨0,[],truth,expose us g.lhs g.rhs⟩] else none

theorem sound (r : Presentation) (g : Omega.Check.Goal) (h : Solved.{u} (r.step g)) : Valid.{u} g := by
  obtain ⟨n,Γ,a,b⟩ := g
  cases r <;> simp only [step] at h <;> split at h <;> try contradiction
  case hide us x y _ =>
    obtain ⟨p,rfl,rfl⟩ := ‹levelsFrom _ us = true ∧ a = _ ∧ b = _›
    intro ρ _
    exact (expose_iff p x y).mpr ((solved_one ..).mp h) ρ (by simp [Satisfies])
  case restore us _ =>
    obtain ⟨p,rfl⟩ := ‹levelsFrom _ us = true ∧ Γ = _›
    exact (expose_iff p a b).mp ((solved_one ..).mp h)

end Presentation
end ProofSTT.Foundation.Universe.Check
