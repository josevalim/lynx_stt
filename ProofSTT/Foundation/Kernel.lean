import ProofSTT.Foundation.Order
import ProofSTT.Foundation.Binders
import ProofSTT.Foundation.Calls

/-!
The kernel accepts a finite prefix proof of a closed inclusion. All
premises are computed by the verifier. There is no instruction for μ,
induction, semantic entailment, or a call to a subtyping oracle.
-/
namespace ProofSTT.Foundation
open Ty

inductive Rule where
  | order (rule : Order)
  | bind (move : Binder)
  | call (rule : Call)
  deriving Repr

def Rule.step : Rule → Goal → Option (List Goal)
  | .order r => r.step
  | .bind b => b.step
  | .call c => c.step

theorem Rule.sound (r : Rule) (g : Goal) (h : Solved ordinary (r.step g)) : g.Valid ordinary := by
  cases r with
  | order r => exact r.sound _ _ h
  | bind b => exact b.sound _ _ h
  | call c => exact c.sound _ h

def replay : List Rule → List Goal → Bool
  | [], gs => gs.isEmpty
  | _::_, [] => false
  | r::rs, g::gs =>
    match r.step g with
    | none => false
    | some ps => replay rs (ps ++ gs)

theorem replay_sound {rs : List Rule} {gs : List Goal} (h : replay rs gs) : Plan.Ready gs := by
  induction rs generalizing gs with
  | nil => simp [replay] at h; simp [h,Plan.Ready]
  | cons r rs ih =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      simp only [replay] at h
      split at h <;> try contradiction
      rename_i ps p
      obtain ⟨u,v⟩ := Plan.ready_append.mp (ih h)
      exact Plan.ready_cons.mpr ⟨r.sound g (by rw [p]; exact u),v⟩

structure Certificate where
  lhs : T
  rhs : T
  proof : List Rule
  deriving Repr

namespace Certificate

def under (c : Certificate) (Γ : Context) : Bool :=
  c.lhs.scopedAt 0 && c.rhs.scopedAt 0 && replay c.proof [⟨Γ,c.lhs,c.rhs⟩]

def check (c : Certificate) : Bool := c.under []

theorem valid {c : Certificate} {Γ} (h : c.under Γ) : Goal.Valid ⟨Γ,c.lhs,c.rhs⟩ ordinary := by
  simp only [under,Bool.and_eq_true] at h
  exact replay_sound h.2 _ (List.mem_singleton_self _)

theorem sound {c : Certificate} (h : c.check) (ρ : Model) : c.lhs.den ρ ⊑ c.rhs.den ρ :=
  valid (Γ := []) h ρ (by simp [Satisfies])

theorem consistent (rs : List Rule) : check ⟨T.truth,.bot,rs⟩ = false := by
  apply Bool.eq_false_iff.mpr
  intro h; exact sound h (fun _ => empty) .nil rfl

end Certificate
end ProofSTT.Foundation
