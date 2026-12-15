import ProofSTT.Foundation.ProbeProof
import ProofSTT.Foundation.Transfer

/-!
Applying the constant-body conversion to a decoded certificate. Imports
stay intact. Success implies acceptance of the output under the very
same kernel and syntactic restriction of both translated endpoints.
-/
namespace ProofSTT.Foundation

theorem replay_prefix {rs : List Rule} {gs : List Goal} (h : replay rs gs)
    (tail : List Rule) (rest : List Goal) :
    replay (rs ++ tail) (gs ++ rest) = replay tail rest := by
  induction rs generalizing gs with
  | nil => simp [replay] at h; simp [h]
  | cons r rs ih =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      simp only [replay] at h
      split at h <;> try contradiction
      rename_i ps p
      simp only [List.cons_append,replay,p]
      exact (List.append_assoc ps gs rest) ▸ ih h

def Certificate.derivation {c : Certificate} {Γ : Context} (h : c.under Γ) :
    D Γ c.lhs c.rhs :=
  ⟨c.proof,replay_prefix (gs := [⟨Γ,c.lhs,c.rhs⟩]) (Bool.and_eq_true_iff.mp h).2⟩

namespace Boundary

def reduce (b : Bundle) : Option Bundle :=
  if h : b.check then
    let d := lower (Certificate.derivation (c := b.main) (Γ := Bundle.context b.prior)
      (Bool.and_eq_true_iff.mp h).2)
    some ⟨b.prior,⟨compile test b.main.lhs,compile test b.main.rhs,d.code⟩⟩
  else none

theorem reduce_iff (b : Bundle) : (reduce b).isSome ↔ b.check := by
  unfold reduce; split <;> simp_all

theorem reduce_checked {b t : Bundle} (h : reduce b = some t) :
    t.check ∧ fragment true t.main.lhs ∧ fragment true t.main.rhs ∧
      ∀ ρ, t.main.lhs.den ρ = b.main.lhs.den ρ ∧ t.main.rhs.den ρ = b.main.rhs.den ρ := by
  unfold reduce at h
  split at h <;> try contradiction
  rename_i ok
  have v := Bool.and_eq_true_iff.mp ok
  have s := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp v.2).1
  let d := lower (Certificate.derivation (c := b.main) (Γ := Bundle.context b.prior) v.2)
  cases h
  refine ⟨Bool.and_eq_true_iff.mpr ⟨v.1,?_⟩,fragment_compile rfl _,fragment_compile rfl _,
    fun ρ => ⟨eval_compile (detects_test _) ρ _,eval_compile (detects_test _) ρ _⟩⟩
  have u := d.proves [] []
  rw [List.append_nil] at u
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨scoped_compile rfl s.1,scoped_compile rfl s.2⟩,u⟩

end Boundary
end ProofSTT.Foundation
