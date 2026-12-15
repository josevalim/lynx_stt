import ProofSTT.Foundation.Hierarchy.Rank.Code
import ProofSTT.Foundation.Hierarchy.Higher.Comparison

/-!
A concrete subset of the naturals in Lean which escapes the union of
all finite ranks, and hence also escapes finite-type arithmetic. This
is a statement about definitions without external parameters. It uses
the interpretation of all ranks in Lean in the definition itself.
-/
namespace ProofSTT.Foundation.Hierarchy.Rank
open Term Ty

def missing (n : Nat) := ¬∃ t : Term, number t = n ∧ t.valid [] 0 ∧
  eval zero 0 t (Algebra.T.encode n)

theorem at_number (t : Term) (h : t.valid [] 0) :
    missing (number t) ↔ ¬eval zero 0 t (Algebra.T.encode (number t)) := by
  apply not_congr
  constructor
  · rintro ⟨s,e,_,m⟩
    rwa [number_inj e] at m
  · exact fun m => ⟨t,rfl,h,m⟩

theorem beyond_ranks (ρ : Assignment) (t : Term) (h : t.valid [] 0) :
    ¬∀ n, eval ρ 0 t (Algebra.T.encode n) ↔ missing n := by
  intro c
  have b := (c (number t)).trans (at_number t h)
  rw [Term.closed h ρ zero] at b
  exact (fun n => n (b.mpr n)) (fun k => b.mp k k)

theorem beyond_finite_types (p : Higher.Reverse.Unary) :
    ¬∀ n, Higher.Reverse.test p n ↔ missing n := by
  intro h
  obtain ⟨t,q,r⟩ := (Higher.Reverse.exact_finite_types missing).mpr ⟨p,h⟩
  exact beyond_ranks zero t q r

/-- Even a universal diagonal test on runtime quotes would be enough
for a contradiction. This version does not use arithmetic coding. -/
theorem no_self (d : Term) (h : d.valid [] 0) :
    ¬∀ t : Term, t.valid [] 0 → (eval zero 0 d (code t) ↔ eval zero 0 t (code t)) := by
  intro c
  have b := c (.neg d) (show (Term.neg d).valid [] 0 from h)
  rw [eval_neg] at b
  exact (fun n => n (b.mpr n)) (fun k => b.mp k k)

end ProofSTT.Foundation.Hierarchy.Rank
