import ProofSTT.Foundation.Hierarchy.Higher.Order.Membership
import ProofSTT.Foundation.Hierarchy.Rank.Numeric.Strict

/-!
For **each** n, rank n and full standard order n+2 arithmetic agree
on parameter-free subsets of ℕ, and their validity problems translate
both ways within the bound. The result concerns semantics. The quantified
sets below occur only in the statements of the comparison theorems.
-/
namespace ProofSTT.Foundation.Hierarchy.Higher.Order
open Term Reverse

def Defines (n : Nat) (P : Ty Nat) :=
  ∃ p : Unary, p.limited n ∧ ∀ m, test p m ↔ P m

theorem exact_at (n : Nat) (P : Ty Nat) : Rank.Numeric.Defines n P ↔ Defines n P := by
  constructor
  · rintro ⟨a,_,s,h⟩
    exact ⟨predicate a,predicate_limit s,fun m => (predicate_iff a m).trans (h m)⟩
  · rintro ⟨p,h,s⟩
    let d := comprehension_safe h
    exact ⟨comprehension p,d.valid,d.bounded,fun m => (comprehension_iff p m).trans (s m)⟩

theorem upper_at {n i : Nat} {a b : Term} (d : i ≤ n)
    (u : Within n [] i a) (v : Within n [] i b) :
    (query i a b).limited n ∧
      ((query i a b).value emptyEnv ↔ ∀ ρ, Ty.sub (eval ρ i a) (eval ρ i b)) :=
  ⟨query_limit d u.bounded v.bounded,upper u.valid v.valid⟩

theorem lower_at {n : Nat} {p : Form [] .prop} (d : p.limited n) :
    Within n [] 0 p.claim ∧ ((∀ ρ, Ty.sub (eval ρ 0 truth) (eval ρ 0 p.claim)) ↔ p.value emptyEnv) :=
  ⟨Form.claim_safe d,p.compact_inclusion⟩

theorem strict (n : Nat) :
    Defines (n+1) (Rank.Numeric.witness n) ∧ ¬Defines n (Rank.Numeric.witness n) :=
  ⟨(exact_at ..).mp (Rank.Numeric.strict n).1,fun h => (Rank.Numeric.strict n).2 ((exact_at ..).mpr h)⟩

theorem order_iff (n m : Nat) : (∀ P, Defines n P → Defines m P) ↔ n ≤ m := by
  simp only [← exact_at,Rank.Numeric.order_iff]

/-- At the bottom, the two full second-order presentations agree. -/
theorem zero_iff (P : Ty Nat) :
    Defines 0 P ↔ ∃ p : Algebra.Arithmetic.Formula, ∀ m, Truth.test p m ↔ P m := by
  rw [← exact_at]
  constructor
  · rintro ⟨t,s,b,h⟩
    obtain ⟨a,rfl⟩ := Truth.Numbers.ground_only s b
    refine ⟨Truth.Numbers.predicate a,fun m => ?_⟩
    specialize h m
    rw [base_eval] at h
    exact (Truth.Numbers.predicate_iff a m).trans h
  · intro h
    obtain ⟨t,s,p⟩ := (Truth.Numbers.exact_zero P).mpr h
    refine ⟨base t,base_valid s,base_bounded _ _,fun m => ?_⟩
    rw [base_eval]
    exact p m

end ProofSTT.Foundation.Hierarchy.Higher.Order
