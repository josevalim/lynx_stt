import ProofSTT.Foundation.Hierarchy.Higher.Order.Bound

/-! The numerical coding, including traces of the machine, stays
within second order, even when used inside a higher expression. -/
namespace ProofSTT.Foundation.Hierarchy.Higher

namespace Form
variable {Γ : List Kind} {p q : Form Γ .prop} {n : Nat}

theorem limited_neg (h : p.limited n) : p.neg.limited n := ⟨h,trivial⟩
theorem limited_disj (h : p.limited n) (k : q.limited n) : (p.disj q).limited n :=
  ⟨limited_neg h,k⟩
theorem limited_conj (h : p.limited n) (k : q.limited n) : (p.conj q).limited n :=
  limited_neg (p := .implies p q.neg) ⟨h,limited_neg k⟩
theorem limited_exists {a : Kind} {r : Form (a::Γ) .prop} (s : a.cost ≤ n) (h : r.limited n) :
    (existsAt a r).limited n := limited_neg (p := .every a r.neg) ⟨s,limited_neg h⟩

end Form

namespace Reverse
open Algebra.Arithmetic
variable {Γ : List Kind} {e : NatEnv Γ} {s : SetEnv Γ} {n : Nat}

theorem number_limit (h : ∀ i, (e i).limited n) (t : Num) : (number e t).limited n := by
  induction t <;> simp only [number,Form.limited, *] <;> trivial

theorem arith_limit (h : ∀ i, (e i).limited n) (k : ∀ i, (s i).limited n) (p : Formula) :
    (arith e s p).limited n := by
  induction p generalizing Γ with
  | falsum => trivial
  | eq x y => exact ⟨number_limit h x,number_limit h y⟩
  | mem x i => exact ⟨k i,number_limit h x⟩
  | imp p q l r => exact ⟨l h k,r h k⟩
  | allNum p ih =>
    rw [arith,Form.limited]
    refine ⟨Nat.zero_le _,ih ?_ (fun i => (Form.limited_up _).mpr (k i))⟩
    rintro (_|i)
    · exact Nat.zero_le _
    · exact (Form.limited_up _).mpr (h i)
  | allSet p ih =>
    rw [arith,Form.limited]
    refine ⟨Nat.zero_le _,ih (fun i => (Form.limited_up _).mpr (h i)) ?_⟩
    rintro (_|i)
    · exact Nat.zero_le _
    · exact (Form.limited_up _).mpr (k i)

theorem runtime_limit (h : ∀ i, (e i).limited n) (p : Formula) : (runtime e p).limited n :=
  arith_limit h (s := fun _ => .lam .num .absurd) (fun _ => ⟨Nat.zero_le _,trivial⟩) p

variable {x y z : Form Γ .num}

theorem pair_limit (h : x.limited n) (k : y.limited n) : (pairF x y).limited n :=
  number_limit (e := push x (fun _ => y)) (by rintro (_|i); exact h; exact k) _

theorem function_limit (h : x.limited n) : (callableF x).limited n :=
  runtime_limit (e := fun _ => x) (fun _ => h) _

theorem error_limit (h : x.limited n) (k : y.limited n) : (errorF x y).limited n :=
  runtime_limit (e := push x (fun _ => y)) (by rintro (_|i); exact h; exact k) _

theorem result_limit (h : x.limited n) (k : y.limited n) (r : z.limited n) :
    (resultF x y z).limited n :=
  runtime_limit (e := push x (push y (fun _ => z)))
    (by rintro (_|_|i); exact h; exact k; exact r) _

end Reverse
end ProofSTT.Foundation.Hierarchy.Higher
