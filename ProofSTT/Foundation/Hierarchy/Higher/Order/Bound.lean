import ProofSTT.Foundation.Hierarchy.Higher.Order.Scope
import ProofSTT.Foundation.Hierarchy.Higher.Comparison

/-!
Standard order n+2 arithmetic permits variables and intermediate
objects through type order n+1, counting numbers and truth as ground.
At n=0 this permits predicates and functions of number arguments.
-/
namespace ProofSTT.Foundation.Hierarchy.Higher
open Term

namespace Form

def limited {Γ a} (n : Nat) : Form Γ a → Prop
  | .var (a := b) _ => b.cost ≤ n
  | .num _ | .absurd => True
  | .succ x => x.limited n
  | .plus x y | .times x y | .implies x y | .equal x y | .app x y =>
    x.limited n ∧ y.limited n
  | .every b p => b.cost ≤ n ∧ p.limited n
  | .lam b (b := c) t => (b.fn c).cost ≤ n ∧ t.limited n

variable {Γ Δ : List Kind} {a b : Kind} {n : Nat} {t : Form Γ a}

theorem cost_limit (h : t.limited n) : a.cost ≤ n := by
  induction t with
  | var => exact h
  | lam => exact h.1
  | app _ _ l _ => exact (Kind.sizes (l h.1)).2.2
  | _ => exact Nat.zero_le _

theorem order_limit (h : t.limited n) : a.order ≤ n+1 := (a.cost_le _).mp (cost_limit h)

theorem limited_rename (r : Ren Γ Δ) (t : Form Γ a) :
    (t.rename r).limited n ↔ t.limited n := by
  induction t generalizing Δ <;> simp only [rename,limited, *]

theorem limited_up (t : Form Γ a) : (t.up (b := b)).limited n ↔ t.limited n :=
  limited_rename ..

theorem limited_mono {m} (e : n ≤ m) (h : t.limited n) : t.limited m := by
  induction t <;> simp only [limited] at h ⊢
  all_goals first | trivial | exact Nat.le_trans h e |
    (rename_i l r; exact ⟨l h.1,r h.2⟩) |
    (rename_i l; exact ⟨Nat.le_trans h.1 e,l h.2⟩) | solve_by_elim

theorem compact_safe (h : t.limited n) : Within n (codeScope Γ) a.cost t.compact := by
  induction t with
  | var x =>
    refine ⟨?_,rfl⟩
    change (Term.var x.pos).valid (codeScope _) _ = true
    clear h
    induction x with
    | here => exact valid_here ..
    | next _ ih => exact ih
  | num | absurd => exact ⟨rfl,rfl⟩
  | succ x k => exact .prod .yes (k h)
  | plus x y l r => exact .arithmetic .add (l h.1) (r h.2)
  | times x y l r => exact .arithmetic .mul (l h.1) (r h.2)
  | implies x y l r => exact .decide (.imp (l h.1).read (r h.2).read)
  | equal x y l r => exact .decide (.eqv (cost_limit h.1) (l h.1) (r h.2))
  | every a p k =>
    exact .decide (Kind.allAt_safe h.1 (Kind.accepts_safe h.1 .here) (k h.2).read)
  | lam a t k =>
    exact Kind.abstract_safe h.1 (Kind.accepts_safe (Kind.sizes h.1).1 .here) (k h.2)
  | app f x l r => exact Kind.invoke_safe (cost_limit h.1) (l h.1) (r h.2)

theorem claim_safe {p : Form Γ .prop} (h : p.limited n) : Within n (codeScope Γ) 0 p.claim :=
  (compact_safe h).read

end Form

namespace Reverse
variable {p : Unary} {n : Nat}

def comprehension (p : Unary) := refineBy 0 numbers p.claim

theorem comprehension_safe (h : p.limited n) : Within n [] 0 (comprehension p) :=
  .union (Nat.zero_le _) ⟨rfl,rfl⟩ (.select (Form.claim_safe h) .here)

theorem comprehension_iff (p : Unary) (m : Nat) :
    eval zero 0 (comprehension p) (Algebra.T.encode m) ↔ test p m := by
  rw [comprehension,eval_refine,and_iff_right (show eval zero 0 numbers (Algebra.T.encode m) from nats.mem zero m)]
  exact p.claim_iff (MatchesSets.extend (a := .num) (ν := emptyEnv) (ρ := zero)
    (MatchesSets.empty zero) m)

end Reverse
end ProofSTT.Foundation.Hierarchy.Higher
