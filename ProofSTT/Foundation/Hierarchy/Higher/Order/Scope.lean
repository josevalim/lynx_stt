import ProofSTT.Foundation.Hierarchy.Higher.Order.Compile
import ProofSTT.Foundation.Hierarchy.Proof.Calculation

/-! Binding levels of the predicate-valued representations. All
operations are usable at rank zero, with no hidden successor binder. -/
namespace ProofSTT.Foundation.Hierarchy.Higher
open Term

structure Within (n : Nat) (Γ : Scope) (i : Nat) (t : Term) : Prop where
  valid : t.valid Γ i
  bounded : t.bounded n

namespace Within
variable {Γ : Scope} {n i j : Nat} {t a b : Term}

theorem here : Within n (i::Γ) i (.var 0) := ⟨valid_here ..,rfl⟩
theorem up (h : Within n Γ i t) : Within n (j::Γ) i t.up :=
  ⟨valid_up h.valid _,by rw [Term.up,Rank.bounded_rename]; exact h.bounded⟩
theorem yes : Within n Γ 0 truth := ⟨rfl,rfl⟩
theorem meet (h : Within n Γ i a) (k : Within n Γ i b) : Within n Γ i (.meet a b) :=
  ⟨valid_meet h.valid k.valid,Bool.and_eq_true_iff.mpr ⟨h.bounded,k.bounded⟩⟩
theorem join (h : Within n Γ i a) (k : Within n Γ i b) : Within n Γ i (.join a b) :=
  ⟨(meet h k).valid,(meet h k).bounded⟩
theorem prod (h : Within n Γ i a) (k : Within n Γ i b) : Within n Γ i (.prod a b) :=
  ⟨(meet h k).valid,(meet h k).bounded⟩
theorem neg (h : Within n Γ i a) : Within n Γ i (.neg a) := ⟨h.valid,h.bounded⟩
theorem box (h : Within n Γ i a) : Within n Γ (i+1) (.box a) := ⟨h.valid,h.bounded⟩

theorem union (d : i ≤ n) (h : Within n Γ i a) (k : Within n (i::Γ) j b) :
    Within n Γ j (.iUnion i a b) :=
  ⟨valid_union h.valid k.valid,by simp [Term.bounded,d,h.bounded,k.bounded]⟩
theorem all (d : i ≤ n) (h : Within n (i::Γ) j b) : Within n Γ j (.all i b) :=
  ⟨h.valid,by simp [Term.bounded,d,h.bounded]⟩
theorem inc (d : i ≤ n) (h : Within n Γ i a) (k : Within n Γ i b) :
    Within n Γ 0 (Term.inc i a b) := meet yes (neg (union d (meet h k.neg) yes))
theorem eqv (d : i ≤ n) (h : Within n Γ i a) (k : Within n Γ i b) :
    Within n Γ 0 (Term.eqv i a b) := meet (inc d h k) (inc d k h)
theorem typed (d : i ≤ n) (h : Within n Γ i a) (k : Within n Γ i b) :
    Within n Γ 0 (Term.typed i a b) := meet (union d h (inc d h.up here)) (inc d h k)
theorem imp (h : Within n Γ 0 a) (k : Within n Γ 0 b) :
    Within n Γ 0 (Term.imp a b) := join (meet yes h.neg) k
theorem select (h : Within n Γ 0 a) (k : Within n Γ i b) :
    Within n Γ i (Term.select a b) := union (Nat.zero_le _) (meet yes h) k.up
theorem fiber (d : i ≤ n) (h : Within n Γ i a) (k : Within n Γ i b) :
    Within n Γ i (Term.fiber i a b) :=
  union d ⟨rfl,rfl⟩ (select (inc d (prod k.up here) h.up) here)

theorem send (p : Promotion i j) (d : j ≤ n) (h : Within n Γ i a) :
    Within n Γ j (p.send a) := ⟨p.valid_send h.valid,Rank.bounded_send p d h.bounded⟩
theorem back (p : Promotion i j) (d : j ≤ n) (h : Within n Γ j a) :
    Within n Γ i (p.back a) := by
  induction p generalizing a with
  | id => exact h
  | step q ih =>
    exact ih (Nat.le_of_succ_le d) (neg (all (Nat.le_of_succ_le d)
      (neg (select (inc d here.box h.up) here))))
theorem read (h : Within n Γ 0 a) : Within n Γ 0 (Higher.read a) := inc (Nat.zero_le _) h yes
theorem decide (h : Within n Γ 0 a) : Within n Γ 0 (decideP a) :=
  join (select h yes) (select (meet yes h.neg) ⟨rfl,rfl⟩)

theorem arithmetic (p : Algebra.Program) (h : Within n Γ 0 a) (k : Within n Γ 0 b) :
    Within n Γ 0 (applyPrim p a b) :=
  fiber (Nat.zero_le _) ⟨valid_append (Γ := []) (Calculation.graph_closed p) _,base_bounded _ _⟩
    (prod h k)

end Within

namespace Kind
variable {n : Nat} {Γ : Scope} {a b : Kind} {x f t p : Term}

theorem sizes (h : (a.fn b).cost ≤ n) : a.cost ≤ n ∧ a.order ≤ n ∧ b.cost ≤ n := by
  rw [cost,Nat.max_le] at h
  exact ⟨(a.cost_le _).mpr (Nat.le_succ_of_le h.1),h⟩

theorem key_safe (h : Within n Γ a.cost x) : Within n Γ a.order (a.key x) := by
  cases a with
  | num | prop => exact h
  | fn => exact h.box

theorem invoke_safe (d : (a.fn b).cost ≤ n) (l : Within n Γ (a.fn b).cost f)
    (r : Within n Γ a.cost x) : Within n Γ b.cost (a.invoke b f x) :=
  .back _ d (.fiber d l (.send _ d (key_safe r)))

theorem abstract_safe (d : (a.fn b).cost ≤ n) (s : Within n (a.cost::Γ) 0 p)
    (l : Within n (a.cost::Γ) b.cost t) : Within n Γ (a.fn b).cost (a.abstractAt b p t) :=
  .neg (.all (sizes d).1 (.neg (.select s
    (.prod (.send _ d (key_safe .here)) (.send _ d l)))))

theorem allAt_safe (d : a.cost ≤ n) (s : Within n (a.cost::Γ) 0 p)
    (l : Within n (a.cost::Γ) 0 t) : Within n Γ 0 (a.allAt p t) :=
  .meet .yes (.all d (.imp s l))

theorem accepts_safe (d : a.cost ≤ n) (h : Within n Γ a.cost t) :
    Within n Γ 0 (a.accepts t) := by
  induction a generalizing Γ t with
  | num | prop => exact .typed (Nat.zero_le _) h ⟨rfl,rfl⟩
  | fn a b l r =>
    let s := sizes d
    let row := invoke_safe d h.up .here
    let cond := l (Γ := a.cost::Γ) s.1 .here
    exact .meet (.eqv d h (abstract_safe d cond row)) (allAt_safe s.1 cond (r s.2.2 row))

end Kind
end ProofSTT.Foundation.Hierarchy.Higher
