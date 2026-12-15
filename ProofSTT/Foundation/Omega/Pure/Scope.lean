import ProofSTT.Foundation.Omega.Pure.Formula

/-! Syntactic guarantees on the arithmetic translation. -/
namespace ProofSTT.Foundation.Omega.Pure
open Term Ty
open Algebra.Arithmetic (Num Formula)

def data : Term → Bool
  | .bot | .lit .nil | .var _ => true
  | .neg t | .all t => data t
  | .join a b | .meet a b | .prod a b | .iUnion a b => data a && data b
  | _ => false

def ClosedAt (n : Nat) (t : Term) := t.valid n ∧ data t

theorem data_rename (t : Term) (r) : data (t.rename r) = data t := by
  induction t generalizing r <;> simp [data,Term.rename, *]

@[simp] theorem data_up (t : Term) : data t.up = data t := data_rename ..

namespace ClosedAt
variable {n : Nat} {t a b : Term} (k : ClosedAt n t)

theorem up (h : ClosedAt n t) : ClosedAt (n+1) t.up := ⟨valid_up h.1,by simpa using h.2⟩
theorem extend (k : ClosedAt n t) {m} (s : n ≤ m) : ClosedAt m t := ⟨weaken k.1 s,k.2⟩
theorem var {i} (m : i < n) : ClosedAt n (.var i) := ⟨decide_eq_true m,rfl⟩
theorem zero : ClosedAt n truth := ⟨rfl,rfl⟩
theorem empty : ClosedAt n .bot := ⟨rfl,rfl⟩
theorem both (l : ClosedAt n a) (r : ClosedAt n b) : ClosedAt n (.meet a b) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨l.1,r.1⟩,Bool.and_eq_true_iff.mpr ⟨l.2,r.2⟩⟩
theorem union (l : ClosedAt n a) (r : ClosedAt n b) : ClosedAt n (.join a b) := l.both r
theorem product (l : ClosedAt n a) (r : ClosedAt n b) : ClosedAt n (.prod a b) := l.both r
theorem bind (l : ClosedAt n a) (r : ClosedAt (n+1) b) : ClosedAt n (.iUnion a b) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨l.1,r.1⟩,Bool.and_eq_true_iff.mpr ⟨l.2,r.2⟩⟩
theorem negation (h : ClosedAt n t) : ClosedAt n (.neg t) := h
theorem quant (h : ClosedAt (n+1) t) : ClosedAt n (.all t) := h
theorem incidence (l : ClosedAt n a) (r : ClosedAt n b) : ClosedAt n (inc a b) :=
  zero.both (((l.both r.negation).bind zero).negation)
theorem equiv (l : ClosedAt n a) (r : ClosedAt n b) : ClosedAt n (eqv a b) :=
  (l.incidence r).both (r.incidence l)
theorem refine (l : ClosedAt n a) (r : ClosedAt (n+1) b) : ClosedAt n (refineBy a b) :=
  l.bind ((zero.both r).bind ((var (Nat.zero_lt_succ n)).up))
theorem row (l : ClosedAt n a) (r : ClosedAt n b) : ClosedAt n (fiber a b) :=
  empty.negation.refine ((r.up.product (var (Nat.zero_lt_succ n))).incidence l.up)
theorem lfp (h : ClosedAt (n+1) t) : ClosedAt n (mu t) := by
  have v := var (Nat.zero_lt_succ n)
  exact quant ((((zero.both (h.incidence v)).bind empty.negation.up).negation).union v)
theorem nums : ClosedAt n Reduction.numerals := lfp (zero.union (zero.product (var (Nat.zero_lt_succ n))))

theorem subst {m s} (h : ClosedAt n t) (u : ∀ i, ClosedAt m (s i)) :
    ClosedAt m (t.bind s) := by
  have lift {m s} (u : ∀ i, ClosedAt m (s i)) (i) : ClosedAt (m+1) (liftSub s i) := by
    cases i
    · exact var (Nat.zero_lt_succ _)
    · exact (u _).up
  refine ⟨valid_bind h.1 (fun i _ => (u i).1),?_⟩
  have p := h.2
  clear h
  induction t generalizing m s <;> simp only [data,Term.bind,Bool.and_eq_true] at p ⊢
  case iUnion _ _ l r => exact ⟨l u p.1,r (lift u) p.2⟩
  case all _ ih => exact ih (lift u) p
  all_goals first | rfl | contradiction | assumption | exact (u _).2 |
    (rename_i l r; exact ⟨l u p.1,r u p.2⟩) | (rename_i ih; exact ih u p)

theorem arithmetic {e} (x : Num) (h : ∀ i, ClosedAt n (e i)) : ClosedAt n (numberTerm e x) := by
  have a : ClosedAt n sum :=
    (show ClosedAt 0 sum from ⟨by decide +kernel,by decide +kernel⟩).extend (Nat.zero_le _)
  have b : ClosedAt n times :=
    (show ClosedAt 0 times from ⟨by decide +kernel,by decide +kernel⟩).extend (Nat.zero_le _)
  induction x with
  | var i => exact h _
  | zero => exact zero
  | succ x k => exact zero.product k
  | add x y l r => exact a.row (l.product r)
  | mul x y l r => exact b.row (l.product r)

theorem formula {e s} (p : Formula) (h : ∀ i, ClosedAt n (e i)) (k : ∀ i, ClosedAt n (s i)) :
    ClosedAt n (compile e s p) := by
  have lift {n t} (k : ∀ i, ClosedAt n (t i)) (i) : ClosedAt (n+1) (liftSub t i) := by
    cases i
    · exact var (Nat.zero_lt_succ _)
    · exact (k _).up
  induction p generalizing n e s with
  | falsum => exact empty
  | eq x y => exact (arithmetic x h).equiv (arithmetic y h)
  | mem x i => exact (arithmetic x h).incidence (k i)
  | imp p q l r => exact (zero.both (l h k).negation).union (r h k)
  | allNum p ih => exact zero.both (nums.bind (ih (lift h) (fun i => (k i).up)).negation).negation
  | allSet p ih => exact zero.both (ih (fun i => (h i).up) (lift k)).quant

end ClosedAt
end ProofSTT.Foundation.Omega.Pure
