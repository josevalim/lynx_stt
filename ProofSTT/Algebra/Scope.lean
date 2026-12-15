import ProofSTT.Algebra.Arithmetic
import ProofSTT.Algebra.Universe

/-! Binding and compilation preserve the closed-fragment boundary checked
at the external interface. -/
namespace ProofSTT.Algebra

namespace T
variable {n m : Nat} {t a b : T}

theorem scoped_rename (w : t.scopedAt n) {r : Nat → Nat}
    (h : ∀ i, i < n → r i < m) : (t.rename r).scopedAt m := by
  induction t generalizing n m r <;> simp only [scopedAt,rename,Bool.and_eq_true,
    decide_eq_true_eq] at w ⊢
  case var => exact h _ w
  case all body ih =>
    apply ih w
    intro i p
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (h _ (Nat.lt_of_succ_lt_succ p))
  all_goals first | rfl | (try constructor) <;> solve_by_elim [And.left, And.right]

theorem scoped_up (w : t.scopedAt n) : t.up.scopedAt (n+1) :=
  scoped_rename w (fun _ => Nat.succ_lt_succ)

theorem scoped_bind (w : t.scopedAt n) {s : Nat → T}
    (h : ∀ i, i < n → (s i).scopedAt m) : (t.bind s).scopedAt m := by
  induction t generalizing n m s <;> simp only [scopedAt,bind,Bool.and_eq_true,
    decide_eq_true_eq] at w ⊢
  case var => exact h _ w
  case all body ih =>
    apply ih w
    intro i p
    cases i with
    | zero => simp [liftSub,push,scopedAt]
    | succ i => exact scoped_up (h _ (Nat.lt_of_succ_lt_succ p))
  all_goals first | rfl | (try constructor) <;> solve_by_elim [And.left, And.right]

theorem scoped_inst (w : b.scopedAt (n+1)) (h : a.scopedAt n) : (b.inst a).scopedAt n := by
  apply scoped_bind w
  intro i p
  cases i with
  | zero => exact h
  | succ i => simpa [push,scopedAt] using Nat.lt_of_succ_lt_succ p

theorem scoped_inc (u : a.scopedAt n) (v : b.scopedAt n) : (inc a b).scopedAt n := by
  simp [inc,scopedAt,u,v]

theorem scoped_eqv (u : a.scopedAt n) (v : b.scopedAt n) : (eqv a b).scopedAt n := by
  simp [eqv,scopedAt,scoped_inc u v,scoped_inc v u]

theorem scoped_every (u : a.scopedAt n) (v : b.scopedAt (n+1)) : (every a b).scopedAt n := by
  simp [every,bounded,single,imp,inc,scopedAt,v,up,rename]
  exact scoped_up u

theorem scoped_fiber (u : a.scopedAt n) (v : b.scopedAt n) : (fiber a b).scopedAt n := by
  have h : (inc (.prod b.up (.var 0)) a.up).scopedAt (n+1) := by
    apply scoped_inc _ (scoped_up u)
    simp [scopedAt,scoped_up v]
  simp [fiber,collect,someVal,top,ex,bounded,single,inc,scopedAt,up,rename] at h ⊢
  exact h

theorem scoped_mu (w : t.scopedAt (n+1)) : t.mu.scopedAt n := by
  simp [mu,imp,inc,scopedAt,w]

theorem scoped_nat (n : Nat) : T.nat.scopedAt n :=
  scoped_mu (by simp [natBody,scopedAt])

end T

namespace Arithmetic
open T

variable {n : Nat} {e s : Subst}
def Scoped (e : Subst) (n : Nat) : Prop := ∀ i, (e i).scopedAt n

theorem Scoped.lifted (h : Scoped e n) : Scoped (lift e) (n+1) :=
  fun i => scoped_up (h i)

theorem Scoped.bound (h : Scoped e n) : Scoped (extend e) (n+1) := by
  intro i
  cases i with
  | zero => simp [extend,push,scopedAt]
  | succ i => exact h.lifted i

set_option maxRecDepth 8192 in
theorem add_closed : Program.add.compile.scopedAt 0 := by decide +kernel

set_option maxRecDepth 8192 in
theorem mul_closed : Program.mul.compile.scopedAt 0 := by decide +kernel

theorem weaken {t : T} (h : t.scopedAt 0) (n : Nat) : t.scopedAt n := by
  suffices ∀ m n, m ≤ n → t.scopedAt m → t.scopedAt n from this _ _ (Nat.zero_le _) h
  clear h
  induction t <;> simp only [scopedAt,Bool.and_eq_true,decide_eq_true_eq]
  all_goals intros <;> first | rfl | (try constructor) <;> solve_by_elim [And.left, And.right,Nat.succ_le_succ,Nat.lt_of_lt_of_le]

theorem Num.scoped (x : Num) (h : Scoped e n) : (x.compile e).scopedAt n := by
  induction x with
  | zero => rfl
  | var i => exact h i
  | succ x i => simp [compile,T.succ,scopedAt,i]
  | add x y i j => exact scoped_fiber (weaken add_closed n) (by simp [scopedAt,i,j])
  | mul x y i j => exact scoped_fiber (weaken mul_closed n) (by simp [scopedAt,i,j])

theorem Formula.scoped (p : Formula) (h : Scoped e n) (k : Scoped s n) :
    (p.compile e s).scopedAt n := by
  induction p generalizing n e s with
  | falsum => rfl
  | eq x y => exact scoped_eqv (x.scoped h) (y.scoped h)
  | mem x i => exact scoped_inc (x.scoped h) (k i)
  | imp p q i j => simp [compile,T.imp,scopedAt,i h k,j h k]
  | allNum p i => exact scoped_every (scoped_nat n) (i h.bound k.lifted)
  | allSet p i => exact i h.lifted k.bound

theorem closed (p : Formula) : (translate p).scopedAt 0 :=
  p.scoped (fun _ => rfl) (fun _ => rfl)

end Arithmetic
end ProofSTT.Algebra

namespace ProofSTT.Algebra.Guarded
open T

theorem spec_scope {a z : T} {n m : Nat} {r : Ren} (ha : a.scopedAt n) (hz : z.scopedAt m)
    (h : ∀ i, i < n → r i < m) : (spec a r z).scopedAt m := by
  induction a generalizing n m z r with
  | bot | nil | atom | lam => rw [spec]; exact scoped_eqv hz rfl
  | var i =>
    simp [scopedAt] at ha
    rw [spec]
    exact scoped_eqv hz (by simp [scopedAt,h i ha])
  | neg a i =>
    have w := i (n := n) (m := m+1) (r := shift r) (z := .var 0) ha
      (by simp [scopedAt]) (fun _ q => Nat.succ_lt_succ (h _ q))
    simp [spec,named,ex,eqv,inc,scopedAt,w,scoped_up hz]
  | all b i =>
    have l (j : Nat) (k : j < n+1) : under r j < m+3 := by
      cases j with
      | zero => exact Nat.succ_lt_succ (Nat.zero_lt_succ _)
      | succ j =>
        have u := h j (Nat.lt_of_succ_lt_succ k)
        simp only [under,push,shift]
        omega
    have w := i (z := .var 0) ha (by simp [scopedAt]) l
    simp [spec,glbEq,bicond,imp,inc,scopedAt,w,scoped_up hz]
  | join a b i j | meet a b i j | prod a b i j | arr a b i j =>
    simp only [scopedAt,Bool.and_eq_true] at ha
    have u := i (m := m+1) (r := shift r) (z := .var 0) ha.1
      (by simp [scopedAt]) (fun _ q => Nat.succ_lt_succ (h _ q))
    have v := j (m := m+2) (r := shift (shift r)) (z := .var 0) ha.2
      (by simp [scopedAt]) (fun _ q => Nat.succ_lt_succ (Nat.succ_lt_succ (h _ q)))
    simp [spec,named,ex,eqv,inc,scopedAt,u,v,scoped_up (scoped_up hz)] <;>
      simp [contractEq,imp,top,eqv,inc,scopedAt,scoped_up (scoped_up hz)]

theorem checkAt_scope {a b : T} {n : Nat} (ha : a.scopedAt n) (hb : b.scopedAt n) :
    (checkAt a b).scopedAt n := by
  have u := spec_scope (m := n+1) (r := shift id) (z := .var 0) ha
    (by simp [scopedAt]) (fun _ q => Nat.succ_lt_succ q)
  have v := spec_scope (m := n+2) (r := shift (shift id)) (z := .var 0) hb
    (by simp [scopedAt]) (fun _ q => Nat.succ_lt_succ (Nat.succ_lt_succ q))
  simp [checkAt,named,ex,inc,scopedAt,u,v]

end ProofSTT.Algebra.Guarded
