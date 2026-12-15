import ProofSTT.Foundation.Syntax

/-! Binding equations and scoping for both kinds of quantifier. -/
namespace ProofSTT.Foundation.T

theorem rename_comp (a : T) (r s : Nat → Nat) :
    (a.rename r).rename s = a.rename (s ∘ r) := by
  have eq (r s : Nat → Nat) : liftRen s ∘ liftRen r = liftRen (s ∘ r) := by
    funext i; cases i <;> rfl
  induction a generalizing r s <;> simp [rename, *]

theorem bind_rename (a : T) (r : Nat → Nat) (s : Nat → T) :
    (a.rename r).bind s = a.bind (s ∘ r) := by
  have eq (r : Nat → Nat) (s : Nat → T) : liftSub s ∘ liftRen r = liftSub (s ∘ r) := by
    funext i; cases i <;> rfl
  induction a generalizing r s <;> simp [bind,rename, *]

theorem rename_bind (a : T) (s : Nat → T) (r : Nat → Nat) :
    (a.bind s).rename r = a.bind (fun i => (s i).rename r) := by
  have eq (s : Nat → T) (r : Nat → Nat) :
      (fun i => (liftSub s i).rename (liftRen r)) = liftSub (fun i => (s i).rename r) := by
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      change (s i).up.rename (liftRen r) = ((s i).rename r).up
      rw [up,rename_comp,rename_comp]; rfl
  induction a generalizing r s <;> simp [bind,rename, *]

@[simp] theorem bind_id (a : T) : a.bind T.var = a := by
  have eq : liftSub T.var = T.var := by funext i; cases i <;> rfl
  induction a <;> simp [bind, *]

theorem bind_up (a : T) (s : Nat → T) : a.up.bind (liftSub s) = (a.bind s).up := by
  rw [up,rename_bind,bind_rename]; rfl

theorem bind_comp (a : T) (r s : Nat → T) :
    (a.bind r).bind s = a.bind (fun i => (r i).bind s) := by
  have eq (r s : Nat → T) :
      (fun i => (liftSub r i).bind (liftSub s)) = liftSub (fun i => (r i).bind s) := by
    funext i; cases i with
    | zero => rfl
    | succ j => exact bind_up (r j) s
  induction a generalizing r s <;> simp [bind, *]

@[simp] theorem inst_up (a b : T) : a.up.inst b = a := by
  rw [up,inst,bind_rename]; exact bind_id a

@[simp] theorem inst_under (p t : T) :
    p.under.bind (liftSub (push t T.var)) = p := by
  rw [under,bind_rename]
  have e : liftSub (push t T.var) ∘ liftRen Nat.succ = T.var := by
    funext i; cases i <;> rfl
  rw [e,bind_id]

@[simp] theorem here (p : T) : p.under.inst (.var 0) = p := by
  rw [under,inst,bind_rename]
  have e : push (.var 0) T.var ∘ liftRen Nat.succ = T.var := by
    funext i; cases i <;> rfl
  rw [e,bind_id]

theorem inst_shift (p x : T) : p.under.inst x.up = (p.inst x).up := by
  rw [under,inst,inst,up,bind_rename,rename_bind]
  apply congrArg (fun t => p.bind t)
  funext i; cases i <;> rfl

variable {a b : T} {n m : Nat}

theorem scoped_rename (h : a.scopedAt n) {r : Nat → Nat} (e : ∀ i, i < n → r i < m) :
    (a.rename r).scopedAt m := by
  have k {r : Nat → Nat} {n m} (e : ∀ i, i < n → r i < m) :
      ∀ i, i < n+1 → liftRen r i < m+1 := by
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (e _ (Nat.lt_of_succ_lt_succ hi))
  induction a generalizing n m r <;>
    simp only [scopedAt,rename,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  case var => exact e _ h
  all_goals first | rfl | (try constructor) <;> solve_by_elim [And.left, And.right]

theorem scoped_up (h : a.scopedAt n) : a.up.scopedAt (n+1) :=
  scoped_rename h (fun _ => Nat.succ_lt_succ)

theorem scoped_bind (h : a.scopedAt n) {s : Nat → T} (e : ∀ i, i < n → (s i).scopedAt m) :
    (a.bind s).scopedAt m := by
  have k {s : Nat → T} {n m} (e : ∀ i, i < n → (s i).scopedAt m) :
      ∀ i, i < n+1 → (liftSub s i).scopedAt (m+1) := by
    intro i hi
    cases i with
    | zero => simp [liftSub,push,scopedAt]
    | succ i => exact scoped_up (e _ (Nat.lt_of_succ_lt_succ hi))
  induction a generalizing n m s <;>
    simp only [scopedAt,bind,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  case var => exact e _ h
  all_goals first | rfl | (try constructor) <;> solve_by_elim [And.left, And.right]

theorem scoped_inst (h : b.scopedAt (n+1)) (e : a.scopedAt n) : (b.inst a).scopedAt n := by
  apply scoped_bind h
  intro i hi
  cases i with
  | zero => exact e
  | succ i => simpa [push,scopedAt] using Nat.lt_of_succ_lt_succ hi

theorem weaken (h : a.scopedAt n) (k : n ≤ m) : a.scopedAt m := by
  induction a generalizing n m <;> simp only [scopedAt,Bool.and_eq_true,decide_eq_true_eq] at *
  case var => omega
  all_goals first | rfl | (try constructor) <;> solve_by_elim [And.left, And.right, Nat.succ_le_succ]

end ProofSTT.Foundation.T
