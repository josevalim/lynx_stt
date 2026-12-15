import ProofSTT.Foundation.Universe.Sorts.Proof.Steps

/-! Syntactic substitution equations for universe expressions.
Including box in the simultaneous substitution is essential. -/
namespace ProofSTT.Foundation.Omega.Term
theorem rename_comp (a : Term) (r s : Nat → Nat) :
    (a.rename r).rename s = a.rename (s ∘ r) := by
  have eq (r s : Nat → Nat) : T.liftRen s ∘ T.liftRen r = T.liftRen (s ∘ r) := by
    funext i; cases i <;> rfl
  induction a generalizing r s <;> simp [rename, *]

theorem bind_rename (a : Term) (r : Nat → Nat) (s : Nat → Term) :
    (a.rename r).bind s = a.bind (s ∘ r) := by
  have eq (r : Nat → Nat) (s : Nat → Term) : liftSub s ∘ T.liftRen r = liftSub (s ∘ r) := by
    funext i; cases i <;> rfl
  induction a generalizing r s <;> simp [bind,rename, *]

theorem rename_bind (a : Term) (s : Nat → Term) (r : Nat → Nat) :
    (a.bind s).rename r = a.bind (fun i => (s i).rename r) := by
  have eq (s : Nat → Term) (r : Nat → Nat) :
      (fun i => (liftSub s i).rename (T.liftRen r)) = liftSub (fun i => (s i).rename r) := by
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      change (s i).up.rename (T.liftRen r) = ((s i).rename r).up
      rw [up,rename_comp,rename_comp]; rfl
  induction a generalizing r s <;> simp [bind,rename, *]

@[simp] theorem bind_id (a : Term) : a.bind Term.var = a := by
  have eq : liftSub Term.var = Term.var := by funext i; cases i <;> rfl
  induction a <;> simp [bind, *]

theorem bind_up (a : Term) (s : Nat → Term) : a.up.bind (liftSub s) = (a.bind s).up := by
  rw [up,rename_bind,bind_rename]; rfl

theorem bind_comp (a : Term) (r s : Nat → Term) :
    (a.bind r).bind s = a.bind (fun i => (r i).bind s) := by
  have eq (r s : Nat → Term) :
      (fun i => (liftSub r i).bind (liftSub s)) = liftSub (fun i => (r i).bind s) := by
    funext i; cases i with
    | zero => rfl
    | succ j => exact bind_up (r j) s
  induction a generalizing r s <;> simp [bind, *]

@[simp] theorem inst_up (a b : Term) : a.up.inst b = a := by
  rw [up,inst,bind_rename]; exact bind_id a

@[simp] theorem inst_under (p t : Term) :
    p.under.bind (liftSub (push t Term.var)) = p := by
  rw [under,bind_rename]
  have e : liftSub (push t Term.var) ∘ T.liftRen Nat.succ = Term.var := by
    funext i; cases i <;> rfl
  rw [e,bind_id]

@[simp] theorem here (p : Term) : p.under.inst (.var 0) = p := by
  rw [under,inst,bind_rename]
  have e : push (.var 0) Term.var ∘ T.liftRen Nat.succ = Term.var := by
    funext i; cases i <;> rfl
  rw [e,bind_id]

theorem inst_shift (p x : Term) : p.under.inst x.up = (p.inst x).up := by
  rw [under,inst,inst,up,bind_rename,rename_bind]
  apply congrArg (fun t => p.bind t)
  funext i; cases i <;> rfl


theorem bind_eq {a : Term} {n} (h : a.valid n) {r s : Nat → Term}
    (e : ∀ i, i < n → r i = s i) : a.bind r = a.bind s := by
  have ext {n : Nat} {r s : Nat → Term} (e : ∀ i, i < n → r i = s i) :
      ∀ i, i < n+1 → liftSub r i = liftSub s i := by
    rintro (_|i) l
    · rfl
    · change (r i).up = (s i).up; rw [e i (Nat.lt_of_succ_lt_succ l)]
  induction a generalizing n r s <;>
    simp only [valid,bind,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  case var i => exact e i h
  case iUnion l u => rw [l h.1 e,u h.2 (ext e)]
  case all u => rw [u h (ext e)]
  all_goals first | rfl | (rename_i l u; rw [l h.1 e,u h.2 e]) | (rename_i u; rw [u h e])

theorem bind_closed {a : Term} (h : a.valid 0) (s : Nat → Term) : a.bind s = a :=
  (bind_eq h (s := Term.var) (fun _ k => (Nat.not_lt_zero _ k).elim)).trans (bind_id _)

theorem bind_single (a : Term) (s : Nat → Term) :
    (single a).bind s = single (a.bind s) := by
  change iUnion (a.bind s) (inc (a.up.bind (liftSub s)) (.var 0)) = _
  rw [bind_up]; rfl

theorem inst_typed (a b x : Term) : (typed a b).inst x = typed (a.inst x) (b.inst x) := by
  unfold inst typed; rw [bind,bind_single]; rfl

theorem inst_zero {a : Term} (h : a.valid 0) (s : Term) : a.inst s = a := bind_closed h _

theorem inst_inst (p x y : Term) :
    (p.inst x).inst y = (p.bind (liftSub (push y Term.var))).inst (x.inst y) := by
  unfold inst
  rw [bind_comp,bind_comp]
  apply congrArg (fun t => p.bind t)
  funext i; cases i with
  | zero => rfl
  | succ i => exact (inst_up ..).symm

end ProofSTT.Foundation.Omega.Term
