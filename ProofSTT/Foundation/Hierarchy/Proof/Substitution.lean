import ProofSTT.Foundation.Hierarchy.Proof.Order

/-! Syntactic substitution equations for mixed-rank proof construction. -/
namespace ProofSTT.Foundation.Hierarchy.Term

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

theorem up_single (i : Nat) (a : Term) : (single i a).up = single i a.up := by
  have e : a.up.under = a.up.up := by simp only [under,up,rename_comp]; rfl
  change iUnion i a.up (inc i a.up.under (.var 0)) = _
  rw [e]; rfl

theorem up_select (p a : Term) : (select p a).up = select p.up a.up := by
  have e : a.up.under = a.up.up := by simp only [under,up,rename_comp]; rfl
  change iUnion 0 (.meet truth p.up) a.up.under = _
  rw [e]; rfl

theorem inst_select (p a x : Term) : (select p a).inst x = select (p.inst x) (a.inst x) := by
  change iUnion 0 (.meet truth (p.inst x)) (a.up.bind (liftSub (push x Term.var))) = _
  rw [bind_up]; rfl

end ProofSTT.Foundation.Hierarchy.Term
