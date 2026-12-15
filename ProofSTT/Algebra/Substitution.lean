import ProofSTT.Algebra.Reduction

/-! Syntactic substitution equations used by proof generators. No semantic
conversion is needed when reindexing an open formula under a new binder. -/
namespace ProofSTT.Algebra.T

theorem rename_comp (a : T) (r s : Nat → Nat) :
    (a.rename r).rename s = a.rename (s ∘ r) := by
  induction a generalizing r s <;> simp [rename, *]
  rename_i a ih
  apply congrArg (fun t => a.rename t)
  funext i
  cases i <;> rfl

theorem bind_rename (a : T) (r : Nat → Nat) (s : Nat → T) :
    (a.rename r).bind s = a.bind (s ∘ r) := by
  induction a generalizing r s <;> simp [bind,rename, *]
  rename_i a ih
  apply congrArg (fun t => a.bind t)
  funext i
  cases i <;> rfl

theorem rename_bind (a : T) (s : Nat → T) (r : Nat → Nat) :
    (a.bind s).rename r = a.bind (fun i => (s i).rename r) := by
  induction a generalizing r s <;> simp [bind,rename, *]
  rename_i a ih
  apply congrArg (fun t => a.bind t)
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change (s i).up.rename (liftRen r) = ((s i).rename r).up
    rw [up,rename_comp,rename_comp]
    rfl

@[simp] theorem bind_id (a : T) : a.bind T.var = a := by
  have eq : liftSub T.var = T.var := by
    funext i
    cases i <;> rfl
  induction a <;> simp [bind, *]

theorem bind_up (a : T) (s : Nat → T) : a.up.bind (liftSub s) = (a.bind s).up := by
  rw [up,rename_bind,bind_rename]
  rfl

theorem bind_comp (a : T) (r s : Nat → T) :
    (a.bind r).bind s = a.bind (fun i => (r i).bind s) := by
  induction a generalizing r s <;> simp [bind, *]
  rename_i a ih
  apply congrArg (fun t => a.bind t)
  funext i
  cases i with
  | zero => rfl
  | succ i => exact bind_up (r i) s

@[simp] theorem inst_up (a b : T) : a.up.inst b = a := by
  rw [up,inst,bind_rename]
  exact bind_id a

/-- Shift the ambient context, retaining the distinguished variable 0. -/
def under (p : T) : T := p.rename (liftRen Nat.succ)

@[simp] theorem inst_under (p t : T) :
    p.under.bind (liftSub (push t T.var)) = p := by
  rw [under,bind_rename]
  have e : liftSub (push t T.var) ∘ liftRen Nat.succ = T.var := by
    funext i
    cases i <;> rfl
  rw [e,bind_id]

@[simp] theorem here (p : T) : p.under.inst (.var 0) = p := by
  rw [under,inst,bind_rename]
  have e : push (.var 0) T.var ∘ liftRen Nat.succ = T.var := by
    funext i
    cases i <;> rfl
  rw [e,bind_id]

theorem inst_shift (p x : T) : p.under.inst x.up = (p.inst x).up := by
  rw [under,inst,inst,up,bind_rename,rename_bind]
  apply congrArg (fun t => p.bind t)
  funext i
  cases i <;> rfl

theorem uniform_rename {a : T} (h : a.uniform) (r : Nat → Nat) : (a.rename r).uniform := by
  induction a generalizing r with
  | join _ _ i j | meet _ _ i j =>
    simp only [uniform,Bool.and_eq_true] at h
    simp [rename,uniform,i h.1,j h.2]
  | neg _ i => exact i h r
  | all _ i => exact i h _
  | arr x y => cases y <;> first | contradiction | rfl
  | _ => first | contradiction | rfl

theorem uniform_bind {a : T} (h : a.uniform) (s : Nat → T) : (a.bind s).uniform := by
  induction a generalizing s with
  | join _ _ i j | meet _ _ i j =>
    simp only [uniform,Bool.and_eq_true] at h
    simp [bind,uniform,i h.1,j h.2]
  | neg _ i => exact i h s
  | all _ i => exact i h _
  | arr x y => cases y <;> first | contradiction | rfl
  | _ => first | contradiction | rfl

end ProofSTT.Algebra.T
