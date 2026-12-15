import ProofSTT.Foundation.Omega.Syntax

/-! Simultaneous capture-avoiding substitution under both binders. -/
namespace ProofSTT.Foundation.Omega.Term

def liftSub (s : Nat → Term) := push (.var 0) (fun i => (s i).up)

def bind (s : Nat → Term) : Term → Term
  | .var n => s n
  | .join a b => .join (bind s a) (bind s b)
  | .meet a b => .meet (bind s a) (bind s b)
  | .neg a => .neg (bind s a)
  | .prod a b => .prod (bind s a) (bind s b)
  | .arr a b => .arr (bind s a) (bind s b)
  | .all b => .all (bind (liftSub s) b)
  | .iUnion a b => .iUnion (bind s a) (bind (liftSub s) b)
  | .box a => .box (bind s a)
  | t => t

theorem eval_bind (ρ : Env) (s) (t : Term) :
    eval ρ (t.bind s) = eval (fun i => eval ρ (s i)) t := by
  have shift (x : Subset) (ρ : Env) (s : Nat → Term) :
      (fun i => eval (push x ρ) (liftSub s i)) = push x (fun i => eval ρ (s i)) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact eval_up ρ x (s i)
  induction t generalizing s ρ <;> simp only [bind,eval, *]

def inst (body arg : Term) := body.bind (push arg Term.var)

theorem eval_inst (ρ : Env) (body arg : Term) :
    eval ρ (body.inst arg) = eval (push (eval ρ arg) ρ) body := by
  rw [inst,eval_bind]
  congr 1; funext i; cases i <;> rfl

theorem valid_bind {n m} {t : Term} (h : t.valid n) {s}
    (e : ∀ i, i < n → (s i : Term).valid m) : (t.bind s).valid m := by
  have ext {s : Nat → Term} {n m} (e : ∀ i, i < n → (s i).valid m) :
      ∀ i, i < n+1 → (liftSub s i).valid (m+1) := by
    rintro (_|i) l
    · exact decide_eq_true (Nat.zero_lt_succ _)
    · exact valid_up (e i (Nat.lt_of_succ_lt_succ l))
  induction t generalizing n m s <;>
    simp only [valid,bind,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  case iUnion l r => exact ⟨l h.1 e,r h.2 (ext e)⟩
  case all k => exact k h (ext e)
  all_goals first | rfl | exact e _ h | (rename_i l r; exact ⟨l h.1 e,r h.2 e⟩) |
    (rename_i k; exact k h e)

theorem valid_inst {n} {b x : Term} (h : b.valid (n+1)) (k : x.valid n) :
    (b.inst x).valid n := by
  apply valid_bind h
  rintro (_|i) l
  · exact k
  · exact decide_eq_true (Nat.lt_of_succ_lt_succ l)

end ProofSTT.Foundation.Omega.Term
