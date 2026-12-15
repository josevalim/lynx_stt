import ProofSTT.Foundation.Hierarchy.Lifting
import ProofSTT.Foundation.Recursive

/-! Least fixed points in every domain. A singleton box preserves
equality only, so checking its operand in just one polarity is unsound. -/
namespace ProofSTT.Foundation.Hierarchy.Term
open Ty

def mu (i : Nat) (b : Term) :=
  all i (.join (.neg (select (inc i b (.var 0)) top)) (.var 0))

def increasing (i : Nat) (b : Term) :=
  everyType i (everyType i (imp (inc i (.var 1) (.var 0)) (inc i b.up b.under)))

def MonotoneAt (ρ : Assignment) (i : Nat) (b : Term) :=
  ∀ {A B : SetAt i}, A ⊑ B → eval (add A ρ) i b ⊑ eval (add B ρ) i b

theorem increasing_iff (ρ : Assignment) (i : Nat) (b : Term) :
    holds ρ (increasing i b) ↔ MonotoneAt ρ i b := by
  simp only [increasing,holds_everyType,holds_imp,holds_inc,eval_var,add_here,add_next,
    eval_up,eval_under]
  rfl

theorem eval_mu (ρ : Assignment) (i : Nat) (b : Term) (v : Domain i) :
    eval ρ i (mu i b) v ↔ ∀ X : SetAt i, eval (add X ρ) i b ⊑ X → X v := by
  simp [mu,eval_all,eval_join,eval_neg,eval_select,eval_top,and_true,holds_inc,eval_var,
    add_here,Classical.or_iff_not_imp_left]

/-- A single pass through the operand avoids exponential rechecking
of nested boxes in both polarities. -/
def independent (n : Nat) : Term → Bool
  | .var j => j != n
  | .neg t | .box t => independent n t
  | .arr a b | .join a b | .meet a b | .prod a b => independent n a && independent n b
  | .iUnion _ a b => independent n a && independent (n+1) b
  | .all _ b => independent (n+1) b
  | _ => true

def variance (n : Nat) (p : Bool) : Term → Bool
  | .var j => j != n || p
  | .neg t => variance n (!p) t
  | .arr a b => variance n (!p) a && variance n p b
  | .join a b | .meet a b | .prod a b => variance n p a && variance n p b
  | .iUnion _ a b => variance n p a && variance (n+1) p b
  | .all _ b => variance (n+1) p b
  | .box a => independent n a
  | _ => true

theorem independent_ok {t : Term} {n} (h : independent n t) (p : Bool) : variance n p t := by
  induction t generalizing n p <;> simp only [independent,variance,Bool.and_eq_true] at h ⊢
  case var => simp [h]
  all_goals first | assumption | rfl | (try constructor) <;> solve_by_elim [And.left,And.right]

def positive (b : Term) := variance 0 true b

def recursive? (i : Nat) (b : Term) := if b.positive then some (mu i b) else none

private def Rel {i} (p : Bool) (A B : SetAt i) := if p then A ⊑ B else B ⊑ A

private structure Varies (ρ σ : Assignment) (n : Nat) : Prop where
  other : ∀ j, j ≠ n → ρ j = σ j
  here : ∀ k, ρ n k ⊑ σ n k

private theorem Varies.add {ρ σ : Assignment} {n i} (v : Varies ρ σ n) (X : SetAt i) :
    Varies (Hierarchy.add X ρ) (Hierarchy.add X σ) (n+1) where
  other := by
    rintro (_|j) k
    · rfl
    · exact v.other j (fun e => k (congrArg Nat.succ e))
  here := v.here

private theorem variance_sound {t : Term} {ρ σ : Assignment} {n i : Nat} {p : Bool}
    (h : t.variance n p) (e : Varies ρ σ n) : Rel p (eval ρ i t) (eval σ i t) := by
  induction t generalizing n i p ρ σ with
  | bot | lit => cases p <;> cases i <;> exact Ty.refl _
  | var j =>
    by_cases v : j = n
    · subst j
      simp [variance] at h; subst p
      exact e.here i
    · rw [eval_var,eval_var,e.other j v]; cases p <;> exact Ty.refl _
  | neg a ih =>
    have u := ih (p := !p) (i := i) h e
    cases p <;> exact fun x k m => k (u x m)
  | join a b l r =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    have d := l (i := i) hl e
    have k := r (i := i) hr e
    cases p <;> exact fun x m => Or.imp (d x) (k x) m
  | meet a b l r =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    have d := l (i := i) hl e
    have k := r (i := i) hr e
    cases p <;> exact fun x m => ⟨d x m.1,k x m.2⟩
  | prod a b l r =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    have d := l (i := i) hl e
    have k := r (i := i) hr e
    cases p <;> rintro _ ⟨x,y,t,u,v⟩ <;> exact ⟨x,y,t,d x u,k y v⟩
  | arr a b l r =>
    cases i with
    | succ => cases p <;> exact Ty.refl _
    | zero =>
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
      have d := l (i := 0) hl e
      have k := r (i := 0) hr e
      cases p <;> exact ordinary.mono d k
  | iUnion j a b l r =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    have d := l (i := j) hl e
    have k (x : Domain j) := r (i := i) hr (e.add (one x))
    cases p <;> rintro v ⟨x,t,m⟩ <;> exact ⟨x,d x t,k x v m⟩
  | all j b ih =>
    have k (A : SetAt j) := ih (i := i) (n := n+1) (p := p) h (e.add A)
    cases p <;> exact fun x m A => k A x (m A)
  | box a ih =>
    cases i with
    | zero => cases p <;> exact Ty.refl _
    | succ i =>
      have k : independent n a := h
      have u : eval ρ i a = eval σ i a :=
        Ty.ext (ih (i := i) (independent_ok k true) e) (ih (i := i) (independent_ok k false) e)
      rw [eval_box,eval_box,u]; cases p <;> exact Ty.refl _

theorem mono (ρ : Assignment) (i : Nat) {b : Term} (h : b.positive) :
    MonotoneAt ρ i b := by
  intro A B k
  apply variance_sound (t := b) (p := true) (n := 0) h
  constructor
  · intro j u; cases j <;> first | contradiction | rfl
  · intro j
    by_cases u : i = j
    · subst j; simpa using k
    · simp [add,push,slot,u]; exact Ty.refl _

def operator (ρ : Assignment) (i : Nat) (b : Term) (h : MonotoneAt ρ i b) :
    Operator (Domain i) where
  step X := eval (add X ρ) i b
  mono := h

variable (ρ : Assignment) {i : Nat} {b : Term} {Γ : Scope}
theorem valid_mu (h : b.valid (i::Γ) i) : (mu i b).valid Γ i := by
  have t := valid_select (valid_inc h (valid_here Γ i)) (a := top) (i := i) rfl
  simp [mu,valid,t]

theorem mu_eq (h : MonotoneAt ρ i b) :
    eval ρ i (mu i b) = (operator ρ i b h).mu := funext fun _ => propext (eval_mu ..)

theorem fixed_of_mono (s : b.valid (i::Γ) i) (h : MonotoneAt ρ i b) :
    eval ρ i (b.inst (mu i b)) = eval ρ i (mu i b) := by
  rw [eval_inst _ s,mu_eq ρ h]
  exact (operator ρ i b h).fixed

theorem fixed (s : b.valid (i::Γ) i) (h : b.positive) :
    eval ρ i (b.inst (mu i b)) = eval ρ i (mu i b) := fixed_of_mono ρ s (mono ρ i h)

theorem least {P : SetAt i} (k : eval (add P ρ) i b ⊑ P) :
    eval ρ i (mu i b) ⊑ P := fun _ h => (eval_mu ..).mp h _ k

theorem induction {P : SetAt i} (h : MonotoneAt ρ i b)
    (step : eval (add (eval ρ i (mu i b) ⋒ P) ρ) i b ⊑ P) :
    eval ρ i (mu i b) ⊑ P := by
  rw [mu_eq ρ h] at step ⊢
  exact (operator ρ i b h).induction step

theorem base_variance (a : T) (n : Nat) (p : Bool) :
    (base a).variance n p = a.variance n p := by
  induction a generalizing n p <;> simp [base,variance,T.variance, *]

theorem base_mu (a : T) :
    eval ρ 0 (mu 0 (base a)) = a.mu.den (ground ρ) := by
  funext v
  apply propext
  rw [eval_mu,T.den_mu]
  simp only [base_eval,ground_add]

/-- Replacing the invariant rule for boxes by covariance would accept
this well-scoped equation. It tests whether its argument is empty. -/
def badBox := select (memberOf 0 .bot (.box (.var 0))) top
theorem bad_valid : badBox.valid [0] 0 := by decide
theorem bad_rejected : recursive? 0 badBox = none := by decide

theorem bad_iff (X : SetAt 0) (v : Val) :
    eval (add X ρ) 0 badBox v ↔ empty = X := by
  rw [badBox,eval_select,holds_member,eval_box,eval_bot,eval_var,add_here]
  exact (and_iff_left (eval_top _ 0 v)).trans (box_eq _ _)

theorem bad_no_solution (X : SetAt 0) : eval (add X ρ) 0 badBox ≠ X := by
  intro k
  have e : X Val.nil ↔ empty = X := (iff_of_eq (congrFun k Val.nil)).symm.trans (bad_iff ..)
  have m : empty = X := by
    apply Ty.ext (fun _ z => False.elim z)
    intro x h
    have q := (bad_iff ρ X x).mp (by rwa [k])
    exact (show empty x by rw [q]; exact h)
  exact (show empty Val.nil by rw [m]; exact e.mpr m)

end ProofSTT.Foundation.Hierarchy.Term
