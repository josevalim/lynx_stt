import ProofSTT.Foundation.Omega.Logic
import ProofSTT.Foundation.Recursive

/-! The limit uses the same derived least fixed points. Boxing remains
invariant, and indexed union and quantification range over all objects
and all their subsets, including mixed pairs. -/
namespace ProofSTT.Foundation.Omega.Term
open Ty

def mu (b : Term) := all (guard (inc b (.var 0)) (.var 0))
def increasing (b : Term) :=
  everyType (everyType (imp (inc (.var 1) (.var 0)) (inc b.up b.under)))
def MonotoneAt (ρ : Env) (b : Term) :=
  ∀ {A B : Subset}, A ⊑ B → eval (push A ρ) b ⊑ eval (push B ρ) b

theorem increasing_iff (ρ : Env) (b : Term) :
    holds ρ (increasing b) ↔ MonotoneAt ρ b := by
  simp only [increasing,holds_type,holds_imp,holds_inc,eval_var,push,eval_up,eval_under]
  rfl

theorem eval_mu (ρ : Env) (b : Term) (v : Obj) :
    eval ρ (mu b) v ↔ ∀ X, eval (push X ρ) b ⊑ X → X v := by
  simp only [mu,eval_all,eval_guard,holds_inc,eval_var,push]

/-- A single pass through the operand avoids exponential rechecking
of nested boxes in both polarities. -/
def independent (n : Nat) : Term → Bool
  | .var j => j != n
  | .neg t | .box t => independent n t
  | .arr a b | .join a b | .meet a b | .prod a b => independent n a && independent n b
  | .iUnion a b => independent n a && independent (n+1) b
  | .all b => independent (n+1) b
  | _ => true

def variance (n : Nat) (p : Bool) : Term → Bool
  | .var j => j != n || p
  | .neg t => variance n (!p) t
  | .arr a b => variance n (!p) a && variance n p b
  | .join a b | .meet a b | .prod a b => variance n p a && variance n p b
  | .iUnion a b => variance n p a && variance (n+1) p b
  | .all b => variance (n+1) p b
  | .box a => independent n a
  | _ => true

theorem independent_ok {t : Term} {n} (h : independent n t) (p : Bool) : variance n p t := by
  induction t generalizing n p <;> simp only [independent,variance,Bool.and_eq_true] at h ⊢
  case var => simp [h]
  all_goals first | assumption | rfl | (try constructor) <;> solve_by_elim [And.left,And.right]

def positive (b : Term) := variance 0 true b

def recursive? (b : Term) := if b.positive then some (mu b) else none

private def Rel (p : Bool) (A B : Subset) := if p then A ⊑ B else B ⊑ A

private structure Varies (ρ σ : Env) (n : Nat) : Prop where
  other : ∀ j, j ≠ n → ρ j = σ j
  here : ρ n ⊑ σ n

private theorem Varies.add {ρ σ : Env} {n} (v : Varies ρ σ n) (X : Subset) :
    Varies (push X ρ) (push X σ) (n+1) where
  other := by
    rintro (_|j) k
    · rfl
    · exact v.other j (fun e => k (congrArg Nat.succ e))
  here := v.here

theorem product_mono {A B C D : Subset} (h : A ⊑ C) (k : B ⊑ D) :
    product A B ⊑ product C D := by
  rintro (_|_|⟨x,y⟩) p <;> try contradiction
  exact ⟨h x p.1,k y p.2⟩

theorem arrow_mono {A B C D : Subset} (h : C ⊑ A) (k : B ⊑ D) :
    arrow A B ⊑ arrow C D := by
  rintro _ ⟨x,p,rfl⟩
  exact ⟨x,ordinary.mono (fun _ => h _) (fun _ => k _) x p,rfl⟩

private theorem variance_sound {t : Term} {ρ σ : Env} {n : Nat} {p : Bool}
    (h : t.variance n p) (e : Varies ρ σ n) : Rel p (eval ρ t) (eval σ t) := by
  induction t generalizing n p ρ σ with
  | bot | lit => cases p <;> exact Ty.refl _
  | var j =>
    by_cases v : j = n
    · subst j
      simp [variance] at h; subst p
      exact e.here
    · rw [eval_var,eval_var,e.other j v]; cases p <;> exact Ty.refl _
  | neg a ih =>
    have u := ih (p := !p) h e
    cases p <;> exact fun x k m => k (u x m)
  | join a b l r | meet a b l r | prod a b l r | arr a b l r =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    have d := l hl e
    have k := r hr e
    cases p <;> first | exact fun x m => Or.imp (d x) (k x) m |
      exact fun x m => ⟨d x m.1,k x m.2⟩ | exact product_mono d k | exact arrow_mono d k
  | iUnion a b l r =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    have d := l hl e
    have k (x : Obj) := r hr (e.add (one x))
    cases p <;> rintro v ⟨x,t,m⟩ <;> exact ⟨x,d x t,k x v m⟩
  | all b ih =>
    have k (A : Subset) := ih (n := n+1) (p := p) h (e.add A)
    cases p <;> exact fun x m A => k A x (m A)
  | box a ih =>
    have k : independent n a := h
    have u : eval ρ a = eval σ a :=
      Ty.ext (ih (independent_ok k true) e) (ih (independent_ok k false) e)
    rw [eval_box,eval_box,u]; cases p <;> exact Ty.refl _

theorem mono (ρ : Env) {b : Term} (h : b.positive) :
    MonotoneAt ρ b := by
  intro A B k
  apply variance_sound (t := b) (p := true) (n := 0) h
  exact ⟨by intro j u; cases j <;> first | contradiction | rfl,k⟩

def operator (ρ : Env) (b : Term) (h : MonotoneAt ρ b) : Operator Obj where
  step X := eval (push X ρ) b
  mono := h

variable (ρ : Env) {b : Term}
theorem valid_mu {n} (s : b.valid (n+1)) : (mu b).valid n := by
  simp [mu,guard,select,inc,notP,squash,truth,diff,top,valid,s]

theorem mu_eq (h : MonotoneAt ρ b) :
    eval ρ (mu b) = (operator ρ b h).mu := funext fun _ => propext (eval_mu ..)

theorem fixed_of_mono (h : MonotoneAt ρ b) :
    eval ρ (b.inst (mu b)) = eval ρ (mu b) := by
  rw [eval_inst,mu_eq ρ h]
  exact (operator ρ b h).fixed

theorem fixed (h : b.positive) :
    eval ρ (b.inst (mu b)) = eval ρ (mu b) := fixed_of_mono ρ (mono ρ h)

theorem least {P : Subset} (k : eval (push P ρ) b ⊑ P) :
    eval ρ (mu b) ⊑ P := fun _ h => (eval_mu ..).mp h _ k

theorem induction {P : Subset} (h : MonotoneAt ρ b)
    (step : eval (push (eval ρ (mu b) ⋒ P) ρ) b ⊑ P) :
    eval ρ (mu b) ⊑ P := by
  rw [mu_eq ρ h] at step ⊢
  exact (operator ρ b h).induction step

end ProofSTT.Foundation.Omega.Term
