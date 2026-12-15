import ProofSTT.Foundation.Universe.Logic

/-! The same polarity check works with the new, invariant box. -/
namespace ProofSTT.Foundation.Universe
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Term (independent variance independent_ok)

universe u

def MonotoneAt (ρ : Env.{u}) (b : Term) :=
  ∀ {A B : Subset.{u}}, A ⊑ B → eval (push A ρ) b ⊑ eval (push B ρ) b

theorem increasing_iff (ρ : Env.{u}) (b : Term) :
    holds ρ (increasing b) ↔ MonotoneAt ρ b := by
  simp only [increasing,holds_type,holds_imp,holds_inc,eval_var,push,eval_up,eval_under]
  rfl

theorem eval_mu (ρ : Env.{u}) (b : Term) (v : Obj.{u}) :
    eval ρ (mu b) v ↔ ∀ X, eval (push X ρ) b ⊑ X → X v := by
  simp only [mu,eval_all,eval_guard,holds_inc,eval_var,push]

private def Rel (p : Bool) (A B : Subset.{u}) := if p then A ⊑ B else B ⊑ A

private structure Varies (ρ σ : Env.{u}) (n : Nat) : Prop where
  other : ∀ j, j ≠ n → ρ j = σ j
  here : ρ n ⊑ σ n

private theorem Varies.add {ρ σ : Env.{u}} {n} (v : Varies ρ σ n) (X : Subset.{u}) :
    Varies (push X ρ) (push X σ) (n+1) where
  other := by
    rintro (_|j) k
    · rfl
    · exact v.other j (fun e => k (congrArg Nat.succ e))
  here := v.here

theorem product_mono {A B C D : Subset.{u}} (h : A ⊑ C) (k : B ⊑ D) :
    product A B ⊑ product C D := by
  rintro _ ⟨_,_,rfl,a,b⟩
  exact at_node.mpr ⟨h _ a,k _ b⟩

theorem arrow_mono {A B C D : Subset.{u}} (h : C ⊑ A) (k : B ⊑ D) :
    arrow A B ⊑ arrow C D := by
  rintro _ ⟨x,p,rfl⟩
  exact ⟨x,ordinary.mono (fun _ => h _) (fun _ => k _) x p,rfl⟩

private theorem variance_sound {t : Term} {ρ σ : Env.{u}} {n : Nat} {p : Bool}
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
    have k (x : Obj.{u}) := r hr (e.add (one x))
    cases p <;> rintro v ⟨x,t,m⟩ <;> exact ⟨x,d x t,k x v m⟩
  | all b ih =>
    have k (A : Subset.{u}) := ih (n := n+1) (p := p) h (e.add A)
    cases p <;> exact fun x m A => k A x (m A)
  | box a ih =>
    have k : independent n a := h
    have u : eval ρ a = eval σ a :=
      Ty.ext (ih (independent_ok k true) e) (ih (independent_ok k false) e)
    rw [eval_box,eval_box,u]; cases p <;> exact Ty.refl _

theorem mono (ρ : Env.{u}) {b : Term} (h : b.positive) :
    MonotoneAt ρ b := by
  intro A B k
  apply variance_sound (t := b) (p := true) (n := 0) h
  exact ⟨by intro j u; cases j <;> first | contradiction | rfl,k⟩

noncomputable def operator (ρ : Env.{u}) (b : Term) (h : MonotoneAt ρ b) : Operator Obj where
  step X := eval (push X ρ) b
  mono := h

variable (ρ : Env.{u}) {b : Term}

theorem mu_eq (h : MonotoneAt ρ b) :
    eval ρ (mu b) = (operator ρ b h).mu := funext fun _ => propext (eval_mu ..)

theorem fixed_of_mono (h : MonotoneAt ρ b) :
    eval ρ (b.inst (mu b)) = eval ρ (mu b) := by
  rw [eval_inst,mu_eq ρ h]
  exact (operator ρ b h).fixed

theorem fixed (h : b.positive) :
    eval ρ (b.inst (mu b)) = eval ρ (mu b) := fixed_of_mono ρ (mono ρ h)

theorem mu_least {P : Subset.{u}} (k : eval (push P ρ) b ⊑ P) :
    eval ρ (mu b) ⊑ P := fun _ h => (eval_mu ..).mp h _ k

theorem induction {P : Subset.{u}} (h : MonotoneAt ρ b)
    (step : eval (push (eval ρ (mu b) ⋒ P) ρ) b ⊑ P) :
    eval ρ (mu b) ⊑ P := by
  rw [mu_eq ρ h] at step ⊢
  exact (operator ρ b h).induction step

end ProofSTT.Foundation.Universe
