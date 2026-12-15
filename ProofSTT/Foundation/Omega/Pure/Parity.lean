import ProofSTT.Foundation.Omega.Pure.Validity
import ProofSTT.Foundation.Omega.Local

/-!
A short six-constructor example. The set generated is precisely
the even-length lists of arbitrary leaves ending in a leaf. Its
trace on the canonical numerals is parity.
-/
namespace ProofSTT.Foundation.Omega.Pure.Small
open Term Ty Reduction

def interClosed (t : Small) :=
  Small.all (join (.test (.meet t (.neg (.var 0)))) (.var 0))

theorem eval_closed (t : Small) (ρ z) :
    eval ρ (interClosed t).expand z ↔ ∀ X, eval (push X ρ) t.expand ⊑ X → X z := by
  rw [interClosed,expand,eval_all]
  apply forall_congr'; intro X
  rw [eval_choice,Ty.join,eval_test,expand,expand,expand,expand,eval_var,push,
    eval_meet,eval_neg,eval_var,push]
  simp [Ty.meet,Ty.neg,Ty.sub,Classical.or_iff_not_imp_left]

theorem fixed {t : Small} (ρ) (h : MonotoneAt ρ t.expand) :
    eval ρ (interClosed t).expand = eval (push (eval ρ (interClosed t).expand) ρ) t.expand := by
  have e : eval ρ (interClosed t).expand = (operator ρ t.expand h).mu :=
    funext fun _ => propext (eval_closed ..)
  rw [e]
  exact (operator ρ t.expand h).fixed.symm

def step := join leaves (.prod leaves (.prod leaves (.var 0)))
def even := interClosed step

theorem positive : step.expand.positive := by decide +kernel
theorem valid_even : even.expand.valid 0 := by decide +kernel

theorem equation (ρ) : eval ρ even.expand = Atom ⋓
    product Atom (product Atom (eval ρ even.expand)) := by
  conv => lhs; unfold even
  rw [fixed ρ (mono ρ positive)]
  conv => rhs; unfold even
  generalize eval ρ (interClosed step).expand = X
  rw [step,eval_choice,eval_leaves,expand,eval_prod,eval_leaves,
    expand,eval_prod,eval_leaves,expand,eval_var,push]

theorem even_iff (ρ) : ∀ n, eval ρ even.expand (num n) ↔ n%2 = 0
  | 0 => by rw [equation]; exact iff_of_true (.inl trivial) rfl
  | 1 => by
    rw [equation]
    exact iff_of_false (fun h => h.elim id fun p => p.2) (by decide)
  | n+2 => by
    have e : eval ρ even.expand (num (n+2)) ↔ eval ρ even.expand (num n) := by
      conv => lhs; rw [equation]
      exact ⟨fun h => h.elim False.elim fun p => p.2.2,fun m => .inr ⟨trivial,trivial,m⟩⟩
    rw [e,even_iff ρ n]; omega

/-- Keeping every other operation of the full language while losing
the test still cannot express this example, even just on numerals. -/
theorem separates {t : Term} (s : t.valid 0) (p : LocalNumbers.Limit.localOnly t) :
    ¬∀ n, eval emptyEnv t (num n) ↔ eval emptyEnv even.expand (num n) := by
  intro h; apply LocalNumbers.parity
  exact (LocalNumbers.Limit.exact_limit _).mp ⟨t,s,p,fun n => (h n).trans (even_iff ..)⟩

end ProofSTT.Foundation.Omega.Pure.Small
