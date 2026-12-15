import ProofSTT.Foundation.Universe.Program.Specification

/-!
A mathematical two-valued function on callables with no realizing
closure. Comparison with a singleton is a classical operation here.
Its denotation makes no choice based on a fuel limit.
-/
namespace ProofSTT.Foundation.Universe.Program
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega (typed)
universe u

variable {ρ : Env.{u}} {a t : Term}

theorem diagonal (cover : eval ρ funs ⊑ eval ρ a)
    (differs : ∀ v, eval ρ funs v →
      eval (push (one v) ρ) (output (.var 0) (.var 0)) ≠ family ρ t v) :
    holds ρ (notP (executable a (lam a t))) := by
  rw [holds_not,executable,holds_some]
  rintro ⟨v,h,k⟩
  have p := cover v h
  have d := differs v h
  rw [eval_funs] at h
  obtain ⟨F,_,rfl⟩ := h
  let σ := push (one (runtime F)) ρ
  have e : eval σ (.var 0) = one (runtime F) := rfl
  rw [holds_eqv,eval_up,table_point e,lam,eval_box] at k
  have j := box_ext (small_rows e a.up).witness
    ((congrFun k _).mp (show one (small_rows e a.up).code _ from rfl))
  apply d
  funext z; apply propext
  have r := iff_of_eq (congrFun j (node (runtime F) z))
  rw [eval_sum,eval_sum,sums_at,sums_at,eval_up,at_row e] at r
  rw [eval_output e (x := .var 0) (v := runtime F) rfl]
  exact ⟨fun m => (r.mp ⟨p,m⟩).2,fun m => (r.mpr ⟨p,m⟩).2⟩

def flip (x : Term) (p q : Val) :=
  let test := eqv x (.lit p)
  Term.join (select test (.lit q)) (select (notP test) (.lit p))

theorem eval_flip (ρ : Env.{u}) (x : Term) (p q : Val) :
    (eval ρ x = one (runtime p) ∧ eval ρ (flip x p q) = one (runtime q)) ∨
    (eval ρ x ≠ one (runtime p) ∧ eval ρ (flip x p q) = one (runtime p)) := by
  by_cases k : eval ρ x = one (runtime p)
  · left; refine ⟨k,?_⟩; funext z
    simp [flip,eval_join,join,eval_select,holds_not,holds_eqv,eval_lit,k]
  · right; refine ⟨k,?_⟩; funext z
    simp [flip,eval_join,join,eval_select,holds_not,holds_eqv,eval_lit,k]

theorem flip_typed (ρ : Env.{u}) (x : Term) (p q : Val) :
    holds ρ (typed (flip x p q) (.join (.lit p) (.lit q))) := by
  rw [holds_typed]
  rcases eval_flip ρ x p q with ⟨_,e⟩|⟨_,e⟩
  · exact ⟨_,e,.inr rfl⟩
  · exact ⟨_,e,.inl rfl⟩

theorem flip_apart (ρ : Env.{u}) (x : Term) (p q : Val)
    (k : eval ρ (.lit p) ⊑ eval ρ (.neg (.lit q))) :
    eval ρ x ≠ eval ρ (flip x p q) := by
  rcases eval_flip ρ x p q with ⟨h,e⟩|⟨h,e⟩
  · rw [h,e]
    exact fun d => k _ rfl (one_inj d)
  · rwa [e]

def selfCall := output (.var 0) (.var 0)
def opposite := flip selfCall .nil (.atom "ok")
def counter := lam funs opposite
def counterType := piTy funs (.join truth (.lit (.atom "ok")))
def separation := Term.meet (typed counter counterType) (notP (executable funs counter))

theorem separates (ρ : Env.{u}) : holds ρ separation := by
  rw [separation,holds_both]
  constructor
  · apply pi_intro
    · exact IsSmall.arr _ _
    · intro v _
      exact holds_typed.mp (flip_typed (push (one v) ρ) selfCall .nil (.atom "ok"))
  · apply diagonal (Ty.refl _)
    intro v _
    apply flip_apart
    rintro _ rfl e; cases runtime_inj e

end ProofSTT.Foundation.Universe.Program
