import ProofSTT.Foundation.Universe.Check.Compute

/-! Introduction, dependent induction and computation for W-types. -/
namespace ProofSTT.Foundation.Universe.Check

open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u

inductive Tree where
  | intro (a b x f : Term)
  | unfold (a b : Term)
  | induct (a b p : Term)
  | compute (a b p s t : Term)
  | function (a b p s : Term)
  | beta (a b p s x f : Term)
  | increasing (a b : Term)
  | recursive (a b s : Term)
  deriving Repr

namespace Tree

def title : Tree → Term
  | .intro a b x f => typed (.prod x f) (wType a b)
  | .unfold a b => eqv (wType a b) (sumTy a (kids b (wType a b)))
  | .induct a b p => every (wType a b) p
  | .compute a b p s t => typed (wRec a b s t) (p.inst t)
  | .function a b p s => typed (.box (wGraph a b s)) (piTy (wType a b) p)
  | .beta a b _ s x f =>
    eqv (wRec a b s (.prod x f)) (plug s x f (recursiveArgs a b s x f))
  | .increasing a b => Term.increasing (wLayer a b)
  | .recursive a b s => Term.increasing (recLayer a b s)

def goals (n : Nat) (Γ : Context) : Tree → List Goal
  | .intro a b x f => [fact n Γ (typed x a),fact n Γ (typed f ((kids b (wType a b)).inst x))]
  | .unfold .. | .increasing .. | .recursive .. => []
  | .induct a b p => [underValue (n+1) (extend Γ a)
      (kids b (refineBy (wType a b) p)) (atNode p)]
  | .compute a b p s t =>
    [underValue n Γ a (small b),fact n Γ (hasStep a b p s),fact n Γ (typed t (wType a b))]
  | .function a b p s =>
    [fact n Γ (small a),underValue n Γ a (small b),fact n Γ (hasStep a b p s)]
  | .beta a b p s x f =>
    [underValue n Γ a (small b),fact n Γ (hasStep a b p s),fact n Γ (typed x a),
      fact n Γ (typed f ((kids b (wType a b)).inst x))]

def step (r : Tree) (g : Goal) := claim g r.title (r.goals g.depth g.ctx)

theorem eq (ρ : Env.{u}) (a b : Term) :
    eval ρ (wType a b) = eval ρ (sumTy a (kids b (wType a b))) := by
  rw [eval_wType,eval_sum]
  have e : family ρ (kids b (wType a b)) = W.children (eval ρ a) (family ρ b) :=
    funext (kids_at ρ a b)
  rw [e]
  exact (W.op _ _).fixed.symm

theorem arity {a b n Γ} {ρ : Env.{u}} (p : Valid.{u} (underValue n Γ a (small b)))
    (e : Satisfies ρ Γ) : ∀ c, eval ρ a c → IsSmall (family ρ b c) :=
  fun _ m => (holds_small ..).mp (p.input e m)

theorem sound (r : Tree) (g : Goal) (h : Solved.{u} (r.step g)) : Valid.{u} g := by
  apply claim_sound h
  intro ρ e k
  cases r <;> simp only [title,goals] at k ⊢
  case intro =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    rw [holds_typed,eq,← holds_typed]
    exact sum_intro (p.fact e) (q.fact e)
  case unfold => exact (holds_eqv ..).mpr (eq ..)
  case induct a b p =>
    rw [holds_every,eval_wType]
    intro t l
    apply W.induction _ l
    intro c f h m ih
    have d : eval (push (one c) ρ) (kids b (refineBy (wType a b) p)) f := by
      rw [eval_kids]
      apply m.retype
      intro i y z
      rw [eval_refine,eval_wType]
      exact ⟨(m.result z).2,ih i y z⟩
    have s := Valid.input ((solved_one ..).mp k) (e.extend h) d
    exact (congrFun (eval_atNode ρ p c f) _).mp s
  case compute =>
    obtain ⟨p,q,t⟩ := (solved_three ..).mp k
    exact tree_compute (arity p e) (q.fact e) (t.fact e)
  case function =>
    obtain ⟨p,q,t⟩ := (solved_three ..).mp k
    exact tree_function ((holds_small ..).mp (p.fact e)) (arity q e) (t.fact e)
  case beta =>
    obtain ⟨p,q,t,m⟩ := (solved_four ..).mp k
    exact (holds_eqv ..).mpr (tree_beta (arity p e) (q.fact e) (t.fact e) (m.fact e))
  case increasing => exact (increasing_iff ..).mpr (w_mono ρ _ _)
  case recursive => exact (increasing_iff ..).mpr (rec_mono ρ _ _ _)

end Tree
end ProofSTT.Foundation.Universe.Check
