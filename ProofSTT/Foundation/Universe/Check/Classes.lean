import ProofSTT.Foundation.Universe.Quotients.Elimination

/-! Inspect a quotient derivation using the expanded target expressions.
The agreement obligation is checked at two arbitrary related points. -/
namespace ProofSTT.Foundation.Universe.Check
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u
open Quotients (quotient respects descend atRep)

inductive Classes where
  | form (d a r : Term)
  | intro (a r x : Term)
  | identify (a r x y : Term)
  | induct (a r p : Term)
  | respect (a r t : Term)
  | elim (a r b t q : Term)
  | beta (a r t x : Term)
  deriving Repr

namespace Classes

def title : Classes → Term
  | .form d a r => named d (quotient a r)
  | .intro a r x => typed (Quotients.rep a r x) (quotient a r)
  | .identify a r x y => eqv (Quotients.rep a r x) (Quotients.rep a r y)
  | .induct a r p => every (quotient a r) p
  | .respect a r t => respects a r t
  | .elim _ _ b t q => typed (descend q t) (b.inst q)
  | .beta a r t x => eqv (descend (Quotients.rep a r x) t) (t.inst x)

def along (Γ : Context) (a r : Term) : Context :=
  (.prod (.var 1) (.var 0),r.up.up) :: extend (extend Γ a) a.up

def goals (n : Nat) (Γ : Context) : Classes → List Goal
  | .form d a _ => [fact n Γ (closedTy d),fact n Γ (named d a)]
  | .intro a _ x => [fact n Γ (small a),fact n Γ (typed x a)]
  | .identify a r x y => [fact n Γ (typed x a),fact n Γ (typed y a),⟨n,Γ,.prod x y,r⟩]
  | .induct a r p => [underValue n Γ a (atRep a r p)]
  | .respect a r t => [fact (n+2) (along Γ a r) (eqv t.up t.under)]
  | .elim a r b t q => [fact n Γ (respects a r t),fact n Γ (typed q (quotient a r)),
      underValue n Γ a (typed t (atRep a r b))]
  | .beta a r t x => [fact n Γ (small a),fact n Γ (respects a r t),fact n Γ (typed x a)]

def step (r : Classes) (g : Goal) := claim g r.title (r.goals g.depth g.ctx)

theorem sound (r : Classes) (g : Goal) (h : Solved.{u} (r.step g)) : Valid.{u} g := by
  apply claim_sound h
  intro ρ e k
  cases r <;> simp only [title,goals] at k ⊢
  case form =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    exact (holds_named ..).mpr (Quotients.formation ((holds_closed ..).mp (p.fact e))
      ((holds_named ..).mp (q.fact e)) _)
  case intro =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    exact Quotients.intro ((holds_small ..).mp (p.fact e)) (q.fact e) _
  case identify =>
    obtain ⟨p,q,w⟩ := (solved_three ..).mp k
    exact Quotients.sound (p.fact e) (q.fact e) (w ρ e)
  case induct => exact Quotients.induction (fun _ m => Valid.input ((solved_one ..).mp k) e m)
  case respect a r t =>
    rw [Quotients.respects_iff]
    intro x y u v p
    have d : eval (push (one x) ρ) a.up y := by rw [eval_up]; exact v
    have ex := (e.extend u).extend d
    have c := Valid.fact ((solved_one ..).mp k) (ex.cons (by
      simp only [eval_prod,eval_var,push,eval_up,product_one,one_le]; exact p))
    rwa [holds_eqv,eval_up,eval_under] at c
  case elim =>
    obtain ⟨p,q,w⟩ := (solved_three ..).mp k
    exact Quotients.elim (p.fact e) (q.fact e) (fun _ m => w.input e m)
  case beta =>
    obtain ⟨p,q,w⟩ := (solved_three ..).mp k
    exact Quotients.beta ((holds_small ..).mp (p.fact e)) (q.fact e) (w.fact e)

end Classes
end ProofSTT.Foundation.Universe.Check
