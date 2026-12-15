import ProofSTT.Foundation.Universe.Check.Naming

/-!
Each formation step requires proof that its chosen universe is
closed. Dependent formation checks the family with a fresh member
of the domain, never by sampling a finite selection of inputs.
-/
namespace ProofSTT.Foundation.Universe.Check
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u

inductive Formation where
  | runtime
  | naturals
  | empty
  | literal (v : Val)
  | arr (a b : Term)
  | sub (a bound : Term)
  | join (a b : Term)
  | prod (a b : Term)
  | box (a : Term)
  | power (a : Term)
  | union (a b : Term)
  | sigma (a b : Term)
  | pi (a b : Term)
  | w (a b : Term)
  deriving Repr

namespace Formation

def result : Formation → Term
  | .runtime => region
  | .naturals => numbers
  | .empty => .bot
  | .literal v => .lit v
  | .arr a b => .arr a b
  | .sub a _ => a
  | .join a b => .join a b
  | .prod a b => .prod a b
  | .box a => .box a
  | .power a => powerTy a
  | .union a b => .iUnion a b
  | .sigma a b => sumTy a b
  | .pi a b => piTy a b
  | .w a b => wType a b

def goals (n : Nat) (Γ : Context) (d : Term) : Formation → List Goal
  | .runtime | .naturals | .empty | .literal _ | .arr .. => []
  | .sub x a => [fact n Γ (named d a),⟨n,Γ,x,a⟩]
  | .join a b | .prod a b => [fact n Γ (named d a),fact n Γ (named d b)]
  | .box a | .power a => [fact n Γ (named d a)]
  | .union a b | .sigma a b | .pi a b | .w a b =>
    [fact n Γ (named d a),underValue n Γ a (named d.up b)]

def step (d : Term) (r : Formation) (g : Goal) :=
  claim g (named d r.result) (fact g.depth g.ctx (closedTy d) :: r.goals g.depth g.ctx d)

theorem sound (d : Term) (r : Formation) (g : Goal)
    (h : Solved.{u} (r.step d g)) : Valid.{u} g := by
  apply claim_sound h
  intro ρ e k
  obtain ⟨p,k⟩ := solved_cons.mp k
  have c := (holds_closed ..).mp (p.fact e)
  apply (holds_named ..).mpr
  cases r <;> simp only [result,goals] at k ⊢
  case runtime => rw [eval_region]; exact c.base
  case naturals => rw [eval_numbers]; exact c.num
  case empty => exact c.bot
  case literal => exact c.point c.base ⟨_,trivial,rfl⟩
  case arr => exact c.arr _ _
  case sub =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    exact c.down ((holds_named ..).mp (p.fact e)) (q _ e)
  case join =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    exact c.join ((holds_named ..).mp (p.fact e)) ((holds_named ..).mp (q.fact e))
  case prod =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    exact c.prod ((holds_named ..).mp (p.fact e)) ((holds_named ..).mp (q.fact e))
  case box => exact c.code ((holds_named ..).mp (Valid.fact ((solved_one ..).mp k) e))
  case power =>
    rw [eval_power]; exact c.pow ((holds_named ..).mp (Valid.fact ((solved_one ..).mp k) e))
  all_goals
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    have l := (holds_named ..).mp (p.fact e)
    have m := under_named e q
  case union => exact c.union l m
  case sigma => exact c.sigma l m
  case pi => rw [eval_pi]; exact c.pi l m
  case w => rw [eval_wType]; exact c.w l m

end Formation
end ProofSTT.Foundation.Universe.Check
