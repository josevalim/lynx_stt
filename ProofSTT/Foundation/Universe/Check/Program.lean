import ProofSTT.Foundation.Universe.Program.Diagonal

/-! Move between an executable closure and its mathematical graph.
Each lower or higher contract is itself a subgoal. -/
namespace ProofSTT.Foundation.Universe.Check
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u
open Program

inductive Execution where
  | restrict (a : T)
  | smallBase (a : T)
  | dependent (fn : Val) (a b : T)
  | total (fn : Val) (a b : T)
  | table (f a b : Term)
  | recover (f a b : Term)
  | compute (f a x : Term)
  | specify (f a b t : Term)
  | verify (f a b m : Term)
  | witness (f a m : Term)
  | separate (a t : Term)
  | branch (x : Term) (p q : Val)
  | flip (x : Term) (p q : Val)

namespace Execution

def title : Execution → Term
  | .restrict a => inc (base a) region
  | .smallBase a => small (base a)
  | .dependent f a b => typed (.lit f) (contract (base a) (base b))
  | .total f a b => typed (.lit f) (contract (base a) (base b.up))
  | .table f a b => typed (Program.table f a) (piTy a b)
  | .recover f a b => typed f (contract a b)
  | .compute f a x => eqv (app (Program.table f a) x) (output f x)
  | .specify f a _ t => represents f a (lam a t)
  | .verify f a b _ => typed f (contract a b)
  | .witness _ a m => executable a m
  | .separate a t => notP (executable a (lam a t))
  | .branch x p q => typed (Program.flip x p q) (.join (.lit p) (.lit q))
  | .flip x p q => notP (eqv x (Program.flip x p q))

def need (n : Nat) (Γ : Omega.Check.Context) : Execution → List Omega.Check.Goal
  | .restrict _ | .smallBase _ => []
  | .dependent f a b => [⟨n,Γ,.lit f,base (T.pi a b)⟩]
  | .total f a b => [⟨n,Γ,.lit f,base (T.total a b)⟩]
  | .table f a b => [fact n Γ (typed f (contract a b))]
  | .recover f a b => [fact n Γ (typed f funs),fact n Γ (typed (Program.table f a) (piTy a b))]
  | .compute f a x => [fact n Γ (typed f funs),fact n Γ (typed x a)]
  | .specify f a b t => [fact n Γ (typed f (contract a b)),
      underValue n Γ a (single t),⟨n+1,Omega.Check.extend Γ a,b,t⟩]
  | .verify f a b m => [fact n Γ (represents f a m),fact n Γ (typed m (piTy a b))]
  | .witness f a m => [fact n Γ (represents f a m)]
  | .separate a t => [⟨n,Γ,funs,a⟩,underValue n Γ funs (notP (eqv selfCall t))]
  | .branch _ _ _ => []
  | .flip _ p q => [⟨n,Γ,.lit p,.neg (.lit q)⟩]

def step (r : Execution) (g : Omega.Check.Goal) := claim g r.title (r.need g.depth g.ctx)

theorem sound (r : Execution) (g : Omega.Check.Goal) (h : Solved.{u} (r.step g)) : Valid.{u} g := by
  apply claim_sound h
  intro ρ e k
  cases r <;> simp only [title,need] at k ⊢
  case restrict => rw [holds_inc,eval_base,eval_region]; exact inside _
  case smallBase => rw [holds_small,eval_base]; exact IsSmall.runtimeSet _
  case dependent f a b =>
    apply holds_typed.mpr
    rw [contract_base]
    exact ⟨_,rfl,(solved_one ..).mp k _ e (runtime f) rfl⟩
  case total f a b =>
    apply holds_typed.mpr
    rw [contract_base,eval_base,T.pi_constant]
    have p := (solved_one ..).mp k ρ e (runtime f) rfl
    change eval ρ (base (T.total a b)) (runtime f) at p
    rw [eval_base] at p
    exact ⟨_,rfl,p⟩
  case table => exact ((realization ..).mp (Valid.fact ((solved_one ..).mp k) e)).2
  case recover =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    exact (realization ..).mpr ⟨p.fact e,q.fact e⟩
  case compute =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    exact (holds_eqv ..).mpr (apply_table (p.fact e) (q.fact e))
  case specify =>
    obtain ⟨p,q,s⟩ := (solved_three ..).mp k
    apply Program.specify (p.fact e)
    intro v d
    obtain ⟨w,l⟩ := (holds_single ..).mp (q.input e d)
    exact ⟨w,l,s _ (e.extend d)⟩
  case verify =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    exact realized (p.fact e) (q.fact e)
  case witness => exact exists_program (Valid.fact ((solved_one ..).mp k) e)
  case separate =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    apply diagonal (p ρ e)
    intro v d
    have t := q.input e d
    rw [holds_not,holds_eqv] at t
    exact t
  case branch => exact flip_typed ..
  case flip =>
    rw [holds_not,holds_eqv]
    exact flip_apart _ _ _ _ ((solved_one ..).mp k _ e)

end Execution
end ProofSTT.Foundation.Universe.Check
