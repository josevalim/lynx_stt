import ProofSTT.Foundation.Universe.Check.Formation
import ProofSTT.Foundation.Omega.Maps

/-!
Extensional dependent functions. Beta needs evidence that the whole
graph has a name, not just that one argument belongs to the domain.
-/
namespace ProofSTT.Foundation.Universe
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u
open Omega.Check (MapRule)

variable {a b f x t g : Term} {ρ : Env.{u}}

theorem pi_intro (h : IsSmall (eval ρ a))
    (p : W.Total (eval ρ a) (family ρ b) (family ρ t)) :
    holds ρ (typed (lam a t) (piTy a b)) := by
  let s : Section (eval ρ a) (family ρ b) := fun i =>
    ⟨Classical.choose (p _ i.property),(Classical.choose_spec (p _ i.property)).2⟩
  have k := lambda ρ a h s (r := t) (fun i => (Classical.choose_spec (p _ i.property)).1)
  exact holds_typed.mpr ⟨_,k,by rw [eval_pi]; exact encode_maps h _⟩

theorem pi_elim (p : holds ρ (typed f (piTy a b))) (q : holds ρ (typed x a)) :
    holds ρ (typed (app f x) (b.inst x)) := by
  obtain ⟨u,h,k⟩ := holds_typed.mp p
  obtain ⟨v,l,m⟩ := holds_typed.mp q
  rw [eval_pi] at k
  obtain ⟨y,d⟩ := k.2 _ m
  rw [holds_typed,eval_app ρ h l,eval_inst,l]
  exact ⟨y,d,(k.result (x := v) ((congrFun d y).mpr rfl)).2⟩

theorem pi_beta (p : IsSmall (eval ρ (sumTy a t))) (q : holds ρ (typed x a)) :
    eval ρ (app (lam a t) x) = eval ρ (t.inst x) := by
  obtain ⟨v,l,m⟩ := holds_typed.mp q
  funext y
  rw [app,eval_fiber ρ _ y l,lam,read_box ρ _ p,eval_inst,l,eval_sum]
  exact propext (sums_at.trans ⟨And.right,fun k => ⟨m,k⟩⟩)

theorem pi_eta (p : holds ρ (typed f (piTy a b))) :
    eval ρ (lam a (app f.up (.var 0))) = eval ρ f := by
  obtain ⟨u,h,k⟩ := holds_typed.mp p
  rw [eval_pi] at k
  have e : family ρ (app f.up (.var 0)) = applyTo u := by
    funext y; exact eval_app (push (one y) ρ) ((eval_up ..).trans h) rfl
  rw [eval_lam,e,h]
  suffices d : sums (eval ρ a) (applyTo u) = contents u by
    rw [d]; exact boxed (box_contents k.code)
  apply Ty.ext
  · intro y m
    obtain ⟨_,_,rfl,_,q⟩ := sums_iff.mp m
    exact q
  · intro y m
    obtain ⟨_,_,rfl,l,_⟩ := sums_iff.mp (k.typed _ m)
    exact sums_at.mpr ⟨l,m⟩

theorem pi_ext (p : holds ρ (typed f (piTy a b))) (q : holds ρ (typed g (piTy a b)))
    (e : ∀ x, eval ρ a x → holds (push (one x) ρ) (eqv (app f.up (.var 0)) (app g.up (.var 0)))) :
    eval ρ f = eval ρ g := by
  obtain ⟨u,h,k⟩ := holds_typed.mp p
  obtain ⟨v,l,m⟩ := holds_typed.mp q
  rw [eval_pi] at k m
  rw [h,l]
  apply congrArg one
  apply maps.ext k m
  intro x r
  have d := (holds_eqv ..).mp (e _ r)
  rwa [eval_app _ ((eval_up ..).trans h) (w := x) rfl,
    eval_app _ ((eval_up ..).trans l) (w := x) rfl] at d

namespace Check

def mapTitle : MapRule → Term
  | .intro a b t => typed (lam a t) (piTy a b)
  | .apply _ b f x => typed (app f x) (b.inst x)
  | .beta a t x => eqv (app (lam a t) x) (t.inst x)
  | .eta a _ f => eqv (lam a (app f.up (.var 0))) f
  | .ext _ _ f g => eqv f g

def mapGoals (n : Nat) (Γ : Context) : MapRule → List Goal
  | .intro a b t => [fact n Γ (small a),underValue n Γ a (typed t b)]
  | .apply a b f x => [fact n Γ (typed f (piTy a b)),fact n Γ (typed x a)]
  | .beta a t x => [fact n Γ (small (sumTy a t)),fact n Γ (typed x a)]
  | .eta a b f => [fact n Γ (typed f (piTy a b))]
  | .ext a b f g => [fact n Γ (typed f (piTy a b)),fact n Γ (typed g (piTy a b)),
      underValue n Γ a (eqv (app f.up (.var 0)) (app g.up (.var 0)))]

def mapStep (r : MapRule) (g : Goal) :=
  claim g (mapTitle r) (mapGoals g.depth g.ctx r)

theorem map_sound (r : MapRule) (g : Goal) (h : Solved.{u} (mapStep r g)) : Valid.{u} g := by
  apply claim_sound h
  intro ρ e k
  cases r <;> simp only [mapTitle,mapGoals] at k ⊢
  case intro =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    exact pi_intro ((holds_small ..).mp (p.fact e)) (under_typed e q)
  case apply =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    exact pi_elim (p.fact e) (q.fact e)
  case beta =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    exact (holds_eqv ..).mpr (pi_beta ((holds_small ..).mp (p.fact e)) (q.fact e))
  case eta => exact (holds_eqv ..).mpr (pi_eta (Valid.fact ((solved_one ..).mp k) e))
  case ext =>
    obtain ⟨p,q,t⟩ := (solved_three ..).mp k
    exact (holds_eqv ..).mpr (pi_ext (p.fact e) (q.fact e) (fun _ m => t.input e m))

end Check
end ProofSTT.Foundation.Universe
