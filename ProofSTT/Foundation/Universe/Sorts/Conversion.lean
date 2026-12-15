import ProofSTT.Foundation.Universe.Sorts.Elimination

/-! No change of representation by subtyping. At a small domain the
two products of a family of propositions are isomorphic by explicit
inverse functions. This also characterizes the large-domain case. -/
namespace ProofSTT.Foundation.Universe.Sorts
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u

variable {ρ : Env.{u}} {x y a b p q t r s f g : Term}
  {A B U : Subset.{u}} {v w : Obj.{u}} {i j k n : Nat}

def const (a t : Term) := lam a t.up
def arrowTy (a b : Term) := piTy a b.up
def pack (a p : Term) := const (every a p) (lam a truth)
def forget (a p : Term) := const (piTy a p) truth
def inverseOn (a f g : Term) :=
  every a (eqv (app g.up (app f.up (.var 0))) (.var 0))

def isIso (a b f g : Term) :=
  Term.meet (typed f (arrowTy a b)) (.meet (typed g (arrowTy b a))
    (.meet (inverseOn a f g) (inverseOn b g f)))

theorem disjoint (ρ : Env.{u}) (a p) :
    eval ρ (Term.meet (every a p) (piTy a p)) = Ty.empty := by
  apply Ty.ext _ (fun _ m => m.elim)
  intro x m
  rw [eval_meet,eval_pi] at m
  have k : x = runtime .nil := m.1.1
  obtain ⟨_,u⟩ := m.2.code
  subst x; exact box_runtime u

theorem const_typed (h : IsSmall (eval ρ a))
    (p : ∀ x, eval ρ a x → holds ρ (typed t b)) :
    holds ρ (typed (const a t) (arrowTy a b)) := by
  apply pi_intro h
  intro v m
  unfold family
  rw [eval_up,eval_up]
  exact holds_typed.mp (p v m)

theorem const_at (h : holds ρ (typed (const a t) (arrowTy a b))) (m : eval ρ a v) :
    applyTo (Classical.choose (holds_typed.mp h)) v = eval ρ t := by
  let g := Classical.choose (holds_typed.mp h)
  have e : contents g = sums (eval ρ a) (family ρ t.up) :=
    contents_eq ((congrFun (holds_typed.mp h).choose_spec.1 g).mpr rfl)
  unfold applyTo fiber
  change (fun y => contents g (node v y)) = _
  rw [e]
  funext y
  exact propext (sums_at.trans ((and_iff_right m).trans
    (by unfold family; rw [eval_up])))

theorem inverse (d : holds ρ (typed (const a t) (arrowTy a b)))
    (e : holds ρ (typed (const b s) (arrowTy b a)))
    (m : ∀ x, eval ρ a x → holds ρ (typed t b) ∧ eval ρ s = one x) :
    holds ρ (inverseOn a (const a t) (const b s)) := by
  rw [inverseOn,holds_every]
  intro v k
  obtain ⟨r,o⟩ := m v k
  obtain ⟨w,z,u⟩ := holds_typed.mp r
  let σ := push (one v) ρ
  have out : eval σ (app (const a t).up (.var 0)) = one w :=
    (eval_app σ ((eval_up ..).trans (holds_typed.mp d).choose_spec.1) rfl).trans
      ((const_at d k).trans z)
  exact (holds_eqv ..).mpr ((eval_app σ ((eval_up ..).trans
    (holds_typed.mp e).choose_spec.1) out).trans ((const_at e u).trans o))

theorem graph_small (h : Under ρ a (hasSort p 0)) :
    IsSmall (eval ρ (piTy a p)) := by
  by_cases k : IsSmall (eval ρ a)
  · rw [eval_pi]
    exact (codes_closed.pi (inU_codes.mpr k) (fun v d =>
      inU_codes.mpr (small_of (h v d)))).small
  · rw [eval_pi]
    exact IsSmall.bot.sub (fun _ m => k (graph_domain m))

theorem forget_typed (h : Under ρ a (hasSort p 0)) :
    holds ρ (typed (forget a p) (arrowTy (piTy a p) (every a p))) :=
  const_typed (graph_small h) (fun _ m => (as_proof ..).mpr (graph_forall h m).1)

theorem iso (h : Under ρ a (hasSort p 0)) (k : holds ρ (every a p) → IsSmall (eval ρ a)) :
    holds ρ (isIso (every a p) (piTy a p) (pack a p) (forget a p)) := by
  have f (x) (m : eval ρ (every a p) x) :
      holds ρ (typed (lam a truth) (piTy a p)) ∧ eval ρ truth = one x := by
    have e : x = runtime .nil := m.1
    subst x
    exact ⟨(inhabited ..).mpr ⟨k m,m⟩,rfl⟩
  have d := const_typed (small_of (impredicative ρ a p)) (fun v m => (f v m).1)
  have e := forget_typed h
  exact ⟨d,e,inverse d e f,inverse e d (fun _ m => ⟨(as_proof ..).mpr (graph_forall h m).1,
    (graph_forall h m).2⟩)⟩

theorem necessary (h : holds ρ (every a p))
    (k : holds ρ (typed f (arrowTy (every a p) (piTy a p)))) : IsSmall (eval ρ a) := by
  have m := holds_typed.mp (pi_elim k ((as_proof ..).mpr h))
  obtain ⟨_,_,u⟩ := m
  rw [eval_inst,eval_up,eval_pi] at u
  exact graph_domain u

theorem iso_iff (h : Under ρ a (hasSort p 0)) :
    holds ρ (isIso (every a p) (piTy a p) (pack a p) (forget a p)) ↔
      holds ρ (imp (every a p) (small a)) := by
  rw [holds_imp,holds_small]
  exact ⟨fun m k => necessary k m.1,iso h⟩

end ProofSTT.Foundation.Universe.Sorts
