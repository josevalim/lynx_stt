import ProofSTT.Foundation.Universe.Sorts.Products
import ProofSTT.Foundation.Universe.Check.Compute

/-! A graph realizing a family of proofs, if it exists, is unique.
Smallness is exactly the missing condition for passing from an
inhabited proposition-valued product to a graph in this model. -/
namespace ProofSTT.Foundation.Universe.Sorts
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u

variable {ρ : Env.{u}} {x y a b p q t r s f g : Term}
  {A B U : Subset.{u}} {v w : Obj.{u}} {i j k n : Nat}

/-- The domain of any named total graph must be small. -/
theorem graph_domain {f' : Obj.{u}} {C : Obj.{u} → Subset.{u}} (p : maps A C f') : IsSmall A := by
  let d := box_small (box_contents p.code)
  have row (i : d.Index) := sums_iff.mp (p.typed _ (d.member i))
  refine ⟨d.Index,fun i => (row i).choose,Ty.ext ?_ ?_⟩
  · intro x k
    obtain ⟨y,h⟩ := p.2 x k
    have e : contents f' (node x y) := (congrFun h y).mpr rfl
    obtain ⟨i,m⟩ := d.covers e
    obtain ⟨z,t,_⟩ := (row i).choose_spec
    exact ⟨i,(node_eq.mp (m.trans t)).1⟩
  · rintro _ ⟨i,rfl⟩
    exact (row i).choose_spec.choose_spec.2.1

theorem graph_forall (h : Under ρ a (hasSort p 0)) (m : eval ρ (piTy a p) v) :
    holds ρ (every a p) ∧ eval ρ (lam a truth) = one v := by
  rw [eval_pi] at m
  have result (x) (k : eval ρ a x) :
      holds (push (one x) ρ) p ∧ applyTo v x = one (runtime .nil) := by
    obtain ⟨y,e⟩ := m.2 x k
    have d := (m.result (x := x) ((congrFun e y).mpr rfl)).2
    have r : y = runtime .nil := (at_zero ..).mp (h x k) _ d
    subst y; exact ⟨d,e⟩
  exact ⟨(holds_every ..).mpr (fun x k => (result x k).1),
    name_graph m rfl (fun x k => (result x k).2.symm)⟩

theorem inhabited (ρ : Env.{u}) (a p : Term) :
    holds ρ (typed (lam a truth) (piTy a p)) ↔ IsSmall (eval ρ a) ∧ holds ρ (every a p) := by
  constructor
  · intro h
    obtain ⟨v,e,k⟩ := holds_typed.mp h
    rw [eval_pi] at k
    refine ⟨graph_domain k,(holds_every ..).mpr ?_⟩
    intro x m
    have u : applyTo v x = one (runtime .nil) := by
      have r : eval ρ (lam a truth) v := (congrFun e v).mpr rfl
      have t := (contents_eq r)
      unfold applyTo fiber
      rw [t]
      exact funext fun _ => propext (sums_at.trans (and_iff_right m))
    exact (k.result (x := x) ((congrFun u _).mpr rfl)).2
  · rintro ⟨d,k⟩
    exact pi_intro d (fun x m => ⟨_,rfl,(holds_every ..).mp k _ m⟩)

theorem graph_eq (h : Under ρ a (hasSort p 0)) :
    eval ρ (piTy a p) = eval ρ (select (every a p) (lam a truth)) := by
  funext v
  rw [eval_select]
  apply propext
  constructor
  · intro k
    obtain ⟨u,e⟩ := graph_forall h k
    exact ⟨u,(congrFun e _).mpr rfl⟩
  · rintro ⟨k,m⟩
    rw [eval_pi]
    have c := contents_eq m
    refine ⟨power_iff.mpr ⟨⟨_,m⟩,?_⟩,?_⟩
    · rw [c]
      intro z e
      obtain ⟨x,y,rfl,u,v⟩ := sums_iff.mp e
      have t : y = runtime .nil := v
      subst y; exact sums_at.mpr ⟨u,(holds_every ..).mp k _ u⟩
    · intro x u
      refine ⟨runtime .nil,?_⟩
      unfold applyTo fiber
      rw [c]
      exact funext fun _ => propext (sums_at.trans (and_iff_right u))

theorem graph_iff (h : Under ρ a (hasSort p 0)) :
    holds ρ (squash (piTy a p)) ↔ holds ρ (.meet (small a) (every a p)) := by
  rw [holds_squash,holds_both,holds_small]
  constructor
  · rintro ⟨v,m⟩
    have k := (graph_forall h m).1
    rw [eval_pi] at m
    exact ⟨graph_domain m,k⟩
  · intro e
    obtain ⟨v,_,k⟩ := holds_typed.mp ((inhabited ..).mpr e)
    exact ⟨v,k⟩

theorem strict (ρ : Env.{u}) :
    holds ρ (typed truth (productAt 0 top truth)) ∧ eval ρ (piTy top truth) = Ty.empty := by
  refine ⟨(as_proof ..).mpr ((holds_every ..).mpr (fun _ _ => rfl)),?_⟩
  rw [eval_pi,eval_top]
  exact Ty.ext (fun _ m => top_large (graph_domain m)) (fun _ m => m.elim)

end ProofSTT.Foundation.Universe.Sorts
