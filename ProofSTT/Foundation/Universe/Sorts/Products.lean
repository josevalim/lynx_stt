import ProofSTT.Foundation.Universe.Sorts.Propositions

/-! Interpretation of dependent function sorts. The index that selects
the product also selects abstraction and application. A proof-result
product needs no smallness premise on its domain. -/
namespace ProofSTT.Foundation.Universe.Sorts
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u

variable {ρ : Env.{u}} {x y a b p q t r s f g : Term}
  {A B U : Subset.{u}} {v w : Obj.{u}} {i j k n : Nat}

/-- A finite family judgment. The body has one additional value slot. -/
def Under (ρ : Env.{u}) (a b : Term) :=
  ∀ v, eval ρ a v → holds (push (one v) ρ) b

theorem Under.atPoint (h : Under ρ a b) (d : holds ρ (typed x a)) : holds ρ (b.inst x) := by
  obtain ⟨v,e,k⟩ := holds_typed.mp d
  unfold holds; rw [eval_inst,e]; exact h v k

theorem Under.total (h : Under ρ a (typed t b)) :
    W.Total (eval ρ a) (family ρ b) (family ρ t) :=
  fun _ k => holds_typed.mp (h _ k)

def imax (i : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => max i (j+1)

def productAt : Nat → Term → Term → Term
  | 0 => every
  | _+1 => piTy

def lambdaAt : Nat → Term → Term → Term
  | 0 => fun _ _ => truth
  | _+1 => lam

def applyAt : Nat → Term → Term → Term
  | 0 => fun _ _ => truth
  | _+1 => app

theorem impredicative (ρ : Env.{u}) (a b : Term) :
    holds ρ (hasSort (productAt 0 a b) 0) :=
  (at_zero ..).mpr (fun _ h => h.1)

theorem product_formation (d : holds ρ (hasSort a i)) (p : Under ρ a (hasSort b j)) :
    holds ρ (hasSort (productAt j a b) (imax i j)) := by
  cases j with
  | zero => exact impredicative ..
  | succ j =>
    have e : imax i (j+1) = Nat.succ (imax i (j+1) - 1) := by
      simp only [imax]; omega
    let l := imax i (j+1) - 1
    have d' := (at_type ρ a l).mp (lift d (by unfold l; simp only [imax]; omega))
    rw [e,at_type,productAt,eval_pi]
    apply (stage_closed l).pi d'
    intro x h
    apply (at_type _ b l).mp
    exact lift (p x h) (by unfold l; simp only [imax]; omega)

theorem all_proofs (h : Under ρ a (hasSort b 0)) (p : Under ρ a (typed t b)) :
    holds ρ (typed truth (every a b)) := by
  rw [as_proof,holds_every]
  exact fun v m => ((proof_iff_true (h v m)).mp (p v m)).2

theorem abstraction (d : j ≠ 0 → IsSmall (eval ρ a)) (h : Under ρ a (hasSort b j))
    (p : Under ρ a (typed t b)) :
    holds ρ (typed (lambdaAt j a t) (productAt j a b)) := by
  cases j with
  | zero => exact all_proofs h p
  | succ j => exact pi_intro (d (by omega)) p.total

theorem application (p : holds ρ (typed f (productAt j a b))) (d : holds ρ (typed x a)) :
    holds ρ (typed (applyAt j f x) (b.inst x)) := by
  cases j with
  | succ j => exact pi_elim p d
  | zero =>
    have k := ((proof_iff_true (impredicative ρ a b)).mp p).2
    exact (as_proof ..).mpr (Under.atPoint ((holds_every ..).mp k) d)

/-- Typing a body on every input bounds its graph by a small family
even if the ambient result type is large. -/
theorem graph_small_of (d : IsSmall (eval ρ a)) (p : Under ρ a (typed t b)) :
    IsSmall (eval ρ (sumTy a t)) := by
  have h := p.total
  let s : Section (eval ρ a) (family ρ b) := fun x =>
    ⟨(h x.val x.property).choose,(h x.val x.property).choose_spec.2⟩
  rw [eval_graph ρ a s (fun i => (h i.val i.property).choose_spec.1)]
  exact graph_small d _

theorem beta (d : j ≠ 0 → IsSmall (eval ρ a)) (h : Under ρ a (hasSort b j))
    (p : Under ρ a (typed t b)) (k : holds ρ (typed x a)) :
    eval ρ (applyAt j (lambdaAt j a t) x) = eval ρ (t.inst x) := by
  cases j with
  | succ j => exact pi_beta (graph_small_of (d (by omega)) p) k
  | zero =>
    obtain ⟨v,e,m⟩ := holds_typed.mp k
    rw [eval_inst,e]
    exact (erase (h v m) (p v m)).symm

theorem eta (p : holds ρ (typed f (productAt j a b))) :
    eval ρ (lambdaAt j a (applyAt j f.up (.var 0))) = eval ρ f := by
  cases j with
  | succ j => exact pi_eta p
  | zero => exact (erase (impredicative ..) p).symm

theorem extensional (p : holds ρ (typed f (productAt j a b)))
    (q : holds ρ (typed g (productAt j a b)))
    (e : Under ρ a (eqv (applyAt j f.up (.var 0)) (applyAt j g.up (.var 0)))) :
    eval ρ f = eval ρ g := by
  cases j with
  | succ j => exact pi_ext p q e
  | zero => exact (holds_eqv ..).mp (irrelevant (impredicative ..) p q)

end ProofSTT.Foundation.Universe.Sorts
