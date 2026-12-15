import ProofSTT.Foundation.Universe.W.Example

/-! A closed computation on the fan. Following the zeroth edge at
each node terminates on every well-founded tree, including the fan. -/
namespace ProofSTT.Foundation.Universe.W.Fan

open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
universe u

def chooseStep := Term.join
  (select (inc (.var 2) truth) truth)
  (select (inc (.var 2) tag) (.prod truth (app (.var 0) truth)))

def depth (t : Term) := wRec shape arity chooseStep t
def left := depth term

theorem step_valid : chooseStep.valid 3 := by decide +kernel
theorem left_valid : left.valid 0 := rec_valid rfl (by decide +kernel) step_valid term_valid

variable (ρ : Env.{u}) {a f g : Obj.{u}}

theorem step_leaf : body ρ chooseStep (num 0) f g = one (num 0) := by
  funext y
  have a : runtime.{u} .nil ≠ runtime (.atom "branch") := label_ne
  simp [body,chooseStep,eval_join,join,eval_select,holds_inc,eval_var,push,one_le,
    eval_truth,one,tag,eval_lit,a,num_zero]

theorem step_branch : body ρ chooseStep label f g =
    product (one (num 0)) (applyTo g (num 0)) := by
  funext y
  have e : eval (push (one g) (push (one f) (push (one label) ρ))) (app (.var 0) truth) =
      applyTo g (num 0) := eval_app _ rfl rfl
  have a : label.{u} ≠ runtime .nil := label_ne.symm
  have eq (σ : Env.{u}) : eval σ tag = one label := rfl
  simp [body,chooseStep,eval_join,join,eval_select,holds_inc,eval_var,push,one_le,
    eval_truth,one,eq,a,eval_prod,e,num_zero]

theorem ready : Ready labels slots (fun _ => numerals) (body ρ chooseStep) := by
  intro a f g p _ m
  rcases p with rfl|rfl
  · exact ⟨_,step_leaf ρ,num_in 0⟩
  · have z : slots label (num.{u} 0) := ⟨rfl,num_in 0⟩
    obtain ⟨y,e⟩ := m.2 _ z
    obtain ⟨_,_,n,rfl⟩ := (m.result (x := num 0) ((congrFun e y).mpr rfl)).2
    exact ⟨_,by rw [step_branch,e,product_one]; rfl,num_in (n+1)⟩

abbrev count (ρ : Env.{u}) := result labels slots (body ρ chooseStep)

theorem well_typed : Total Forest (fun _ => numerals) (count ρ) :=
  total (fun x _ => (slots_in codes_closed x).small) (ready ρ)

theorem zero : count ρ leaf = one (num 0) := by
  obtain ⟨p,q⟩ := sup_iff.mp leaf_in.{u}
  obtain ⟨g,e,_⟩ := branches (slots_in codes_closed _).small q
    (fun _ _ h => well_typed ρ _ (q.result h).2)
  exact (equation p q e).trans (step_leaf ρ)

theorem next {v : Nat → Obj.{u}} (p : ∀ i, Forest (v i)) :
    count ρ (branch v) = product (one (num 0)) (count ρ (v 0)) := by
  obtain ⟨a,q⟩ := sup_iff.mp (branch_in p)
  obtain ⟨g,e,_⟩ := branches (slots_in codes_closed _).small q
    (fun _ _ h => well_typed ρ _ (q.result h).2)
  have m : args (slots label) (rows_small v).code (count ρ) g := (congrFun e g).mpr rfl
  obtain ⟨y,ey⟩ := m.2 (num 0) ⟨rfl,num_in 0⟩
  obtain ⟨z,k,d⟩ := (m.result (x := num 0) ((congrFun ey y).mpr rfl)).2
  rw [call] at k
  change z = v 0 at k; subst z
  obtain ⟨j,r,_⟩ := well_typed ρ _ (p 0)
  have t : y = j := (congrFun r y).mp d
  exact (equation a q e).trans ((step_branch ρ).trans (by rw [ey,t,r]))

theorem finite_depth (i) : count ρ (finite i) = one (num i) := by
  induction i with
  | zero => exact zero ρ
  | succ i ih =>
    rw [finite,next ρ (fun _ => finite_in _),ih,product_one]; rfl

theorem depth_eq {t x} (p : eval ρ t = one x) : eval ρ (depth t) = count ρ x := by
  rw [depth,eval_wRec ρ _ _ _ p,shape_eq,arity_eq]

theorem computed : eval ρ left = one (num 1) := by
  rw [left,depth_eq ρ (term_eq ρ),fan,next ρ finite_in,finite_depth,product_one]
  rfl

end ProofSTT.Foundation.Universe.W.Fan
