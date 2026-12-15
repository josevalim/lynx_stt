import ProofSTT.Foundation.Universe.W.Recursor

/-!
The terms for the inductive type and its recursor. The free slots of
b are label, then the outer context. The free slots of s are recursive
results, children, label, then the outer context. Each recursive
definition is a quantified expression with a monotonicity theorem.
-/
namespace ProofSTT.Foundation.Universe
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)

universe u

def wLayer (a b : Term) := sumTy a.up (piTy b.under (.var 2))
def wType (a b : Term) := mu (wLayer a b)
def under3 (s : Term) := s.rename (T.liftRen (T.liftRen (T.liftRen Nat.succ)))
def subtrees (a b : Term) := piTy b.under (wType a b).up.up.up
def subresults (b : Term) := piTy b.under.up
  (.iUnion (app (.var 1) (.var 0)) (Term.fiber (.var 4) (.var 0)))
def recLayer (a b s : Term) := Term.iUnion a.up (.iUnion (subtrees a b)
  (.iUnion (subresults b) (.prod (.prod (.var 2) (.var 1)) (under3 s))))
def wGraph (a b s : Term) := mu (recLayer a b s)
def wRec (a b s t : Term) := Term.fiber (wGraph a b s) t

variable (ρ : Env.{u}) (a b s : Term) (X : Subset.{u})
  (c f g : Obj.{u})

def body (ρ : Env.{u}) (s : Term) : W.Step.{u} :=
  fun c f g => eval (push (one g) (push (one f) (push (one c) ρ))) s

theorem eval_iu (x y : Term) : eval ρ (.iUnion x y) = unionAt (eval ρ x) (family ρ y) := rfl
theorem eval_wLayer : eval (push X ρ) (wLayer a b) = W.step (eval ρ a) (family ρ b) X := by
  rw [wLayer,eval_sum,eval_up,W.step]
  apply congrArg (sums _)
  funext u
  unfold family
  rw [eval_pi,eval_under]
  rfl

theorem w_mono : MonotoneAt ρ (wLayer a b) := by
  intro X Y p; rw [eval_wLayer,eval_wLayer]; exact W.step_mono _ _ p

theorem eval_wType : eval ρ (wType a b) = W.trees (eval ρ a) (family ρ b) := by
  funext x; simp only [wType,eval_mu,eval_wLayer]; rfl

theorem eval_under3 :
    eval (push (one g) (push (one f) (push (one c) (push X ρ)))) (under3 s) =
      body ρ s c f g := by
  rw [under3,eval_rename,body]
  apply congrArg (fun σ => eval σ s)
  funext i; rcases i with _|_|_|i <;> rfl

theorem eval_subtrees :
    eval (push (one c) (push X ρ)) (subtrees a b) =
      W.children (eval ρ a) (family ρ b) c := by
  rw [subtrees,eval_pi,eval_under]
  apply congrArg (maps _); funext _
  unfold family
  rw [eval_up,eval_up,eval_up,eval_wType]; rfl

theorem eval_subresults :
    eval (push (one f) (push (one c) (push X ρ))) (subresults b) =
      W.args (family ρ b c) f (fiber X) := by
  rw [subresults,eval_pi,eval_up,eval_under,W.args]
  apply congrArg (maps _); funext y
  unfold family
  rw [eval_iu,eval_app _ (u := f) (w := y) rfl rfl]
  apply congrArg (unionAt _)
  funext t z; exact propext (eval_fiber _ _ _ rfl)

theorem eval_recLayer :
    eval (push X ρ) (recLayer a b s) = W.plane (eval ρ a) (family ρ b) (body ρ s) X := by
  rw [recLayer,eval_iu,eval_up,W.plane]
  apply congrArg (unionAt _)
  funext u; unfold family
  rw [eval_iu,eval_subtrees]
  apply congrArg (unionAt _)
  funext v; unfold family
  rw [eval_iu,eval_subresults]
  apply congrArg (unionAt _)
  funext w; unfold family
  rw [eval_prod,eval_prod,eval_under3]
  simp only [eval_var,push,product_one]

theorem rec_mono : MonotoneAt ρ (recLayer a b s) := by
  intro X Y p; rw [eval_recLayer,eval_recLayer]; exact W.plane_mono _ _ _ p

theorem eval_wGraph :
    eval ρ (wGraph a b s) = W.relation (eval ρ a) (family ρ b) (body ρ s) := by
  funext x; simp only [wGraph,eval_mu,eval_recLayer]; rfl

theorem eval_wRec {t x} (h : eval ρ t = one x) :
    eval ρ (wRec a b s t) = W.result (eval ρ a) (family ρ b) (body ρ s) x := by
  funext y; rw [wRec,eval_fiber _ _ _ h,eval_wGraph]; rfl

end ProofSTT.Foundation.Universe
