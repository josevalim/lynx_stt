import ProofSTT.Foundation.Universe.Indexed.Recursion

/-! All expressions use the original grammar. In the branch restriction
c, slot zero is a position and slot one is the label. -/
namespace ProofSTT.Foundation.Universe.Indexed
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u

variable {ρ : Env.{u}} {x y a b c d p q t r s f g z : Term}
  {A B U : Subset.{u}} {v w l o : Obj.{u}} {i j k n : Nat}

def under2 (c : Term) := c.rename (T.liftRen (T.liftRen Nat.succ))
def condition (ρ : Env.{u}) (c : Term) (l i : Obj.{u}) :=
  eval (push (one i) (push (one l) ρ)) c
def args (b c t : Term) := piTy b (.meet t.up.up c)
def layerTy (a b c : Term) := sumTy a.up (piTy b.under (.meet (.var 2) (under2 c)))
def data (a b c : Term) := mu (layerTy a b c)
def stepTy (a b c p s : Term) := every a (every (args b c (data a b c))
  (every (answers b p) (typed s (atParent p))))
def foldFn (a b c s : Term) := lam (data a b c)
  (Term.fiber (wGraph a b s).up (.var 0))

theorem eval_under2 (ρ : Env.{u}) (X Y Z : Subset.{u}) (t : Term) :
    eval (push X (push Y (push Z ρ))) (under2 t) = eval (push X (push Y ρ)) t := by
  rw [under2,eval_rename]
  exact congrArg (fun σ => eval σ t) (funext fun i => by rcases i with _|_|i <;> rfl)

theorem eval_layer (ρ : Env.{u}) (a b c : Term) (X : Subset.{u}) :
    eval (push X ρ) (layerTy a b c) = layer (eval ρ a) (family ρ b) (condition ρ c) X := by
  rw [layerTy,eval_sum,eval_up,layer]
  apply congrArg (sums _)
  funext l
  unfold family
  rw [eval_pi,eval_under]
  apply congrArg (maps _); funext i
  rw [family,eval_meet,eval_under2]
  rfl

theorem monotone (ρ : Env.{u}) (a b c) : MonotoneAt ρ (layerTy a b c) := by
  intro X Y p; rw [eval_layer,eval_layer]; exact mono _ _ _ p

theorem eval_data (ρ : Env.{u}) (a b c) :
    eval ρ (data a b c) = trees (eval ρ a) (family ρ b) (condition ρ c) := by
  funext x; simp only [data,eval_mu,eval_layer]; rfl

theorem eval_args (ρ : Env.{u}) (b c t : Term) (l) :
    eval (push (one l) ρ) (args b c t) =
      maps (family ρ b l) (fun i => eval ρ t ⋒ condition ρ c l i) := by
  rw [args,eval_pi]
  apply congrArg (maps _); funext i
  unfold family; rw [eval_meet,eval_up,eval_up]; rfl

theorem children_at (ρ : Env.{u}) (a b c : Term) (l) :
    eval (push (one l) ρ) (args b c (data a b c)) =
      children (eval ρ a) (family ρ b) (condition ρ c) l := by
  rw [eval_args,eval_data]

theorem unfold_at (ρ : Env.{u}) (a b c : Term) :
    eval ρ (data a b c) = eval ρ (sumTy a (args b c (data a b c))) := by
  rw [eval_data,eval_sum,trees,← (op (eval ρ a) (family ρ b) (condition ρ c)).fixed]
  exact congrArg (sums (eval ρ a)) (funext (children_at ρ a b c)).symm

theorem ready_iff (ρ : Env.{u}) (a b c p s : Term) : holds ρ (stepTy a b c p s) ↔
    Ready (eval ρ a) (family ρ b) (condition ρ c) (family ρ p) (body ρ s) := by
  simp only [stepTy,holds_every,children_at,eval_answers,holds_typed]
  constructor
  · intro k a f g z u v
    obtain ⟨y,d,t⟩ := k a z f u g v
    exact ⟨y,d,(congrFun (eval_atParent ρ p a f g) _).mp t⟩
  · intro k a z f u g v
    obtain ⟨y,d,t⟩ := k a f g z u v
    exact ⟨y,d,(congrFun (eval_atParent ρ p a f g) _).mpr t⟩

end ProofSTT.Foundation.Universe.Indexed
