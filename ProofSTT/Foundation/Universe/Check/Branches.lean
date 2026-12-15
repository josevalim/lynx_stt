import ProofSTT.Foundation.Universe.Check.Data

/-!
Types of the inputs to a W-recursion step. All substitutions here are
capture-avoiding replacements of syntactic variables.
-/
namespace ProofSTT.Foundation.Universe
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u

def kids (b t : Term) := piTy b t.up.up
def answers (b p : Term) :=
  piTy b.up (.iUnion (app (.var 1) (.var 0)) p.under.under.under)
def atParent (p : Term) :=
  p.bind (Foundation.push (.prod (.var 2) (.var 1)) (fun i => .var (i+3)))
def atNode (p : Term) :=
  p.bind (Foundation.push (.prod (.var 1) (.var 0)) (fun i => .var (i+2)))
def plug (s x f g : Term) :=
  s.bind (Foundation.push g (Foundation.push f (Foundation.push x Term.var)))

def hasStep (a b p s : Term) := every a (every (kids b (wType a b))
  (every (answers b p) (typed s (atParent p))))
def recursiveArgs (a b s x f : Term) := lam (b.inst x)
  (Term.fiber (wGraph a b s).up (app f.up (.var 0)))

variable (ρ : Env.{u}) (a b p s t : Term) (c f g : Obj.{u})

theorem eval_kids : eval (push (one c) ρ) (kids b t) =
    maps (family ρ b c) (fun _ => eval ρ t) := by
  rw [kids,eval_pi]
  apply congrArg (maps _); funext y
  unfold family; rw [eval_up,eval_up]

theorem kids_at :
    eval (push (one c) ρ) (kids b (wType a b)) =
      W.children (eval ρ a) (family ρ b) c := by rw [eval_kids,eval_wType]

theorem eval_answers :
    eval (push (one f) (push (one c) ρ)) (answers b p) =
      W.args (family ρ b c) f (family ρ p) := by
  rw [answers,eval_pi,eval_up,W.args]
  apply congrArg (maps _); funext y
  unfold family
  rw [eval_iu,eval_app _ (u := f) (w := y) rfl rfl]
  apply congrArg (unionAt _)
  funext z; unfold family; rw [eval_under,eval_under,eval_under]

theorem eval_atParent : body ρ (atParent p) c f g = family ρ p (node c f) := by
  unfold body atParent family
  rw [eval_bind]
  apply congrArg (fun σ => eval σ p)
  funext i
  cases i with
  | zero => exact product_one _ _
  | succ i => rfl

theorem eval_atNode :
    eval (push (one f) (push (one c) ρ)) (atNode p) = family ρ p (node c f) := by
  unfold atNode family
  rw [eval_bind]
  apply congrArg (fun σ => eval σ p)
  funext i
  cases i with
  | zero => exact product_one _ _
  | succ i => rfl

theorem eval_plug {x y z}
    (l : eval ρ x = one c) (m : eval ρ y = one f) (n : eval ρ z = one g) :
    eval ρ (plug s x y z) = body ρ s c f g := by
  unfold plug body
  rw [eval_bind]
  apply congrArg (fun σ => eval σ s)
  funext i; rcases i with _|_|_|i <;> first | rfl | assumption

theorem step_iff : holds ρ (hasStep a b p s) ↔
    W.Ready (eval ρ a) (family ρ b) (family ρ p) (body ρ s) := by
  simp only [hasStep,holds_every,kids_at,eval_answers,holds_typed]
  constructor
  · intro k a f g z u v
    obtain ⟨y,d,t⟩ := k a z f u g v
    exact ⟨y,d,(congrFun (eval_atParent ρ p a f g) _).mp t⟩
  · intro k a z f u g v
    obtain ⟨y,d,t⟩ := k a f g z u v
    exact ⟨y,d,(congrFun (eval_atParent ρ p a f g) _).mpr t⟩

end ProofSTT.Foundation.Universe
