import ProofSTT.Foundation.Universe.Indexed.Labels

/-! Interpretation of open arguments and branches after compiling a
declaration. These equalities apply to all environments. -/
namespace ProofSTT.Foundation.Universe.Indexed
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u


variable {ρ : Env.{u}} {x y a b c p q t r s f g z : Term} {v w l i j o m F G : Obj.{u}}
  {d : Decl} {k k' : Constructor} {bs : List Branch} {n : Nat}

theorem changed (e : ρ n = one (mark k i v)) :
    eval ρ (replaceField n n) = one v := by
  rw [replaceField,ite_eq_left rfl]
  exact proj_right (proj_right (p := .var n) e)

theorem eval_ports (ok : d.valid n) (h : k ∈ d.constructors) (ρ : Env.{u}) (i v) :
    family ρ d.ports (mark k i v) = family ρ k.arity v := by
  unfold family Decl.ports
  rw [eval_dispatch ok h (show eval (push (one (mark k i v)) ρ) (.var 0) = _ from rfl),eval_bind]
  apply congrArg (fun σ => eval σ k.arity)
  funext x
  cases x with
  | zero => exact changed (k := k) (i := i) rfl
  | succ x => rfl

theorem eval_filter (ok : d.valid n) (h : k ∈ d.constructors) (ρ : Env.{u}) (i v j) :
    condition ρ d.filter (mark k i v) j = condition ρ (indexedBy k.request) v j := by
  unfold condition Decl.filter
  rw [eval_dispatch ok h (show eval (push (one j) (push (one (mark k i v)) ρ)) (.var 1) = _
    from rfl),indexedBy,eval_prod,eval_prod,eval_bind,indexedBy,eval_prod,eval_prod,
    eval_top,eval_top]
  congr 3
  funext x
  rcases x with _|_|x
  · rfl
  · exact changed (k := k) (i := i) rfl
  · rfl

theorem eval_action (ok : d.valid n) (h : k ∈ d.constructors) (ρ : Env.{u}) (i v F G bs) :
    body ρ (d.action bs) (mark k i v) F G = body ρ (chooseBranch bs k.tag) v F G := by
  unfold body Decl.action
  rw [eval_dispatch ok h (show eval
    (push (one G) (push (one F) (push (one (mark k i v)) ρ))) (.var 2) = _ from rfl),eval_bind]
  apply congrArg (fun σ => eval σ _)
  funext x
  rcases x with _|_|_|x
  · rfl
  · rfl
  · exact changed (k := k) (i := i) rfl
  · rfl

theorem eval_constructor (e : family ρ k.result v = one i) (p : Term) (f) :
    condition ρ (k.parent p) v f = family ρ p (node (mark k i v) f) := by
  unfold condition Constructor.parent family
  rw [eval_bind]
  apply congrArg (fun σ => eval σ p)
  funext x
  cases x with
  | zero =>
    change eval _ (.prod k.label.up (.var 0)) = _
    rw [eval_prod,eval_up]
    exact (congrArg (fun a => product a (one f)) (label_at e)).trans (product_one ..)
  | succ x => rfl

theorem eval_constructorStep (e : family ρ k.result v = one i) (p : Term) (f g) :
    body ρ (k.parentStep p) v f g = family ρ p (node (mark k i v) f) := by
  unfold body Constructor.parentStep family
  rw [eval_bind]
  apply congrArg (fun σ => eval σ p)
  funext x
  cases x with
  | zero =>
    change eval _ (.prod k.label.up.up (.var 1)) = _
    rw [eval_prod,eval_up,eval_up]
    exact (congrArg (fun a => product a (one f)) (label_at e)).trans (product_one ..)
  | succ x => rfl

theorem local_args (ok : d.valid n) (h : k ∈ d.constructors) (ρ : Env.{u}) (i v t) :
    family ρ (args d.ports d.filter t) (mark k i v) = family ρ (k.kids t) v := by
  rw [family,eval_args,eval_ports ok h]
  conv => rhs; rw [family,Constructor.kids,eval_args]
  exact congrArg (maps _) (funext fun j => congrArg (Ty.meet _) (eval_filter ok h ρ i v j))

end ProofSTT.Foundation.Universe.Indexed
