import ProofSTT.Foundation.Universe.Indexed.Constructors

/-! Local induction hypotheses and local equations suffice for the
whole family, even when recursive subtrees change index. -/
namespace ProofSTT.Foundation.Universe.Indexed
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u


variable {ρ : Env.{u}} {x y a b c p q t r s f g z : Term} {v w l i j o m F G : Obj.{u}}
  {d : Decl} {k k' : Constructor} {bs : List Branch} {n : Nat} {u₀ : Term}

theorem inductionOn (h : Admitted ρ d u₀) (ok : d.valid n)
    (steps : ∀ k ∈ d.constructors, holds ρ (d.caseGoal p k)) : holds ρ (every d.all p) := by
  rw [holds_every,Decl.all,eval_data]
  intro X e
  apply induction _ e
  intro l f m z ih
  obtain ⟨k,w,v,q,i,r,rfl⟩ := (eval_labels ..).mp m
  obtain ⟨j,u,_⟩ := h.result k w v q
  have ij : i = j := (congrFun u _).mp r
  subst j
  have g : family ρ (k.kids (refineBy d.all p)) v f := by
    rw [← local_args ok w ρ i,family,eval_args]
    apply z.retype
    intro b y l
    obtain ⟨_,m',c'⟩ := z.result l
    refine ⟨(eval_refine ..).mpr ⟨?_,ih b y l⟩,c'⟩
    rwa [Decl.all,eval_data]
  have z₁ := (holds_every ..).mp ((holds_every ..).mp (steps k w) _ q) f g
  exact (congrFun (eval_constructor u p f) _).mp z₁

theorem step (h : Admitted ρ d u₀) (ok : d.valid n)
    (steps : ∀ k ∈ d.constructors, holds ρ (d.stepGoal p bs k)) :
    holds ρ (stepTy d.labels d.ports d.filter p (d.action bs)) := by
  rw [ready_iff]
  intro l f g m z t
  obtain ⟨k,w,v,q,i,r,rfl⟩ := (eval_labels ..).mp m
  obtain ⟨j,u,_⟩ := h.result k w v q
  have ij : i = j := (congrFun u _).mp r
  subst j
  rw [eval_ports ok w] at t
  rw [← local_kids ok w] at z
  have d₁ := (holds_every ..).mp ((holds_every ..).mp (steps k w) _ q) _ z
  have v₁ := (holds_every ..).mp d₁
  rw [eval_answers] at v₁
  obtain ⟨y,e,b⟩ := holds_typed.mp (v₁ _ t)
  rw [eval_action ok w]
  exact ⟨_,e,(congrFun (eval_constructorStep u p f g) y).mp b⟩

theorem computeAt (h : Admitted ρ d u₀) (ok : d.valid n)
    (steps : ∀ k ∈ d.constructors, holds ρ (d.stepGoal p bs k))
    (l : holds ρ (typed t d.all)) : holds ρ (typed (d.run bs t) (p.inst t)) :=
  compute (fun l v => (h.ports ok l v).small) (step h ok steps) l

theorem asFunction (h : Admitted ρ d u₀) (ok : d.valid n)
    (steps : ∀ k ∈ d.constructors, holds ρ (d.stepGoal p bs k)) :
    holds ρ (typed (d.recursor bs) (piTy d.all p)) :=
  function h.labels.small (fun l v => (h.ports ok l v).small) (step h ok steps)

end ProofSTT.Foundation.Universe.Indexed
