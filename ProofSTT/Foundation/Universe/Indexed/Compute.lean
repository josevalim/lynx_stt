import ProofSTT.Foundation.Universe.Indexed.Syntax

/-! The dependent computation rule holds for every allowed
constructor even if its unrestricted step is ill typed. -/
namespace ProofSTT.Foundation.Universe.Indexed
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u


variable {ρ : Env.{u}} {a b s p x y t r : Term} {c f g : Obj.{u}}

theorem recursive_values (e : eval ρ x = one c) (d : eval ρ y = one f)
    (q : children (eval ρ a) (family ρ b) (condition ρ r) c f)
    (h : W.Total (trees (eval ρ a) (family ρ b) (condition ρ r)) (family ρ p)
      (W.result (eval ρ a) (family ρ b) (body ρ s)))
    (k : W.args (family ρ b c) f (W.result (eval ρ a) (family ρ b) (body ρ s)) g) :
    eval ρ (recursiveArgs a b s x y) = one g := by
  apply name_graph k
  · rw [eval_inst,e]; rfl
  intro i r
  obtain ⟨z,j⟩ := q.2 _ r
  have t := (congrFun j z).mpr rfl
  obtain ⟨v,l,_⟩ := h _ (q.result t).2.1
  obtain ⟨w,m⟩ := k.2 _ r
  obtain ⟨u,n,o⟩ := (k.result (x := i) ((congrFun m w).mpr rfl)).2
  have b₁ : u = z := (congrFun j _).mp n
  subst u
  have b₂ : w = v := (congrFun l _).mp o
  subst w
  have d₁ : eval (push (one i) ρ) (app y.up (.var 0)) = one z :=
    (eval_app _ ((eval_up ..).trans d) rfl).trans j
  funext w
  unfold family
  rw [eval_fiber _ _ _ d₁,eval_up,eval_wGraph,m]
  exact congrFun l w

theorem beta (k : ∀ c, eval ρ a c → IsSmall (family ρ b c))
    (hr : holds ρ (stepTy a b r p s)) (l : holds ρ (typed x a))
    (m : holds ρ (typed y ((args b r (data a b r)).inst x))) :
    eval ρ (wRec a b s (.prod x y)) =
      eval ρ (plug s x y (recursiveArgs a b s x y)) := by
  obtain ⟨c,e,p₁⟩ := holds_typed.mp l
  obtain ⟨f,d,q⟩ := holds_typed.mp m
  rw [eval_inst,e,children_at] at q
  have h := total k ((ready_iff ..).mp hr)
  obtain ⟨g,u,_⟩ := W.branches (k c p₁) (forgetChildren q) (fun _ _ w => h _ (q.result w).2.1)
  have z := recursive_values e d q h ((congrFun u g).mpr rfl)
  have w : eval ρ (.prod x y) = one (node c f) := by rw [eval_prod,e,d,product_one]
  rw [eval_wRec ρ _ _ _ w,eval_plug ρ s _ _ _ e d z]
  exact W.equation p₁ (forgetChildren q) u

theorem compute (k : ∀ c, eval ρ a c → IsSmall (family ρ b c))
    (hr : holds ρ (stepTy a b r p s)) (m : holds ρ (typed t (data a b r))) :
    holds ρ (typed (wRec a b s t) (p.inst t)) := by
  obtain ⟨v,e,q⟩ := holds_typed.mp m
  rw [eval_data] at q
  rw [holds_typed,eval_wRec _ _ _ _ e,eval_inst,e]
  exact total k ((ready_iff ..).mp hr) v q

theorem function (j : IsSmall (eval ρ a))
    (k : ∀ c, eval ρ a c → IsSmall (family ρ b c))
    (h : holds ρ (stepTy a b r p s)) :
    holds ρ (typed (foldFn a b r s) (piTy (data a b r) p)) := by
  rw [holds_typed,eval_pi,eval_data]
  have z := total k ((ready_iff ..).mp h)
  obtain ⟨f,e,m⟩ := W.singleton_maps ((j.w k).sub forget) z
  refine ⟨f,?_,m⟩
  apply name_graph m
  · exact eval_data ..
  intro i l
  obtain ⟨y,d,_⟩ := z _ l
  have v : maps (trees (eval ρ a) (family ρ b) (condition ρ r))
      (W.result (eval ρ a) (family ρ b) (body ρ s)) f := (congrFun e _).mpr rfl
  obtain ⟨w,q⟩ := v.2 i l
  have good := (v.result (x := i) ((congrFun q w).mpr rfl)).2
  have eq : w = y := (congrFun d w).mp good
  funext u
  rw [family,eval_fiber _ _ _ (show eval (push (one i) ρ) (.var 0) = one i from rfl),eval_up,eval_wGraph,q,eq]
  exact congrFun d u

end ProofSTT.Foundation.Universe.Indexed
