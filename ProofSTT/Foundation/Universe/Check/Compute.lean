import ProofSTT.Foundation.Universe.Check.Branches

/-!
Substituting the graph of recursive calls in the step body gives the
computation rule for a constructor. Its premises are all expressed in
the same algebra as its conclusion.
-/
namespace ProofSTT.Foundation.Universe
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u

variable {ρ : Env.{u}} {a b s p x y t : Term} {c f g : Obj.{u}}
  {A : Subset.{u}} {B : Obj.{u} → Subset.{u}}

theorem name_graph (h : maps A B g)
    (u : eval ρ a = A) (v : ∀ i, A i → family ρ t i = applyTo g i) :
    eval ρ (lam a t) = one g := by
  rw [eval_lam,u]
  suffices e : sums A (family ρ t) = contents g by
    rw [e]; exact boxed (box_contents h.code)
  apply Ty.ext
  · intro z k
    obtain ⟨i,j,rfl,m,n⟩ := sums_iff.mp k
    exact (congrFun (v _ m) j).mp n
  · intro z k
    obtain ⟨i,j,rfl,m,_⟩ := sums_iff.mp (h.typed _ k)
    exact sums_at.mpr ⟨m,(congrFun (v _ m) j).mpr k⟩

theorem actual_args (e : eval ρ x = one c) (d : eval ρ y = one f)
    (q : W.children (eval ρ a) (family ρ b) c f)
    (h : W.Total (W.trees (eval ρ a) (family ρ b)) (family ρ p)
      (W.result (eval ρ a) (family ρ b) (body ρ s)))
    (k : W.args (family ρ b c) f (W.result (eval ρ a) (family ρ b) (body ρ s)) g) :
    eval ρ (recursiveArgs a b s x y) = one g := by
  apply name_graph k
  · rw [eval_inst,e]; rfl
  intro i r
  obtain ⟨z,j⟩ := q.2 _ r
  have t := (congrFun j z).mpr rfl
  obtain ⟨v,l,_⟩ := h _ (q.result t).2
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

theorem tree_beta (k : ∀ c, eval ρ a c → IsSmall (family ρ b c))
    (r : holds ρ (hasStep a b p s)) (l : holds ρ (typed x a))
    (m : holds ρ (typed y ((kids b (wType a b)).inst x))) :
    eval ρ (wRec a b s (.prod x y)) =
      eval ρ (plug s x y (recursiveArgs a b s x y)) := by
  obtain ⟨c,e,p₁⟩ := holds_typed.mp l
  obtain ⟨f,d,q⟩ := holds_typed.mp m
  rw [eval_inst,e,kids_at] at q
  have h := W.total k ((step_iff ..).mp r)
  obtain ⟨g,u,_⟩ := W.branches (k c p₁) q (fun _ _ w => h _ (q.result w).2)
  have z := actual_args e d q h ((congrFun u g).mpr rfl)
  have w : eval ρ (.prod x y) = one (node c f) := by rw [eval_prod,e,d,product_one]
  rw [eval_wRec ρ _ _ _ w,eval_plug ρ s _ _ _ e d z]
  exact W.equation p₁ q u

theorem tree_compute (k : ∀ c, eval ρ a c → IsSmall (family ρ b c))
    (r : holds ρ (hasStep a b p s)) (m : holds ρ (typed t (wType a b))) :
    holds ρ (typed (wRec a b s t) (p.inst t)) := by
  obtain ⟨v,e,q⟩ := holds_typed.mp m
  rw [eval_wType] at q
  rw [holds_typed,eval_wRec _ _ _ _ e,eval_inst,e]
  exact W.total k ((step_iff ..).mp r) v q

theorem tree_function (j : IsSmall (eval ρ a))
    (k : ∀ c, eval ρ a c → IsSmall (family ρ b c))
    (r : holds ρ (hasStep a b p s)) :
    holds ρ (typed (.box (wGraph a b s)) (piTy (wType a b) p)) := by
  rw [holds_typed,eval_box,eval_wGraph,eval_pi,eval_wType]
  have z := (step_iff ..).mp r
  exact ⟨_,boxed (W.graph_small j k z).witness,W.function j k z⟩

end ProofSTT.Foundation.Universe
