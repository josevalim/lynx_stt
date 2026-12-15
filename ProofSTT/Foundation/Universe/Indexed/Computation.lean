import ProofSTT.Foundation.Universe.Indexed.Elimination

/-! The equation for a particular constructor uses its own arity and
its own branch, including the graph of all recursive calls. -/
namespace ProofSTT.Foundation.Universe.Indexed
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u


variable {ρ : Env.{u}} {x y a b c p q t r s f g z : Term} {v w l i j o m F G : Obj.{u}}
  {d : Decl} {k k' : Constructor} {bs : List Branch} {n : Nat} {u₀ : Term}

theorem betaAt (h : Admitted ρ d u₀) (ok : d.valid n) (m : k ∈ d.constructors)
    (steps : ∀ k ∈ d.constructors, holds ρ (d.stepGoal p bs k))
    (u : holds ρ (typed x k.fields)) (v : holds ρ (typed f ((k.kids d.all).inst x))) :
    holds ρ (eqv (d.run bs (k.nodeAt x f)) (d.computeRHS bs k x f)) := by
  obtain ⟨l,e,h₁⟩ := holds_typed.mp u
  obtain ⟨F,z,q⟩ := holds_typed.mp v
  obtain ⟨i,r,_⟩ := h.result k m l h₁
  rw [eval_inst,e] at q
  have lab := label_inst e r
  have w : eval ρ d.labels (mark k i l) :=
    (eval_labels ..).mpr ⟨k,m,l,h₁,i,(congrFun r i).mpr rfl,rfl⟩
  have kids : children (eval ρ d.labels) (family ρ d.ports) (condition ρ d.filter)
      (mark k i l) F := by rw [← local_kids ok m]; exact q
  have ready := (ready_iff ..).mp (step h ok steps)
  have th := total (fun l h₁ => (h.ports ok l h₁).small) ready
  obtain ⟨g,b,_⟩ := W.branches (h.ports ok _ w).small (forgetChildren kids)
    (fun _ _ w => th _ (kids.result w).2.1)
  have val := recursive_values lab z kids th ((congrFun b g).mpr rfl)
  have eq : eval ρ (k.arity.inst x) = eval ρ (d.ports.inst (k.label.inst x)) := by
    rw [eval_inst,e,eval_inst,lab]
    exact (eval_ports ok m ρ i l).symm
  have vz : eval ρ (lam (k.arity.inst x) (Term.fiber (wGraph d.labels d.ports
      (d.action bs)).up (app f.up (.var 0)))) = one g := by
    unfold recursiveArgs at val
    rw [eval_lam,eq]
    rwa [eval_lam] at val
  have point : eval ρ (k.nodeAt x f) = one (node (mark k i l) F) := by
    rw [Constructor.nodeAt,eval_prod,lab,z,product_one]
  rw [holds_eqv,Decl.run,eval_wRec _ _ _ _ point,W.equation w (forgetChildren kids) b,
      eval_action ok m,Decl.computeRHS,eval_plug _ _ _ _ _ e z vz]

/-- Recover the index as data. The left projection uses the same
pair operations as ordinary dependent sums. -/
def indexOf (t : Term) := projL (projL t)

theorem readIndex (h : Admitted ρ d u₀) (ok : d.valid n)
    (u : holds ρ (typed t d.all)) : holds ρ (typed (indexOf t) d.indices) := by
  obtain ⟨o,e,q⟩ := holds_typed.mp u
  obtain ⟨k,m,v,g,i,F,l,rfl,_⟩ := casesAt ok q
  obtain ⟨j,r,w⟩ := h.result k m v g
  have ij : i = j := (congrFun r i).mp l
  exact holds_typed.mpr ⟨i,proj_left (proj_left e),ij.symm ▸ w⟩

theorem atIndex_eq (ok : d.valid n) (u : holds ρ (typed t (d.atIndex x)))
    (v : holds ρ (single x)) : holds ρ (eqv (indexOf t) x) := by
  obtain ⟨o,e,q⟩ := holds_typed.mp u
  obtain ⟨k,_,w,_,i,F,_,rfl,_⟩ := casesAt ok (o := o) q.1
  obtain ⟨j,r⟩ := (holds_single ..).mp v
  have ij : i = j := (congrFun r i).mp ((member ..).mp q).2
  exact (holds_eqv ..).mpr ((proj_left (proj_left e)).trans (by rw [r,ij]))

end ProofSTT.Foundation.Universe.Indexed
