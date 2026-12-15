import ProofSTT.Foundation.Universe.Indexed.Formation

/-! Introduction, discrimination, injectivity, and inversion at a
specified index. Child membership forces the requested index. -/
namespace ProofSTT.Foundation.Universe.Indexed
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u


variable {ρ : Env.{u}} {x y a b c p q t r s f g z : Term} {v w l i j o m F G : Obj.{u}}
  {d : Decl} {k k' : Constructor} {bs : List Branch} {n : Nat} {u₀ : Term}

theorem distinct (e : k.tag ≠ k'.tag) :
    node (mark k i v) F ≠ node (mark k' j w) G :=
  fun h => e (mark_eq.mp (node_eq.mp h).1).2.1

theorem injective : node (mark k i v) F = node (mark k j w) G ↔
    i = j ∧ v = w ∧ F = G := by simp [and_assoc]

theorem member (t : Term) (ρ : Env.{u}) (d : Decl) (k : Constructor) (v i F) :
    eval ρ (d.atIndex t) (node (mark k i v) F) ↔
    eval ρ d.all (node (mark k i v) F) ∧ eval ρ t i := by
  rw [Decl.atIndex,eval_meet,indexedBy,eval_prod,eval_prod,eval_top]
  exact and_congr_right (fun _ => index_at _)

theorem local_kids (ok : d.valid n) (h : k ∈ d.constructors) (ρ : Env.{u}) (i v) :
    family ρ (k.kids d.all) v =
    children (eval ρ d.labels) (family ρ d.ports) (condition ρ d.filter) (mark k i v) := by
  rw [← local_args ok h ρ i,Decl.all,family,children_at]

theorem index_required (q : family ρ (k.kids d.all) v F) (e : applyTo F j (node (mark k' i w) G)) :
    family ρ k.arity v j ∧ eval ρ d.all (node (mark k' i w) G) ∧ condition ρ k.request v j i := by
  rw [family,Constructor.kids,eval_args] at q
  obtain ⟨p,m,s⟩ := q.result e
  unfold condition indexedBy at s
  rw [eval_prod,eval_prod,eval_top] at s
  exact ⟨p,m,(index_at _).mp s⟩

theorem introduction (ok : d.valid n) (h : k ∈ d.constructors)
    (u : eval ρ k.fields v) (e : family ρ k.result v i)
    (q : family ρ (k.kids d.all) v F) : eval ρ d.all (node (mark k i v) F) := by
  rw [Decl.all,eval_data]
  exact sup ((eval_labels ..).mpr ⟨k,h,v,u,i,e,rfl⟩) (by rwa [← local_kids ok h])

theorem casesAt (ok : d.valid n) (t : eval ρ d.all o) :
    ∃ k ∈ d.constructors, ∃ v, eval ρ k.fields v ∧ ∃ i F,
      family ρ k.result v i ∧ o = node (mark k i v) F ∧ family ρ (k.kids d.all) v F := by
  rw [Decl.all,eval_data] at t
  obtain ⟨l,F,rfl,p,q⟩ := casesOf t
  obtain ⟨k,h,v,u,i,e,rfl⟩ := (eval_labels ..).mp p
  exact ⟨k,h,v,u,i,F,e,rfl,by rw [local_kids ok h ρ i]; exact q⟩

theorem index_exists (h : Admitted ρ d u₀) (ok : d.valid n) (q : eval ρ d.all o) :
    ∃ i, eval ρ d.indices i ∧ ∀ x : Term, eval ρ (d.atIndex x) o ↔ eval ρ x i := by
  obtain ⟨k,m,v,f,i,F,l,rfl,_⟩ := casesAt ok q
  obtain ⟨j,e,r⟩ := h.result k m v f
  have t : i = j := (congrFun e i).mp l
  exact ⟨i,t.symm ▸ r,fun x => (member ..).trans ⟨And.right,fun p => ⟨q,p⟩⟩⟩

theorem disjoint (h : Admitted ρ d u₀) (ok : d.valid n) (m : eval ρ (d.atIndex x) o)
    (w : eval ρ (d.atIndex y) o) (ex : eval ρ x = one i) (ey : eval ρ y = one j) : i = j := by
  obtain ⟨l,_,p⟩ := index_exists h ok (o := o) m.1
  exact Eq.trans (Eq.symm ((congrFun ex l).mp ((p x).mp m))) ((congrFun ey l).mp ((p y).mp w))

theorem intro (h : Admitted ρ d u₀) (ok : d.valid n) (m : k ∈ d.constructors)
    (u : holds ρ (typed x k.fields)) (v : holds ρ (typed f ((k.kids d.all).inst x))) :
    holds ρ (typed (k.nodeAt x f) (d.atIndex (k.result.inst x))) := by
  obtain ⟨l,e,p⟩ := holds_typed.mp u
  obtain ⟨F,z,q⟩ := holds_typed.mp v
  obtain ⟨i,r,_⟩ := h.result k m l p
  rw [eval_inst,e] at q
  have te : eval ρ (k.result.inst x) i := by rw [eval_inst,e]; exact (congrFun r i).mpr rfl
  rw [holds_typed,Constructor.nodeAt,eval_prod,label_inst e r,z,product_one]
  exact ⟨_,rfl,(member ..).mpr ⟨introduction ok m p ((congrFun r i).mpr rfl) q,te⟩⟩

end ProofSTT.Foundation.Universe.Indexed
