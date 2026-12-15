import ProofSTT.Foundation.Hierarchy.Maps

/-!
Dependent pairs between different ranks. Projections are comprehensions:
a candidate is a component if its promoted singleton matches the
corresponding part of a pair in the argument. On a singleton dependent
pair they return the original, unpromoted components.
-/
namespace ProofSTT.Foundation.Hierarchy.Mixed
open Ty Term

variable {i j k : Nat} (u : Promotion i k) (v : Promotion j k)

def pack (x y : Term) := Term.prod (u.send x) (v.send y)
def first (p : Term) := collect i (squash k (.meet p.up (.prod (u.send (.var 0)) top)))
def second (p : Term) := collect j (squash k (.meet p.up (.prod top (v.send (.var 0)))))

variable {Γ : Scope} {a b p x y : Term}

theorem valid_pack (l : x.valid Γ i) (r : y.valid Γ j) : (pack u v x y).valid Γ k :=
  Bool.and_eq_true_iff.mpr ⟨u.valid_send l,v.valid_send r⟩

theorem valid_first (h : p.valid Γ k) : (first u p).valid Γ i := by
  apply valid_collect
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨valid_up h i,
    Bool.and_eq_true_iff.mpr ⟨u.valid_send (valid_here Γ i),rfl⟩⟩,rfl⟩

theorem valid_second (h : p.valid Γ k) : (second v p).valid Γ j := by
  apply valid_collect
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨valid_up h j,
    Bool.and_eq_true_iff.mpr ⟨rfl,v.valid_send (valid_here Γ j)⟩⟩,rfl⟩

variable (ρ : Assignment) {X : Domain i} {Y : Domain j}

theorem eval_pack (hx : eval ρ i x = one X) (hy : eval ρ j y = one Y) :
    eval ρ k (pack u v x y) = one (pair u v X Y) := by
  rw [pack,eval_prod,u.singleton _ _ hx,v.singleton _ _ hy,product_one]; rfl

theorem eval_first (h : eval ρ k p = one (pair u v X Y)) :
    eval ρ i (first u p) = one X := by
  funext z; apply propext
  have t := u.singleton (add (one z) ρ) (.var 0) (x := z) (by simp)
  have e : u.point X = u.point z ↔ z = X :=
    ⟨fun h => (u.inj h).symm,fun h => congrArg u.point h.symm⟩
  simp [first,h,pair,t,one,at_node,e]

theorem eval_second (h : eval ρ k p = one (pair u v X Y)) :
    eval ρ j (second v p) = one Y := by
  funext z; apply propext
  have t := v.singleton (add (one z) ρ) (.var 0) (x := z) (by simp)
  have e : v.point Y = v.point z ↔ z = Y :=
    ⟨fun h => (v.inj h).symm,fun h => congrArg v.point h.symm⟩
  simp [second,h,pair,t,one,at_node,e]

theorem pair_beta (hx : eval ρ i x = one X) (hy : eval ρ j y = one Y) :
    eval ρ i (first u (pack u v x y)) = eval ρ i x ∧
    eval ρ j (second v (pack u v x y)) = eval ρ j y :=
  let e := eval_pack u v ρ hx hy
  ⟨(eval_first u v ρ e).trans hx.symm,(eval_second u v ρ e).trans hy.symm⟩

theorem pair_intro (hb : b.valid (i::Γ) j) (l : holds ρ (typed i x a))
    (r : holds ρ (typed j y (b.inst x))) :
    holds ρ (typed k (pack u v x y) (sum u v a b)) := by
  obtain ⟨X,hx,m⟩ := (holds_typed ..).mp l
  obtain ⟨Y,hy,n⟩ := (holds_typed ..).mp r
  rw [eval_inst _ hb,hx] at n
  exact (holds_typed ..).mpr ⟨_,eval_pack u v ρ hx hy,(sum_at ..).mpr ⟨m,n⟩⟩

theorem pair_elim (hb : b.valid (i::Γ) j) (s : holds ρ (typed k p (sum u v a b))) :
    holds ρ (typed i (first u p) a) ∧ holds ρ (typed j (second v p) (b.inst (first u p))) := by
  obtain ⟨z,h,m⟩ := (holds_typed ..).mp s
  obtain ⟨X,Y,rfl,l,r⟩ := (eval_sum ..).mp m
  have hx := eval_first u v ρ h
  exact ⟨(holds_typed ..).mpr ⟨_,hx,l⟩,
    (holds_typed ..).mpr ⟨_,eval_second u v ρ h,by rw [eval_inst _ hb,hx]; exact r⟩⟩

theorem pair_eta (s : holds ρ (typed k p (sum u v a b))) :
    eval ρ k (pack u v (first u p) (second v p)) = eval ρ k p := by
  obtain ⟨z,h,m⟩ := (holds_typed ..).mp s
  obtain ⟨X,Y,rfl,_⟩ := (eval_sum ..).mp m
  exact (eval_pack u v ρ (eval_first u v ρ h) (eval_second u v ρ h)).trans h.symm

theorem pair_ext {q : Term} (s : holds ρ (typed k p (sum u v a b)))
    (t : holds ρ (typed k q (sum u v a b))) :
    eval ρ k p = eval ρ k q ↔ eval ρ i (first u p) = eval ρ i (first u q) ∧
      eval ρ j (second v p) = eval ρ j (second v q) := by
  obtain ⟨z,h,m⟩ := (holds_typed ..).mp s
  obtain ⟨w,d,n⟩ := (holds_typed ..).mp t
  obtain ⟨X,Y,rfl,_⟩ := (eval_sum ..).mp m
  obtain ⟨U,V,rfl,_⟩ := (eval_sum ..).mp n
  have inj {α : Type} (x y : α) : one x = one y ↔ x = y :=
    ⟨fun e => show one y x by rw [← e]; rfl,congrArg one⟩
  rw [h,d,eval_first u v ρ h,eval_first u v ρ d,eval_second u v ρ h,eval_second u v ρ d,
    inj,inj,inj,pair_inj]

end ProofSTT.Foundation.Hierarchy.Mixed
