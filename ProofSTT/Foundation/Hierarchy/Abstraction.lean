import ProofSTT.Foundation.Hierarchy.Mixed

/-!
Computation and extensionality for mathematical lambda expressions.
The body is an ordinary type expression. An abstraction into a function
space must justify singleton outputs in the specified fibers.
-/
namespace ProofSTT.Foundation.Hierarchy.Mixed
open Ty Term

variable {i j k : Nat} (u : Promotion i k) (v : Promotion j k)
variable {Γ : Scope} {a b t f x : Term}

theorem valid_sum (h : a.valid Γ i) (m : b.valid (i::Γ) j) : (sum u v a b).valid Γ k :=
  Bool.and_eq_true_iff.mpr ⟨h,Bool.and_eq_true_iff.mpr
    ⟨u.valid_send (valid_here Γ i),v.valid_send m⟩⟩

theorem valid_section {r : Term} (p : r.valid Γ k) (h : a.valid Γ i) (m : b.valid (i::Γ) j) :
    (isSection u v r a b).valid Γ 0 :=
  Bool.and_eq_true_iff.mpr ⟨valid_inc p (valid_sum _ _ h m),valid_every h (valid_single
    (valid_fiber (valid_up p _) (u.valid_send (valid_here Γ i))))⟩

theorem valid_pi (h : a.valid Γ i) (m : b.valid (i::Γ) j) :
    (pi u v a b).valid Γ (k+1) := by
  have n : b.under.valid (i::k::Γ) j := by
    apply valid_rename m
    rintro (_|n) _ p <;> exact p
  exact valid_ex (valid_select (valid_section u v (valid_here Γ k) (valid_up h k) n)
    (valid_box (valid_here Γ k)))

theorem valid_lam (h : a.valid Γ i) (m : t.valid (i::Γ) j) :
    (lam u v a t).valid Γ (k+1) := valid_box (valid_sum _ _ h m)

theorem valid_app (h : f.valid Γ (k+1)) (m : x.valid Γ i) :
    (app u v f x).valid Γ j := v.valid_back (valid_apply h (u.valid_send m))

variable (ρ : Assignment) (a b t : Term)

theorem graph_eq (F : Section (eval ρ i a) (family ρ i j b))
    (out : ∀ x, family ρ i j t x.val = one (F x).val) :
    eval ρ k (sum u v a t) = graph u v F := by
  funext z; apply propext
  rw [eval_sum]
  constructor
  · rintro ⟨x,y,rfl,m,n⟩
    rw [out ⟨x,m⟩] at n
    exact ⟨⟨x,m⟩,(pair_inj ..).mpr ⟨rfl,n⟩⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,_,rfl,x.property,by rw [out]; rfl⟩

theorem intro (h : ∀ x, eval ρ i a x → ∃ y,
    family ρ i j t x = one y ∧ family ρ i j b x y) :
    eval ρ (k+1) (lam u v a t) ⊑ eval ρ (k+1) (pi u v a b) := by
  have step (x : {x // eval ρ i a x}) :
      ∃ y : {y // family ρ i j b x.val y}, family ρ i j t x.val = one y.val := by
    obtain ⟨y,e,m⟩ := h x.val x.property
    exact ⟨⟨y,m⟩,e⟩
  let F : Section (eval ρ i a) (family ρ i j b) := fun x => Classical.choose (step x)
  have out (x) : family ρ i j t x.val = one (F x).val := Classical.choose_spec (step x)
  rw [lam,eval_box,one_le,full]
  refine ⟨F,congrArg Hierarchy.box ?_⟩
  exact graph_eq u v ρ a b t F out

/-- At each input the fiber of the generated graph is exactly the
promoted body. The body can even be empty or multivalued here. -/
theorem row_sum {X : Domain i} (m : eval ρ i a X) :
    atInput (eval ρ k (sum u v a t)) (u.point X) =
    eval (add (one X) ρ) k (v.send t) := by
  funext z; apply propext
  rw [v.image]
  constructor
  · intro h
    obtain ⟨x,y,e,_,k⟩ := (eval_sum ..).mp h
    obtain ⟨l,r⟩ := (node_inj ..).mp e
    have := u.inj l
    subst x
    exact ⟨y,k,r⟩
  · rintro ⟨y,h,rfl⟩
    exact (sum_at ..).mpr ⟨m,h⟩

theorem compute {X : Domain i} (m : eval ρ i a X) (s : eval ρ i x = one X) :
    eval ρ j (app u v (lam u v a t) x) = family ρ i j t X := by
  let R := eval ρ k (sum u v a t)
  have h : eval ρ (k+1) (lam u v a t) = one (Hierarchy.box R) := rfl
  have e := (application _ _ h (u.singleton _ _ s)).trans (row_sum u v ρ a t m)
  -- The promoted fiber comes from a different assignment. Lowering
  -- depends only on the denoted set at the upper rank.
  exact (v.back_congr ρ e).trans (v.recover _ _)

theorem beta_inst (ht : t.valid (i::Γ) j) {X : Domain i} (m : eval ρ i a X)
    (s : eval ρ i x = one X) :
    eval ρ j (app u v (lam u v a t) x) = eval ρ j (t.inst x) := by
  rw [compute u v ρ a t m s,eval_inst ρ ht,s]; rfl

theorem eta {z : Domain (k+1)} (hf : eval ρ (k+1) f = one z)
    (d : eval ρ (k+1) (pi u v a b) z) :
    eval ρ (k+1) (lam u v a (app u v f.up (.var 0))) = eval ρ (k+1) f := by
  obtain ⟨F,rfl⟩ := (full ..).mp d
  let t := app u v f.up (.var 0)
  have out (x : {x // eval ρ i a x}) : family ρ i j t x.val = one (F x).val :=
    v.back_single _ _ ((application _ _
      (show eval (add (one x.val) ρ) (k+1) f.up = _ from (eval_up ..).trans hf)
      (u.singleton _ (.var 0) (by simp))).trans (graph_apply u v F x))
  rw [lam,eval_box,hf]
  apply congrArg one; apply congrArg Hierarchy.box
  exact graph_eq u v ρ a b t F out

end ProofSTT.Foundation.Hierarchy.Mixed
