import ProofSTT.Foundation.Hierarchy.FunctionRanks.Graph

/-! Obtain both directions of the definable injection. Leastness
excludes extraneous graph entries. Structural induction over a value
gives the reverse containment, including every subset at every leaf. -/
namespace ProofSTT.Foundation.Hierarchy.FunctionRanks
open Term Ty

variable (k : Nat) (ρ : Assignment)

theorem graph_closed : eval (add (graph k) ρ) (k+1) (layer k) ⊑ graph k := by
  intro z h
  rw [layer,eval_join,leaf_eval,eval_iUnion,eval_var,add_here] at h
  rcases h with ⟨A,rfl⟩|⟨l,⟨x,rfl⟩,h⟩
  · exact ⟨.box A,rfl⟩
  rw [eval_iUnion,eval_var,add_next,add_here] at h
  obtain ⟨r,⟨y,rfl⟩,h⟩ := h
  rw [branch_eval k _ (x := x) (y := y) (by simp) (by simp)] at h
  exact ⟨.pair x y,h⟩

theorem graph_least {X : SetAt (k+1)} (h : eval (add X ρ) (k+1) (layer k) ⊑ X) :
    graph k ⊑ X := by
  rintro _ ⟨x,rfl⟩
  change Tier (Domain k) at x
  induction x with
  | box A =>
    apply h
    exact Or.inl ((leaf_eval ..).mpr ⟨A,rfl⟩)
  | pair x y l r =>
    apply h
    rw [layer,eval_join,eval_iUnion,eval_var,add_here]
    refine Or.inr ⟨row k x,l,?_⟩
    rw [eval_iUnion,eval_var,add_next,add_here]
    refine ⟨row k y,r,?_⟩
    rw [branch_eval k _ (x := x) (y := y) (by simp) (by simp)]
    rfl

theorem eval_table : eval ρ (k+1) (table k) = graph k := by
  apply Ty.ext (least ρ (graph_closed k ρ))
  intro z h
  exact (eval_mu ..).mpr (fun _ s => graph_least k ρ s _ h)

theorem member (x y : Domain (k+1)) :
    eval ρ (k+1) (table k) (node (k+1) x y) ↔ y = Hierarchy.box (tree k x) := by
  rw [eval_table]
  constructor
  · rintro ⟨z,e⟩
    obtain ⟨rfl,h⟩ := (node_inj ..).mp e
    exact h
  · rintro rfl; exact ⟨x,rfl⟩

def flatten (x : Term) := decodeSet k (fiber (k+1) (table k) x)

def expand (a : Term) := collect (k+1)
  (inc (k+1) (.prod (.var 0) (.box a.up)) (table k))

variable {Γ : Scope} {a x : Term} {v : Domain (k+1)}

theorem valid_flatten (h : x.valid Γ (k+1)) : (flatten k x).valid Γ k :=
  valid_decode (valid_fiber (valid k Γ) h)

theorem valid_expand (h : a.valid Γ k) : (expand k a).valid Γ (k+1) :=
  valid_collect (valid_inc (valid_prod (valid_here ..) (valid_box (valid_up h _))) (valid k _))

theorem eval_flatten (h : eval ρ (k+1) x = one v) : eval ρ k (flatten k x) = tree k v := by
  have t : eval ρ (k+1) (fiber (k+1) (table k) x) = one (Hierarchy.box (tree k v)) := by
    funext y
    rw [eval_fiber _ _ _ _ _ h,member]
    rfl
  rw [flatten,eval_decode,t]; exact union_one _

theorem eval_expand (w : Domain (k+1)) : eval ρ (k+1) (expand k a) w ↔ eval ρ k a = tree k w := by
  rw [expand,eval_collect,holds_inc,eval_prod,eval_var,add_here,eval_box,eval_up,
    product_one (i := k+1),one_le,member,box_eq]

theorem expand_one (h : eval ρ k a = tree k v) : eval ρ (k+1) (expand k a) = one v := by
  funext w
  rw [eval_expand,h]
  exact propext ⟨fun e => tree_inj k e.symm,by rintro rfl; rfl⟩

theorem round_trip (h : eval ρ (k+1) x = one v) :
    eval ρ (k+1) (expand k (flatten k x)) = one v :=
  expand_one k ρ (eval_flatten k ρ h)

end ProofSTT.Foundation.Hierarchy.FunctionRanks
