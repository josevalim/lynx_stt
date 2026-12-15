import ProofSTT.Foundation.Hierarchy.Relations

/-!
The connection between the two kinds of functions. A closure realizing a
mathematical function must be total on its domain and have its exact graph
there. The last theorem gives a definable total relation without any realizer.
-/
namespace ProofSTT.Foundation.Hierarchy

open Ty
namespace Term

def total (a b : Term) := diff (arr a b) (iUnion 0 a (.arr (.var 0) .bot))
def returns (f x y : Term) := inc 0 f (total x y)
def resultOf (f x : Term) := collect 0 (returns f.up x.up (.var 0))
def observed (f a : Term) := sigma 0 a (resultOf f.up (.var 0))
def asMap (f a : Term) := box (observed f a)
def realizes (f a r : Term) := meet (inc 0 f (total a top)) (eqv 1 (asMap f a) r)

variable (ρ : Assignment) (a b : Term) {f x y r : Term} {F X Y : Val}

@[simp] theorem eval_arr : eval ρ 0 (.arr a b) = ordinary (eval ρ 0 a) (eval ρ 0 b) := rfl
@[simp] theorem eval_total : eval ρ 0 (total a b) = (eval ρ 0 a ⇛ eval ρ 0 b) := by
  unfold total diff
  rw [eval,eval_arr,eval,eval]
  simp only [eval_arr,eval_var,add_here,eval_bot]
  exact ordinary.refine _ _

theorem returns_iff (hf : eval ρ 0 f = one F) (hx : eval ρ 0 x = one X)
    (hy : eval ρ 0 y = one Y) : holds ρ (returns f x y) ↔ (Cmd.call F X).Runs Y := by
  rw [returns,holds_inc,eval_total,hf,hx,hy,one_le]
  constructor
  · intro h
    obtain ⟨_,u,rfl⟩ := h.2 X rfl
    exact u
  · intro u; exact ⟨ordinary.success_callable u,by rintro _ rfl; exact ⟨Y,u,rfl⟩⟩

theorem result_iff (hf : eval ρ 0 f = one F) (hx : eval ρ 0 x = one X) (v : Val) :
    eval ρ 0 (resultOf f x) v ↔ (Cmd.call F X).Runs v := by
  rw [resultOf,eval_collect]
  exact returns_iff _ ((eval_up ..).trans hf) ((eval_up ..).trans hx) (by simp)

theorem observed_iff (hf : eval ρ 0 f = one F) (v : Val) :
    eval ρ 0 (observed f a) v ↔ ∃ x y, v = Val.cons x y ∧
      eval ρ 0 a x ∧ (Cmd.call F x).Runs y := by
  rw [observed,eval_sigma]
  apply exists_congr
  intro x
  apply exists_congr
  intro y
  exact and_congr_right fun _ => and_congr_right fun _ =>
    result_iff _ ((eval_up ..).trans hf) (X := x) (x := .var 0) (by simp) _

theorem observed_at (hf : eval ρ 0 f = one F) (x y : Val) :
    eval ρ 0 (observed f a) (Val.cons x y) ↔ eval ρ 0 a x ∧ (Cmd.call F x).Runs y := by
  simp [observed_iff _ _ hf,and_assoc]

theorem realized (hf : eval ρ 0 f = one F) {R : VTy}
    (hr : eval ρ 1 r = one (Hierarchy.box (i := 0) R)) :
    holds ρ (realizes f a r) ↔ callable F ∧ eval ρ 0 a ⊑ successfulDomain F ∧
      eval ρ 0 (observed f a) = R := by
  rw [realizes,holds_meet,holds_inc,hf,one_le,eval_total,holds_eqv,asMap,eval_box,hr]
  have e (U V : VTy) :
      one (Hierarchy.box (i := 0) U) = one (Hierarchy.box (i := 0) V) ↔ U = V :=
    ⟨fun h => (box_eq ..).mp (show one (Hierarchy.box (i := 0) V)
      (Hierarchy.box (i := 0) U) by rw [← h]; rfl),by rintro rfl; rfl⟩
  rw [e,← and_assoc]
  apply and_congr_left
  intro _
  exact ⟨fun h => ⟨h.1,fun x k => let ⟨y,u,_⟩ := h.2 x k; ⟨y,u⟩⟩,
    fun ⟨u,v⟩ => ⟨u,fun x k => let ⟨y,t⟩ := v x k; ⟨y,t,eval_top ρ 0 y⟩⟩⟩

theorem realizes_section (hf : eval ρ 0 f = one F)
    {B : Val → VTy} {g : Section (eval ρ 0 a) B}
    (hr : eval ρ 1 r = one (Hierarchy.box (graph g))) :
    holds ρ (realizes f a r) ↔ callable F ∧ ∀ x, (Cmd.call F x.val).Runs (g x).val := by
  rw [realized _ _ hf hr]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨_,e⟩ x
    apply ((observed_at ρ a hf x.val (g x).val).mp _).2
    rw [e]
    exact ⟨x,rfl⟩
  · intro k
    refine ⟨fun x h => ⟨_,k ⟨x,h⟩⟩,Ty.ext ?_ ?_⟩
    · intro w h
      obtain ⟨x,y,rfl,m,u⟩ := (observed_iff ρ a hf _).mp h
      exact ⟨⟨x,m⟩,congrArg (Val.cons x) (Cmd.deterministic u (k ⟨x,m⟩))⟩
    · rintro _ ⟨x,rfl⟩
      exact (observed_at ρ a hf _ _).mpr ⟨x.property,k x⟩

/-- All executable dependent functions have a mathematical graph. -/
theorem graph_total (hf : eval ρ 0 f = one F)
    (h : dep (eval ρ 0 a) (family ρ 0 b) F) :
    eval ρ 1 (asMap f a) ⊑ eval ρ 1 (piSpace 0 a b) := by
  rw [asMap,eval_box,one_le,pi_member]
  constructor
  · intro z k
    obtain ⟨x,y,rfl,m,u⟩ := (observed_iff ρ a hf _).mp k
    exact ⟨_,_,rfl,m,(h.2 x m).result u⟩
  · intro x k
    obtain ⟨y,u,_⟩ := h.2 x k
    refine ⟨y,?_⟩
    funext w
    apply propext
    change eval ρ 0 (observed f a) (Val.cons x w) ↔ w = y
    rw [observed_at ρ a hf]
    exact ⟨fun p => Cmd.deterministic p.2 u,by rintro rfl; exact ⟨k,u⟩⟩

theorem asMap_total (hf : eval ρ 0 f = one F) (h : eval ρ 0 (total a b) F) :
    eval ρ 1 (asMap f a) ⊑ eval ρ 1 (space 0 a b) := by
  apply graph_total _ _ _ hf
  rw [family_up]; rwa [eval_total] at h

theorem realizes_self (hf : eval ρ 0 f = one F) (h : eval ρ 0 (total a b) F) :
    holds ρ (realizes f a (asMap f a)) := by
  rw [realizes,holds_meet,holds_inc,hf,one_le,eval_total,holds_eqv]
  rw [eval_total] at h
  exact ⟨⟨h.1,fun x k => (h.2 x k).weaken (fun y _ => eval_top ρ 0 y)⟩,rfl⟩

section Scoping

variable {Γ : Scope} {a b : Term}

theorem valid_total (h : a.valid Γ 0) (k : b.valid Γ 0) : (total a b).valid Γ 0 := by
  simp [total,diff,valid,h,k]

theorem valid_result (h : f.valid Γ 0) (k : x.valid Γ 0) : (resultOf f x).valid Γ 0 :=
  valid_collect (valid_inc (valid_up h 0) (valid_total (valid_up k 0) (valid_here Γ 0)))

theorem valid_asMap (h : f.valid Γ 0) (k : a.valid Γ 0) : (asMap f a).valid Γ 1 :=
  valid_box (valid_sigma k (valid_result (valid_up h 0) (valid_here Γ 0)))

theorem valid_realizes (h : f.valid Γ 0) (k : a.valid Γ 0) (m : r.valid Γ 1) :
    (realizes f a r).valid Γ 0 := by
  have t := valid_inc h (valid_total k (b := top) rfl)
  simp [realizes,valid,t,valid_eqv (valid_asMap h k) m]

end Scoping
end Term
end ProofSTT.Foundation.Hierarchy
