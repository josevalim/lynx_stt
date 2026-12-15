import ProofSTT.Foundation.Hierarchy.Rank.Check

/-! Interpretation at one higher rank and its diagonal property. -/
namespace ProofSTT.Foundation.Hierarchy.Rank
open Term Ty

variable (ρ : Assignment) (n : Nat)

theorem equations_iff (r : Term) :
    holds ρ (equations n r) ↔ Correct (eval ρ (n+1) r) := by
  rw [equations,holds_meet,through_iff,holds_every]
  simp only [eval_top,true_implies,holds_meet,through_iff,nil_iff]
  have atE (e : Env n) : eval (add (one e) ρ) (n+1) (.var 0) = one e := by simp
  constructor
  · rintro ⟨a,b⟩
    constructor
    · exact a
    · intro e
      have h := (runtime_iff _ r.up (atE e)).mp (b e).1
      rwa [eval_up] at h
    · intro e i l
      have h := (boxing_iff _ r.up (atE e) l).mp ((b e).2 _ l).1
      rwa [eval_up] at h
    · intro e i l
      have h := (basic_iff _ r.up l (atE e)).mp ((b e).2 _ l).2.1
      rwa [eval_up] at h
    · intro e i l j k
      have h := (variables_iff _ r.up l k (atE e)).mp (((b e).2 _ l).2.2 _ k).1
      rwa [eval_up] at h
    · intro e i l j k
      have h := (binders_iff _ r.up l k (atE e)).mp (((b e).2 _ l).2.2 _ k).2
      rwa [eval_up] at h
  · intro h
    refine ⟨h.init,fun e => ?_⟩
    have d := atE e
    rw [runtime_iff _ _ d,eval_up]
    refine ⟨h.base e,fun i l => ?_⟩
    rw [basic_iff _ _ l d,eval_up]
    refine ⟨?_,h.basic e i l,fun j k => ?_⟩
    · cases i with
      | zero => rfl
      | succ i =>
        rw [boxes,boxing_iff _ _ d l,eval_up]
        exact h.box e i l
    · rw [variables_iff _ _ l k d,binders_iff _ _ l k d,eval_up]
      exact ⟨h.vars e i l j k,h.binders e i l j k⟩

theorem interpret_code {i : Nat} (h : i ≤ n) (t : Term) (s : t.valid [] i)
    (b : t.bounded n) {c : Term} (hc : eval ρ 0 c = one (code t)) :
    eval ρ i (interpret h c) = eval zero i t := by
  funext x; apply propext
  have eq (R : Table n) (w : Correct R) :
      eval (add R ρ) i (fetch h (.var 0) initial c.up) = eval zero i t := by
    rw [eval_fetch h _ (eval_initial ..) ((eval_up ..).trans hc),eval_var,add_here,
      w.agrees t h s b .init,lookup_init]
  simp only [interpret,eval_ex,eval_select,equations_iff,eval_var,add_here]
  constructor
  · rintro ⟨R,w,m⟩
    rwa [eq R w] at m
  · exact fun m => ⟨semantic n,exists_correct n,by rw [eq _ (exists_correct n)]; exact m⟩

theorem self_iff (t : Term) (s : t.valid [] 0) (b : t.bounded n) :
    eval ρ 0 (self n) (code t) ↔ eval zero 0 t (code t) := by
  rw [self,eval_collect,holds_inc,interpret_code _ n _ t s b (by simp),eval_var,add_here,one_le]

theorem separates (t : Term) (s : t.valid [] 0) (b : t.bounded n) :
    eval ρ 0 (self n) ≠ eval ρ 0 t := by
  intro e
  have k := self_iff ρ n (.neg t) s b
  rw [e,Term.closed s ρ zero,eval_neg] at k
  exact (fun h => h (k.mpr h)) (fun m => k.mp m m)

end ProofSTT.Foundation.Hierarchy.Rank
