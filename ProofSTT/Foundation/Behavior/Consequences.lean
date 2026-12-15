import ProofSTT.Foundation.Behavior.Exact

/-! What can the actual source language observe? Distinguish
program contexts from arbitrary type tests on closure literals.
The four total recognizers result is specific to this machine's
single total discriminator, the test for the empty list. -/
namespace ProofSTT.Foundation.Behavior
open Ty Execution

variable {x y z f g a b u v : Val} {σ τ : Env} {c d e : Cmd} {r s : Result}

def Match (c d : Cmd) := Lift Below c d ∧ Lift Below d c

theorem Same.refl (x : Val) : Same x x := ⟨Behavior.refl x,Behavior.refl x⟩
theorem Same.symm (p : Same x y) : Same y x := ⟨p.2,p.1⟩
theorem Same.trans (p : Same x y) (q : Same y z) : Same x z :=
  ⟨Behavior.trans p.1 q.1,Behavior.trans q.2 p.2⟩
theorem Same.pair (p : Same a b) (q : Same x y) : Same (.cons a x) (.cons b y) :=
  ⟨equal_order.mp (.cons (.includes p.1) (.includes q.1) (Behavior.refl _)),
   equal_order.mp (.cons (.includes p.2) (.includes q.2) (Behavior.refl _))⟩
theorem Same.app (p : Same f g) (q : Same x y) : Match (.call f x) (.call g y) :=
  ⟨apply_both p.1 q.1,apply_both p.2 q.2⟩

theorem Match.diverge (h : Match c d) : Diverges c ↔ Diverges d :=
  ⟨h.2.diverges,h.1.diverges⟩

theorem Lift.fails {R} (p : Lift R c d) (k : Fails c) : Fails d := by
  obtain ⟨s,u,w⟩ := p _ k
  cases s <;> first | exact u | contradiction

theorem Match.fail (h : Match c d) : Fails c ↔ Fails d := ⟨h.1.fails,h.2.fails⟩

theorem Match.success (h : Match c d) (k : c.Runs x) : ∃ y, d.Runs y ∧ Same x y := by
  obtain ⟨s,u,w⟩ := h.1 _ ((Execution.success ..).mpr k)
  cases s with
  | error => exact (success_no_error k (h.2.fails u)).elim
  | ok y => exact ⟨y,(Execution.success ..).mp u,w,h.2.outputs ((Execution.success ..).mp u) k⟩

theorem Same.context (p : Same x y) (t : Expr) (σ : Env) :
    Match (.eval (x::σ) t) (.eval (y::σ) t) :=
  ⟨substitute (.cons (.includes p.1) (Many.refl σ)) _,
   substitute (.cons (.includes p.2) (Many.refl σ)) _⟩

theorem eval_apply (f x) :
    Diverges (.eval [x,f] (.app (.var 1) (.var 0))) ↔ Diverges (.call f x) := by
  have t (n) : run (n+1) (.eval [x,f] (.app (.var 1) (.var 0))) = run n (.call f x) :=
    by cases n <;> rfl
  exact ⟨fun p n => (t n).symm.trans (p _),by
    rintro p (_|n)
    · rfl
    · exact (t n).trans (p _)⟩

theorem contexts :
    Same x y ↔ ∀ (t : Expr) (σ : Env),
      Diverges (.eval (x::σ) t) ↔ Diverges (.eval (y::σ) t) := by
  refine ⟨fun k t σ => (k.context t σ).diverge,?_⟩
  intro k; apply same_iff.mpr; intro f
  rw [← eval_apply,← eval_apply]; exact k _ _

theorem atom (k : x ≠ .nil) (a : String) : Below x (.atom a) := by
  apply fold
  refine ⟨by cases x <;> first | rfl | contradiction,by intro _ _ e; contradiction,?_⟩
  intro _ r _
  exact ⟨.error,⟨1,rfl⟩,by cases r <;> trivial⟩

theorem atom_observed (a : String) : observed (one (.atom a)) = ∼ₜ one .nil := by
  funext v; apply propext; rw [observed_iff]
  exact ⟨fun p e => by cases e; have t := (unfold p).shape; contradiction,fun h => atom h a⟩

theorem recognizable_constant {A : VTy} (k : Recognizable A) (p : x ≠ .nil) :
    A x ↔ A (.atom "") := by
  obtain ⟨f,h⟩ := k
  obtain ⟨u,t,m⟩ := h x
  obtain ⟨v,q,n⟩ := h (.atom "")
  have r := (apply_both (refl f) (atom p "")).outputs t q
  exact m.symm.trans ((Near.nil_iff (.includes r)).trans n)

theorem recognizes (A : VTy)
    (k : ∀ x : Val, x ≠ .nil → (A x ↔ A (.atom ""))) : Recognizable A := by
  classical
  let val (x : Val) := if A x then Val.nil else Val.atom ""
  let f := Val.closure (.ifNil (.var 0) (.var 1) (.var 2)) [val .nil,val (.atom "")]
  have ok (x) : val x = .nil ↔ A x := by simp [val]
  refine ⟨f,fun x => ?_⟩
  by_cases p : x = .nil
  · subst x; exact ⟨val .nil,⟨3,rfl⟩,ok _⟩
  exact ⟨_,⟨3,by cases x <;> first | rfl | contradiction⟩,(ok (.atom "")).trans (k x p).symm⟩

theorem four (A : VTy) :
    Recognizable A ↔ A = empty ∨ A = any ∨ A = one .nil ∨ A = ∼ₜ one .nil := by
  constructor
  · intro p
    have t : A = fun v => if v = .nil then A .nil else A (.atom "") := by
      funext v; split
      · subst v; rfl
      · exact propext (recognizable_constant p (by assumption))
    by_cases h : A .nil <;> by_cases k : A (.atom "") <;>
      simp [h,k] at t
    · exact .inr (.inl t)
    · exact .inr (.inr (.inl t))
    · exact .inr (.inr (.inr t))
    · exact .inl t
  · rintro (rfl|rfl|rfl|rfl) <;> apply recognizes <;> intro x h <;>
      first | exact Iff.rfl | simp [Ty.one,Ty.neg,h]

end ProofSTT.Foundation.Behavior
