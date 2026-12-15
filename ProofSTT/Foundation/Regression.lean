import ProofSTT.Foundation.Recursive

/-! Regression tests for nonlocal observations. None depends on a
bounded implementation of recursion, or a special observer value. -/
namespace ProofSTT.Foundation

def T.stage (b : T) (ρ : Model) : Nat → VTy
  | 0 => Ty.empty
  | n+1 => b.den (push (b.stage ρ n) ρ)

namespace Regression
open Ty T

def ok := atom "ok"
def input := prod ok ok
def arg := Val.cons (.atom "ok") (.atom "ok")
def ident := Val.closure (.var 0) []
def body := join ok (join (prod ok (.var 0)) (T.arr input (.var 0)))
def tree := body.mu

variable (ρ : Model)

theorem input_den : input.den ρ = one arg := pair_one ..

theorem positive : body.positive := rfl

theorem ok_mem : tree.den ρ (.atom "ok") :=
  fold ρ positive _ (.inl rfl)

theorem arg_mem : tree.den ρ arg :=
  fold ρ positive _ (.inr (.inl ⟨rfl,ok_mem ρ⟩))

theorem arrow_sub : (T.arr input tree).den ρ ⊑ tree.den ρ :=
  fun _ m => fold ρ positive _ (.inr (.inr m))

theorem identity_mem : tree.den ρ ident := by
  apply arrow_sub ρ
  change ordinary (input.den ρ) (tree.den ρ) ident
  rw [input_den,ordinary.allows]
  exact ⟨trivial,.inr ⟨arg,Execution.identity _,arg_mem ρ⟩⟩

theorem two_fail : ¬body.stage ρ 2 ident := by
  rintro (e|p|k)
  · contradiction
  · contradiction
  · have m : body.stage ρ 1 arg := (k.2 arg ⟨rfl,rfl⟩).2 arg (Execution.identity _)
    rcases m with e|p|q
    · contradiction
    · exact p.2
    · exact q.1

theorem three_succeed : body.stage ρ 3 ident := by
  right; right
  change ordinary (input.den ρ) (body.stage ρ 2) ident
  rw [input_den,ordinary.allows]
  exact ⟨trivial,.inr ⟨arg,Execution.identity _,.inr (.inl ⟨rfl,.inl rfl⟩)⟩⟩

def negative := T.arr (.lit ident) (.neg (.var 0))

theorem guarded_negative_rejected : negative.recursive? = none := rfl

theorem guarded_impossible (X : VTy) : X ≠ negative.den (push X ρ) := by
  intro eq
  have h : X ident ↔ ordinary (one ident) (∼ₜ X) ident := iff_of_eq (congrFun eq ident)
  have no : ¬X ident := fun k => ((h.mp k).2 ident rfl).2 ident (Execution.identity _) k
  exact no (h.mpr ((ordinary.allows ..).mpr ⟨trivial,.inr ⟨_,Execution.identity _,no⟩⟩))

/-- The extra atom enters only after every finite numeral is present.
This positive example distinguishes a genuine fixed point from even
the union of *all* finite iterations. It uses no functions. -/
def limit := atom "limit"
def jump := join natBody (whenTrue (inc T.nat (.var 0)) limit)

theorem jump_positive : jump.positive := by decide

theorem jump_step (X : VTy) (v : Val) :
    jump.den (push X ρ) v ↔ natBody.den (push X ρ) v ∨
      (T.nat.den (push X ρ) ⊑ X ∧ v = .atom "limit") := by
  simp only [jump,den,eval_join,eval_when,eval_inc,eval_var,push,exists_eq_left]; rfl

theorem missing_num (n : Nat) : ¬jump.stage ρ n (encode n) := by
  induction n with
  | zero => exact id
  | succ n ih =>
    intro h
    rcases (jump_step ..).mp h with (e|p)|⟨_,e⟩
    · contradiction
    · exact ih p.2
    · contradiction

theorem no_finite_limit (n : Nat) : ¬jump.stage ρ n (.atom "limit") := by
  cases n with
  | zero => exact id
  | succ n =>
    intro h
    rcases (jump_step ..).mp h with (e|p)|⟨k,_⟩
    · contradiction
    · contradiction
    · exact missing_num ρ n (k _ ((nat_den ..).mpr ⟨n,rfl⟩))

theorem limit_mem : jump.mu.den ρ (.atom "limit") := by
  have nats (n : Nat) : jump.mu.den ρ (encode n) := by
    induction n with
    | zero => exact fold ρ jump_positive _ (.inl (.inl rfl))
    | succ n ih => exact fold ρ jump_positive _ (.inl (.inr ⟨rfl,ih⟩))
  apply fold ρ jump_positive
  rw [den_inst,jump_step]
  right
  refine ⟨?_,rfl⟩
  intro x m
  obtain ⟨n,rfl⟩ := (nat_den ..).mp m
  exact nats n

theorem beyond_omega : ¬jump.mu.den ρ ⊑ fun v => ∃ n, jump.stage ρ n v := by
  intro sub
  obtain ⟨n,h⟩ := sub _ (limit_mem ρ)
  exact no_finite_limit ρ n h

def captured := Val.closure (.var 0) [.nil]

theorem different_same_behavior :
    ¬holds ordinary ρ (same (.lit ident) (.lit captured)) ∧
      holds ordinary ρ (behavioral (.lit ident) (.lit captured)) := by
  have left (x : Val) : (Cmd.call ident x).Runs x := Execution.identity x
  have right (x : Val) : (Cmd.call captured x).Runs x := ⟨2,rfl⟩
  rw [holds_same _ _ (eval_lit ..) (eval_lit ..),behavioral_iff _ (eval_lit ..) (eval_lit ..)]
  refine ⟨by decide,?_,?_,?_⟩
  · intro x y
    exact ⟨fun h => Cmd.deterministic (left x) h ▸ right x,
      fun h => Cmd.deterministic (right x) h ▸ left x⟩
  · intro x
    exact iff_of_false (Execution.success_no_error (left x)) (Execution.success_no_error (right x))
  · intro x
    exact iff_of_false (fun h => (Execution.diverges_iff _).mp h |>.2 ⟨_,left x⟩)
      (fun h => (Execution.diverges_iff _).mp h |>.2 ⟨_,right x⟩)

open Execution in
theorem different_same_graph :
    holds ordinary ρ (sameResults (.lit bad) (.lit forever)) ∧
    ¬holds ordinary ρ (behavioral (.lit bad) (.lit forever)) := by
  rw [sameResults_iff _ (eval_lit ..) (eval_lit ..),behavioral_iff _ (eval_lit ..) (eval_lit ..)]
  refine ⟨fun x y => iff_of_false (fun h => success_no_error h (bad_error x))
    (fun h => (Execution.diverges_iff _).mp (forever_diverges x) |>.2 ⟨y,h⟩),?_⟩
  intro k
  exact ((Execution.diverges_iff _).mp (forever_diverges .nil)).1 ((k.2.1 .nil).mp (bad_error _))

end Regression
end ProofSTT.Foundation
