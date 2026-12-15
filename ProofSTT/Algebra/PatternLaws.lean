import ProofSTT.Algebra.Equations

/-!
Symbolic equations can be large after expanding program graphs. Move
substitutions through a graph lookup without normalizing the graph itself.
-/
namespace ProofSTT.Algebra
open T

namespace T

theorem bind_fixed {a : T} {n : Nat} {s : Nat → T} (h : a.scopedAt n)
    (e : ∀ i, i < n → s i = .var i) : a.bind s = a := by
  induction a generalizing n s <;>
    simp only [scopedAt,bind,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  case var i => exact e i h
  case all a ih =>
    refine congrArg T.all (ih h ?_)
    intro i p
    cases i with
    | zero => rfl
    | succ i => exact congrArg T.up (e i (Nat.lt_of_succ_lt_succ p))
  all_goals first | rfl | congr 1 <;> solve_by_elim [And.left, And.right]

theorem closed_bind {a : T} (h : a.scopedAt 0) (s : Nat → T) : a.bind s = a :=
  bind_fixed h (by simp)

theorem bind_fiber (a b : T) (s : Nat → T) : (fiber a b).bind s = fiber (a.bind s) (b.bind s) := by
  simp only [fiber,collect,someVal,top,ex,bounded,single,inc,bind,bind_up]
  rfl

theorem rename_fiber (a b : T) (r : Nat → Nat) :
    (fiber a b).rename r = fiber (a.rename r) (b.rename r) := by
  have shift (x : T) : x.up.rename (liftRen r) = (x.rename r).up := by
    rw [up,rename_comp,rename_comp]
    rfl
  simp only [fiber,collect,someVal,top,ex,bounded,single,inc,rename,shift]
  rfl

theorem bind_eqv (a b : T) (s : Nat → T) :
    (eqv a b).bind s = eqv (a.bind s) (b.bind s) := rfl
theorem bind_inc (a b : T) (s : Nat → T) :
    (inc a b).bind s = inc (a.bind s) (b.bind s) := rfl

theorem bind_every (a b : T) (s : Nat → T) :
    (every a b).bind s = every (a.bind s) (b.bind (liftSub s)) := by
  simp only [every,imp,bounded,single,inc,bind,bind_up]
  rfl

theorem rename_every (a b : T) (r : Nat → Nat) :
    (every a b).rename r = every (a.rename r) (b.rename (liftRen r)) := by
  have shift (x : T) : x.up.rename (liftRen r) = (x.rename r).up := by
    rw [up,rename_comp,rename_comp]
    rfl
  simp only [every,imp,bounded,single,inc,rename,shift]
  rfl

end T
end ProofSTT.Algebra
