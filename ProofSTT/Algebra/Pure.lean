import ProofSTT.Algebra.Upper

/-!
The arithmetic embedding needs neither execution of a program nor a supply
of named constants. In this fragment arrows only occur with empty codomain.
Their single task is to turn a global inclusion into a uniform truth value.
-/
namespace ProofSTT.Algebra
open Ty

namespace T

def bare : T → Bool
  | .nil | .bot | .var _ => true
  | .join a b | .meet a b | .prod a b => a.bare && b.bare
  | .neg a | .all a | .arr a .bot => a.bare
  | _ => false

variable {a b : T}

theorem bare_rename (h : a.bare) (r : Nat → Nat) : (a.rename r).bare := by
  induction a generalizing r with
  | join _ _ i j | meet _ _ i j | prod _ _ i j =>
    simp only [bare,Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨i h.1 _,j h.2 _⟩
  | neg _ i | all _ i => exact i h _
  | arr x y i j => cases y <;> first | contradiction | exact i h _
  | _ => first | contradiction | rfl

theorem bare_up (h : a.bare) : a.up.bare := bare_rename h _
theorem bare_inc (h : a.bare) (k : b.bare) : (inc a b).bare := by simp [inc,bare,h,k]
theorem bare_eqv (h : a.bare) (k : b.bare) : (eqv a b).bare := by simp [eqv,inc,bare,h,k]

theorem bare_every (h : a.bare) (k : b.bare) : (every a b).bare := by
  simp [every,bounded,single,imp,inc,bare,k,up,rename]
  exact bare_up h

theorem bare_fiber (h : a.bare) (k : b.bare) : (fiber a b).bare := by
  simp [fiber,collect,someVal,top,ex,bounded,single,inc,bare,up,rename]
  exact ⟨bare_up k,bare_up h⟩

end T

namespace Arithmetic
open T

theorem Num.bare {e : Subst} (t : Num) (h : ∀ i, (e i).bare) : (t.compile e).bare := by
  induction t with
  | var i => exact h _
  | zero => rfl
  | succ x k => exact k
  | add x y i j | mul x y i j =>
    refine bare_fiber ?_ ?_
    · decide +kernel
    · exact Bool.and_eq_true_iff.mpr ⟨i,j⟩

theorem Formula.bare {e s : Subst} (p : Formula) (h : ∀ i, (e i).bare) (k : ∀ i, (s i).bare) :
    (p.compile e s).bare := by
  have liftOk (d : Subst) (q : ∀ i, (d i).bare) (i : Nat) : (lift d i).bare := bare_up (q i)
  have extOk (d : Subst) (q : ∀ i, (d i).bare) (i : Nat) : (extend d i).bare := by
    cases i with
    | zero => rfl
    | succ i => exact liftOk d q i
  induction p generalizing e s with
  | falsum => rfl
  | eq x y => exact bare_eqv (x.bare h) (y.bare h)
  | mem x i => exact bare_inc (x.bare h) (k i)
  | imp p q i j => exact Bool.and_eq_true_iff.mpr ⟨i h k,j h k⟩
  | allNum p i => exact bare_every rfl (i (extOk e h) (liftOk s k))
  | allSet p i => exact i (liftOk e h) (extOk s k)

theorem bare (p : Formula) : (translate p).bare := p.bare (fun _ => rfl) (fun _ => rfl)

theorem eliminate {a b : T} (ha : a.scopedAt 0) (hb : b.scopedAt 0) :
    let t := translate (Upper.query false a b)
    t.bare ∧ t.scopedAt 0 ∧ (Upper.ValidInclusion a b ↔ Upper.ValidInclusion T.top t) :=
  ⟨bare _, closed _, (Upper.upper false ha hb).symm.trans (Upper.lower _).2.2⟩

end Arithmetic
end ProofSTT.Algebra
