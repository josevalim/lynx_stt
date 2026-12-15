import ProofSTT.Foundation.ProgramProof
import ProofSTT.Foundation.Demand

/-!
A divergence certificate without repeated states. The function makes
a tail call on a strictly longer argument. A proof of the ordinary
arrow Top → Bottom certifies divergence for every initial argument.
-/
namespace ProofSTT.Foundation.Growing
open T D

def body := Expr.app (.app (.var 1) (.var 1)) (.cons .nil (.var 0))
def gen := Val.closure (.lam body) []
def loop := Val.closure body [gen]

def plan := Safety.again (.proven (.app (.var 1) (.var 1) (.lit loop)))
  (.cons (.proven .nil) (.proven (.var 0)))

def proof {Γ : Context} : D Γ (.lit loop) (.arr top .bot) :=
  safety plan [gen] (.cons (refl _) (.cons (refl _) (.cons (greatest _)
    (.cons (read (D.returns 2 gen gen loop)) .nil))))

def atPoint (x : Val) : D [] truth (divergesAt (.lit loop) (.lit x)) :=
  (proof.trans (D.arr (greatest _) (refl _))).reflect

open Execution

theorem diverges (x : Val) : Diverges (.call loop x) :=
  (T.diverges_iff (fun _ => Ty.empty) (eval_lit ..) (eval_lit ..)).mp
    ((atPoint x).proves.valid _ (by simp [Satisfies]) .nil rfl)

private def OnPath (c : Cmd) :=
  (∃ x, c = .call loop x) ∨ ∃ x, c = .eval [x,gen] body

private def depth : Val → Nat
  | .cons _ t => depth t + 1
  | _ => 0

private def weight : Cmd → Nat
  | .call _ x => 2 * depth x
  | .eval (x::_) _ => 2 * depth x + 1
  | _ => 0

private theorem next_weight {n c d} (h : needed n c = some d) (p : OnPath c) (k : Diverges d) :
    OnPath d ∧ weight d = weight c + 1 := by
  rcases p with ⟨x,rfl⟩|⟨x,rfl⟩
  · cases h; exact ⟨.inr ⟨_,rfl⟩,rfl⟩
  · match n with
    | 0 | 1 | 2 =>
      cases h
      have q := k 3
      contradiction
    | n+3 =>
      change some (Cmd.call loop (.cons .nil x)) = some d at h
      cases h
      exact ⟨.inl ⟨_,rfl⟩,by simp [weight,depth,Nat.mul_add]⟩

private theorem walk_weight {fuel n c d} (h : walk fuel n c = some d) (p : OnPath c)
    (k : Diverges d) : OnPath d ∧ weight d = weight c + n := by
  induction n generalizing c with
  | zero => cases h; exact ⟨p,rfl⟩
  | succ n ih =>
    rw [walk,Option.bind_eq_some_iff] at h
    obtain ⟨u,r,t⟩ := h
    have du : Diverges u := by
      intro i
      cases e : run i u with
      | none => rfl
      | some v =>
        have bad := mono (Nat.le_add_right i n) u v e
        rw [walk_sound t (k i)] at bad
        contradiction
    obtain ⟨pu,l⟩ := next_weight r p du
    obtain ⟨pd,j⟩ := ih t pu
    exact ⟨pd,by omega⟩

theorem no_cycle (x : Val) (fuel start period : Nat) :
    ¬checkCycle fuel start period (.call loop x) := by
  rw [cycle_iff]
  rintro ⟨pos,d,u,v⟩
  cases period with
  | zero => contradiction
  | succ n =>
    have h := cycle v
    have p := (walk_weight u (.inl ⟨x,rfl⟩) h).1
    have e := (walk_weight v p h).2
    omega

end ProofSTT.Foundation.Growing
