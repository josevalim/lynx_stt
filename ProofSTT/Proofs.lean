import ProofSTT.Programs
import ProofSTT.Boolean

/-! Explicit proof trees. Lean checks the index of each node as it elaborates. -/
namespace ProofSTT
open Ty Formula
universe u

namespace Proof
variable {D : Type u} {Γ : List (Formula D)} {x y : D}

def symm (e : Proof Γ (.equal x y)) : Proof Γ (.equal y x) :=
  .subst (fun z => .equal z x) e (.refl x)

def congruence (f : D → D) (e : Proof Γ (.equal x y)) :
    Proof Γ (.equal (f x) (f y)) :=
  .subst (fun z => .equal (f x) (f z)) e (.refl (f x))

def member {A : Ty D} (h : A x) : Proof Γ (.mem x A) :=
  .sub (A := one x) (fun y e => (show y = x from e).symm ▸ h) (.self x)

def disjoint : Proof [] (.types fun A : Ty D =>
    .all (A ⋒ ∼ₜ A) fun _ => .absurd) :=
  .poly fun A => .gen fun x =>
    let parts : Proof [.mem x (A ⋒ ∼ₜ A)] (.conj (.mem x A) (.mem x (∼ₜ A))) :=
      .separate .here
    .mp (.exclude (.right parts)) (.left parts)

def distribute (A B C : Ty D) :
    Proof [] (.incl (A ⋒ (B ⋓ C)) ((A ⋒ B) ⋓ (A ⋒ C))) :=
  BExpr.certificate (.and (.atom 0) (.or (.atom 1) (.atom 2)))
    (.or (.and (.atom 0) (.atom 1)) (.and (.atom 0) (.atom 2)))
    (n := 3) (fun i => if i = 0 then A else if i = 1 then B else C) (by decide)

end Proof

namespace Arithmetic
/-- Peano naturals as the least type containing zero and closed under successor. -/
def peano : Operator Nat where
  step X
    | 0 => True
    | n+1 => X n
  mono := by
    intro X Y s n h
    cases n with
    | zero => trivial
    | succ k => exact s k h

theorem natural (n : Nat) : peano.mu n := by
  induction n with
  | zero => exact peano.fold 0 trivial
  | succ n ih => exact peano.fold (n+1) ih

/-- An induction proof with computational content only in definitional equality.
The step extracts the induction hypothesis from the recursively refined type. -/
def assoc (a b : Nat) : Proof []
    (.all peano.mu fun c => .equal ((a+b)+c) (a+(b+c))) := by
  let P := fun c => Formula.equal ((a+b)+c) (a+(b+c))
  refine .induct peano P (.gen fun c => ?_)
  cases c with
  | zero => exact .refl _
  | succ n =>
    have ih : Proof [Formula.mem (n+1) (peano.step (Formula.refine peano.mu P))] (P n) :=
      .property (P := P) (A := peano.mu) (x := n)
        (.image (fun _ => n) (A := one (n+1) ⋒ peano.step (Formula.refine peano.mu P))
          (by
            rintro z ⟨eq,h⟩
            change z = n+1 at eq
            subst z
            exact h) (.both (.self _) .here))
    exact Proof.congruence Nat.succ ih

theorem add_assoc (a b c : Nat) : (a+b)+c = a+(b+c) :=
  (assoc a b).check c (natural c)
end Arithmetic

namespace Typing
open Cmd
/-- Reify the program theorem in the object logic. The semantic termination
proof is propositional, so picking its witness here uses Lean's choice. -/
noncomputable def certify {ρ : Env} {e : Expr} {A : VTy} (d : Typing ρ e A) :
    Proof [] (.ex A fun v => .mem v (eval ρ e).Runs) :=
  let v := Classical.choose d.sound
  let h := Classical.choose_spec d.sound
  .witness (x := v) (.member h.2) (.member h.1)
end Typing
end ProofSTT
