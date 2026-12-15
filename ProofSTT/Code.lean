import ProofSTT.Typing

/-! First-order certificates. No Lean predicates or proof arguments appear in
the input. Parameters are universally interpreted by the soundness theorem. -/
namespace ProofSTT.Portable
open Ty

inductive Code where
  | param (i : Nat)
  | top
  | bot
  | atom (a : String)
  | nil
  | join (a b : Code)
  | meet (a b : Code)
  | neg (a : Code)
  | cell (a b : Code)
  /-- Image of a set of indices through a relation on cons pairs.
  At a singleton this is exactly application of a type family. -/
  | fiber (relation indices : Code)
  | arr (a b : Code)
  | list (a : Code)
  | pi (domain body : Code)
  | all (body : Code)
  | ex (body : Code)
  deriving Repr, DecidableEq

abbrev Model := Nat → VTy
def extend {α : Type} (x : α) (f : Nat → α) : Nat → α
  | 0 => x
  | n+1 => f n

def Code.den : Model → Code → VTy
  | M, .param i => M i
  | _, .top => Ty.any
  | _, .bot => Ty.empty
  | _, .atom a => one (.atom a)
  | _, .nil => one .nil
  | M, .join a b => den M a ⋓ den M b
  | M, .meet a b => den M a ⋒ den M b
  | M, .neg a => ∼ₜ (den M a)
  | M, .cell a b => ProofSTT.cell (den M a) (fun _ => den M b)
  | M, .fiber r a => fun y => ∃ x, den M a x ∧ den M r (.cons x y)
  | M, .arr a b => den M a ⇛ den M b
  | M, .list a => lists (den M a)
  | M, .all b => fun v => ∀ A : VTy, den (extend A M) b v
  | M, .ex b => fun v => ∃ A : VTy, den (extend A M) b v
  | M, .pi a b => dep (den M a) (fun x => den (extend (one x) M) b)
end ProofSTT.Portable
