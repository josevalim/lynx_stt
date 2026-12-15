import ProofSTT.Foundation.Visibility.Compiler.Direct
import ProofSTT.Foundation.Visibility.Decision.Selector

/-! A finite algebraic graph of the positive compiler. First, represent
the transformations of de Bruijn indices used by Point.member. -/
namespace ProofSTT.Foundation.Boundary.Visibility.Compiler
open Ty T
open Point (idFn member singleton swap)
open Decision (blank Permitted Selected)
open Hierarchy.Truth (code parse unary binary index)

variable {a b t : T} {A B M : VTy} {ρ σ : Model} {v x y z f e : Val} {n k : Nat}

def lift (c : Val) := Val.cons .nil c
def flip := Val.atom "swap"
def under := lift .nil
def succ (x : Val) := Val.cons .nil x

def act : Val → Nat → Nat
  | .nil => Nat.succ
  | .cons _ c => liftRen (act c)
  | _ => push 1 (push 0 (fun i => i+2))

def indices (M : VTy) (c x y : Val) := M (.cons .nil (.cons c (.cons x y)))
def terms (M : VTy) (c x y : Val) := M (.cons (.atom "") (.cons c (.cons x y)))
def translates (M : VTy) (x y : Val) := M (.cons (.cons .nil .nil) (.cons x y))

/-- The intended interpretation is one solution of all the clauses.
Other solutions may contain additional pairs. -/
def intended : VTy
  | .cons .nil (.cons c (.cons x y)) => ∃ n, x = encode n ∧ y = encode (act c n)
  | .cons (.atom _) (.cons c (.cons x y)) => ∃ t, x = code t ∧ y = code (t.rename (act c))
  | .cons (.cons _ _) (.cons x y) => ∃ t, x = code t ∧ y = code (member t)
  | _ => False

structure Indices (M : VTy) : Prop where
  start : indices M .nil .nil (succ .nil)
  step : ∀ x y, indices M .nil x y → indices M .nil y (succ y)
  first : indices M flip .nil (succ .nil)
  second : indices M flip (succ .nil) .nil
  later : ∀ x y, indices M .nil x y → indices M flip (succ y) (succ y)
  zero : ∀ c, indices M (lift c) .nil .nil
  next : ∀ c x y, indices M c x y → indices M (lift c) (succ x) (succ y)

theorem index_solution : Indices intended where
  start := ⟨0,rfl,rfl⟩
  step := by rintro x y ⟨n,rfl,rfl⟩; exact ⟨n+1,rfl,rfl⟩
  first := ⟨0,rfl,rfl⟩
  second := ⟨1,rfl,rfl⟩
  later := by rintro x y ⟨n,rfl,rfl⟩; exact ⟨n+2,rfl,rfl⟩
  zero _ := ⟨0,rfl,rfl⟩
  next := by rintro c x y ⟨n,rfl,rfl⟩; exact ⟨n+1,rfl,rfl⟩

inductive Command : Val → Prop
  | shift : Command .nil
  | swap : Command flip
  | lift {c : Val} : Command c → Command (Compiler.lift c)

theorem Indices.shift (h : Indices M) (n) : indices M .nil (encode n) (encode (n+1)) := by
  induction n with
  | zero => exact h.start
  | succ _ ih => exact h.step _ _ ih

theorem Indices.correct (h : Indices M) {c : Val} (q : Command c) (n) :
    indices M c (encode n) (encode (act c n)) := by
  induction q generalizing n with
  | shift => exact h.shift _
  | swap =>
    match n with
    | 0 => exact h.first
    | 1 => exact h.second
    | n+2 => exact h.later _ _ (h.shift n)
  | lift _ ih =>
    cases n with
    | zero => exact h.zero _
    | succ n => exact h.next _ _ _ (ih n)

end ProofSTT.Foundation.Boundary.Visibility.Compiler
