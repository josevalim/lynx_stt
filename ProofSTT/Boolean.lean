import ProofSTT.Logic

/-! A small reflection procedure for the Boolean fragment. The tests can be
arbitrary predicates, including dependent functions and recursive types. -/
namespace ProofSTT
open Ty
universe u v
inductive BExpr (α : Type u) where
  | top
  | atom (a : α)
  | or (a b : BExpr α)
  | and (a b : BExpr α)
  | not (a : BExpr α)
  deriving Repr

namespace BExpr
variable {α : Type u} {D : Type v}

def denote (ρ : α → Ty D) : BExpr α → Ty D
  | .top => Ty.any
  | .atom a => ρ a
  | .or a b => denote ρ a ⋓ denote ρ b
  | .and a b => denote ρ a ⋒ denote ρ b
  | .not a => ∼ₜ (denote ρ a)

def eval (ρ : α → Bool) : BExpr α → Bool
  | .top => true
  | .atom a => ρ a
  | .or a b => eval ρ a || eval ρ b
  | .and a b => eval ρ a && eval ρ b
  | .not a => !(eval ρ a)

theorem reflect {ρ : α → Ty D} {x : D} {b : α → Bool}
    (h : ∀ i, b i = true ↔ ρ i x) (t : BExpr α) :
    t.eval b = true ↔ t.denote ρ x := by
  induction t <;> simp_all [eval,denote,Ty.any,Ty.join,Ty.meet,Ty.neg,← Bool.not_eq_true]

def every : (n : Nat) → ((Fin n → Bool) → Bool) → Bool
  | 0, f => f Fin.elim0
  | n+1, f => every n fun b => f (Fin.cases true b) && f (Fin.cases false b)

theorem every_iff (n : Nat) (f : (Fin n → Bool) → Bool) :
    every n f = true ↔ ∀ b, f b = true := by
  induction n with
  | zero =>
    simp only [every]
    exact ⟨fun h b => (show (Fin.elim0 : Fin 0 → Bool) = b from funext fun i => i.elim0) ▸ h,
      fun h => h _⟩
  | succ n ih =>
    rw [every,ih]
    simp only [Bool.and_eq_true]
    constructor
    · intro h b
      have e : b = Fin.cases (b 0) (fun i => b i.succ) := by
        funext i
        cases i using Fin.cases <;> rfl
      rw [e]
      cases b 0
      · exact (h _).2
      · exact (h _).1
    · exact fun h _ => ⟨h _,h _⟩

variable {n : Nat}
def check (a b : BExpr (Fin n)) : Bool :=
  every n fun ρ => !(a.eval ρ) || b.eval ρ

theorem check_sound {a b : BExpr (Fin n)} (ok : check a b = true)
    (ρ : Fin n → Ty D) : a.denote ρ ⊑ b.denote ρ := by
  classical
  intro x h
  let v := fun i => decide (ρ i x)
  have link : ∀ i, v i = true ↔ ρ i x := fun i => decide_eq_true_iff
  have t := (every_iff n _).mp ok v
  simpa [(reflect link a).mpr h,reflect link b] using t

/-- Completeness for independent tests, i.e. validity in every interpretation. -/
theorem check_iff (a b : BExpr (Fin n)) :
    check a b = true ↔ ∀ ρ : Fin n → Ty Unit, a.denote ρ ⊑ b.denote ρ := by
  refine ⟨fun h => check_sound h,fun h => (every_iff _ _).mpr ?_⟩
  intro v
  let ρ := fun i (_ : Unit) => v i = true
  have link : ∀ i, v i = true ↔ ρ i () := fun _ => Iff.rfl
  by_cases e : a.eval v = true
  · have t := (reflect link b).mpr (h ρ () ((reflect link a).mp e))
    simp [t]
  · simp [e]

def certificate (a b : BExpr (Fin n)) (ρ : Fin n → Ty D) (ok : check a b = true) :
    Proof [] (.incl (a.denote ρ) (b.denote ρ)) :=
  .gen fun _ => .sub (check_sound ok ρ) .here
end BExpr
end ProofSTT
