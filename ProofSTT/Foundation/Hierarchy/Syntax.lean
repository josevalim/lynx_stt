import ProofSTT.Foundation.Hierarchy.Domain

/-!
Finite terms. A checked judgment supplies its result level and a stack
of levels. The rank on a binder describes its input, which can differ
from the result level. The only new term former is boxing. There are no
literals for Lean sets, predicates, functions or elements of a higher tier.
-/
namespace ProofSTT.Foundation.Hierarchy
open Ty

abbrev Scope := List Nat

inductive Term where
  | bot
  | lit (value : Val)
  | var (index : Nat)
  | join (a b : Term)
  | meet (a b : Term)
  | neg (a : Term)
  | prod (a b : Term)
  | arr (a b : Term)
  | iUnion (level : Nat) (domain body : Term)
  | all (level : Nat) (body : Term)
  | box (a : Term)
  deriving Repr, DecidableEq, Inhabited

namespace Term

/-- Only valid terms are exposed as expressions and accepted as goals. -/
def valid (Γ : Scope) (i : Nat) : Term → Bool
  | .bot => true
  | .lit _ => i == 0
  | .var n => Γ[n]? == some i
  | .join a b | .meet a b | .prod a b => valid Γ i a && valid Γ i b
  | .arr a b => i == 0 && valid Γ 0 a && valid Γ 0 b
  | .neg a => valid Γ i a
  | .iUnion j a b => valid Γ j a && valid (j::Γ) i b
  | .all j b => valid (j::Γ) i b
  | .box a => match i with
    | 0 => false
    | n+1 => valid Γ n a

/-- The extra cases make the interpreter total on raw input. The validity
checker rejects an arrow or runtime literal above zero and a box at zero. -/
def eval (ρ : Assignment) : (i : Nat) → Term → SetAt i
  | _, .bot => empty
  | 0, .lit v => one v
  | _+1, .lit _ => empty
  | i, .var n => ρ n i
  | i, .join a b => eval ρ i a ⋓ eval ρ i b
  | i, .meet a b => eval ρ i a ⋒ eval ρ i b
  | i, .neg a => ∼ₜ eval ρ i a
  | i, .prod a b => product (eval ρ i a) (eval ρ i b)
  | 0, .arr a b => ordinary (eval ρ 0 a) (eval ρ 0 b)
  | _+1, .arr _ _ => empty
  | i, .iUnion j a b => fun v => ∃ x, eval ρ j a x ∧ eval (add (one x) ρ) i b v
  | i, .all j b => fun v => ∀ A : SetAt j, eval (add A ρ) i b v
  | 0, .box _ => empty
  | n+1, .box a => one (Hierarchy.box (eval ρ n a))
termination_by structural _ t => t

def Agree (Γ : Scope) (ρ σ : Assignment) :=
  ∀ n i, Γ[n]? = some i → ρ n i = σ n i

theorem Agree.addSlot {Γ : Scope} {ρ σ} (h : Agree Γ ρ σ) (j : Nat) (s : Slot) :
    Agree (j::Γ) (push s ρ) (push s σ) := by
  intro n i k
  cases n with
  | zero => rfl
  | succ n => exact h n i k

theorem agree {t : Term} {Γ i} (h : t.valid Γ i) {ρ σ} (k : Agree Γ ρ σ) :
    eval ρ i t = eval σ i t := by
  induction t generalizing ρ σ Γ i with
  | bot | lit => cases i <;> rfl
  | var n => exact k n i (by simpa [valid] using h)
  | neg a ih => exact congrArg Ty.neg (ih h k)
  | join a b l r | meet a b l r | prod a b l r =>
    simp only [valid,Bool.and_eq_true] at h
    rw [eval,eval,l h.1 k,r h.2 k]
  | arr a b l r =>
    cases i with
    | zero =>
      simp only [valid,Bool.and_eq_true] at h
      rw [eval,eval,l h.1.2 k,r h.2 k]
    | succ => rfl
  | box a ih =>
    cases i with
    | zero => rfl
    | succ i => rw [eval,eval,ih (i := i) h k]
  | all j b ih =>
    funext v
    exact propext (forall_congr' fun A => iff_of_eq (congrFun (ih h (k.addSlot j (slot A))) v))
  | iUnion j a b l r =>
    simp only [valid,Bool.and_eq_true] at h
    funext v
    exact propext (exists_congr fun x => and_congr (iff_of_eq (congrFun (l h.1 k) x))
      (iff_of_eq (congrFun (r h.2 (k.addSlot j (slot (one x)))) v)))

theorem closed {t : Term} {i} (h : t.valid [] i) (ρ σ : Assignment) :
    eval ρ i t = eval σ i t := agree h (by simp [Agree])

def base : T → Term
  | .bot => .bot
  | .lit v => .lit v
  | .var i => .var i
  | .join a b => .join (base a) (base b)
  | .meet a b => .meet (base a) (base b)
  | .neg a => .neg (base a)
  | .prod a b => .prod (base a) (base b)
  | .arr a b => .arr (base a) (base b)
  | .iUnion a b => .iUnion 0 (base a) (base b)
  | .all b => .all 0 (base b)

def ground (ρ : Assignment) : Model := fun n => ρ n 0

theorem ground_add (ρ : Assignment) (A : SetAt 0) : ground (add A ρ) = push A (ground ρ) := by
  funext k
  cases k with
  | zero => exact add_here ..
  | succ => rfl

theorem base_eval (ρ : Assignment) (t : T) : eval ρ 0 (base t) = t.den (ground ρ) := by
  induction t generalizing ρ with
  | bot | var | lit => rfl
  | neg a ih => rw [base,eval,ih]; rfl
  | join a b l r | meet a b l r | arr a b l r => rw [base,eval,l,r]; rfl
  | prod a b l r => rw [base,eval,l,r]; exact base_product _ _
  | iUnion a b l r =>
    rw [base,eval,l]; simp only [r,ground_add]; rfl
  | all j ih =>
    rw [base,eval]; simp only [ih,ground_add]; rfl

theorem base_valid {t : T} {n} (h : t.scopedAt n) :
    (base t).valid (List.replicate n 0) 0 := by
  induction t generalizing n <;>
    simp only [base,valid,T.scopedAt,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  case var i => simp [h]
  case all b u => exact u h
  case iUnion a b u v => exact ⟨u h.1,v h.2⟩
  all_goals first | rfl | (try constructor) <;> first | rfl |
    (try constructor) <;> first | rfl | solve_by_elim [And.left,And.right]

end Term

abbrev Expression (Γ : Scope) (i : Nat) := { t : Term // t.valid Γ i }

def Expression.den {Γ i} (t : Expression Γ i) (ρ : Assignment) : SetAt i := Term.eval ρ i t.val

end ProofSTT.Foundation.Hierarchy
