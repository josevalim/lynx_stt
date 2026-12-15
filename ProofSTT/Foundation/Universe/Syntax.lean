import ProofSTT.Foundation.Universe.Tower
import ProofSTT.Foundation.Omega.Recursion

/-!
The very same finite terms as at the first limit. Here the box of a
small set contains its unique name, and a box of a large set is empty.
No type, predicate or semantic object is accepted as syntax.
-/
namespace ProofSTT.Foundation.Universe
open Ty
open Omega (Term)
open Omega.Term (valid rename up under liftSub inst)

universe u

abbrev Env := Nat → Subset.{u}
def emptyEnv : Env.{u} := fun _ => Ty.empty

def push (A : Subset.{u}) (ρ : Env.{u}) : Env.{u}
  | 0 => A
  | i+1 => ρ i

noncomputable section

def eval (ρ : Env.{u}) : Term → Subset
  | .bot => Ty.empty
  | .lit v => one (runtime v)
  | .var n => ρ n
  | .join a b => eval ρ a ⋓ eval ρ b
  | .meet a b => eval ρ a ⋒ eval ρ b
  | .neg a => ∼ₜ eval ρ a
  | .prod a b => product (eval ρ a) (eval ρ b)
  | .arr a b => arrow (eval ρ a) (eval ρ b)
  | .iUnion a b => fun v => ∃ x, eval ρ a x ∧ eval (push (one x) ρ) b v
  | .all b => fun v => ∀ X : Subset, eval (push X ρ) b v
  | .box a => boxes (eval ρ a)

theorem scope_eq {t n} (s : valid n t) {ρ σ : Env.{u}}
    (e : ∀ i, i < n → ρ i = σ i) : eval ρ t = eval σ t := by
  have ext {n} {ρ σ : Env.{u}} (h : ∀ i, i < n → ρ i = σ i) (X : Subset.{u}) :
      ∀ i, i < n+1 → push X ρ i = push X σ i := by
    rintro (_|i) k
    · rfl
    · exact h i (Nat.lt_of_succ_lt_succ k)
  induction t generalizing n ρ σ <;>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at s <;> simp only [eval]
  case var i => exact e i s
  case iUnion a b l r =>
    funext x; apply propext; exact exists_congr fun y => by rw [l s.1 e,r s.2 (ext e _)]
  case all k =>
    funext x; apply propext; exact forall_congr' fun X => by rw [k s (ext e X)]
  all_goals first | rfl | (rename_i l r; rw [l s.1 e,r s.2 e]) | (rename_i k; rw [k s e])

theorem closed {t} (s : valid 0 t) (ρ σ : Env.{u}) : eval ρ t = eval σ t := scope_eq s (by intro i h; omega)

theorem eval_rename (ρ : Env.{u}) (r) (t : Term) : eval ρ (t.rename r) = eval (ρ ∘ r) t := by
  have shift (ρ : Env.{u}) (r : Nat → Nat) (X) :
      (push X ρ ∘ T.liftRen r) = push X (ρ ∘ r) := by funext i; cases i <;> rfl
  induction t generalizing ρ r <;> simp only [eval,rename, *] <;> rfl

theorem eval_up (ρ : Env.{u}) (X) (t : Term) : eval (push X ρ) t.up = eval ρ t :=
  eval_rename _ _ _

theorem eval_under (ρ : Env.{u}) (X Y) (t : Term) :
    eval (push X (push Y ρ)) t.under = eval (push X ρ) t := by
  rw [under,eval_rename]
  exact congrArg (fun σ => eval σ t) (funext fun i => by cases i <;> rfl)

theorem eval_bind (ρ : Env.{u}) (s) (t : Term) :
    eval ρ (t.bind s) = eval (fun i => eval ρ (s i)) t := by
  have shift (x : Subset.{u}) (ρ : Env.{u}) (s : Nat → Term) :
      (fun i => eval (push x ρ) (liftSub s i)) = push x (fun i => eval ρ (s i)) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact eval_up ρ x (s i)
  induction t generalizing s ρ <;> simp only [Term.bind,eval, *]

theorem eval_inst (ρ : Env.{u}) (body arg : Term) :
    eval ρ (body.inst arg) = eval (push (eval ρ arg) ρ) body := by
  rw [inst,eval_bind]
  congr 1; funext i; cases i <;> rfl

end
end ProofSTT.Foundation.Universe
