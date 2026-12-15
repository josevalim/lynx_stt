import ProofSTT.Foundation.Omega.Domain

/-!
The uniform grammar at the limit. The interpretation of the one box
constructor is componentwise on finite ranks. All quantification uses
the full limit domain. In particular there is no constructor that
accepts a rank predicate, a truth predicate or a semantic function.
-/
namespace ProofSTT.Foundation.Omega
open Ty

abbrev Env := Nat → Subset
def emptyEnv : Env := fun _ => Ty.empty

def product (A B : Subset) : Subset
  | .pair x y => A x ∧ B y
  | _ => False

theorem product_one (x y) : product (one x) (one y) = one (.pair x y) := by
  funext v
  cases v <;> simp [product,one]

theorem slice_product (i) (A B : Subset) :
    slice i (product A B) = Hierarchy.product (slice i A) (slice i B) := by
  funext v
  cases i with
  | zero =>
    change Val at v
    rw [Hierarchy.base_product]
    cases v <;> rfl
  | succ i =>
    change Hierarchy.Tier (Hierarchy.Domain i) at v
    cases v with
    | box => simp [slice,embed,tree,product,Hierarchy.product,Hierarchy.node]
    | pair a b => exact propext (Hierarchy.at_node (i := i+1) (slice _ A) (slice _ B) a b).symm

def arrow (A B : Subset) := spread (i := 0) (ordinary (slice 0 A) (slice 0 B))

inductive Term where
  | bot
  | lit (value : Val)
  | var (index : Nat)
  | join (a b : Term)
  | meet (a b : Term)
  | neg (a : Term)
  | prod (a b : Term)
  | arr (a b : Term)
  | iUnion (domain body : Term)
  | all (body : Term)
  | box (a : Term)
  deriving Repr, DecidableEq, Inhabited

namespace Term

def eval (ρ : Env) : Term → Subset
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

def valid (n : Nat) : Term → Bool
  | .bot | .lit _ => true
  | .var k => k < n
  | .neg a | .box a => valid n a
  | .join a b | .meet a b | .prod a b | .arr a b => valid n a && valid n b
  | .iUnion a b => valid n a && valid (n+1) b
  | .all b => valid (n+1) b

theorem scope_eq {t n} (s : valid n t) {ρ σ : Env}
    (e : ∀ i, i < n → ρ i = σ i) : eval ρ t = eval σ t := by
  have ext {n} {ρ σ : Env} (h : ∀ i, i < n → ρ i = σ i) (X : Subset) :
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

theorem closed {t} (s : valid 0 t) (ρ σ : Env) : eval ρ t = eval σ t := scope_eq s (by intro i h; omega)

theorem weaken {t n} (s : valid n t) {m} (h : n ≤ m) : valid m t := by
  induction t generalizing n m <;>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at s ⊢
  case var => omega
  case iUnion l r => exact ⟨l s.1 h,r s.2 (Nat.succ_le_succ h)⟩
  case all k => exact k s (Nat.succ_le_succ h)
  all_goals first | rfl | (rename_i l r; exact ⟨l s.1 h,r s.2 h⟩) | (rename_i k; exact k s h)

def rename (r : Nat → Nat) : Term → Term
  | .bot => .bot
  | .lit v => .lit v
  | .var k => .var (r k)
  | .neg a => .neg (rename r a)
  | .join a b => .join (rename r a) (rename r b)
  | .meet a b => .meet (rename r a) (rename r b)
  | .prod a b => .prod (rename r a) (rename r b)
  | .arr a b => .arr (rename r a) (rename r b)
  | .iUnion a b => .iUnion (rename r a) (rename (T.liftRen r) b)
  | .all b => .all (rename (T.liftRen r) b)
  | .box a => .box (rename r a)

def up := rename Nat.succ
def under := rename (T.liftRen Nat.succ)

theorem eval_rename (ρ : Env) (r) (t : Term) : eval ρ (t.rename r) = eval (ρ ∘ r) t := by
  have shift (ρ : Env) (r : Nat → Nat) (X) :
      (push X ρ ∘ T.liftRen r) = push X (ρ ∘ r) := by funext i; cases i <;> rfl
  induction t generalizing ρ r <;> simp only [eval,rename, *] <;> rfl

theorem eval_up (ρ : Env) (X) (t : Term) : eval (push X ρ) t.up = eval ρ t :=
  eval_rename _ _ _

theorem eval_under (ρ : Env) (X Y) (t : Term) :
    eval (push X (push Y ρ)) t.under = eval (push X ρ) t := by
  rw [under,eval_rename]
  exact congrArg (fun σ => eval σ t) (funext fun i => by cases i <;> rfl)

theorem valid_rename {t : Term} {n m} (h : t.valid n) {r : Nat → Nat}
    (e : ∀ i, i < n → r i < m) : (t.rename r).valid m := by
  have ext {n m} {r : Nat → Nat} (e : ∀ i, i < n → r i < m) :
      ∀ i, i < n+1 → T.liftRen r i < m+1 := by
    rintro (_|i) l
    · exact Nat.zero_lt_succ _
    · exact Nat.succ_lt_succ (e i (Nat.lt_of_succ_lt_succ l))
  induction t generalizing n m r <;>
    simp only [valid,rename,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  case iUnion l k => exact ⟨l h.1 e,k h.2 (ext e)⟩
  case all k => exact k h (ext e)
  all_goals first | rfl | exact e _ h | (rename_i l k; exact ⟨l h.1 e,k h.2 e⟩) |
    (rename_i k; exact k h e)

theorem valid_up {n} {t : Term} (h : t.valid n) : t.up.valid (n+1) :=
  valid_rename h (fun _ k => Nat.succ_lt_succ k)

end Term
end ProofSTT.Foundation.Omega
