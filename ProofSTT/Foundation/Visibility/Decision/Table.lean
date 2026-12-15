import ProofSTT.Foundation.Visibility.Decision.Evaluate

/-! A truth table over triples of runtime values (point, bit stack,
syntax tree) is a single set of runtime values. Only the displayed
equations are used when reading a table. -/
namespace ProofSTT.Foundation.Boundary.Visibility.Decision
open Ty Execution T
open Hierarchy.Truth (code parse unary binary index)

variable {a b t : T} {A B M : VTy} {ρ σ : Model} {v x y z f e : Val} {n k : Nat}
variable {mode side : Bool}

def row (M : VTy) (s : Bool) (e c : Val) := M (.cons (flag s) (.cons e c))

structure Laws (mode s : Bool) (M : VTy) : Prop where
  bot : ∀ e, ¬row M s e (unary 0 .nil)
  lit : ∀ e x, row M s e (unary 1 x) ↔ x = point mode s
  start : ∀ x, ¬row M s .nil (unary 2 x)
  first : ∀ e l r, row M s (.cons (.cons l r) e) (unary 2 .nil) ↔ (if s then r else l) = .nil
  later : ∀ e v x, row M s (.cons v e) (unary 2 (.cons .nil x)) ↔ row M s e (unary 2 x)
  neg : ∀ e x, row M s e (unary 3 x) ↔ ¬row M s e x
  all : ∀ e x, row M s e (unary 4 x) ↔
    ((row M s (extend e false false) x ∧ row M s (extend e false true) x) ∧
      row M s (extend e true false) x) ∧ row M s (extend e true true) x
  join : ∀ e x y, row M s e (binary 5 x y) ↔ row M s e x ∨ row M s e y
  meet : ∀ e x y, row M s e (binary 6 x y) ↔ row M s e x ∧ row M s e y
  prod : ∀ e x y, ¬row M s e (binary 7 x y)
  arr : ∀ e x y, row M s e (binary 8 x y) ↔
    s = true ∧ (mode = true → row M false e x → row M false e y)

def table (mode : Bool) : VTy
  | .cons s (.cons e c) => runAt mode (decide (s = .nil)) e (parse c) = true
  | _ => False

theorem at_row (mode s e c) : row (table mode) s e c ↔ runAt mode s e (parse c) = true := by
  cases s <;> rfl

theorem imp_bool (b x y : Bool) :
    ((!b || !x || y) = true) ↔ (b = true → x = true → y = true) := by
  cases b <;> cases x <;> cases y <;> decide

theorem solution (mode s) : Laws mode s (table mode) where
  bot e := by rw [at_row]; change ¬(false = true); decide
  lit e x := by rw [at_row]; exact decide_eq_true_iff
  start x := by
    rw [at_row]; change ¬bit s .nil (index x) = true
    cases index x <;> simp [bit]
  first e l r := by rw [at_row]; exact decide_eq_true_iff
  later e v x := by rw [at_row,at_row]; cases v <;> rfl
  neg e x := by
    rw [at_row,at_row]
    change (!runAt mode s e (parse x)) = true ↔ _
    simp
  all e x := by
    simp only [at_row,← Bool.and_eq_true]
    rfl
  join _ _ _ := by simp only [at_row,← Bool.or_eq_true]; rfl
  meet _ _ _ := by simp only [at_row,← Bool.and_eq_true]; rfl
  prod _ _ _ := by rw [at_row]; change ¬(false = true); decide
  arr e x y := by
    rw [at_row,at_row,at_row,← imp_bool,← Bool.and_eq_true]
    rfl

inductive Stack : Val → Prop
  | nil : Stack .nil
  | cons {e : Val} (l r : Bool) : Stack e → Stack (extend e l r)

theorem Laws.lookup (h : Laws mode side M) (s : Stack e) (n) :
    row M side e (code (.var n)) ↔ bit side e n = true := by
  induction s generalizing n with
  | nil =>
    cases n <;> exact iff_of_false (h.start _) (by simp [bit])
  | @cons e l r _ ih =>
    cases n with
    | zero => exact (h.first ..).trans (decide_eq_true_iff ..).symm
    | succ k => exact (h.later ..).trans (ih k)

theorem read (h : ∀ s, Laws mode s M) (s : Stack e) (p : plain t) (z : Bool) :
    row M z e (code t) ↔ runAt mode z e t = true := by
  induction t generalizing e z with
  | bot => exact iff_of_false ((h z).bot _) (by simp [runAt])
  | lit x => exact ((h z).lit ..).trans (decide_eq_true_iff ..).symm
  | var n => exact (h z).lookup s n
  | neg a ih =>
    rw [code,(h z).neg,ih s p,runAt]
    simp
  | all b ih =>
    rw [code,(h z).all,ih (.cons _ _ s) p,ih (.cons _ _ s) p,
        ih (.cons _ _ s) p,ih (.cons _ _ s) p]
    simp only [runAt,Bool.and_eq_true]
  | join a b l r | meet a b l r =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp p
    simp only [code,(h z).join,(h z).meet,l s u,r s v,runAt,Bool.or_eq_true,Bool.and_eq_true]
  | prod => exact iff_of_false ((h z).prod _ _ _) (by simp [runAt])
  | arr a b l r =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp p
    rw [code,(h z).arr,l s u,r s v,runAt,Bool.and_eq_true,imp_bool]
  | iUnion => simp [plain,fragment] at p

end ProofSTT.Foundation.Boundary.Visibility.Decision
