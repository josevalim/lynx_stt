import ProofSTT.Foundation.Hierarchy.Rank.Environment

/-! Local equations on a table. They constrain all inputs to a clause,
including malformed children. Agreement is needed only on actual codes. -/
namespace ProofSTT.Foundation.Hierarchy.Rank
open Ty
open Truth (unary binary)

variable {n i j : Nat}

def Initial (h : i ≤ n) (R : Table n) :=
  ∀ c, get h R (init n) (unary 2 c) = empty

def Basic (h : i ≤ n) (R : Table n) (e : Env n) :=
  get h R e (unary 0 .nil) = empty ∧
  (∀ c, get h R e (unary 3 c) = ∼ₜ get h R e c) ∧
  ∀ x y, get h R e (binary 5 x y) = get h R e x ⋓ get h R e y ∧
         get h R e (binary 6 x y) = get h R e x ⋒ get h R e y ∧
         get h R e (binary 7 x y) = product (get h R e x) (get h R e y)

def Runtime (R : Table n) (e : Env n) :=
  (∀ v, get (Nat.zero_le n) R e (unary 1 v) = one v) ∧
  ∀ x y, get (Nat.zero_le n) R e (binary 8 x y) =
    ordinary (get (Nat.zero_le n) R e x) (get (Nat.zero_le n) R e y)

def Boxing (h : i+1 ≤ n) (R : Table n) (e : Env n) :=
  ∀ c, get h R e (unary 10 c) = one (box (get (Nat.le_of_succ_le h) R e c))

def Variables (h : i ≤ n) (k : j ≤ n) (R : Table n) (e : Env n) :=
  ∀ X : SetAt j, get h R (cons k X e) (unary 2 .nil) = slot X i ∧
    ∀ c, get h R (cons k X e) (unary 2 (.cons .nil c)) = get h R e (unary 2 c)

def Binders (h : i ≤ n) (k : j ≤ n) (R : Table n) (e : Env n) :=
  (∀ c, get h R e (binary 4 (T.encode j) c) =
    fun x => ∀ X : SetAt j, get h R (cons k X e) c x) ∧
  ∀ c d, get h R e (binary 9 (T.encode j) (.cons c d)) =
    fun x => ∃ v, get k R e c v ∧ get h R (cons k (one v) e) d x

structure Correct (R : Table n) : Prop where
  init : ∀ i (h : i ≤ n), Initial h R
  base : ∀ e, Runtime R e
  box : ∀ e i (h : i+1 ≤ n), Boxing h R e
  basic : ∀ e i (h : i ≤ n), Basic h R e
  vars : ∀ e i (h : i ≤ n) j (k : j ≤ n), Variables h k R e
  binders : ∀ e i (h : i ≤ n) j (k : j ≤ n), Binders h k R e

theorem exists_correct (n) : Correct (semantic n) := by
  constructor
  · intro i h c; rw [semantic_get,lookup_init]; rfl
  · intro e; constructor
    · intro v; rw [semantic_get]; rfl
    · intro x y; simp only [semantic_get]; rfl
  · intro e i h c; simp only [semantic_get]; rfl
  · intro e i h
    refine ⟨?_,?_,?_⟩
    · rw [semantic_get]; rfl
    · intro c; simp only [semantic_get]; rfl
    · intro x y; simp only [semantic_get]; exact ⟨rfl,rfl,rfl⟩
  · intro e i h j k X
    constructor
    · rw [semantic_get,lookup_cons]; rfl
    · intro c; rw [semantic_get,lookup_cons,semantic_get]; rfl
  · intro e i h j k
    constructor
    · intro c
      simp only [semantic_get,lookup_cons,binary,unary,parse,Truth.index_encode]
      rfl
    · intro c d
      simp only [semantic_get,lookup_cons,binary,unary,parse,Truth.index_encode]
      rfl

variable {R : Table n} (w : Correct R)
include w

theorem Correct.variable (h : i ≤ n) {e : Env n} (s : Stack n e) (l : Nat) :
    get h R e (unary 2 (T.encode l)) = lookup e l i := by
  induction s generalizing l with
  | init =>
    rw [lookup_init]
    exact w.init _ h _
  | @cons j e k X _ ih =>
    rw [lookup_cons]
    cases l with
    | zero => exact (w.vars e i h j k X).1
    | succ l => exact ((w.vars e i h j k X).2 _).trans (ih l)

theorem Correct.agrees (t : Term) (h : i ≤ n) {Γ} (s : t.valid Γ i)
    (b : t.bounded n) {e : Env n} (st : Stack n e) :
    get h R e (code t) = Term.eval (lookup e) i t := by
  induction t generalizing i Γ e <;> simp only [Term.valid,Term.bounded,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq] at s b
  case bot => exact (w.basic e i h).1
  case lit v => subst i; exact (w.base e).1 v
  case var l => exact w.variable h st l
  case neg t ih => rw [code,(w.basic e i h).2.1,ih h s b st]; rfl
  case join a b' l r =>
    rw [code,((w.basic e i h).2.2 _ _).1,l h s.1 b.1 st,r h s.2 b.2 st]; rfl
  case meet a b' l r =>
    rw [code,((w.basic e i h).2.2 _ _).2.1,l h s.1 b.1 st,r h s.2 b.2 st]; rfl
  case prod a b' l r =>
    rw [code,((w.basic e i h).2.2 _ _).2.2,l h s.1 b.1 st,r h s.2 b.2 st]; rfl
  case arr a b' l r =>
    obtain ⟨⟨rfl,m⟩,q⟩ := s
    rw [code,(w.base e).2,l h m b.1 st,r h q b.2 st]; rfl
  case box a ih =>
    cases i with
    | zero => contradiction
    | succ i =>
      rw [code,w.box e i h,ih (Nat.le_of_succ_le h) s b st]; rfl
  case all j t ih =>
    rw [code,(w.binders e _ h _ b.1).1]
    funext x; apply propext; apply forall_congr'
    intro X; rw [ih h s b.2 (.cons b.1 X st),lookup_cons]
  case iUnion j a d l r =>
    rw [code,(w.binders e _ h _ b.1.1).2,l b.1.1 s.1 b.1.2 st]
    funext x; apply propext; apply exists_congr
    intro X; rw [r h s.2 b.2 (.cons b.1.1 (one X) st),lookup_cons]

end ProofSTT.Foundation.Hierarchy.Rank
