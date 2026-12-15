import ProofSTT.Foundation.Static.Fixed

/-!
Two independently useful fragments. In recursive data a variable may
occur under products and Booleans. Each arrow starts a closed expression,
so it can refer to its own recursive types but never to an enclosing
recursive variable. We allow quantification outside arrow tests for a
second comparison. Both check positivity of every recursive definition.
-/
namespace ProofSTT.Foundation.Static
open Algebra.Static

def allowed (quantify : Bool) (n : Nat) : Form → Bool
  | .nil | .atom _ | .bot => true
  | .observer => false
  | .var i => decide (i < n)
  | .neg t => allowed quantify n t
  | .join a b | .meet a b | .prod a b => allowed quantify n a && allowed quantify n b
  | .arr a b => allowed false 0 a && allowed false 0 b
  | .all b => quantify && allowed quantify (n+1) b
  | .least b => allowed quantify (n+1) b && (convert b).positive
  | .guarded b => allowed quantify (n+1) b && (convert b).positive && b.guards 0

def regular := allowed false 0

theorem ordinary_allowed {t : Form} (h : t.ordinary) (n : Nat) : allowed false n t := by
  induction t generalizing n <;> simp only [Form.ordinary,Bool.and_eq_true] at h <;>
    try contradiction
  case neg ih => exact ih h n
  case arr l r => exact Bool.and_eq_true_iff.mpr ⟨l h.1 0,r h.2 0⟩
  case join l r | meet l r | prod l r =>
    exact Bool.and_eq_true_iff.mpr ⟨l h.1 n,r h.2 n⟩
  all_goals rfl

theorem sorted {q n t} (h : allowed q n t) : (convert t).scopedAt n := by
  induction t generalizing n q <;> simp only [allowed,Bool.and_eq_true] at h
  case arr a b l r =>
    exact T.weaken (n := 0)
      (a := .arr (convert a) (convert b)) (Bool.and_eq_true_iff.mpr ⟨l h.1,r h.2⟩)
      (Nat.zero_le _)
  case guarded b ih => exact T.scoped_mu (ih h.1.1)
  case least b ih => exact T.scoped_mu (ih h.1)
  case all b ih => exact ih h.2
  case neg ih => exact ih h
  case join l r | meet l r | prod l r => exact Bool.and_eq_true_iff.mpr ⟨l h.1,r h.2⟩
  case var => exact h
  all_goals first | contradiction | rfl

/-- At each rank in a finite simulation, only these arrow tests are
needed. We inspect pairs to arbitrary depth before descending a rank. -/
def observations : Form → List Form
  | .neg t | .least t | .guarded t | .all t => observations t
  | .join a b | .meet a b | .prod a b => observations a ++ observations b
  | .arr a b => [.arr a b]
  | _ => []

def pureData (n : Nat) (t : Form) := allowed true n t && (observations t).isEmpty
def data := pureData 0

def depth : Form → Nat
  | .neg t | .least t | .guarded t | .all t => depth t
  | .join a b | .meet a b | .prod a b => max (depth a) (depth b)
  | .arr a b => max (depth a) (depth b) + 1
  | _ => 0

def smallerTests : Form → List Form
  | .arr a b => [a,b]
  | _ => []

theorem observed_arrow {t a b : Form} {q n} (h : allowed q n t)
    (m : Form.arr a b ∈ observations t) :
    regular a ∧ regular b ∧ depth a < depth t ∧ depth b < depth t := by
  induction t generalizing n <;>
    simp only [allowed,Bool.and_eq_true] at h <;>
    simp only [observations,List.not_mem_nil,List.mem_append,List.mem_singleton,
      Form.arr.injEq, depth] at m ⊢ <;> try contradiction
  case arr =>
    obtain ⟨rfl,rfl⟩ := m
    exact ⟨h.1,h.2,by omega,by omega⟩
  case join l r | meet l r | prod l r =>
    rcases m with v|v
    · obtain ⟨x,y,i,j⟩ := l h.1 v; exact ⟨x,y,by omega,by omega⟩
    · obtain ⟨x,y,i,j⟩ := r h.2 v; exact ⟨x,y,by omega,by omega⟩
  case neg ih => exact ih h m
  case all ih => exact ih h.2 m
  case guarded ih => exact ih h.1.1 m
  case least ih => exact ih h.1 m

def translateRecursive (t : Form) := if regular t then some (convert t) else none

theorem compatible {t : Form} (h : t.ordinary) : translateRecursive t = compile t := by
  simp [translateRecursive,compile,regular,h,ordinary_allowed h]

end ProofSTT.Foundation.Static
