import ProofSTT.Foundation.Visibility.Data
import ProofSTT.Foundation.Hierarchy.Truth.Code

/-!
Two test points. With mode off the closure diverges everywhere,
with mode on it succeeds exactly at nil and returns nil there.
The only other point needed for evaluating a plain type is nil.
Each stack frame therefore contains two bits, even for nested type
quantifiers ranging over arbitrary subsets of the carrier.
-/
namespace ProofSTT.Foundation.Boundary.Visibility.Decision
open Ty Execution T
open Hierarchy.Truth (code parse unary binary index)

variable {a b t : T} {A B M : VTy} {ρ σ : Model} {v x y z f e : Val} {n k : Nat}
variable {mode side : Bool}

def point (mode side : Bool) : Val :=
  if side then (if mode then Selective.fn else forever) else .nil

theorem point_neq (mode) : point mode true ≠ .nil := by cases mode <;> decide

def flag (b : Bool) := if b then Val.nil else Val.atom "no"
def extend (e : Val) (l r : Bool) := Val.cons (.cons (flag l) (flag r)) e

def bit (side : Bool) : Val → Nat → Bool
  | .cons (.cons l r) _, 0 => decide ((if side then r else l) = .nil)
  | .cons _ e, n+1 => bit side e n
  | _, _ => false

def runAt (mode : Bool) (side : Bool) (e : Val) : T → Bool
  | .bot | .prod .. | .iUnion .. => false
  | .arr a b => side && (!mode || !(runAt mode false e a) || runAt mode false e b)
  | .var n => bit side e n
  | .lit v => decide (v = point mode side)
  | .neg t => !(runAt mode side e t)
  | .join a b => runAt mode side e a || runAt mode side e b
  | .meet a b => runAt mode side e a && runAt mode side e b
  | .all b => runAt mode side (extend e false false) b &&
      runAt mode side (extend e false true) b &&
      runAt mode side (extend e true false) b &&
      runAt mode side (extend e true true) b

def Reads (mode : Bool) (e : Val) (ρ : Model) :=
  ∀ s n, bit s e n = true ↔ ρ n (point mode s)

theorem Reads.next {l r : Bool} (p : Reads mode e ρ)
    (u : l = true ↔ A .nil) (v : r = true ↔ A (point mode true)) :
    Reads mode (extend e l r) (push A ρ) := by
  rintro s (_|n)
  · cases s <;> cases l <;> cases r <;> simp [extend,bit,flag,push,point] at * <;> assumption
  exact p s n

theorem Reads.some (p : Reads mode e ρ) (l r) :
    ∃ A, Reads mode (extend e l r) (push A ρ) := by
  let A : VTy := fun x => (x = .nil ∧ l) ∨ (x = point mode true ∧ r)
  exact ⟨A,p.next (by simp [A,Ne.symm (point_neq mode)]) (by simp [A,point_neq])⟩

theorem atSelective (A B : VTy) : ordinary A B Selective.fn ↔ (A .nil → B .nil) := by
  have t : (Cmd.call Selective.fn .nil).Runs .nil := ⟨3,rfl⟩
  have u := (@Selective.outside []).proves.valid (fun _ => empty) (by simp [Satisfies])
    Selective.fn rfl
  constructor
  · exact fun h k => (h.2 _ k).2 _ t
  intro k
  refine ⟨trivial,fun x a => ?_⟩
  by_cases m : x = .nil
  · subst x
    exact ⟨success_no_error t,fun _ e => Cmd.deterministic t e ▸ k a⟩
  exact ⟨(u.2 x m).1,fun y e => ((u.2 x m).2 y e).elim⟩

theorem atForever (A B : VTy) : ordinary A B forever :=
  ⟨trivial,fun x _ => ⟨((Execution.diverges_iff ..).mp (forever_diverges x)).1,fun y k =>
    (((Execution.diverges_iff ..).mp (forever_diverges x)).2 ⟨y,k⟩).elim⟩⟩

theorem runAt_iff (h : plain t) (p : Reads mode e ρ) (s) :
    runAt mode s e t = true ↔ t.den ρ (point mode s) := by
  induction t generalizing e ρ s with
  | bot => exact iff_of_false (by simp [runAt]) id
  | prod => cases s <;> cases mode <;> exact iff_of_false (by simp [runAt]) id
  | var n => exact p s n
  | lit x => simp [runAt,den,one,eq_comm]
  | neg a ih =>
    rw [runAt,Bool.not_eq_true',← Bool.not_eq_true]
    exact not_congr (ih h p s)
  | join a b l r | meet a b l r =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    simp only [runAt,Bool.or_eq_true,Bool.and_eq_true,l u p,r v p]
    rfl
  | arr a b l r =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    cases s with
    | false => exact iff_of_false (by simp [runAt]) (fun h => h.1)
    | true =>
      cases mode with
      | false => exact iff_of_true (by simp [runAt]) (atForever _ _)
      | true =>
        refine Iff.trans ?_ (atSelective _ _).symm
        simp only [runAt,Bool.true_and,Bool.or_eq_true,
          Bool.not_eq_true',← Bool.not_eq_true,l u p,r v p]
        exact Classical.or_iff_not_imp_left.trans (by simp; rfl)
  | all b ih =>
    rw [runAt,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
    constructor
    · intro k X
      classical
      have m := p.next (A := X) (l := decide (X .nil)) (r := decide (X (point mode true)))
        (by simp) (by simp)
      apply (ih h m s).mp
      cases decide (X .nil) <;> cases decide (X (point mode true)) <;>
        first | exact k.1.1.1 | exact k.1.1.2 | exact k.1.2 | exact k.2
    · intro k
      have m (l r) : runAt mode s (extend e l r) b = true := by
        obtain ⟨A,t⟩ := p.some l r
        exact (ih h t s).mpr (k A)
      exact ⟨⟨⟨m _ _,m _ _⟩,m _ _⟩,m _ _⟩
  | iUnion => simp [plain,fragment] at h

def blank : Model := fun _ => empty

theorem evaluate (mode) (h : plain t) :
    runAt mode true .nil t = true ↔ t.den blank (point mode true) :=
  runAt_iff h (by intro s n; cases n <;> exact iff_of_false (by simp [bit]) id) _

end ProofSTT.Foundation.Boundary.Visibility.Decision
