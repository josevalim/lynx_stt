import ProofSTT.Foundation.Ordinary
import ProofSTT.Foundation.Values

/-!
The revised object language. Literals are finite runtime values. Both
binders extend a single stack of sets. At a value binder the new entry
is the singleton of the selected value. Neither a predicate nor a Lean
function can be supplied as a type or as a binder body.
-/
namespace ProofSTT.Foundation
open Ty

abbrev Model := Nat → VTy
abbrev Arrow := VTy → VTy → VTy

def push {α : Type} (x : α) (ρ : Nat → α) : Nat → α
  | 0 => x
  | i+1 => ρ i

def pair (A B : VTy) : VTy
  | .cons x y => A x ∧ B y
  | _ => False

theorem pair_sub {A B C D : VTy} (h : A ⊑ C) (k : B ⊑ D) :
    pair A B ⊑ pair C D := by
  intro v m
  cases v <;> try contradiction
  exact ⟨h _ m.1,k _ m.2⟩

inductive T where
  | bot
  | lit (value : Val)
  | var (index : Nat)
  | join (a b : T)
  | meet (a b : T)
  | neg (a : T)
  | prod (a b : T)
  | arr (a b : T)
  | iUnion (domain body : T)
  | all (body : T)
  deriving Repr, DecidableEq, Inhabited

namespace T

def top := neg bot
def nil := lit .nil
def atom (s : String) := lit (.atom s)
def lam (body : Expr) (env : Env := []) := lit (.closure body env)
def diff (a b : T) := meet a (neg b)
def iInter (a b : T) := neg (iUnion a (neg b))
def ex (b : T) := neg (all (neg b))

def eval (op : Arrow) (ρ : Model) : T → VTy
  | .bot => empty
  | .lit v => one v
  | .var i => ρ i
  | .join a b => eval op ρ a ⋓ eval op ρ b
  | .meet a b => eval op ρ a ⋒ eval op ρ b
  | .neg a => ∼ₜ eval op ρ a
  | .prod a b => pair (eval op ρ a) (eval op ρ b)
  | .arr a b => op (eval op ρ a) (eval op ρ b)
  | .iUnion a b => fun v => ∃ x, eval op ρ a x ∧ eval op (push (one x) ρ) b v
  | .all b => fun v => ∀ A : VTy, eval op (push A ρ) b v

abbrev den (t : T) (ρ : Model) := eval ordinary ρ t

def scopedAt (n : Nat) : T → Bool
  | .bot | .lit _ => true
  | .var i => i < n
  | .join a b | .meet a b | .prod a b | .arr a b => scopedAt n a && scopedAt n b
  | .neg a => scopedAt n a
  | .all b => scopedAt (n+1) b
  | .iUnion a b => scopedAt n a && scopedAt (n+1) b

theorem closed_eval {n : Nat} {t : T} (h : t.scopedAt n) {ρ σ : Model}
    (eq : ∀ i, i < n → ρ i = σ i) (op : Arrow) : eval op ρ t = eval op σ t := by
  have extend {n} {ρ σ : Model} (e : ∀ i, i < n → ρ i = σ i) (A : VTy) :
      ∀ i, i < n+1 → push A ρ i = push A σ i := by
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact e i (Nat.lt_of_succ_lt_succ hi)
  induction t generalizing n ρ σ <;> simp [scopedAt] at h <;> simp only [eval]
  case var => exact eq _ h
  case all b i => simp only [fun X => i h (extend eq X)]
  case iUnion a b i j => simp only [i h.1 eq,fun X => j h.2 (extend eq X)]
  all_goals first | rfl | congr 1 <;> solve_by_elim [And.left, And.right]

def liftRen (r : Nat → Nat) := push 0 (fun i => (r i).succ)

def rename (r : Nat → Nat) : T → T
  | .var i => .var (r i)
  | .join a b => .join (rename r a) (rename r b)
  | .meet a b => .meet (rename r a) (rename r b)
  | .neg a => .neg (rename r a)
  | .prod a b => .prod (rename r a) (rename r b)
  | .arr a b => .arr (rename r a) (rename r b)
  | .all b => .all (rename (liftRen r) b)
  | .iUnion a b => .iUnion (rename r a) (rename (liftRen r) b)
  | c => c

theorem eval_rename (c : T) (r : Nat → Nat) (ρ : Model) (op : Arrow) :
    eval op ρ (c.rename r) = eval op (ρ ∘ r) c := by
  have h (x : VTy) (ρ : Model) (r : Nat → Nat) :
      push x ρ ∘ liftRen r = push x (ρ ∘ r) := by
    funext i; cases i <;> rfl
  induction c generalizing r ρ <;> simp [rename,eval, *]

def up := rename Nat.succ
def under := rename (liftRen Nat.succ)

@[simp] theorem eval_up (c : T) (A : VTy) (ρ : Model) (op : Arrow) :
    eval op (push A ρ) c.up = eval op ρ c := eval_rename c _ _ _

def liftSub (s : Nat → T) := push (.var 0) (fun i => (s i).up)

def bind (s : Nat → T) : T → T
  | .var i => s i
  | .join a b => .join (bind s a) (bind s b)
  | .meet a b => .meet (bind s a) (bind s b)
  | .neg a => .neg (bind s a)
  | .prod a b => .prod (bind s a) (bind s b)
  | .arr a b => .arr (bind s a) (bind s b)
  | .all b => .all (bind (liftSub s) b)
  | .iUnion a b => .iUnion (bind s a) (bind (liftSub s) b)
  | c => c

theorem eval_bind (c : T) (s : Nat → T) (ρ : Model) (op : Arrow) :
    eval op ρ (c.bind s) = eval op (fun i => eval op ρ (s i)) c := by
  have h (x : VTy) (ρ : Model) (s : Nat → T) :
      (fun i => eval op (push x ρ) (liftSub s i)) = push x (fun i => eval op ρ (s i)) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact eval_up (s i) _ _ _
  induction c generalizing s ρ <;> simp [bind,eval, *]

def inst (body arg : T) := body.bind (push arg T.var)

theorem eval_inst (body arg : T) (ρ : Model) (op : Arrow) :
    eval op ρ (body.inst arg) = eval op (push (eval op ρ arg) ρ) body := by
  unfold inst
  rw [eval_bind]
  congr 1
  funext i
  cases i <;> rfl

theorem den_inst (body arg : T) (ρ : Model) :
    (body.inst arg).den ρ = body.den (push (arg.den ρ) ρ) := eval_inst body arg ρ _

variable (op : Arrow) (ρ : Model) (a b : T) (v : Val)

@[simp] theorem eval_top : eval op ρ top = any :=
  funext fun _ => propext ⟨fun _ => trivial,fun _ e => e⟩
@[simp] theorem eval_lit (x : Val) : eval op ρ (lit x) = one x := rfl
@[simp] theorem eval_var (i : Nat) : eval op ρ (var i) = ρ i := rfl
@[simp] theorem eval_bot : eval op ρ bot = empty := rfl
@[simp] theorem eval_join : eval op ρ (join a b) v ↔ eval op ρ a v ∨ eval op ρ b v := Iff.rfl
@[simp] theorem eval_meet : eval op ρ (meet a b) v ↔ eval op ρ a v ∧ eval op ρ b v := Iff.rfl
@[simp] theorem eval_neg : eval op ρ (neg a) v ↔ ¬eval op ρ a v := Iff.rfl
@[simp] theorem eval_diff : eval op ρ (diff a b) v ↔ eval op ρ a v ∧ ¬eval op ρ b v := Iff.rfl
@[simp] theorem eval_all : eval op ρ (all a) v ↔ ∀ X, eval op (push X ρ) a v := Iff.rfl
@[simp] theorem eval_ex : eval op ρ (ex a) v ↔ ∃ X, eval op (push X ρ) a v := by simp [ex]
@[simp] theorem eval_iUnion :
    eval op ρ (iUnion a b) v ↔ ∃ x, eval op ρ a x ∧ eval op (push (one x) ρ) b v := Iff.rfl
@[simp] theorem eval_iInter :
    eval op ρ (iInter a b) v ↔ ∀ x, eval op ρ a x → eval op (push (one x) ρ) b v := by
  simp [iInter]

theorem one_sub (x : Val) (A : VTy) : one x ⊑ A ↔ A x :=
  ⟨fun h => h x rfl,by rintro h _ rfl; exact h⟩

theorem pair_one (x y : Val) : pair (one x) (one y) = one (.cons x y) := by
  funext v; cases v <;> simp [pair,one]

end T
end ProofSTT.Foundation
