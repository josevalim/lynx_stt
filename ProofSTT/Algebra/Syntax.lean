import ProofSTT.Machine

/-!
The object language has one sort of variables, ranging over subsets of the value
domain. Only type expressions and finite program syntax occur in the input.
The default arrow is a total input/output contract. See Guarded.lean for a
translation into arrows restricted to callable values.
-/
namespace ProofSTT.Algebra
open Ty

abbrev SetV := Ty Val
abbrev Model := Nat → SetV

def push {α : Type} (x : α) (r : Nat → α) : Nat → α
  | 0 => x
  | i+1 => r i

/-- Domain constants name a few concrete values. Arbitrary singletons can
also be bound by quantification. -/
inductive T where
  | bot
  | nil
  | atom (name : String)
  | lam (body : Expr)
  | var (index : Nat)
  | join (a b : T)
  | meet (a b : T)
  | neg (a : T)
  | prod (a b : T)
  | arr (a b : T)
  | all (body : T)
  deriving Repr, DecidableEq, Inhabited

def pair (A B : SetV) : SetV
  | .cons x y => A x ∧ B y
  | _ => False

/-- The algebra can be interpreted in any deterministic extension of
successful calls. The program rule also needs forward execution steps
(see Compatible). This parameter exists only in the metatheory. -/
structure Behavior where
  returns : Val → Val → Val → Prop
  includes {f x y} : (Cmd.call f x).Runs y → returns f x y
  unique {f x y z} : returns f x y → returns f x z → y = z

def runtime : Behavior where
  returns f x y := (Cmd.call f x).Runs y
  includes := id
  unique := Cmd.deterministic

def Behavior.arrow (r : Behavior) (A B : SetV) : SetV :=
  fun f => ∀ x, A x → ∃ y, r.returns f x y ∧ B y

abbrev contract := runtime.arrow

namespace T
def eval (arrow : SetV → SetV → SetV) (ρ : Model) : T → SetV
  | .bot => empty
  | .nil => one .nil
  | .atom a => one (.atom a)
  | .lam b => one (.closure b [])
  | .var i => ρ i
  | .join a b => eval arrow ρ a ⋓ eval arrow ρ b
  | .meet a b => eval arrow ρ a ⋒ eval arrow ρ b
  | .neg a => ∼ₜ (eval arrow ρ a)
  | .prod a b => pair (eval arrow ρ a) (eval arrow ρ b)
  | .arr a b => arrow (eval arrow ρ a) (eval arrow ρ b)
  | .all b => fun v => ∀ A : SetV, eval arrow (push A ρ) b v

abbrev interp (t : T) (r : Behavior) (ρ : Model) := eval r.arrow ρ t
abbrev den (t : T) (ρ : Model) := eval contract ρ t

def scopedAt (n : Nat) : T → Bool
  | .var i => i < n
  | .join a b | .meet a b | .prod a b | .arr a b => scopedAt n a && scopedAt n b
  | .neg a => scopedAt n a
  | .all b => scopedAt (n+1) b
  | _ => true

theorem closed_eval {n : Nat} {t : T} (h : t.scopedAt n) {ρ σ : Model}
    (eq : ∀ i, i < n → ρ i = σ i) (op : SetV → SetV → SetV) :
    eval op ρ t = eval op σ t := by
  induction t generalizing n ρ σ <;> simp [scopedAt] at h <;> simp only [eval]
  case var => exact eq _ h
  case all b ih =>
    have same (X : SetV) : eval op (push X ρ) b = eval op (push X σ) b := by
      apply ih h
      intro i hi
      cases i with
      | zero => rfl
      | succ i => exact eq i (Nat.lt_of_succ_lt_succ hi)
    simp only [same]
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
  | c => c

theorem eval_rename (c : T) (r : Nat → Nat) (ρ : Model) (op : SetV → SetV → SetV) :
    eval op ρ (c.rename r) = eval op (ρ ∘ r) c := by
  induction c generalizing r ρ <;> simp [rename, eval, *]
  have h (x : SetV) : push x ρ ∘ liftRen r = push x (ρ ∘ r) := by
    funext i
    cases i <;> rfl
  simp [h]

def up := rename Nat.succ

@[simp] theorem eval_up (c : T) (A : SetV) (ρ : Model) (op : SetV → SetV → SetV) :
    eval op (push A ρ) c.up = eval op ρ c := eval_rename c _ _ _

theorem interp_up (r : Behavior) (c : T) (A : SetV) (ρ : Model) :
    c.up.interp r (push A ρ) = c.interp r ρ := eval_up c A ρ _

theorem den_up (c : T) (A : SetV) (ρ : Model) :
    c.up.den (push A ρ) = c.den ρ := eval_up c A ρ _

def liftSub (s : Nat → T) := push (.var 0) (fun i => (s i).up)

def bind (s : Nat → T) : T → T
  | .var i => s i
  | .join a b => .join (bind s a) (bind s b)
  | .meet a b => .meet (bind s a) (bind s b)
  | .neg a => .neg (bind s a)
  | .prod a b => .prod (bind s a) (bind s b)
  | .arr a b => .arr (bind s a) (bind s b)
  | .all b => .all (bind (liftSub s) b)
  | c => c

theorem eval_bind (c : T) (s : Nat → T) (ρ : Model) (op : SetV → SetV → SetV) :
    eval op ρ (c.bind s) = eval op (fun i => eval op ρ (s i)) c := by
  induction c generalizing s ρ <;> simp [bind, eval, *]
  have h (x : SetV) : (fun i => eval op (push x ρ) (liftSub s i)) =
      push x (fun i => eval op ρ (s i)) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact eval_up (s i) _ _ _
  simp [h]

def inst (body arg : T) := body.bind (push arg T.var)

theorem eval_inst (body arg : T) (ρ : Model) (op : SetV → SetV → SetV) :
    eval op ρ (body.inst arg) = eval op (push (eval op ρ arg) ρ) body := by
  unfold inst
  rw [eval_bind]
  congr 1
  funext i
  cases i <;> rfl

theorem interp_inst (r : Behavior) (body arg : T) (ρ : Model) :
    (body.inst arg).interp r ρ = body.interp r (push (arg.interp r ρ) ρ) := eval_inst body arg ρ _

theorem den_inst (body arg : T) (ρ : Model) :
    (body.inst arg).den ρ = body.den (push (arg.den ρ) ρ) := eval_inst body arg ρ _

end T
end ProofSTT.Algebra
