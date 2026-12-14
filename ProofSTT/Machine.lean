import ProofSTT.Graph

/-! A call-by-value core. All data and closures inhabit the same carrier.
Variables are de Bruijn indices, with the most recent binding at zero. -/
namespace ProofSTT
open Ty

inductive Expr where
  | var (index : Nat)
  | atom (name : String)
  | nil
  | cons (head tail : Expr)
  | lam (body : Expr)
  | app (fn arg : Expr)
  | ifNil (test yes no : Expr)
  | recList (base step : Expr)
  deriving Repr, DecidableEq

inductive Val where
  | atom (name : String)
  | nil
  | cons (head tail : Val)
  | closure (body : Expr) (env : List Val)
  | recList (base : Val) (step : Expr) (env : List Val)
  deriving Repr

abbrev Env := List Val
inductive Cmd where
  | eval (env : Env) (e : Expr)
  | call (f x : Val)

namespace Cmd
def isNil : Val → Bool
  | .nil => true
  | _ => false

/-- One layer of evaluation, parameterized by the evaluator for smaller budgets.
In the recursion step the variables are recursive result, head, tail, then captures. -/
def layer (run : Cmd → Option Val) : Cmd → Option Val
  | .eval ρ (.var i) => ρ[i]?
  | .eval _ (.atom a) => some (.atom a)
  | .eval _ .nil => some .nil
  | .eval ρ (.cons h t) => do
    let x ← run (.eval ρ h)
    let y ← run (.eval ρ t)
    return .cons x y
  | .eval ρ (.lam b) => some (.closure b ρ)
  | .eval ρ (.app f x) => do
    let g ← run (.eval ρ f)
    let a ← run (.eval ρ x)
    run (.call g a)
  | .eval ρ (.ifNil t y n) => do
    let a ← run (.eval ρ t)
    run (.eval ρ (if isNil a then y else n))
  | .eval ρ (.recList z b) => do
    let a ← run (.eval ρ z)
    return .recList a b ρ
  | .call (.closure b ρ) a => run (.eval (a :: ρ) b)
  | .call (.recList z _ _) .nil => some z
  | .call (.recList z b ρ) (.cons h t) => do
    let a ← run (.call (.recList z b ρ) t)
    run (.eval (a :: h :: t :: ρ) b)
  | .call _ _ => none

def run : Nat → Cmd → Option Val
  | 0 => fun _ => none
  | n+1 => layer (run n)

private theorem layer_mono {f g : Cmd → Option Val}
    (h : ∀ c v, f c = some v → g c = some v) (c : Cmd) (v : Val) :
    layer f c = some v → layer g c = some v := by
  cases c with
  | eval ρ e =>
    cases e <;> simp only [layer, bind, Option.bind_eq_some_iff] <;> try exact id
    · rintro ⟨x,hx,y,hy,r⟩
      exact ⟨x,h _ _ hx,y,h _ _ hy,r⟩
    · rintro ⟨x,hx,y,hy,r⟩
      exact ⟨x,h _ _ hx,y,h _ _ hy,h _ _ r⟩
    · rintro ⟨x,hx,r⟩
      exact ⟨x,h _ _ hx,h _ _ r⟩
    · rintro ⟨x,hx,r⟩
      exact ⟨x,h _ _ hx,r⟩
  | call f a =>
    cases f <;> cases a <;> simp only [layer, bind, Option.bind_eq_some_iff] <;>
      first | exact id | exact h _ _ | (rintro ⟨x,hx,r⟩; exact ⟨x,h _ _ hx,h _ _ r⟩)

theorem mono {n m : Nat} (le : n ≤ m) {c : Cmd} {v : Val} :
    run n c = some v → run m c = some v := by
  induction n generalizing m c v with
  | zero => simp [run]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => exact layer_mono (fun _ _ => ih (Nat.le_of_succ_le_succ le)) c v

def Runs (c : Cmd) (v : Val) : Prop := ∃ n, run n c = some v
def Has (c : Cmd) (A : Ty Val) : Prop := ∃ v, c.Runs v ∧ A v

theorem deterministic {c : Cmd} {v w : Val} (a : c.Runs v) (b : c.Runs w) : v = w := by
  obtain ⟨n,h⟩ := a
  obtain ⟨m,k⟩ := b
  exact Option.some.inj ((mono (Nat.le_max_left n m) h).symm.trans (mono (Nat.le_max_right n m) k))

theorem Has.result {c : Cmd} {v : Val} {A : Ty Val} (h : c.Has A) (r : c.Runs v) : A v := by
  obtain ⟨w,s,a⟩ := h
  exact deterministic s r ▸ a

theorem Has.weaken {c : Cmd} {A B : Ty Val} (h : c.Has A) (s : A ⊑ B) : c.Has B :=
  let ⟨v,r,a⟩ := h
  ⟨v,r,s v a⟩

theorem Has.both {c : Cmd} {A B : Ty Val} (h : c.Has A) (k : c.Has B) : c.Has (A ⋒ B) :=
  let ⟨v,r,a⟩ := h
  ⟨v,r,a,k.result r⟩

end Cmd
end ProofSTT
