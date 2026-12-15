import ProofSTT.Types

/-!
A strict evaluator on the existing closure machine. A finished execution
returns a value or reports a runtime error. The outer option represents
insufficient fuel only. Divergence requires exhaustion at *every* budget.
-/
namespace ProofSTT.Foundation

inductive Result where
  | ok (value : Val)
  | error
  deriving Repr

namespace Execution
open Result

abbrev Attempt := Option Result

def read : Option Val → Attempt
  | none => some error
  | some v => some (ok v)

def next : Attempt → (Val → Attempt) → Attempt
  | none, _ => none
  | some error, _ => some error
  | some (ok v), k => k v

def layer (f : Cmd → Attempt) : Cmd → Attempt
  | .eval σ (.var i) => read σ[i]?
  | .eval _ (.atom a) => some (ok (.atom a))
  | .eval _ .nil => some (ok .nil)
  | .eval σ (.cons a b) =>
    next (f (.eval σ a)) fun x => next (f (.eval σ b)) fun y => some (ok (.cons x y))
  | .eval σ (.lam b) => some (ok (.closure b σ))
  | .eval σ (.app a b) =>
    next (f (.eval σ a)) fun g => next (f (.eval σ b)) fun x => f (.call g x)
  | .eval σ (.ifNil t a b) =>
    next (f (.eval σ t)) fun x => f (.eval σ (if Cmd.isNil x then a else b))
  | .eval σ (.recList z b) =>
    next (f (.eval σ z)) fun x => some (ok (.recList x b σ))
  | .call (.closure b σ) x => f (.eval (x::σ) b)
  | .call (.recList z _ _) .nil => some (ok z)
  | .call (.recList z b σ) (.cons h t) =>
    next (f (.call (.recList z b σ) t)) fun r => f (.eval (r::h::t::σ) b)
  | .call _ _ => some error

def run : Nat → Cmd → Attempt
  | 0 => fun _ => none
  | n+1 => layer (run n)

def Ends (c : Cmd) (r : Result) := ∃ n, run n c = some r
def Fails (c : Cmd) := Ends c error
def Diverges (c : Cmd) := ∀ n, run n c = none

def erase : Attempt → Option Val
  | some (ok v) => some v
  | _ => none

theorem erase_read (a : Option Val) : erase (read a) = a := by cases a <;> rfl

theorem erase_next (a : Attempt) (k : Val → Attempt) :
    erase (next a k) = (erase a).bind (fun x => erase (k x)) := by
  cases a with
  | none => rfl
  | some r => cases r <;> rfl

theorem erase_layer (f : Cmd → Attempt) (c : Cmd) :
    erase (layer f c) = Cmd.layer (fun c => erase (f c)) c := by
  cases c with
  | eval σ e => cases e <;> simp only [layer,Cmd.layer,erase_read,erase_next] <;> rfl
  | call g x => cases g <;> cases x <;> simp only [layer,Cmd.layer,erase_next] <;> rfl

theorem erase_run (n : Nat) (c : Cmd) : erase (run n c) = Cmd.run n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp only [run,erase_layer,ih,Cmd.run]

theorem erase_iff (a : Attempt) (v : Val) : erase a = some v ↔ a = some (ok v) := by
  cases a with
  | none => simp [erase]
  | some r => cases r <;> simp [erase]

theorem success (c : Cmd) (v : Val) : Ends c (ok v) ↔ c.Runs v := by
  unfold Ends Cmd.Runs
  apply exists_congr
  intro n
  rw [← erase_run,erase_iff]

def Extends (a b : Attempt) := ∀ r, a = some r → b = some r

theorem next_mono {a b : Attempt} {f g : Val → Attempt}
    (h : Extends a b) (k : ∀ x, Extends (f x) (g x)) :
    Extends (next a f) (next b g) := by
  cases a with
  | none => intro r e; contradiction
  | some q =>
    rw [h _ rfl]
    cases q with
    | ok x => exact k x
    | error => exact fun _ => id

theorem layer_mono {f g : Cmd → Attempt} (h : ∀ c, Extends (f c) (g c)) (c : Cmd) :
    Extends (layer f c) (layer g c) := by
  cases c with
  | eval σ e =>
    cases e <;> simp only [layer] <;> first | exact fun _ => id |
      (refine next_mono (h _) (fun _ => ?_)
       first | exact h _ | exact fun _ => id |
         (refine next_mono (h _) (fun _ => ?_)
          first | exact h _ | exact fun _ => id))
  | call g x =>
    cases g <;> cases x <;> simp only [layer] <;>
      first | exact fun _ => id | exact h _ | exact next_mono (h _) (fun _ => h _)

theorem mono {n m : Nat} (h : n ≤ m) (c : Cmd) : Extends (run n c) (run m c) := by
  induction n generalizing m c with
  | zero => intro r e; contradiction
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => exact layer_mono (ih (Nat.le_of_succ_le_succ h)) c

variable {c : Cmd} {r s : Result} {v : Val}

theorem unique (p : Ends c r) (q : Ends c s) : r = s := by
  obtain ⟨n,k⟩ := p
  obtain ⟨m,l⟩ := q
  exact Option.some.inj ((mono (Nat.le_max_left n m) _ _ k).symm.trans
    (mono (Nat.le_max_right n m) _ _ l))

theorem success_no_error (p : c.Runs v) : ¬Fails c := by
  intro e
  have h := unique ((success ..).mpr p) e
  contradiction

theorem diverges_iff (c : Cmd) : Diverges c ↔ ¬Fails c ∧ ¬∃ v, c.Runs v := by
  constructor
  · intro h
    constructor
    · rintro ⟨n,k⟩; rw [h] at k; contradiction
    · rintro ⟨v,k⟩
      obtain ⟨n,u⟩ := (success ..).mpr k
      rw [h] at u; contradiction
  · rintro ⟨e,k⟩ n
    cases u : run n c with
    | none => rfl
    | some a =>
      cases a with
      | error => exact (e ⟨_,u⟩).elim
      | ok v => exact (k ⟨v,(success ..).mp ⟨_,u⟩⟩).elim

theorem trichotomy (c : Cmd) : (∃ v, c.Runs v) ∨ Fails c ∨ Diverges c := by
  rw [diverges_iff]; exact Classical.or_iff_not_imp_left.mpr fun k =>
    Classical.or_iff_not_imp_left.mpr fun e => ⟨e,k⟩

def self : Expr := .app (.var 0) (.var 0)
def delta : Val := .closure self []

theorem loopIn (σ : Env) :
    Diverges (.call (.closure self σ) (.closure self σ)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 => rfl
    | n+3 => exact ih (n+1) (by omega)

theorem loop : Diverges (.call delta delta) := loopIn []

def bad : Val := .closure (.app .nil (.var 0)) []
theorem bad_error (x : Val) : Fails (.call bad x) := ⟨3,rfl⟩
theorem identity (x : Val) : (Cmd.call (.closure (.var 0) []) x).Runs x := ⟨2,rfl⟩

/-- A closure that diverges independently of the argument. -/
def forever : Val := .closure (.app (.lam self) (.lam self)) []
theorem forever_diverges (x : Val) : Diverges (.call forever x) := by
  intro n
  match n with
  | 0 | 1 | 2 => rfl
  | n+3 => exact loopIn [x] (n+1)

end Execution
end ProofSTT.Foundation
