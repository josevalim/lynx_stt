import ProofSTT.Foundation.Behavior.Budget

/-! Compatibility for the strict higher-order machine. The induction
uses the budget on the left only. An application can change both
the program and its argument, even in a self-application. -/
namespace ProofSTT.Foundation.Behavior
open Ty Execution

variable {x y z f g a b u v : Val} {σ τ : Env} {c d e : Cmd} {r s : Result}

theorem malformed (z : Val) (b : Expr) (σ : Env) :
    ∀ x, ¬Proper x → Fails (.call (.recList z b σ) x)
  | .nil, h => (h (lists.nil _)).elim
  | .cons _ t, h => by
    obtain ⟨n,k⟩ := malformed z b σ t (fun p => h (proper_cons.mpr p))
    exact ⟨n+1,by rw [run,layer,k]; rfl⟩
  | .closure .., _ | .recList .., _ | .atom .., _ => ⟨1,rfl⟩

structure At (n : Nat) : Prop where
  eval : ∀ {σ τ} (body : Expr), Many σ τ → Compare n (.eval σ body) (.eval τ body)
  call : ∀ {f g x y}, Near f g → Near x y → Compare n (.call f x) (.call g y)

variable {n : Nat}

theorem At.eval_step (ih : At n) (body : Expr) (k : Many σ τ) :
    Compare (n+1) (.eval σ body) (.eval τ body) := by
  apply roll
  cases body <;> simp only [layer]
  case var i => exact lookup k i
  case atom | nil => exact Matches.ok (Near.refl _)
  case lam => exact Matches.ok (.closure k (refl _))
  case cons =>
    apply Matches.bind (ih.eval _ k)
    intro _ _ u
    apply Matches.bind (ih.eval _ k)
    intro _ _ v
    exact Matches.ok (.cons u v (refl _))
  case app =>
    apply Matches.bind (ih.eval _ k)
    intro _ _ u
    apply Matches.bind (ih.eval _ k)
    exact fun v => ih.call u v
  case ifNil =>
    apply Matches.bind (ih.eval _ k)
    intro x y u
    rw [u.shape]; exact ih.eval _ k
  case recList =>
    apply Matches.bind (ih.eval _ k)
    exact fun q => Matches.ok (.recList q k (refl _))

theorem At.list_step (ih : At n) (step : Expr) (p : Near a b) (q : Many σ τ) (t : Near x y) :
    Compare (n+1) (.call (.recList a step σ) x) (.call (.recList b step τ) y) := by
  by_cases k : Proper y
  · rcases cases_proper k with rfl|⟨h,u,rfl,v⟩
    · rw [t.nil_iff.mpr rfl]
      exact roll (Matches.ok p)
    · obtain ⟨_,_,rfl,i,j⟩ := t.unpack v
      apply roll; simp only [layer]
      apply Matches.bind (ih.call (.recList p q (refl _)) j)
      exact fun m => ih.eval _ (.cons m (.cons i (.cons j q)))
  · exact wrong (malformed _ _ _ _ k)

theorem At.call_step (ih : At n) (p : Near f g) (q : Near x y) :
    Compare (n+1) (.call f x) (.call g y) := by
  cases p with
  | nil k | atom k | cons _ _ k =>
    apply after ((unfold k).app y)
    exact wrong ⟨1,rfl⟩
  | closure a k =>
    apply after ((unfold k).app y)
    exact roll (ih.eval _ (.cons q a))
  | recList u v k => exact after ((unfold k).app y) (ih.list_step _ u v q)

theorem compare (n) : At n := by
  induction n with
  | zero => exact ⟨fun _ _ _ p => by contradiction,fun _ _ _ p => by contradiction⟩
  | succ n ih => exact ⟨ih.eval_step,ih.call_step⟩

theorem compatible : Simulation Near :=
  fun p => ⟨p.shape,p.cell,fun a => lift (fun n => (compare n).call p (Near.refl a))⟩

theorem equal_order : Near x y ↔ Below x y := ⟨coinduct compatible,Near.includes⟩

theorem apply_both (p : Below f g) (q : Below x y) :
    Lift Below (.call f x) (.call g y) :=
  Lift.mono (coinduct compatible)
    (lift fun n => (compare n).call (.includes p) (.includes q))

theorem substitute (p : Many σ τ) (t : Expr) :
    Lift Below (.eval σ t) (.eval τ t) :=
  Lift.mono (coinduct compatible) (lift fun n => (compare n).eval t p)

end ProofSTT.Foundation.Behavior
