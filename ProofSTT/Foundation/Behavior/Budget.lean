import ProofSTT.Foundation.Behavior.Compatible

/-! A match for one finished execution on the left. The right side
may use any larger budget. Keeping a whole tail of budgets makes the
inductive hypothesis compose under strict sequencing. -/
namespace ProofSTT.Foundation.Behavior
open Ty Execution

variable {x y z f g a b u v : Val} {σ τ : Env} {c d e : Cmd} {r s : Result}

def Later (w : Nat → Attempt) (s : Result) := ∃ k, ∀ n, k ≤ n → w n = some s

def Matches (p : Attempt) (w : Nat → Attempt) :=
  ∀ r, p = some r → ∃ s, Later w s ∧ Out Near r s

abbrev Compare (n : Nat) (c d : Cmd) := Matches (run n c) (fun m => run m d)

theorem later : Later (fun n => run n d) s ↔ Ends d s :=
  ⟨fun ⟨n,k⟩ => ⟨n,k n (Nat.le_refl _)⟩,fun ⟨n,k⟩ =>
    ⟨n,fun _ e => Execution.mono e d _ k⟩⟩

theorem Matches.ok (p : Near x y) :
    Matches (some (.ok x)) (fun _ => some (.ok y)) := by
  rintro _ e; cases e
  exact ⟨_,⟨0,fun _ _ => rfl⟩,p⟩

theorem Matches.error : Matches (some .error) (fun _ => some .error) := by
  rintro _ e; cases e; exact ⟨_,⟨0,fun _ _ => rfl⟩,trivial⟩

theorem Matches.bind {p : Attempt} {w : Nat → Attempt}
    {a : Val → Attempt} {b : Val → Nat → Attempt}
    (m : Matches p w) (k : ∀ {x y}, Near x y → Matches (a x) (b y)) :
    Matches (next p a) (fun n => next (w n) (fun y => b y n)) := by
  intro r t
  cases h : p with
  | none => rw [h] at t; contradiction
  | some z =>
    obtain ⟨s,⟨j,l⟩,u⟩ := m z h
    cases s with
    | error => exact ⟨.error,⟨j,fun n i => by simp only [l n i,next]⟩,by cases r <;> trivial⟩
    | ok y =>
      cases z with
      | error => contradiction
      | ok x =>
        rw [h] at t
        obtain ⟨s,⟨i,p⟩,v⟩ := k (x := x) (y := y) u r t
        refine ⟨s,⟨max i j,fun n g => ?_⟩,v⟩
        simp only [l n (by omega),next]
        exact p n (by omega)

theorem lookup (k : Many σ τ) (i : Nat) :
    Matches (read σ[i]?) (fun _ => read τ[i]?) := by
  induction i generalizing σ τ with
  | zero =>
    cases k with
    | nil => exact .error
    | cons h => exact .ok h
  | succ i ih =>
    cases k with
    | nil => exact .error
    | cons _ e => exact ih e

variable {n : Nat}

theorem roll (k : Matches (layer (run n) c) (fun m => layer (run m) d)) : Compare (n+1) c d := by
  intro r p
  obtain ⟨s,⟨m,e⟩,h⟩ := k _ p
  refine ⟨s,later.mpr ⟨m+1,e m (Nat.le_refl _)⟩,h⟩

theorem wrong (k : Fails d) : Compare n c d := by
  intro r _; exact ⟨.error,later.mpr k,by cases r <;> trivial⟩

theorem after (j : Lift Below d e) (h : Compare n c d) : Compare n c e := by
  intro r p
  obtain ⟨s,t,q⟩ := h r p
  obtain ⟨u,v,z⟩ := j s (later.mp t)
  refine ⟨u,later.mpr v,?_⟩
  cases r <;> cases s <;> cases u <;> first | trivial | contradiction | exact Near.right q z

theorem lift (p : ∀ n, Compare n c d) : Lift Near c d := by
  rintro r ⟨n,k⟩
  obtain ⟨s,m,t⟩ := p n _ k
  exact ⟨s,later.mp m,t⟩

end ProofSTT.Foundation.Behavior
