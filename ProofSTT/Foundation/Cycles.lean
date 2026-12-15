import ProofSTT.Foundation.Values

/-!
A finite divergence proof. Each edge points to a subcommand that must
finish for its parent to finish. A nonempty cycle would require an
infinite descent of successful or failing evaluation heights. The budget
only justifies skipping subcommands already known to have succeeded.
-/
namespace ProofSTT.Foundation.Execution

def follow (fuel : Nat) (c : Cmd) (k : Val → Option Cmd) : Option Cmd :=
  match run fuel c with
  | some (.ok x) => k x
  | _ => some c

def needed (fuel : Nat) : Cmd → Option Cmd
  | .eval σ (.cons a b) => follow fuel (.eval σ a) fun _ => some (.eval σ b)
  | .eval σ (.app a b) =>
    follow fuel (.eval σ a) fun g => follow fuel (.eval σ b) fun x => some (.call g x)
  | .eval σ (.ifNil t a b) =>
    follow fuel (.eval σ t) fun x => some (.eval σ (if Cmd.isNil x then a else b))
  | .eval σ (.recList z _) => some (.eval σ z)
  | .call (.closure b σ) x => some (.eval (x::σ) b)
  | .call (.recList z b σ) (.cons h t) =>
    follow fuel (.call (.recList z b σ) t) fun v => some (.eval (v::h::t::σ) b)
  | _ => none

private theorem next_none (k : Val → Attempt) {a : Attempt} (h : a = none) :
    next a k = none := by rw [h]; rfl

private theorem follow_none {fuel n c d} {k : Val → Option Cmd} {f : Val → Attempt}
    (h : follow fuel c k = some d) (p : run n d = none)
    (ih : ∀ x, k x = some d → f x = none) : next (run n c) f = none := by
  unfold follow at h
  split at h
  · rename_i x r
    cases t : run n c with
    | none => rfl
    | some v =>
      cases unique (c := c) ⟨_,r⟩ ⟨_,t⟩
      exact ih x h
  · cases h; exact next_none f p

theorem needed_sound {fuel n c d} (h : needed fuel c = some d) (p : run n d = none) :
    run (n+1) c = none := by
  cases c with
  | eval σ e =>
    cases e <;> simp only [needed] at h <;> try contradiction
    case cons =>
      simp only [run,layer]
      apply follow_none h p
      rintro x eq; cases eq; exact next_none _ p
    case app =>
      simp only [run,layer]
      apply follow_none h p
      intro x k
      apply follow_none k p
      rintro v eq; cases eq; exact p
    case ifNil =>
      simp only [run,layer]
      apply follow_none h p
      rintro v eq; cases eq; exact p
    case recList =>
      cases h; exact next_none _ p
  | call g x =>
    cases g <;> cases x <;> simp only [needed] at h <;> try contradiction
    all_goals first | (cases h; exact p) |
      (simp only [run,layer]; apply follow_none h p; rintro v eq; cases eq; exact p)

def walk (fuel : Nat) : Nat → Cmd → Option Cmd
  | 0, c => some c
  | n+1, c => (needed fuel c).bind (walk fuel n)

theorem walk_sound {fuel k c d} (h : walk fuel k c = some d) {n} (p : run n d = none) :
    run (n+k) c = none := by
  induction k generalizing c with
  | zero => cases h; exact p
  | succ k ih =>
    rw [walk,Option.bind_eq_some_iff] at h
    obtain ⟨u,v,w⟩ := h
    exact needed_sound v (ih w)

private theorem shrink {c n m} (le : n ≤ m) (p : run m c = none) : run n c = none := by
  cases k : run n c with
  | none => rfl
  | some v => have e := mono le c v k; rw [p] at e; contradiction

theorem cycle {fuel k c} (h : walk fuel (k+1) c = some c) : Diverges c := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact shrink (by omega : n+1 ≤ n+(k+1)) (walk_sound h ih)

private def equal : Cmd → Cmd → Bool
  | .call f x, .call g y => decide (f = g ∧ x = y)
  | .eval σ a, .eval τ b => decide (σ = τ ∧ a = b)
  | _, _ => false

private theorem equal_iff (c d : Cmd) : equal c d ↔ c = d := by
  cases c <;> cases d <;> simp [equal]

def checkCycle (fuel start period : Nat) (c : Cmd) :=
  match period, walk fuel start c with
  | k+1, some d => match walk fuel (k+1) d with
    | some u => equal d u
    | none => false
  | _,_ => false

theorem cycle_iff (fuel start period : Nat) (c : Cmd) :
    checkCycle fuel start period c ↔
      0 < period ∧ ∃ d, walk fuel start c = some d ∧ walk fuel period d = some d := by
  cases period with
  | zero => simp [checkCycle]
  | succ k =>
    cases h : walk fuel start c with
    | none => simp [checkCycle,h]
    | some d =>
      cases e : walk fuel (k+1) d <;> simp [checkCycle,h,e,equal_iff]
      exact eq_comm
theorem cycle_sound {fuel start period c} (h : checkCycle fuel start period c) :
    Diverges c := by
  unfold checkCycle at h
  split at h <;> try contradiction
  rename_i k d e
  split at h <;> try contradiction
  rename_i u p
  cases (equal_iff ..).mp h
  intro n
  exact shrink (Nat.le_add_right _ _) (walk_sound e (cycle p n))

theorem delta_check : checkCycle 1 0 2 (.call delta delta) := by decide
theorem forever_check (x : Val) : checkCycle 1 2 2 (.call forever x) := by
  unfold checkCycle
  change equal (.call (.closure self [x]) (.closure self [x]))
    (.call (.closure self [x]) (.closure self [x])) = true
  exact (equal_iff ..).mpr rfl

end ProofSTT.Foundation.Execution
