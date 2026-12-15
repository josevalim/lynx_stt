import ProofSTT.Foundation.Trace
import ProofSTT.Foundation.Behavior.Exact
import ProofSTT.Foundation.Recursive

/-! A closure selecting between other closures and an executable decoder
for a finite table of possible replies. A missing call never counts as
a returning or failing one. -/
namespace ProofSTT.Foundation.Trace
open Ty Execution
open T (encode)

variable {f g x y z p : Val} {r : Result} {i o : Option Val} {A B C : VTy}

def select (p f g : Val) : Val := .closure
  (.ifNil (.app (.var 1) (.var 0)) (.app (.var 2) (.var 0)) (.app (.var 3) (.var 0))) [p,f,g]

theorem select_run (p f g x : Val) (n : Nat) :
    run (n+4) (.call (select p f g) x) =
    next (run (n+1) (.call p x)) fun y =>
      run (n+1) (.call (if Cmd.isNil y then f else g) x) := by
  change next (run (n+1) (.call p x)) _ = _
  congr 1
  funext y
  cases y <;> rfl

theorem select_ends (k : (Cmd.call p x).Runs y) :
    Ends (.call (select p f g) x) r ↔ Ends (.call (if Cmd.isNil y then f else g) x) r := by
  obtain ⟨n,h⟩ := (success ..).mpr k
  constructor
  · rintro ⟨m,s⟩
    have big := mono (show m ≤ n+m+4 by omega) _ _ s
    rw [select_run,mono (show n ≤ n+m+1 by omega) _ _ h] at big
    exact ⟨_,big⟩
  · rintro ⟨m,s⟩
    exact ⟨n+m+4,by rw [select_run,mono (show n ≤ n+m+1 by omega) _ _ h]
                    exact mono (by omega) _ _ s⟩

def result : Option Val → Result
  | none => .error
  | some v => .ok v

theorem result_inj : Function.Injective result := by
  rintro (_|_) (_|_) h <;> cases h <;> rfl

theorem seen : observes f x o ↔ Ends (.call f x) (result o) := by
  cases o
  · rfl
  · exact (success ..).symm

theorem seen_iff {a : Option Val} (k : observes f x a) : observes f x o ↔ o = a :=
  ⟨fun p => result_inj (unique (seen.mp p) (seen.mp k)),fun e => e.symm ▸ k⟩

theorem select_seen (k : (Cmd.call p x).Runs y) :
    observes (select p f g) x o ↔ observes (if y = .nil then f else g) x o := by
  rw [seen,select_ends k,seen]
  cases y <;> rfl

def reply : Option Val → Val
  | none => bad
  | some v => .closure (.var 1) [v]

theorem reply_runs (o : Option Val) (x : Val) : observes (reply o) x o := by
  cases o
  · exact bad_error x
  · exact ⟨2,rfl⟩

theorem never_seen (h : Diverges (.call f x)) : ¬observes f x o :=
  fun k => Behavior.never h (seen.mp k)

def idVal : Val := .closure (.var 0) []

def decode : List (Option Val) → Val
  | [] => forever
  | o::os => select idVal (reply o) (Observation.seq Behavior.tail (decode os))

theorem proper (n : Nat) : Behavior.Proper (encode n) := by
  induction n with
  | zero => exact lists.nil _
  | succ n ih => exact Behavior.proper_cons.mpr ih

theorem decode_runs {os : List (Option Val)} {n : Nat} (h : os[n]? = some o) :
    observes (decode os) (encode n) o := by
  induction os generalizing n with
  | nil => simp at h
  | cons a os ih =>
    rw [decode,select_seen (p := idVal) (identity _)]
    cases n with
    | zero =>
      simp at h
      cases h
      exact reply_runs _ _
    | succ n =>
      rw [ite_eq_right (by simp [encode]),seen]
      exact Observation.seq_after (Behavior.project (proper n) .nil).2 (seen.mp (ih h))

end ProofSTT.Foundation.Trace
