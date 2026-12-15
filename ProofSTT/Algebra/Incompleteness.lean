import ProofSTT.Algebra.Limits

/-!
Two distinct limits. Every kernel script remains valid if one divergent
call is assigned a return value, propagated through other calls. This supplies a concrete unprovable
inclusion. A separate diagonal argument applies to *any* verifier whose
acceptance relation on codes and witnesses is expressible in the algebra.
-/
namespace ProofSTT.Algebra.Limits
open Ty

def selfApp : Expr := .app (.var 0) (.var 0)
def delta : T := .lam selfApp
def avoidsSelf : T := .neg (.arr delta T.top)

theorem loops (n : Nat) :
    Cmd.run n (.call (.closure selfApp []) (.closure selfApp [])) = none := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 => rfl
    | k+3 => exact ih (k+1) (by omega)

private def loopCall : Cmd := .call (.closure selfApp []) (.closure selfApp [])

open Classical in
/-- Extra returns must propagate through application, since scripts can
check programs with higher-order arguments. Assign nil at this single loop
and use exactly the ordinary interpreter layer everywhere else. -/
private noncomputable def extended : Nat → Cmd → Option Val
  | 0, _ => none
  | n+1, c => if c = loopCall then some .nil else Cmd.layer (extended n) c

private theorem extended_mono {n m : Nat} {c : Cmd} {v : Val} (le : n ≤ m) :
    extended n c = some v → extended m c = some v := by
  induction n generalizing m c v with
  | zero => simp [extended]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [extended]
      split
      · exact id
      · exact Cmd.layer_mono (fun _ _ => ih (Nat.le_of_succ_le_succ le)) c v

private theorem extended_layer {n : Nat} {c : Cmd} {v : Val}
    (h : Cmd.layer (extended n) c = some v) : extended (n+1) c = some v := by
  rw [extended]
  split
  · subst c
    match n with
    | 0 | 1 | 2 | _+3 => simp [extended,loopCall,selfApp,Cmd.layer] at h ⊢ <;> assumption
  · exact h

private theorem extends_run {n : Nat} {c : Cmd} {v : Val} :
    Cmd.run n c = some v → extended n c = some v := by
  induction n generalizing c v with
  | zero => simp [Cmd.run]
  | succ n ih => exact fun h => extended_layer (Cmd.layer_mono (fun _ _ => ih) c v h)

/-- A countermodel of the inclusion satisfying the forward operational
laws used by every instruction of the checker. -/
def completion : Behavior where
  returns f x y := ∃ n, extended n (.call f x) = some y
  includes := by rintro f x y ⟨n,h⟩; exact ⟨n,extends_run h⟩
  unique := by
    rintro f x y z ⟨n,h⟩ ⟨m,k⟩
    exact Option.some.inj ((extended_mono (Nat.le_max_left n m) h).symm.trans
      (extended_mono (Nat.le_max_right n m) k))

theorem completion_compatible : Compatible completion :=
  ⟨extended,extended_mono,extended_layer,Iff.rfl⟩

theorem no_loop_script (rs : List Rule) : Certificate.check ⟨delta,avoidsSelf,rs⟩ = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have n := Certificate.sound_in completion completion_compatible h (fun _ => empty)
    (.closure selfApp []) rfl
  apply n
  rintro _ rfl
  exact ⟨.nil,⟨1,by simp [extended,loopCall]⟩,fun u => u⟩

/-- A *closed* true inclusion for which every possible script is rejected.
The quantifier over scripts has no length or fuel bound. -/
theorem incomplete :
    delta.scopedAt 0 ∧ avoidsSelf.scopedAt 0 ∧ Upper.ValidInclusion delta avoidsSelf ∧
    ∀ rs, Certificate.check ⟨delta,avoidsSelf,rs⟩ = false := by
  refine ⟨rfl,rfl,?_,no_loop_script⟩
  rintro ρ _ rfl h
  obtain ⟨v,⟨n,k⟩,_⟩ := h (.closure selfApp []) rfl
  rw [loops] at k
  contradiction

/-- Apply the diagonal argument to proof-carrying verification. The
relation is tested on (code, witness). It need not be decidable or total. -/
def accepts (r : T) : T :=
  T.collect (.neg (T.inc (.prod (.var 0) T.top) (.neg r.up)))

theorem accepts_closed {r : T} (h : r.scopedAt 0) : (accepts r).scopedAt 0 := by
  simp [accepts,T.collect,T.someVal,T.ex,T.bounded,T.single,T.inc,T.top,T.scopedAt,T.up,T.rename]
  exact T.scoped_up h

theorem accepts_iff (ρ : Model) (r : T) (x : Val) :
    (accepts r).den ρ x ↔ ∃ w, r.den ρ (.cons x w) := by
  rw [accepts,T.den_collect,T.den_neg,T.den_inc]
  change (¬ pair (one x) (T.top.den (push (one x) ρ)) ⊑ ∼ₜ (r.up.den (push (one x) ρ))) ↔ _
  rw [T.den_up,T.den_top]
  constructor
  · intro n
    apply Classical.byContradiction
    intro k
    apply n
    intro v h m
    cases v <;> try contradiction
    obtain ⟨rfl,_⟩ := h
    exact k ⟨_,m⟩
  · rintro ⟨w,m⟩ k
    exact k (.cons x w) ⟨rfl,trivial⟩ m

theorem no_complete_relation (ρ : Model) {r : T} (h : r.scopedAt 0) :
    ¬ ∀ a : T, a.scopedAt 0 →
      ((∃ w, r.den ρ (.cons (quote a) w)) ↔ (name a).den ρ ⊑ a.den ρ) := by
  intro k
  apply no_truth ρ (accepts_closed h)
  intro a ha
  rw [accepts_iff,k a ha,name_den,T.one_sub]

/-- Successful verification means the program returns the atom "accept".
It may reject or diverge on any other input. -/
def recognizer (b : Expr) : T :=
  T.collect (T.inc (.lam b) (.arr (.var 0) (.atom "accept")))

theorem recognizes (ρ : Model) (b : Expr) (v : Val) :
    (recognizer b).den ρ v ↔ (Cmd.call (.closure b []) v).Runs (.atom "accept") := by
  rw [recognizer,T.den_collect,T.den_inc]
  change one (.closure b []) ⊑ contract (one v) (one (.atom "accept")) ↔ _
  rw [T.one_sub]
  constructor
  · intro m
    obtain ⟨_,k,rfl⟩ := m v rfl
    exact k
  · rintro k _ rfl
    exact ⟨_,k,rfl⟩

theorem no_complete_program (ρ : Model) (b : Expr) :
    ¬ ∀ a : T, a.scopedAt 0 →
      ((∃ w, (Cmd.call (.closure b []) (.cons (quote a) w)).Runs (.atom "accept")) ↔
        (name a).den ρ ⊑ a.den ρ) := by
  intro h
  apply no_complete_relation ρ (r := recognizer b) rfl
  intro a ha
  simp only [recognizes,h a ha]

end ProofSTT.Algebra.Limits
