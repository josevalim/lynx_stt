import ProofSTT.Foundation.Hierarchy.Calculation
import ProofSTT.Foundation.Hierarchy.Order
import ProofSTT.Foundation.Hierarchy.Binders
import ProofSTT.Foundation.Hierarchy.Bridge
import ProofSTT.Foundation.Hierarchy.PairRules

/-! A finite checker for all ranks. It validates *every* sequent,
including auxiliary terms and assumptions contributed by proof steps. -/
namespace ProofSTT.Foundation.Hierarchy
open Term Ty

inductive Rule where
  | order (rule : Order)
  | bind (move : Binder)
  | bridge (rule : Bridge)
  | map (input output : Nat) (rule : MapRule)
  | calculate (rule : Calculation)
  | pair (input output : Nat) (rule : PairRule)
  deriving Repr

def Rule.step : Rule → Goal → Option (List Goal)
  | .order r => r.step
  | .bind b => b.step
  | .bridge r => r.step
  | .map i j r => r.step i j
  | .calculate r => r.step
  | .pair i j r => r.step i j

theorem Rule.sound (r : Rule) (g : Goal) (s : g.sorted) (h : Solved (r.step g)) : g.Valid := by
  cases r with
  | order r => exact r.sound _ h
  | bind b => exact b.sound _ s h
  | bridge r => exact r.sound _ h
  | map i j r => exact r.sound i j _ h
  | calculate r => exact r.sound _ h
  | pair i j r => exact r.sound i j _ h

def replay : List Rule → List Goal → Bool
  | [], gs => gs.isEmpty
  | _::_, [] => false
  | r::rs, g::gs =>
    g.sorted && match r.step g with
      | none => false
      | some ps => replay rs (ps ++ gs)

theorem replay_sound {rs : List Rule} {gs : List Goal} (h : replay rs gs) :
    ∀ g ∈ gs, g.sorted ∧ g.Valid := by
  induction rs generalizing gs with
  | nil => simp [replay] at h; simp [h]
  | cons r rs ih =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      simp only [replay,Bool.and_eq_true] at h
      obtain ⟨s,h⟩ := h
      split at h <;> try contradiction
      rename_i ps p
      have u := ih h
      intro a k
      rcases List.mem_cons.mp k with rfl|e
      · exact ⟨s,r.sound _ s (by
          rw [p]; exact fun b m => (u b (List.mem_append_left _ m)).2)⟩
      · exact u a (List.mem_append_right _ e)

structure Certificate where
  level : Nat
  lhs : Term
  rhs : Term
  proof : List Rule
  deriving Repr

namespace Certificate
def check (c : Certificate) := replay c.proof [⟨[],[],c.level,c.lhs,c.rhs⟩]

theorem sorted {c : Certificate} (h : c.check) :
    c.lhs.valid [] c.level ∧ c.rhs.valid [] c.level := by
  have t := (replay_sound h _ (List.mem_singleton_self _)).1
  simpa [Goal.sorted] using t

theorem sound {c : Certificate} (h : c.check) (ρ : Assignment) :
    eval ρ c.level c.lhs ⊑ eval ρ c.level c.rhs :=
  (replay_sound h _ (List.mem_singleton_self _)).2 ρ (by simp [Satisfies])

theorem consistent (rs : List Rule) : check ⟨0,truth,.bot,rs⟩ = false := by
  apply Bool.eq_false_iff.mpr
  intro h; exact sound h zero Val.nil rfl

def ground (b : Foundation.Bundle) : Certificate :=
  ⟨0,base b.main.lhs,base b.main.rhs,[.bridge (.base b)]⟩

theorem ground_iff (b : Foundation.Bundle) : (ground b).check ↔ b.check := by
  constructor
  · intro h
    simp [ground,check,replay,Rule.step,Bridge.step] at h
    split at h <;> simp_all
  · intro h
    have sc := (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1)
    have l : (base b.main.lhs).valid [] 0 := base_valid sc.1
    have r : (base b.main.rhs).valid [] 0 := base_valid sc.2
    simp [ground,check,replay,Rule.step,Bridge.step,h,Goal.sorted,l,r]

end Certificate
end ProofSTT.Foundation.Hierarchy
