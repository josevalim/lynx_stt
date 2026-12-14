import ProofSTT.Core

namespace ProofSTT
open Ty
universe u
/-- Input none is Duboc's universal probe. Output none denotes an error. -/
abbrev Graph (D : Type u) := List (Option D × Option D)

namespace Graph
variable {D : Type u}
def accepts (A : Ty D) : Option D → Prop
  | none => True
  | some x => A x
def returns (B : Ty D) : Option D → Prop
  | none => False
  | some y => B y
def arrow (A B : Ty D) : Ty (Graph D) :=
  fun g => ∀ i o, (i,o) ∈ g → accepts A i → returns B o

/-- Exact, including the empty-domain and empty-codomain cases. -/
theorem arrow_sub {A B C E : Ty D} :
    arrow A B ⊑ arrow C E ↔ C ⊑ A ∧ B ⊑ E := by
  constructor
  · intro h
    constructor
    · intro x cx
      apply Classical.byContradiction
      intro ax
      have g : arrow A B [(some x, none)] := by
        intro i o m
        simp at m
        obtain ⟨rfl,rfl⟩ := m
        exact ax
      exact h _ g _ _ (List.mem_singleton_self _) cx
    · intro y by'
      have g : arrow A B [(none, some y)] := by
        intro i o m
        simp at m
        obtain ⟨rfl,rfl⟩ := m
        exact fun _ => by'
      exact h _ g _ _ (List.mem_singleton_self _) trivial
  · rintro ⟨d,c⟩ g a i o m p
    have q : accepts A i := by
      cases i with
      | none => trivial
      | some x => exact d x p
    have r := a i o m q
    cases o with
    | none => exact r
    | some x => exact c x r

theorem vacuous (A B : Ty D) : arrow A B [] := by simp [arrow]

/-- Every sample of a total computation satisfies its ordinary graph contract.
Probe entries are constrained separately since a probe isn't a runtime argument. -/
def Sample (R : D → D → Prop) (B : Ty D) (g : Graph D) : Prop :=
  ∀ i o, (i,o) ∈ g → match i, o with
    | none, _ => returns B o
    | some x, some y => R x y
    | some x, none => ¬ ∃ y, R x y

theorem samples_iff (R : D → D → Prop) (A B : Ty D) :
    (∀ g, Sample R B g → arrow A B g) ↔
    ∀ x, A x → (∃ y, R x y) ∧ ∀ y, R x y → B y := by
  constructor
  · intro h x a
    constructor
    · apply Classical.byContradiction
      intro n
      have s : Sample R B [(some x, none)] := by
        intro i o m
        simp at m
        obtain ⟨rfl,rfl⟩ := m
        exact n
      exact h _ s _ _ (List.mem_singleton_self _) a
    · intro y r
      have s : Sample R B [(some x, some y)] := by
        intro i o m
        simp at m
        obtain ⟨rfl,rfl⟩ := m
        exact r
      exact h _ s _ _ (List.mem_singleton_self _) a
  · intro h g s i o m a
    have r := s i o m
    cases i with
    | none => exact r
    | some x =>
      cases o with
      | none => exact r (h x a).1
      | some y => exact (h x a).2 y r
end Graph
end ProofSTT
