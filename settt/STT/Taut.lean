import STT.Rules

/-!
# Propositional tautologies

`PTaut Φ A B`: the inclusion `A ≤ B` holds for every assignment of truth values to the
non-Boolean subterms (atoms) that satisfies the facts `Φ`. `tautCheck` decides it by truth
tables, and `tautCheck_iff` proves the decision exact. `Sub.taut` proves it sound.
-/

namespace STT

/-- Propositional value of a type, with the non-Boolean subterms as atoms. -/
def Ty.pv (v : Ty → Prop) : Ty → Prop
  | .or A B => A.pv v ∨ B.pv v
  | .not A => ¬A.pv v
  | .empty => False
  | T => v T

/-- `A ≤ B` is a tautology given the facts `Φ`. -/
def PTaut (Φ : List (Ty × Ty)) (A B : Ty) : Prop :=
  ∀ v : Ty → Prop, (∀ f ∈ Φ, f.1.pv v → f.2.pv v) → A.pv v → B.pv v

theorem den_pv (T : Ty) (ρ : Env) (η : TEnv) (x : D) :
    T.pv (fun T => den T ρ η x) ↔ den T ρ η x := by
  induction T with
  | or A B iha ihb => simp only [Ty.pv, den, iha, ihb]
  | not A ih => simp only [Ty.pv, den, ih]
  | empty => simp [Ty.pv, den]
  | _ => rfl

theorem Sub.taut {Γ : Ctx} {A B : Ty} (Φ : List (Ty × Ty)) (hΦ : ∀ f ∈ Φ, Sub Γ f.1 f.2)
    (ht : PTaut Φ A B) : Sub Γ A B := by
  intro ρ hρ x hx
  have := ht (fun T => den T ρ η₀ x) (fun f hf h => (den_pv _ ρ η₀ x).2
    (hΦ f hf ρ hρ x ((den_pv _ ρ η₀ x).1 h))) ((den_pv _ ρ η₀ x).2 hx)
  exact (den_pv _ ρ η₀ x).1 this

/-! ## Truth tables -/

/-- The atoms of a type. -/
def Ty.atomsOf : Ty → List Ty
  | .or A B => A.atomsOf ++ B.atomsOf
  | .not A => A.atomsOf
  | .empty => []
  | T => [T]

/-- The value of a type under an assignment `β` to the atoms `L`. -/
def Ty.bv (L : List Ty) (β : List Bool) : Ty → Bool
  | .or A B => A.bv L β || B.bv L β
  | .not A => !A.bv L β
  | .empty => false
  | T => β.getD (L.idxOf T) false

/-- All assignments of length `n`. -/
def allBools : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBools n).flatMap fun β => [false :: β, true :: β]

theorem mem_allBools : ∀ (β : List Bool), β ∈ allBools β.length
  | [] => by simp [allBools]
  | b :: β => by
    simp only [allBools, List.length_cons, List.mem_flatMap]
    exact ⟨β, mem_allBools β, by cases b <;> simp⟩

theorem length_allBools : ∀ (n : Nat) (β : List Bool), β ∈ allBools n → β.length = n
  | 0, β, h => by simp [allBools] at h; subst h; rfl
  | n + 1, β, h => by
    simp only [allBools, List.mem_flatMap] at h
    obtain ⟨β', h', hβ⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hβ
    rcases hβ with rfl | rfl <;> simp [length_allBools n β' h']

def factsAtoms (Φ : List (Ty × Ty)) : List Ty := Φ.flatMap fun f => f.1.atomsOf ++ f.2.atomsOf

/-- Remove duplicates, so that the truth table has one column per distinct atom. -/
def dedup (l : List Ty) : List Ty := l.foldr List.insert []

theorem mem_dedup {l : List Ty} {a : Ty} : a ∈ dedup l ↔ a ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons b l ih =>
    simp only [dedup, List.foldr_cons] at ih ⊢
    rw [List.mem_insert_iff, ih, List.mem_cons]

def tautAtoms (Φ : List (Ty × Ty)) (A B : Ty) : List Ty := dedup (A.atomsOf ++ B.atomsOf ++ factsAtoms Φ)

/-- Decide a tautology by truth tables. -/
def tautCheck (Φ : List (Ty × Ty)) (A B : Ty) : Bool :=
  let L := tautAtoms Φ A B
  (allBools L.length).all fun β =>
    !(Φ.all fun f => !f.1.bv L β || f.2.bv L β) || !A.bv L β || B.bv L β

/-- Propositional and Boolean values agree when the atoms are listed. -/
theorem bv_pv (L : List Ty) (v : Ty → Prop) (β : List Bool)
    (hβ : ∀ T ∈ L, (β.getD (L.idxOf T) false = true ↔ v T)) :
    ∀ T : Ty, (∀ a ∈ T.atomsOf, a ∈ L) → (T.bv L β = true ↔ T.pv v) := by
  intro T
  induction T with
  | or A B iha ihb =>
    intro h
    simp only [Ty.atomsOf, List.mem_append] at h
    simp only [Ty.bv, Ty.pv, Bool.or_eq_true, iha fun a ha => h a (.inl ha), ihb fun a ha => h a (.inr ha)]
  | not A ih =>
    intro h
    simp only [Ty.bv, Ty.pv, Bool.not_eq_true', ← ih h, Bool.not_eq_true]
  | empty => intro _; simp [Ty.bv, Ty.pv]
  | _ => intro h; exact hβ _ (h _ (by simp [Ty.atomsOf]))

theorem atoms_sub_left {Φ : List (Ty × Ty)} {A B : Ty} : ∀ a ∈ A.atomsOf, a ∈ tautAtoms Φ A B := by
  intro a h; simp [tautAtoms, mem_dedup, h]

theorem atoms_sub_right {Φ : List (Ty × Ty)} {A B : Ty} : ∀ a ∈ B.atomsOf, a ∈ tautAtoms Φ A B := by
  intro a h; simp [tautAtoms, mem_dedup, h]

theorem atoms_sub_fact {Φ : List (Ty × Ty)} {A B : Ty} {f : Ty × Ty} (hf : f ∈ Φ) :
    (∀ a ∈ f.1.atomsOf, a ∈ tautAtoms Φ A B) ∧ (∀ a ∈ f.2.atomsOf, a ∈ tautAtoms Φ A B) := by
  constructor
  · intro a h; simp only [tautAtoms, mem_dedup, factsAtoms, List.mem_append, List.mem_flatMap]
    exact .inr ⟨f, hf, .inl h⟩
  · intro a h; simp only [tautAtoms, mem_dedup, factsAtoms, List.mem_append, List.mem_flatMap]
    exact .inr ⟨f, hf, .inr h⟩

theorem idxOf_getElem {L : List Ty} {T : Ty} (h : T ∈ L) : L[L.idxOf T]'(List.idxOf_lt_length_iff.2 h) = T :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.2 h)

/-- **The truth-table decision is exact.** -/
theorem tautCheck_iff (Φ : List (Ty × Ty)) (A B : Ty) : tautCheck Φ A B = true ↔ PTaut Φ A B := by
  constructor
  · intro h v hΦ hA
    let β : List Bool := (tautAtoms Φ A B).map fun T => @decide (v T) (Classical.propDecidable _)
    have hβ : ∀ T ∈ (tautAtoms Φ A B), (β.getD ((tautAtoms Φ A B).idxOf T) false = true ↔ v T) := by
      intro T hT
      have hi : (tautAtoms Φ A B).idxOf T < (tautAtoms Φ A B).length := List.idxOf_lt_length_iff.2 hT
      simp only [β, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
        Option.map_some, Option.getD_some, decide_eq_true_eq, idxOf_getElem hT]
    have hmem : β ∈ allBools (tautAtoms Φ A B).length := by
      have := mem_allBools β; simp only [β, List.length_map] at this; exact this
    have := (List.all_eq_true.1 h) β hmem
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_false] at this
    rcases this with (⟨f, hf, hnf⟩ | hnA) | hB
    · exfalso
      simp only [not_or, Bool.not_eq_false] at hnf
      have h₁ := (bv_pv (tautAtoms Φ A B) v β hβ _ (atoms_sub_fact hf).1).1 hnf.1
      have h₂ := hΦ f hf h₁
      have := (bv_pv (tautAtoms Φ A B) v β hβ _ (atoms_sub_fact hf).2).2 h₂
      simp [this] at hnf
    · exfalso
      have := (bv_pv (tautAtoms Φ A B) v β hβ _ atoms_sub_left).2 hA
      simp [this] at hnA
    · exact (bv_pv (tautAtoms Φ A B) v β hβ _ atoms_sub_right).1 hB
  · intro h
    simp only [tautCheck, List.all_eq_true]
    intro β hβl
    let v : Ty → Prop := fun T => β.getD ((tautAtoms Φ A B).idxOf T) false = true
    have hβ : ∀ T ∈ (tautAtoms Φ A B), (β.getD ((tautAtoms Φ A B).idxOf T) false = true ↔ v T) := fun _ _ => Iff.rfl
    by_cases hΦ : (Φ.all fun f => !f.1.bv (tautAtoms Φ A B) β || f.2.bv (tautAtoms Φ A B) β) = true
    · by_cases hA : A.bv (tautAtoms Φ A B) β = true
      · have hΦ' : ∀ f ∈ Φ, f.1.pv v → f.2.pv v := by
          intro f hf h₁
          have := (List.all_eq_true.1 hΦ) f hf
          simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
          rcases this with h' | h'
          · exact absurd ((bv_pv (tautAtoms Φ A B) v β hβ _ (atoms_sub_fact hf).1).2 h₁) (by simp [h'])
          · exact (bv_pv (tautAtoms Φ A B) v β hβ _ (atoms_sub_fact hf).2).1 h'
        have := h v hΦ' ((bv_pv (tautAtoms Φ A B) v β hβ _ atoms_sub_left).1 hA)
        simp [(bv_pv (tautAtoms Φ A B) v β hβ _ atoms_sub_right).2 this]
      · simp [hA]
    · simp [hΦ]

end STT
