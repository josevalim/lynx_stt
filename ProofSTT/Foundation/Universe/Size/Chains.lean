import ProofSTT.Core

/-!
Comparison by maximal partial matchings. First construct a maximal
element for any collection closed under unions of chains. Iterating
a chosen inflationary operation through arbitrary unions gives a
chain even when the operation is not monotone.
-/
namespace ProofSTT.Foundation.Universe.Size

open Ty
universe u

variable {α : Type u}

def sup (C : Ty (Ty α)) : Ty α := fun x => ∃ a, C a ∧ a x
def chain (C : Ty (Ty α)) := ∀ a, C a → ∀ b, C b → a ⊑ b ∨ b ⊑ a

private inductive Step (f : Ty α → Ty α) : Ty (Ty α)
  | next {a} : Step f a → Step f (f a)
  | limit (C : Ty (Ty α)) (p : ∀ a, C a → Step f a) : Step f (sup C)

private def Below (f : Ty α → Ty α) (a : Ty α) :=
  ∀ b, Step f b → b ⊑ a → ¬a ⊑ b → f b ⊑ a

section
variable {f : Ty α → Ty α} (g : ∀ a, a ⊑ f a)
include g

private theorem splitAt {a b} (d : Below f a) (k : Step f b) :
    b ⊑ a ∨ f a ⊑ b := by
  induction k with
  | @next b _ ih =>
    rcases ih with l|r
    · by_cases h : a ⊑ b
      · rw [Ty.ext l h]; exact .inr (Ty.refl _)
      · exact .inl (d _ ‹Step f b› l h)
    · exact .inr (Ty.trans r (g _))
  | limit C _ ih =>
    by_cases h : ∀ b, C b → b ⊑ a
    · left; rintro _ ⟨_,m,p⟩; exact h _ m _ p
    · obtain ⟨b,t,p⟩ := Classical.byContradiction (p := ∃ b, C b ∧ ¬b ⊑ a) fun n =>
        h (fun b t => Classical.byContradiction fun p => n ⟨b,t,p⟩)
      exact .inr fun _ k => ⟨_,t,(ih b t).resolve_left p _ k⟩

private theorem below {a} (h : Step f a) : Below f a := by
  induction h with
  | @next a _ ih =>
    intro b hb _ p
    have r := (splitAt g ih hb).resolve_right p
    by_cases t : a ⊑ b
    · rw [Ty.ext r t]; exact Ty.refl _
    · exact Ty.trans (ih b hb r t) (g _)
  | limit C _ ih =>
    intro b hb _ p
    have m : ∃ a, C a ∧ ¬a ⊑ b := by
      apply Classical.byContradiction
      intro k; apply p; rintro x ⟨a,u,r⟩
      exact Classical.byContradiction fun t => k ⟨a,u,fun d => t (d x r)⟩
    obtain ⟨a,u,n⟩ := m
    have r := (splitAt g (ih _ u) hb).resolve_right (fun k => n (Ty.trans (g _) k))
    exact fun _ t => ⟨_,u,ih _ u b hb r n _ t⟩

private theorem linear : chain (Step f) := by
  intro a ha b hb
  rcases splitAt g (below g ha) hb with h|k
  · exact .inr h
  · exact .inl (Ty.trans (g a) k)

end

theorem maximal (P : Ty (Ty α)) (h : ∀ C, chain C → C ⊑ P → P (sup C)) :
    ∃ a, P a ∧ ∀ b, P b → a ⊑ b → b ⊑ a := by
  classical
  let next (a : Ty α) := ∃ b, P b ∧ a ⊑ b ∧ ¬ b ⊑ a
  let f (a) := if k : next a then Classical.choose k else a
  have g : ∀ a, a ⊑ f a := by
    intro a; unfold f; split
    · rename_i k; exact (Classical.choose_spec k).2.1
    · exact Ty.refl _
  have ok : Step f ⊑ P := by
    intro a p
    induction p with
    | next _ ih =>
      unfold f; split
      · rename_i k; exact (Classical.choose_spec k).1
      · exact ih
    | limit C k ih =>
      exact h C (fun _ x _ y => linear g _ (k _ x) _ (k _ y)) ih
  let t := sup (Step f)
  have last : f t ⊑ t := fun _ p => ⟨_,Step.next (Step.limit (Step f) (Ty.refl _)),p⟩
  refine ⟨t,h _ (linear g) ok,fun b k m => ?_⟩
  apply Classical.byContradiction
  intro n
  have s : next t := ⟨b,k,m,n⟩
  dsimp only [f] at last
  rw [dite_eq_left s] at last
  exact (Classical.choose_spec s).2.2 last

end ProofSTT.Foundation.Universe.Size
