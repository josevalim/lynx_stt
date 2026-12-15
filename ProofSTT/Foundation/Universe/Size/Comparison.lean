import ProofSTT.Foundation.Universe.Size.Chains
import ProofSTT.Foundation.Universe.W.Size

/-! Classical comparison of the sizes of two collections. -/
namespace ProofSTT.Foundation.Universe.Size
open Ty
universe u v

private def Matching {α : Type u} {β : Type v} (s : Ty (α × β)) :=
  ∀ a b, s a → s b → (a.1 = b.1 ↔ a.2 = b.2)

private theorem full_match {α : Type u} {β : Type v} :
    ∃ s : Ty (α × β), Matching s ∧ ((∀ x, ∃ y, s (x,y)) ∨ ∀ y, ∃ x, s (x,y)) := by
  have closed (C : Ty (Ty (α × β))) (h : chain C) (k : C ⊑ Matching) :
      Matching (sup C) := by
    rintro a b ⟨p,l,r⟩ ⟨q,m,n⟩
    rcases h _ l _ m with t|t
    · exact k q m a b (t _ r) n
    · exact k p l a b r (t _ n)
  obtain ⟨s,t,m⟩ := maximal Matching closed
  refine ⟨s,t,?_⟩
  by_cases l : ∀ x, ∃ y, s (x,y)
  · exact .inl l
  right
  intro y
  apply Classical.byContradiction
  intro r
  have z : ∃ x, ¬∃ y, s (x,y) :=
    Classical.byContradiction fun n => l (fun x => Classical.byContradiction fun k => n ⟨x,k⟩)
  obtain ⟨x,h⟩ := z
  have apart (a : α × β) (p : s a) : a.1 = x ↔ a.2 = y := by
    obtain ⟨u,v⟩ := a
    exact ⟨by rintro rfl; exact (h ⟨v,p⟩).elim,by rintro rfl; exact (r ⟨u,p⟩).elim⟩
  have e : Matching (s ⋓ one (x,y)) := by
    rintro a b (p|rfl) (q|rfl)
    · exact t _ _ p q
    · exact apart _ p
    · exact ⟨fun k => ((apart _ q).mp k.symm).symm,fun k => ((apart _ q).mpr k.symm).symm⟩
    · exact ⟨fun _ => rfl,fun _ => rfl⟩
  exact h ⟨_,m _ e (fun _ k => .inl k) _ (.inr rfl)⟩

theorem comparable (α : Type u) (β : Type v) :
    (∃ f : α → β, Function.Injective f) ∨ ∃ g : β → α, Function.Injective g := by
  obtain ⟨s,h,p|p⟩ := full_match (α := α) (β := β)
  · exact .inl ⟨fun x => Classical.choose (p x),fun x y =>
      (h _ _ (Classical.choose_spec (p x)) (Classical.choose_spec (p y))).mpr⟩
  · exact .inr ⟨fun x => Classical.choose (p x),fun x y =>
      (h _ _ (Classical.choose_spec (p x)) (Classical.choose_spec (p y))).mp⟩

def Fits (A B : Subset.{u}) := ∃ f : Subtype A → Subtype B, Function.Injective f

variable {U A B : Subset.{u}}

theorem Fits.cover (e : Fits A B) (c : Closed U) (t : InU U B)
    (points : ∀ x, A x → InU U (one x)) : InU U A := by
  obtain ⟨f,p⟩ := e
  apply c.cover t points (fun x y => ∃ a : A x, y = (f ⟨x,a⟩).val)
  · intro x a; exact ⟨_,(f ⟨x,a⟩).property,a,rfl⟩
  · rintro x y z _ _ ⟨a,rfl⟩ ⟨b,h⟩
    exact congrArg Subtype.val (p (Subtype.ext h))

theorem Fits.small (e : Fits A B) (s : IsSmall B) : IsSmall A :=
  (e.cover codes_closed (inU_codes.mpr s) (fun _ _ => inU_codes.mpr (IsSmall.point _))).small

theorem Fits.large (s : IsSmall A) (n : ¬IsSmall B) : Fits A B :=
  (comparable (Subtype A) (Subtype B)).resolve_right fun h => n (Fits.small h s)

end ProofSTT.Foundation.Universe.Size
