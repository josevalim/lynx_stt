import ProofSTT.Foundation.Universe.Strata.Exhaustion

/-!
Comparison is stronger than ordinary inclusion. A strictly larger
hereditary universe names the entire smaller universe, including
its domain and all subsets of the domain. The canonical successor
therefore leaves no intervening hereditary closed universe.
-/
namespace ProofSTT.Foundation.Universe.Strata
open Ty
universe u

variable {A U V : Subset.{u}} {x y : Obj.{u}}
open Size (Fits comparable Bounded)

/-- A missing name with all its members in both domains. -/
theorem first_gap (c : Hereditary U) (d : Hereditary V) (m : ¬U ⊑ V) :
    ∃ A, InU U A ∧ A ⊑ domain V ∧ ¬ InU V A := by
  apply Classical.byContradiction
  intro k
  apply m
  have e : domain U ⊑ domain V := by
    intro x h
    induction x using structural with
    | l v p => rw [atom_runtime]; exact all_runtime d.toClosed _
    | p x y l r => exact paired d.toClosed (l (c.unpack h).1) (r (c.unpack h).2)
    | g I f ih =>
      apply (d.at_code (isGroup f)).mpr
      have u := (c.at_code (isGroup f)).mp h
      have b : image f ⊑ domain V := by
        rintro _ ⟨i,rfl⟩; exact ih i (c.point u ⟨i,rfl⟩)
      exact Classical.byContradiction fun p => k ⟨_,u,b,p⟩
  exact fun _ t => d.recognize (e _ (code c.toClosed t)) (c.names _ t)

theorem linear (c : Hereditary U) (d : Hereditary V) : U ⊑ V ∨ V ⊑ U := by
  by_cases k : U ⊑ V
  · exact .inl k
  right
  apply Classical.byContradiction
  intro p
  obtain ⟨A,u,t,m⟩ := first_gap c d k
  obtain ⟨B,v,s,n⟩ := first_gap d c p
  rcases comparable (Subtype A) (Subtype B) with e|e
  · exact m (Fits.cover e d.toClosed v t)
  · exact n (Fits.cover e c.toClosed u s)

theorem strict_domain (c : Hereditary U) (d : Hereditary V) (m : ¬V ⊑ U) :
    InU V (domain U) := by
  have e := (linear c d).resolve_right m
  obtain ⟨A,t,k,n⟩ := first_gap d c m
  have h := bounded_of_missing c k n
  have p := Size.space_in d.toClosed t
  exact (h.separate.fits p.small).cover d.toClosed (d.pow p) (mono e)

theorem strict_iff (c : Hereditary U) (d : Hereditary V) :
    ¬V ⊑ U ↔ InU V U := by
  refine ⟨fun m => d.down (strict_domain c d m) (fun _ => code c.toClosed),?_⟩
  exact fun h k => no_universe _ (h.mono k)

theorem contains (c : Hereditary U) (d : Hereditary V) (h : InU V U) :
    U ⊑ V := (linear c d).resolve_right ((strict_iff c d).mpr h)

theorem trichotomy (c : Hereditary U) (d : Hereditary V) :
    InU V U ∨ U = V ∨ InU U V := by
  by_cases h : V ⊑ U
  · by_cases k : U ⊑ V
    · exact .inr (.inl (Ty.ext k h))
    · exact .inr (.inr ((strict_iff d c).mp k))
  · exact .inl ((strict_iff c d).mp h)

theorem gap (c : Hereditary U) (d : Hereditary V) :
    U ⊑ V ∨ successor V ⊑ U := by
  by_cases h : U ⊑ V
  · exact .inl h
  have k := (strict_iff d c).mp h
  right
  apply least_le c.toClosed
  exact fun _ t => t.elim (contains d c k _) k.named

theorem immediate (i : Nat) (c : Hereditary U) :
    U ⊑ stage i ∨ stage (i+1) ⊑ U := gap c (hereditary i)

theorem subsets (c : Hereditary U) (d : Hereditary V) (h : InU V U)
    (e : A ⊑ domain U) : InU V A :=
  d.down (strict_domain c d ((strict_iff c d).mpr h)) e

theorem lift_subsets (i : Nat) (t : Supports.{u} (i+1)) (h : A ⊑ domain (stage i)) :
    InU (stage (i+1)) A :=
  subsets (hereditary _) (hereditary _) (stage_in (supports_iff.mp t)) h

end ProofSTT.Foundation.Universe.Strata
