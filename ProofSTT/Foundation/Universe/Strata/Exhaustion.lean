import ProofSTT.Foundation.Universe.Strata.Hereditary

/-!
A hereditary closed collection which misses even one name has
uniformly bounded branching. The finite-path theorem then makes
it small. Consequently a stalled stage has reached all codes.
-/
namespace ProofSTT.Foundation.Universe.Strata
open Ty
universe u

variable {A U V : Subset.{u}} {x y : Obj.{u}}
open Size (Fits comparable Bounded)

theorem bounded_of_missing (c : Hereditary U) (t : A ⊑ domain U) (h : ¬InU U A) :
    Bounded (domain U) A where
  pair := c.unpack
  descend := c.descend
  branch {x} p := by
    have d : InU U (contents x) := by
      by_cases k : codes x
      · exact c.member (c.recognize p k)
      · apply c.down c.bot
        rintro _ ⟨_,m,_⟩; exact (k ⟨_,m⟩).elim
    exact (comparable (Subtype (contents x)) (Subtype A)).resolve_right
      fun r => h (Fits.cover r c.toClosed d t)

theorem complete (c : Hereditary U) (k : ¬ IsSmall U) (s : IsSmall A)
    (t : A ⊑ domain U) : InU U A := by
  apply Classical.byContradiction
  intro h
  exact k ((small_domain c.toClosed).mp ((bounded_of_missing c t h).small s))

theorem exhausts (c : Hereditary U) (k : ¬ IsSmall U) : domain U = any := by
  apply Ty.ext (fun _ _ => trivial)
  intro x _
  clear ‹any x›
  induction x using structural with
  | l a h => rw [atom_runtime]; exact all_runtime c.toClosed _
  | p a b l r => exact paired c.toClosed l r
  | g I f ih =>
    apply (c.at_code (isGroup f)).mpr
    apply complete c k (IsSmall.of_image _)
    rintro _ ⟨i,rfl⟩; exact ih i

theorem large_iff (c : Hereditary U) : ¬ IsSmall U ↔ U = codes := by
  constructor
  · intro h
    apply Ty.ext c.names
    intro x p; exact c.recognize (by rw [exhausts c h]; trivial) p
  · rintro rfl; exact codes_large

theorem proper_iff (c : Hereditary U) : IsSmall U ↔ U ≠ codes :=
  ⟨by rintro p rfl; exact codes_large p,fun h => Classical.byContradiction
    fun t => h ((large_iff c).mp t)⟩

theorem stops_iff (i : Nat) :
    stage.{u} (i+1) = stage i ↔ stage.{u} i = codes := by
  rw [← large_iff (hereditary _)]
  exact ⟨fun e h => stage_strict h (Nat.lt_succ_self i) (e ▸ Ty.refl _),stabilizes⟩

theorem rank_iff (i : Nat) : Supports.{u} (i+1) ↔ stage.{u} i ≠ codes :=
  supports_iff.trans (proper_iff (hereditary _))

theorem stops (i : Nat) (k : ¬ Supports.{u} (i+1)) {j} (p : i ≤ j) :
    stage.{u} j = codes := by
  have t := (large_iff (hereditary i)).mp (fun s => k (supports_iff.mpr s))
  exact Ty.ext (stage_closed _).names (by rw [← t]; exact cumulative p)

end ProofSTT.Foundation.Universe.Strata
