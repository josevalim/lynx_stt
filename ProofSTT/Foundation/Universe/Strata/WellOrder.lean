import ProofSTT.Foundation.Universe.Strata.Order

/-!
The strict order by naming is well-founded. A union of universes
can have too few codes to be closed. Taking its least closure gives
the supremum. The first limit of the canonical internal hierarchy
exists even when some finite steps have stabilized.
-/
namespace ProofSTT.Foundation.Universe.Strata
open Ty
universe u

variable {A U V : Subset.{u}} {x y : Obj.{u}}

theorem wellFounded : WellFounded.{u+2} (fun U V : Subset.{u} => InU V U) := by
  let r := fun A B : Subset.{u} => InU B A
  have t (x : Obj.{u}) : Acc r (contents x) := by
    induction x using founded with
    | step x ih =>
      constructor
      rintro A ⟨y,h,k⟩
      rw [← contents_eq h]; exact ih y k
  constructor
  intro V
  constructor
  rintro U ⟨z,p,_⟩
  rw [← contents_eq p]; exact t z

/-- Well-founded induction on internal universes, with no numerical
bound on how many smaller universes a step can depend upon. -/
theorem induction {P : Subset.{u} → Prop}
    (k : ∀ U, Hereditary U → (∀ V, Hereditary V → InU U V → P V) → P U) :
    ∀ U, Hereditary U → P U := by
  intro U
  induction U using wellFounded.induction with
  | h U ih => exact fun m => k U m (fun V p t => ih V t p)

def together (F : Ty Subset.{u}) : Subset.{u} := fun x => ∃ U, F U ∧ U x
def supremum (F : Ty Subset.{u}) := least (together F)

variable {F : Ty Subset.{u}}

theorem upper (h : F U) : U ⊑ supremum F := fun _ p => seed _ _ ⟨U,h,p⟩

theorem smallest (c : Closed U) (t : ∀ V, F V → V ⊑ U) : supremum F ⊑ U := by
  apply least_le c
  rintro x ⟨V,h,k⟩; exact t V h x k

theorem supremum_closed (h : ∀ U, F U → Hereditary U) : Hereditary (supremum F) := by
  apply generated
  · rintro x ⟨U,p,q⟩; exact (h _ p).names x q
  · rintro x ⟨U,p,q⟩
    have c := h _ p
    exact Ty.trans (c.descend (code c.toClosed q))
      (Ty.trans c.hull (Hull.mono (upper p)))

def finite (U : Subset.{u}) := ∃ i, U = stage i
def limit := supremum.{u} finite

theorem limit_closed : Hereditary.{u} limit := by
  apply supremum_closed
  rintro _ ⟨_,rfl⟩; exact hereditary _

theorem stage_limit (i) : stage.{u} i ⊑ limit := upper (F := finite) ⟨i,rfl⟩

theorem limit_le (c : Closed U) : limit ⊑ U ↔ ∀ i, stage i ⊑ U := by
  refine ⟨fun h i => Ty.trans (stage_limit i) h,fun h => smallest c ?_⟩
  rintro _ ⟨i,rfl⟩; exact h i

theorem finite_or_limit (c : Hereditary U) : finite U ∨ limit ⊑ U := by
  by_cases k : finite U
  · exact .inl k
  right
  apply (limit_le c.toClosed).mpr
  intro i
  induction i with
  | zero => exact least_le c.toClosed (fun _ m => m.elim)
  | succ i ih =>
    exact (immediate i c).resolve_left (fun h => k ⟨i,Ty.ext h ih⟩)

theorem tower_strict :
    (∀ n, Supports.{u} n) ↔ ∀ i, InU.{u} limit (stage i) := by
  constructor
  · intro h i; exact (stage_in (supports_iff.mp (h _))).mono (stage_limit _)
  · intro h n; cases n with
    | zero => exact ground
    | succ i => exact supports_iff.mpr (h i).small

theorem absolute_limit (c : Hereditary U) (p : ¬ finite U) :
    IsSmall U → ∀ i, InU U (stage i) := by
  intro h i
  have t := (finite_or_limit c).resolve_left p
  have d := Ty.trans (stage_limit i) t
  exact (stage_in (h.sub d)).mono (Ty.trans (stage_limit _) t)

end ProofSTT.Foundation.Universe.Strata
