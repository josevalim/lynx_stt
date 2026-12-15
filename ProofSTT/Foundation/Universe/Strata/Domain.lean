import ProofSTT.Foundation.Universe.Size.Separate

/-!
The domain of a closed universe is the union of the types named in
it. A point belongs to the domain exactly when its singleton is
one of those types. At the next level even the whole domain is a type.
-/
namespace ProofSTT.Foundation.Universe.Strata
open Ty
universe u

variable {A U V : Subset.{u}} {x y : Obj.{u}}

def domain (U : Subset.{u}) : Subset.{u} := fun x => InU U (one x)

theorem mono (e : U ⊑ V) : domain U ⊑ domain V := fun _ p => InU.mono p e

theorem outer : domain.{u} codes = any :=
  Ty.ext (fun _ _ => trivial) (fun _ _ => inU_codes.mpr (IsSmall.point _))

theorem code (c : Closed U) (t : U x) : domain U x := by
  have p := c.member t
  exact c.point (c.code p) (box_contents (c.names _ t))

theorem inhabit (c : Closed U) (h : InU U A) : A ⊑ domain U :=
  fun _ m => c.point h m

theorem all_runtime (c : Closed U) (v) : domain U (runtime v) :=
  c.point c.base ⟨_,trivial,rfl⟩

theorem paired (c : Closed U) (p : domain U x) (q : domain U y) :
    domain U (node x y) :=
  c.point (c.prod p q) (at_node.mpr ⟨rfl,rfl⟩)

theorem union (c : Closed U) : domain U = unionAt U contents := by
  apply Ty.ext
  · rintro a ⟨x,k,t⟩; exact ⟨x,t,by rw [contents_eq k]; rfl⟩
  · rintro _ ⟨_,h,m⟩; exact c.point (c.member h) m

theorem larger (c : Closed U) (d : Closed V) (e : U ⊑ V) (p : InU V U) :
    InU V (domain U) := by
  rw [union c]; exact d.union p fun x t => d.member (e x t)

theorem small_domain (c : Closed U) : IsSmall (domain U) ↔ IsSmall U :=
  ⟨fun p => p.sub (fun _ => code c),
   fun p => (larger c codes_closed c.names (inU_codes.mpr p)).small⟩

theorem no_domain (c : Closed U) : ¬InU U (domain U) := by
  rintro ⟨_,h,p⟩; exact no_containment h (code c p)

theorem no_universe (U : Subset.{u}) : ¬InU U U := by
  rintro ⟨_,h,p⟩; exact no_containment h p

/-- Heredity excludes extraneous codes or pairs with components
outside the universe. It will follow from canonical minimality. -/
structure Hereditary (U : Subset.{u}) : Prop extends Closed U where
  unpack : ∀ {x y}, domain U (node x y) → domain U x ∧ domain U y
  recognize : ∀ {x}, domain U x → codes x → U x

theorem Hereditary.descend (c : Hereditary U) (h : domain U x) :
    contents x ⊑ domain U := by
  intro y p
  have k : codes x := by obtain ⟨A,t,_⟩ := p; exact ⟨_,t⟩
  exact c.point (c.member (c.recognize h k)) p

theorem Hereditary.at_code (c : Hereditary U) (k : boxes A x) :
    domain U x ↔ InU U A :=
  ⟨fun h => ⟨_,k,c.recognize h ⟨_,k⟩⟩,fun h => code c.toClosed (h.named k)⟩

theorem Hereditary.at_pair (c : Hereditary U) :
    domain U (node x y) ↔ domain U x ∧ domain U y :=
  ⟨c.unpack,fun h => paired c.toClosed h.1 h.2⟩

theorem Hereditary.names_eq (c : Hereditary U) : (domain U ⋒ codes) = U :=
  Ty.ext (fun _ h => c.recognize h.1 h.2) (fun _ t => ⟨code c.toClosed t,c.names _ t⟩)

theorem Hereditary.no_self (c : Hereditary U) (p : IsSmall U) :
    ¬domain U p.code := fun h =>
  no_universe _ ((c.at_code p.witness).mp h)

theorem outer_hereditary : Hereditary.{u} codes where
  toClosed := codes_closed
  unpack := by rw [outer]; exact fun _ => ⟨trivial,trivial⟩
  recognize := fun _ k => k

end ProofSTT.Foundation.Universe.Strata
