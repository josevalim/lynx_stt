import ProofSTT.Foundation.Universe.Pure.Runtime

/-!
Code every runtime value numerically. Its former non-pair leaves
other than [] may now be used as abstract labels. The bijection is
a semantic witness. Only the set of available labels matters in syntax.
-/
namespace ProofSTT.Foundation.Universe.Pure
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Strata
open Omega.Pure (Small data ClosedAt)
universe u

variable {ρ : Env.{u}} {a b d p j : Term}

variable {A B D U V : Subset.{u}} {x y : Obj.{u}}
variable (c : Hereditary U)

def leaf : Subset.{u} := ∼ₜ product any any
def free : Subset.{u} := leaf ⋒ ∼ₜ one (runtime .nil)
def spare (U : Subset.{u}) := domain U ⋒ free

theorem unused (p : codes x) : free x := by
  obtain ⟨_,h⟩ := p
  refine ⟨?_,?_⟩
  · rintro ⟨_,_,rfl,_⟩; exact box_node h
  · rintro rfl; exact box_runtime h

include c

theorem local_atoms :
    within (domain U) ρ Omega.Reduction.atoms = domain U ⋒ leaf := by
  rw [Omega.Reduction.atoms,Omega.Reduction.pairs,within,within,local_top]
  funext x; apply propext; apply and_congr_right
  intro t
  apply not_congr
  constructor
  · rintro ⟨x,y,rfl,_⟩; exact at_node.mpr ⟨trivial,trivial⟩
  · rintro ⟨x,y,rfl,_⟩; exact at_node.mpr (c.unpack t)

theorem matching :
    ∃ f : Subtype U → Subtype (spare U), Function.Injective f ∧ Function.Surjective f := by
  let l : Subtype U → Subtype (spare U) :=
    fun z => ⟨z.val,code c.toClosed z.property,unused (c.names _ z.property)⟩
  let r : Subtype (spare U) → Subtype U :=
    fun z => ⟨(IsSmall.point z.val).code,
      InU.named z.property.1 (IsSmall.point z.val).witness⟩
  apply Omega.Pure.match_labels (f := l) (g := r)
  · exact fun _ _ h => Subtype.ext (congrArg (@Subtype.val _ (spare U)) h)
  · intro x y h
    exact Subtype.ext (one_inj ((IsSmall.eq (IsSmall.point x.val)
      (IsSmall.point y.val)).mp (congrArg Subtype.val h)))

noncomputable def letters (c : Hereditary U) := Classical.choose (matching c)
open Classical in
noncomputable def anonymous (c : Hereditary U) (x : Obj.{u}) :=
  if p : U x then (letters c ⟨x,p⟩).val else x

theorem letter_free (p : codes x) : free (anonymous c x) := by
  rw [anonymous]; split
  · exact (letters c _).property.2
  · exact unused p

theorem letter_in (p : codes x) : domain U (anonymous c x) ↔ U x := by
  rw [anonymous]; split
  · exact iff_of_true (letters c _).property.1 ‹U x›
  · exact ⟨fun h => c.recognize h p,fun h => code c.toClosed h⟩

theorem letter_inj (p : codes x) (q : codes y)
    (e : anonymous c x = anonymous c y) : x = y := by
  have t : U x ↔ U y := by rw [← letter_in c p,← letter_in c q,e]
  by_cases h : U x
  · rw [anonymous,anonymous,dite_eq_left h,dite_eq_left (t.mp h)] at e
    have d : Function.Injective (letters c) := (Classical.choose_spec (matching c)).1
    exact congrArg Subtype.val (d (Subtype.ext e))
  · rwa [anonymous,anonymous,dite_eq_right h,dite_eq_right (mt t.mpr h)] at e

theorem letter_onto (p : spare U x) : ∃ y, U y ∧ x = anonymous c y := by
  have d : Function.Surjective (letters c) := (Classical.choose_spec (matching c)).2
  obtain ⟨⟨y,h⟩,e⟩ := d ⟨x,p⟩
  exact ⟨y,h,by rw [anonymous,dite_eq_left h]; exact congrArg Subtype.val e.symm⟩

end ProofSTT.Foundation.Universe.Pure
