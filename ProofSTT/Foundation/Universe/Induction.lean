import ProofSTT.Foundation.Universe.Domain

/-!
Structural induction survives extensional identification of presentations.
Membership induction also handles atoms and ordered pairs, both of which
have no collection members. No object can name all objects or all codes.
-/
namespace ProofSTT.Foundation.Universe
open Ty

universe u

@[simp] theorem name_pair (s t : Shape.{u}) :
    name (.pair s t) = node (name s) (name t) :=
  name_eq.mpr ⟨Shape.symm (rep_name _),Shape.symm (rep_name _)⟩

@[simp] theorem name_family (I : Type u) (f : I → Shape.{u}) :
    name (.family I f) = group (fun i => name (f i)) :=
  name_eq.mpr ⟨fun i => ⟨i,Shape.symm (rep_name _)⟩,fun i => ⟨i,Shape.symm (rep_name _)⟩⟩

@[simp] theorem contents_group {I : Type u} (f : I → Obj.{u}) :
    contents (group f) = image f := contents_eq (isGroup _)

theorem structural {P : Obj.{u} → Prop}
    (l : ∀ a h, P (atom a h))
    (p : ∀ x y, P x → P y → P (node x y))
    (g : ∀ (I : Type u) (f : I → Obj.{u}), (∀ i, P (f i)) → P (group f))
    (x : Obj.{u}) : P x := by
  rw [← name_rep x]
  induction rep x with
  | leaf a h => exact l a h
  | pair a b ha hb => rw [name_pair]; exact p _ _ ha hb
  | family I f ih => rw [name_family]; exact g _ _ ih

theorem founded {P : Obj.{u} → Prop}
    (step : ∀ x, (∀ y, contents x y → P y) → P x)
    (x : Obj.{u}) : P x := by
  apply structural (P := P) _ _ _ x
  · intro a h; apply step; rw [contents_atom]; exact fun _ h => h.elim
  · intro a b _ _; apply step; rw [contents_node]; exact fun _ h => h.elim
  · intro I f ih; apply step; rw [contents_group]
    rintro _ ⟨i,rfl⟩; exact ih i

theorem no_self (x : Obj.{u}) : ¬ contents x x :=
  founded (P := fun y => ¬contents y y) (fun y ih h => ih y h h) x

theorem no_containment {A : Subset.{u}} {x : Obj.{u}} (h : boxes A x) : ¬ A x := by
  rw [← contents_eq h]; exact no_self _

theorem top_large : ¬ IsSmall.{u} any := by
  intro h; obtain ⟨x,k⟩ := small_iff.mp h; exact no_containment k trivial

theorem codes_large : ¬ IsSmall.{u} codes := by
  intro h; obtain ⟨x,k⟩ := small_iff.mp h; exact no_containment k ⟨_,k⟩

theorem unboxed {A : Subset.{u}} (h : ¬ IsSmall A) : boxes A = Ty.empty :=
  Ty.ext (fun _ k => (h (box_small k)).elim) (fun _ k => k.elim)

end ProofSTT.Foundation.Universe
