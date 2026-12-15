import ProofSTT.Foundation.Universe.Shape

/-!
Extensional names for small subsets. Names are unique where they
exist. A box applied to an unnameable collection is the empty type.
This is a new interpretation of the syntax, used only in this model.
-/
namespace ProofSTT.Foundation.Universe
open Ty

universe u

noncomputable section

def atom (v : Val) (h : Omega.leaf v) : Obj.{u} := name (.leaf v h)
def node (x y : Obj.{u}) : Obj.{u} := name (.pair (rep x) (rep y))
def group {I : Type u} (f : I → Obj.{u}) : Obj.{u} := name (.family I (rep ∘ f))

def image {I : Type u} (f : I → Obj.{u}) : Subset.{u} := fun x => ∃ i, x = f i
def IsSmall (A : Subset.{u}) : Prop := ∃ (I : Type u) (f : I → Obj.{u}), A = image f
def boxes (A : Subset.{u}) : Subset.{u} :=
  fun x => ∃ (I : Type u) (f : I → Obj.{u}), A = image f ∧ x = group f
def codes : Subset.{u} := fun x => ∃ A, boxes A x
def contents (x : Obj.{u}) : Subset.{u} := fun y => ∃ A, boxes A x ∧ A y

variable {I J : Type u} {a b : Val} {l : Omega.leaf a} {r : Omega.leaf b}
  {x y z v : Obj.{u}} {A B : Subset.{u}} {f : I → Obj.{u}} {g : J → Obj.{u}}

@[simp] theorem atom_eq : atom.{u} a l = atom b r ↔ a = b := name_eq
@[simp] theorem node_eq : node x y = node z v ↔ x = z ∧ y = v := by
  rw [node,node,name_eq,Shape.same,← name_eq,← name_eq]
  simp
@[simp] theorem atom_node : atom a l ≠ node x y := fun h => (name_eq.mp h).elim
@[simp] theorem node_atom : node x y ≠ atom a l := Ne.symm atom_node
@[simp] theorem atom_group : atom a l ≠ group f := fun h => (name_eq.mp h).elim
@[simp] theorem group_atom : group f ≠ atom a l := Ne.symm atom_group
@[simp] theorem node_group : node x y ≠ group f := fun h => (name_eq.mp h).elim
@[simp] theorem group_node : group f ≠ node x y := Ne.symm node_group

theorem group_eq : group f = group g ↔ image f = image g := by
  rw [group,group,name_eq,Shape.same]
  simp only [Function.comp_apply,← name_eq,name_rep]
  constructor
  · rintro ⟨k,t⟩
    exact Ty.ext (by rintro _ ⟨i,rfl⟩; exact k i)
      (by rintro _ ⟨j,rfl⟩; obtain ⟨i,p⟩ := t j; exact ⟨i,p.symm⟩)
  · intro e
    have m (i) : image f (f i) := ⟨i,rfl⟩
    have n (j) : image g (g j) := ⟨j,rfl⟩
    rw [e] at m
    rw [← e] at n
    exact ⟨m,fun j => by obtain ⟨i,p⟩ := n j; exact ⟨i,p.symm⟩⟩

theorem box_small (h : boxes A x) : IsSmall A := by
  obtain ⟨I,f,e,_⟩ := h; exact ⟨I,f,e⟩

theorem box_unique (h : boxes A x) (k : boxes A y) : x = y := by
  obtain ⟨_,_,a,rfl⟩ := h
  obtain ⟨_,_,b,rfl⟩ := k
  exact group_eq.mpr (a.symm.trans b)

theorem box_ext (h : boxes A x) (k : boxes B x) : A = B := by
  obtain ⟨_,_,rfl,rfl⟩ := h
  obtain ⟨_,_,rfl,e⟩ := k
  exact group_eq.mp e

theorem boxed (h : boxes A x) : boxes A = one x :=
  Ty.ext (fun _ k => box_unique k h) (by rintro _ rfl; exact h)

theorem small_iff : IsSmall A ↔ ∃ x, boxes A x :=
  ⟨by rintro ⟨I,f,rfl⟩; exact ⟨group f,I,f,rfl,rfl⟩,by rintro ⟨_,h⟩; exact box_small h⟩

theorem isGroup (f : I → Obj.{u}) : boxes (image f) (group f) := ⟨I,f,rfl,rfl⟩

theorem contents_eq (h : boxes A x) : contents x = A :=
  Ty.ext (by rintro y ⟨B,k,m⟩; rwa [box_ext k h] at m) (fun _ m => ⟨A,h,m⟩)

theorem box_contents (h : codes x) : boxes (contents x) x := by
  obtain ⟨A,k⟩ := h; rwa [contents_eq k]

theorem box_member (h : boxes A x) : boxes A ⊑ B ↔ B x :=
  ⟨fun m => m _ h,fun m _ k => (box_unique h k) ▸ m⟩

theorem box_equal (h : IsSmall A) : boxes A ⊑ boxes B ↔ A = B := by
  obtain ⟨_,k⟩ := small_iff.mp h
  exact ⟨fun d => box_ext k (d _ k),by rintro rfl; exact Ty.refl _⟩

theorem box_node : ¬boxes A (node x y) := by rintro ⟨_,_,_,e⟩; exact node_group e
theorem box_atom : ¬boxes A (atom a l) := by rintro ⟨_,_,_,e⟩; exact atom_group e

theorem contents_node (x y : Obj.{u}) : contents (node x y) = Ty.empty :=
  Ty.ext (by rintro _ ⟨_,h,_⟩; exact (box_node h).elim) (fun _ h => h.elim)
theorem contents_atom (a l) : contents (atom.{u} a l) = Ty.empty :=
  Ty.ext (by rintro _ ⟨_,h,_⟩; exact (box_atom h).elim) (fun _ h => h.elim)

end
end ProofSTT.Foundation.Universe
