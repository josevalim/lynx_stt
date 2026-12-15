import ProofSTT.Foundation.Universe.Functions

/-!
Raising all indexing types by one preserves existing names. Every
subset of the old domain, even the whole domain, now has a name.
-/
namespace ProofSTT.Foundation.Universe

open Ty
universe u

def Shape.lift : Shape.{u} → Shape.{u+1}
  | .leaf v h => .leaf v h
  | .pair a b => .pair a.lift b.lift
  | .family I f => .family (ULift.{u+1} I) fun i => (f i.down).lift

theorem Shape.same_lift (s : Shape.{u}) : s.same s.lift := by
  induction s with
  | leaf => exact rfl
  | pair a b p q => exact ⟨p,q⟩
  | family _ _ ih => exact ⟨fun i => ⟨⟨i⟩,ih i⟩,fun i => ⟨i.down,ih i.down⟩⟩

noncomputable section

def higher (x : Obj.{u}) : Obj.{u+1} := name (rep x).lift

def higherSet (A : Subset.{u}) : Subset.{u+1} := fun y => ∃ x, A x ∧ y = higher x
def lowerSet (C : Subset.{u+1}) : Subset.{u} := fun x => C (higher x)

variable {A B : Subset.{u}} {x y : Obj.{u}} {C : Subset.{u+1}}

@[simp] theorem higher_name (s : Shape.{u}) : higher (name s) = name s.lift :=
  name_eq.mpr (Shape.trans (Shape.symm (Shape.same_lift _))
    (Shape.trans (rep_name s) (Shape.same_lift s)))

@[simp] theorem higher_inj : higher x = higher y ↔ x = y := by
  refine ⟨fun e => ?_,congrArg higher⟩
  have t := Shape.trans (Shape.same_lift (rep x)) (Shape.trans (name_eq.mp e)
    (Shape.symm (Shape.same_lift (rep y))))
  simpa only [name_rep] using name_eq.mpr t

@[simp] theorem higher_atom (v h) : higher.{u} (atom v h) = atom v h :=
  higher_name _

@[simp] theorem higher_node (x y : Obj.{u}) : higher (node x y) = node (higher x) (higher y) := by
  rw [node,higher_name,Shape.lift,name_pair]; rfl

@[simp] theorem higher_runtime (v : Val) : higher.{u} (runtime v) = runtime v := by
  cases v with
  | cons a b => rw [runtime,higher_node,higher_runtime a,higher_runtime b]; rfl
  | _ => exact higher_atom _ _

@[simp] theorem higher_group {I : Type u} (f : I → Obj.{u}) :
    higher (group f) = group (fun i : ULift.{u+1} I => higher (f i.down)) := by
  rw [group,higher_name,Shape.lift,name_family]; rfl

@[simp] theorem at_higher : higherSet A (higher x) ↔ A x := by simp [higherSet]
@[simp] theorem lower_higher (A : Subset.{u}) : lowerSet (higherSet A) = A := by
  funext x; exact propext at_higher

theorem higher_mono (h : A ⊑ B) : higherSet A ⊑ higherSet B := by
  rintro _ ⟨x,p,rfl⟩; exact ⟨_,h x p,rfl⟩

theorem higher_lower (h : C ⊑ higherSet A) : higherSet (lowerSet C) = C := by
  apply Ty.ext
  · rintro _ ⟨x,k,rfl⟩; exact k
  · intro y p; obtain ⟨x,_,rfl⟩ := h _ p; exact ⟨_,p,rfl⟩

theorem lower_sub (h : C ⊑ higherSet A) : lowerSet C ⊑ A :=
  fun _ k => at_higher.mp (h _ k)

@[simp] theorem higher_image {I : Type u} (f : I → Obj.{u}) :
    higherSet (image f) = image (fun i : ULift.{u+1} I => higher (f i.down)) := by
  apply Ty.ext
  · rintro _ ⟨_,⟨i,rfl⟩,rfl⟩; exact ⟨⟨i⟩,rfl⟩
  · rintro _ ⟨i,rfl⟩; exact ⟨_,⟨i.down,rfl⟩,rfl⟩

theorem higher_boxes (h : boxes A x) : boxes (higherSet A) (higher x) := by
  obtain ⟨_,_,rfl,rfl⟩ := h
  rw [higher_image,higher_group]; exact isGroup _

theorem higher_codes : higherSet.{u} codes ⊑ codes := by
  rintro _ ⟨x,⟨A,h⟩,rfl⟩; exact ⟨_,higher_boxes h⟩

@[simp] theorem higher_empty : higherSet.{u} Ty.empty = Ty.empty := by
  funext x; simp [higherSet,Ty.empty]

@[simp] theorem higher_point (x : Obj.{u}) : higherSet (one x) = one (higher x) := by
  funext y; simp [higherSet,one]

@[simp] theorem higher_contents (x : Obj.{u}) :
    contents (higher x) = higherSet (contents x) := by
  induction x using structural with
  | l a h => rw [higher_atom,contents_atom,contents_atom,higher_empty]
  | p a b => rw [higher_node,contents_node,contents_node,higher_empty]
  | g I f => rw [higher_group,contents_group,contents_group,higher_image]

@[simp] theorem higher_product (A B : Subset.{u}) :
    higherSet (product A B) = product (higherSet A) (higherSet B) := by
  apply Ty.ext
  · rintro _ ⟨_,⟨_,_,rfl,p,q⟩,rfl⟩
    rw [higher_node]; exact at_node.mpr ⟨at_higher.mpr p,at_higher.mpr q⟩
  · rintro _ ⟨_,_,rfl,⟨x,p,rfl⟩,⟨y,q,rfl⟩⟩
    exact ⟨_,at_node.mpr ⟨p,q⟩,(higher_node _ _).symm⟩

theorem higher_power (h : IsSmall A) : higherSet (power A) = power (higherSet A) := by
  apply Ty.ext
  · rintro _ ⟨_,⟨_,t,k⟩,rfl⟩; exact ⟨_,higher_mono t,higher_boxes k⟩
  · rintro z ⟨C,t,k⟩
    have d := h.sub (lower_sub t)
    refine ⟨d.code,⟨_,lower_sub t,d.witness⟩,?_⟩
    apply box_unique k
    have e := higher_boxes d.witness
    rwa [higher_lower t] at e

theorem higher_small (A : Subset.{u}) : IsSmall (higherSet A) := by
  refine ⟨Subtype A,fun x => higher x.val,Ty.ext ?_ ?_⟩
  · rintro _ ⟨_,a,rfl⟩; exact ⟨⟨_,a⟩,rfl⟩
  · rintro _ ⟨i,rfl⟩; exact ⟨_,i.property,rfl⟩

def boxUp (A : Subset.{u}) := (higher_small A).code

@[simp] theorem decode_up (A : Subset.{u}) : contents (boxUp A) = higherSet A := IsSmall.decode _
@[simp] theorem boxUp_eq : boxUp A = boxUp B ↔ A = B := by
  refine ⟨fun e => ?_,by rintro rfl; rfl⟩
  simpa only [Function.comp_apply,decode_up,lower_higher] using congrArg (lowerSet ∘ contents) e

theorem up_member : boxes (higherSet A) ⊑ C ↔ C (boxUp A) :=
  box_member (higher_small A).witness

theorem higher_code (h : IsSmall A) : higher h.code = boxUp A :=
  box_unique (higher_boxes h.witness) (higher_small _).witness

/-- The hierarchy is strict even allowing arbitrary encodings. -/
theorem strict (f : Obj.{u+1} → Obj.{u}) : ¬ Function.Injective f := by
  intro hi
  let d : Subset.{u} := fun x => ∃ A, x = f (boxUp A) ∧ ¬ A x
  have m : ¬ d (f (boxUp d)) := by
    intro k
    obtain ⟨a,e,t⟩ := k
    have he := boxUp_eq.mp (hi e)
    exact t ((congrFun he _).mp ⟨a,e,t⟩)
  exact m ⟨d,rfl,m⟩

end
end ProofSTT.Foundation.Universe
