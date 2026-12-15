import ProofSTT.Foundation.Universe.Runtime

/-!
The smallness bound is used only in the semantics. All subsets of a
small set are small, including subsets without definable membership.
Dependent closure does not require the index or the fibers to have a
canonical enumeration.
-/
namespace ProofSTT.Foundation.Universe
open Ty

universe u

noncomputable section

def unionAt (A : Subset.{u}) (B : Obj.{u} → Subset.{u}) : Subset.{u} :=
  fun z => ∃ x, A x ∧ B x z

def sums (A : Subset.{u}) (B : Obj.{u} → Subset.{u}) : Subset.{u} :=
  unionAt A fun x => product (one x) (B x)

def power (A : Subset.{u}) : Subset.{u} :=
  fun x => ∃ B, B ⊑ A ∧ boxes B x

variable {A C : Subset.{u}} {B : Obj.{u} → Subset.{u}} {x y : Obj.{u}}

@[simp] theorem sums_at : sums A B (node x y) ↔ A x ∧ B x y := by
  simp [sums,unionAt,one,and_comm]

theorem sums_iff {z} : sums A B z ↔ ∃ x y, z = node x y ∧ A x ∧ B x y := by
  refine ⟨?_,?_⟩
  · rintro ⟨x,h,_,y,rfl,rfl,k⟩; exact ⟨_,_,rfl,h,k⟩
  · rintro ⟨x,y,rfl,h,k⟩; exact sums_at.mpr ⟨h,k⟩

theorem power_iff : power A x ↔ codes x ∧ contents x ⊑ A := by
  refine ⟨?_,fun h => ⟨_,h.2,box_contents h.1⟩⟩
  rintro ⟨_,h,k⟩; exact ⟨⟨_,k⟩,by rwa [contents_eq k]⟩

namespace IsSmall

def Index (h : IsSmall A) := Classical.choose h
def enum (h : IsSmall A) : h.Index → Obj.{u} := Classical.choose (Classical.choose_spec h)

theorem presentation (h : IsSmall A) : A = image h.enum :=
  Classical.choose_spec (Classical.choose_spec h)

theorem member (h : IsSmall A) (i : h.Index) : A (h.enum i) := by
  exact (congrFun h.presentation _).mpr ⟨i,rfl⟩

theorem covers (h : IsSmall A) (a : A x) : ∃ i, x = h.enum i :=
  (congrFun h.presentation _).mp a

def code (h : IsSmall A) : Obj.{u} := group h.enum

theorem witness (h : IsSmall A) : boxes A h.code := ⟨_,_,h.presentation,rfl⟩
@[simp] theorem decode (h : IsSmall A) : contents h.code = A := contents_eq h.witness
@[simp] theorem eq (h : IsSmall A) (k : IsSmall C) : h.code = k.code ↔ A = C :=
  ⟨fun e => by rw [← h.decode,← k.decode,e],by rintro rfl; rfl⟩

theorem of_image {I : Type u} (f : I → Obj.{u}) : IsSmall (image f) := ⟨I,f,rfl⟩

theorem bot : IsSmall.{u} Ty.empty :=
  ⟨ULift.{u} Empty,fun i => i.down.elim,Ty.ext (fun _ h => h.elim)
    (by rintro _ ⟨i,_⟩; exact i.down.elim)⟩

theorem point (x : Obj.{u}) : IsSmall (one x) :=
  ⟨ULift.{u} Unit,fun _ => x,Ty.ext (fun _ h => ⟨⟨()⟩,h⟩) (by rintro _ ⟨_,rfl⟩; rfl)⟩

theorem sub (h : IsSmall A) (k : C ⊑ A) : IsSmall C := by
  refine ⟨{i : h.Index // C (h.enum i)},fun i => h.enum i.val,Ty.ext ?_ ?_⟩
  · intro x a
    obtain ⟨i,rfl⟩ := h.covers (k x a)
    exact ⟨⟨i,a⟩,rfl⟩
  · rintro _ ⟨i,rfl⟩; exact i.property

theorem join (h : IsSmall A) (k : IsSmall C) : IsSmall (A ⋓ C) := by
  refine ⟨h.Index ⊕ k.Index,Sum.elim h.enum k.enum,Ty.ext ?_ ?_⟩
  · rintro x (a|a)
    · obtain ⟨i,rfl⟩ := h.covers a; exact ⟨.inl i,rfl⟩
    · obtain ⟨i,rfl⟩ := k.covers a; exact ⟨.inr i,rfl⟩
  · rintro _ ⟨i,rfl⟩
    cases i with
    | inl i => exact .inl (h.member _)
    | inr i => exact .inr (k.member _)

theorem union (h : IsSmall A) (k : ∀ x, A x → IsSmall (B x)) : IsSmall (unionAt A B) := by
  let t (i : h.Index) := k (h.enum i) (h.member i)
  refine ⟨(i : h.Index) × (t i).Index,fun p => (t p.fst).enum p.snd,Ty.ext ?_ ?_⟩
  · rintro y ⟨x,a,b⟩
    obtain ⟨i,rfl⟩ := h.covers a
    obtain ⟨j,rfl⟩ := (t i).covers b
    exact ⟨⟨i,j⟩,rfl⟩
  · rintro _ ⟨⟨i,j⟩,rfl⟩; exact ⟨_,h.member i,(t i).member j⟩

theorem prod (h : IsSmall A) (k : IsSmall C) : IsSmall (product A C) := by
  refine ⟨h.Index × k.Index,fun p => node (h.enum p.1) (k.enum p.2),Ty.ext ?_ ?_⟩
  · rintro _ ⟨x,y,rfl,a,b⟩
    obtain ⟨i,rfl⟩ := h.covers a
    obtain ⟨j,rfl⟩ := k.covers b
    exact ⟨⟨i,j⟩,rfl⟩
  · rintro _ ⟨⟨i,j⟩,rfl⟩; exact at_node.mpr ⟨h.member i,k.member j⟩

theorem sigma (h : IsSmall A) (k : ∀ x, A x → IsSmall (B x)) : IsSmall (sums A B) :=
  h.union fun x a => (point x).prod (k x a)

theorem pow (h : IsSmall A) : IsSmall (power A) := by
  let f (p : h.Index → Prop) (i : Subtype p) := h.enum i.val
  refine ⟨h.Index → Prop,fun p => group (f p),Ty.ext ?_ ?_⟩
  · rintro x ⟨B,hb,k⟩
    let p (i : h.Index) := B (h.enum i)
    refine ⟨p,box_unique k ⟨_,_,Ty.ext ?_ ?_,rfl⟩⟩
    · intro y b
      obtain ⟨i,rfl⟩ := h.covers (hb _ b); exact ⟨⟨i,b⟩,rfl⟩
    · rintro _ ⟨i,rfl⟩; exact i.property
  · rintro _ ⟨p,rfl⟩; refine ⟨_,?_,isGroup (f p)⟩
    rintro _ ⟨i,rfl⟩; exact h.member i.val

theorem box (A : Subset.{u}) : IsSmall (boxes A) := by
  by_cases h : IsSmall A
  · rw [boxed h.witness]; exact point _
  · rw [unboxed h]; exact bot

theorem runtimeSet (A : VTy) : IsSmall.{u} (spread A) := by
  refine ⟨ULift.{u} (Subtype A),fun x => runtime x.down.val,Ty.ext ?_ ?_⟩
  · rintro _ ⟨x,h,rfl⟩; exact ⟨⟨⟨x,h⟩⟩,rfl⟩
  · rintro _ ⟨i,rfl⟩; exact ⟨_,i.down.property,rfl⟩

theorem arr (A B : Subset.{u}) : IsSmall (arrow A B) := runtimeSet _

end IsSmall
end
end ProofSTT.Foundation.Universe
