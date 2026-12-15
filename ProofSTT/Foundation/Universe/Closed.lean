import ProofSTT.Foundation.Universe.Lift

/-!
Semantic closure conditions for a Tarski universe. A collection U of
codes can itself be too large to have a code at the same level. Each
individual member represents a small type. The union condition ranges
over *all* families with the indicated domain and fibers.
-/
namespace ProofSTT.Foundation.Universe

open Ty
universe u

def InU (U A : Subset.{u}) : Prop := ∃ x, boxes A x ∧ U x

structure Closed (U : Subset.{u}) : Prop where
  names : U ⊑ codes
  base : InU U (spread any)
  down : ∀ {A B}, InU U A → B ⊑ A → InU U B
  prod : ∀ {A B}, InU U A → InU U B → InU U (product A B)
  pow : ∀ {A}, InU U A → InU U (power A)
  union : ∀ {A} {B : Obj.{u} → Subset.{u}},
    InU U A → (∀ x, A x → InU U (B x)) → InU U (unionAt A B)

variable {U V A C : Subset.{u}} {B : Obj.{u} → Subset.{u}} {x : Obj.{u}}

theorem InU.small (p : InU U A) : IsSmall A := by
  obtain ⟨_,h,_⟩ := p; exact box_small h

theorem InU.named (p : InU U A) (q : boxes A x) : U x := by
  obtain ⟨_,h,m⟩ := p; exact (box_unique h q) ▸ m

theorem InU.mono (p : InU U A) (e : U ⊑ V) : InU V A := by
  obtain ⟨_,h,m⟩ := p; exact ⟨_,h,e _ m⟩

theorem InU.code (p : InU U A) : U p.small.code := p.named p.small.witness

theorem inU_codes : InU codes A ↔ IsSmall A :=
  ⟨InU.small,fun h => ⟨_,h.witness,_,h.witness⟩⟩

theorem codes_closed : Closed.{u} codes where
  names := Ty.refl _
  base := inU_codes.mpr (IsSmall.runtimeSet _)
  down p q := inU_codes.mpr (p.small.sub q)
  prod p q := inU_codes.mpr (p.small.prod q.small)
  pow p := inU_codes.mpr p.small.pow
  union p q := inU_codes.mpr (p.small.union (fun x h => (q x h).small))

namespace Closed
variable (c : Closed U)
include c

theorem member (k : U x) : InU U (contents x) := ⟨x,box_contents (c.names _ k),k⟩

theorem point (h : InU U A) (a : A x) : InU U (one x) :=
  c.down h (by rintro _ rfl; exact a)

theorem code (h : InU U A) : InU U (boxes A) :=
  c.down (c.pow h) (fun _ k => ⟨_,Ty.refl A,k⟩)

theorem runtime (a : VTy) : InU U (spread a) :=
  c.down c.base (by rintro _ ⟨x,_,rfl⟩; exact ⟨x,trivial,rfl⟩)

theorem bot : InU U Ty.empty := c.down c.base (fun _ k => k.elim)

theorem join (h : InU U A) (k : InU U C) : InU U (A ⋓ C) := by
  classical
  let z := Universe.runtime.{u} .nil
  let d := Universe.runtime.{u} (.atom "other")
  let B (x) := if x = z then A else C
  have t : InU U (unionAt (spread any) B) := by
    apply c.union c.base
    intro x _
    unfold B; split <;> assumption
  apply c.down t
  rintro x (a|a)
  · exact ⟨z,⟨_,trivial,rfl⟩,by simpa [B]⟩
  · have ne : d ≠ z := by simp [z,d]
    exact ⟨d,⟨_,trivial,rfl⟩,by simpa [B,ne]⟩

theorem sigma (h : InU U A) (k : ∀ x, A x → InU U (B x)) : InU U (sums A B) :=
  c.union h fun x a => c.prod (c.point h a) (k x a)

theorem pi (h : InU U A) (k : ∀ x, A x → InU U (B x)) : InU U (maps A B) :=
  c.down (c.pow (c.sigma h k)) (fun _ p => p.1)

theorem arr (a b : Subset.{u}) : InU U (arrow a b) := c.runtime _

theorem lower (h : InU U A) : power A ⊑ U := by
  rintro _ ⟨_,e,q⟩; exact (c.down h e).named q

end Closed

theorem higher_inU (h : InU U A) : InU (higherSet U) (higherSet A) := by
  obtain ⟨_,q,e⟩ := h; exact ⟨_,higher_boxes q,at_higher.mpr e⟩

theorem higher_inU_iff {C : Subset.{u+1}} :
    InU (higherSet U) C ↔ ∃ A, InU U A ∧ C = higherSet A := by
  constructor
  · rintro ⟨_,p,x,e,rfl⟩
    have d := contents_eq p
    rw [higher_contents] at d
    have m : codes x := by
      induction x using structural with
      | l a h => rw [higher_atom] at p; exact (box_atom p).elim
      | p a b => rw [higher_node] at p; exact (box_node p).elim
      | g I f => exact ⟨_,isGroup _⟩
    exact ⟨_,⟨x,box_contents m,e⟩,d.symm⟩
  · rintro ⟨A,h,rfl⟩; exact higher_inU h

theorem higher_spread (A : VTy) : higherSet.{u} (spread A) = spread A := by
  apply Ty.ext
  · rintro _ ⟨_,⟨_,a,rfl⟩,rfl⟩; rw [higher_runtime]; exact ⟨_,a,rfl⟩
  · rintro _ ⟨v,a,rfl⟩; exact ⟨_,⟨_,a,rfl⟩,(higher_runtime v).symm⟩

theorem Closed.higher (c : Closed U) : Closed (higherSet U) where
  names := Ty.trans (higher_mono c.names) higher_codes
  base := by rw [← higher_spread]; exact higher_inU c.base
  down h e := by
    obtain ⟨_,m,rfl⟩ := higher_inU_iff.mp h
    exact higher_inU_iff.mpr ⟨_,c.down m (lower_sub e),(higher_lower e).symm⟩
  prod h k := by
    obtain ⟨_,p,rfl⟩ := higher_inU_iff.mp h
    obtain ⟨_,q,rfl⟩ := higher_inU_iff.mp k
    rw [← higher_product]; exact higher_inU (c.prod p q)
  pow h := by
    obtain ⟨_,p,rfl⟩ := higher_inU_iff.mp h
    rw [← higher_power p.small]; exact higher_inU (c.pow p)
  union {A B} h k := by
    obtain ⟨D,p,rfl⟩ := higher_inU_iff.mp h
    let E (x) := lowerSet (B (Universe.higher x))
    have f (x) (a : D x) :
        InU U (E x) ∧ B (Universe.higher x) = higherSet (E x) := by
      obtain ⟨C,m,r⟩ := higher_inU_iff.mp (k _ (at_higher.mpr a))
      unfold E; rw [r,lower_higher]; exact ⟨m,rfl⟩
    refine higher_inU_iff.mpr ⟨_,c.union (B := E) p (fun x a => (f x a).1),Ty.ext ?_ ?_⟩
    · rintro z ⟨_,⟨x,a,rfl⟩,b⟩
      rw [(f _ a).2] at b
      obtain ⟨y,d,rfl⟩ := b
      exact ⟨_,⟨x,a,d⟩,rfl⟩
    · rintro _ ⟨_,⟨x,a,b⟩,rfl⟩; exact ⟨_,at_higher.mpr a,b⟩

end ProofSTT.Foundation.Universe
