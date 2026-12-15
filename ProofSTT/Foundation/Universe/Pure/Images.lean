import ProofSTT.Foundation.Universe.Pure.Encoding

/-! The representation is injective on the whole ambient domain.
The part of its image used by a formula is indexed by the stratum. -/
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

theorem apart (t : ¬ low x) : codes x ∨ ∃ a b, x = node a b := by
  induction x using structural with
  | l v p => exact (t ⟨_,atom_runtime v p⟩).elim
  | p a b => exact .inr ⟨a,b,rfl⟩
  | g I f => exact .inl ⟨_,isGroup _⟩

theorem leaf_not_tag {a b} (h : leaf x) : x ≠ tag a b := by
  rintro rfl; exact h (at_node.mpr ⟨trivial,trivial⟩)

include c

theorem enc_codes (p : codes x) (q : ¬ low y) (e : enc c x = enc c y) : x = y := by
  rw [enc_code c p] at e
  rcases apart q with t|⟨a,b,rfl⟩
  · rw [enc_code c t] at e; exact letter_inj c p t e
  · rw [enc_high c q] at e; exact (leaf_not_tag (letter_free c p).1 e).elim

theorem enc_inj : Function.Injective (enc c) := by
  intro x y
  induction x using structural generalizing y with
  | l v h =>
    intro e
    rw [atom_runtime,enc_runtime] at e
    rw [atom_runtime]; exact ((at_serial c).mp e.symm).symm
  | g I f =>
    intro e
    have k : ¬ low y := by
      rintro ⟨v,rfl⟩; rw [enc_runtime] at e; exact group_runtime ((at_serial c).mp e)
    exact enc_codes c ⟨_,isGroup _⟩ k e
  | p a b l r =>
    intro e
    by_cases h : low (node a b)
    · obtain ⟨v,k⟩ := h; rw [k,enc_runtime] at e; rw [k]; exact ((at_serial c).mp e.symm).symm
    have k : ¬ low y := by
      rintro ⟨v,rfl⟩; rw [enc_runtime] at e; exact h ⟨v,(at_serial c).mp e⟩
    rcases apart k with p|⟨d,f,rfl⟩
    · exact (enc_codes c p h e.symm).symm
    rw [enc_high c h,enc_high c k] at e
    obtain ⟨u,v⟩ := node_eq.mp (node_eq.mp e).2
    exact node_eq.mpr ⟨l u,r v⟩

theorem at_img : img (enc c) A (enc c x) ↔ A x :=
  ⟨by rintro ⟨_,h,e⟩; rwa [enc_inj c e],fun h => ⟨_,h,rfl⟩⟩

theorem img_one (x) : img (enc c) (one x) = one (enc c x) := by
  funext y; simp [img,one]

theorem img_sub : img (enc c) A ⊑ img (enc c) B ↔ A ⊑ B := by
  refine ⟨fun h x m => (at_img c).mp (h _ ((at_img c).mpr m)),?_⟩
  rintro h _ ⟨x,m,e⟩; exact ⟨x,h _ m,e⟩

theorem img_bound (h : A ⊑ domain U) : img (enc c) A ⊑ domain U := by
  rintro _ ⟨x,m,rfl⟩; exact enc_domain c (h _ m)

def represented (c : Hereditary U) := img (enc c) (domain U)

theorem at_code : represented c (enc c x) ↔ domain U x := at_img c

theorem img_eq (h : A ⊑ represented c) (k : ∀ x, A (enc c x) ↔ B x) :
    A = img (enc c) B := by
  apply Ty.ext
  · intro y p; obtain ⟨x,_,rfl⟩ := h _ p; exact ⟨x,(k x).mp p,rfl⟩
  · rintro _ ⟨x,m,rfl⟩; exact (k x).mpr m

theorem serial_iff : img serial any (enc c x) ↔ low x :=
  ⟨by rintro ⟨v,_,h⟩; exact ⟨v,(at_serial c).mp h⟩,by
    rintro ⟨v,rfl⟩; exact ⟨v,trivial,enc_runtime c _⟩⟩

theorem spread_image (A : VTy) : img serial A = img (enc c) (spread A) := by
  apply Ty.ext
  · rintro _ ⟨v,h,rfl⟩; exact ⟨_,⟨v,h,rfl⟩,(enc_runtime c v).symm⟩
  · rintro _ ⟨_,⟨v,h,rfl⟩,rfl⟩; exact ⟨v,h,enc_runtime c v⟩

theorem view_image (A : Subset.{u}) : (fun x => img (enc c) A (serial x)) = slice A := by
  funext x; rw [← enc_runtime c]; exact propext (at_img c)

end ProofSTT.Foundation.Universe.Pure
