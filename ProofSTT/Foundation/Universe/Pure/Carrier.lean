import ProofSTT.Foundation.Universe.Pure.Images

/-! Interpretation of the existing carrier, ordinary arrow and product
formulas. Mixed nodes are tagged. Pure runtime pairs use machine codes. -/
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
open Omega.Pure (mixed structureStep space values calls pairs)

theorem slice_prod (A B : Subset.{u}) : slice (product A B) = Foundation.pair (slice A) (slice B) := by
  funext v
  cases v with
  | cons a b => exact propext at_node
  | _ => exact propext ⟨by rintro ⟨_,_,e,_⟩; exact atom_node e,fun p => p.elim⟩

include c

theorem call_image (h : within (domain U) ρ a = img (enc c) A)
    (k : within (domain U) ρ b = img (enc c) B) :
    within (domain U) ρ (calls a b) = img (enc c) (arrow A B) := by
  rw [calls,eval_binary c]
  change img serial (ordinary (fun x => within _ ρ a (serial x)) (fun x => within _ ρ b (serial x))) = _
  rw [h,k,view_image,view_image,spread_image c]; rfl

theorem pair_image (h : within (domain U) ρ a = img (enc c) A)
    (k : within (domain U) ρ b = img (enc c) B) :
    within (domain U) ρ (pairs a b) = img (enc c) (spread (slice (product A B))) := by
  rw [pairs,eval_binary c]
  change img serial (Foundation.pair (fun x => within _ ρ a (serial x))
    (fun x => within _ ρ b (serial x))) = _
  rw [h,k,view_image,view_image,spread_image c,slice_prod]

theorem mixed_at (z : Obj.{u}) :
    within (domain U) ρ (mixed a b) z ↔
      ∃ x y, within (domain U) ρ a x ∧ within (domain U) ρ b y ∧
        ¬(img serial any x ∧ img serial any y) ∧ z = tag x y := by
  simp only [mixed,diff,within,truth,product_one,eval_values c]
  constructor
  · rintro ⟨_,_,rfl,rfl,⟨x,y,rfl,p,q⟩,_,m⟩
    exact ⟨x,y,p,q,fun h => m (at_node.mpr h),rfl⟩
  · rintro ⟨x,y,p,q,m,rfl⟩
    exact at_node.mpr ⟨rfl,at_node.mpr ⟨p,q⟩,paired c.toClosed
      (bound c.toClosed _ _ _ p) (bound c.toClosed _ _ _ q),fun h => m (at_node.mp h)⟩

theorem eval_structure (t : A ⊑ domain U) (z : Obj.{u}) :
    within (domain U) (push A ρ) structureStep z ↔
    img serial any z ∨ spare U z ∨
      ∃ x y, A x ∧ A y ∧ ¬(img serial any x ∧ img serial any y) ∧ z = tag x y := by
  rw [structureStep,within,within,eval_values c,diff,within,local_atoms c,within,
    Ty.join,Ty.join,mixed_at c,within,push,mask t]
  apply or_congr Iff.rfl
  apply or_congr_left
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩

theorem carrier : within (domain U) ρ space = represented c := by
  have t := img_bound c (Ty.refl _)
  apply Ty.ext
  · intro z k
    apply (local_mu c).mp k _ t
    intro w h
    rcases (eval_structure c t _).mp h with
      ⟨v,_,rfl⟩|u|⟨_,_,⟨x,a,rfl⟩,⟨y,b,rfl⟩,m,rfl⟩
    · exact ⟨_,all_runtime c.toClosed _,(enc_runtime c v).symm⟩
    · obtain ⟨x,k,e⟩ := letter_onto c u
      exact ⟨_,Strata.code c.toClosed k,by rw [enc_code c (c.names _ k)]; exact e⟩
    · rw [serial_iff c,serial_iff c,← node_low] at m
      exact ⟨_,paired c.toClosed a b,(enc_high c m).symm⟩
  · rintro _ ⟨x,u,rfl⟩
    rw [space,local_mu c]
    intro X e f
    induction x using structural with
    | l v k =>
      rw [atom_runtime,enc_runtime]; exact f _ ((eval_structure c e _).mpr (.inl ⟨_,trivial,rfl⟩))
    | g I g =>
      have p : codes (group g) := ⟨_,isGroup _⟩
      apply f; rw [eval_structure c e,enc_code c p]
      exact .inr (.inl ⟨(letter_in c p).mpr (c.recognize u p),letter_free c p⟩)
    | p x y l r =>
      apply f; rw [eval_structure c e]
      by_cases m : low (node x y)
      · exact .inl ((serial_iff c).mpr m)
      · exact .inr (.inr ⟨_,_,l (c.unpack u).1,r (c.unpack u).2,
          by rwa [serial_iff c,serial_iff c,← node_low],enc_high c m⟩)

theorem combine_image (h : within (domain U) ρ a = img (enc c) A)
    (k : within (domain U) ρ b = img (enc c) B) :
    within (domain U) ρ (Omega.Pure.combine a b) = img (enc c) (product A B) := by
  funext z; apply propext
  rw [Omega.Pure.combine,within,pair_image c h k,Ty.join,mixed_at c,h,k]
  constructor
  · rintro (⟨_,⟨v,u,rfl⟩,rfl⟩|⟨_,_,⟨x,l,rfl⟩,⟨y,r,rfl⟩,d,rfl⟩)
    · exact ⟨_,u,rfl⟩
    · rw [serial_iff c,serial_iff c,← node_low] at d
      exact ⟨node x y,at_node.mpr ⟨l,r⟩,(enc_high c d).symm⟩
  · rintro ⟨_,⟨x,y,rfl,p,q⟩,rfl⟩
    by_cases m : low (node x y)
    · obtain ⟨v,e⟩ := m
      exact .inl ⟨_,⟨v,by rw [slice,← e]; exact at_node.mpr ⟨p,q⟩,e⟩,rfl⟩
    · exact .inr ⟨_,_,⟨_,p,rfl⟩,⟨_,q,rfl⟩,
        by rwa [serial_iff c,serial_iff c,← node_low],enc_high c m⟩

end ProofSTT.Foundation.Universe.Pure
