import ProofSTT.Foundation.Universe.Pure.Carrier

/-! The box-free compiler of the first limit needs no changes to
run in a larger model or any of its hereditary submodels. -/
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
open Omega.Pure (numeral translate space)
open Omega.Reduction (plain)
open Omega (forSets)

noncomputable def inputs (c : Hereditary U) (ρ : Env.{u}) : Env.{u} :=
  fun i => img (enc c) (domain U ⋒ ρ i)

noncomputable def decode (c : Hereditary U) (A : Subset.{u}) : Subset.{u} :=
  fun x => domain U x ∧ A (enc c x)

theorem numeral_eq (n) : within D ρ (numeral n) = one (num n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [numeral,within,ih]; exact product_one _ _

include c

theorem inputs_push (t : A ⊑ domain U) :
    inputs c (push A ρ) = push (img (enc c) A) (inputs c ρ) := by
  funext i; cases i with
  | zero => simp only [inputs,push,mask t]
  | succ => rfl

theorem inputs_point (t : domain U x) :
    inputs c (push (one x) ρ) = push (one (enc c x)) (inputs c ρ) := by
  rw [inputs_push c ((one_le ..).mpr t),img_one]

theorem restore : img (enc c) (decode c A) = represented c ⋒ A :=
  (img_eq c (fun _ m => m.1) (fun _ => and_congr (at_code c) Iff.rfl)).symm

theorem bound_img (a) : img (enc c) (within (domain U) ρ a) ⊑ represented c :=
  (img_sub c).mpr (bound c.toClosed ρ a)

theorem over_images (ρ : Env.{u}) (b z) :
    within (domain U) ρ (forSets space b) z ↔
      ∀ X, X ⊑ domain U → within (domain U) (push (img (enc c) X) ρ) b z := by
  simp only [forSets,within,local_guard c,local_inc c,local_up,carrier c,push]
  constructor
  · intro h X t
    have e := img_bound c t
    have k := (h _ e).2
    rw [mask e] at k
    exact k ((img_sub c).mpr t)
  · intro h X t
    refine ⟨bound c.toClosed _ b _ (h Ty.empty (fun _ k => k.elim)),?_⟩
    rw [mask t]; intro m
    have e := h (decode c X) (fun _ k => k.1)
    rwa [restore,mask m] at e

theorem translate_eval (ρ : Env.{u}) {t : Term} (p : plain t) :
    within (domain U) (inputs c ρ) (translate t) = img (enc c) (within (domain U) ρ t) := by
  induction t generalizing ρ <;> simp only [plain,Bool.and_eq_true] at p
  case box => contradiction
  case bot => exact img_eq c (fun _ m => False.elim m) (fun _ => Iff.rfl)
  case var => exact mask (img_bound c (fun _ m => m.1))
  case lit => rw [translate,numeral_eq,within,img_one,enc_runtime]; rfl
  case join l r =>
    rw [translate,within,l _ p.1,r _ p.2,within]
    exact img_eq c (fun _ m => m.elim (bound_img c _ _) (bound_img c _ _))
      (by simp [Ty.join,at_img c])
  case meet l r =>
    rw [translate,within,l _ p.1,r _ p.2,within]
    exact img_eq c (fun _ m => bound_img c _ _ m.1) (by simp [Ty.meet,at_img c])
  case neg k =>
    rw [translate,diff,within,within,carrier c,k _ p,within]
    apply img_eq c (fun _ m => m.1)
    intro x; simp only [Ty.meet,Ty.neg,at_code c,at_img c]
    exact and_congr_right (fun h => and_iff_right (enc_domain c h))
  case arr l r => exact call_image c (l _ p.1) (r _ p.2)
  case prod l r => exact combine_image c (l _ p.1) (r _ p.2)
  case iUnion a b l r =>
    funext z; apply propext
    rw [translate,within,l _ p.1]
    have at_x (x) (m : within (domain U) ρ a x) :
        within (domain U) (push (one (enc c x)) (inputs c ρ)) (translate b) =
        img (enc c) (within (domain U) (push (one x) ρ) b) := by
      rw [← r _ p.2,inputs_point c (bound c.toClosed _ _ x m)]
    constructor
    · rintro ⟨_,⟨x,u,rfl⟩,m⟩
      rw [at_x x u] at m
      obtain ⟨v,k,rfl⟩ := m
      exact ⟨v,⟨x,u,k⟩,rfl⟩
    · rintro ⟨v,⟨x,u,k⟩,rfl⟩
      exact ⟨_,⟨x,u,rfl⟩,by rw [at_x x u]; exact ⟨v,k,rfl⟩⟩
  case all b k =>
    have at_x (X : Subset.{u}) (m : X ⊑ domain U) :
        within (domain U) (push (img (enc c) X) (inputs c ρ)) (translate b) =
        img (enc c) (within (domain U) (push X ρ) b) := by rw [← k _ p,inputs_push c m]
    rw [translate]
    apply img_eq c
    · intro z m
      have e : Ty.empty ⊑ domain U := fun _ h => h.elim
      have u := (over_images c ..).mp m _ e
      rw [at_x _ e] at u; exact bound_img c _ _ u
    · intro z; rw [over_images c,within]
      apply forall_congr'; intro X
      apply forall_congr'; intro m
      rw [at_x X m,at_img c]

end ProofSTT.Foundation.Universe.Pure
