import ProofSTT.Foundation.Universe.Strata.Polymorphism
import ProofSTT.Foundation.Universe.Reduction.Eliminate

/-!
A change of names inside a hereditary universe extends to a presentation
of the entire ambient domain. Keep the old contents outside U.
-/
namespace ProofSTT.Foundation.Universe.Relative
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Strata
open Reduction (Relation pull direct Frame Symmetry label)
universe u

variable {ρ : Env.{u}} {a b d p j : Term}

variable {A B D U V : Subset.{u}} {x y : Obj.{u}}
variable (c : Hereditary U)

def tag (U : Subset.{u}) (R : Relation.{u}) (A : Subset.{u}) : Subset.{u} :=
  fun x => U x ∧ R x = A

def growth (U : Subset.{u}) (R : Relation.{u}) (X : Subset.{u}) :=
  spread any ⋓ (product X X ⋓ fun x => U x ∧ R x ⊑ X)

structure Local (U : Subset.{u}) (R : Relation.{u}) : Prop where
  bound : ∀ x, U x → InU U (R x)
  full : ∀ A, InU U A → ∃ x, tag U R A = one x
  generated : ∀ X, X ⊑ domain U → growth U R X ⊑ X → domain U ⊑ X

open Classical in
noncomputable def enlarge (U : Subset.{u}) (R : Relation.{u}) : Relation.{u} :=
  fun x => if U x then R x else contents x

include c in
theorem standard_tag : tag U contents A = U ⋒ boxes A := by
  apply Ty.ext
  · rintro x ⟨p,rfl⟩; exact ⟨p,box_contents (c.names _ p)⟩
  · exact fun _ h => ⟨h.1,contents_eq h.2⟩

include c

theorem canonical : Local U contents where
  bound _ h := c.member h
  full A p := by
    obtain ⟨x,h,t⟩ := p
    rw [standard_tag c,mask ((box_member h).mpr t)]
    exact ⟨x,boxed h⟩
  generated X _ k x m := by
    induction x using structural with
    | l v h => exact k _ (.inl ⟨_,trivial,atom_runtime v h⟩)
    | p x y l r => exact k _ (.inr (.inl (at_node.mpr ⟨l (c.unpack m).1,r (c.unpack m).2⟩)))
    | g I f ih =>
      apply k; right; right
      refine ⟨c.recognize m ⟨_,isGroup _⟩,?_⟩
      intro a t
      have q := c.descend m a t
      rw [contents_group] at t
      obtain ⟨i,rfl⟩ := t
      exact ih i q

variable {R : Relation.{u}} (w : Local U R)
include w

omit w in
theorem label_inside (m : InU U A) :
    label (enlarge U R) A = tag U R A := by
  funext x; apply propext; unfold label tag enlarge
  split
  · rename_i h; exact and_congr_left fun _ => iff_of_true (c.names _ h) h
  · rename_i h
    exact iff_of_false (fun p => h (m.named (p.2 ▸ box_contents p.1))) (fun p => h p.1)

theorem label_outside (m : ¬ InU U A) :
    label (enlarge U R) A = boxes A := by
  rw [← Reduction.standard_label]
  funext x; apply propext; unfold label enlarge
  split
  · rename_i h
    exact iff_of_false (fun p => m (p.2 ▸ w.bound _ h)) (fun p => m (p.2 ▸ c.member h))
  · rfl

theorem ambient : Frame (enlarge U R) where
  bound x k := by
    unfold enlarge; split
    · exact (w.bound _ ‹U x›).small
    · exact box_small (box_contents k)
  full A p := by
    by_cases h : InU U A
    · rw [label_inside c h]; exact w.full _ h
    · rw [label_outside c w h]; exact ⟨_,boxed p.witness⟩
  generated X k := by
    have d : domain U ⊑ X := by
      have l : growth U R (domain U ⋒ X) ⊑ domain U ⋒ X := by
        rintro z (h|t|⟨t,p⟩)
        · exact ⟨inhabit c.toClosed c.base _ h,k _ (.inl h)⟩
        · obtain ⟨x,y,rfl,⟨a,b⟩,u,v⟩ := t
          exact ⟨paired c.toClosed a u,k _ (.inr (.inl (at_node.mpr ⟨b,v⟩)))⟩
        · exact ⟨code c.toClosed t,k _ (.inr (.inr ⟨c.names _ t,by
            rw [enlarge,ite_eq_left t]; exact fun _ m => (p _ m).2⟩))⟩
      exact fun _ h => (w.generated _ (fun _ m => m.1) l _ h).2
    intro x _
    clear ‹any x›
    induction x using structural with
    | l v h => exact k _ (.inl ⟨_,trivial,atom_runtime v h⟩)
    | p a b l r => exact k _ (.inr (.inl (at_node.mpr ⟨l,r⟩)))
    | g I f ih =>
      by_cases h : U (group f)
      · exact d _ (code c.toClosed h)
      apply k; right; right
      refine ⟨⟨_,isGroup _⟩,?_⟩
      rw [enlarge,ite_eq_right h,contents_group]
      rintro _ ⟨i,rfl⟩; exact ih i

theorem recognized (m : label (enlarge U R) A x) :
    domain U x ↔ InU U A := by
  by_cases t : InU U A
  · rw [label_inside c t] at m
    exact iff_of_true (code c.toClosed m.1) t
  · rw [label_outside c w t] at m; exact c.at_code m

end ProofSTT.Foundation.Universe.Relative
