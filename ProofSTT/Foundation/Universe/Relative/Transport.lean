import ProofSTT.Foundation.Universe.Relative.Syntax

/-! Transport under a local renaming. Arrows retain their ordinary
runtime meaning and type quantification still ranges over every subset. -/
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
open Reduction (adjust convert Endo)
variable {f : Endo.{u}} (s : Symmetry f) (m : ∀ x, domain U (f x) ↔ domain U x)

def Compatible (U : Subset.{u}) (p : Endo.{u}) (ρ : Env.{u}) (d : Term) :=
  ∀ A, pull p (tag U (fiber (within (domain U) ρ d)) A) =
    domain U ⋒ boxes (pull p A)

include m in
theorem pull_domain : pull f (domain U) = domain U := funext fun _ => propext (m _)

include c s m

theorem transport (t : Term) (k : Compatible U f ρ d) :
    pull f (within (domain U) ρ (convert d t)) =
      within (domain U) (adjust f ρ) t := by
  have shift {ρ d} (h : Compatible U f ρ d) (X) :
      Compatible U f (push X ρ) d.up := by
    unfold Compatible; rw [local_up]; exact h
  have w := pull_domain m
  induction t generalizing d ρ with
  | bot => rfl
  | lit v => exact s.pull_runtime v
  | var i =>
    change pull f (domain U) ⋒ pull f (ρ i) = domain U ⋒ pull f (ρ i)
    rw [w]
  | neg a ih =>
    rw [convert,within,within,← ih k]
    exact congrArg (fun D => D ⋒ ∼ₜ pull f (within (domain U) ρ (convert d a))) w
  | join a b l r | meet a b l r | arr a b l r | prod a b l r =>
    rw [convert,within,within,← l k,← r k]
    first | rfl | exact s.pull_arrow _ _ | exact s.pull_prod _ _
  | all b ih =>
    have h (A) := ih (shift k A)
    funext x; apply propext
    constructor
    · intro u A z
      have e : direct f A ⊑ domain U := by
        rintro _ ⟨y,p,rfl⟩; exact (m y).mpr (z y p)
      have t := (congrFun (h (direct f A)) x).mp (u (direct f A) e)
      rwa [Reduction.adjust_push,s.pull_onto] at t
    · intro u A e
      apply (congrFun (h A) x).mpr
      rw [Reduction.adjust_push]; exact u _ fun y p => (m y).mp (e _ p)
  | iUnion a b l r =>
    have h (x) := r (shift k (one (f x)))
    funext z; apply propext
    constructor
    · rintro ⟨x,p,q⟩
      obtain ⟨x,rfl⟩ := s.onto x
      refine ⟨x,(congrFun (l k) x).mp p,?_⟩
      have t := (congrFun (h x) z).mp q
      rwa [s.adjust_single] at t
    · rintro ⟨x,p,q⟩
      refine ⟨f x,(congrFun (l k) x).mpr p,(congrFun (h x) z).mpr ?_⟩
      rwa [s.adjust_single]
  | box a ih => rw [convert,local_rebox c,k _,ih k,within]

theorem body_adjust {E} (t : Term) (k : Compatible U f (push E ρ) (.var 0)) :
    pull f (within (domain U) (push E ρ) (Reduction.body t)) =
      within (domain U) (adjust f ρ) t := by
  rw [Reduction.body,transport c s m _ k,Reduction.adjust_push,local_up]

end ProofSTT.Foundation.Universe.Relative
