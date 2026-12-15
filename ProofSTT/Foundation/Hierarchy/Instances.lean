import ProofSTT.Foundation.Hierarchy.Polymorphism
import ProofSTT.Foundation.Hierarchy.Families

/-!
Extensional uniqueness for singleton-valued Π types, with a two-stage
application computation for the polymorphic identity. A portable proof
also exhibits a type family which assigns the entire powerset to an
arbitrary boxed set. The powersets may be uncountable.
-/
namespace ProofSTT.Foundation.Hierarchy
open Term Ty

namespace Mixed

variable {i j k} (u : Promotion i k) (v : Promotion j k) (ρ : Assignment) (a b t : Term)

/-- Equality of denotations, including when there are no inputs. -/
theorem specified (h : ∀ x, eval ρ i a x → ∃ y,
    family ρ i j b x = one y ∧ family ρ i j t x = one y) :
    eval ρ (k+1) (pi u v a b) = eval ρ (k+1) (lam u v a t) := by
  apply Ty.ext
  · intro z m
    obtain ⟨F,rfl⟩ := (full ..).mp m
    have e (x : {x // eval ρ i a x}) : family ρ i j t x.val = one (F x).val := by
      obtain ⟨y,d,s⟩ := h x.val x.property
      have n : (F x).val = y := (congrFun d (F x).val).mp (F x).property
      exact s.trans (congrArg one (Eq.symm n))
    rw [lam,eval_box,graph_eq u v ρ a b t F e]
    rfl
  · apply Mixed.intro u v ρ a b t
    intro x m
    obtain ⟨y,d,s⟩ := h x m
    exact ⟨y,s,by rw [d]; rfl⟩

end Mixed

namespace Polymorphism

variable (ρ : Assignment) (i : Nat)

theorem identity_unique :
    eval ρ (i+1) (restricted i) = eval ρ (i+1) (identity i) := by
  apply Mixed.specified .id .id ρ (decodeSet i (.var 0)) (.var 0) (.var 0)
  intro x _
  exact ⟨x,by simp [Mixed.family],by simp [Mixed.family]⟩

theorem unique : eval ρ (i+2) (specification i) = eval ρ (i+2) (polymorphic i) := by
  apply Mixed.specified .id .id ρ (universeOf i) (restricted i) (identity i)
  intro x _
  exact ⟨_,identity_unique _ _,rfl⟩

def instantiate (i : Nat) (f a : Term) := applyTo (i+1) f (.box a)

theorem specialize (a : Term) :
    eval ρ (i+1) (instantiate i (polymorphic i) a) =
      eval (add (one (Hierarchy.box (eval ρ i a))) ρ) (i+1) (identity i) :=
  Mixed.compute .id .id ρ (universeOf i) (identity i)
    ((eval_universe ..).mpr ⟨_,rfl⟩) (eval_box ρ i a)

theorem compute (a x : Term) {X : Domain i}
    (m : eval ρ i a X) (s : eval ρ i x = one X) :
    eval ρ i (applyTo i (instantiate i (polymorphic i) a) x) = eval ρ i x := by
  let σ := add (one (Hierarchy.box (eval ρ i a))) ρ
  have n : eval σ i (decodeSet i (.var 0)) X := by simp [σ]; rw [union_one]; exact m
  have e := Mixed.compute .id .id σ (decodeSet i (.var 0)) (.var 0) n
    (x := x.up) ((eval_up ..).trans s)
  change eval σ i (applyTo i (identity i) x.up) = _ at e
  have u : eval ρ i (applyTo i (instantiate i (polymorphic i) a) x) =
      eval σ i (applyTo i (identity i) x.up) := by
    funext y; apply propext
    rw [applyTo,applyTo,eval_fiber _ _ _ _ _ s,eval_fiber _ _ _ _ _ ((eval_up ..).trans s),
      eval_decode,eval_decode,specialize]
  rw [u,e,s]
  simp [Mixed.family]

end Polymorphism

namespace Families
open Derive Promotion

def familyIn (i j : Nat) (a b : Term) : Script :=
  lambdaIn i (j+1) a (universeOf j) (.box b) [.bridge (.boxed j b)] [.bind (.exR b),.order .refl]

def powersets (i : Nat) : Certificate :=
  let a := universeOf i
  let b := power i (decodeSet i (.var 0))
  let u := left (i+1) (i+2)
  let v := right (i+1) (i+2)
  ⟨i+3,classify u v a b,space u v a,familyIn (i+1) (i+1) a b⟩

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem checked : (powersets 1).check := by decide +kernel

end Families
end ProofSTT.Foundation.Hierarchy
