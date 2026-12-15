import ProofSTT.Foundation.Universe.Strata.Logic

/-! Interpretation inside nested domains composes. In particular
a formula evaluated at a stage is unaffected by any intermediate
hereditary universe already containing that stage. -/
namespace ProofSTT.Foundation.Universe.Strata
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
universe u

variable {ρ : Env.{u}} {a b d p j : Term}

variable {A B D U V : Subset.{u}} {x y : Obj.{u}}
variable (c : Hereditary U)

theorem absorb (k : A ⊑ B) (D : Subset.{u}) : A ⋒ (B ⋒ D) = A ⋒ D :=
  Ty.ext (fun _ h => ⟨h.1,h.2.2⟩) (fun _ h => ⟨h.1,k _ h.1,h.2⟩)

include c in
theorem nesting (d : Term) (h : within (domain U) ρ d = domain V)
    (w : Hereditary V) (t : Term) :
    within (domain U) ρ (restrict d t) = within (domain V) ρ t := by
  induction t generalizing ρ d with
  | bot | lit => rfl
  | join a b l r | meet a b l r | prod a b l r | arr a b l r =>
    rw [restrict,within,within,l d h,r d h]
  | var =>
    have k := bound c.toClosed ρ d
    rw [h] at k
    rw [restrict,within,within,within,h,absorb k]
  | neg a ih | box a ih =>
    have k := bound c.toClosed ρ d
    rw [h] at k
    rw [restrict,within,within,within,h,ih d h,absorb k]
  | iUnion a b l r =>
    rw [restrict,within,within,l d h]
    funext y; apply propext; apply exists_congr
    intro x; rw [r d.up (by rw [local_up,h])]
  | all b ih =>
    have k := bound c.toClosed ρ d
    rw [h] at k
    rw [restrict,within,within]
    funext y
    have r (X) (p : X ⊑ domain U) :
        within (domain U) (push X ρ) (guard (inc (.var 0) d.up) (restrict d.up b)) y ↔
          domain U y ∧ (X ⊑ domain V → within (domain V) (push X ρ) b y) := by
      rw [local_guard c,local_inc c,within,push,mask p,local_up,h,
        ih d.up (by rw [local_up,h])]
    apply propext
    constructor
    · intro m X e
      have s := Ty.trans e k
      exact ((r X s).mp (m X s)).2 e
    · intro m X e
      have p := m Ty.empty (fun _ t => t.elim)
      exact (r X e).mpr ⟨k _ (bound w.toClosed _ _ y p),m X⟩

end ProofSTT.Foundation.Universe.Strata
