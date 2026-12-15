import ProofSTT.Foundation.Universe.Relative.Size

/-! Every hereditary stratum understands locally valid presentations.
The bound and fullness clauses use the intrinsic size test. -/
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
open Reduction (labels rebox next bounded fullNames generated witness)

include c

theorem local_refine : within (domain U) ρ (refineBy a p) x ↔
    within (domain U) ρ a x ∧ satisfies U (push (one x) ρ) p := by
  rw [refineBy,within]
  constructor
  · rintro ⟨y,h,k⟩
    obtain ⟨t,_,e⟩ := local_select.mp k
    change x = y at e; subst x; exact ⟨h,t⟩
  · rintro ⟨h,t⟩
    exact ⟨_,h,local_select.mpr ⟨t,bound c.toClosed ρ a x h,rfl⟩⟩

theorem local_single : satisfies U ρ (single a) ↔ ∃ x, within (domain U) ρ a = one x := by
  change (∃ x, within (domain U) ρ a x ∧ satisfies U (push (one x) ρ) (inc a.up (.var 0))) ↔ _
  simp only [local_inc c,local_up,within,push]
  constructor
  · rintro ⟨x,h,t⟩; exact ⟨x,Ty.ext (fun y k => (t y k).2) ((one_le ..).mpr h)⟩
  · rintro ⟨x,h⟩
    exact ⟨x,by rw [h]; rfl,fun _ k => ⟨bound c.toClosed _ _ _ k,by rwa [← h]⟩⟩

theorem local_labels : within (domain U) ρ labels = U := by
  rw [labels,within,within,local_base c,within,local_top]
  apply Ty.ext
  · intro x h
    induction x using structural with
    | l v k => exact (h.2 (.inl ⟨_,trivial,atom_runtime v k⟩)).elim
    | p a b => exact (h.2 (.inr (at_node.mpr (c.unpack h.1)))).elim
    | g I f => exact c.recognize h.1 ⟨_,isGroup _⟩
  · intro x h
    obtain ⟨_,k⟩ := c.names _ h
    refine ⟨code c.toClosed h,?_⟩
    rintro (⟨_,_,rfl⟩|⟨_,_,rfl,_⟩)
    · exact box_runtime k
    · exact box_node k

theorem line (h : U x) : within (domain U) (push (one x) ρ) (Term.fiber d.up (.var 0)) =
    fiber (within (domain U) ρ d) x := by
  have t : within (domain U) (push (one x) ρ) (.var 0) = one x :=
    mask ((one_le ..).mpr (code c.toClosed h))
  rw [local_fiber c t,local_up]

theorem local_rebox : within (domain U) ρ (rebox d a) =
    tag U (fiber (within (domain U) ρ d)) (within (domain U) ρ a) := by
  funext x; apply propext
  rw [rebox,local_refine c,local_labels c,local_eqv c,local_up]
  apply and_congr_right; intro h; rw [line c h]

theorem local_growth : within (domain U) ρ (next d a) =
    growth U (fiber (within (domain U) ρ d)) (within (domain U) ρ a) := by
  rw [next,within,within,local_base c,within]
  unfold growth
  apply congrArg (Ty.join _); apply congrArg (Ty.join _)
  funext x; apply propext
  rw [local_refine c,local_labels c,local_inc c,local_up]
  apply and_congr_right; intro h; rw [line c h]

theorem local_represents :
    satisfies U ρ (Reduction.represents d) ↔ Local U (fiber (within (domain U) ρ d)) := by
  simp only [Reduction.represents,local_both,bounded,local_every c,local_labels c,local_intrinsic c,
    fullNames,Reduction.generated,local_type,local_imp c,local_single c,local_rebox c,local_growth c,
    local_inc c,local_up,local_top,within,push]
  constructor
  · rintro ⟨h,p,k⟩
    constructor
    · intro x t
      have m := h x t
      rwa [line c t] at m
    · intro A t
      have e := inhabit c.toClosed t
      have m := p A e; rw [mask e] at m; exact m t
    · intro X m; have q := k X m; rwa [mask m] at q
  · intro t
    refine ⟨fun x h => ?_,fun A h => ?_,fun X h => ?_⟩
    · rw [line c h]; exact t.bound _ h
    · rw [mask h]; exact t.full A
    · rw [mask h]; exact t.generated X h

theorem local_witness (t : A ⊑ domain U) :
    satisfies U (push A ρ) witness ↔ Local U (fiber A) := by
  rw [witness,local_represents c,within,push,mask t]

end ProofSTT.Foundation.Universe.Relative
