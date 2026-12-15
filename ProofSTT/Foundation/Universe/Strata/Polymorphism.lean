import ProofSTT.Foundation.Universe.Strata.Stages
import ProofSTT.Foundation.Universe.Check.Header

/-!
Externally computed stages, numerically indexed stages, and proof
header requirements agree under relativization. This includes the
case where a model has no room for one more proper stratum.
-/
namespace ProofSTT.Foundation.Universe.Strata
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
universe u

variable {ρ : Env.{u}} {a b d p j : Term}

variable {A B D U V : Subset.{u}} {x y : Obj.{u}}
variable (c : Hereditary U)
include c

theorem local_numbers : within (domain U) ρ numbers = numerals := by
  apply Ty.ext
  · intro x h
    have e := inhabit c.toClosed c.num
    apply (local_mu c).mp h _ e
    rw [within,within,within,push,mask e]
    rintro z (t|⟨_,_,rfl,rfl,⟨i,rfl⟩⟩)
    · exact ⟨0,t⟩
    · exact ⟨i+1,rfl⟩
  · rintro _ ⟨i,rfl⟩
    apply (local_mu c).mpr
    intro X e k
    rw [within,within,within,push,mask e] at k
    induction i with
    | zero => exact k _ (.inl rfl)
    | succ i ih => exact k _ (.inr (at_node.mpr ⟨rfl,ih⟩))

theorem local_stage (i) : Hereditary (U ⋒ stage i) := by
  rcases linear c (hereditary i) with e|e
  · rw [show (U ⋒ stage i) = U from Ty.ext (fun _ m => m.1) (fun _ m => ⟨m,e _ m⟩)]
    exact c
  · rw [mask e]; exact hereditary _

theorem local_step (i) : U ⋒ successor (U ⋒ stage i) = U ⋒ stage (i+1) := by
  have t := local_inner (ρ := emptyEnv) c (i+1)
  change within _ _ (nextTy _) = _ at t
  rwa [local_next c (by rw [local_inner c]; exact local_stage c _),local_inner c] at t

theorem local_law : satisfies U ρ (law d) ↔
    ∀ i, fiber (within (domain U) ρ d) (num i) = U ⋒ stage i := by
  have t (i) : within (domain U) (push (one (num i)) ρ) (.var 0) = one (num i) :=
    mask ((one_le ..).mpr (all_runtime c.toClosed _))
  have s (i) : within (domain U) (push (one (num i)) ρ) (.prod truth (.var 0)) =
      one (num (i+1)) := by
    rw [within,t i]; exact product_one _ _
  have z : within (domain U) ρ truth = one (num 0) := rfl
  have r (i) (p : fiber (within (domain U) ρ d) (num i) = U ⋒ stage i) :
      within (domain U) (push (one (num i)) ρ) (nextTy (Term.fiber d.up (.var 0))) =
      U ⋒ stage (i+1) := by
    rw [local_next c (by rw [local_fiber c (t i),local_up,p]; exact local_stage c i),
        local_fiber c (t i),local_up,p,local_step c]
  simp only [law,local_both,local_eqv c,local_fiber c z,local_inner c,local_every c,local_numbers c]
  constructor
  · rintro ⟨h,k⟩ i
    induction i with
    | zero => exact h
    | succ i ih =>
      have e := k _ (num_in i)
      rwa [local_fiber c (s i),local_up,r i ih] at e
  · intro h
    refine ⟨h 0,?_⟩; rintro _ ⟨i,rfl⟩
    rw [local_fiber c (s i),local_up,r i (h i),h]

theorem local_at {i} (e : within (domain U) ρ j = one (num i)) :
    within (domain U) ρ (towerAt j) = U ⋒ stage i := by
  have t (R : Subset.{u}) : within (domain U) (push R ρ) j.up = one (num i) :=
    (local_up _ _ _ _).trans e
  funext y; apply propext
  rw [towerAt,local_ex c]
  constructor
  · rintro ⟨R,_,k⟩
    obtain ⟨m,h⟩ := local_select.mp k
    have w := (local_law c).mp m i
    rwa [local_fiber c (t R),w] at h
  · intro h
    let R : Subset.{u} := fun y => ∃ k : Nat, ∃ x, y = node (num k) x ∧ (U ⋒ stage k) x
    have m : R ⊑ domain U := by
      rintro _ ⟨i,x,rfl,p,_⟩
      exact paired c.toClosed (all_runtime c.toClosed _) (code c.toClosed p)
    have r (k) : fiber (within (domain U) (push R ρ) (.var 0)) (num k) = U ⋒ stage k := by
      rw [within,push,mask m]
      funext x; simp [R,fiber,and_assoc]
    exact ⟨_,m,local_select.mpr ⟨(local_law c).mpr r,by rwa [local_fiber c (t R),r]⟩⟩

theorem local_requirement (n) :
    satisfies U ρ (Check.requirement n) ↔ Room U n := by
  cases n with
  | zero => exact ⟨fun _ => c.toClosed,fun _ => rfl⟩
  | succ i =>
    rw [Check.requirement,local_support c,room_succ_iff c.toClosed]
    exact ⟨fun h => ⟨h,contains (hereditary _) c h⟩,And.left⟩

theorem local_unbounded :
    satisfies U ρ unbounded ↔ ∀ i, InU U (stage i) := by
  rw [unbounded,local_every c,local_numbers c]
  have r (i) : within (domain U) (push (one (num i)) ρ) (.var 0) = one (num i) :=
    mask ((one_le ..).mpr (all_runtime c.toClosed _))
  have s (i) : satisfies U (push (one (num i)) ρ) (small (towerAt (.var 0))) ↔
      InU U (stage i) := by
    rw [← local_support (ρ := ρ) c i,local_small c,local_small c,local_inner c,local_at c (r i)]
  refine ⟨fun h i => (s i).mp (h _ (num_in i)),?_⟩
  rintro h _ ⟨i,rfl⟩; exact (s i).mpr (h i)

theorem local_limit : within (domain U) ρ limitTy = U ⋒ limit := by
  let s := Term.iUnion numbers (towerAt (.var 0))
  have e : within (domain U) ρ s = U ⋒ together finite := by
    dsimp only [s]; rw [within,local_numbers c]
    have r (i) : within (domain U) (push (one (num i)) ρ) (.var 0) = one (num i) :=
      mask ((one_le ..).mpr (all_runtime c.toClosed _))
    apply Ty.ext
    · rintro _ ⟨_,⟨i,rfl⟩,h⟩
      rw [local_at c (r i)] at h
      exact ⟨h.1,_,⟨i,rfl⟩,h.2⟩
    · rintro _ ⟨h,_,⟨i,rfl⟩,k⟩
      exact ⟨_,num_in i,by rw [local_at c (r i)]; exact ⟨h,k⟩⟩
  change within _ _ (leastTy s) = _
  rw [local_least c (by rw [e]; exact fun _ t => t.1),e]
  apply Ty.ext
  · intro x k
    exact ⟨least_le c.toClosed (fun _ m => m.1) _ k,
      least_le limit_closed.toClosed (by
        rintro _ ⟨_,_,⟨i,rfl⟩,p⟩; exact stage_limit i _ p) _ k⟩
  · rcases finite_or_limit c with ⟨i,rfl⟩|h
    · exact fun _ m => seed _ _ ⟨m.1,_,⟨i,rfl⟩,m.1⟩
    have t : together finite ⊑ U := by
      rintro x ⟨_,⟨i,rfl⟩,p⟩; exact h x (stage_limit i x p)
    rw [mask t]; exact fun _ m => m.2

theorem finite_iff : finite U ↔ ¬∀ i, InU U (stage i) := by
  constructor
  · rintro ⟨i,rfl⟩ h; exact no_universe _ (h i)
  · intro k
    apply Classical.byContradiction
    intro m
    have t := (finite_or_limit c).resolve_left m
    apply k
    intro i
    apply (strict_iff (hereditary _) c).mp
    exact fun e => m ⟨i,Ty.ext e (Ty.trans (stage_limit _) t)⟩

theorem finite_model : satisfies U ρ unbounded ↔ ¬ finite U :=
  by rw [local_unbounded c,finite_iff c,Classical.not_not]

end ProofSTT.Foundation.Universe.Strata
