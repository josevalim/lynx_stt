import ProofSTT.Foundation.Universe.Relative.Permutation

/-! The same box-free test for size works at every stratum. -/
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
open Omega.Reduction (base)
open Size (paths positions space distinguish intrinsic Separates)

include c

theorem local_base : within (domain U) ρ base = spread any := by
  funext z; apply propext
  conv => rhs; rw [← Size.eval_base ρ]
  simp only [base,local_collect,eval_collect,local_not c,holds_not,local_inc c,holds_inc,
    within,push,eval_arr,eval_bot,eval_var]
  constructor
  · rintro ⟨p,h⟩
    rwa [mask ((one_le ..).mpr p)] at h
  · intro h
    have t : spread any z := by
      rw [← Size.eval_base ρ,base,eval_collect,holds_not,holds_inc,
        eval_arr,eval_arr,eval_bot,eval_var,push]; exact h
    have p := inhabit c.toClosed c.base z t
    exact ⟨p,by rwa [mask ((one_le ..).mpr p)]⟩

theorem words (h : A ⊑ domain U) : W.paths A ⊑ domain U := by
  rintro x ⟨n,k⟩
  induction n generalizing x with
  | zero => change x = _ at k; subst x; exact all_runtime c.toClosed _
  | succ n ih =>
    obtain ⟨_,_,rfl,p,t⟩ := k
    exact paired c.toClosed (h _ p) (ih _ t)

theorem local_paths : within (domain U) ρ (paths a) = W.paths (within (domain U) ρ a) := by
  have t := words c (bound c.toClosed ρ a)
  apply Ty.ext
  · intro z k
    apply (local_mu c).mp k _ t
    rw [within,within,local_up,within,push,mask t]
    rintro z (rfl|⟨x,y,rfl,p,q⟩)
    · exact W.paths_nil
    · exact W.paths_cons p q
  · rintro x ⟨n,k⟩
    apply (local_mu c).mpr
    intro X m h
    rw [within,within,local_up,within,push,mask m] at h
    induction n generalizing x with
    | zero => exact h _ (.inl k)
    | succ n ih =>
      obtain ⟨_,_,rfl,p,q⟩ := k
      exact h _ (.inr (at_node.mpr ⟨p,ih _ q⟩))

theorem local_positions : within (domain U) ρ (positions a) = space (within (domain U) ρ a) := by
  rw [positions,within,local_paths c,within,local_base c]; rfl

theorem local_distinguish :
    satisfies U ρ (distinguish b d) ↔
    Separates (domain U) (within (domain U) ρ b) (within (domain U) ρ d) := by
  simp only [distinguish,local_every c,local_top,local_imp c,local_eqv c,within,local_up]
  have line (x y : Obj.{u}) (i : Nat) (z) (e :
      within (domain U) (push (one y) (push (one x) ρ)) (.var i) = one z) :
      within (domain U) (push (one y) (push (one x) ρ)) (Term.fiber d.up.up (.var i)) =
        fiber (within (domain U) ρ d) z := by rw [local_fiber c e,local_up,local_up]
  apply forall_congr'; intro x; apply forall_congr'; intro p
  apply forall_congr'; intro y; apply forall_congr'; intro q
  have s := mask ((one_le ..).mpr p)
  have t := mask ((one_le ..).mpr q)
  rw [line x y 1 x s,line x y 0 y t,push,push,push,s,t]
  constructor
  · intro h e; apply one_inj (h _); funext z; exact propext (and_congr_right (e z))
  · intro h e; apply congrArg one (h _)
    intro z m
    have u := iff_of_eq (congrFun e z)
    simpa only [meet,fiber,m,true_and] using u

theorem local_intrinsic : satisfies U ρ (intrinsic a) ↔ InU U (within (domain U) ρ a) := by
  simp only [intrinsic,local_type,local_not c,local_distinguish c,local_positions c,local_up,
    within,push]
  rw [size_iff c (bound c.toClosed ρ a)]
  constructor
  · rintro h ⟨R,k⟩
    have t := bound c.toClosed ρ (positions a)
    rw [local_positions c] at t
    apply h (domain U ⋒ R) (fun _ m => m.1)
    intro x p y q e
    apply k x p y q
    intro z m
    have f := paired c.toClosed p (t _ m)
    have g := paired c.toClosed q (t _ m)
    simpa only [meet,f,g,true_and] using e _ m
  · intro h R _ k; exact h ⟨_,k⟩

end ProofSTT.Foundation.Universe.Relative
