import ProofSTT.Foundation.Universe.Size.Separate
import ProofSTT.Foundation.Omega.Reduction.Scope

/-!
Test smallness using no boxes. D is too large to name precisely
when one relation can give every object a different table of
runtime labels on finite words over D and the runtime alphabet.
-/
namespace ProofSTT.Foundation.Universe.Size
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Reduction (plain base)
universe u

def paths (a : Term) := mu (.join truth (.prod a.up (.var 0)))
def positions (a : Term) := Term.prod (paths (.join a base)) base
def distinguish (b r : Term) :=
  let line (i) := Term.meet b.up.up (Term.fiber r.up.up (.var i))
  every top (every top (imp (eqv (line 1) (line 0)) (eqv (.var 1) (.var 0))))
def intrinsic (a : Term) := everyType (notP (distinguish (positions a.up) (.var 0)))

theorem eval_base (ρ : Env.{u}) : eval ρ base = spread any := by
  funext z; apply propext
  rw [base,eval_collect,holds_not,holds_inc,eval_arr,eval_arr,eval_bot,eval_var,push]
  change ¬spread (ordinary empty empty) ⊑ spread (ordinary (slice (one z)) empty) ↔ _
  constructor
  · intro k
    apply Classical.byContradiction; intro d
    have e : slice (one z) = empty := by
      funext x; exact propext ⟨fun m => d ⟨x,trivial,Eq.symm m⟩,fun h => h.elim⟩
    rw [e] at k; exact k (Ty.refl _)
  · rintro ⟨x,_,rfl⟩ k
    let f := Val.closure .nil []
    have m : ordinary empty empty f := by rw [ordinary.empty_domain]; trivial
    have p := at_runtime.mp (k (runtime f) (at_runtime.mpr m))
    exact (p.2 x rfl).2 .nil ⟨2,rfl⟩

theorem eval_paths (ρ : Env.{u}) (a : Term) : eval ρ (paths a) = W.paths (eval ρ a) := by
  apply Ty.ext
  · apply mu_least
    rw [eval_join,eval_prod,eval_up,eval_truth]
    rintro z (rfl|⟨x,y,rfl,p,q⟩)
    · exact W.paths_nil
    · exact W.paths_cons p q
  · rintro x ⟨n,k⟩
    apply (eval_mu ..).mpr
    intro X c
    rw [eval_join,eval_prod,eval_up,eval_truth] at c
    induction n generalizing x with
    | zero => exact c _ (.inl k)
    | succ n ih =>
      obtain ⟨d,y,rfl,p,q⟩ := k
      exact c _ (.inr (at_node.mpr ⟨p,ih _ q⟩))

theorem eval_positions (ρ : Env.{u}) (a : Term) :
    eval ρ (positions a) = space (eval ρ a) := by
  rw [positions,eval_prod,eval_paths,eval_join,eval_base]; rfl

theorem eval_row (ρ : Env.{u}) (r : Term) {x z} (e : eval ρ x = one z) :
    eval ρ (Term.fiber r x) = fiber (eval ρ r) z := funext fun _ => propext (eval_fiber _ _ _ e)

theorem holds_distinguish (ρ : Env.{u}) (b r : Term) :
    holds ρ (distinguish b r) ↔ Separates any (eval ρ b) (eval ρ r) := by
  simp only [distinguish,holds_every,eval_top,holds_imp,holds_eqv,eval_meet]
  have line (x y : Obj.{u}) (i : Nat) (z) (e :
      eval (push (one y) (push (one x) ρ)) (.var i) = one z) :
      eval (push (one y) (push (one x) ρ)) (Term.fiber r.up.up (.var i)) =
        fiber (eval ρ r) z := by rw [eval_row _ _ e,eval_up,eval_up]
  have l (x y) := line x y 1 x rfl
  have k (x y) := line x y 0 y rfl
  simp only [l,k,eval_up,eval_var,push]
  constructor
  · intro h x p y q e
    apply one_inj (h x p y q _)
    funext z; exact propext (and_congr_right (e z))
  · intro h x p y q e
    apply congrArg one (h x p y q _)
    intro z m
    have t := iff_of_eq (congrFun e z)
    simpa only [meet,fiber,m,true_and] using t

theorem holds_intrinsic (ρ : Env.{u}) (a : Term) :
    holds ρ (intrinsic a) ↔ IsSmall (eval ρ a) := by
  simp only [intrinsic,holds_type,holds_not,holds_distinguish,eval_positions,eval_up,
    eval_var,push,criterion,not_exists]

theorem intrinsic_plain {a} (h : plain a) : plain (intrinsic a) := by
  have k : plain base := by decide +kernel
  simp [intrinsic,distinguish,positions,paths,mu,everyType,every,inter,imp,eqv,Term.fiber,
    Term.guard,collect,refineBy,select,inc,notP,diff,squash,truth,top,plain,k,h]

theorem intrinsic_valid {a n} (h : valid n a) : valid n (intrinsic a) := by
  have k : valid (n+1) base := Term.weaken (by decide +kernel : valid 0 base) (Nat.zero_le _)
  simp [intrinsic,distinguish,positions,paths,mu,everyType,every,inter,imp,eqv,Term.fiber,
    Term.guard,collect,refineBy,select,inc,notP,diff,squash,truth,top,valid,k,h]

end ProofSTT.Foundation.Universe.Size
