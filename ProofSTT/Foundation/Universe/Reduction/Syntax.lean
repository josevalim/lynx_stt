import ProofSTT.Foundation.Universe.Reduction.Permutation

/-!
The naming conditions as algebraic syntax. One type variable supplies
a relation on pairs. Non-runtime values with no pair decomposition
are exactly the abstract collection names.
-/
namespace ProofSTT.Foundation.Universe.Reduction
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Reduction (plain base)
universe u

def labels := Term.neg (.join base (.prod top top))

def rebox (r t : Term) :=
  refineBy labels (eqv (Term.fiber r.up (.var 0)) t.up)

def next (r d : Term) :=
  Term.join base (.join (.prod d d)
    (refineBy labels (inc (Term.fiber r.up (.var 0)) d.up)))

def bounded (r : Term) :=
  every labels (Size.intrinsic (Term.fiber r.up (.var 0)))

def fullNames (r : Term) :=
  everyType (imp (Size.intrinsic (.var 0)) (single (rebox r.up (.var 0))))

def generated (r : Term) :=
  everyType (imp (inc (next r.up (.var 0)) (.var 0)) (inc top (.var 0)))

def represents (r : Term) := Term.meet (bounded r) (.meet (fullNames r) (generated r))

def witness := represents (.var 0)

def standardTable := sums (any : Subset.{u}) contents

theorem standard_rows : fiber standardTable.{u} = contents := by
  funext x y; simp [standardTable,fiber,Ty.any]

theorem eval_labels (ρ : Env.{u}) : eval ρ labels = codes := by
  rw [labels,eval_neg,eval_join,Size.eval_base,eval_prod,eval_top]
  apply Ty.ext
  · intro x k
    induction x using structural with
    | l v h => exact (k (.inl ⟨_,trivial,atom_runtime v h⟩)).elim
    | p a b => exact (k (.inr (at_node.mpr ⟨trivial,trivial⟩))).elim
    | g I f => exact ⟨_,isGroup f⟩
  · rintro _ ⟨_,k⟩ (⟨_,_,rfl⟩|⟨_,_,rfl,_⟩)
    · exact box_runtime k
    · exact box_node k

theorem eval_rebox (ρ : Env.{u}) (r t : Term) :
    eval ρ (rebox r t) = label (fiber (eval ρ r)) (eval ρ t) := by
  funext z; apply propext
  rw [rebox,eval_refine,eval_labels,holds_eqv,
    Size.eval_row _ _ (z := z) rfl,eval_up,eval_up]
  rfl

theorem eval_next (ρ : Env.{u}) (r d : Term) :
    eval ρ (next r d) = grow (fiber (eval ρ r)) (eval ρ d) := by
  rw [next,eval_join,eval_join,Size.eval_base,eval_prod]
  unfold grow
  apply congrArg (Ty.join _)
  apply congrArg (Ty.join _)
  funext z; apply propext
  rw [eval_refine,eval_labels,holds_inc,Size.eval_row _ _ (z := z) rfl,eval_up,eval_up]

theorem holds_represents (ρ : Env.{u}) (r : Term) :
    holds ρ (represents r) ↔ Frame (fiber (eval ρ r)) := by
  have line (x) : eval (push (one x) ρ) (Term.fiber r.up (.var 0)) =
      fiber (eval ρ r) x := by rw [Size.eval_row _ _ (z := x) rfl,eval_up]
  simp only [represents,holds_both,bounded,holds_every,eval_labels,Size.holds_intrinsic,line,
    fullNames,generated,holds_type,holds_imp,holds_single,eval_rebox,eval_next,
    holds_inc,eval_up,eval_top,eval_var,push]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.bound,h.full,h.generated⟩⟩

theorem witness_iff (ρ : Env.{u}) (R) : holds (push R ρ) witness ↔ Frame (fiber R) :=
  holds_represents _ _

theorem witness_standard (ρ : Env.{u}) : holds (push standardTable ρ) witness := by
  rw [witness_iff,standard_rows]; exact standard

theorem plain_rebox {r t} (k : plain r) (h : plain t) :
    plain (rebox r t) := by
  have n : plain labels := by decide +kernel
  simp [rebox,Term.fiber,collect,refineBy,select,eqv,inc,notP,diff,squash,truth,top,plain,n,k,h]

theorem valid_rebox {n r t} (k : valid n r) (h : valid n t) :
    valid n (rebox r t) := by
  have a : valid n labels := Term.weaken (by decide +kernel : valid 0 labels) (Nat.zero_le n)
  simp [rebox,Term.fiber,collect,refineBy,select,eqv,inc,notP,diff,squash,truth,top,valid,a,k,h]

theorem plain_witness : plain witness := by decide +kernel
theorem valid_witness : valid 1 witness := by decide +kernel

end ProofSTT.Foundation.Universe.Reduction
