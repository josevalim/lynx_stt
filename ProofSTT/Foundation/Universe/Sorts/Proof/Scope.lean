import ProofSTT.Foundation.Universe.Kernel
import ProofSTT.Foundation.Universe.Sorts.Conversion

/-! Scope computations used by the proof compiler. -/
namespace ProofSTT.Foundation.Universe
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u
open Check (levels declarations)
open Omega.Term (valid_up valid_inst)

variable {n m k i j : Nat} {Γ Δ Θ Λ : Omega.Check.Context} {a b c d x y t f g p q r : Term}

namespace Scope

@[simp] theorem valid_inc (a b : Term) (n) :
    (inc a b).valid n = (a.valid n && b.valid n) := by
  simp [inc,notP,diff,squash,truth,valid]
@[simp] theorem valid_eqv (a b : Term) (n) :
    (eqv a b).valid n = (a.valid n && b.valid n) := by
  simp [eqv,valid,Bool.and_comm]
@[simp] theorem valid_single (a : Term) (n) :
    (single a).valid n = a.valid n := by simp [single,valid]
@[simp] theorem valid_typed (a b : Term) (n) :
    (typed a b).valid n = (a.valid n && b.valid n) := by
  simp [typed,valid]
@[simp] theorem valid_select (a b : Term) (n) :
    (select a b).valid n = (a.valid n && b.valid n) := by simp [select,valid,truth]
@[simp] theorem valid_squash (a : Term) (n) :
    (squash a).valid n = a.valid n := by simp [squash,valid,truth]
@[simp] theorem valid_every (a b : Term) (n) :
    (every a b).valid n = (a.valid n && b.valid (n+1)) := by simp [every,inter,truth,valid]
@[simp] theorem valid_named (a b : Term) (n) :
    (named a b).valid n = (a.valid n && b.valid n) := by simp [named,valid]
@[simp] theorem valid_small (a : Term) (n) :
    (small a).valid n = a.valid n := by simp [small,valid]
@[simp] theorem valid_sort (i n : Nat) : (Sorts.sort i).valid n = true := Sorts.sort_valid n i
@[simp] theorem valid_inner (i n : Nat) : (inner i).valid n = true :=
  Omega.Term.weaken (inner_valid _) (Nat.zero_le _)
@[simp] theorem valid_hasSort (a : Term) (i n) :
    (Sorts.hasSort a i).valid n = a.valid n := by simp [Sorts.hasSort]
@[simp] theorem valid_read (a : Term) (n) :
    (readSet a).valid n = a.valid n := by simp [readSet,ex,valid]
@[simp] theorem valid_power (a : Term) (n) :
    (powerTy a).valid n = a.valid n := by simp [powerTy,ex,valid]
@[simp] theorem valid_sum (a b : Term) (n) :
    (sumTy a b).valid n = (a.valid n && b.valid (n+1)) := by simp [sumTy,valid]
@[simp] theorem valid_lam (a b : Term) (n) :
    (lam a b).valid n = (a.valid n && b.valid (n+1)) := by simp [lam,valid]
@[simp] theorem valid_app (a b : Term) (n) :
    (app a b).valid n = (a.valid n && b.valid n) := by
  simp [app,Omega.Term.fiber,collect,refineBy,top,valid,Bool.and_comm]
@[simp] theorem valid_pi (a b : Term) (n) :
    (piTy a b).valid n = (a.valid n && b.valid (n+1)) := by
  simp [piTy,refineBy,valid,Bool.and_comm]

end Scope

def Scoped (n : Nat) (Γ : Omega.Check.Context) :=
  Γ.all (fun c => c.1.valid n && c.2.valid n) = true

namespace Scoped

theorem nil (n) : Scoped n [] := rfl
theorem cons (s : Scoped n Γ) (h : a.valid n) (k : b.valid n) : Scoped n ((a,b)::Γ) :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h,k⟩,s⟩
theorem tail (s : Scoped n ((a,b)::Γ)) : Scoped n Γ := (Bool.and_eq_true_iff.mp s).2
theorem head (s : Scoped n ((a,b)::Γ)) : a.valid n ∧ b.valid n :=
  Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp s).1
theorem lift (s : Scoped n Γ) : Scoped (n+1) (Omega.Check.liftCtx Γ) := by
  simpa [Scoped,Omega.Check.liftCtx,List.all_map,Function.comp_def] using s
theorem drop (s : Scoped (n+1) (Omega.Check.liftCtx Γ)) : Scoped n Γ := by
  simpa [Scoped,Omega.Check.liftCtx,List.all_map,Function.comp_def] using s
theorem extend (s : Scoped n Γ) (k : a.valid n) : Scoped (n+1) (Omega.Check.extend Γ a) :=
  (s.lift.cons (a := .var 0) (by simp [valid]) (valid_up k)).cons rfl
    (by simp [valid])
theorem reset (s : Scoped (n+1) (Omega.Check.extend Γ a)) : Scoped n Γ :=
  s.tail.tail.drop
theorem bound (s : Scoped (n+1) (Omega.Check.extend Γ a)) : a.valid n :=
  (Omega.Term.valid_up_iff ..) ▸ s.tail.head.2
theorem goal (s : Scoped n Γ) (p : a.valid n) (q : b.valid n) :
    Omega.Check.Goal.valid ⟨n,Γ,a,b⟩ :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨p,q⟩,s⟩
theorem header (h n) : Scoped n (declarations (levels h)) := by
  simp [Scoped,declarations,levels,List.all_map,Function.comp_def,truth,valid]
end Scoped

end ProofSTT.Foundation.Universe
