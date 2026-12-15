import ProofSTT.Foundation.Universe.Pure.Arithmetic

/-! Correctness of the arithmetic compiler for arbitrary strata.
A local type quantifier can represent every set of natural numbers. -/
namespace ProofSTT.Foundation.Universe.Pure
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Strata
open Omega.Pure (Small data ClosedAt)
universe u

variable {ρ : Env.{u}} {a b d p j : Term}

variable {A B D U V : Subset.{u}} {x y : Obj.{u}}
variable (c : Hereditary U)
open Omega.Pure (Inputs numberTerm lift compile)
open Omega.Term (liftSub)
open Algebra.Arithmetic (Numbers Sets Num Formula)

def NumbersMatch (U : Subset.{u}) (ρ : Env.{u}) (ν : Numbers) (e : Inputs) :=
  ∀ i, within (domain U) ρ (e i) = one (num (ν i))
def SetsMatch (U : Subset.{u}) (ρ : Env.{u}) (σ : Sets) (s : Inputs) :=
  ∀ i n, within (domain U) ρ (s i) (num n) ↔ σ i n

variable {ν : Numbers} {σ : Sets} {e s : Inputs}

theorem NumbersMatch.weaken (h : NumbersMatch U ρ ν e) (A) :
    NumbersMatch U (push A ρ) ν (lift e) := fun i => (local_up ..).trans (h i)
theorem SetsMatch.weaken (h : SetsMatch U ρ σ s) (A) :
    SetsMatch U (push A ρ) σ (lift s) := by
  intro i n; rw [lift,local_up]; exact h i n

include c

theorem number_eq (x : Num) (h : NumbersMatch U ρ ν e) :
    within (domain U) ρ (numberTerm e x) = one (num (x.value ν)) := by
  induction x with
  | var i => exact h _
  | zero => rfl
  | succ x k => exact unary k
  | add x y l r => exact plus c l r
  | mul x y l r => exact multiply c l r

theorem NumbersMatch.bound (h : NumbersMatch U ρ ν e) (n) :
    NumbersMatch U (bindNum n ρ) (Algebra.push n ν) (liftSub e) := by
  rintro (_|i)
  · exact numeral_var c _ _
  · exact h.weaken _ i

theorem SetsMatch.bound (h : SetsMatch U ρ σ s) (A B) (k : ∀ i, A (num i) ↔ B i) :
    SetsMatch U (push A ρ) (Algebra.push B σ) (liftSub s) := by
  rintro (_|i)
  · intro j; exact (and_iff_right (at_num c j)).trans (k j)
  · exact h.weaken _ i

theorem for_numbers :
    satisfies U ρ (every Omega.Reduction.numerals p) ↔
      ∀ n, satisfies U (bindNum n ρ) p := by
  change satisfies U ρ (every numbers p) ↔ _
  rw [local_every c,local_numbers c]
  exact ⟨fun h n => h _ (num_in n),by rintro h _ ⟨n,rfl⟩; exact h n⟩

theorem correct (p : Formula) (h : NumbersMatch U ρ ν e) (k : SetsMatch U ρ σ s) :
    satisfies U ρ (compile e s p) ↔ p.holds ν σ := by
  induction p generalizing ν σ ρ e s with
  | falsum => rfl
  | eq x y =>
    rw [compile,local_eqv c,number_eq c x h,number_eq c y h,Formula.holds]
    exact ⟨fun u => num_eq.mp (one_inj u),fun d => by rw [d]⟩
  | mem x i =>
    rw [compile,local_inc c,number_eq c x h,one_le]
    exact k i _
  | imp p q i j => rw [compile,local_imp c,i h k,j h k,Formula.holds]
  | allNum p ih =>
    rw [compile,for_numbers c,Formula.holds]
    exact forall_congr' fun n => ih (h.bound c n) (k.weaken _)
  | allSet p ih =>
    rw [compile,local_type,Formula.holds]
    constructor
    · intro u A
      let S : Subset.{u} := fun v => ∃ i, A i ∧ v = num i
      have m (n) : S (num n) ↔ A n := by simp [S]
      have t : S ⊑ domain U := by rintro _ ⟨_,_,rfl⟩; exact at_num c _
      exact (ih (h.weaken _) (k.bound c _ _ m)).mp (u S t)
    · intro u B _
      exact (ih (h.weaken _) (k.bound c B (fun n => B (num n)) (fun _ => Iff.rfl))).mpr (u _)

end ProofSTT.Foundation.Universe.Pure
