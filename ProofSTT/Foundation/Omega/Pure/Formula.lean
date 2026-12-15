import ProofSTT.Foundation.Omega.Pure.Arithmetic
import ProofSTT.Algebra.Arithmetic

/-! A direct interpretation of full second-order arithmetic at the
limit. Number variables denote singletons and set variables are read
only on the numeral carrier. -/
namespace ProofSTT.Foundation.Omega.Pure
open Term Ty
open Algebra.Arithmetic (Numbers Sets Num Formula)

abbrev Inputs := Nat → Term

def numberTerm (e : Inputs) : Num → Term
  | .var i => e i
  | .zero => truth
  | .succ x => .prod truth (numberTerm e x)
  | .add x y => sumOf (numberTerm e x) (numberTerm e y)
  | .mul x y => fiber times (.prod (numberTerm e x) (numberTerm e y))

def lift (s : Inputs) (n) := (s n).up

def compile (e s : Inputs) : Formula → Term
  | .falsum => .bot
  | .eq x y => eqv (numberTerm e x) (numberTerm e y)
  | .mem x i => inc (numberTerm e x) (s i)
  | .imp a b => imp (compile e s a) (compile e s b)
  | .allNum p => every Reduction.numerals (compile (liftSub e) (lift s) p)
  | .allSet p => everyType (compile (lift e) (liftSub s) p)

def NumbersMatch (ρ : Env) (ν : Numbers) (e : Inputs) := ∀ i, eval ρ (e i) = one (num (ν i))
def SetsMatch (ρ : Env) (σ : Sets) (s : Inputs) := ∀ i n, eval ρ (s i) (num n) ↔ σ i n

variable {ρ : Env} {ν : Numbers} {σ : Sets} {e s : Inputs}

theorem number_eq (x : Num) (h : NumbersMatch ρ ν e) :
    eval ρ (numberTerm e x) = one (num (x.value ν)) := by
  induction x with
  | var i => exact h _
  | zero => rfl
  | succ x k => rw [numberTerm,eval_prod,k,eval_truth,product_one]; rfl
  | add x y l r => exact eval_sum l r
  | mul x y l r => exact eval_times l r

theorem NumbersMatch.weaken (h : NumbersMatch ρ ν e) (A) : NumbersMatch (push A ρ) ν (lift e) :=
  fun i => (eval_up ..).trans (h i)

theorem SetsMatch.weaken (h : SetsMatch ρ σ s) (A) : SetsMatch (push A ρ) σ (lift s) := by
  intro i n; rw [lift,eval_up]; exact h i n

theorem NumbersMatch.bound (h : NumbersMatch ρ ν e) (n) :
    NumbersMatch (bindNum n ρ) (Algebra.push n ν) (liftSub e) := by
  rintro (_|i)
  · rfl
  · exact h.weaken _ i

theorem SetsMatch.bound (h : SetsMatch ρ σ s) (A B) (k : ∀ i, A (num i) ↔ B i) :
    SetsMatch (push A ρ) (Algebra.push B σ) (liftSub s) := by
  rintro (_|i)
  · exact k
  · exact h.weaken _ i

theorem correct (p : Formula) (h : NumbersMatch ρ ν e) (k : SetsMatch ρ σ s) :
    holds ρ (compile e s p) ↔ p.holds ν σ := by
  induction p generalizing ν σ ρ e s with
  | falsum => rfl
  | eq x y =>
    rw [compile,holds_eqv,number_eq x h,number_eq y h,Formula.holds]
    refine ⟨fun u => num_eq.mp ?_,fun d => by rw [d]⟩
    exact (show one (num (y.value ν)) (num (x.value ν)) by rw [← u]; rfl)
  | mem x i =>
    rw [compile,holds_inc,number_eq x h,Hierarchy.one_le]
    exact k i _
  | imp p q i j => rw [compile,holds_imp,i h k,j h k,Formula.holds]
  | allNum p ih =>
    rw [compile,Reduction.holds_nums,Formula.holds]
    exact forall_congr' fun n => ih (h.bound n) (k.weaken _)
  | allSet p ih =>
    rw [compile,holds_type,Formula.holds]
    constructor
    · intro u A
      have m (n) : Reduction.image num A (num n) ↔ A n := by
        simp [Reduction.image]
      exact (ih (h.weaken _) (k.bound _ _ m)).mp (u _)
    · intro u B
      exact (ih (h.weaken _) (k.bound B (fun n => B (num n)) (fun _ => Iff.rfl))).mpr (u _)

end ProofSTT.Foundation.Omega.Pure
