import ProofSTT.Algebra.Arithmetic.Proof

/-!
Close an arbitrary sequent before export. The numbers and sets outside
the original derivation are genuine universal parameters of the resulting
certificate. Separate bounds avoid introducing unnecessary quantifiers.
-/
namespace ProofSTT.Algebra.Arithmetic

def Num.width : Num → Nat
  | .var i => i + 1
  | .zero => 0
  | .succ x => x.width
  | .add x y | .mul x y => max x.width y.width

theorem Num.agree {ν μ : Numbers} (x : Num) (h : ∀ i, i < x.width → ν i = μ i) :
    x.value ν = x.value μ := by
  induction x with
  | var i => exact h i (Nat.lt_succ_self _)
  | zero => rfl
  | succ x k => exact congrArg Nat.succ (k h)
  | add x y i j | mul x y i j =>
    have u := i (fun _ m => h _ (Nat.lt_of_lt_of_le m (Nat.le_max_left _ _)))
    have v := j (fun _ m => h _ (Nat.lt_of_lt_of_le m (Nat.le_max_right _ _)))
    rw [value,value,u,v]

namespace Formula

def width (sets : Bool) : Formula → Nat
  | .falsum => 0
  | .eq x y => if sets then 0 else max x.width y.width
  | .mem x i => if sets then i+1 else x.width
  | .imp a b => max (a.width sets) (b.width sets)
  | .allNum p => if sets then p.width sets else p.width sets - 1
  | .allSet p => if sets then p.width sets - 1 else p.width sets

theorem agree (p : Formula) {ν μ : Numbers} {σ τ : Sets}
    (h : ∀ i, i < p.width false → ν i = μ i) (k : ∀ i, i < p.width true → σ i = τ i) :
    p.holds ν σ ↔ p.holds μ τ := by
  induction p generalizing ν μ σ τ with
  | falsum => rfl
  | eq x y =>
    have u := x.agree (ν := ν) (μ := μ) (fun _ m => h _ (Nat.lt_of_lt_of_le m (Nat.le_max_left _ _)))
    have v := y.agree (ν := ν) (μ := μ) (fun _ m => h _ (Nat.lt_of_lt_of_le m (Nat.le_max_right _ _)))
    rw [holds,holds,u,v]
  | mem x i => rw [holds,holds,x.agree h,k i (Nat.lt_succ_self i)]
  | imp a b i j =>
    exact imp_congr (i (fun _ m => h _ (Nat.lt_of_lt_of_le m (Nat.le_max_left _ _)))
      (fun _ m => k _ (Nat.lt_of_lt_of_le m (Nat.le_max_left _ _))))
      (j (fun _ m => h _ (Nat.lt_of_lt_of_le m (Nat.le_max_right _ _)))
      (fun _ m => k _ (Nat.lt_of_lt_of_le m (Nat.le_max_right _ _))))
  | allNum p ih =>
    rw [holds,holds]
    apply forall_congr'
    intro x
    refine ih ?_ k
    rintro (_|i) m
    · rfl
    · exact h i (by simp [width]; omega)
  | allSet p ih =>
    rw [holds,holds]
    apply forall_congr'
    intro x
    refine ih h ?_
    rintro (_|i) m
    · rfl
    · exact k i (by simp [width]; omega)

def introNums (p : Formula) : Nat → Formula
  | 0 => p
  | n+1 => .allNum (introNums p n)
def introSets (p : Formula) : Nat → Formula
  | 0 => p
  | n+1 => .allSet (introSets p n)

def close (p : Formula) := (p.introNums (p.width false)).introSets (p.width true)

private def overlay {A : Type} (n : Nat) (xs ys : Nat → A) :=
  fun i => if i < n then xs i else ys (i-n)

private theorem more {A : Type} (n : Nat) (xs ys : Nat → A) :
    overlay n xs (push (xs n) ys) = overlay (n+1) xs ys := by
  funext i
  simp only [overlay]
  by_cases e : i < n
  · simp [e, Nat.lt_succ_of_lt e]
  by_cases w : i = n
  · subst i; simp [push]
  have eq : i-n = (i-(n+1))+1 := by omega
  simp [e,show ¬i < n+1 by omega,eq,push]

private theorem specializeNums (p : Formula) (n : Nat) (ν μ : Numbers) (σ : Sets) :
    (p.introNums n).holds μ σ → p.holds (overlay n ν μ) σ := by
  induction n generalizing μ with
  | zero => rw [show overlay 0 ν μ = μ by funext i; simp [overlay]]; exact id
  | succ n ih =>
    intro h
    rw [← more]
    exact ih _ (h (ν n))

private theorem specializeSets (p : Formula) (n : Nat) (σ τ : Sets) (ν : Numbers) :
    (p.introSets n).holds ν τ → p.holds ν (overlay n σ τ) := by
  induction n generalizing τ with
  | zero => rw [show overlay 0 σ τ = τ by funext i; simp [overlay]]; exact id
  | succ n ih =>
    intro h
    rw [← more]
    exact ih _ (h (σ n))

theorem close_out (p : Formula) (ν μ : Numbers) (σ τ : Sets) (v : p.close.holds μ τ) :
    p.holds ν σ := by
  have t := specializeSets _ _ σ τ μ (show ((p.introNums (p.width false)).introSets
    (p.width true)).holds μ τ from v)
  have w := specializeNums p _ ν μ _ t
  exact (agree p (fun i h => by simp [overlay,h]) (fun i h => by simp [overlay,h])).mp w

def sequent : List Formula → Formula → Formula
  | [], p => p
  | q::Γ, p => sequent Γ (.imp q p)

theorem sequent_out {Γ : List Formula} {p : Formula} {ν : Numbers} {σ : Sets}
    (d : (sequent Γ p).holds ν σ) (h : ∀ q ∈ Γ, q.holds ν σ) : p.holds ν σ := by
  induction Γ generalizing p with
  | nil => exact d
  | cons q Γ ih =>
    exact ih (p := .imp q p) d (fun _ m => h _ (.tail _ m)) (h q (.head _))

end Formula

namespace Proof
variable {Γ : List Formula} {p : Formula}

def discharge : (Γ : List Formula) → (p : Formula) → Proof Γ p → Proof [] (Formula.sequent Γ p)
  | [], _, d => d
  | _::Γ, _, d => discharge Γ _ (.impI d)

def generalizeNums (d : Proof [] p) : (n : Nat) → Proof [] (p.introNums n)
  | 0 => d
  | n+1 => .numI (generalizeNums d n)

def generalizeSets (d : Proof [] p) : (n : Nat) → Proof [] (p.introSets n)
  | 0 => d
  | n+1 => .setI (generalizeSets d n)

def close (d : Proof Γ p) : Proof [] (Formula.sequent Γ p).close :=
  ((discharge Γ p d).generalizeNums _).generalizeSets _

theorem close_accepted (d : Proof Γ p) : d.close.certificate.check = true := d.close.accepted

theorem valid (d : Proof Γ p) (ν : Numbers) (σ : Sets) (h : ∀ a ∈ Γ, a.holds ν σ) :
    p.holds ν σ :=
  Formula.sequent_out ((Formula.sequent Γ p).close_out ν _ σ _ d.close.sound) h

theorem comprehension (p : Formula) (ν : Numbers) (σ : Sets) :
    ∃ A : Ty Nat, ∀ n : Nat, A n ↔ p.holds (push n ν) σ :=
  (p.comprehension_holds ν σ).mp ((Proof.comprehend (Γ := []) p).valid ν σ (by simp))

end Proof
end ProofSTT.Algebra.Arithmetic
