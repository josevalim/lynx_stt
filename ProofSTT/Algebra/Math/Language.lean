import ProofSTT.Algebra.Upper

/-!
Reusable logical notation for the mathematical developments. The final
statement of each example is a closed inclusion via Arithmetic.translate.
-/
namespace ProofSTT.Algebra.Math
open Arithmetic Upper Ty

def up : N → N
  | .var i => .var (i+1)
  | .zero => .zero
  | .succ x => .succ (up x)
  | .add x y => .add (up x) (up y)
  | .mul x y => .mul (up x) (up y)

theorem up_val (x : N) (ν : Numbers) (n : Nat) :
    (up x).value (push n ν) = x.value ν := by
  induction x <;> simp [up,Num.value,push, *]

def disj (p q : F) : F := .imp (neg p) q
def equiv (p q : F) : F := conj (.imp p q) (.imp q p)
def lt (a b : N) : F := existsN (.eq (.add (up a) (.succ (nv 0))) (up b))
def divides (a b : N) : F := existsN (.eq (up b) (.mul (up a) (nv 0)))

theorem disj_iff (p q : F) (ν : Numbers) (σ : Sets) :
    (disj p q).holds ν σ ↔ p.holds ν σ ∨ q.holds ν σ := by
  simp only [disj,Upper.neg,Formula.holds]
  grind

theorem equiv_iff (p q : F) (ν : Numbers) (σ : Sets) :
    (equiv p q).holds ν σ ↔ (p.holds ν σ ↔ q.holds ν σ) := by
  rw [equiv,conj_iff,Formula.holds,Formula.holds]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

theorem lt_iff (a b : N) (ν : Numbers) (σ : Sets) :
    (lt a b).holds ν σ ↔ a.value ν < b.value ν := by
  simp only [lt,existsN_iff,Formula.holds,Num.value,up_val,nv,push]
  exact ⟨by rintro ⟨n,k⟩; omega,fun h => ⟨b.value ν - a.value ν - 1,by omega⟩⟩

theorem divides_iff (a b : N) (ν : Numbers) (σ : Sets) :
    (divides a b).holds ν σ ↔ a.value ν ∣ b.value ν := by
  simp only [divides,existsN_iff,Formula.holds,Num.value,up_val,nv,push]
  rfl

def Theorem (p : F) : Prop := ∀ ρ, T.top.den ρ ⊑ (translate p).den ρ

theorem theorem_iff (p : F) : Theorem p ↔ TrueInNat p := (lower p).2.2.symm

def op2 (relation : Nat) (a b c : N) := Formula.mem (tuple a (tuple b c)) relation

theorem op2_iff (i : Nat) (a b c : N) (ν : Numbers) (σ : Sets) :
    (op2 i a b c).holds ν σ ↔ σ i (pack (a.value ν) (pack (b.value ν) (c.value ν))) := by
  rw [op2,Formula.holds,tuple_val,tuple_val]

end ProofSTT.Algebra.Math
