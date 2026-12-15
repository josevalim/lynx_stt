import ProofSTT.Foundation.Execution

/-! Literal equality compares closure code and captured environments. -/
namespace ProofSTT.Foundation

mutual
  def sameValue : Val → Val → Bool
    | .atom a, .atom b => a == b
    | .nil, .nil => true
    | .cons a b, .cons c d => sameValue a c && sameValue b d
    | .closure a σ, .closure b τ => decide (a = b) && sameEnv σ τ
    | .recList x a σ, .recList y b τ =>
      sameValue x y && decide (a = b) && sameEnv σ τ
    | _,_ => false

  def sameEnv : Env → Env → Bool
    | [],[] => true
    | x::xs,y::ys => sameValue x y && sameEnv xs ys
    | _,_ => false
end

theorem same_iff (v : Val) : ∀ w, sameValue v w ↔ v = w := by
  induction v using Val.rec (motive_2 := fun σ => ∀ τ, sameEnv σ τ ↔ σ = τ)
  all_goals intro w; cases w <;> simp [sameValue,sameEnv, *,and_assoc]

scoped instance : DecidableEq Val := fun v w => decidable_of_iff (sameValue v w) (same_iff v w)

scoped instance : DecidableEq Result := fun r s =>
  match r, s with
  | .error, .error => isTrue rfl
  | .ok v, .ok w => decidable_of_iff (v = w) ⟨congrArg Result.ok,Result.ok.inj⟩
  | .ok _, .error | .error, .ok _ => isFalse (by intro h; contradiction)

end ProofSTT.Foundation
