import STT.Kernel

/-!
# Derived rules

Functions that build derivations. They add nothing to the trusted base: the kernel rechecks
every derivation they produce. Logic is not primitive: `∀`, `→`, `⊆` and `∈` are the
definitions of `Rules.lean`, and their rules below are derived from the rules for `⋃`.
-/

namespace STT.Lib
open Ty

/-- Implication. -/
def imp (P Q : Ty) : Ty := .or (.not P) Q

/-- `x = y`. -/
def eqP (x y : Nat) : Ty := .ne (.and (.sing x) (.sing y))

/-- `A ≤ C` through `B`. -/
def trans (A B C : Ty) (d₁ d₂ : Deriv) : Deriv := .have A B d₁ (.have B C d₂ .alg)

/-- `1 ≤ ⋂ x : A. B` from `1 ≤ B` under `x : A`. -/
def allI (A B : Ty) (d : Deriv) : Deriv :=
  .have (.big A (.not B)) .empty (.bigElim (.have .any B d .alg)) .alg

/-- From `X ≤ ⋂ y : A. T` and `x ∈ A`, `X ≤ T[x]`. -/
def allE (X A T : Ty) (x : Nat) (d dx : Deriv) : Deriv :=
  .have X (A.all T) d (.have (.not (T.inst x)) (.big A (.not T)) (.bigIntro x dx) .alg)

/-- `1 ≤ ¬P ∨ Q` from `1 ≤ Q` under a hypothesis `h : P`. -/
def impI (P Q : Ty) (d : Deriv) : Deriv :=
  .have P P.ne .neSelf (.have P.ne Q (.bigElim d) .alg)

/-- The proposition `A ⊆ B` from the inclusion. -/
def leI (A B : Ty) (d : Deriv) : Deriv :=
  .have A B d <|
  .have (Ty.diff A B).ne .empty (.bigElim (.absurd 0 (.have (.sing 0) (Ty.diff A B).shift .lookup .alg)))
  .alg

/-- The inclusion from the proposition `A ⊆ B`. -/
def leE (A B : Ty) (d : Deriv) : Deriv :=
  .have .any (A.le B) d (.have (Ty.diff A B) (Ty.diff A B).ne .neSelf .alg)

/-- `x ∈ A` from `{x} ≤ A`. -/
def memI (x : Nat) (A : Ty) (d : Deriv) : Deriv := .bigIntro x (.have (.sing x) A d .alg)

/-- `{x} ≤ A` from `x ∈ A`. -/
def memE (x : Nat) (A : Ty) (d : Deriv) : Deriv :=
  .have .any (.mem x A) d (.have (.and (.sing x) (.mem x A)) A (.singAtom x) .alg)

end STT.Lib
