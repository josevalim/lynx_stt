import ProofSTT.Deduction

namespace ProofSTT.Math
universe u

/-- Only smaller recursive calls are available. The caller must supply a
derivation of decrease. The result carrier may depend on the input. -/
structure Recursion (A : Type u) (B : A → Type u) where
  rank : A → Nat
  body : ∀ x, (∀ y, D.{u} [] (rank y < rank x) → B y) → B x

namespace Recursion
variable {A : Type u} {B : A → Type u} (F : Recursion A B)

def step (x : A) (descend : ∀ y, F.rank y < F.rank x → B y) : B x :=
  F.body x (fun y proof => descend y proof.check)

noncomputable def fix (x : A) : B x :=
  (measure F.rank).wf.fix (C := B) F.step x

def equation (x : A) : D.{u} [] (F.fix x = F.body x (fun y _ => F.fix y)) :=
  .unfoldFix (B := B) (measure F.rank).wf F.step x

/-- The measure itself provides a sufficient budget. The impossible zero case
needs no default inhabitant, even for dependent result types. -/
def bounded : (n : Nat) → (x : A) → F.rank x < n → B x
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | n+1, x, h => F.body x fun y p =>
    bounded n y (Nat.lt_of_lt_of_le p.check (Nat.le_of_lt_succ h))

def run (x : A) : B x := F.bounded (F.rank x + 1) x (Nat.lt_succ_self _)

theorem bounded_eq (n : Nat) (x : A) (h : F.rank x < n) :
    F.bounded n x h = F.fix x := by
  induction n generalizing x with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    rw [bounded,(F.equation x).check]
    apply congrArg (F.body x)
    funext y p
    exact ih _ _

theorem correct (x : A) : F.run x = F.fix x := F.bounded_eq _ x _

def induction (P : A → Prop) (s : ∀ x, D.{u} [∀ y, F.rank y < F.rank x → P y] (P x)) :
    D.{u} [] (∀ x, P x) := .wfInd (measure F.rank).wf P s
end Recursion

namespace Euclid
def algorithm : Recursion (Nat × Nat) (fun _ => Nat) where
  rank := Prod.snd
  body
    | (a,0), _ => a
    | (a,k+1), recCall => recCall (k+1,a % (k+1)) (.modLt a k)

noncomputable def gcd (a b : Nat) := algorithm.fix (a,b)
def run (a b : Nat) := algorithm.run (a,b)

def zero (a : Nat) : D.{0} [] (gcd a 0 = a) := algorithm.equation (a,0)
def reduce (a k : Nat) : D.{0} [] (gcd a (k+1) = gcd (k+1) (a % (k+1))) :=
  algorithm.equation (a,k+1)

noncomputable def computed : D.{0} [] (gcd 21 14 = 7) :=
  .trans (reduce 21 13) (.trans (reduce 14 6) (zero 7))

theorem executed : run 21 14 = 7 := (algorithm.correct (21,14)).trans computed.check
end Euclid
end ProofSTT.Math
