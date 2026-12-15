import ProofSTT.Foundation.Universe.Calculus.Scope

/-! Source derivations. The same proof of polymorphic identity works
for proof arguments and for data, including higher-order data. -/
namespace ProofSTT.Foundation.Universe.Calculus
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u
open Check (levels declarations)
open Sorts (hasSort productAt lambdaAt applyAt imax motiveAt)
open Sequent

variable {Γ Δ : List E} {a b c d t x y f g p q r : E}
  {i j k n h : Nat} {s : Judgment}

namespace Examples

def self (i : Nat) := E.lam i (.var 0) (.var 0)
def selfType (i : Nat) := E.pi i (.var 0) (.var 1)
def idTerm (i : Nat) := E.lam i (.sort i) (self i)
def idType (i : Nat) := E.pi i (.sort i) (selfType i)

def typeVar (k : i ≤ h) : Deriv h [.sort i] (.form (.var 0) i) :=
  .read (.var .here) k

def fiberVar (k : i ≤ h) : Deriv h [.var 0,.sort i] (.form (.var 1) i) :=
  .read (.var (.there .here)) k

def selfForm (k : i ≤ h) : Deriv h [.sort i] (.form (selfType i) i) := by
  have e : imax i i = i := by cases i <;> simp [imax]
  have d := Deriv.product (typeVar k) (fiberVar k)
  rw [e] at d
  exact d

def polyId (k : i ≤ h) : Deriv h [] (.typed (idTerm i) (idType i)) :=
  .lam (.universe k) (selfForm k) (.lam (typeVar k) (fiberVar k) (.var .here))

/-- The β law normalizes to a function for this particular type. -/
def idSpecialize (v : Val) :
    Deriv 1 [] (.convert (.apply 1 (idTerm 1) (.singleton v)) (.lam 1 (.singleton v) (.var 0))) :=
  .beta (.universe (Nat.le_refl 1)) (selfForm (Nat.le_refl 1))
    (.lam (typeVar (Nat.le_refl 1)) (fiberVar (Nat.le_refl 1)) (.var .here)) (.name (.singleton v) (Nat.le_refl 1))

def idPoint (v : Val) :
    Deriv 1 [] (.typed (.apply 1 (.apply 1 (idTerm 1) (.singleton v)) (.point v)) (.singleton v)) :=
  .app (.singleton v) (.singleton v)
    (.app (.universe (Nat.le_refl 1)) (selfForm (Nat.le_refl 1)) (polyId (Nat.le_refl 1))
      (.name (.singleton v) (Nat.le_refl 1))) (.point v)

/-- The type of the second projection depends on the first. -/
def package (v : Val) :
    Deriv 1 [] (.typed (.pair (.singleton v) (.point v)) (.sigma (.sort 1) (.var 0))) :=
  .pair (.universe (Nat.le_refl 1)) (typeVar (Nat.le_refl 1)) (.name (.singleton v) (Nat.le_refl 1)) (.point v)

def unpack (v : Val) :
    Deriv 1 [] (.typed (.snd (.pair (.singleton v) (.point v))) (.singleton v)) :=
  .convert (.snd (.universe (Nat.le_refl 1)) (typeVar (Nat.le_refl 1)) (package v)) (.singleton v)
    (.betaL (.name (.singleton v) (Nat.le_refl 1)) (.point v))

def equalPoint (v : Val) :
    Deriv h Γ (.typed .trivial (.equal (.point v) (.point v))) :=
  .intro (.point v) (.point v) (.refl (.point v))

/-- The motive is indexed by the equality proof. -/
def proofMotive (v : Val) : Deriv 0 [] (.typed .trivial (.equal .trivial .trivial)) :=
  .J (b := .equal (.var 0) (.var 0)) rfl (.point v) (.point v)
    (.equality (.var .here) (.var .here)) (equalPoint v)
    (.intro (equalPoint v) (equalPoint v) (.refl (equalPoint v)))

def fixedBranch (v w : Val) : Deriv 0 [] (.constant (.singleton v) (.point w)) :=
  .factor (x := .point w) (.singleton v) (.refl (.point w))

def forget (v w : Val) :
    Deriv 0 [] (.typed (.collapse (.singleton v) (.point w)) (.singleton w)) :=
  .collapse (b := .singleton w) rfl (.singleton v) (.singleton w)
    (.witness (.singleton v) (.point v)) (.point w) (fixedBranch v w)

def forgetBeta (v w : Val) :
    Deriv 0 [] (.convert (.collapse (.singleton v) (.point w)) (.point w)) :=
  .collapseBeta (.point v) (fixedBranch v w)

end Examples

end ProofSTT.Foundation.Universe.Calculus
