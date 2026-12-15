import ProofSTT.Checker
import ProofSTT.Programs

namespace ProofSTT.Portable
open Ty

def endo : Code := .all (.arr (.param 0) (.param 0))
def exactId : Code := .pi .top (.param 0)

def polyId : Deriv := .poly (.lam .var)
theorem polyChecked : polyId.check [] Programs.identity endo = true := by decide

/-- The parameter of the caller is itself polymorphic. Both applications
refer to the very same variable. Type abstraction and application erase. -/
def twice : Expr :=
  .lam (.cons (.app (.var 0) .nil) (.app (.var 0) (.atom "ok")))

def twiceClaim : Code := .arr endo (.cell .nil (.atom "ok"))

def twiceProof : Deriv :=
  .lam (.cons
    (.app .nil (.sub endo .var (.allL .nil .refl)) .nil)
    (.app (.atom "ok") (.sub endo .var (.allL (.atom "ok") .refl)) .atom))

theorem twiceChecked : twiceProof.check [] twice twiceClaim = true := by decide
theorem appliedTwice :
    (Deriv.app endo twiceProof polyId).check [] (.app twice Programs.identity)
      (.cell .nil (.atom "ok")) = true := by decide

def toExact : Sub := .toPi (.allL (.param 0) (.arr (.left .refl) .refl))
def fromExact : Sub := .allR (.fromSelf .top .refl)

theorem quantifiedIdentity (M : Model) : endo.den M = exactId.den M :=
  Ty.ext
    (Sub.sound (d := toExact) (by decide : toExact.check endo exactId = true))
    (Sub.sound (d := fromExact) (by decide : fromExact.check exactId endo = true))

def excludeWrong : Sub :=
  .allL .nil (.disjointArrows .nil .refl .refl .nilAtom)

theorem exclusionChecked : excludeWrong.check endo (.neg (.arr .nil (.atom "wrong"))) = true :=
  by decide

/-- An existential type hides the common type of both components. -/
def hiddenPair : Code := .ex (.cell (.param 0) (.param 0))
def hide : Sub := .exR (.join .nil (.atom "ok")) (.cell (.inl .refl) (.inr .refl))
theorem hideChecked : hide.check (.cell .nil (.atom "ok")) hiddenPair = true := by decide
theorem unpackChecked : (Sub.exL (.cell .top .top)).check hiddenPair (.cell .top .top) = true :=
  by decide
end ProofSTT.Portable
