import ProofSTT.Foundation.Hierarchy.Recursor.Tarski
import ProofSTT.Foundation.Hierarchy.Examples

/-!
The dependent family B(n) = {n}. Its successor branch builds S(y)
from the recursive result y. A second proof uses uniqueness to
identify the section with the identity map.
-/
namespace ProofSTT.Foundation.Hierarchy.Recursor.Demo
open Term Derivation Higher Higher.Peano Tarski

def init : Proof [] [] (typed 0 truth ((Term.var 0).inst truth)) :=
  typing (literal (Scoped.nil []) .nil) (idTruth (Scoped.nil []))

def step : Step [] [] 0 (.var 0) (successor (.var 0)) := by
  let w := ((Scoped.nil []).extend (numbersValid [])).extend (valid_here ..)
  exact typing (paired (literal w .nil) (fresh w)) (prod (idTruth w) (bound w))

def recIdentity := build init step

def identity :
    Proof [] [] (eqv 1 (tabulate 0 (.var 0)) (function 0 truth (successor (.var 0)))) := by
  let w := Scoped.nil []
  let m := w.extend (numbersValid [])
  let v := valid_prod (a := truth) rfl (valid_here [] 0)
  exact uniqueMap (j := 0) rfl step.point (fresh m) (same w (a := truth) rfl) (same m v)

def zeroLaw := betaZero (Scoped.nil []) init.point step.point
def succLaw :=
  let w := (Scoped.nil []).extend (numbersValid [])
  let m : Proof [0] _ (typed 0 (.var 0) numbers) := variable0 w
  let u := init.weakenTerm (numbersValid [])
  let d : Step [0] (extend [] 0 numbers) 0 (.var 0) (successor (.var 0)) :=
    let v := (w.extend (numbersValid _)).extend (valid_here ..)
    typing (paired (literal v .nil) (fresh v)) (prod (idTruth v) (bound v))
  universal (betaSucc u d m)

def stepSource : Has.Step .nil 0 (.var 0) (.succ (.var 0)) := Has.ofEvidence step

def identitySource :=
  Has.natRec (b := .var 0) (Has.lit Telescope.ok .nil) stepSource

def examples : List Examples.Checked := [
  ⟨"natRec",recIdentity.certificate,recIdentity.accepted⟩,
  ⟨"natUnique",identity.certificate,identity.accepted⟩]

end ProofSTT.Foundation.Hierarchy.Recursor.Demo
