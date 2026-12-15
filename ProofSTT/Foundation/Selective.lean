import ProofSTT.Foundation.ContractProof
import ProofSTT.Foundation.Growing

/-!
A concrete, partial closure with exact successful domain {[]}.
The positive branch finishes immediately. On all other inputs it
calls a program whose diverging executions have no cycles.
-/
namespace ProofSTT.Foundation.Selective
open T D
set_option maxRecDepth 8192

def body := Expr.ifNil (.var 0) .nil (.app (.var 1) (.var 0))
def fn := Val.closure body [Growing.loop]

def annotation := Safety.ifNil (.proven (.var 0)) (.ascribe (.proven .nil) .bot)
  (.app (.proven (.var 1)) (.proven (.var 0)) .bot)

def outside {Γ : Context} : D Γ (.lit fn) (.arr (.neg .nil) .bot) := by
  apply safety annotation [Growing.loop]
  exact .cons (casesOnJoin (refl _) (refl _)) (.cons (fresh _ _)
    (.cons (empty (hyp 1) (contradiction (hyp 0) (hyp 2)))
      (.cons (Growing.proof.trans (D.arr (greatest _) (refl _))) .nil)))

def inside {Γ : Context} : D Γ (.lit fn) (.total .nil .nil) :=
  read (D.returns 3 fn .nil .nil)

def success {Γ : Context} : D Γ (.lit fn) (.success .nil .nil) :=
  inside.projectL.both (strictInput (literal _) outside)

def strong : D [] (.lit fn) (.strong .nil .nil) :=
  success.trans (successStrong ..)

def exact : D [] truth (eqv (domain (.lit fn)) .nil) :=
  reflectEq (onlyOn (literal _) outside)
    (domainLower (literal _) (inside.trans (D.total (refl _) (greatest _))))

theorem successful : successfulDomain fn = Ty.one .nil := by
  let ρ : Model := fun _ => Ty.empty
  have k := (holds_eqv ..).mp (exact.proves.valid ρ (by simp [Satisfies]) .nil rfl)
  exact (den_domain ρ (f := .lit fn) (F := fn) rfl).symm.trans k

end ProofSTT.Foundation.Selective
