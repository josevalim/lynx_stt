import ProofSTT.Algebra

namespace ProofSTT.Algebra.Dependent
open Ty T ProofSTT.Algebra.Dependent.Examples

set_option maxRecDepth 8192

-- The statements tested are the closed type-algebra judgments, including
-- when the source derivation has free set parameters or value assumptions.
example {s e a} (d : Typing s e a) :
    d.certificate.check = true ∧ d.certificate.lhs = top ∧
    d.certificate.rhs = (Typing.statement s e a).generalize (Typing.statement s e a).width :=
  ⟨d.accepted,d.conclusion⟩

example {s e a σ ρ} (d : Typing s e a) (h : Assignment s ρ σ) :
    ∃ v, (s.name e).den ρ = one v ∧ (Cmd.eval σ e.erase).Runs v ∧ a.den ρ v :=
  d.exact_result h

example {t} (d : Typing .root t .bot) : False := d.consistent
example {a : T} (d : Typing .root (.app .nil .nil) a) : False := by
  obtain ⟨v,⟨fuel,h⟩,_⟩ := d.terminates (.root (fun _ => empty))
  cases fuel with
  | zero => contradiction
  | succ n => cases n <;> simp [Term.erase,Cmd.run,Cmd.layer] at h

example (x : Val) :
    (Cmd.call (.closure (.cons (.var 0) (.cons .nil .nil)) []) x).Runs (pack x .nil) :=
  witness_runs x

example : witness.certificate.rhs =
    typed (.lam (.cons (.var 0) (.cons .nil .nil)))
      (.all (pi (.var 0) (sum (.var 1) (ident (.var 0) (.var 1))))) :=
  witness.closed (by decide)

-- Failure of either the singleton or result premise invalidates the instruction.
def missing : Fact := .evaluate [] (.var 1) .nil
def unconstrained : Fact := .capture [top] (.var 0)
def identityCall : Fact := .invoke (.lam (.var 0)) .nil .nil
def wrongPair : Fact := .unpack .nil .nil .nil

example : Certificate.check ⟨top,missing.claim,
    [.fact missing,.both,.both,.literal .nil,.refl,.literal .bot]⟩ = false := by decide +kernel
example : Certificate.check ⟨top,unconstrained.claim,
    [.fact unconstrained,.both,.literal top,.refl]⟩ = false := by decide +kernel
example : Certificate.check ⟨top,wrongPair.claim,
    [.fact wrongPair,.both,.literal .nil,.reflect .nil (sum .nil .nil),.refl]⟩ = false := by
  decide +kernel
example : Certificate.check ⟨top,identityCall.claim,
    [.fact identityCall,.both,.literal (.lam (.var 0)),.both,.literal .nil,
      .reflect (.lam (.var 0)) (.arr .nil .nil),.identity,.refl]⟩ = true := by decide +kernel
example : Certificate.check ⟨top,typed (call (.lam (.var 0)) .nil) .bot,
    [.fact identityCall,.both,.literal (.lam (.var 0)),.both,.literal .nil,
      .reflect (.lam (.var 0)) (.arr .nil .nil),.identity,.refl]⟩ = false := by decide +kernel

#guard (Bundle.pack witness.certificate).check
#guard (Bundle.pack projectFamily.certificate).check
#guard (Bundle.pack applyFamily.certificate).check
#guard (Bundle.pack beta.certificate).check
#guard (Bundle.pack based.certificate).check
#guard (Bundle.pack eliminate.certificate).check
#guard (Bundle.pack projBeta.certificate).check

end ProofSTT.Algebra.Dependent
