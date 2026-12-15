import ProofSTT.Foundation.Universe.Calculus.Auto.Search
import ProofSTT.Foundation.Universe.Calculus.QuotientExamples

/-! Check proofs generated from source goals alone. -/
open ProofSTT.Foundation.Universe Calculus Calculus.Examples ExampleQuotient

def a := E.singleton .nil
def zero := E.point .nil
def aliasFor (x : E) := E.apply 2 (.lam 2 (.sort 1) (.var 0)) x
def ali := aliasFor a
def v := E.var 0
def id0 := E.lam 1 a v
def double := E.apply 1 id0 (.apply 1 id0 zero)
def positiveCases : List (String × Nat × Judgment) := [
  ("proofId",0,.typed (idTerm 0) (idType 0)),
  ("dataId",1,.typed (idTerm 1) (idType 1)),
  ("apply",1,.typed (.apply 1 (.apply 1 (idTerm 1) a) zero) a),
  ("beta",0,.convert double zero),("eta",0,.convert (.lam 1 a (.apply 1 id0.shift v)) id0),
  ("fst",0,.convert (.fst (.pair zero double)) zero),
  ("snd",0,.convert (.snd (.pair double zero)) zero),
  ("pairEta",0,.convert (.pair (.fst (.pair zero zero)) (.snd (.pair zero zero))) (.pair zero zero)),
  ("convert",1,.typed zero ali), ("convertBack",1,.convert ali a),
  ("under",1,.convert (.pi 1 (.sort 1) (aliasFor v)) (.pi 1 (.sort 1) v)),
  ("sigma",1,.convert (.sigma (.sort 1) (aliasFor v)) (.sigma (.sort 1) v)),
  ("proofUnder",0,.convert (.pi 0 carrier (.equal double zero)) (.pi 0 carrier (.equal zero zero))),
  ("identityProof",0,.typed .trivial (.equal zero double)),
  ("quotient",0,.convert (.descend code result) result),
  ("quotientType",0,.typed (.descend code result) target),
  ("collapse",0,.convert (.collapse a result) result),
  ("collapseType",0,.typed (.collapse a result) target),
  ("constant",0,.constant a result),
  ("proofPair",0,.typed (.pair .trivial .trivial) (.sigma (.equal zero zero) (.equal zero zero)))]

def negativeCases : List (String × Nat × Judgment) := [
  ("fail",0,.typed .trivial .void),
  ("badRef",0,.convert (.lam 0 a (.var 1)) (.lam 0 a (.var 1))),
  ("badTag",0,.convert (.apply 0 id0 zero) zero),
  ("badType",0,.typed zero (.singleton (.atom "ok"))),
  ("noSize",0,.typed zero ali),
  ("badLift",0,.convert (.descend code v) yes)]

example (ρ : Env) : ¬holds ρ (Quotients.respects carrier.el relation.el (.var 0)) :=
  ExampleQuotient.no_identity ρ

example (rs : List Rule) : (Certificate.mk [] ProofSTT.Foundation.Omega.Term.truth
    (Quotients.respects carrier.el relation.el (.var 0)) rs).check = false :=
  ExampleQuotient.reject rs

def main : IO Unit := do
  for (n,h,s) in positiveCases do
    let some c := Auto.certificate h 24 s | throw <| IO.userError s!"unresolved {n}"
    unless c.check && c.rhs == s.claim && c.levels.length == h do
      throw <| IO.userError s!"incorrect conversion {n}"
    if let .typed x a := s then
      let some (_,j,u) := Auto.certify h 24 x a | throw <| IO.userError s!"missing type for {n}"
      unless u.check && u.rhs == (Judgment.form a j).claim do
        throw <| IO.userError s!"incorrect formation for {n}"
  for (n,h,s) in negativeCases do
    if (Auto.certificate h 24 s).isSome then throw <| IO.userError s!"unexpected proof of {n}"
  if (Auto.certificate 1 1 (.typed zero ali)).isSome then
    throw <| IO.userError "insufficient search depth"
  let name := Auto.Rewrite.ofDeriv ExampleQuotient.identified
  let reverse := Auto.Rewrite.ofDeriv (Deriv.symm ExampleQuotient.identified)
  let nested := Judgment.convert (.equal name.lhs name.lhs) (.equal name.rhs name.rhs)
  let some proof := Auto.certificate 0 12 nested [name]
    | throw <| IO.userError "theorem rewriting failed"
  unless proof.check && proof.rhs == nested.claim do
    throw <| IO.userError "incorrect rewrite certificate"
  let invalid := {name with rhs := .void}
  if (Auto.certificate 0 12 (.convert name.lhs .void) [invalid]).isSome then
    throw <| IO.userError "equation conclusion was changed"
  if (Auto.certificate 0 12 (.convert name.lhs zero) [name,reverse]).isSome then
    throw <| IO.userError "cyclic equations justified an unrelated conversion"
  let openRule : Auto.Rewrite := ⟨v,.core (.var 0),[.order .both,.derived (.internal (.var 0) (.var 0)),
    .order .refl,.derived (.internal (.var 0) (.var 0)),.order .refl]⟩
  let binder := Judgment.convert (.sigma a v) (.sigma a (.core (.var 0)))
  let some under := Auto.certificate 0 10 binder [openRule]
    | throw <| IO.userError "contextual equation failed to replay"
  unless under.check && under.rhs == binder.claim do
    throw <| IO.userError "wrong equation under binder"
  if (Auto.certificate 0 10 (.convert openRule.lhs openRule.rhs) [openRule]).isSome then
    throw <| IO.userError "open equation escaped its context"
  IO.println s!"Conversion checked {positiveCases.length} successes and {negativeCases.length} unresolved cases."
