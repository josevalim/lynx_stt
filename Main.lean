import Lean
import ProofSTT

open Lean ProofSTT ProofSTT.Portable

deriving instance ToJson, FromJson for ProofSTT.Expr, Code, Portable.Sub, Deriv,
  Equations.Term, Equations.Cert, Sentence, Deduction

inductive Request where
  | program (expr : ProofSTT.Expr) (claim : Code) (proof : Deriv)
  | inclusion (lhs rhs : Code) (proof : Portable.Sub)
  | deduction (claim : Sentence) (proof : Deduction)
  | equation (lhs rhs : Equations.Term) (proof : Equations.Cert)
  deriving ToJson, FromJson

def Request.check : Request → Bool
  | .program e t p => p.check [] e t
  | .inclusion a b p => p.check a b
  | .deduction a p => p.check [] a
  | .equation a b p => Equations.check p none a b

def Request.valid : Request → Prop
  | .program e t _ => ∀ M, (Cmd.eval [] e).Has (t.den M)
  | .inclusion a b _ => ∀ M, Ty.sub (a.den M) (b.den M)
  | .deduction a _ => ∀ M v, a.den M v
  | .equation a b _ => ∀ ρ, a.eval ρ = b.eval ρ

theorem Request.sound (r : Request) (ok : r.check = true) : r.valid := by
  cases r with
  | program _ _ _ => exact Deriv.sound ok
  | inclusion _ _ _ => exact fun M => Portable.Sub.sound (M := M) ok
  | deduction _ _ => exact Deduction.sound ok
  | equation _ _ _ => exact fun ρ => Equations.sound ok ρ trivial

def parseRequest (s : String) : Except String Request := do
  let j ← Json.parse s
  let r : Request ← fromJson? j
  unless toJson r == j do throw "unexpected or lossy certificate fields"
  return r

def exampleRequest : String → Option Request
  | "map" => some (.program Programs.map mapClaim mapProof)
  | "dependent" => some (.program applied (.atom "kept") appliedProof)
  | "lists" => some (.inclusion (.list (.param 0)) (.list .top) (listSub .top))
  | "mixed" => some (.deduction mixedClaim mixedProof)
  | "compose" => some (.deduction composeClaim composeProof)
  | "twice" => some (.program twice twiceClaim twiceProof)
  | "family" => some (.program Portable.pack packClaim packProof)
  | "poly" => some (.program Programs.identity endo polyId)
  | "hidden" => some (.inclusion (.cell .nil (.atom "ok")) hiddenPair hide)
  | "exclude" => some (.deduction (.incl endo (.neg (.arr .nil (.atom "wrong"))))
      (.inclusion excludeWrong))
  | "assoc" => some (.equation Equations.lhs Equations.rhs Equations.assoc)
  | _ => none

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    let s ← (← IO.getStdin).readToEnd
    match parseRequest s with
    | .error msg =>
      IO.eprintln s!"invalid certificate format: {msg}"
      return 2
    | .ok r =>
      if r.check then
        IO.println "accepted"
        return 0
      else
        IO.println "rejected"
        return 1
  | ["--example",name] =>
    if let some r := exampleRequest name then
      IO.println (toJson r).pretty
      return 0
    IO.eprintln "unknown example"
    return 2
  | _ =>
    IO.eprintln "usage: proofstt [--example map|dependent|lists|assoc|compose|mixed|family|poly|twice|hidden|exclude] (reads JSON from stdin)"
    return 2
