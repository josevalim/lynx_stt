import Lean
import ProofSTT.Algebra

open Lean ProofSTT.Algebra

deriving instance ToJson, FromJson for ProofSTT.Expr, T, Annotation, Program, Pattern,
  Dependent.Term, Dependent.Fact, Rule, Certificate, Bundle

def decodeCertificate (s : String) : Except String Certificate := do
  let j ← Json.parse s
  if (j.getObjVal? "nodes").isOk then
    let b : Bundle ← fromJson? j
    unless toJson b == j do throw "unexpected or lossy bundle fields"
    let some c := b.expand | throw "invalid type reference"
    return c
  let c : Certificate ← fromJson? j
  unless toJson c == j do throw "unexpected or lossy certificate fields"
  return c

def checkInput (s : String) : IO UInt32 := do
  match decodeCertificate s with
  | .error msg =>
    IO.eprintln s!"invalid certificate format: {msg}"
    return 2
  | .ok c =>
    if c.check then
      IO.println "accepted"
      return 0
    IO.println "rejected"
    return 1

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => checkInput (← (← IO.getStdin).readToEnd)
  | ["--batch"] =>
    let lines := (← (← IO.getStdin).readToEnd).splitOn "\n"
    for line in lines do
      if !line.isEmpty then
        match decodeCertificate line with
        | .ok c => IO.println (if c.check then "accepted" else "rejected")
        | .error _ => IO.println "invalid"
    return 0
  | ["--list"] =>
    for (name,_) in ProofSTT.Algebra.examples ++ sharedExamples do IO.println name
    return 0
  | [mode,name] =>
    unless mode = "--example" || mode = "--shared" do
      IO.eprintln "expected --example or --shared"
      return 2
    if let some c := (ProofSTT.Algebra.examples ++ sharedExamples).lookup name then
      let out := if mode = "--shared" || (sharedExamples.lookup name).isSome then
        toJson (Bundle.pack c) else toJson c
      IO.println out.compress
      return 0
    IO.eprintln "unknown example"
    return 2
  | _ =>
    IO.eprintln "usage: algebra [--list | --example NAME | --shared NAME | --batch] (reads one certificate from stdin)"
    return 2
