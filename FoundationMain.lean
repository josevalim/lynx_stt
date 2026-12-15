import Lean
import ProofSTT.Foundation
import ProofSTT.Algebra.Sharing

open Lean ProofSTT ProofSTT.Foundation

deriving instance ToJson, FromJson for ProofSTT.Expr, ProofSTT.Val, Foundation.Result, Foundation.T, Foundation.Plan,
  Foundation.Safety, Foundation.Order,
  Foundation.Binder, Foundation.Call, Foundation.Rule, Foundation.Certificate
deriving instance ToJson, FromJson for Algebra.T, Algebra.Annotation, Algebra.Program, Algebra.Pattern,
  Algebra.Dependent.Term, Algebra.Dependent.Fact, Algebra.Rule, Algebra.Certificate, Algebra.Bundle,
  Foundation.Bundle
deriving instance ToJson, FromJson for Hierarchy.Term, Hierarchy.Order, Hierarchy.Binder,
  Hierarchy.Bridge, Hierarchy.Calculation, Hierarchy.MapRule, Hierarchy.PairRule, Hierarchy.Rule, Hierarchy.Certificate,
  Hierarchy.Packed
deriving instance ToJson, FromJson for Omega.Term, Omega.Check.Order, Omega.Check.Binder,
  Omega.Check.Derived, Omega.Check.Universe, Omega.Check.MapRule, Omega.Check.Bridge,
  Omega.Check.Presentation,
  Omega.Rule, Omega.Certificate, Omega.Envelope

deriving instance ToJson, FromJson for Foundation.Universe.Check.Naming,
  Foundation.Universe.Check.Formation, Foundation.Universe.Check.Data, Foundation.Universe.Check.Tree,
  Foundation.Universe.Check.Classes,
  Foundation.Universe.Indexed.Constructor, Foundation.Universe.Indexed.Decl,
  Foundation.Universe.Indexed.Branch, Foundation.Universe.Check.FamilyRule,
  Foundation.Universe.Check.Reflection, Foundation.Universe.Check.Layer,
  Foundation.Universe.Check.Presentation, Foundation.Universe.Check.Execution,
  Foundation.Universe.Check.Import, Foundation.Universe.Rule,
  Foundation.Universe.Certificate, Foundation.Universe.Envelope

deriving instance ToJson, FromJson for Foundation.Universe.Calculus.E,
  Foundation.Universe.Calculus.Judgment, Foundation.Universe.Calculus.Auto.Rewrite

namespace FoundationCLI

structure Query where
  height : Nat
  fuel : Nat
  goal : Foundation.Universe.Calculus.Judgment
  equations : List Foundation.Universe.Calculus.Auto.Rewrite
  deriving ToJson, FromJson

def Query.derive (q : Query) (formation : Bool) : Option Foundation.Universe.Certificate := do
  if formation then
    let .typed x a := q.goal | none
    let d ← (Foundation.Universe.Calculus.Auto.search q.height q.fuel q.equations).check [] x a
    return d.typeCert
  Foundation.Universe.Calculus.Auto.certificate q.height q.fuel q.goal q.equations

def exactDecode {α} [ToJson α] [FromJson α] (j : Json) : Except String α := do
  let c : α ← fromJson? j
  unless toJson c == j do throw "unexpected or lossy fields"
  return c

def decodeQuery (j : Json) : Except String Query := do
  let .obj _ := j | throw "expected a query object"
  if (j.getObjVal? "equations").isOk then exactDecode j
  else exactDecode (j.setObjVal! "equations" (.arr #[]))

def decode (s : String) (legacy : Bool) : Except String Foundation.Bundle := do
  let j ← Json.parse s
  if legacy then
    if (j.getObjVal? "nodes").isOk then
      let b : Algebra.Bundle ← exactDecode j
      let some c := b.expand | throw "invalid type reference"
      return Bundle.transfer c
    let c : Algebra.Certificate ← exactDecode j
    return Bundle.transfer c
  exactDecode j

def decodeLevels (j : Json) : Except String Hierarchy.Certificate := do
  if (j.getObjVal? "nodes").isOk then
    let b : Hierarchy.Packed ← exactDecode j
    let some c := b.expand | throw "invalid ranked type reference"
    return c
  exactDecode j

def verify (s : String) (mode : List String) : Except String Bool := do
  if mode.contains "--universes" then
    let envelope : Foundation.Universe.Envelope ← exactDecode (← Json.parse s)
    return envelope.universes.check
  if mode.contains "--omega" then
    let envelope : Omega.Envelope ← exactDecode (← Json.parse s)
    return envelope.omega.check
  if mode.contains "--levels" then
    let c ← decodeLevels (← Json.parse s)
    return c.check
  return (← decode s (mode.contains "--legacy")).check

def checkInput (s : String) (mode : List String) : IO UInt32 := do
  match verify s mode with
  | .error msg =>
    IO.eprintln s!"invalid certificate format: {msg}"
    return 2
  | .ok ok =>
    if ok then
      IO.println "accepted"
      return 0
    IO.println "rejected"
    return 1

end FoundationCLI

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--derive","--universes"] | ["--derive","--universes","--type"] =>
    let s ← (← IO.getStdin).readToEnd
    match (Json.parse s).bind FoundationCLI.decodeQuery with
    | .error msg =>
      IO.eprintln s!"invalid source query: {msg}"
      return 2
    | .ok q =>
      let some result := q.derive (args.contains "--type") | IO.eprintln "unresolved"; return 1
      unless result.check do IO.eprintln "proof generation error"; return 1
      IO.println (toJson (Foundation.Universe.Envelope.mk result)).compress
      return 0
  | ["--reflect"] | ["--reflect","--legacy"] =>
    let s ← (← IO.getStdin).readToEnd
    match FoundationCLI.decode s (args.contains "--legacy") with
    | .error msg =>
      IO.eprintln s!"invalid certificate format: {msg}"
      return 2
    | .ok b =>
      let some result := Foundation.Universe.Certificate.reflect b | IO.eprintln "rejected"; return 1
      IO.println (toJson (Foundation.Universe.Envelope.mk result)).compress
      return 0
  | ["--without-boxes","--universes"] =>
    let s ← (← IO.getStdin).readToEnd
    let j := do
      let z ← Json.parse s
      FoundationCLI.exactDecode (α := Foundation.Universe.Envelope) z
    match j with
    | .error msg =>
      IO.eprintln s!"invalid certificate format: {msg}"
      return 2
    | .ok c =>
      unless c.universes.check do IO.eprintln "rejected"; return 1
      IO.println (toJson (Foundation.Universe.Envelope.mk c.universes.hide)).compress
      return 0
  | ["--without-boxes"] =>
    let s ← (← IO.getStdin).readToEnd
    let j := do
      let z ← Json.parse s
      FoundationCLI.exactDecode (α := Omega.Envelope) z
    match j with
    | .error msg =>
      IO.eprintln s!"invalid certificate format: {msg}"
      return 2
    | .ok c =>
      unless c.omega.check do IO.eprintln "rejected"; return 1
      IO.println (toJson (Omega.Envelope.mk c.omega.hide)).compress
      return 0
  | ["--plain-total"] | ["--constant-body"] | ["--constant-body","--legacy"] =>
    let s ← (← IO.getStdin).readToEnd
    match FoundationCLI.decode s (args.contains "--legacy") with
    | .error msg =>
      IO.eprintln s!"invalid certificate format: {msg}"
      return 2
    | .ok b =>
      let convert := if args.contains "--plain-total" then
        Boundary.Visibility.Compiler.convert else Boundary.reduce
      let some result := convert b | IO.eprintln "rejected"; return 1
      IO.println (toJson result).compress
      return 0
  | [] | ["--legacy"] | ["--levels"] | ["--omega"] | ["--universes"] =>
    FoundationCLI.checkInput (← (← IO.getStdin).readToEnd) args
  | ["--batch"] | ["--batch","--legacy"] | ["--batch","--levels"] | ["--batch","--omega"] |
      ["--batch","--universes"] =>
    let input ← IO.getStdin
    repeat
      let line ← input.getLine
      if line.isEmpty then break
      if line != "\n" then
        match FoundationCLI.verify line args with
        | .ok ok => IO.println (if ok then "accepted" else "rejected")
        | .error _ => IO.println "invalid"
    return 0
  | ["--list"] =>
    for c in Foundation.Examples.examples do IO.println c.name
    return 0
  | ["--list","--universes"] =>
    for c in Foundation.Universe.Examples.scripts do IO.println c.1
    return 0
  | ["--example",name,"--universes"] =>
    if let some c := Foundation.Universe.Examples.scripts.find? (·.1 == name) then
      IO.println (toJson (Foundation.Universe.Envelope.mk c.2)).compress
      return 0
    IO.eprintln "unknown universe example"
    return 2
  | ["--list","--omega"] =>
    for c in Omega.Examples.examples do IO.println c.name
    return 0
  | ["--example",name,"--omega"] =>
    if let some c := Omega.Examples.examples.find? (·.name == name) then
      IO.println (toJson (Omega.Envelope.mk c.value)).compress
      return 0
    IO.eprintln "unknown limit example"
    return 2
  | ["--list","--levels"] =>
    for c in Hierarchy.examples do IO.println c.name
    return 0
  | ["--example",name,"--levels"] | ["--example",name,"--levels","--shared"] =>
    if let some c := Hierarchy.examples.find? (·.name == name) then
      let j := if args.contains "--shared" then toJson (Hierarchy.Packed.pack c.value)
        else toJson c.value
      IO.println j.compress
      return 0
    IO.eprintln "unknown ranked example"
    return 2
  | ["--example",name] =>
    if let some c := Foundation.Examples.examples.find? (·.name == name) then
      IO.println (toJson c.value).compress
      return 0
    IO.eprintln "unknown example"
    return 2
  | _ =>
    IO.eprintln "usage: foundation [--list | --example NAME | --batch] [--levels [--shared] | --omega | --universes] or foundation --without-boxes [--universes] or foundation --derive --universes [--type] or foundation --plain-total or foundation [--batch | --constant-body | --reflect] [--legacy]"
    return 2
