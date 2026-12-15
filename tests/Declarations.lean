import ProofSTT.Foundation.Universe.Indexed.Source
import ProofSTT.Foundation.Universe.Indexed.Fan
import ProofSTT.Foundation.Universe.Indexed.Proof
import ProofSTT.Foundation.Universe.Calculus.Auto.Search

/-! Indexed declaration regressions. The length function is computed
from recursive results and the exact inhabitants are known at each index. -/
open ProofSTT.Foundation ProofSTT.Foundation.Universe
open ProofSTT.Ty
open Omega (Term typed)
open Omega.Term (truth eqv single)
open Indexed
open Calculus
namespace DeclarationTests
abbrev V := Indexed.Vectors.vec
abbrev z := Indexed.Vectors.zero
abbrev c := Indexed.Vectors.next
universe u

example (d : Decl) (n) (s : d.valid n) : d.all.valid n := Decl.valid_all s

example (d : Decl) (bs) (k) (n) (s : d.complete n bs) (m : k ∈ d.constructors) :
    ∃ b ∈ bs, b.tag = k.tag ∧ chooseBranch bs k.tag = b.rhs ∧ b.rhs.valid (n+3) :=
  Decl.branch s m

example (ρ : Env.{u}) (d : Decl) :
    MonotoneAt ρ (layerTy d.labels d.ports d.filter) := monotone ρ _ _ _

example (ρ : Env.{u}) (d : Decl) :
    eval ρ d.all = eval ρ (sumTy d.labels (args d.ports d.filter d.all)) :=
  unfold_at ..

example (ρ : Env.{u}) (i : Nat) (v) :
    eval ρ (V.atIndex (.lit (T.encode i))) v ↔
      ∃ xs : List Nat, xs.length = i ∧ v = Vectors.store xs :=
  Vectors.exact_at ρ _ i rfl v

example (ρ : Env.{u}) (i : Nat) :
    ∃ v, eval ρ (V.atIndex (.lit (T.encode i))) v :=
  ⟨_,(Vectors.exact_at ρ _ i rfl _).mpr ⟨List.replicate i 0,List.length_replicate,rfl⟩⟩

example (ρ : Env.{u}) : holds ρ Vectors.correct := Vectors.length_correct ρ
example : Vectors.Portable.certificate.rhs = Vectors.correct := rfl
example : Vectors.Portable.certificate.check := Vectors.Portable.accepted
example (ρ : Env.{u}) {A : Subset.{u}} (s : IsSmall A) :
    IsSmall (eval (push (one s.code) ρ) Fan.decl.all) := Fan.arbitrary ρ s
example (ρ : Env.{u}) : eval ρ Vectors.Source.call.term = one (num 1) :=
  Vectors.Source.computed ρ
example (rs : List Universe.Rule) :
    (Universe.Examples.theoremOf (typed Vectors.singleton (V.atIndex truth)) rs).check = false :=
  Vectors.reject rs

-- No recursive slot exists for a user to smuggle into a negative
-- field or a negative function domain.
example : ({V with constructors := [z,{c with fields := .neg (.var 0)}]} : Decl).valid 0 = false :=
  by decide +kernel
example : ({V with constructors := [z,{c with arity := .arr (.var 1) truth}]} : Decl).valid 0 = false :=
  by decide +kernel
example : ({V with constructors := [z,{c with tag := z.tag}]} : Decl).valid 0 = false :=
  by decide +kernel
example : V.complete 0 Vectors.branches := by decide +kernel
example : V.complete 0 Vectors.branches.reverse = false := by decide +kernel
example : V.complete 0 [] = false := by decide +kernel
example : V.complete 0 [⟨"nil",truth⟩,⟨"cons",.var 3⟩] = false := by decide +kernel

-- The free parameter is a code for a type of leaf labels.
abbrev fan := Fan.decl
example : fan.valid 1 := by decide +kernel
example : fan.valid 0 = false := by decide +kernel
example : fan.all.valid 1 := Decl.valid_all (by decide +kernel)
example (ρ : Env.{u}) : eval ρ fan.all = eval ρ (sumTy fan.labels (args fan.ports fan.filter fan.all)) :=
  unfold_at ..

open Indexed.Vectors.Source

def closedEquation := Auto.Rewrite.ofDeriv equation
def wrap (x : E) := E.pair (.point .nil) x
def query := Judgment.convert (wrap closedEquation.lhs) (wrap closedEquation.rhs)

def run : IO Unit := do
  for (name,c) in Vectors.examples do
    unless c.check do throw <| IO.userError s!"failed {name}"
    if ({c with proof := c.proof.dropLast} : Universe.Certificate).check then
      throw <| IO.userError s!"accepted {name} with a missing premise"
  for cert in [constructor.certificate,constructor.typeCert,function.certificate,function.typeCert,
      application.certificate,application.typeCert,equation.certificate] do
    unless cert.check do throw <| IO.userError "source declaration failed replay"
  let some proof := Auto.certificate 0 8 query [closedEquation]
    | throw <| IO.userError "missing constructor reduction"
  unless proof.rhs == query.claim && proof.check do
    throw <| IO.userError "bad reduction under a constructor"
  for es in [[],[{ closedEquation with proof := [] }],
      [{ closedEquation with proof := closedEquation.proof.dropLast }],
      [{ closedEquation with rhs := .void }]] do
    if (Auto.certificate 0 8 query es).isSome then
      throw <| IO.userError "unproved equation used"
  IO.println "Indexed signatures, exact vector lengths, source applications and equations checked."

end DeclarationTests

def main : IO Unit := DeclarationTests.run
