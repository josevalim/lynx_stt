import ProofSTT.Foundation.Universe.Indexed.Exact
import ProofSTT.Foundation.Universe.Calculus.Families

/-! A declared family used as the argument of a dependent
source function. All of these examples use the first data universe
and require no large-universe assumptions in the header. -/
namespace ProofSTT.Foundation.Universe.Indexed.Vectors.Source
open Omega (Term typed)
open Omega.Term (truth eqv)
open Universe.Examples
universe u
open Calculus (E Deriv Declared Equations context)

/-- The same signature evidence now locates the family in U₀. -/
def internal : Rule → Script
  | .formation _ r => [.formation (inner 0) r]
  | .naming .outer => Universe.Examples.closed 0
  | r => [r]

def declaration : Declared 0 [] 0 vec :=
  ⟨valid_vec,⟨signatureProof.flatMap internal,by decide +kernel⟩⟩

abbrev Claim (t : Term) := Fact 0 (context 0 []) t

def packetProof : Claim (typed packet next.fields) := ⟨packetIntro,by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def tailProof : Claim (typed tailMap ((next.kids vec.all).inst packet)) :=
  ⟨tailIntro,by decide +kernel⟩

def constructor := declaration.intro (k := next) (by simp [vec]) packetProof tailProof
def vector := declaration.signature.forget
  (declaration.signature.intro (k := next) (by simp [vec]) packetProof tailProof)

def motive : Fact 1 (Omega.Check.extend (context 0 []) (E.code vec.all).el)
    (Sorts.hasSort numbers 1) :=
  ⟨.formation (inner 0) .naturals :: Universe.Examples.closed 0,by decide +kernel⟩

def zeroStep : Claim (vec.stepGoal numbers branches zero) :=
  ⟨universal (universal (universal num0)),by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def nextStep : Claim (vec.stepGoal numbers branches next) :=
  ⟨universal (universal (universal (successor previous recursiveResult))),by decide +kernel⟩

def equations : Equations 0 [] 0 0 vec numbers branches := by
  refine ⟨declaration,by decide +kernel,motive,?_⟩
  intro k w
  by_cases e : k = zero
  · rw [e]; exact zeroStep
  · have l : k = next := by simpa [vec,e] using w
    rw [l]; exact nextStep

def lengthFn := E.core (vec.recursor branches)
def call := E.apply 1 lengthFn (.core singleton)

def function : Deriv 0 [] (.typed lengthFn (.pi 1 (E.code vec.all) (E.code numbers))) :=
  equations.function

def application : Deriv 0 [] (.typed call (E.code numbers)) := by
  have v := equations.apply vector
  have e : (E.code numbers).inst (.core singleton) = E.code numbers := by
    change E.core (.box (numbers.bind _)) = _
    rw [Omega.Term.bind_closed numbers_valid]
    rfl
  rw [← e]
  exact v

def equation : Deriv 0 [] (.convert call (.core (vec.computeRHS branches next packet tailMap))) :=
  equations.beta (k := next) (by simp [vec]) packetProof tailProof

theorem computed (ρ : Env.{u}) : eval ρ call.term = Ty.one (num 1) :=
  let v := (equations.compute vector).closed ground ρ
  ((holds_eqv ..).mp v).trans (one_result ρ)

end ProofSTT.Foundation.Universe.Indexed.Vectors.Source
