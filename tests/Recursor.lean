import ProofSTT.Foundation.Hierarchy

/-! Dependent computation and its equations, including higher codomains.
All examples are replayed from their generated instruction streams. -/
namespace TestRecursor
open ProofSTT.Foundation.Hierarchy Term Derivation Higher Higher.Peano Recursor

example (j : Nat) (z s : Term) : (Recursor.layer j z s).positive :=
  Recursor.positive j z s

example (ρ : Assignment) (j : Nat) (z s : Term) :
    eval ρ (rank j) (Recursor.graph j z s) = rows ρ j z s := eval_graph ..

example (ρ : Assignment) (j : Nat) (b z s : Term) (d : Data ρ j b z s) :
    ∃ f, Solution ρ j z s f ∧ (∀ n, fiberAt ρ j b n (f n)) ∧
      ∀ g, Solution ρ j z s g → f = g := by
  obtain ⟨f,h,m⟩ := solve d
  exact ⟨f,h,m,fun _ => unique_solution h⟩

example (ρ : Assignment) :
    eval ρ 0 (compute 0 .bot (.var 0) truth) = ProofSTT.Ty.empty :=
  eval_compute (n := 0) rfl

example (ρ : Assignment) (i : Nat) (a : Term) (n : Nat) :
    eval ρ i (Vectors.vec i a (.lit (number n))) = Vectors.lengthAt i (eval ρ i a) n :=
  Vectors.eval_vec (m := n) rfl

example (ρ : Assignment) (a : Term) :
    eval ρ 0 (Vectors.forget a) = ProofSTT.lists (eval ρ 0 a) :=
  Vectors.all_lengths ρ a

open Tarski in
def first := Has.natZero (b := .var 0) (Has.lit Telescope.ok .nil) Recursor.Demo.stepSource
open Tarski in
def second := Has.natSucc (b := .var 0) (Has.lit Telescope.ok .nil) Recursor.Demo.stepSource
  (Has.atZero Telescope.ok)

example : ¬ (Recursor.nextRows 1 (.var 0) truth (.var 1)).valid [0] 1 := by decide
example : (Vectors.codes 2 (.var 0)).valid [2] 4 := Vectors.valid_codes (valid_here ..)

def more : List Certificate := [
  Demo.zeroLaw.certificate,Demo.succLaw.certificate,Demo.identitySource.certificate,
  first.certificate,second.certificate,(Vectors.sequenceProof 1).certificate,
  (Vectors.zeroProof 2).certificate,(Vectors.successorProof 1).certificate]

end TestRecursor

def main : IO Unit := do
  let tests := TestRecursor.more
  for c in tests do
    unless c.check do throw (IO.userError "failed recursion certificate")
    if ({ c with proof := c.proof.drop 1 } : ProofSTT.Foundation.Hierarchy.Certificate).check then
      throw (IO.userError "accepted truncated recursion certificate")
  IO.println s!"{tests.length} dependent recursion proofs replayed."
