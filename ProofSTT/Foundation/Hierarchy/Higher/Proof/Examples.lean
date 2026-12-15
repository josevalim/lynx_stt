import ProofSTT.Foundation.Hierarchy.Higher.Proof.Equations
import ProofSTT.Foundation.Hierarchy.Higher.Examples

/-! Portable universally quantified recursion equations. -/
namespace ProofSTT.Foundation.Hierarchy.Higher.Peano
open Term Derivation

def additionZero : Form [] .prop :=
  .every .num (.equal (.plus (.num 0) (.var .here)) (.var .here))
def productZero : Form [] .prop :=
  .every .num (.equal (.times (.num 0) (.var .here)) (.num 0))
def additionStep : Form [] .prop :=
  let x : Form [.num,.num] .num := .var (.next .here)
  let y : Form [.num,.num] .num := .var .here
  .every .num (.every .num (.equal (.plus (.succ x) y) (.succ (.plus x y))))
def productStep : Form [] .prop :=
  let x : Form [.num,.num] .num := .var (.next .here)
  let y : Form [.num,.num] .num := .var .here
  .every .num (.every .num (.equal (.times (.succ x) y) (.plus y (.times x y))))

private abbrev nctx := extend [] 0 numbers
private abbrev twoCtx := extend nctx 0 numbers
private theorem freshScope : Scoped [0] nctx := (Scoped.nil []).extend (Kind.num.sorted [])
private theorem bothScope : Scoped [0,0] twoCtx := freshScope.extend (Kind.num.sorted [0])
private def previous : Proof [0,0] twoCtx (single 0 (.var 1)) := hyp bothScope 2

def addBase : Proof [] [] additionZero.statement := universal (zeroAdd (fresh freshScope))
def mulBase : Proof [] [] productZero.statement := universal (zeroMul (fresh freshScope))
def addStep : Proof [] [] additionStep.statement :=
  universal (universal (succAdd previous (fresh bothScope)))
def mulStep : Proof [] [] productStep.statement :=
  universal (universal (succMul previous (fresh bothScope)))

def examples : List Examples.Checked := [
  ⟨"addBase",addBase.certificate,addBase.accepted⟩,
  ⟨"mulBase",mulBase.certificate,mulBase.accepted⟩,
  ⟨"addStep",addStep.certificate,addStep.accepted⟩,
  ⟨"mulStep",mulStep.certificate,mulStep.accepted⟩]

end ProofSTT.Foundation.Hierarchy.Higher.Peano
