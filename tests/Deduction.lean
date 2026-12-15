import ProofSTT.Foundation.Hierarchy

/-! Run source derivations through the *executable* ranked checker
as well as using the uniform compiler correctness theorem. -/
open ProofSTT.Foundation.Hierarchy Higher

namespace TestDeduction

def smallProofs : List Certificate :=
  let ty := Kind.fn predicate predicate
  let q : Form [] .prop := .implies .absurd .absurd
  let idQ : Deduction [] q := .intro (.hyp 0 rfl)
  let dbl : Deduction [] (.implies (.implies q .absurd) .absurd) :=
    .intro (.mp (.hyp 0 rfl) (.intro (.hyp 0 rfl)))
  let bottom : Deduction [] (.implies .absurd q) := .intro (.explosion q (.hyp 0 rfl))
  let x : Form [.num] .num := .var .here
  let y : Form [.num] .num := .num 2
  let xy := Form.equal (.succ x) (.succ y)
  let h : Deduction [xy] xy := .hyp 0 rfl
  let inj : Deduction [xy] (.equal x y) := .injective h
  let fnProof : Deduction [] (identityLaw ty) := .allI (.beta (.var .here) (.var .here))
  let etaProof : Deduction [] (etaLaw predicate .prop) := .allI (.eta (.var .here))
  [idQ.certificate,dbl.classical.certificate,bottom.certificate,
    inj.close.certificate,(Deduction.zeroNe x (ps := [])).close.certificate,
    (Deduction.numeral (Γ := []) (ps := []) 2).certificate,
    fnProof.certificate,etaProof.certificate,
    (Deduction.funExtProof predicate predicate).certificate,
    (Deduction.zeroMul x (ps := [])).close.certificate,
    (Deduction.succMul x y (ps := [])).close.certificate]

def arithmetic : List Certificate := [
  (Peano.plusClosed (Scoped.nil [])).certificate,
  (Peano.timesClosed (Scoped.nil [])).certificate]

theorem openTest {Γ} {ps : Hypotheses Γ} {p} (d : Deduction ps p) :
    d.close.certificate.check := d.close.accepted

end TestDeduction

def main : IO Unit := do
  let tests := TestDeduction.smallProofs ++ TestDeduction.arithmetic ++
    Deduction.examples.map (·.value)
  for c in tests do
    unless c.check do throw (IO.userError "failed higher-order proof")
    if ({ c with proof := [] } : Certificate).check then
      throw (IO.userError "accepted an empty proof")
  IO.println s!"Higher-order compiler verified {tests.length} proof streams."
