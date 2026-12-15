import ProofSTT.Foundation.Hierarchy

/-! Proof substitution and first-class type codes must work when the
streams are replayed by the executable, including under new binders. -/
open ProofSTT.Foundation.Hierarchy Tarski

namespace TestTarski
open Term Demo

example {i a t} (d : Has .nil i t a) (ρ : Assignment) :
    ∃ z, eval ρ i t.compile = ProofSTT.Ty.one z ∧ eval ρ i a.compile z := d.sound ρ

example {i t} (u : Has .nil i t .bot) : False := by
  obtain ⟨_,_,h⟩ := u.sound zero
  exact h

example {i j} (h : i ≠ j) : ¬Telescope.nil.Form (j+1) (.univ i) := by
  intro v
  change (universeOf i).valid [] (j+1) = true at v
  simp [universeOf,ex,valid] at v
  exact h v

example : ¬Telescope.nil.Form 0 (.code .unit) := by decide
example : ¬Telescope.nil.Form 2 (.arr .bot .bot) := by decide
example : ¬Telescope.nil.Form 0 (.var 0) := by decide

def script (c : Examples.Checked) :=
  let q : Derivation [] [] c.value.level c.value.lhs c.value.rhs := ⟨c.value.proof,c.accepted⟩
  let d := q.weaken (j := 2) (d := universeOf 1) (valid_universe _ _)
  d.reflect.universal.certificate

def more : List Certificate :=
  let x := point 0
  let f := Has.lam x
  let s := (formed 0)
  let t := Has.lit Telescope.ok .nil
  let a := Has.code Telescope.ok (a := .unit) rfl (i := 0)
  let b := Has.beta f a
  let p := Has.pack t
  let eq := Has.refl (pointOk 0) (a := E.app 0 0 (idTerm 0).up (.var 0))
    (i := 0) (by rfl)
  let e := Has.betaFst a t
  [specializedPoint.certificate, (idAt 0 (a := .unit) rfl).certificate,
   (Has.universeCode Telescope.ok 1).certificate,
   (Has.piCode (well 0) s x.valid.2.2).certificate,
   (Has.sigmaCode (well 0) s x.valid.2.2).certificate,
   ((setVar 0).promoteCode 2).certificate,
   (Has.weaken f s).certificate,
   (Has.weaken (setVar 0) s).certificate,
   (Has.eta s f).certificate, (Has.funExt f f eq).certificate,
   p.get.certificate, p.typeOf.certificate, p.etaPair.certificate,
   e.certificate,t.getValue.certificate,t.getType.certificate,
   (t.raise 2).lower.certificate,(t.raise 1).upDown.certificate,
   (Has.backSend 1 Telescope.ok (i := 0) (a := .unit) rfl).certificate,
   (Has.subst (setVar 0) a).certificate,b.certificate]

end TestTarski

def main : IO Unit := do
  let tests := TestTarski.more ++ ProofSTT.Foundation.Hierarchy.examples.map TestTarski.script
  for c in tests do
    unless c.check do throw (IO.userError "failed a Tarski or proof substitution example")
    if ({c with proof := []} : Certificate).check then
      throw (IO.userError "missing evidence accepted")
  IO.println s!"Checked {tests.length} dependent and reindexed proofs."
