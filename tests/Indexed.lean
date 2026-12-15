import ProofSTT.Algebra

namespace ProofSTT.Algebra
open T Ty Recursion Indexed Indexed.Alternating

example (n : Nat) (ρ : Model) :
    (atIndex block "odd" (numeral (2*n+1))).den ρ (chain (2*n+1)) :=
  (at_iff ..).mpr ⟨odd n,rfl⟩

example (n : Nat) (ρ : Model) (x : Val) :
    ¬ (atIndex block "even" (numeral (2*n+1))).den ρ x := by
  intro h
  have e := ((at_iff ..).mp h).1
  rw [odd] at e
  contradiction

example (n : Nat) (ρ : Model) (v : Val) :
    count.graph.den ρ (.cons (chain n) v) ↔ v = encode n :=
  count_correct ρ (owner n) n _ _ ((at_iff ..).mpr ⟨rfl,rfl⟩)

example : covers block countArms := count_covered
example : covers block countArms.tail = false := by decide
example : covers block (countArms ++ countArms) = false := by decide
example : covers block (⟨("odd","zero"),.pure .nil⟩::countArms) = false := by decide
example : Indexed.check 0 (base::block) = false := by decide
example : Indexed.check 0 [⟨"even","bad",.neg (select (.var 0) "even" .nil)⟩] = false :=
  by decide

def loop := Plan.jump .input
example : loop.structural = false := by decide
example : (Plan.down []).structural = false := by decide
example (x : Val) : ¬ loop.Terminates x := by
  rintro ⟨_,n,e⟩
  induction n with
  | zero => contradiction
  | succ n ih => exact ih e

example (x : Val) (c : Certificate) (ρ : Model) (a : T) (h : a.den ρ x) :
    loop.verify a c = false := by
  have no (n : Nat) (y : Val) : loop.run n x ≠ some y := by
    induction n with
    | zero => intro k; contradiction
    | succ _ i => exact i
  cases eq : loop.verify a c with
  | false => rfl
  | true =>
    obtain ⟨y,n,e⟩ := Plan.verify_sound eq ρ h
    exact (no n y e).elim

-- Both recursive equations are sound. Only one program has a proof of
-- termination on nonempty inputs.
example : loop.unfoldProof.certificate.check = true := loop.unfold_checked
example : Transfer.transfer.verify Transfer.inputs Transfer.certificate := Transfer.verified
example : Transfer.transfer.structural = false := Transfer.needsProof
example (xs : List Val) (v : Val) : Transfer.transfer.Terminates (.cons (Program.encodeList xs) v) :=
  Transfer.total xs v

#guard (Bundle.pack indexCert).check
#guard (Bundle.pack (Plan.certificate decreases)).check
#guard (Bundle.pack count.unfoldProof.certificate).check
#guard (Bundle.pack Transfer.certificate).check
#guard (Bundle.pack Transfer.transfer.unfoldProof.certificate).check
#guard !(loop.verify Transfer.inputs Transfer.certificate)

end ProofSTT.Algebra
