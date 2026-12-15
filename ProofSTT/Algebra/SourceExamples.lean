import ProofSTT.Algebra.Translation
import ProofSTT.Algebra.Proofs
import ProofSTT.Algebra.Cantor

namespace ProofSTT.Algebra.Source

def any : F := .compl .empty
def identity : Term := .lam (.var 0)
def identityType : F := .pi any (.singleton (.var 0))
def identityProof : List Rule :=
  let f := T.lam (.var 0)
  [.exR f,.both,.both,.literal f,.reflect f f,.refl,
    .reflect f (T.pi T.top (.var 0)),.allR,.into,.left,.identity,.refl]

def identityCert := request [] identity identityType identityProof

theorem identity_checked : identityCert.check = true := by decide +kernel

theorem identity_hasType : HasType [] identity identityType :=
  request_sound identity_checked

def twin : Term := .pair (.var 0) (.var 0)
def twinType : F := .sigma any (.singleton (.var 0))
def twinProof : List Rule :=
  let x := T.var 0
  let p := T.prod x x
  let s := T.sigma T.top (.var 0)
  [.allR,.intro,.exR p,.both,.both,.paired x x,.bool 40,.bool 40,
    .reflect p p,.refl,.reflect p s,.exR x,.both,
    .trans T.top,.bool 4,.hyp 0,.refl]

def twinCert := request [any] twin twinType twinProof

theorem twin_checked : twinCert.check = true := by decide +kernel

theorem twin_hasType : HasType [any] twin twinType :=
  request_sound twin_checked

/-- An empty graph of results satisfies any postcondition by inclusion.
The compiled judgment additionally requires that a result exist. -/
theorem error_cannot_type (a : F) (rs : List Rule) :
    (request [] (.app .nil .nil) a rs).check = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨_,⟨_,_,rfl,rfl,⟨n,k⟩⟩,_⟩ := request_sound h (fun _ => Ty.empty) [] trivial
  cases n <;> contradiction

end ProofSTT.Algebra.Source
