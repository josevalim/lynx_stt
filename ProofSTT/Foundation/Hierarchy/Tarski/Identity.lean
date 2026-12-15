import ProofSTT.Foundation.Hierarchy.Tarski.Families

/-!
Extensional, proof-irrelevant identity elimination. A motive may depend
on the second endpoint and on the equality witness itself. The witness
is forced to equal the distinguished point by its type, with explicit
singleton and inclusion proofs. The eliminator keeps the supplied
diagonal value, so its computation rule is reflexivity.
-/
namespace ProofSTT.Foundation.Hierarchy
open Term

namespace Derivation
variable {Γ : Scope} {Δ : Context} {i j : Nat} {x y p q t b : Term}

def proofUnique (u : Proof Γ Δ (typed 0 p q)) (s : Derivation Γ Δ 0 q truth) :
    Proof Γ Δ (eqv 0 truth p) :=
  let v := u.projectR.read.trans s
  reflectEq (unique (literal u.ctx .nil) u.projectL v) v

def identityUnique (u : Proof Γ Δ (typed 0 p (eqv i x y))) :
    Proof Γ Δ (eqv 0 truth p) :=
  proofUnique u (refl u.ctx u.carrier).projectL.projectL

def readIdentity (u : Proof Γ Δ (typed 0 p (eqv i x y))) : Proof Γ Δ (eqv i x y) :=
  (identityUnique u).readEq.trans u.projectR.read

def identityElim (h : b.valid (0::i::Γ) j) (u : Proof Γ Δ (typed 0 p (eqv i x y)))
    (d : Proof Γ Δ (typed j t ((b.inst truth.up).inst x))) :
    Proof Γ Δ (typed j t ((b.inst p.up).inst y)) := by
  let e := readIdentity u
  let s := (of_valid_inc e.projectL.dst).2
  have v := changeIndex (valid_inst h (x := truth.up) rfl) d e
  have k : (b.bind (liftSub (push y Term.var))).valid (0::Γ) j := by
    refine valid_bind h ?_
    intro n k r
    cases n with
    | zero => cases Option.some.inj r; exact valid_here ..
    | succ n =>
      apply valid_up
      cases n with
      | zero => cases Option.some.inj r; exact s
      | succ n => exact beq_iff_eq.mpr r
  have l (a : Term) :
      (b.inst a.up).inst y = (b.bind (liftSub (push y Term.var))).inst a := by
    rw [inst,bind_inst,show a.up.bind (push y Term.var) = a from inst_up ..]
  rw [l] at v ⊢
  exact changeIndex k v (identityUnique u)

end Derivation

namespace Tarski

def E.atIdentity (b x p : E) := (b.inst p.up).inst x

abbrev Motive (Γ : Telescope) (i j : Nat) (b : E) :=
  b.compile.valid (0::i::Γ.scope) j = true

namespace Has
variable {Γ : Telescope} {i j : Nat} {x y p q t b : E}

def identityUnique (u : Has Γ 0 p (.eq i x y)) : Proves Γ (.eq 0 .unit p) :=
  ofStatement (Derivation.identityUnique u.compile)

def identityProof (u : Has Γ 0 p (.eq i x y)) : Proves Γ (.eq i x y) :=
  ofStatement (Derivation.readIdentity u.compile)

def J (h : Motive Γ i j b) (u : Has Γ 0 p (.eq i x y))
    (d : Has Γ j t (b.atIdentity x .unit)) : Has Γ j t (b.atIdentity y p) := by
  let v := d.compile
  refine ofEvidence ?_
  unfold Evidence E.atIdentity at v ⊢
  simp only [E.compile_inst,E.compile_up] at v ⊢
  exact Derivation.identityElim h u.compile v

/-- The diagonal case uses the original term, even when the motive
mentions the proof. -/
def Jbeta (h : Motive Γ i j b) (s : Γ.Form i x)
    (d : Has Γ j t (b.atIdentity x .unit)) :
    Has Γ j t (b.atIdentity x .unit) × Proves Γ (.eq j t t) :=
  ⟨J h (.refl d.valid.1 s) d, .refl d.valid.1 d.valid.2.1⟩

end Has
end Tarski
end ProofSTT.Foundation.Hierarchy
