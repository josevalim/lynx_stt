import ProofSTT.Foundation.Hierarchy.Tarski.Naturality
import ProofSTT.Foundation.Hierarchy.Proof.Instantiation.Discharge
import ProofSTT.Foundation.Hierarchy.Higher.Proof.Induction

/-!
Large equalities can be consumed more than once. Emit a single
cut and use the local hypothesis at each occurrence. These are
ordinary streams, including when a premise has its own assumptions.
-/
namespace ProofSTT.Foundation.Hierarchy.Derivation
open Term

variable {Γ : Scope} {Δ : Context} {i j : Nat} {a b c d t x : Term}

def usingFact (p : Derivation Γ Δ i a b)
    (k : Derivation Γ (⟨i,a,b⟩::Δ) i a b → Derivation Γ (⟨i,a,b⟩::Δ) j c d) :
    Derivation Γ Δ j c d := p.cut (k (hyp (p.ctx.cons p.src p.dst) 0))

def alongside (p : Derivation Γ Δ i a b) {l m}
    (h : Derivation Γ (⟨j,l,m⟩::Δ) j l m) :
    Derivation Γ (⟨j,l,m⟩::Δ) i a b := p.insert h.src h.dst

def eqlCast (s : t.valid (i::Γ) j) (u : Proof Γ Δ (eqv i a b))
    (p : Derivation Γ Δ j x (t.inst a)) : Derivation Γ Δ j x (t.inst b) :=
  u.usingFact fun e => (p.alongside e).trans (replace s e.readEq e.projectR.read)

def eqlCongr (s : t.valid (i::Γ) j) (u : Proof Γ Δ (eqv i a b)) :
    Proof Γ Δ (eqv j (t.inst a) (t.inst b)) :=
  u.usingFact (congruence s)

def link (u : Proof Γ Δ (eqv i a b)) (v : Proof Γ Δ (eqv i b c)) :
    Proof Γ Δ (eqv i a c) := by
  let s := valid_eqv (valid_up u.readEq.src i) (valid_here ..)
  have he (x : Term) : (eqv i a.up (.var 0)).inst x = eqv i a x := by
    rw [inst,bind_eqv]; change eqv i (a.up.inst x) x = _; rw [inst_up]
  exact (eqlCast s v (u.convert rfl (he b).symm)).convert rfl (he c)

def castPoint (p : Proof Γ Δ (typed i x a)) (e : Proof Γ Δ (eqv i x b)) :
    Proof Γ Δ (typed i b a) := by
  let s := valid_typed (valid_here Γ i) (valid_up p.carrier i)
  have he (z : Term) : (typed i (.var 0) a.up).inst z = typed i z a := by
    rw [inst_typed,inst_up]; rfl
  exact (eqlCast s e (p.convert rfl (he x).symm)).convert rfl (he b)

def flipped (p : Proof Γ Δ (eqv i a b)) : Proof Γ Δ (eqv i b a) := p.usingFact symm

end ProofSTT.Foundation.Hierarchy.Derivation
