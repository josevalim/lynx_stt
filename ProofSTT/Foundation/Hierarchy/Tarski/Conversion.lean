import ProofSTT.Foundation.Hierarchy.Tarski.Codes

/-! Conversion uses proofs of both inclusions. The substitution rules
apply to open families, including type codes and proof statements. -/
namespace ProofSTT.Foundation.Hierarchy
open Term

namespace Term

theorem bind_single (σ : Nat → Term) (i a) :
    (single i a).bind σ = single i (a.bind σ) := by
  simp only [single,bind,bind_inc,bind_up]; rfl

theorem bind_typed (σ : Nat → Term) (i x a) :
    (typed i x a).bind σ = typed i (x.bind σ) (a.bind σ) := by
  simp only [typed,bind,bind_single,bind_inc]

theorem inst_typed (i x a t) : (typed i x a).inst t = typed i (x.inst t) (a.inst t) :=
  bind_typed ..

theorem up_typed (i x a) : (typed i x a).up = typed i x.up a.up := by
  simp only [typed,up_single,show ∀ x y, (Term.meet x y).up = Term.meet x.up y.up from
    fun _ _ => rfl]; rfl

end Term

namespace Derivation
variable {Γ : Scope} {Δ : Context} {i j : Nat} {a b c d x y t : Term}

def symm (u : Proof Γ Δ (eqv i a b)) : Proof Γ Δ (eqv i b a) :=
  u.projectR.both u.projectL

def chain (u : Proof Γ Δ (eqv i a b)) (v : Proof Γ Δ (eqv i b c)) :
    Proof Γ Δ (eqv i a c) :=
  reflectEq (u.readEq.trans v.readEq) (v.projectR.read.trans u.projectR.read)

def widen (p : Proof Γ Δ (typed i x a)) (s : Derivation Γ Δ i a b) :
    Proof Γ Δ (typed i x b) :=
  typing p.projectL (p.projectR.read.trans s)

def changeValue (p : Proof Γ Δ (typed i x a)) (e : Proof Γ Δ (eqv i x y)) :
    Proof Γ Δ (typed i y a) := by
  have r := replace (valid_single (valid_here Γ i)) e.readEq e.projectR.read
  simp only [inst,bind_single] at r
  exact typing (p.projectL.trans r) (e.projectR.read.trans p.projectR.read)

def changeType (p : Proof Γ Δ (typed i x a)) (e : Proof Γ Δ (eqv i a b)) :
    Proof Γ Δ (typed i x b) := p.widen e.readEq

def changeIndex (h : b.valid (i::Γ) j) (p : Proof Γ Δ (typed j t (b.inst x)))
    (e : Proof Γ Δ (eqv i x y)) : Proof Γ Δ (typed j t (b.inst y)) :=
  p.changeType (congruence h e)

def substValue (body : Derivation (i::Γ) (extend Δ i a) j b c)
    (u : Proof Γ Δ (typed i x a)) : Derivation Γ Δ j (b.inst x) (c.inst x) :=
  read ((universal body.reflect).specialize u.projectL u.projectR.read)

def substType (body : Derivation (i::Γ) (liftCtx Δ) j b c)
    (s : x.valid Γ i) : Derivation Γ Δ j (b.inst x) (c.inst x) :=
  read ((generalize body.reflect).instantiate s)

def substTerm (body : Proof (i::Γ) (extend Δ i a) (typed j t b))
    (u : Proof Γ Δ (typed i x a)) : Proof Γ Δ (typed j (t.inst x) (b.inst x)) := by
  have h := (universal body).specialize u.projectL u.projectR.read
  rwa [inst_typed] at h

def decodeEq (e : Proof Γ Δ (eqv (i+1) c d)) :
    Proof Γ Δ (eqv i (decodeSet i c) (decodeSet i d)) := by
  have h := congruence (valid_decode (valid_here Γ (i+1))) e
  rw [inst_decode,inst_decode] at h
  exact h

end Derivation
end ProofSTT.Foundation.Hierarchy
