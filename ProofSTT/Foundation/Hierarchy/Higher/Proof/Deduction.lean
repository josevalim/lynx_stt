import ProofSTT.Foundation.Hierarchy.Higher.Proof.Context

/-!
A proof-theoretic lower bound, independent of the semantic comparison.
The source is classical extensional higher-order natural deduction with
arithmetic. Each finite, typed derivation produces an ordinary certificate.
Neither the source syntax nor its proof rules appear in the checker.
-/
namespace ProofSTT.Foundation.Hierarchy.Higher
open Term Derivation

inductive Deduction : {Γ : List Kind} → Hypotheses Γ → Form Γ .prop → Type where
  | hyp {Γ} {ps : Hypotheses Γ} {p} (n : Nat) (ok : ps[n]? = some p) : Deduction ps p
  | intro {Γ} {ps : Hypotheses Γ} {p q} (d : Deduction (p::ps) q) :
      Deduction ps (.implies p q)
  | mp {Γ} {ps : Hypotheses Γ} {p q} (h : Deduction ps (.implies p q)) (d : Deduction ps p) :
      Deduction ps q
  | explosion {Γ} {ps : Hypotheses Γ} (p) (d : Deduction ps .absurd) : Deduction ps p
  | classical {Γ} {ps : Hypotheses Γ} {p}
      (d : Deduction ps (.implies (.implies p .absurd) .absurd)) : Deduction ps p
  | allI {Γ a} {ps : Hypotheses Γ} {p : Form (a::Γ) .prop} (d : Deduction (rise ps a) p) :
      Deduction ps (.every a p)
  | allE {Γ a} {ps : Hypotheses Γ} {p : Form (a::Γ) .prop}
      (d : Deduction ps (.every a p)) (x : Form Γ a) : Deduction ps (p.inst x)
  | refl {Γ a} {ps : Hypotheses Γ} (x : Form Γ a) : Deduction ps (.equal x x)
  | subst {Γ a} {ps : Hypotheses Γ} {x y : Form Γ a} (p : Form (a::Γ) .prop)
      (h : Deduction ps (.equal x y)) (d : Deduction ps (p.inst x)) :
      Deduction ps (p.inst y)
  | beta {Γ a b} {ps : Hypotheses Γ} (t : Form (a::Γ) b) (x : Form Γ a) :
      Deduction ps (.equal (.app (.lam a t) x) (t.inst x))
  | eta {Γ a b} {ps : Hypotheses Γ} (f : Form Γ (.fn a b)) :
      Deduction ps (.equal (.lam a (.app f.up (.var .here))) f)
  | funext {Γ a b} {ps : Hypotheses Γ} (f g : Form Γ (.fn a b))
      (d : Deduction (rise ps a)
        (.equal (.app f.up (.var .here)) (.app g.up (.var .here)))) :
      Deduction ps (.equal f g)
  | propext {Γ} {ps : Hypotheses Γ} {p q}
      (h : Deduction ps (.implies p q)) (k : Deduction ps (.implies q p)) :
      Deduction ps (.equal p q)
  | induction {Γ} {ps : Hypotheses Γ} (p : Form (.num::Γ) .prop)
      (z : Deduction ps (p.inst (.num 0)))
      (k : Deduction (rise ps .num) (.implies p p.advance)) :
      Deduction ps (.every .num p)
  | numeral {Γ} {ps : Hypotheses Γ} (n : Nat) :
      Deduction ps (.equal (.num (n+1)) (.succ (.num n)))
  | zeroNe {Γ} {ps : Hypotheses Γ} (x : Form Γ .num) :
      Deduction ps (.implies (.equal (.num 0) (.succ x)) .absurd)
  | injective {Γ} {ps : Hypotheses Γ} {x y : Form Γ .num}
      (h : Deduction ps (.equal (.succ x) (.succ y))) : Deduction ps (.equal x y)
  | zeroAdd {Γ} {ps : Hypotheses Γ} (y : Form Γ .num) :
      Deduction ps (.equal (.plus (.num 0) y) y)
  | zeroMul {Γ} {ps : Hypotheses Γ} (y : Form Γ .num) :
      Deduction ps (.equal (.times (.num 0) y) (.num 0))
  | succAdd {Γ} {ps : Hypotheses Γ} (x y : Form Γ .num) :
      Deduction ps (.equal (.plus (.succ x) y) (.succ (.plus x y)))
  | succMul {Γ} {ps : Hypotheses Γ} (x y : Form Γ .num) :
      Deduction ps (.equal (.times (.succ x) y) (.plus y (.times x y)))

namespace Deduction

def compile {Γ} {ps : Hypotheses Γ} {p} (d : Deduction ps p) {Δ} (m : ContextMap ps Δ) :
    Evidence Δ p :=
  match d with
  | .hyp n ok => m.lookup n ok
  | .intro (p := a) h => Derivation.introH (compile h (m.push a))
  | .mp (p := a) h k => Derivation.mp (p := a.statement) (compile h m) (compile k m)
  | .explosion a h => (compile h m).trans (bot m.vars.ok a.valid_statement)
  | .classical h => Evidence.contradiction (compile h m)
  | .allI (a := a) h => universal (compile h (m.extend a))
  | .allE (p := q) h x => Evidence.specialize q x m.vars (compile h m)
  | .refl x => Derivation.same m.vars.ok x.sorted
  | .subst q h k => Evidence.substitute q (compile h m) (compile k m)
  | .beta t x => Evidence.beta m.vars t x
  | .eta f => Evidence.eta m.vars f
  | .funext (a := a) f g h => Evidence.funext m.vars f g (compile h (m.extend a))
  | .propext h k => Evidence.propext m.vars (compile h m) (compile k m)
  | .induction q h k => Evidence.induction q (compile h m) (compile k (m.extend .num))
  | .numeral n =>
    let w := m.vars.ok
    let l := literalPair w .nil (Algebra.T.encode n)
    reflectEq l (unique (paired (literal w _) (literal w _)) (literal w _) l)
  | .zeroNe x => Peano.zeroNe m.vars.ok x.sorted
  | .injective (x := x) (y := y) h =>
    Peano.injective (x.certify m.vars).projectL (y.certify m.vars).projectL (compile h m)
  | .zeroAdd y => Peano.zeroAdd (y.certify m.vars).projectL
  | .zeroMul y => Peano.zeroMul (y.certify m.vars).projectL
  | .succAdd x y => Peano.succAdd (x.certify m.vars).projectL (y.certify m.vars).projectL
  | .succMul x y => Peano.succMul (x.certify m.vars).projectL (y.certify m.vars).projectL
termination_by structural d

variable {p : Form [] .prop}

def certificate (d : Deduction [] p) : Certificate := (d.compile ContextMap.empty).certificate

theorem accepted (d : Deduction [] p) : d.certificate.check :=
  (d.compile ContextMap.empty).accepted

theorem sound (d : Deduction [] p) : p.value emptyEnv :=
  p.checked (steps := (d.compile ContextMap.empty).code) d.accepted

end Deduction
end ProofSTT.Foundation.Hierarchy.Higher
