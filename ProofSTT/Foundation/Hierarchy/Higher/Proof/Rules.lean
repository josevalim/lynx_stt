import ProofSTT.Foundation.Hierarchy.Higher.Proof.Extensional

/-! Derived rules used when translating higher-order natural deduction. -/
namespace ProofSTT.Foundation.Hierarchy.Higher
open Term Derivation

abbrev Evidence {Γ} (Δ : Context) (p : Form Γ .prop) := Proof (scope Γ) Δ p.statement

def Form.advance {Γ} (p : Form (.num::Γ) .prop) : Form (.num::Γ) .prop :=
  p.under.inst (.succ (.var .here))

namespace Evidence
variable {Γ : List Kind} {Δ : Context} {a b : Kind} {p q : Form Γ .prop}
  {x y : Form Γ a} {f g : Form Γ (.fn a b)}

def contradiction (d : Evidence Δ (.implies (.implies p .absurd) .absurd)) : Evidence Δ p :=
  let v : p.statement.valid (scope Γ) 0 := p.valid_statement
  let w := (d.ctx.cons d.src d.dst).cons (a := truth) rfl (Bits.valid_not v)
  let h : Proof _ _ (imp (imp p.statement .bot) .bot) := hyp w 1
  let no : Proof _ _ (notP p.statement) := hyp w 0
  cut d (byContra (h.mp (no.inl (c := .bot) rfl)))

def specialize (p : Form (a::Γ) .prop) (x : Form Γ a) (e : Layout Γ Δ)
    (u : Evidence Δ (.every a p)) : Evidence Δ (p.inst x) :=
  let m := x.certify e
  let d := (Equivalence.every (a.sorted (scope Γ)) p.reify).forward u
  let f := d.specialize m.projectL m.projectR.read
  (p.inst x).reify.backward (f.convert rfl (p.read_inst x).symm)

def substitute (p : Form (a::Γ) .prop) (h : Evidence Δ (.equal x y))
    (d : Evidence Δ (p.inst x)) : Evidence Δ (p.inst y) :=
  let v := ((p.inst x).reify.forward d).convert rfl (p.read_inst x)
  let m := transport (valid_read p.sorted) h v
  (p.inst y).reify.backward (m.convert rfl (p.read_inst y).symm)

def beta (e : Layout Γ Δ) (t : Form (a::Γ) b) (x : Form Γ a) :
    Evidence Δ (.equal (.app (.lam a t) x) (t.inst x)) :=
  let d := Derivation.beta (i := a.level) (j := b.level) (t := t.compile)
    t.sorted (x.certify e)
  d.convert rfl (congrArg (eqv b.level _) (t.compile_inst x).symm)

def eta (e : Layout Γ Δ) (f : Form Γ (.fn a b)) :
    Evidence Δ (.equal (.lam a (.app f.up (.var .here))) f) :=
  let d := Derivation.eta (a := a.carrier) (b := b.carrier.up) (i := a.level)
    (j := b.level) (f := f.compile) (a.sorted _) (f.certify e)
  d.convert rfl (by
    change _ = eqv _ (Mixed.lam _ _ a.carrier
      (Mixed.app _ _ (f.up (b := a)).compile (.var 0))) f.compile
    rw [Form.compile_up]; rfl)

def funext (e : Layout Γ Δ) (f g : Form Γ (.fn a b))
    (h : Evidence (extend Δ a.level a.carrier) (Γ := a::Γ)
      (.equal (.app f.up (.var .here)) (.app g.up (.var .here)))) :
    Evidence Δ (.equal f g) :=
  let u := Promotion.left a.level b.level
  let v := Promotion.right a.level b.level
  let p := h.convert rfl (show eqv b.level
    (Mixed.app u v (f.up (b := a)).compile (.var 0))
    (Mixed.app u v (g.up (b := a)).compile (.var 0)) =
    eqv b.level (Mixed.app u v f.compile.up (.var 0)) (Mixed.app u v g.compile.up (.var 0))
    by rw [Form.compile_up,Form.compile_up])
  extensional (i := a.level) (j := b.level) (a := a.carrier) (b := b.carrier.up)
    (f := f.compile) (g := g.compile) (f.certify e) (g.certify e) p

def propext (e : Layout Γ Δ) (h : Evidence Δ (.implies p q)) (k : Evidence Δ (.implies q p)) :
    Evidence Δ (.equal p q) :=
  Bits.ext (p.certify e) (q.certify e)
    ((Equivalence.implies p.reify q.reify).forward h)
    ((Equivalence.implies q.reify p.reify).forward k)

def induction (p : Form (.num::Γ) .prop) (z : Evidence Δ (p.inst (.num 0)))
    (k : Evidence (extend Δ 0 numbers) (.implies p p.advance)) : Evidence Δ (.every .num p) :=
  let v := valid_read p.sorted
  let start := ((p.inst (.num 0)).reify.forward z).convert rfl (p.read_inst (.num 0))
  let step := (Equivalence.implies p.reify p.advance.reify).forward k
  have shift : read p.advance.compile = (read p.compile).under.inst (Peano.successor (.var 0)) := by
    rw [Form.advance,Form.read_inst,Form.compile_under]; rfl
  let up := universal (step.convert rfl (congrArg (imp (read p.compile)) shift))
  let close := Peano.induction v start up
  (Equivalence.every (Peano.numbersValid _) p.reify).backward close

end Evidence
end ProofSTT.Foundation.Hierarchy.Higher
