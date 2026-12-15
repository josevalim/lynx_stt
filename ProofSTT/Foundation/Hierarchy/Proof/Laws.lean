import ProofSTT.Foundation.Hierarchy.Proof.Naturality
import ProofSTT.Foundation.Hierarchy.Higher.Examples

/-!
The actual portable scripts for β, η and predicate substitution replay
for every finite sort. The proofs work for symbolic ranks, without
executing the checker on a list of concrete test cases.
-/
namespace ProofSTT.Foundation.Hierarchy.Higher
open Term Derivation

def genericInput (a : Kind) :
    Proof [a.level] (extend [] a.level a.carrier) (typed a.level (.var 0) a.carrier) :=
  let w := (Scoped.nil []).extend (a.sorted [])
  typing (fresh w) ((bound w).convert rfl (up_closed (a.sorted [])))

def identityDerivation (a : Kind) : Proof [] [] (identityLaw a).statement :=
  universal (beta (valid_here [a.level] a.level) (genericInput a))

def etaDerivation (a b : Kind) : Proof [] [] (etaLaw a b).statement :=
  universal (i := (Kind.fn a b).level) (a := (Kind.fn a b).carrier) (Derivation.eta
    (a := a.carrier) (f := .var 0) (i := a.level) (j := b.level) (b := b.carrier.up)
    (a.sorted [(Kind.fn a b).level]) (genericInput (.fn a b)))

private theorem subst_read {i : Nat} (p x : Term) :
    (Higher.read (Mixed.app (Promotion.left i 0) (Promotion.right i 0) p.up (.var 0))).inst x =
    Higher.read (Mixed.app (Promotion.left i 0) (Promotion.right i 0) p x) := by
  change Higher.read ((Mixed.app _ _ p.up (.var 0)).inst x) = _
  rw [Mixed.inst_app,inst_up]; rfl

def leibnizDerivation (a : Kind) : Proof [] [] (leibniz a).statement := by
  let i := a.level
  let x := Term.var 2
  let y := Term.var 1
  let p := Term.var 0
  let act := Mixed.app (Promotion.left i 0) (Promotion.right i 0)
  let px := Higher.read (act p x)
  let body := Higher.read (act p.up (.var 0))
  let pred := Kind.fn a .prop
  let w := (((Scoped.nil []).extend (a.sorted [])).extend (a.sorted [i])).extend (pred.sorted [i,i])
  let sx : x.valid [pred.level,i,i] i := by simp [x,valid]
  let sy : y.valid [pred.level,i,i] i := by simp [y,valid]
  let sp : p.valid [pred.level,i,i] (max i 0 + 1) := valid_here ..
  let s : body.valid [i,pred.level,i,i] 0 :=
    valid_read (Mixed.valid_app _ _ (valid_up sp i) (valid_here ..))
  let m : px.valid [pred.level,i,i] 0 := valid_read (Mixed.valid_app _ _ sp sx)
  let d := (w.cons (a := truth) rfl (valid_eqv sx sy)).cons (a := truth) rfl m
  let same : Proof _ _ (eqv i x y) := hyp d 1
  let use : Proof _ _ px := hyp d 0
  let changeArgs := (Derivation.replace s same.readEq same.projectR.read).convert
    (subst_read (i := i) p x) (subst_read (i := i) p y)
  exact universal (universal (universal (Derivation.introH (Derivation.introH
    (use.trans changeArgs)))))

theorem identity_checked (a : Kind) : (idProof a).check := (identityDerivation a).accepted
theorem eta_checked (a b : Kind) : (etaProof a b).check := (etaDerivation a b).accepted
theorem leibniz_checked (a : Kind) : (leibnizProof a).check := (leibnizDerivation a).accepted

end ProofSTT.Foundation.Hierarchy.Higher
