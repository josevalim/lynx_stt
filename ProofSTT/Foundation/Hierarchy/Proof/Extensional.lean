import ProofSTT.Foundation.Hierarchy.Proof.Naturality

/-! Derive function extensionality from η, boxing of equal sets and
the ordinary covariance rules. No extensionality opcode is needed. -/
namespace ProofSTT.Foundation.Hierarchy.Derivation
open Term Mixed

variable {Γ : Scope} {Δ : Context} {i j k : Nat} {a b x y f g : Term}

def promote {k} (u : Promotion i k) (p : Derivation Γ Δ i x y) :
    Derivation Γ Δ k (u.send x) (u.send y) :=
  match u with
  | .id => p
  | .step v =>
    let q := promote v p
    unionMono q (refl (q.ctx.extend q.src) (valid_box (valid_here ..)))
termination_by structural u

def sumMono (u : Promotion i k) (v : Promotion j k)
    (p : Derivation (i::Γ) (extend Δ i a) j x y) :
    Derivation Γ Δ k (sum u v a x) (sum u v a y) :=
  unionMono (refl p.ctx.parent p.ctx.domain)
    (prod (refl p.ctx (u.valid_send (valid_here ..))) (promote v p))

def lamEq (u : Promotion i k) (v : Promotion j k)
    (p : Proof (i::Γ) (extend Δ i a) (eqv j x y)) :
    Proof Γ Δ (eqv (k+1) (lam u v a x) (lam u v a y)) :=
  let l := sumMono u v p.readEq
  let r := sumMono u v p.projectR.read
  reflectEq (box l r) (box r l)

def extensional
    (s : Proof Γ Δ (typed (max i j + 1) f (pi (Promotion.left i j) (Promotion.right i j) a b)))
    (t : Proof Γ Δ (typed (max i j + 1) g (pi (Promotion.left i j) (Promotion.right i j) a b)))
    (p : Proof (i::Γ) (extend Δ i a) (eqv j
      (app (Promotion.left i j) (Promotion.right i j) f.up (.var 0))
      (app (Promotion.left i j) (Promotion.right i j) g.up (.var 0)))) :
    Proof Γ Δ (eqv (max i j + 1) f g) :=
  let l := eta p.ctx.domain s
  let r := eta p.ctx.domain t
  let eq := lamEq (Promotion.left i j) (Promotion.right i j) p
  reflectEq ((l.projectR.read.trans eq.readEq).trans r.readEq)
    ((r.projectR.read.trans eq.projectR.read).trans l.readEq)

end ProofSTT.Foundation.Hierarchy.Derivation
