import ProofSTT.Foundation.Hierarchy.Proof.Calculation
import ProofSTT.Foundation.Hierarchy.Higher.Language

/-!
The four recursion equations of the finite-type arithmetic frontend
are certified by ordinary structural program steps. The equations
even work with arbitrary well-scoped singleton data as arguments.
-/
namespace ProofSTT.Foundation.Hierarchy.Higher.Peano
open Term Derivation Calculation
open Algebra (Program Pattern)

abbrev plus := applyPrim .add
abbrev times := applyPrim .mul
def successor (x : Term) := Term.prod truth x

private def addP (a b : Pattern) := Pattern.run .add (.pair a b)
private def mulP (a b : Pattern) := Pattern.run .mul (.pair a b)
private def succP (a : Pattern) := Pattern.pair .nil a

variable {Γ : Scope} {Δ : Context} {x y : Term}

def zeroAdd (s : Proof Γ Δ (single 0 y)) : Proof Γ Δ (eqv 0 (plus truth y) y) :=
  let l := addP .nil (.var 0)
  calculate l (.var 0) (Calculation.trace l 1) (.cons s (.nil s.ctx)) rfl (by decide +kernel)

def zeroMul (s : Proof Γ Δ (single 0 y)) : Proof Γ Δ (eqv 0 (times truth y) truth) :=
  let l := mulP .nil (.var 0)
  calculate l .nil (Calculation.trace l 1) (.cons s (.nil s.ctx)) rfl (by decide +kernel)

def succAdd (s : Proof Γ Δ (single 0 x)) (t : Proof Γ Δ (single 0 y)) :
    Proof Γ Δ (eqv 0 (plus (successor x) y) (successor (plus x y))) :=
  let l := addP (succP (.var 0)) (.var 1)
  let r := succP (addP (.var 0) (.var 1))
  calculate l r (Calculation.trace l 6) (.cons s (.cons t (.nil s.ctx))) rfl (by decide +kernel)

def succMul (s : Proof Γ Δ (single 0 x)) (t : Proof Γ Δ (single 0 y)) :
    Proof Γ Δ (eqv 0 (times (successor x) y) (plus y (times x y))) :=
  let l := mulP (succP (.var 0)) (.var 1)
  let r := addP (.var 1) (mulP (.var 0) (.var 1))
  calculate l r (Calculation.trace l 7) (.cons s (.cons t (.nil s.ctx))) rfl (by decide +kernel)

def compute (p : Program) (s : Proof Γ Δ (single 0 x)) (t : Proof Γ Δ (single 0 y)) :
    Proof Γ Δ (single 0 (applyPrim p x y)) := execute p (s.paired t)

theorem bind_prim (p : Program) (x y : Term) (s : Nat → Term) :
    (applyPrim p x y).bind s = applyPrim p (x.bind s) (y.bind s) :=
  Calculation.bind_apply p s (.prod x y)

theorem up_prim (p : Program) (x y : Term) :
    (applyPrim p x y).up = applyPrim p x.up y.up := by
  have e := bind_prim p x y (Term.var ∘ Nat.succ)
  rwa [← bind_rename,← bind_rename,← bind_rename,bind_id,bind_id,bind_id] at e

end ProofSTT.Foundation.Hierarchy.Higher.Peano
