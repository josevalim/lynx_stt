import ProofSTT.Foundation.Hierarchy.Recursor.Positive

/-! Any result in the base or step set is in the corresponding
fiber. These inclusions also hold for nondeterministic steps. -/
namespace ProofSTT.Foundation.Hierarchy.Recursor
open Term Higher Higher.Peano Derivation

variable {Γ : Scope} {Δ : Context} {j : Nat} {s z x y g : Term}

def nextIn (v : g.valid Γ (rank j)) (h : s.valid (j::0::Γ) j)
    (n : Proof Γ Δ (typed 0 x numbers)) (p : Proof Γ Δ (typed j y (out j g x))) :
    Derivation Γ Δ (rank j) (emit j (successor x) (applyStep s x y)) (advance j g s) := by
  apply unionR (valid_next (valid_up v 0) (valid_here ..) h) n.projectL n.projectR.read
  rw [inst_next]
  let e := valid_prod (a := truth) rfl n.point
  apply unionR (valid_emit (valid_prod (a := truth) rfl (valid_up n.point _))
    (valid_specialize h n.point)) p.projectL p.projectR.read
  exact (refl p.ctx (valid_emit (x := successor x) e (valid_apply h n.point p.point))).convert rfl
    (inst_branch ..).symm

def emitOut (v : Proof Γ Δ (single 0 x)) (d : Derivation Γ Δ (rank j) (emit j x y) g)
    (s : y.valid Γ j) : Derivation Γ Δ j y (out j g x) := by
  let w := d.ctx.extend s
  have t := (v.weaken s).convert rfl (up_single ..)
  have f := (d.weaken s).convert (up_emit ..) rfl
  have r := (emitIn t (fresh w) (bound w)).trans f
  apply value
  rw [up_out]
  exact outIn f.dst (valid_of_single t.dst) (fresh w) r

def introZero (w : Scoped Γ Δ) (u : z.valid Γ j) (h : s.valid (j::0::Γ) j) :
    Derivation Γ Δ j z (compute j z s truth) :=
  let v := valid_graph u h
  let d := (refl w (valid_emit (x := truth) rfl u)).inl (valid_advance v h)
  emitOut (literal w .nil) (d.trans (foldGraph w u h)) u

def introStep (u : z.valid Γ j) (h : s.valid (j::0::Γ) j)
    (n : Proof Γ Δ (typed 0 x numbers)) (p : Proof Γ Δ (typed j y (compute j z s x))) :
    Derivation Γ Δ j (applyStep s x y) (compute j z s (successor x)) :=
  let v := valid_graph u h
  let d := (nextIn v h n p).inr (valid_emit (x := truth) rfl u)
  emitOut (Peano.succ n).projectL (d.trans (foldGraph n.ctx u h)) (valid_apply h n.point p.point)

end ProofSTT.Foundation.Hierarchy.Recursor
