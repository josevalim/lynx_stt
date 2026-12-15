import ProofSTT.Foundation.Hierarchy.Recursor.Match

/-!
The base equation holds even for sets. To pull the previous
result out of the step binder requires its singleton proof.
Both equations have portable certificates.
-/
namespace ProofSTT.Foundation.Hierarchy.Recursor
open Term Higher Higher.Peano Derivation

variable {Γ : Scope} {Δ : Context} {j : Nat} {s z x y g : Term}

def zeroCase (u : z.valid Γ j) (h : s.valid (j::0::Γ) j) (k : g.valid Γ (rank j))
    (v : Proof Γ Δ (single j y)) :
    Derivation Γ Δ (rank j) (stage j g z s) (allows j truth y z) := by
  let w := v.ctx
  let e := literal w .nil
  let q := w.cons (a := truth) rfl (valid_eqv (i := 0) (a := truth) (b := truth) rfl rfl)
  let r := (w.extend (numbersValid Γ)).extend (valid_out (valid_up k 0) (valid_here ..))
  let m := noStepZero r (valid_up (valid_here Γ 0) j) h (valid_up (valid_up u _) _)
  exact casesOnJoin (emitCase e v e u (Derivation.introH (refl q u).reflect)) (advanceCase e v h k m)

def stepCase (u : z.valid Γ j) (h : s.valid (j::0::Γ) j) (k : g.valid Γ (rank j))
    (m : Proof Γ Δ (single 0 x)) (t : Proof Γ Δ (single j (out j g x)))
    (v : Proof Γ Δ (single j y)) :
    Derivation Γ Δ (rank j) (stage j g z s) (allows j (successor x) y (applyStep s x (out j g x))) :=
  let p := valid_of_single m.dst
  let e := literal v.ctx .nil
  let l := paired e m
  let q := zeroCondition v.ctx p u (valid_apply h p (valid_out k p))
  casesOnJoin (emitCase l v e u q) (advanceCase l v h k (nextCondition k h m t))

def inverseZero (w : Scoped Γ Δ) (u : z.valid Γ j) (h : s.valid (j::0::Γ) j) :
    Derivation Γ Δ j (compute j z s truth) z := by
  let v := valid_compute u h (x := truth) rfl
  let m := w.extend v
  let k := valid_up u j
  let t := valid_liftTwo h j
  have p := bound m
  rw [up_compute] at p
  let r := outElim (valid_graph k t) (x := truth) rfl (fresh m) p
  exact value (consume (literal m .nil) (fresh m) (r.trans (unrollGraph m k t))
    (zeroCase k t (valid_graph k t) (fresh m)))

def inverseStep (u : z.valid Γ j) (h : s.valid (j::0::Γ) j)
    (n : Proof Γ Δ (single 0 x)) (p : Proof Γ Δ (single j (compute j z s x))) :
    Derivation Γ Δ j (compute j z s (successor x)) (applyStep s x (compute j z s x)) := by
  let t := valid_of_single n.dst
  let v := valid_compute u h (x := successor x) (valid_prod (a := truth) rfl t)
  let m := p.ctx.extend v
  let k := valid_up u j
  let d := valid_liftTwo h j
  have a := bound m
  have b := later p v
  rw [up_compute] at a b
  let l := later n v
  let r := paired (literal m .nil) l
  let f := outElim (valid_graph k d) (valid_of_single r.dst) (fresh m) a
  apply value
  rw [up_apply,up_compute]
  exact consume r (fresh m) (f.trans (unrollGraph m k d))
    (stepCase k d (valid_graph k d) l b (fresh m))

def zeroEq (w : Scoped Γ Δ) (u : z.valid Γ j) (h : s.valid (j::0::Γ) j) :
    Proof Γ Δ (eqv j (compute j z s truth) z) :=
  reflectEq (inverseZero w u h) (introZero w u h)

def stepEq (u : z.valid Γ j) (h : s.valid (j::0::Γ) j)
    (n : Proof Γ Δ (typed 0 x numbers)) (p : Proof Γ Δ (single j (compute j z s x))) :
    Proof Γ Δ (eqv j (compute j z s (successor x)) (applyStep s x (compute j z s x))) :=
  reflectEq (inverseStep u h n.projectL p)
    (introStep u h n (typing p (refl n.ctx (valid_of_single p.dst))))

end ProofSTT.Foundation.Hierarchy.Recursor
