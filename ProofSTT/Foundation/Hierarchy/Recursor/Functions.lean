import ProofSTT.Foundation.Hierarchy.Recursor.Induction

/-!
A mathematical section of B with zero and successor computation
laws. All streams are built from the unmodified ranked checker.
-/
namespace ProofSTT.Foundation.Hierarchy.Recursor
open Term Higher Higher.Peano Derivation

def space (j : Nat) (b : Term) := Mixed.pi (left j) (right j) numbers b
def call (j : Nat) (f x : Term) := Mixed.app (left j) (right j) f x
def tabulate (j : Nat) (t : Term) := Mixed.lam (left j) (right j) numbers t

variable {Γ : Scope} {Δ : Context} {j : Nat} {s z x b t p : Term}

def openNumbers (d : Proof Γ Δ (every 0 numbers p)) :
    Proof (0::Γ) (extend Δ 0 numbers) p := by
  let v := numbersValid Γ
  let w := d.ctx.extend v
  let e : Proof _ _ (every 0 numbers.up p.under) := d.weaken v
  exact (e.specialize (fresh w) (bound w)).convert rfl (here p)

def build (u : Proof Γ Δ (typed j z (b.inst truth))) (d : Step Γ Δ j b s) :
    Proof Γ Δ (typed (rank j+1) (function j z s) (space j b)) :=
  (induction u d).usingFact fun fact => lambda (openNumbers fact)

def applyEq (v : z.valid Γ j) (h : s.valid (j::0::Γ) j) (n : Proof Γ Δ (typed 0 x numbers)) :
    Proof Γ Δ (eqv j (call j (function j z s) x) (compute j z s x)) :=
  (beta (valid_body v h) n).convert rfl (congrArg (eqv j _) (inst_compute ..))

def betaZero (w : Scoped Γ Δ) (v : z.valid Γ j) (h : s.valid (j::0::Γ) j) :
    Proof Γ Δ (eqv j (call j (function j z s) truth) z) :=
  (applyEq v h (Peano.zero w)).link (zeroEq w v h)

def betaSucc (u : Proof Γ Δ (typed j z (b.inst truth))) (d : Step Γ Δ j b s)
    (n : Proof Γ Δ (typed 0 x numbers)) :
    Proof Γ Δ (eqv j (call j (function j z s) (successor x))
      (applyStep s x (call j (function j z s) x))) :=
  let v := u.point
  let h := d.point
  let e := (result u d n).projectL.usingFact fun fact => stepEq v h (n.alongside fact) fact
  let t := eqlCongr (valid_specialize h n.point) (applyEq v h n).flipped
  ((applyEq v h (Peano.succ n)).link e).link t

theorem accepted {s z b : Term} (u : Proof [] [] (typed j z (b.inst truth)))
    (d : Step [] [] j b s) : (build u d).certificate.check := (build u d).accepted

end ProofSTT.Foundation.Hierarchy.Recursor
