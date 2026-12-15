import ProofSTT.Foundation.Hierarchy.Higher.Proof.Equations
import ProofSTT.Foundation.Hierarchy.Proof.Fixed

/-! Derive zero, successor, separation and injectivity. -/
namespace ProofSTT.Foundation.Hierarchy
open Term

namespace Derivation
variable {Γ : Scope} {Δ : Context} {i : Nat} {a b c : Term}

def same (w : Scoped Γ Δ) (s : a.valid Γ i) : Proof Γ Δ (eqv i a a) :=
  reflectEq (refl w s) (refl w s)

def reverse (d : Proof Γ Δ (eqv i a b)) : Proof Γ Δ (eqv i b a) :=
  d.projectR.both d.projectL

def chainEq (d : Proof Γ Δ (eqv i a b)) (e : Proof Γ Δ (eqv i b c)) :
    Proof Γ Δ (eqv i a c) :=
  reflectEq (d.readEq.trans e.readEq) (e.projectR.read.trans d.projectR.read)

def literalPair (w : Scoped Γ Δ) (x y : Val) :
    Derivation Γ Δ 0 (.lit (.cons x y)) (.prod (.lit x) (.lit y)) :=
  let b : Bundle := ⟨[],⟨.lit (.cons x y),.prod (.lit x) (.lit y),[.order .pairL,.order .refl]⟩⟩
  let h : b.check := by
    simp [b,Bundle.check,Bundle.context,Foundation.Certificate.under,Foundation.replay,
      T.scopedAt,Foundation.Rule.step,Foundation.Order.step]
  Derivation.base w h

def nilApart (w : Scoped Γ Δ) : Derivation Γ Δ 0 truth (.neg (.prod Term.top Term.top)) :=
  let c : Algebra.Certificate := ⟨.nil,.neg (.prod .top .top),[.apart]⟩
  Derivation.base w ((Bundle.transfer_iff c).mpr (by decide +kernel))

end Derivation

namespace Higher.Peano
open Derivation
variable {Γ : Scope} {Δ : Context} {x y : Term}

theorem numbersValid (Γ : Scope) : numbers.valid Γ 0 := Kind.num.sorted Γ
theorem layerValid (Γ : Scope) : natLayer.valid (0::Γ) 0 :=
  valid_append (Γ := [0]) (by decide) Γ

def zero (w : Scoped Γ Δ) : Proof Γ Δ (typed 0 truth numbers) :=
  let d := fold w (layerValid Γ) rfl
  let v : (Term.iUnion 0 numbers (.prod truth (.var 0))).valid Γ 0 :=
    (Bool.and_eq_true_iff.mp d.src).2
  typing (literal w .nil) (((idTruth w).inl v).trans d)

def succ (p : Proof Γ Δ (typed 0 x numbers)) : Proof Γ Δ (typed 0 (successor x) numbers) :=
  let s := paired (literal p.ctx .nil) p.projectL
  let y := prod (idTruth p.ctx) (refl p.ctx p.point)
  let v := unionR (b := .prod truth (.var 0)) (valid_prod (a := truth) rfl (valid_here Γ 0))
    p.projectL p.projectR.read y
  typing s ((v.inr (a := successor x) (c := truth) rfl).trans (fold p.ctx (layerValid Γ) rfl))

def numeral (w : Scoped Γ Δ) : (n : Nat) → Proof Γ Δ (typed 0 (.lit (Algebra.T.encode n)) numbers)
  | 0 => zero w
  | n+1 =>
    let step := succ (numeral w n)
    typing (literal w _) ((literalPair w .nil (Algebra.T.encode n)).trans step.projectR.read)

def zeroNe (w : Scoped Γ Δ) (s : x.valid Γ 0) :
    Proof Γ Δ (imp (eqv 0 truth (successor x)) .bot) :=
  let v := valid_prod (a := truth) rfl s
  let m := w.cons (a := truth) rfl (valid_eqv (a := truth) rfl v)
  let e : Proof _ _ (eqv 0 truth (successor x)) := hyp m 0
  let wide := prod (Derivation.top m (a := truth) (i := 0) rfl) (Derivation.top m s)
  Derivation.introH ((e.readEq.trans wide).contradiction (nilApart m))

def predecessor := Mixed.second (.id (i := 0)) (.var 0)

theorem at_succ (x : Term) :
    predecessor.inst (successor x) = Mixed.second (.id (i := 0)) (successor x) := rfl

def injective (s : Proof Γ Δ (single 0 x)) (t : Proof Γ Δ (single 0 y))
    (p : Proof Γ Δ (eqv 0 (successor x) (successor y))) :
    Proof Γ Δ (eqv 0 x y) :=
  let u := literal s.ctx .nil
  let e := congruence (Mixed.valid_second (.id (i := 0)) (valid_here Γ 0)) p
  let l := pairBeta u s
  let r := pairBeta u t
  (reverse l.projectR).chainEq (e.chainEq r.projectR)

end Higher.Peano
end ProofSTT.Foundation.Hierarchy
