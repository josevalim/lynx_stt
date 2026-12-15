import ProofSTT.Foundation.Hierarchy.Tarski.Union
import ProofSTT.Foundation.Hierarchy.Proof.Extensional

/-!
Arbitrary finite changes of universe. A type is lifted elementwise.
A term of the type is lifted by boxing its singleton at each step.
There is no implicit identification of different carriers.
-/
namespace ProofSTT.Foundation.Hierarchy
open Term

namespace Promotion
variable {i j : Nat}

def raise : {j : Nat} → Promotion i j → Term → Term
  | _, .id, x => x
  | _, .step p, x => .box (p.raise x)

theorem valid_raise {Γ x} (p : Promotion i j) (s : valid Γ i x) : valid Γ j (p.raise x) := by
  induction p with
  | id => exact s
  | step _ ih => exact valid_box ih

theorem bind_raise (p : Promotion i j) (σ x) :
    (p.raise x).bind σ = p.raise (x.bind σ) := by
  induction p with
  | id => rfl
  | step _ ih => rw [raise,Term.bind,ih]; rfl

theorem eval_raise {ρ x z} (p : Promotion i j) (h : eval ρ i x = Ty.one z) :
    eval ρ j (p.raise x) = Ty.one (p.point z) := by
  induction p with
  | id => exact h
  | step _ ih => rw [raise,eval_box,ih]; rfl

end Promotion

namespace Derivation
variable {Γ : Scope} {Δ : Context} {i j : Nat} {a b x y : Term}

def reflectSend {j} (p : Promotion i j) :
    Derivation Γ Δ j (p.send a) (p.send b) → Derivation Γ Δ i a b :=
  match p with
  | .id => id
  | .step q => fun d => reflectSend q (liftReflect d)

theorem cumulative_iff (p : Promotion i j) :
    Nonempty (Derivation Γ Δ j (p.send a) (p.send b)) ↔ Nonempty (Derivation Γ Δ i a b) :=
  ⟨fun ⟨d⟩ => ⟨reflectSend p d⟩,fun ⟨d⟩ => ⟨promote p d⟩⟩

def raiseIn {j} (p : Promotion i j) (d : Proof Γ Δ (typed i x a)) :
    Proof Γ Δ (typed j (p.raise x) (p.send a)) :=
  match p with
  | .id => d
  | .step q => liftIn (raiseIn q d)

def lowerIn {j} (p : Promotion i j) {y} :
    Proof Γ Δ (typed j y (p.send a)) → Proof Γ Δ (typed i (p.back y) a) :=
  match p with
  | .id => id
  | .step q => fun d => lowerIn q (liftOut d)

def backEq (p : Promotion i j) (d : Proof Γ Δ (eqv j x y)) :
    Proof Γ Δ (eqv i (p.back x) (p.back y)) := by
  have r := congruence (p.valid_back (valid_here Γ j)) d
  simp only [inst,Promotion.bind_back] at r
  exact r

def downUp {j} (p : Promotion i j) (d : Proof Γ Δ (typed i x a)) :
    Proof Γ Δ (eqv i (p.back (p.raise x)) x) :=
  match p with
  | .id => reflectEq (refl d.ctx d.point) (refl d.ctx d.point)
  | .step q => chain (backEq q (lowerRaise (raiseIn q d))) (downUp q d)

def upDown {j} (p : Promotion i j) {y} :
    Proof Γ Δ (typed j y (p.send a)) → Proof Γ Δ (eqv j (p.raise (p.back y)) y) :=
  match p with
  | .id => fun d => reflectEq (refl d.ctx d.point) (refl d.ctx d.point)
  | .step q => fun d =>
    let e := upDown q (liftOut d)
    let k := reflectEq (box e.readEq e.projectR.read) (box e.projectR.read e.readEq)
    chain k (raiseLower d)

def backSend {j} (p : Promotion i j) (w : Scoped Γ Δ) (s : a.valid Γ i) :
    Proof Γ Δ (eqv i (p.back (p.send a)) a) :=
  match p with
  | .id => reflectEq (refl w s) (refl w s)
  | .step q => chain (backEq q (decodeLift w (q.valid_send s))) (backSend q w s)

end Derivation
end ProofSTT.Foundation.Hierarchy
