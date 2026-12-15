import ProofSTT.Foundation.Hierarchy.Examples

/-!
A portable diagonal proof at arbitrary finite ranks. All its steps
are structural or binder rules, plus the singleton proof for [].
In particular the checker has no rule for comprehension or Cantor.
-/
namespace ProofSTT.Foundation.Hierarchy
open Term Ty

namespace Derive

def projL (x y : Term) (h : Script) := trans (.meet x y) h [.order .left,.order .refl]
def projR (x y : Term) (h : Script) := trans (.meet x y) h [.order .right,.order .refl]
def literal : Script := [.bridge (.literal .nil)]
def contradiction (p : Term) (h k : Script) :=
  trans (diff p p) (both h k) [.order .contra,.order .refl]

def unique (s t h : Script) : Script := .order .unique :: (s ++ t ++ h)
def explode (i : Nat) (x : Term) (s k : Script) : Script := .order (.empty i x) :: (s ++ k)
def split (i : Nat) (a b : Term) (p q : Script) : Script := .order (.split i a b) :: (p ++ q)

/-- In the counterexample branch for truth ≤ p, the new value must be []. -/
def negative (p : Term) := trans (.var 0)
  (unique literal (hyp 0) (projL truth (.neg p.up) (hyp 1))) (hyp 1)

def introNot (p : Term) (h : Script) :=
  split 0 truth p (trans .bot h [.order .bot]) (negative p)

def collectR (x : Term) (s h : Script) := witness x s [.order .top] (selectR h)

/-- From singleton x and ¬P(x), conclude {z | P(z)} ≤ ¬x.
The extra variable inside the union is the proof selector, so the
selected value z has index 1. -/
def collectAway (i : Nat) (p x : Term) (s n : Script) : Script :=
  let f := Term.meet (single i x) (notP (p.inst x))
  let z := Term.var 1
  let y := x.up.up
  let px := (p.inst x).up.up
  let sz := hyp 3
  let sy := projL (single i y) (notP px) (hyp 5)
  let yz := unique sy sz (hyp 0)
  let pz := projR truth p.up (trans (.var 0)
    (unique literal (hyp 1) (projL truth p.up (hyp 2))) (hyp 2))
  let atY := trans p.up pz ([.order (.replace i p.under.under z y)] ++ hyp 0 ++ yz)
  let no := projR truth (.neg px) (projR (single i y) (notP px) (hyp 5))
  let eq := explode 0 truth literal (contradiction px atY no)
  let v := Term.var 0
  let ne := trans v
    (unique (hyp 4) (hyp 0) (projL z.up (.neg y.up) (hyp 1)))
    (projR z.up (.neg y.up) (hyp 1))
  cut 0 truth f (both s n)
    ([.bind .unionL,.bind .unionL] ++ split i z y eq ne)

end Derive

namespace Cantor
open Derive

/-- The diagonal subset at level i. -/
def diagonalAt (i : Nat) (r : Term) :=
  inc i (.prod (.var 0) (.var 0)) r.up

def missing (i : Nat) (r : Term) := Term.neg (collect i (diagonalAt i r))

/-- For every binary relation there is a subset different from every row. -/
def claim (i : Nat) := everyType i (ex i
  (every i top (notP (eqv i (.var 1) (fiber i (.var 2) (.var 0))))))

theorem meaning (ρ : Assignment) (i : Nat) :
    holds ρ (claim i) ↔ ∀ R : SetAt i, ∃ A : SetAt i, ∀ x : Domain i, A ≠ atInput R x := by
  rw [claim,holds_everyType]
  have e (R A : SetAt i) (x : Domain i) :
      eval (add (one x) (add A (add R ρ))) i (fiber i (.var 2) (.var 0)) = atInput R x := by
    funext y; apply propext
    rw [eval_fiber _ _ _ _ _ (x := x) (by simp)]
    simp [atInput]
  simp only [holds_ex,holds_every,eval_top,true_implies,holds_not,holds_eqv,e,eval_var,add_next,
    add_here,ne_eq]

theorem valid (ρ : Assignment) (i : Nat) : holds ρ (claim i) := by
  rw [meaning]
  intro R
  obtain ⟨A,h⟩ := Hierarchy.diagonal (atInput R)
  exact ⟨A,fun x => Ne.symm (h x)⟩

private def proofAt (i : Nat) : Script :=
  let r := Term.var 1
  let x := Term.var 0
  let d := missing i r
  let f := fiber i r x
  let p := inc i (.prod x x) r
  -- In the positive branch the row contains x. Equality puts x in
  -- the complement of the diagonal as well as in the diagonal.
  let row := collectR x (hyp 2) (hyp 0)
  let fd := read i f d (projR (inc i d f) (inc i f d) (hyp 1))
  let yes := explode i x (hyp 2)
    (contradiction (collect i (diagonalAt i r)) row (trans f row fd))
  -- A fresh witness refutes the diagonal entry in the other branch.
  let nd := collectAway i (diagonalAt i r.up) x.up (hyp 3) (negative p)
  let nf := collectAway i (inc i (.prod x.up.up (.var 0)) r.up.up) x.up (hyp 3) (negative p)
  let df := read i d.up f.up (projL (inc i d.up f.up) (inc i f.up d.up) (hyp 2))
  let no := explode i x.up (hyp 3)
    (contradiction f.up (trans d.up (.order .disjoint :: nd) df) (.order .disjoint :: nf))
  introNot (eqv i d f) (split 0 truth p yes no)

def certificate (i : Nat) : Certificate :=
  ⟨0,truth,claim i,generalize (.bind (.exR (missing i (.var 0))) :: universal (proofAt i))⟩

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem checked : (certificate 1).check := by decide +kernel

theorem replayed (ρ : Assignment) :
    ∀ R : SetAt 1, ∃ A : SetAt 1, ∀ x : Domain 1, A ≠ atInput R x :=
  (meaning ..).mp (Certificate.sound checked ρ Val.nil rfl)
end Cantor
end ProofSTT.Foundation.Hierarchy
