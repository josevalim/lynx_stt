import ProofSTT.Foundation.Hierarchy.Higher.Examples
import ProofSTT.Foundation.Hierarchy.Induction

/-!
Second-order induction as a closed, portable proof in the hierarchy.
No primitive truth test or induction instruction is used. The predicate
is a mathematical function, quantified at rank one.
-/
namespace ProofSTT.Foundation.Hierarchy
open Term

namespace Derive

/-- Eliminate a comprehension at a known singleton member. -/
def extract (i : Nat) (p x : Term) (s m : Script) :=
  let q := collect i p
  let fact := Term.meet (single i x) (inc i x q)
  let singleton := projL (single i x.up) (inc i x.up q.up) (hyp 2)
  let inside := read i x.up q.up (projR (single i x.up) (inc i x.up q.up) (hyp 2))
  let away := collectAway i p.under x.up singleton (negative (p.inst x))
  let no := explode i x.up singleton (contradiction x.up refl (trans q.up inside away))
  cut 0 truth fact (both s (reflect i x q m)) (split 0 truth (p.inst x) (hyp 0) no)

def mp (p q : Term) (h k : Script) :=
  let arrow := imp p q
  let m := trans truth [.order .left,.order .refl] (projR arrow p (hyp 0))
  let bad := trans .bot (contradiction p m [.order .right,.order .refl]) [.order .bot]
  cut 0 truth (.meet arrow p) (both h k)
    (trans arrow (projL arrow p (hyp 0)) (.order .casesOf :: (bad ++ refl)))

def specialize (i : Nat) (a p x : Term) (h s m : Script) :=
  trans (inter i a p) (projR truth (inter i a p) h) (.bind (.interL x) :: (s ++ m ++ refl))

end Derive

namespace Higher
open Derive

/-- ∀ P : ℕ → Prop, P 0 → (∀ n, P n → P (n+1)) → ∀ n, P n. -/
def inductionLaw : Form [] .prop :=
  let px : Form [.num,predicate] .prop := .app (.var (.next .here)) (.var .here)
  let ps : Form [.num,predicate] .prop := .app (.var (.next .here)) (.succ (.var .here))
  .every predicate (.implies (.app (.var .here) (.num 0))
    (.implies (.every .num (.implies px ps)) (.every .num px)))

def atNumber (p x : Term) := Higher.read (applyTo 0 p x)

def inductionProof : Certificate :=
  let p := Term.var 0
  let x := Term.var 0
  let px := atNumber p.up x
  let ps := atNumber p.up (.prod truth x)
  let base := atNumber p truth
  let step := every 0 numbers (imp px ps)
  let inv := collect 0 px
  -- In the step, x is both a natural number and an element of inv.
  let number := projL numbers inv.up (hyp 1)
  let inside := projR numbers inv.up (hyp 1)
  let ih := extract 0 px.under x (hyp 0) inside
  let call := specialize 0 numbers (imp px.under ps.under) x (hyp 2) (hyp 0) number
  let next := collectR (.prod truth x)
    [.bridge (.paired 0 truth x),.bridge (.literal .nil),.order (.hyp 0)] (mp px ps call ih)
  let start := collectR truth literal (hyp 1)
  let closed := Derive.induction 0 natLayer inv
    (.order .casesOf :: (start ++ .bind .unionL :: next))
  let use := universal (extract 0 px.under x (hyp 0) (trans numbers (hyp 1) (hyp 2)))
  inductionLaw.goal (universal (introH base (introH step (cut 0 numbers inv closed use))))

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem checked_induction : inductionProof.check := by decide +kernel

theorem induction_replayed :
    ∀ P : Nat → Prop, P 0 → (∀ n, P n → P (n+1)) → ∀ n, P n :=
  inductionLaw.checked (steps := inductionProof.proof) checked_induction

end Higher
end ProofSTT.Foundation.Hierarchy
