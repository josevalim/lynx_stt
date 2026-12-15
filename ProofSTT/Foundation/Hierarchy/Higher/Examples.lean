import ProofSTT.Foundation.Hierarchy.Higher.Correct
import ProofSTT.Foundation.Hierarchy.Polymorphism

/-!
Proofs about the full mathematical function spaces, using the existing
ranked proof language. The compiler and examples add no new instructions.
-/
namespace ProofSTT.Foundation.Hierarchy.Higher
open Term Derive

def introH (p : Term) (h : Script) :=
  split 0 truth p (.order .inr :: h) (.order .inl :: negative p)

def identityLaw (a : Kind) : Form [] .prop :=
  .every a (.equal (.app (.lam a (.var .here)) (.var .here)) (.var .here))

def idProof (a : Kind) : Certificate :=
  let i := a.level
  (identityLaw a).goal (universal (Derive.compute i i a.carrier (.var 0) (.var 0)
    (typedProof i (.var 0) a.carrier (hyp 0) (hyp 1))))

def etaLaw (a b : Kind) : Form [] .prop :=
  .every (.fn a b) (.equal (.lam a (.app (.var (.next .here)) (.var .here))) (.var .here))

def etaProof (a b : Kind) : Certificate :=
  let space := Kind.fn a b
  (etaLaw a b).goal (universal (Derive.eta a.level b.level a.carrier b.carrier.up (.var 0)
    (typedProof space.level (.var 0) space.carrier (hyp 0) (hyp 1))))

/-- Equality implies substitutivity for all predicates, at every sort. -/
def leibniz (a : Kind) : Form [] .prop :=
  .every a (.every a (.every (.fn a .prop)
    (.implies (.equal (.var (.next (.next .here))) (.var (.next .here)))
      (.implies (.app (.var .here) (.var (.next (.next .here))))
        (.app (.var .here) (.var (.next .here)))))))

def leibnizProof (a : Kind) : Certificate :=
  let i := a.level
  let x := Term.var 2
  let y := Term.var 1
  let p := Term.var 0
  let act := Mixed.app (Promotion.left i 0) (Promotion.right i 0)
  let px := Higher.read (act p x)
  let pxToPy := Higher.read (act p.up (.var 0))
  let xy := inc i x y
  let yx := inc i y x
  let l := Derive.read i x y (projL xy yx (hyp 1))
  let r := Derive.read i y x (projR xy yx (hyp 1))
  let step := trans px (hyp 0) (.order (.replace i pxToPy x y) :: (l ++ r))
  (leibniz a).goal (universal (universal (universal (introH (eqv i x y) (introH px step)))))

def predicate := Kind.fn .num .prop
def propertyOfSets := Kind.fn predicate .prop

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem checked_id : (idProof propertyOfSets).check := by decide +kernel
theorem checked_eta : (etaProof predicate .prop).check := by decide +kernel
theorem checked_leibniz : (leibnizProof predicate).check := by decide +kernel

theorem replayed : ∀ A B : Nat → Prop, ∀ P : (Nat → Prop) → Prop, A = B → P A → P B :=
  (leibniz predicate).checked (steps := (leibnizProof predicate).proof) checked_leibniz

def examples : List Examples.Checked := [
  ⟨"higherBeta",idProof propertyOfSets,checked_id⟩,
  ⟨"higherEta",etaProof predicate .prop,checked_eta⟩,
  ⟨"leibniz",leibnizProof predicate,checked_leibniz⟩]

end ProofSTT.Foundation.Hierarchy.Higher
