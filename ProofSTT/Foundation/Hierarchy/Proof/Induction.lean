import ProofSTT.Foundation.Hierarchy.Proof.Fixed
import ProofSTT.Foundation.Hierarchy.Induction

/-! Proofs for the existing list generators at every rank and a
non-syntactically positive layer justified by an explicit certificate. -/
namespace ProofSTT.Foundation.Hierarchy.Recursive
open Term Derivation

theorem valid_layer (i : Nat) : (listsBody i).valid [i+1] (i+1) := by
  exact valid_join (valid_box (i := i) (a := .bot) rfl)
    (valid_prod (valid_ex (valid_box (valid_here ..))) (valid_here ..))

theorem positive_layer (i : Nat) : (listsBody i).positive := rfl

def widenProof (i : Nat) :
    Derivation [] [] (i+1) (lists i) (mu (i+1) (.join (.box .bot) (.prod Term.top (.var 0)))) :=
  let u := Term.join (.box .bot) (.prod Term.top (.var 0))
  let s : u.valid [i+1] (i+1) := valid_join (valid_box (i := i) (a := .bot) rfl)
    (valid_prod (a := Term.top) rfl (valid_here ..))
  let w := Scoped.nil []
  let z := refl w (valid_box (i := i) (a := .bot) rfl)
  let d := Derivation.top w (valid_ex (valid_box (valid_here [] i)))
  let v := (refl w (valid_mu s)).right (valid_mu (valid_layer i))
  let next := prod d v
  let step := casesOnJoin (z.inl next.dst) (next.inr z.dst)
  induction (valid_layer i) (step.trans (fold w s rfl)) (positive_layer i)

theorem fold_all (i : Nat) : (introduction i).check :=
  (fold (Scoped.nil []) (valid_layer i) (positive_layer i)).accepted
theorem unroll_all (i : Nat) : (unfolding i).check :=
  (unroll (Scoped.nil []) (valid_layer i) (positive_layer i)).accepted
theorem widen_all (i : Nat) : (widen i).check := (widenProof i).accepted

/-- F(X) = X ∪ (¬X ∩ {box(⊥)}). The negative occurrence fails the
automatic test. A case split on membership in the larger set suffices. -/
def extra := Term.join (.var 0) (.meet (.neg (.var 0)) (.box .bot))
theorem rejected : extra.positive = false := rfl

def manual (i : Nat) : Proof [] [] (Term.increasing (i+1) extra) := by
  let x := valid_up (valid_here [] (i+1)) (i+1)
  let y := valid_here [i+1] (i+1)
  let z := valid_box (Γ := [i+1,i+1]) (i := i) (a := .bot) rfl
  let w := (Scoped.nil [i+1,i+1]).cons (a := truth) rfl (valid_inc x y)
  let u : Proof _ _ (inc (i+1) (.var 1) (.var 0)) := hyp w 0
  let d := valid_meet (a := .neg (.var 1)) x z
  let r := valid_meet (a := .neg (.var 0)) y z
  let yes := ((refl w y).right d).inl r
  let no := (both ((refl w (a := .neg (.var 0)) y).right d)
    (((refl w z).right (c := .neg (.var 1)) x).left (c := .neg (.var 0)) y)).inr y
  let proof := casesOnJoin (u.read.inl r) (byCases yes no)
  exact generalize (generalize (introH proof.reflect))

def fixedProof (i : Nat) : Proof [] []
    (eqv (i+1) (extra.inst (mu (i+1) extra)) (mu (i+1) extra)) :=
  let s : extra.valid [i+1] (i+1) := by simp [extra,valid]
  reflectEq (foldOf s (manual i)) (unrollOf s (manual i))

end ProofSTT.Foundation.Hierarchy.Recursive
