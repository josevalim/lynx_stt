import ProofSTT.Foundation.Map.Invariant
import ProofSTT.Foundation.Pointwise

/-! Any related input and output types give a total program
specification. The element relation must allow every output in B. -/
namespace ProofSTT.Foundation.RelationalMap
open T D

def contract (a b x y : T) := inc (.lit fn) (.total (.total a b) (.total x y))

def finish := everyType (everyType (everyType (everyType (everyType
  (imp (inc (.prod top (.var 3)) (.var 2))
    (imp (invariant (.var 4) (graph 2) (.var 1) (.var 0))
      (contract (.var 4) (.var 3) (.var 1) (.var 0))))))))

def endCtx : Context :=
  [(truth,invariant (.var 4) (graph 2) (.var 1) (.var 0)),
   (.prod top (.var 3),.var 2),(.lit fn,statement)]

def adaptInput : D endCtx (.total (.var 4) (.var 3))
    (.pi (.var 4) (fiber (.var 3) (.var 0))) := by
  apply trans (totalPi (.var 4) (.var 3))
  apply piMono (refl _)
  apply value
  change D _ _ (fiber (.var 4) (.var 1))
  apply fiberIn (hyp 0)
  exact ((greatest _).prod (hyp 1)).trans (hyp 5)

def outputCtx := extend endCtx (.total (.var 4) (.var 3))

def adaptOutput : D outputCtx (.pi (.listOf (.var 5)) (mapped 4 (.var 0)))
    (.total (.var 2) (.var 1)) := by
  have t : D outputCtx truth (invariant (.var 5) (graph 3) (.var 2) (.var 1)) := hyp 2
  apply trans _ (piTotal _ _)
  apply piMono t.projectL.read
  have v : D (extend outputCtx (.var 2)) truth
      (invariant (.var 6) (graph 4) (.var 3) (.var 2)) := hyp 4
  exact respectsAt (fresh _ _) (bound _ _) v.projectR

def conclusion : D endCtx (.lit fn) (.total (.total (.var 4) (.var 3)) (.total (.var 1) (.var 0))) := by
  have u : D endCtx (.lit fn) statement := hyp 2
  apply trans ((u.specialize (.var 4)).specialize (.var 2))
  apply trans _ (piTotal _ _)
  exact piMono adaptInput adaptOutput

def finishProof : D [] truth finish := by
  apply cut proof
  apply generalize; apply generalize; apply generalize; apply generalize; apply generalize
  apply assumeInc
  apply introH
  exact conclusion.reflect

theorem finish_checked : finishProof.certificate.check := finishProof.checked rfl rfl

end ProofSTT.Foundation.RelationalMap
