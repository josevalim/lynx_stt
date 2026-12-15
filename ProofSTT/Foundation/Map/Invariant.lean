import ProofSTT.Foundation.Map.Basic

/-!
Two lemmas used at *arbitrary* input and output types X and Y.
The ranked assistant will instantiate these with the two fibers
at a variable length, then use mathematical induction.
-/
namespace ProofSTT.Foundation.RelationalMap
open T D

def invariant (a r x y : T) := T.meet (inc x a.listOf) (respects r x y)

def start := everyType (everyType (everyType
  (invariant (.var 2) (graph 0) nil nil)))

def preserve := everyType (everyType (everyType (everyType (everyType
  (imp (inc (.var 2) (.prod top (.var 3)))
    (imp (invariant (.var 4) (graph 2) (.var 1) (.var 0))
      (invariant (.var 4) (graph 2) (.prod (.var 4) (.var 1)) (.prod (.var 3) (.var 0)))))))))

def baseProof : D [] truth start := by
  apply generalize; apply generalize; apply generalize
  apply both
  · exact ((refl _).inl.trans (D.fold (.listBody (.var 2)))).reflect
  · apply reflect
    apply trans (D.unroll (layer 0) (positive 0))
    apply casesOnJoin (avoid (refl _))
    apply unionL; apply unionL; apply unionL; apply unionL
    exact headApart nilApart.disjoint

def hypotheses : Context :=
  [(truth,invariant (.var 4) (graph 2) (.var 1) (.var 0)),
   (.var 2,.prod top (.var 3))]

def rowCtx : Context :=
  extend (extend (extend (extend hypotheses top)
    (fiber (.var 3) (.var 0))) top) (mapped 5 (.var 0))

/-- The extra assumption in this branch is that the input tail
belongs to X. The other branch needs only product disjointness. -/
def yesCtx : Context := (.var 1,.var 5)::rowCtx

def headBound : D yesCtx (.var 2) (.var 7) := by
  have t : D yesCtx (.var 6) (.prod top (.var 7)) := hyp 10
  have u : D yesCtx (.var 2) (fiber (.var 6) (.var 3)) := hyp 6
  have r := (fiberOut (hyp 5) u).trans t
  exact output (hyp 7) (greatest _) (r.trans (avoid (refl _)))

def tailBound : D yesCtx (.var 0) (.var 4) := by
  have t : D yesCtx truth (invariant (.var 8) (graph 6) (.var 5) (.var 4)) := hyp 9
  have u : D yesCtx (.var 0) (mapped 6 (.var 1)) := hyp 2
  exact output (hyp 3) (hyp 0) ((fiberOut (hyp 1) u).trans t.projectR.read)

def stepRow : D rowCtx (.prod (.prod (.var 3) (.var 1)) (.prod (.var 2) (.var 0)))
    (.neg (.prod (.prod (.var 8) (.var 5)) (.neg (.prod (.var 7) (.var 4))))) := by
  apply split (.var 1) (.var 5) (avoid (headBound.prod tailBound))
  let Δ := extend rowCtx (diff (.var 1) (.var 5))
  have p : D Δ (.var 2) (.neg (.var 6)) :=
    (unique (hyp 4) (hyp 0) (bound _ _).projectL).trans (bound _ _).projectR
  exact headApart (tailApart p)

def preserveProof : D [] truth preserve := by
  apply generalize; apply generalize; apply generalize; apply generalize; apply generalize
  apply assumeInc
  apply introH
  apply both
  · have t : D hypotheses truth (invariant (.var 4) (graph 2) (.var 1) (.var 0)) := hyp 0
    exact (((refl _).prod t.projectL.read).inr.trans (D.fold (.listBody (.var 4)))).reflect
  · apply reflect
    apply trans (D.unroll (layer 2) (positive 2))
    apply casesOnJoin (headApart nilApart)
    exact unionL (unionL (unionL (unionL stepRow)))

theorem start_checked : baseProof.certificate.check := baseProof.checked rfl rfl
theorem preserve_checked : preserveProof.certificate.check := preserveProof.checked rfl rfl

end ProofSTT.Foundation.RelationalMap
