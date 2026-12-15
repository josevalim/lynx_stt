import ProofSTT.Foundation.Universe.Truth.Examples
import ProofSTT.Foundation.Universe.Calculus.Export

/-! Closed certificates exercised by both verification programs. -/
namespace ProofSTT.Foundation.Universe.Examples
open Check
open Omega (Term typed)
open Omega.Term (truth top inc single eqv every everyType)
open W.Fan (shape arity)

def tiny : Omega.Certificate := ⟨.box truth,.box truth,[.order .refl]⟩
def initial : List (String × Certificate) := [
  ("outer",naming .outer),
  ("large",naming .large),
  ("noAll",naming .noAll),
  ("outside",theoremOf (everyType (Naming.outside x).title)
    (generalize [.naming (.outside x)])),
  ("inner",theoremOf (closedTy (inner 0)) (closed 0)),
  ("minimal",naming (.bound .bot names) (outer ++ inside .bot names [.order .bot])),
  ("classified",naming (.classified (inner 0)) (closed 0)),
  ("small0",theoremOf (small (inner 0)) (hyp 0) 1),
  ("small1",theoremOf (small (inner 1)) (hyp 1) 2),
  ("small2",theoremOf (small (inner 2)) (hyp 2) 3),
  ("cumulative",naming (.next (inner 0)) (hyp 0) 1),
  ("asCode",naming (.asCode numbers) natSmall),
  ("decode",naming (.decode numbers) natSmall),
  ("encode",naming (.encode (.box numbers))
    ([.naming (.intro names numbers),.formation names .naturals] ++ outer)),
  ("boxIn",naming (.intro (inner 0) numbers)
    ([.formation (inner 0) .naturals] ++ closed 0)),
  ("innerPower",formation (inner 0) (.power numbers)
    (closed 0 ++ [.formation (inner 0) .naturals] ++ closed 0)),
  ("innerUnion",formation (inner 0) (.union numbers numbers)
    (closed 0 ++ [.formation (inner 0) .naturals] ++ closed 0 ++
      [.formation (inner 0) .naturals] ++ closed 0)),
  ("reals",formation names (.pi numbers numbers)
    (outer ++ [.formation names .naturals] ++ outer ++ [.formation names .naturals] ++ outer)),
  ("polyId",polyId), ("polyFormation",polyFormation),
  ("natId",natId), ("natApp",natApp), ("natEta",natEta), ("natBeta",natBeta), ("natExt",natExt),
  ("numPair",numPair),
  ("first",data (.left numbers numbers (.prod truth truth)) numPair.proof),
  ("second",data (.right numbers numbers (.prod truth truth)) numPair.proof),
  ("sumEta",data (.eta numbers numbers (.prod truth truth)) numPair.proof),
  ("sumBetaL",data (.betaL truth truth) [.order (.literal .nil),.order (.literal .nil)]),
  ("sumBetaR",data (.betaR truth truth) [.order (.literal .nil),.order (.literal .nil)]),
  ("equal",zeroEq),
  ("irrel",data (.irrel truth truth) zeroEq.proof),
  ("cast",data (.cast numbers truth truth truth) (self truth ++ num0)),
  ("congr",data (.congr x truth truth) (self truth)),
  ("treeFormation",treeFormation), ("treeInduction",treeInduction),
  ("treeMonotone",tree (.increasing shape arity) []),
  ("recMonotone",tree (.recursive shape arity rootStep) []),
  ("treeUnfold",tree (.unfold shape arity) []),
  ("rootFunction",rootFunction), ("leafIntro",leafIntro),
  ("treeCompute",treeCompute), ("treeBeta",treeBeta),
  ("unbox",⟨[],numbers,numbers,[.derived .unbox] ++ natSmall ++ refl⟩),
  ("direct",Certificate.direct tiny), ("quote",Certificate.quote tiny)
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem initial_accepted : initial.all (fun c => c.2.check) := by decide +kernel

def scripts := initial ++ programs ++ layers ++ reflections ++ Calculus.Export.scripts ++
  Indexed.Vectors.examples

theorem accepted : scripts.all (fun c => c.2.check) := by
  simp only [scripts,List.all_append,initial_accepted,programs_accepted,layers_accepted,
    reflections_accepted,Calculus.Export.accepted,Indexed.Vectors.accepted,Bool.and_self]

theorem named {s : String} {c : Certificate} (h : (s,c) ∈ scripts) : c.check :=
  List.all_eq_true.mp accepted _ h

end ProofSTT.Foundation.Universe.Examples
