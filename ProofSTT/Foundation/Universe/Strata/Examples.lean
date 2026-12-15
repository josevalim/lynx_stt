import ProofSTT.Foundation.Universe.Scripts

/-! No declared heights are required for level-polymorphic statements.
Lifting every subset of an entire domain does require a larger level. -/
namespace ProofSTT.Foundation.Universe.Examples
open Check Strata
open Omega (Term)
open Omega.Term (truth top inc every eqv)

def layer (r : Layer) (s : Script := []) (n := 0) :=
  theoremOf r.title (.layer r :: s) n
def forStrata (r : Layer) (s : Script) :=
  layer (.forallIntro r.title) (.layer r :: s)
def forIndices (r : Layer) :=
  theoremOf (every numbers r.title) (universal (.layer r :: typedHyp 0 x numbers.up))
def forBoth (r : Layer) :=
  layer (.forallIntro (every numbers r.title))
    (universal (.layer r :: hyp 2 ++ typedHyp 0 x numbers.up))
def twoStrata (r : Layer) :=
  layer (.forallIntro (throughout r.title)) [.layer (.forallIntro r.title),.layer r,
    .order (.hyp 1),.order (.hyp 0)]

def reflectMixed : Term := .all (.iUnion (.var 0)
  (.box (.prod (.var 0) (.arr (.var 1) (.neg (.var 0))))))

def towerGrowth : Script := [.layer .start,.layer (.grow (inner 0)),.layer .start,
    .naming (.next (inner 0)),.order (.hyp 0)]

def layers : List (String × Certificate) := [
  ("heredity",layer .outer),
  ("layerZero",layer .zero),
  ("allLayers",forIndices (.index x)),
  ("successor",forIndices (.stepAt x)),
  ("bounded",forIndices (.upper x)),
  ("wellFounded",layer (.induction (closedTy x)) [.layer (.closed x),.order (.hyp 1)]),
  ("allClosed",layer (.specialize names (closedTy x))
    [.layer .outer,.layer (.induction (closedTy x)),.layer (.closed x),.order (.hyp 1)]),
  ("noSelf",forStrata (.self x) []),
  ("noDomain",forStrata (.outside x) [.layer (.closed x),.order (.hyp 0)]),
  ("proper",forStrata (.size x) (hyp 0)),
  ("trichotomy",twoStrata (.compare (.var 1) x)),
  ("strictOrder",twoStrata (.smaller (.var 1) x)),
  ("noGap",twoStrata (.gap (.var 1) x)),
  ("inclusion",layer (.embed (inner 0) (inner 1)) towerGrowth 1),
  ("liftDomain",layer (.lift (inner 0) (inner 1) (domainTy (inner 0)))
    (towerGrowth ++ inside (domainTy (inner 0)) (domainTy (inner 0)) refl) 1),
  ("limit",layer .limit),
  ("leastLimit",layer (.least limitTy)
    ([.layer (.closed limitTy),.layer .limit] ++ (forIndices (.upper x)).proof)),
  ("modelBound",forStrata (.bound x reflectMixed) [.layer (.closed x),.order (.hyp 0)]),
  ("cutoff",forBoth (.cut (.var 1) x)),
  ("room",forBoth (.room (.var 1) x)),
  ("localLimit",forStrata (.ceiling x) (hyp 0)),
  ("outerModel",layer (.full reflectMixed))
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem layers_accepted : layers.all (fun c => c.2.check) := by decide +kernel

end ProofSTT.Foundation.Universe.Examples
