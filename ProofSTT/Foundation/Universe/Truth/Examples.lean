import ProofSTT.Foundation.Universe.Program.Examples
import ProofSTT.Foundation.Universe.Strata.Examples

/-! Reflection transports a verified inclusion. The executable example
still contains the entire structural proof about copying every list. -/
namespace ProofSTT.Foundation.Universe.Examples
open Check Strata
open Omega (Term)
open Omega.Term (truth top inc)

def reflect (r : Reflection) (s : Script := []) :=
  theoremOf r.title (.reflect r :: .layer .start :: .order (.hyp 0) :: s) 1

def readMixed := reflect (.read (inner 0) reflectMixed)
def reflectTest := reflect (.test (inner 0) truth top)
def reflectYes := reflect (.quote (inner 0) .bot truth)
  (inside .bot truth [.order .bot])
def reflectBack := reflect (.unquote (inner 0) .bot truth) reflectYes.proof
def reflectCopy := reflect (.direct (inner 0) (.lit copyFn) (T.pi copyDomain (.var 0)))
  (inside (Program.base (.lit copyFn)) (Program.base (T.pi copyDomain (.var 0)))
    [.lower (.runtime copyProof)])
def universalRuntime : Certificate :=
  let r := Reflection.runtime x (.arr (.var 0) .bot)
  layer (.forallIntro r.title) [.reflect r,.order (.hyp 0)]

def reflections : List (String × Certificate) := [
  ("anyRuntime",universalRuntime), ("readMixed",readMixed),
  ("reflectTest",reflectTest), ("reflectYes",reflectYes),
  ("reflectBack",reflectBack), ("reflectCopy",reflectCopy)
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem reflections_accepted : reflections.all (fun c => c.2.check) := by decide +kernel

end ProofSTT.Foundation.Universe.Examples
