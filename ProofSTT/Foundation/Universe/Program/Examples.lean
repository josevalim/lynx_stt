import ProofSTT.Foundation.Universe.Scripts
import ProofSTT.Foundation.Examples

/-!
Copy is verified by structural recursion over all finite lists.
The zero-height proof in the large model uses that actual stream
to identify the resulting graph with the mathematical identity.
-/
namespace ProofSTT.Foundation.Universe.Examples
open Omega (Term typed)
open Omega.Term (truth top inc single eqv every everyType)
open Program

def program (r : Check.Execution) (rs : Script := []) :=
  theoremOf r.title (.program r :: rs)

def copyFn := Val.closure Foundation.Examples.listCopy.erase []
def copyCode := Term.lit copyFn
def copyDomain := T.top.listOf
def allLists := base copyDomain
def copyProof := Bundle.mk [] Foundation.Examples.copy.certificate

def copyContract := program (.dependent copyFn copyDomain (.var 0))
  [.lower (.runtime copyProof)]

def copyGraph := program (.table copyCode allLists (base (.var 0))) copyContract.proof

def copySpec := program (.specify copyCode allLists (base (.var 0)) x)
  (copyContract.proof ++ hyp 0 ++ [.order .right,.order .refl])

def listsIdentity := mapping (.intro allLists allLists.up x)
  ([.program (.smallBase copyDomain)] ++ typedHyp 0 x allLists.up)

def copyCheck := program (.verify copyCode allLists allLists.up (idFn allLists))
  (copySpec.proof ++ listsIdentity.proof)

def copyExists := program (.witness copyCode allLists (idFn allLists)) copySpec.proof

def thunkGraph := program (.table (.lit Thunks.count) (base Thunks.chain) (base T.nat.up))
  [.program (.total Thunks.count Thunks.chain .nat),
   .lower (.runtime ⟨[],Thunks.total.certificate⟩)]

def anti : Certificate :=
  let ty := mapping (.intro funs (.join truth (.lit (.atom "ok"))) opposite)
    (sm funs [.formation names (.arr .bot .bot),.naming .outer] ++
    [.program (.branch selfCall .nil (.atom "ok"))])
  let diag := program (.separate funs opposite)
    [.order .refl,.program (.flip selfCall .nil (.atom "ok")),.order .apart]
  theoremOf separation (both ty.proof diag.proof)

def programs : List (String × Certificate) := [
  ("runtime",Certificate.program copyProof),
  ("copyContract",copyContract),("copyGraph",copyGraph),
  ("copySpec",copySpec),("copyCheck",copyCheck),("copyExists",copyExists),
  ("thunkGraph",thunkGraph),("noncomputable",anti)
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem programs_accepted : programs.all (fun c => c.2.check) := by decide +kernel

end ProofSTT.Foundation.Universe.Examples
