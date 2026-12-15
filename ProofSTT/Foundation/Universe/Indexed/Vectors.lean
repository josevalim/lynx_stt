import ProofSTT.Foundation.Universe.Scripts

/-!
A declaration for vectors of natural numbers. The field package of
cons contains the predecessor and the element. The recursive argument
at the unique position must have exactly the predecessor's length.
-/
namespace ProofSTT.Foundation.Universe.Indexed.Vectors
open Omega (Term typed)
open Omega.Term (truth top inc eqv single every)
open Universe.Examples
open Check (FamilyRule)

def zero : Constructor := ⟨"nil",truth,truth,.bot,truth⟩
def fields := sumTy numbers numbers
def next : Constructor :=
  ⟨"cons",fields,.prod truth (projL x),truth,projL (.var 1)⟩
def vec : Decl := ⟨numbers,[zero,next]⟩
def literal : Script := [.order (.literal .nil)]
def unitIntro := both literal (inside truth truth refl)
def form (r : Check.Formation) := Rule.formation names r :: outer

def first (i j : Nat) : Script :=
  .data (.left numbers numbers (.var i)) :: typedHyp j (.var i) fields

def component (q : Term) (p : Script) (left : Bool) : Script :=
  .order (.trans q) :: (p ++ [if left then .order .left else .order .right,.order .refl])

def memberProof (t a : Term) (p : Script) :=
  Rule.derived .external :: component (typed t a) p false

/-- Derive successor introduction by rolling the least fixed point. -/
def successor (t : Term) (p : Script) : Script :=
  let b := Term.join truth (.prod truth x)
  let fixed : Script := [.derived (.fixed b),.derived (.positive b)]
  let roll := Rule.derived .external :: component (eqv numbers (b.inst numbers)) fixed false
  let pair := Rule.order (.paired truth t) :: (literal ++ component (typed t numbers) p true)
  let sub : Script := [.order (.trans (b.inst numbers)),.order .inr,.order .prod,.order .refl]
  both pair (inside (.prod truth t) numbers (sub ++ memberProof t numbers p ++ roll))

def zeroSpec := both (form (.literal .nil))
  (universal (both num0 (both (form .empty) (universal num0))))

def nextSpec := both (form (.sigma numbers numbers) ++ form .naturals ++ form .naturals)
  (universal (both (successor (projL x) (first 0 0))
    (both (form (.literal .nil)) (universal (first 1 2)))))

def signatureProof := both outer (both (form .naturals) (both zeroSpec (both nextSpec refl)))

def proof (r : FamilyRule) (ps : Script := []) :=
  Rule.indexed vec names r :: (signatureProof ++ ps)

def certify (r : FamilyRule) (ps : Script := []) :=
  theoremOf (r.title vec names) (proof r ps)

def empty := zero.nodeAt truth noChildren
def emptyArgs : Script :=
  [.map (.intro .bot (vec.atIndex truth) x)] ++ emptySmall ++
    [.order (.empty x),.order (.hyp 0),.order (.hyp 1)]
def nilIntro := certify (.intro zero truth noChildren) (unitIntro ++ emptyArgs)

def packet := Term.prod truth truth
def tailMap := lam truth empty
def singleton := next.nodeAt packet tailMap
def lengthOne := next.result.inst packet

def packetIntro : Script := [.data (.pair numbers numbers truth truth)] ++ num0 ++ num0
def packetBeta : Script := [.data (.betaL truth truth)] ++ literal ++ literal
def reverseBeta :=
  let p := eqv (projL packet) truth
  both (component p packetBeta false) (component p packetBeta true)
def tailIntro : Script :=
  [.map (.intro truth (vec.atIndex (projL packet)) empty)] ++
    sm truth (form (.literal .nil)) ++
    [.data (.cast (vec.atIndex x) truth (projL packet) empty)] ++ reverseBeta ++ nilIntro.proof
def consIntro := certify (.intro next packet tailMap) (packetIntro ++ tailIntro)
def asVector := certify (.forget singleton lengthOne) consIntro.proof
def checkIndex := certify (.indexEq singleton lengthOne)
  (consIntro.proof ++ [.order (.paired truth (projL packet))] ++ literal ++
    component (typed (projL packet) numbers) ([.data (.left numbers numbers packet)] ++ packetIntro) true)

/-- The length function uses the recursive result at the unique
position. It does not read the stored length. -/
def previous := app x truth
def branches : List Branch :=
  [⟨"nil",truth⟩,⟨"cons",.prod truth previous⟩]
def recursiveResult : Script :=
  let b := Term.iUnion (app (.var 2) x) numbers
  let p := Rule.map (.apply truth b x truth) ::
    (typedHyp 0 x (piTy truth b) ++ unitIntro)
  let t := b.inst truth
  both (component (typed previous t) p true)
    (inside previous numbers ([.order (.trans t)] ++ memberProof previous t p ++ [.bind .unionL,.order .refl]))

def steps := universal (universal (universal num0)) ++
  universal (universal (universal (successor previous recursiveResult)))

def lengthFn := certify (.function numbers branches) steps
def compute := certify (.compute numbers branches singleton) (asVector.proof ++ steps)
def beta := certify (.beta numbers branches next packet tailMap) (packetIntro ++ tailIntro ++ steps)

def induction : Certificate :=
  let target := indexedBy numbers
  let branch := fun (k : Constructor) (ps : Script) =>
    universal (universal (inside (.prod k.label.up x) target
      ([.order .prod,.order .prod] ++ ps ++ [.order .top,.order .top])))
  certify (.induct (inc x target))
    (branch zero [.numeral] ++ branch next
      (memberProof (.prod truth (projL (.var 1))) numbers
        (successor (projL (.var 1)) (first 1 2))))

def examples : List (String × Certificate) := [
  ("vecForm",certify .form), ("vecFiber",certify (.fiber truth) num0),
  ("vecMonotone",certify .increasing), ("vecUnfold",certify .unfold),
  ("vecNil",nilIntro), ("vecCons",consIntro),
  ("vecIndex",certify (.index singleton) asVector.proof), ("vecIndexEq",checkIndex),
  ("vecInduction",induction), ("vecLength",lengthFn),
  ("vecCompute",compute), ("vecBeta",beta)
]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem accepted : examples.all (fun c => c.2.check) := by decide +kernel

end ProofSTT.Foundation.Universe.Indexed.Vectors
