import ProofSTT.Foundation.Universe.Indexed.Length

/-!
Derive the same length specification in the portable calculus.
The induction motive of the recursor at a vector is the singleton
of its index. The step must therefore return that precise value.
-/
namespace ProofSTT.Foundation.Universe.Indexed.Vectors.Portable
open Omega (Term typed)
open Omega.Term (truth eqv single)
open Universe.Examples

def motive := indexOf x
def pos := Term.var 1
def field := Term.var 2
def predIndex := projL field

def singlePred (i : Nat) :=
  component (typed (projL (.var i)) numbers) (first i (2*i)) true

def via (b : Term) (p q : Script) := Rule.order (.trans b) :: (p ++ q)
def half (l r : Term) (p : Script) (first : Bool) :=
  Rule.derived .external :: component (eqv l r) p first

/-- Under a branch, read the index through both projections of
the parent. The arguments include singleton evidence for the index. -/
def parent (k : Constructor) (idx : Term) (point : Script) : Script :=
  let rest := Term.prod (tagTy k.tag) field
  let lab := Term.prod idx rest
  let node := Term.prod lab pos
  let p : Script := [.order (.paired (tagTy k.tag) field),
    .order (.literal (.atom k.tag)),.order (.hyp 4)]
  let l := Rule.order (.paired idx rest) :: (point ++ p)
  let a := Rule.data (.congr (projL x) (projL node) lab) ::
    Rule.data (.betaL lab pos) :: (l ++ hyp 2)
  let b := Rule.data (.betaL idx rest) :: (point ++ p)
  let fst := half (indexOf node) (projL lab) a
  let snd := half (projL lab) idx b
  both (inside idx (indexOf node) (via (projL lab) (snd false) (fst false)))
    (inside (indexOf node) idx (via (projL lab) (fst true) (snd true)))

def leaf : Script :=
  let node := Term.prod zero.label.up.up pos
  universal (universal (universal
    (.data (.cast x truth (indexOf node) truth) :: (parent zero truth literal ++ unitIntro))))

/-- Under the result graph, children, fields and a fresh output of
the child map, prove that the output's index is the predecessor. -/
def childIndex : Script :=
  let idx := projL (.var 3)
  let b := vec.atIndex (projL (.var 4))
  let arg := Term.var 2
  let useTail := Rule.map (.apply truth b arg truth) ::
    (typedHyp 4 arg (piTy truth b) ++ unitIntro)
  let member := via (app arg truth) (hyp 1)
    (memberProof (app arg truth) (vec.atIndex idx) useTail)
  let got := both (hyp 0) (inside x (vec.atIndex idx) member)
  half (indexOf x) idx (proof (.indexEq x idx) (got ++ singlePred 3)) true

/-- Applying the recursive answers graph at [] has the type of the
child's index. Eliminate the indexed union over the selected child. -/
def predecessor : Script :=
  let b := Term.iUnion (app (.var 2) x) motive
  let p := Rule.map (.apply truth b x truth) :: (typedHyp 0 x (piTy truth b) ++ unitIntro)
  let t := b.inst truth
  both (component (typed previous t) p true)
    (inside previous predIndex
      (via t (memberProof previous t p) (.bind .unionL :: childIndex)))

def cons : Script :=
  let idx := Term.prod truth predIndex
  let node := Term.prod next.label.up.up pos
  let rhs := Term.prod truth previous
  let value := both
    (.order (.paired truth previous) :: (literal ++ component (typed previous predIndex) predecessor true))
    (inside rhs idx ([.order .prod,.order .refl] ++ memberProof previous predIndex predecessor))
  let single := Rule.order (.paired truth predIndex) :: (literal ++ singlePred 2)
  universal (universal (universal
    (.data (.cast x idx (indexOf node) rhs) :: (parent next idx single ++ value))))

def compute : Script :=
  proof (.compute motive branches x) (typedHyp 0 x vec.all ++ leaf ++ cons)

/-- Share the computation proof. Both the computed value and the
stored index are singletons, so the inclusion is an equality. -/
def certificate : Certificate :=
  let out := vec.run branches x
  let k := typed out motive
  let forward := component k (hyp 0) false
  let point := component (typed motive numbers) (proof (.index x) (typedHyp 1 x vec.all)) true
  let back := Rule.order .unique :: (point ++ component k (hyp 0) true ++
    [.derived .external] ++ forward)
  theoremOf correct (universal (.order (.cut truth k) ::
    (compute ++ both forward (inside motive out back))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16384 in
theorem accepted : certificate.check := by decide +kernel

universe u

theorem proves (ρ : Env.{u}) : holds ρ correct :=
  Certificate.sound accepted ρ ground (runtime .nil) rfl

end ProofSTT.Foundation.Universe.Indexed.Vectors.Portable
