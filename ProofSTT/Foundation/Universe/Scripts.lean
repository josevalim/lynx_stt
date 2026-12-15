import ProofSTT.Foundation.Universe.Kernel

/-!
Sample derivations. The ordinary subtyping stream is also the proof
language of the universe, dependent type and W-type rules.
-/
namespace ProofSTT.Foundation.Universe.Examples
open Check
open Omega (Term typed)
open Omega.Term (truth top inc single eqv every everyType)

abbrev Script := List Rule

def theoremOf (p : Term) (rs : Script) (height := 0) : Certificate :=
  ⟨levels height,truth,p,rs⟩
def naming (r : Naming) (rs : Script := []) (height := 0) :=
  theoremOf r.title (.naming r :: rs) height
def data (r : Data) (rs : Script) :=
  theoremOf r.title (.data r :: rs)
def tree (r : Tree) (rs : Script) :=
  theoremOf r.title (.tree r :: rs)
def mapping (r : Omega.Check.MapRule) (rs : Script) (height := 0) :=
  theoremOf (mapTitle r) (.map r :: rs) height
def formation (d : Term) (r : Formation) (rs : Script) (height := 0) :=
  theoremOf (named d r.result) (.formation d r :: rs) height

def refl : Script := [.order .refl]
def hyp (i : Nat) : Script := [.order (.hyp i)]
def both (p q : Script) := Rule.order .both :: (p ++ q)
def universal (p : Script) := both refl (.bind .interR :: p)
def generalize (p : Script) := both refl (.bind .allR :: p)
def inside (x y : Term) (rs : Script) := Rule.derived (.internal x y) :: rs
def typedHyp (i : Nat) (x y : Term) := both (hyp i) (inside x y (hyp (i+1)))
def self (x : Term) := both (inside x x refl) (inside x x refl)
def outer : Script := [.naming .outer]
def closed : Nat → Script
  | 0 => [.naming (.least .bot),.derived (.internal .bot names),.order .bot]
  | i+1 => .naming (.grow (inner i)) :: closed i

def sm (a : Term) (p : Script) := Rule.naming (.smallOf names a) :: p
def natSmall := sm numbers (.formation names .naturals :: outer)
def emptySmall := sm .bot (.formation names .empty :: outer)
def x := Term.var 0
def idFn (a : Term) := lam a x
def idSpace (a : Term) := piTy a a.up
def introId (a : Term) (s : Script) :=
  Rule.map (.intro a a.up x) :: (s ++ typedHyp 0 x a.up)
def num0 := both [.order (.literal .nil)] (inside truth numbers [.numeral])

def polyBody := readSet x
def polyType := piTy (inner 0) (idSpace polyBody)
def polyFn := lam (inner 0) (idFn polyBody)

def openPoly : Script :=
  .naming (.read (inner 0) x) :: (closed 0 ++ typedHyp 0 x (inner 0))

/-- λ X:U₀. λ x:El X. x -/
def polyId : Certificate :=
  mapping (.intro (inner 0) (idSpace polyBody) (idFn polyBody))
    (hyp 0 ++ introId polyBody (.naming (.smallOf (inner 0) polyBody) :: openPoly)) 1

/-- The entire dependent function space has a code in U₁. -/
def polyFormation : Certificate :=
  let step := Term.join (inner 0) (.box (inner 0))
  let lower : Script := [.order .inl,.order .refl]
  let raise := inside (inner 0) (inner 1)
    (.order (.trans step) :: (lower ++ [.derived .external,.naming (.contains step)]))
  let body := Rule.formation (inner 0) (.pi polyBody polyBody.up) ::
      (closed 0 ++ openPoly ++ [.naming (.read (inner 0) (.var 1))] ++
        closed 0 ++ typedHyp 2 (.var 1) (inner 0))
  formation (inner 1) (.pi (inner 0) (idSpace polyBody))
    (closed 1 ++ [.naming (.next (inner 0))] ++ hyp 0 ++
      [.naming (.move (inner 0) (inner 1) (idSpace polyBody))] ++ raise ++ body) 1

def natId := mapping (.intro numbers numbers.up x) (natSmall ++ typedHyp 0 x numbers.up)
def natApp := mapping (.apply numbers numbers.up (idFn numbers) truth) (natId.proof ++ num0)
def natEta := mapping (.eta numbers numbers.up (idFn numbers)) natId.proof
def natBeta :=
  let P := sumTy numbers x
  mapping (.beta numbers x truth)
    (sm P ([.formation names (.sigma numbers x)] ++ outer ++
      [.formation names .naturals] ++ outer ++ [.formation names (.sub x numbers)] ++ outer ++
      [.formation names .naturals] ++ outer ++ hyp 1) ++ num0)
def natExt :=
  let f := idFn numbers
  mapping (.ext numbers numbers.up f f) (natId.proof ++ natId.proof ++ self (app f.up x))
def numPair := data (.pair numbers numbers truth truth) (num0 ++ num0)
def zeroEq := data (.equal truth truth) ([.order (.literal .nil)] ++ self truth)

open W.Fan (shape arity)
def forest := wType shape arity
def treeFormation : Certificate :=
  formation names (.w shape arity) (outer ++
    [.formation names (.join truth W.Fan.tag)] ++ outer ++
    [.formation names (.literal .nil)] ++ outer ++
    [.formation names (.literal (.atom "branch"))] ++ outer ++
    [.formation names (.sub arity numbers)] ++ outer ++
    [.formation names .naturals] ++ outer ++ [.bind .unionL,.order .refl])

def treeInduction : Certificate :=
  let p := inc x (.prod shape top)
  tree (.induct shape arity p)
    (inside (.prod (.var 1) x) (.prod shape top) [.order .prod,.order (.hyp 3),.order .top])

def rootStep := Term.var 2
def stepProof (a : Term) := universal (universal (universal (typedHyp 4 rootStep a)))

def rootFunction : Certificate :=
  tree (.function shape arity shape rootStep)
    (sm shape ([.formation names (.join truth W.Fan.tag)] ++ outer ++
      [.formation names (.literal .nil)] ++ outer ++
      [.formation names (.literal (.atom "branch"))] ++ outer) ++
      sm arity ([.formation names (.sub arity numbers)] ++ outer ++
        [.formation names .naturals] ++ outer ++ [.bind .unionL,.order .refl]) ++ stepProof shape)

def noChildren := lam .bot x
def emptyIntro : Script :=
  [.map (.intro .bot (wType numbers .bot) x)] ++ emptySmall ++
    [.order (.empty x),.order (.hyp 0),.order (.hyp 1)]
def leafIntro : Certificate :=
  tree (.intro numbers .bot truth noChildren) (num0 ++ emptyIntro)
def treeCompute : Certificate :=
  tree (.compute numbers .bot numbers rootStep (.prod truth noChildren))
    (emptySmall ++ stepProof numbers ++ leafIntro.proof)
def treeBeta : Certificate :=
  tree (.beta numbers .bot numbers rootStep truth noChildren)
    (emptySmall ++ stepProof numbers ++ num0 ++ emptyIntro)

end ProofSTT.Foundation.Universe.Examples
