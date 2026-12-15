import ProofSTT.Foundation.Universe.Calculus.Auto.Formation

/-! Bidirectional construction. Expected types guide unannotated
pairs, proof terms and erased eliminators. Synthesis produces the
same source trees a human would supply. -/
namespace ProofSTT.Foundation.Universe.Calculus.Auto
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u
open Check (levels declarations)
open Sorts (hasSort productAt lambdaAt applyAt imax motiveAt)
open Sequent
open E (scopedAt)

variable {Γ Δ : List E} {a b c d t x y f g p q r : E}
  {i j k n h : Nat} {s : Judgment}

def checkLambda (s : Search h) (Γ : List E) (j : Nat) (a t b : E) :
    Option (Typing h Γ (.lam j a t) (.pi j a b)) := do
  let ⟨_,u⟩ ← s.kind Γ a
  return .lam u (← s.form (a::Γ) b j) (← s.check (a::Γ) t b)

def checkPair (s : Search h) (Γ : List E) (x y a b : E) :
    Option (Typing h Γ (.pair x y) (.sigma a b)) := do
  let ⟨_,u⟩ ← s.kind Γ a
  let ⟨_,v⟩ ← s.kind (a::Γ) b
  return .pair u v (← s.check Γ x a) (← s.check Γ y (b.inst x))

def checkProof (s : Search h) (Γ : List E) (a : E) : Option (Typing h Γ .trivial a) :=
  match a with
  | .equal x y => do
    let ⟨b,u⟩ ← s.infer Γ x
    return .intro u (← s.check Γ y b) (← s.convert Γ x y)
  | .trunc (.singleton v) => some (.witness (.singleton v) (.point v))
  | _ => none

def check (s : Search h) (Γ : List E) (t a : E) : Option (Typing h Γ t a) :=
  match t with
  | .var n => do
    let ⟨_,v⟩ ← lookup Γ n
    s.adjust (.var v) a
  | .point v => s.adjust (.point v) a
  | .trivial => checkProof s Γ a
  | .lam j d t => do
    if let .pi k _ b := a then
      if j = k then
        if let some v := checkLambda s Γ j d t b then return ← s.adjust v a
    let b ← guess (d::Γ) t
    s.adjust (← checkLambda s Γ j d t b) a
  | .apply j f x => do
    let .pi k d b ← guess Γ f | none
    if j ≠ k then return ← none
    let ⟨_,u⟩ ← s.kind Γ d
    let v ← s.form (d::Γ) b j
    s.adjust (.app u v (← s.check Γ f (.pi j d b)) (← s.check Γ x d)) a
  | .pair x y => do
    if let .sigma d b := a then
      if let some v := checkPair s Γ x y d b then return ← s.adjust v a
    let d ← guess Γ x
    let b ← guess Γ y
    s.adjust (← checkPair s Γ x y d b.shift) a
  | .fst p => do
    let ⟨.sigma d b,w⟩ ← s.infer Γ p | none
    let ⟨_,u⟩ ← s.kind Γ d
    let ⟨_,v⟩ ← s.kind (d::Γ) b
    s.adjust (.fst u v w) a
  | .snd p => do
    let ⟨.sigma d b,w⟩ ← s.infer Γ p | none
    let ⟨_,u⟩ ← s.kind Γ d
    let ⟨_,v⟩ ← s.kind (d::Γ) b
    s.adjust (.snd u v w) a
  | .classOf d r x => do
    let ⟨_,u⟩ ← s.kind Γ d
    let ⟨_,v⟩ ← s.kind Γ r
    s.adjust (.classOf u v (← s.check Γ x d)) a
  | .collapse (.singleton v) b => do
    let d := E.singleton v
    if sc : a.shift.scopedAt (Γ.length+1) then
      let ⟨_,m⟩ ← s.kind (.trunc d::Γ) a.shift
      let body ← s.check (d::Γ) b ((a.shift.inst .trivial).shift)
      let k ← s.constant Γ d b
      let p := Deriv.witness (.singleton v) (.point v)
      let e := Deriv.collapse sc (.singleton v) m p body k
      return (E.inst_shift a .trivial) ▸ e
    none
  | .descend q b => do
    let ⟨.quot d r,p⟩ ← s.infer Γ q | none
    let ⟨_,u⟩ ← s.kind Γ d
    let ⟨_,v⟩ ← s.kind Γ r
    if sc : a.shift.scopedAt (Γ.length+1) then
      let ⟨_,m⟩ ← s.kind (.quot d r::Γ) a.shift
      let body ← s.check (d::Γ) b (a.shift.atClass d r)
      let k ← s.assent Γ d r b
      let e := Deriv.descend sc u v m p body k
      return (E.inst_shift a q) ▸ e
    none
  | t => do
    let ⟨i,p⟩ ← s.kind Γ t
    if k : i ≤ h then s.adjust (.name p k) a else none

end ProofSTT.Foundation.Universe.Calculus.Auto
