import ProofSTT.Foundation.Universe.Calculus.Auto.Redex

/-! Try the outermost redex first. Otherwise try each immediate
subexpression, lifting a successful step through a checked context. -/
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

def inside (s : Search h) (Γ : List E) (t x template : E) : Option (Step h Γ t) := do
  let ⟨_,u⟩ ← s.reduce Γ x
  if sc : template.scopedAt (Γ.length+1) then useAt t (.congr sc u) else none

def below (s : Search h) (Γ : List E) (t a b : E) (k : Binding) : Option (Step h Γ t) :=
  inside s Γ t a (k.wrap (.var 0) b.under) <|> do
    if sc : a.scopedAt Γ.length then
      let ⟨_,e⟩ ← s.reduce (a::Γ) b
      useAt t (.under k sc e)
    else none

def binary (s : Search h) (Γ : List E) (t l r : E) (k : E → E → E) : Option (Step h Γ t) :=
  inside s Γ t l (k (.var 0) r.shift) <|> inside s Γ t r (k l.shift (.var 0))

def nested (s : Search h) (Γ : List E) (t : E) : Option (Step h Γ t) :=
  do match t with
  | .pi i a b => below s Γ t a b (.pi i)
  | .lam i a b => below s Γ t a b (.lam i)
  | .sigma a b => below s Γ t a b .sigma
  | .collapse a b => below s Γ t a b .collapse
  | .descend a b => below s Γ t a b .descend
  | .pair x y => binary s Γ t x y .pair
  | .apply i x y => binary s Γ t x y (.apply i)
  | .equal x y => binary s Γ t x y .equal
  | .quot a r => binary s Γ t a r .quot
  | .classOf a r x =>
    inside s Γ t a (.classOf (.var 0) r.shift x.shift) <|>
    inside s Γ t r (.classOf a.shift (.var 0) x.shift) <|>
    inside s Γ t x (.classOf a.shift r.shift (.var 0))
  | .fst p => inside s Γ t p (.fst (.var 0))
  | .snd p => inside s Γ t p (.snd (.var 0))
  | .trunc p => inside s Γ t p (.trunc (.var 0))
  | _ => none

def reduce (s : Search h) (Γ : List E) (t : E) : Option (Step h Γ t) :=
  root s Γ t <|> nested s Γ t

/-- Two-sided conversion. If one side is irreducible try the other.
Reflexive comparisons still check scope of the whole raw expression. -/
def convert (s : Search h) (Γ : List E) (x y : E) : Option (Conv h Γ x y) := do
  if eq : x = y then
    if k : x.scopedAt Γ.length then return eq ▸ (Deriv.identical k : Conv h Γ x x)
    return ← none
  if let some ⟨z,e⟩ := s.reduce Γ x then
    return .trans e (← s.convert Γ z y)
  let ⟨z,e⟩ ← s.reduce Γ y
  return .trans (← s.convert Γ x z) (.symm e)

end ProofSTT.Foundation.Universe.Calculus.Auto
