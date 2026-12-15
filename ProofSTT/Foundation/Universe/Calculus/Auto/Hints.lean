import ProofSTT.Foundation.Universe.Calculus.Scope

/-! Syntactic guesses for missing annotations. Every proposed type
or reduction is independently justified by a source derivation. -/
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

def lookup : (Γ : List E) → (n : Nat) → Option {a // Lookup Γ n a}
  | [], _ => none
  | a::_, 0 => some ⟨a.shift,.here⟩
  | _::Γ, n+1 => do
    let ⟨b,e⟩ ← lookup Γ n
    return ⟨b.shift,.there e⟩

def guess (Γ : List E) : E → Option E
  | .core _ => none
  | .var n => (lookup Γ n).map Subtype.val
  | .sort i => some (.sort (i+1))
  | .void => some (.sort 0)
  | .singleton _ => some (.sort 1)
  | .point v => some (.singleton v)
  | .pi j a _ => do
    let .sort i ← guess Γ a | none
    return .sort (imax i j)
  | .lam j a t => do
    return .pi j a (← guess (a::Γ) t)
  | .apply j f x => do
    let .pi k _ b ← guess Γ f | none
    if j = k then return b.inst x else none
  | .sigma a b => do
    let .sort i ← guess Γ a | none
    let .sort j ← guess (a::Γ) b | none
    return .sort (pairLevel i j)
  | .pair x y => do
    return .sigma (← guess Γ x) (← guess Γ y).shift
  | .fst p => do
    let .sigma a _ ← guess Γ p | none
    return a
  | .snd p => do
    let .sigma _ b ← guess Γ p | none
    return b.inst (.fst p)
  | .equal _ _ | .trunc _ => some (.sort 0)
  | .trivial => some (.equal (.point .nil) (.point .nil))
  | .quot a _ => do
    let .sort i ← guess Γ a | none
    return .sort (i-1+1)
  | .classOf a r _ => some (.quot a r)
  | .collapse a t => do
    let b ← guess (a::Γ) t
    return b.inst .trivial
  | .descend q t => do
    let .quot a _ ← guess Γ q | none
    let b ← guess (a::Γ) t
    return b.inst .trivial

def level (Γ : List E) (a : E) : Option Nat := do
  let .sort i ← guess Γ a | none
  return i

abbrev Conv (h : Nat) (Γ : List E) (x y : E) := Deriv h Γ (.convert x y)
abbrev Formation (h : Nat) (Γ : List E) (a : E) (i : Nat) := Deriv h Γ (.form a i)
abbrev Typing (h : Nat) (Γ : List E) (x a : E) := Deriv h Γ (.typed x a)
abbrev Step (h : Nat) (Γ : List E) (t : E) := Σ x, Conv h Γ t x

structure Search (h : Nat) where
  form : ∀ (Γ : List E) (a : E) (i : Nat), Option (Formation h Γ a i)
  check : ∀ (Γ : List E) (x a : E), Option (Typing h Γ x a)
  convert : ∀ (Γ : List E) (x y : E), Option (Conv h Γ x y)
  reduce : ∀ (Γ : List E) (t : E), Option (Step h Γ t)

def Search.kind (s : Search h) (Γ : List E) (a : E) : Option (Σ i, Formation h Γ a i) := do
  let i ← level Γ a
  return ⟨i,← s.form Γ a i⟩

def Search.infer (s : Search h) (Γ : List E) (t : E) : Option (Σ a, Typing h Γ t a) := do
  let a ← guess Γ t
  return ⟨a,← s.check Γ t a⟩

/-- Conversion at a type boundary requires both equality and
a proof of the formation of the target. -/
def Search.adjust (s : Search h) (p : Typing h Γ t a) (b : E) : Option (Typing h Γ t b) := do
  if e : a = b then return e ▸ p
  let ⟨_,u⟩ ← s.kind Γ b
  return .convert p u (← s.convert Γ a b)

end ProofSTT.Foundation.Universe.Calculus.Auto
