import ProofSTT.Foundation.Universe.Calculus.Auto.Typing

/-! Local computation rules with checked premises. Tag mismatch,
failed type checking or absent agreement evidence leaves the redex
untouched. No evaluation result is accepted as evidence by itself. -/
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

def useAt (t : E) (p : Conv h Γ x y) : Option (Step h Γ t) :=
  if e : x = t then some ⟨y,e ▸ p⟩ else none

def root (s : Search h) (Γ : List E) (t : E) : Option (Step h Γ t) := do
  match t with
  | .apply j (.lam k a b) x =>
    if j ≠ k then return ← none
    let ⟨_,u⟩ ← s.kind Γ a
    let ⟨d,w⟩ ← s.infer (a::Γ) b
    let v ← s.form (a::Γ) d j
    useAt t (.beta u v w (← s.check Γ x a))
  | .fst (.pair x y) =>
    let ⟨_,u⟩ ← s.infer Γ x
    let ⟨_,v⟩ ← s.infer Γ y
    useAt t (.betaL u v)
  | .snd (.pair x y) =>
    let ⟨_,u⟩ ← s.infer Γ x
    let ⟨_,v⟩ ← s.infer Γ y
    useAt t (.betaR u v)
  | .pair (.fst p) (.snd q) =>
    if p ≠ q then return ← none
    let ⟨.sigma a b,w⟩ ← s.infer Γ p | none
    let ⟨_,u⟩ ← s.kind Γ a
    let ⟨_,v⟩ ← s.kind (a::Γ) b
    useAt t (.pairEta u v w)
  | .lam j a (.apply k f (.var 0)) =>
    if j ≠ k then return ← none
    let g := f.inst .trivial
    if g.shift ≠ f then return ← none
    let ⟨.pi l d b,w⟩ ← s.infer Γ g | none
    if l ≠ j ∨ a ≠ d then return ← none
    let ⟨_,u⟩ ← s.kind Γ d
    useAt t (.eta u (← s.form (d::Γ) b l) w)
  | .descend (.classOf a r x) b =>
    let ⟨_,u⟩ ← s.kind Γ a
    let ⟨_,v⟩ ← s.kind Γ r
    let w ← s.check Γ x a
    let c ← s.assent Γ a r b
    if k : b.scopedAt (Γ.length+1) then useAt t (.quotientBeta k u v w c) else none
  | .collapse (.singleton v) b =>
    let k ← s.constant Γ (.singleton v) b
    useAt t (.collapseBeta (.point v) k)
  | _ => none

end ProofSTT.Foundation.Universe.Calculus.Auto
