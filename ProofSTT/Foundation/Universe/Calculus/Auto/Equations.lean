import ProofSTT.Foundation.Universe.Calculus.Auto.Context

/-! User-supplied computation equations are ordinary proof streams.
Matching an expression never suffices. Replay checks the exact pair
of translations under the current binders and size hypotheses. -/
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


structure Rewrite where
  lhs : E
  rhs : E
  proof : List Rule

def Rewrite.ofDeriv (d : Conv h [] x y) : Rewrite :=
  ⟨x,y,d.certificate.proof⟩

def Rewrite.goal (h : Nat) (Γ : List E) (r : Rewrite) : Omega.Check.Goal :=
  ⟨Γ.length,context h Γ,truth,eqv r.lhs.term r.rhs.term⟩

def Rewrite.use (h : Nat) (Γ : List E) (t : E) (r : Rewrite) : Option (Step h Γ t) := do
  if e : r.lhs = t then
    if r.rhs = t then return ← none
    if l : r.lhs.scopedAt Γ.length then
      if k : r.rhs.scopedAt Γ.length then
        if w : replay r.proof [r.goal h Γ] then
          let p : Conv h Γ (.core r.lhs.term) (.core r.rhs.term) := .coreEq ⟨r.proof,w⟩
          let v : Conv h Γ r.lhs r.rhs := .trans (.expand l) (.trans p (.symm (.expand k)))
          return ⟨r.rhs,e ▸ v⟩
  none

theorem Rewrite.replayed {r : Rewrite} {z : Step h Γ t}
    (k : r.use h Γ t = some z) : replay r.proof [r.goal h Γ] := by
  apply Classical.byContradiction
  intro v
  simp [use,v] at k

def reduceWith (rules : List Rewrite) (s : Search h) (Γ : List E) (t : E) :
    Option (Step h Γ t) :=
  root s Γ t <|> rules.findSome? (Rewrite.use h Γ t) <|> nested s Γ t

end ProofSTT.Foundation.Universe.Calculus.Auto
