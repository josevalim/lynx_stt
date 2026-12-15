import ProofSTT.Foundation.Universe.Calculus.Auto.Hints

/-! Synthesize a type formation tree, checking the result sort of
each product and allowing cumulativity only in the upward direction. -/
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

def promote (p : Formation h Γ a i) (j : Nat) : Option (Formation h Γ a j) :=
  if e : i = j then some (e ▸ p)
  else if l : i ≤ j then some (.up p l) else none

def form (s : Search h) (Γ : List E) (x : E) (k : Nat) :
    Option (Formation h Γ x k) :=
  match x with
  | .sort i => if d : i ≤ h then promote (.universe d) k else none
  | .void => promote .void k
  | .singleton v => promote (.singleton v) k
  | .pi j a b => do
    let ⟨_,u⟩ ← s.kind Γ a
    promote (.product u (← s.form (a::Γ) b j)) k
  | .sigma a b => do
    let ⟨_,u⟩ ← s.kind Γ a
    let ⟨_,v⟩ ← s.kind (a::Γ) b
    promote (.sigma u v) k
  | .equal t u => do
    let ⟨a,d⟩ ← s.infer Γ t
    promote (.equality d (← s.check Γ u a)) k
  | .trunc a => do
    let ⟨_,u⟩ ← s.kind Γ a
    promote (.trunc u) k
  | .quot a r => do
    let ⟨_,u⟩ ← s.kind Γ a
    let ⟨_,v⟩ ← s.kind Γ r
    promote (.quot u v) k
  | t => do
    let i ← level Γ t
    if d : i ≤ h then promote (.read (← s.check Γ t (.sort i)) d) k else none

def Search.assent (s : Search h) (Γ : List E) (a r t : E) :
    Option (Deriv h Γ (.respects a r t)) := do
  let ⟨_,u⟩ ← s.kind Γ a
  let ⟨_,v⟩ ← s.kind Γ r
  if sc : t.scopedAt (Γ.length+1) then
    if eq : t.term.up = t.term.under then
      if w : (Check.Classes.along (context h Γ) a.el r.el).all
          (fun c => c.1.valid (Γ.length+2) && c.2.valid (Γ.length+2)) then
        return .respect sc u v (by
          unfold Along
          rw [← eq]
          exact same w (Omega.Term.valid_up (E.typed_scope sc)))
  none

def Search.constant (s : Search h) (Γ : List E) (a t : E) :
    Option (Deriv h Γ (.constant a t)) := do
  let ⟨_,u⟩ ← s.kind Γ a
  let x := t.inst .trivial
  if e : x.shift = t then
    if k : t.scopedAt (Γ.length+1) then
      let p : Conv h (a::Γ) x.shift t := by rw [e]; exact .identical k
      return .factor u p
  let ⟨b,w⟩ ← s.infer (a::Γ) t
  return .proofs u (← s.form (a::Γ) b 0) w

end ProofSTT.Foundation.Universe.Calculus.Auto
