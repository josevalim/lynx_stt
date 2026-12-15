import ProofSTT.Foundation.Universe.Calculus.Rules

/-! Every derivation of the source calculus supplies a replayable
sequent. In particular there is no logical predicate or conversion
oracle added to the universe checker. -/
namespace ProofSTT.Foundation.Universe.Calculus
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u
open Check (levels declarations)
open Sorts (hasSort productAt lambdaAt applyAt imax motiveAt)
open Sequent

variable {Γ Δ : List E} {a b c d t x y f g p q r : E}
  {i j k n h : Nat} {s : Judgment}

namespace Deriv

def compile {Γ : List E} {s : Judgment} :
    Deriv h Γ s → Good h Γ → Evidence h Γ s
  | .coreForm p, _ => p.asCode
  | .coreValue _ q, _ => q
  | .coreEq p, _ => p
  | .var v, w => variableProof w v
  | .universe k, w => universeProof w k
  | .up p k, w => lift (p.compile w) k
  | .name p k, w => asType (p.compile w) k
  | .read p k, w => fromType (p.compile w) k
  | .void, w => Calculus.void w
  | .singleton x, w => Calculus.singleton w x
  | .point x, w => Calculus.point w x
  | .product p q, w =>
    let u := p.compile w
    Calculus.product u (q.compile (extended u))
  | .lam p q r, w =>
    let u := p.compile w
    lambda u (q.compile (extended u)) (r.compile (extended u))
  | .app p q r s, w =>
    let u := p.compile w
    call u (q.compile (extended u)) (r.compile w) (s.compile w)
  | .sigma p q, w =>
    let u := p.compile w
    Calculus.sigma u (q.compile (extended u))
  | .pair p q l r, w =>
    let u := p.compile w
    Calculus.pair u (q.compile (extended u)) (l.compile w) (r.compile w)
  | .fst p q r, w =>
    let u := p.compile w
    Calculus.fst u (q.compile (extended u)) (r.compile w)
  | .snd p q r, w =>
    let u := p.compile w
    Calculus.snd u (q.compile (extended u)) (r.compile w)
  | .equality u v, w => Calculus.equality (u.compile w) (v.compile w)
  | .intro u v e, w => equalIntro (u.compile w) (v.compile w) (e.compile w)
  | .J s u v _ e d, w => eliminate s (u.compile w) (v.compile w) (e.compile w) (d.compile w)
  | .convert u _ e, w => Calculus.convert (u.compile w) (e.compile w)
  | .trunc d, w => Calculus.trunc (d.compile w)
  | .witness d u, w => Calculus.witness (d.compile w) (u.compile w)
  | .proofs d p q, w =>
    let l := extended (d.compile w)
    proofBranches (p.compile l) (q.compile l)
  | .factor d e, w => factors (e.compile (extended (d.compile w)))
  | .collapse s d _ e u c, w =>
    let v := d.compile w
    Calculus.collapse s v (e.compile w) (u.compile (extended v)) (c.compile w)
  | .quot d e, w => quotientForm (d.compile w) (e.compile w)
  | .classOf d e u, w => classIntro (d.compile w) (e.compile w) (u.compile w)
  | .identify u v e, w => Calculus.identify (u.compile w) (v.compile w) (e.compile w)
  | .respect _ d e k, w => agree (d.compile w) (e.compile w) k
  | .descend s d e _ p u c, w =>
    let v := d.compile w
    Calculus.descend v (e.compile w) s (p.compile w) (u.compile (extended v)) (c.compile w)
  | .quotientBeta s d e u c, w =>
    Calculus.quotientBeta (d.compile w) (e.compile w) s (u.compile w) (c.compile w)
  | .expand s, w => same w (E.typed_scope s)
  | .identical s, w => same w (E.typed_scope s)
  | .under k s p, w => bindEq k (p.compile (Good.push w (by simp [E.el,E.typed_scope s])))
  | .refl p, w =>
    let q := p.compile w
    same w (Sequent.sub (u := q)).src
  | .symm p, w => Sequent.symm (p.compile w)
  | .trans p q, w => eqTrans (p.compile w) (q.compile w)
  | .congr s e, w => Calculus.congruence s (e.compile w)
  | .beta p q u v, w =>
    let r := p.compile w
    Calculus.beta r (q.compile (extended r)) (u.compile (extended r)) (v.compile w)
  | .eta p q u, w =>
    let r := p.compile w
    Calculus.eta r (q.compile (extended r)) (u.compile w)
  | .ext p q u v e, w =>
    let r := p.compile w
    Calculus.funext r (q.compile (extended r)) (u.compile w) (v.compile w) (e.compile (extended r))
  | .betaL p q, w => Calculus.betaL (p.compile w) (q.compile w)
  | .betaR p q, w => Calculus.betaR (p.compile w) (q.compile w)
  | .pairEta p q u, w =>
    let r := p.compile w
    Calculus.pairEta r (q.compile (extended r)) (u.compile w)
  | .irrel d p q, w => proofIrrel (d.compile w) (p.compile w) (q.compile w)
  | .reflect u v p, w => equalElim (u.compile w) (v.compile w) (p.compile w)
  | .collapseBeta u c, w => Calculus.collapseBeta (u.compile w) (c.compile w)

def certificate (d : Deriv h [] s) : Certificate :=
  (d.compile (Good.nil h)).certificate

theorem accepted (d : Deriv h [] s) : d.certificate.check :=
  (d.compile (Good.nil h)).accepted

theorem sound (d : Deriv h Γ s) (w : Good h Γ) (ρ : Env.{u})
    (k : Check.Satisfies ρ (context h Γ)) : holds ρ s.claim :=
  (d.compile w).sound ρ k _ rfl

theorem closed (d : Deriv h [] s) (k : Supports.{u} h) (ρ : Env.{u}) : holds ρ s.claim :=
  Certificate.sound d.accepted ρ (by simpa [certificate,Sequent.certificate,levels] using k) _ rfl

theorem consistent (k : Supports.{u} h) (t : E) : ¬Nonempty (Deriv h [] (.typed t .void)) := by
  rintro ⟨d⟩
  obtain ⟨_,_,p⟩ := holds_typed.mp (d.closed k emptyEnv)
  change eval _ (readSet (.box .bot)) _ at p
  rw [read_box emptyEnv .bot IsSmall.bot] at p
  exact p

end Deriv

end ProofSTT.Foundation.Universe.Calculus
