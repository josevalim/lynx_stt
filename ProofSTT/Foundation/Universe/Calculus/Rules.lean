import ProofSTT.Foundation.Universe.Calculus.Congruence

/-! A stratified dependent calculus. The side conditions check scope, context
lookup and universe levels. Embedding the type algebra uses replayed proofs.
Conversion has explicit evidence and there is no semantic oracle. -/
namespace ProofSTT.Foundation.Universe.Calculus
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u
open Check (levels declarations)
open Sorts (hasSort productAt lambdaAt applyAt imax motiveAt)

/-- The height h records exactly the declared size assumptions. A type
can be formed in a universe even when that universe cannot itself be
given a code in the current host. -/
inductive Deriv (h : Nat) : List E → Judgment → Type where
  | coreForm {Γ : List E} {a : Term} (p : Fact Γ.length (context h Γ) (hasSort a i)) :
      Deriv h Γ (.form (.core (.box a)) i)
  | coreValue {t : Term} (p : Deriv h Γ (.form a i))
      (q : Fact Γ.length (context h Γ) (typed t a.el)) : Deriv h Γ (.typed (.core t) a)
  | coreEq {Γ : List E} {t u : Term} (p : Fact Γ.length (context h Γ) (eqv t u)) :
      Deriv h Γ (.convert (.core t) (.core u))
  | var (v : Lookup Γ n a) : Deriv h Γ (.typed (.var n) a)
  | universe (k : i ≤ h) : Deriv h Γ (.form (.sort i) (i+1))
  | up (p : Deriv h Γ (.form a i)) (k : i ≤ j) : Deriv h Γ (.form a j)
  | name (p : Deriv h Γ (.form a i)) (k : i ≤ h) : Deriv h Γ (.typed a (.sort i))
  | read (p : Deriv h Γ (.typed a (.sort i))) (k : i ≤ h) : Deriv h Γ (.form a i)
  | void : Deriv h Γ (.form .void 0)
  | singleton (v : Val) : Deriv h Γ (.form (.singleton v) 1)
  | point (v : Val) : Deriv h Γ (.typed (.point v) (.singleton v))
  | product (p : Deriv h Γ (.form a i)) (q : Deriv h (a::Γ) (.form b j)) :
      Deriv h Γ (.form (.pi j a b) (imax i j))
  | lam (p : Deriv h Γ (.form a i)) (q : Deriv h (a::Γ) (.form b j))
      (r : Deriv h (a::Γ) (.typed t b)) : Deriv h Γ (.typed (.lam j a t) (.pi j a b))
  | app (p : Deriv h Γ (.form a i)) (q : Deriv h (a::Γ) (.form b j))
      (r : Deriv h Γ (.typed f (.pi j a b))) (s : Deriv h Γ (.typed x a)) :
      Deriv h Γ (.typed (.apply j f x) (b.inst x))
  | sigma (p : Deriv h Γ (.form a i)) (q : Deriv h (a::Γ) (.form b j)) :
      Deriv h Γ (.form (.sigma a b) (pairLevel i j))
  | pair (p : Deriv h Γ (.form a i)) (q : Deriv h (a::Γ) (.form b j))
      (l : Deriv h Γ (.typed x a)) (r : Deriv h Γ (.typed y (b.inst x))) :
      Deriv h Γ (.typed (.pair x y) (.sigma a b))
  | fst (p : Deriv h Γ (.form a i)) (q : Deriv h (a::Γ) (.form b j))
      (r : Deriv h Γ (.typed z (.sigma a b))) : Deriv h Γ (.typed (.fst z) a)
  | snd (p : Deriv h Γ (.form a i)) (q : Deriv h (a::Γ) (.form b j))
      (r : Deriv h Γ (.typed z (.sigma a b))) : Deriv h Γ (.typed (.snd z) (b.inst (.fst z)))
  | equality (u : Deriv h Γ (.typed x a)) (v : Deriv h Γ (.typed y a)) :
      Deriv h Γ (.form (.equal x y) 0)
  | intro (u : Deriv h Γ (.typed x a)) (v : Deriv h Γ (.typed y a))
      (e : Deriv h Γ (.convert x y)) : Deriv h Γ (.typed .trivial (.equal x y))
  | J {b : E} {Γ : List E} (s : b.scopedAt (Γ.length+2)) (u : Deriv h Γ (.typed x a)) (v : Deriv h Γ (.typed y a))
      (m : Deriv h ((E.equal x.shift (.var 0))::a::Γ) (.form b j))
      (e : Deriv h Γ (.typed p (.equal x y))) (d : Deriv h Γ (.typed t (b.motive x .trivial))) :
      Deriv h Γ (.typed t (b.motive y p))
  | convert (u : Deriv h Γ (.typed t a)) (v : Deriv h Γ (.form b i))
      (e : Deriv h Γ (.convert a b)) : Deriv h Γ (.typed t b)
  | trunc (u : Deriv h Γ (.form a i)) : Deriv h Γ (.form (.trunc a) 0)
  | witness (d : Deriv h Γ (.form a i)) (u : Deriv h Γ (.typed x a)) :
      Deriv h Γ (.typed .trivial (.trunc a))
  | proofs (d : Deriv h Γ (.form a i)) (p : Deriv h (a::Γ) (.form b 0))
      (q : Deriv h (a::Γ) (.typed t b)) : Deriv h Γ (.constant a t)
  | factor {x : E} (d : Deriv h Γ (.form a i)) (u : Deriv h (a::Γ) (.convert x.shift t)) :
      Deriv h Γ (.constant a t)
  | collapse {b : E} {Γ : List E} (s : b.scopedAt (Γ.length+1)) (d : Deriv h Γ (.form a i))
      (m : Deriv h ((E.trunc a)::Γ) (.form b j))
      (e : Deriv h Γ (.typed p (.trunc a))) (u : Deriv h (a::Γ) (.typed t ((b.inst .trivial).shift)))
      (c : Deriv h Γ (.constant a t)) : Deriv h Γ (.typed (.collapse a t) (b.inst p))
  | quot (d : Deriv h Γ (.form a i)) (e : Deriv h Γ (.form r j)) :
      Deriv h Γ (.form (.quot a r) (i-1+1))
  | classOf (d : Deriv h Γ (.form a i)) (e : Deriv h Γ (.form r j))
      (u : Deriv h Γ (.typed x a)) : Deriv h Γ (.typed (.classOf a r x) (.quot a r))
  | identify (u : Deriv h Γ (.typed x a)) (v : Deriv h Γ (.typed y a))
      (e : Deriv h Γ (.typed (.pair x y) r)) :
      Deriv h Γ (.convert (.classOf a r x) (.classOf a r y))
  | respect {Γ : List E} {t : E} (s : t.scopedAt (Γ.length+1))
      (d : Deriv h Γ (.form a i)) (e : Deriv h Γ (.form r j)) (k : Along h Γ a r t) :
      Deriv h Γ (.respects a r t)
  | descend {Γ : List E} {b : E} (s : b.scopedAt (Γ.length+1))
      (d : Deriv h Γ (.form a i)) (e : Deriv h Γ (.form r j))
      (m : Deriv h ((E.quot a r)::Γ) (.form b k)) (p : Deriv h Γ (.typed q (.quot a r)))
      (u : Deriv h (a::Γ) (.typed t (b.atClass a r))) (c : Deriv h Γ (.respects a r t)) :
      Deriv h Γ (.typed (.descend q t) (b.inst q))
  | quotientBeta {Γ : List E} {t : E} (s : t.scopedAt (Γ.length+1))
      (d : Deriv h Γ (.form a i)) (e : Deriv h Γ (.form r j)) (u : Deriv h Γ (.typed x a))
      (c : Deriv h Γ (.respects a r t)) :
      Deriv h Γ (.convert (.descend (.classOf a r x) t) (t.inst x))
  | expand {Γ : List E} {t : E} (s : t.scopedAt Γ.length) :
      Deriv h Γ (.convert t (.core t.term))
  | identical {Γ : List E} {x : E} (s : x.scopedAt Γ.length) : Deriv h Γ (.convert x x)
  | under {Γ : List E} {a : E} (k : Binding) (s : a.scopedAt Γ.length)
      (p : Deriv h (a::Γ) (.convert x y)) : Deriv h Γ (.convert (k.wrap a x) (k.wrap a y))
  | refl (p : Deriv h Γ (.typed x a)) : Deriv h Γ (.convert x x)
  | symm (p : Deriv h Γ (.convert x y)) : Deriv h Γ (.convert y x)
  | trans (p : Deriv h Γ (.convert x y)) (q : Deriv h Γ (.convert y z)) : Deriv h Γ (.convert x z)
  | congr {t : E} {Γ : List E} (s : t.scopedAt (Γ.length+1)) (e : Deriv h Γ (.convert x y)) :
      Deriv h Γ (.convert (t.inst x) (t.inst y))
  | beta (u : Deriv h Γ (.form a i)) (v : Deriv h (a::Γ) (.form b j))
      (p : Deriv h (a::Γ) (.typed t b)) (q : Deriv h Γ (.typed x a)) :
      Deriv h Γ (.convert (.apply j (.lam j a t) x) (t.inst x))
  | eta (u : Deriv h Γ (.form a i)) (v : Deriv h (a::Γ) (.form b j))
      (p : Deriv h Γ (.typed f (.pi j a b))) :
      Deriv h Γ (.convert (.lam j a (.apply j f.shift (.var 0))) f)
  | ext (u : Deriv h Γ (.form a i)) (v : Deriv h (a::Γ) (.form b j))
      (p : Deriv h Γ (.typed f (.pi j a b))) (q : Deriv h Γ (.typed g (.pi j a b)))
      (e : Deriv h (a::Γ) (.convert (.apply j f.shift (.var 0)) (.apply j g.shift (.var 0)))) :
      Deriv h Γ (.convert f g)
  | betaL (u : Deriv h Γ (.typed x a)) (v : Deriv h Γ (.typed y b)) :
      Deriv h Γ (.convert (.fst (.pair x y)) x)
  | betaR (u : Deriv h Γ (.typed x a)) (v : Deriv h Γ (.typed y b)) :
      Deriv h Γ (.convert (.snd (.pair x y)) y)
  | pairEta (u : Deriv h Γ (.form a i)) (v : Deriv h (a::Γ) (.form b j))
      (p : Deriv h Γ (.typed z (.sigma a b))) :
      Deriv h Γ (.convert (.pair (.fst z) (.snd z)) z)
  | irrel (d : Deriv h Γ (.form a 0)) (u : Deriv h Γ (.typed x a)) (v : Deriv h Γ (.typed y a)) :
      Deriv h Γ (.convert x y)
  | reflect (u : Deriv h Γ (.typed x a)) (v : Deriv h Γ (.typed y a))
      (p : Deriv h Γ (.typed t (.equal x y))) : Deriv h Γ (.convert x y)
  | collapseBeta (u : Deriv h Γ (.typed x a)) (c : Deriv h Γ (.constant a t)) :
      Deriv h Γ (.convert (.collapse a t) (t.inst x))

end ProofSTT.Foundation.Universe.Calculus
