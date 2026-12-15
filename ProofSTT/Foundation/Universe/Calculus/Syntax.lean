import ProofSTT.Foundation.Universe.Sorts.Proof.Laws

/-! A finite source language with a single syntax for types and terms.
A term forming a type denotes its code. Products and lambda terms carry
the result sort, which determines the representation of functions. -/
namespace ProofSTT.Foundation.Universe.Calculus
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u
open Check (levels declarations)
open Sorts (hasSort productAt lambdaAt applyAt imax motiveAt)

inductive E where
  /-- Embed a finite expression of the type algebra. Typing requires
  a checked sequent in the same context. -/
  | core (expression : Term)
  | var (index : Nat)
  | sort (level : Nat)
  | void
  | singleton (value : Val)
  | point (value : Val)
  | pi (level : Nat) (domain body : E)
  | lam (level : Nat) (domain body : E)
  | apply (level : Nat) (fn arg : E)
  | sigma (domain body : E)
  | pair (first second : E)
  | fst (pair : E)
  | snd (pair : E)
  | equal (lhs rhs : E)
  | trivial
  | trunc (domain : E)
  | collapse (domain body : E)
  | quot (carrier relation : E)
  | classOf (carrier relation point : E)
  | descend (code body : E)
  deriving DecidableEq, Repr

namespace E

def term : E → Term
  | .core t => t
  | .var n => .var n
  | .sort n => .box (Sorts.sort n)
  | .void => .box .bot
  | .singleton v => .box (.lit v)
  | .point v => .lit v
  | .pi i a b => .box (productAt i (readSet a.term) (readSet b.term))
  | .lam i a t => lambdaAt i (readSet a.term) t.term
  | .apply i f x => applyAt i f.term x.term
  | .sigma a b => .box (sumTy (readSet a.term) (readSet b.term))
  | .pair x y => .prod x.term y.term
  | .fst p => projL p.term
  | .snd p => projR p.term
  | .equal x y => .box (identity x.term y.term)
  | .trivial => truth
  | .trunc a => .box (squash (readSet a.term))
  | .collapse a t => .iUnion (readSet a.term) t.term
  | .quot a r => .box (Quotients.quotient (readSet a.term) (readSet r.term))
  | .classOf a r x => Quotients.rep (readSet a.term) (readSet r.term) x.term
  | .descend q t => Quotients.descend q.term t.term

def el (a : E) := readSet a.term

def rename (r : Nat → Nat) : E → E
  | .core t => .core (t.rename r)
  | .var n => .var (r n)
  | .pi i a b => .pi i (rename r a) (rename (T.liftRen r) b)
  | .lam i a b => .lam i (rename r a) (rename (T.liftRen r) b)
  | .sigma a b => .sigma (rename r a) (rename (T.liftRen r) b)
  | .collapse a b => .collapse (rename r a) (rename (T.liftRen r) b)
  | .descend a b => .descend (rename r a) (rename (T.liftRen r) b)
  | .quot a b => .quot (rename r a) (rename r b)
  | .classOf a b t => .classOf (rename r a) (rename r b) (rename r t)
  | .apply i f x => .apply i (rename r f) (rename r x)
  | .pair x y => .pair (rename r x) (rename r y)
  | .equal x y => .equal (rename r x) (rename r y)
  | .fst p => .fst (rename r p)
  | .snd p => .snd (rename r p)
  | .trunc p => .trunc (rename r p)
  | c => c

def shift := rename Nat.succ
def liftSub (s : Nat → E) := Foundation.push (.var 0) (fun n => (s n).shift)

def bind (s : Nat → E) : E → E
  | .core t => .core (t.bind (term ∘ s))
  | .var n => s n
  | .pi i a b => .pi i (bind s a) (bind (liftSub s) b)
  | .lam i a b => .lam i (bind s a) (bind (liftSub s) b)
  | .sigma a b => .sigma (bind s a) (bind (liftSub s) b)
  | .collapse a b => .collapse (bind s a) (bind (liftSub s) b)
  | .descend a b => .descend (bind s a) (bind (liftSub s) b)
  | .quot a b => .quot (bind s a) (bind s b)
  | .classOf a b t => .classOf (bind s a) (bind s b) (bind s t)
  | .apply i f x => .apply i (bind s f) (bind s x)
  | .pair a b => .pair (bind s a) (bind s b)
  | .equal a b => .equal (bind s a) (bind s b)
  | .fst p => .fst (bind s p)
  | .snd p => .snd (bind s p)
  | .trunc p => .trunc (bind s p)
  | c => c

def inst (body arg : E) := body.bind (Foundation.push arg E.var)
def motive (b x p : E) := (b.inst p.shift).inst x

/-- Raw scope is checked before any proof-valued subtree is erased. -/
def scopedAt (n : Nat) : E → Bool
  | .core t => t.valid n
  | .var i => decide (i < n)
  | .pi _ a b | .lam _ a b | .sigma a b | .collapse a b | .descend a b =>
    scopedAt n a && scopedAt (n+1) b
  | .apply _ a b | .pair a b | .equal a b | .quot a b => scopedAt n a && scopedAt n b
  | .classOf a r x => scopedAt n a && (scopedAt n r && scopedAt n x)
  | .fst p | .snd p | .trunc p => scopedAt n p
  | _ => true

end E

inductive Judgment where
  | form (a : E) (i : Nat)
  | typed (t a : E)
  | convert (t s : E)
  | constant (a t : E)
  | respects (a r t : E)
  deriving DecidableEq, Repr

def Judgment.claim : Judgment → Term
  | .form a i => Omega.typed a.term (Sorts.sort i)
  | .typed t a => Omega.typed t.term a.el
  | .convert t s => eqv t.term s.term
  | .constant a t => Sorts.coherent a.el t.term
  | .respects a r t => Quotients.respects a.el r.el t.term

def context (h : Nat) : List E → Omega.Check.Context
  | [] => declarations (levels h)
  | a::Γ => Omega.Check.extend (context h Γ) a.el

def Good (h : Nat) (Γ : List E) := Scoped Γ.length (context h Γ)

abbrev Evidence (h : Nat) (Γ : List E) (j : Judgment) :=
  Fact Γ.length (context h Γ) j.claim

end ProofSTT.Foundation.Universe.Calculus
