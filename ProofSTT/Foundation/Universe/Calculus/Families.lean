import ProofSTT.Foundation.Universe.Calculus.Core
import ProofSTT.Foundation.Universe.Indexed.Assembly

/-!
Expose checked declarations as types, constructors, proofs of
induction, functions, applications and computation equations in the
dependent calculus. There is no global environment of trusted names.
-/
namespace ProofSTT.Foundation.Universe.Calculus
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u
open Check (levels declarations)
open Sorts (hasSort productAt lambdaAt applyAt imax motiveAt)
open Indexed (Decl Constructor Branch Signature)
open Sequent

structure Declared (h : Nat) (Γ : List E) (i : Nat) (d : Decl) where
  signature : Signature Γ.length (context h Γ) (inner i) d

variable {Γ : List E} {i j h : Nat} {d : Decl} {x f p t : Term}
  {bs : List Branch} {k : Constructor}

namespace Declared

def form (a : Declared h Γ i d) : Deriv h Γ (.form (E.code d.all) (i+1)) :=
  .coreForm a.signature.form

def fiber (a : Declared h Γ i d) (u : Fact Γ.length (context h Γ) (typed x d.indices)) :
    Deriv h Γ (.form (E.code (d.atIndex x)) (i+1)) :=
  .coreForm (a.signature.fiber u)

def namedFiber (a : Declared h Γ i d) (s : x.valid Γ.length) :
    Fact Γ.length (context h Γ) (hasSort (d.atIndex x) (i+1)) :=
  let v := a.signature.form
  subset a.signature.evidence.fst v ((refl v.ctx v.body).left (by
    simp [Indexed.indexedBy,top,valid,s]))

def intro (a : Declared h Γ i d) (m : k ∈ d.constructors)
    (u : Fact Γ.length (context h Γ) (typed x k.fields))
    (v : Fact Γ.length (context h Γ) (typed f ((k.kids d.all).inst x))) :
    Deriv h Γ (.typed (.core (k.nodeAt x f)) (E.code (d.atIndex (k.result.inst x)))) :=
  let s := Omega.Term.valid_inst (Decl.constructor_scope a.signature.scope m).2.1 u.sub.src
  .coreTerm (a.namedFiber s) (a.signature.intro m u v)

def value (a : Declared h Γ i d) (u : Fact Γ.length (context h Γ) (typed t d.all)) :
    Deriv h Γ (.typed (.core t) (E.code d.all)) :=
  .coreTerm (i := i+1) a.signature.form u

def induct (a : Declared h Γ i d) (s : p.valid (Γ.length+1))
    (ps : ∀ k ∈ d.constructors, Fact Γ.length (context h Γ) (d.caseGoal p k)) :
    Deriv h Γ (.typed (.core truth) (E.code (every d.all p))) :=
  let z := a.signature.induction s ps
  .coreTerm (impredicative z.ctx a.signature.form.body s) (fromProof z)

end Declared

/-- A dependent, data-valued system of equations. The motive over a
decoded input is formed at an independent universe level. -/
structure Equations (h : Nat) (Γ : List E) (i j : Nat) (d : Decl)
    (p : Term) (bs : List Branch) where
  declaration : Declared h Γ i d
  complete : d.complete Γ.length bs
  motive : Fact (Γ.length+1) (Omega.Check.extend (context h Γ) (E.code d.all).el)
    (hasSort p (j+1))
  cases : ∀ k ∈ d.constructors, Fact Γ.length (context h Γ) (d.stepGoal p bs k)

namespace Equations

def function (s : Equations h Γ i j d p bs) :
    Deriv h Γ (.typed (.core (d.recursor bs)) (.pi (j+1) (E.code d.all) (E.code p))) :=
  .coreFunction (i := i+1) s.declaration.signature.form s.motive
    (s.declaration.signature.function s.motive.body s.complete s.cases)

def apply (s : Equations h Γ i j d p bs)
    (u : Fact Γ.length (context h Γ) (typed t d.all)) :
    Deriv h Γ (.typed (.apply (j+1) (.core (d.recursor bs)) (.core t))
      ((E.code p).inst (.core t))) :=
  .app s.declaration.form (.coreForm s.motive) s.function (s.declaration.value u)

def compute (s : Equations h Γ i j d p bs)
    (u : Fact Γ.length (context h Γ) (typed t d.all)) :
    Deriv h Γ (.convert (.apply (j+1) (.core (d.recursor bs)) (.core t)) (.core (d.run bs t))) :=
  let e := s.declaration.signature.applyRun s.motive.body s.complete s.cases u
  let v := Decl.valid_recursor s.declaration.signature.scope s.complete
  .trans (.expand (Bool.and_eq_true_iff.mpr ⟨v,u.sub.src⟩)) (.coreEq e)

def beta (s : Equations h Γ i j d p bs) (m : k ∈ d.constructors)
    (u : Fact Γ.length (context h Γ) (typed x k.fields))
    (v : Fact Γ.length (context h Γ) (typed f ((k.kids d.all).inst x))) :
    Deriv h Γ (.convert (.apply (j+1) (.core (d.recursor bs)) (.core (k.nodeAt x f)))
      (.core (d.computeRHS bs k x f))) :=
  let q := s.declaration.signature
  .trans (s.compute (q.forget (q.intro m u v)))
    (.coreEq (q.beta s.motive.body s.complete s.cases m u v))

end Equations
end ProofSTT.Foundation.Universe.Calculus
