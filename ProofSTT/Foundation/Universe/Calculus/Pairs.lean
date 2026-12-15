import ProofSTT.Foundation.Universe.Calculus.Functions

/-! Dependent sums are data even if both components are proofs. -/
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

def pairLevel (i j : Nat) := max 1 (max i j)

def namedPair (u : Form h Γ a i) (v : Form h (a::Γ) b j) :
    Fact Γ.length (context h Γ) (hasSort (sumTy a.el b.el) (pairLevel i j)) := by
  let l := pairLevel i j - 1
  have e : pairLevel i j = l+1 := by unfold l pairLevel; omega
  let m := u.nameOf.raise (j := l+1) (by unfold l pairLevel; omega)
  let d := v.nameOf.raise (j := l+1) (by unfold l pairLevel; omega)
  rw [e]
  exact namedSum (Sequent.closed u.ctx l) m (by rw [sort_up]; exact d)

def sigma (u : Form h Γ a i) (v : Form h (a::Γ) b j) :
    Form h Γ (.sigma a b) (pairLevel i j) :=
  (namedPair u v).asCode

def decodePair (u : Form h Γ a i) (v : Form h (a::Γ) b j) :
    Fact Γ.length (context h Γ) (eqv (E.sigma a b).el (sumTy a.el b.el)) :=
  (namedPair u v).smallOf.decode

def pair (u : Form h Γ a i) (v : Form h (a::Γ) b j) (l : Has h Γ x a)
    (r : Has h Γ y (b.inst x)) : Has h Γ (.pair x y) (.sigma a b) := by
  rw [Has,E.el_inst] at r
  let e := (decodePair u v).snd.read
  apply weaken _ e
  exact two (.data (.pair a.el b.el x.term y.term)) l r
    (u.ctx.goal rfl (by simp [E.term,valid,l.sub.src,r.sub.src,e.src]))
    (by simp [Rule.step,Check.Data.step,Check.claim,Check.Data.title,Check.Data.need,Check.fact]; rfl)

theorem projValid {z : Term} (s : z.valid n) : (projL z).valid n ∧ (projR z).valid n := by
  simp [projL,projR,collect,top,refineBy,valid,s]

def fst (u : Form h Γ a i) (v : Form h (a::Γ) b j) (k : Has h Γ p (.sigma a b)) :
    Has h Γ (.fst p) a :=
  one (.data (.left a.el b.el p.term)) (k.weaken (decodePair u v).fst.read)
    (u.ctx.goal rfl (by simp [E.term,(projValid k.sub.src).1,validEl u]))
    (by simp [Rule.step,Check.Data.step,Check.claim,Check.Data.title,Check.Data.need,Check.fact]; rfl)

def snd (u : Form h Γ a i) (v : Form h (a::Γ) b j) (k : Has h Γ p (.sigma a b)) :
    Has h Γ (.snd p) (b.inst (.fst p)) := by
  rw [Has,E.el_inst]
  have ok := projValid k.sub.src
  have r := Omega.Term.valid_inst (n := Γ.length) (b := b.el) (validEl (Γ := a::Γ) v) ok.1
  exact one (.data (.right a.el b.el p.term)) (k.weaken (decodePair u v).fst.read)
    (u.ctx.goal rfl (by simp [E.term,ok.2,r]))
    (by simp [Rule.step,Check.Data.step,Check.claim,Check.Data.title,Check.Data.need,Check.fact]; rfl)

def betaL (l : Has h Γ x a) (r : Has h Γ y b) : Equal h Γ (.fst (.pair x y)) x :=
  let v : (Term.prod x.term y.term).valid Γ.length := Bool.and_eq_true_iff.mpr ⟨l.sub.src,r.sub.src⟩
  two (.data (.betaL x.term y.term)) l.fst r.fst
    (l.ctx.goal rfl (by simp [E.term,(projValid v).1,l.sub.src]))
    (by simp [Rule.step,Check.Data.step,Check.claim,Check.Data.title,Check.Data.need,Check.fact]; rfl)

def betaR (l : Has h Γ x a) (r : Has h Γ y b) : Equal h Γ (.snd (.pair x y)) y :=
  let v : (Term.prod x.term y.term).valid Γ.length := Bool.and_eq_true_iff.mpr ⟨l.sub.src,r.sub.src⟩
  two (.data (.betaR x.term y.term)) l.fst r.fst
    (l.ctx.goal rfl (by simp [E.term,(projValid v).2,r.sub.src]))
    (by simp [Rule.step,Check.Data.step,Check.claim,Check.Data.title,Check.Data.need,Check.fact]; rfl)

def pairEta (u : Form h Γ a i) (v : Form h (a::Γ) b j) (k : Has h Γ p (.sigma a b)) :
    Equal h Γ (.pair (.fst p) (.snd p)) p :=
  let z := projValid k.sub.src
  one (.data (.eta a.el b.el p.term)) (k.weaken (decodePair u v).fst.read)
    (u.ctx.goal rfl (by simp [E.term,valid,z,k.sub.src]))
    (by simp [Rule.step,Check.Data.step,Check.claim,Check.Data.title,Check.Data.need,Check.fact]; rfl)

end ProofSTT.Foundation.Universe.Calculus
