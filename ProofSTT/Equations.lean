import ProofSTT.Proofs

/-! A portable equational proof language for arithmetic. Free variables are
universally quantified. An induction subproof has exactly one local hypothesis. -/
namespace ProofSTT.Equations

inductive Term where
  | var (i : Nat)
  | zero
  | succ (x : Term)
  | add (x y : Term)
  | mul (x y : Term)
  deriving DecidableEq, Repr

namespace Term
abbrev Assignment := Nat → Nat

def eval (ρ : Assignment) : Term → Nat
  | .var i => ρ i
  | .zero => 0
  | .succ x => (eval ρ x).succ
  | .add x y => eval ρ x + eval ρ y
  | .mul x y => eval ρ x * eval ρ y

def subst (k : Nat) (t : Term) : Term → Term
  | .var i => if i = k then t else .var i
  | .zero => .zero
  | .succ x => .succ (subst k t x)
  | .add x y => .add (subst k t x) (subst k t y)
  | .mul x y => .mul (subst k t x) (subst k t y)

def set (ρ : Assignment) (k n : Nat) : Assignment := fun i => if i = k then n else ρ i

theorem eval_subst (e t : Term) (ρ : Assignment) (k : Nat) :
    (Term.subst k t e).eval ρ = e.eval (set ρ k (t.eval ρ)) := by
  induction e <;> simp [subst,eval, *]
  split <;> simp_all [eval,set]
end Term

open Term
open Ty
inductive Cert where
  | refl
  | ih
  | symm (p : Cert)
  | trans (mid : Term) (p q : Cert)
  | succ (p : Cert)
  | add (p q : Cert)
  | mul (p q : Cert)
  | addZero | addSucc | mulZero | mulSucc
  | induct (variableIndex : Nat) (base step : Cert)
  deriving Repr

abbrev Hyp := Option (Term × Term)

def check : Cert → Hyp → Term → Term → Bool
  | .refl, _, a, b => decide (a = b)
  | .ih, h, a, b => decide (h = some (a,b))
  | .symm p, h, a, b => check p h b a
  | .trans c p q, h, a, b => check p h a c && check q h c b
  | .succ p, h, .succ a, .succ b => check p h a b
  | .add p q, h, .add a b, .add c d | .mul p q, h, .mul a b, .mul c d =>
    check p h a c && check q h b d
  | .addZero, _, .add a .zero, b => decide (a = b)
  | .addSucc, _, .add a (.succ b), c => decide (c = .succ (.add a b))
  | .mulZero, _, .mul _ .zero, .zero => true
  | .mulSucc, _, .mul a (.succ b), c => decide (c = .add (.mul a b) a)
  | .induct k z s, _, a, b =>
    -- Drop the ambient hypothesis. It may depend on the induction variable.
    check z none (Term.subst k .zero a) (Term.subst k .zero b) &&
    check s (some (a,b)) (Term.subst k (.succ (.var k)) a) (Term.subst k (.succ (.var k)) b)
  | _, _, _, _ => false

def Holds (ρ : Assignment) : Hyp → Prop
  | none => True
  | some (a,b) => a.eval ρ = b.eval ρ

theorem sound {p : Cert} {h : Hyp} {a b : Term} (ok : check p h a b = true)
    (ρ : Assignment) (valid : Holds ρ h) : a.eval ρ = b.eval ρ := by
  induction p generalizing a b ρ h with
  | refl => simp [check] at ok; subst b; rfl
  | ih => simp [check] at ok; subst h; exact valid
  | symm _ i => exact (i ok ρ valid).symm
  | trans _ _ _ i j =>
    simp [check] at ok
    exact (i ok.1 ρ valid).trans (j ok.2 ρ valid)
  | succ _ i =>
    cases a <;> try contradiction
    cases b <;> try contradiction
    exact congrArg Nat.succ (i ok ρ valid)
  | add _ _ i j | mul _ _ i j =>
    cases a <;> try contradiction
    cases b <;> simp [check] at ok
    simp [eval,i ok.1 ρ valid,j ok.2 ρ valid]
  | addZero | addSucc | mulSucc =>
    cases a <;> try contradiction
    rename_i x y
    cases y <;> simp [check] at ok
    subst b
    rfl
  | mulZero =>
    cases a <;> try contradiction
    rename_i x y
    cases y <;> try contradiction
    cases b <;> try contradiction
    rfl
  | induct k _ _ z s =>
    simp [check] at ok
    let P := fun n => a.eval (set ρ k n) = b.eval (set ρ k n)
    have all : Arithmetic.peano.mu ⊑ P := by
      refine Arithmetic.peano.induction (P := P) ?_
      intro n t
      cases n with
      | zero => simpa only [eval_subst,eval] using z ok.1 ρ trivial
      | succ n =>
        have prev : P n := t.2
        have step := s ok.2 (set ρ k n) prev
        have e : set (set ρ k n) k ((set ρ k n) k).succ = set ρ k n.succ := by
          funext i
          by_cases h : i = k <;> simp [h,Term.set]
        simpa only [eval_subst,eval,e] using step
    have e : set ρ k (ρ k) = ρ := by
      funext i
      by_cases h : i = k <;> simp [h,Term.set]
    simpa [P,e] using all (ρ k) (Arithmetic.natural _)

/-- Reflect an accepted arithmetic equality into the common proof language. -/
def toProof {p : Cert} {a b : Term} (ok : check p none a b = true) (ρ : Assignment) :
    Proof [] (.equal (a.eval ρ) (b.eval ρ)) :=
  .singleton (.member (sound ok ρ trivial))

def lhs := Term.add (.add (.var 0) (.var 1)) (.var 2)
def rhs := Term.add (.var 0) (.add (.var 1) (.var 2))
def assoc : Cert :=
  .induct 2
    (.trans (.add (.var 0) (.var 1)) .addZero (.symm (.add .refl .addZero)))
    (.trans (.succ lhs) .addSucc
      (.trans (.succ rhs) (.succ .ih)
        (.symm (.trans (.add (.var 0) (.succ (.add (.var 1) (.var 2))))
          (.add .refl .addSucc) .addSucc))))

theorem assoc_checked : check assoc none lhs rhs = true := by decide
theorem assoc_valid (a b c : Nat) : (a+b)+c = a+(b+c) :=
  (toProof assoc_checked (fun i => if i = 0 then a else if i = 1 then b else c)).check
end ProofSTT.Equations
