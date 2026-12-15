import ProofSTT.Algebra.Dependent.Elimination
import ProofSTT.Algebra.Generalize

/-!
A proof-relevant fragment with dependent functions, dependent pairs,
impredicative type quantification and extensional identity. The types
indexing a derivation are ordinary algebraic expressions in the mixed
telescope. Subsumption requires replayable inclusion evidence.
-/
namespace ProofSTT.Algebra.Dependent
open T

inductive Typing : Scope → Term → T → Type where
  | var {s : Scope} {a v : T} (i : Nat) (h : s.entries[i]? = some (v,a)) :
      Typing s (.var i) a
  | nil {s} : Typing s .nil .nil
  | atom {s} (a : String) : Typing s (.atom a) (.atom a)
  | sub {s t a b} : Typing s t a → D s.ctx a b → Typing s t b
  | precise {s t a} : Typing s t a → Typing s t (s.name t)
  | lam {s : Scope} {t a b} : Typing (s.value a) t b → Typing s (.lam t) (pi a b)
  | app {s f x a b} : Typing s f (pi a b) → Typing s x a →
      Typing s (.app f x) (b.inst (s.name x))
  | pair {s x y a b} : Typing s x a → Typing s y (b.inst (s.name x)) →
      Typing s (.pair x y) (sum a b)
  | fst {s p a b} : Typing s p (sum a b) → Typing s (.fst p) a
  | snd {s p a b} : Typing s p (sum a b) → Typing s (.snd p) (b.inst (s.name (.fst p)))
  | elim {s p f a b} (motive : T) : Typing s p (sum a b) →
      Typing s f (pi a (pi b (packed motive))) →
      Typing s (.app (.app f (.fst p)) (.snd p)) (motive.inst (s.name p))
  | generalize {s : Scope} {t a} : Typing s.type t a → Typing s t (.all a)
  | specialize {s t a} (x : T) : Typing s t (.all a) → Typing s t (a.inst x)
  | refl {s} (a : T) : Typing s .nil (ident a a)
  | symm {s t a b} : Typing s t (ident a b) → Typing s .nil (ident b a)
  | trans {s t u a b c} : Typing s t (ident a b) → Typing s u (ident b c) →
      Typing s .nil (ident a c)
  | congr {s t a b} (family : T) : Typing s t (ident a b) →
      Typing s .nil (ident (family.inst a) (family.inst b))
  | transport {s p t a b} (family : T) : Typing s p (ident a b) →
      Typing s t (family.inst a) → Typing s t (family.inst b)
  | J {s p t a b} (motive : T) : Typing s p (ident a b) →
      Typing s t (atEq motive a .nil) → Typing s t (atEq motive b (s.name p))
  | beta {s : Scope} {t u a b} : Typing (s.value a) t b → Typing s u a →
      Typing s .nil (ident (s.name (.app (.lam t) u)) (t.out (s.name u :: s.env)))
  | fstBeta {s x y a b} : Typing s x a → Typing s y b →
      Typing s .nil (ident (s.name (.fst (.pair x y))) (s.name x))
  | sndBeta {s x y a b} : Typing s x a → Typing s y b →
      Typing s .nil (ident (s.name (.snd (.pair x y))) (s.name y))
  | pairEta {s p a b} : Typing s p (sum a b) →
      Typing s .nil (ident (s.name p) (s.name (.pair (.fst p) (.snd p))))

namespace Typing
open Derive

variable {s : Scope} {e : Term} {a : T}

def compile {s : Scope} {e : Term} {a : T} : Typing s e a → Has s.ctx (s.name e) a
  | .var i h => by rw [Scope.lookup _ h]; exact Scope.variableAt _ h
  | .nil => D.single_nil.both (D.refl _).reflect
  | .atom x => D.both (D.close (.literal (.atom x)) (by simp [Rule.step,Scope.name,Term.out,T.ground])) (D.refl _).reflect
  | .sub u d => Derive.cast u.compile d
  | .precise u => exactType u.compile
  | .lam u => abstraction u.compile
  | .app u v => invoke u.compile v.compile
  | .pair u v => packPair u.compile v.compile
  | .fst p => first p.compile
  | .snd p => second p.compile
  | .elim b p f => eliminate b p.compile f.compile
  | .generalize u => quantify u.compile
  | .specialize x u => instantiate u.compile x
  | .refl x => equal (D.reflexive x)
  | .symm p => equal (readEq p.compile).symmetry
  | .trans p q => equal ((readEq p.compile).chain (readEq q.compile))
  | .congr b p => equal (D.congruence b (readEq p.compile))
  | .transport b p d => Derive.transport b p.compile d.compile
  | .J b p d => Derive.J b p.compile d.compile
  | .beta d u => equal (Derive.beta d.compile u.compile)
  | .fstBeta u v => equal (first_beta u.compile v.compile)
  | .sndBeta u v => equal (second_beta u.compile v.compile)
  | .pairEta p => equal (eta p.compile)

def statement (s : Scope) (e : Term) (a : T) := s.close (typed (s.name e) a)

def certificate (d : Typing s e a) := (s.discharge d.compile).exportAll

theorem conclusion (d : Typing s e a) :
    let p := statement s e a
    d.certificate.lhs = top ∧ d.certificate.rhs = p.generalize p.width := ⟨rfl,rfl⟩

theorem accepted (d : Typing s e a) : d.certificate.check = true :=
  (s.discharge d.compile).export_checked

theorem closed (d : Typing .root e a) (ha : a.scopedAt 0) :
    d.certificate.rhs = typed (e.out []) a := by
  let p := typed (e.out []) a
  have h : p.width = 0 := Nat.eq_zero_of_le_zero ((scope_iff p 0).mp
    (scoped_typed e.out_closed ha))
  change p.generalize p.width = p
  rw [h]; rfl

end Typing
end ProofSTT.Algebra.Dependent
