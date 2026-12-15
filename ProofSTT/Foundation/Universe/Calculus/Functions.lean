import ProofSTT.Foundation.Universe.Calculus.Context

/-! Compile dependent function typing and conversion, selecting the
proof or the graph representation from the indicated result sort. -/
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

def product (u : Form h Γ a i) (v : Form h (a::Γ) b j) :
    Form h Γ (.pi j a b) (imax i j) :=
  (Sequent.form u.nameOf v.nameOf).asCode

def decodePi (u : Form h Γ a i) (v : Form h (a::Γ) b j) :
    Fact Γ.length (context h Γ) (eqv (E.pi j a b).el (productAt j a.el b.el)) := by
  apply Sequent.decode
  cases j with
  | zero => exact (everyBound (b := b.el) u.ctx (validEl u) (validEl (Γ := a::Γ) v)).provedSmall
  | succ j => exact (Sequent.form u.nameOf v.nameOf).smallOf

def lambda (u : Form h Γ a i) (v : Form h (a::Γ) b j) (p : Has h (a::Γ) t b) :
    Has h Γ (.lam j a t) (.pi j a b) :=
  (Sequent.abstraction (j := j) (fun _ => u.nameOf.smallOf) v.nameOf p).weaken
    (decodePi u v).snd.read

def call (u : Form h Γ a i) (v : Form h (a::Γ) b j) (p : Has h Γ f (.pi j a b))
    (q : Has h Γ x a) : Has h Γ (.apply j f x) (b.inst x) := by
  change Fact _ _ (typed (applyAt j f.term x.term) (b.inst x).el)
  rw [E.el_inst]
  exact Sequent.application (j := j) (p.weaken (decodePi u v).fst.read) q

def beta (u : Form h Γ a i) (v : Form h (a::Γ) b j)
    (p : Has h (a::Γ) t b) (q : Has h Γ x a) :
    Equal h Γ (.apply j (.lam j a t) x) (t.inst x) := by
  unfold Equal
  rw [E.term_inst]
  exact Sequent.beta (j := j) (fun _ => u.nameOf.smallOf) v.nameOf p q

def eta (u : Form h Γ a i) (v : Form h (a::Γ) b j) (p : Has h Γ f (.pi j a b)) :
    Equal h Γ (.lam j a (.apply j f.shift (.var 0))) f := by
  simp only [Equal,E.term,E.term_shift]
  exact Sequent.eta (j := j) (p.weaken (decodePi u v).fst.read)

def funext (u : Form h Γ a i) (v : Form h (a::Γ) b j) (p : Has h Γ f (.pi j a b))
    (q : Has h Γ g (.pi j a b))
    (e : Equal h (a::Γ) (.apply j f.shift (.var 0)) (.apply j g.shift (.var 0))) :
    Equal h Γ f g := by
  simp only [Equal,E.term,E.term_shift] at e
  let k := (decodePi u v).fst.read
  exact Sequent.extensional (j := j) (p.weaken k) (q.weaken k) e

def congruence (s : t.scopedAt (Γ.length+1)) (e : Equal h Γ x y) :
    Equal h Γ (t.inst x) (t.inst y) := by
  rw [Equal,E.term_inst,E.term_inst]
  exact Sequent.congruence _ (E.typed_scope s) e

def convert (u : Has h Γ t a) (e : Equal h Γ a b) : Has h Γ t b := by
  let q := Sequent.congruence (readSet (.var 0)) (by simp [valid]) e
  have z (x : Term) : (readSet (.var 0)).inst x = readSet x := E.bind_read ..
  rw [z,z] at q
  exact u.weaken q.fst.read

end ProofSTT.Foundation.Universe.Calculus
