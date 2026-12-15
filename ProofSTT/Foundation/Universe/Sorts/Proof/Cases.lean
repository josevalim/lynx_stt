import ProofSTT.Foundation.Universe.Sorts.Proof.Binders

/-! Case analysis and Boolean proofs with explicit counterexamples.
The universe checker needs only its existing inclusion instructions. -/
namespace ProofSTT.Foundation.Universe
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u
open Check (levels declarations)
open Omega.Term (valid_up valid_inst)

variable {n m k i j : Nat} {Γ Δ Θ Λ : Omega.Check.Context} {a b c d x y t f g p q r : Term}

namespace Sequent

def value (u : Sequent (n+1) (Omega.Check.extend Γ a) (.var 0) b.up) :
    Sequent n Γ a b :=
  one (.bind .value) u (u.ctx.reset.goal u.ctx.bound
    (by simpa only [Omega.Term.valid_up_iff] using u.dst)) rfl

def split (x y : Term) (u : Sequent n ((x,y)::Γ) a b)
    (v : Sequent (n+1) (Omega.Check.extend Γ (diff x y)) a.up b.up) : Sequent n Γ a b :=
  two (.order (.split x y)) u v (u.ctx.tail.goal u.src u.dst) rfl

def empty (s : Fact n Γ (single x)) (h : Sequent n Γ x .bot)
    (l : a.valid n) (r : b.valid n) : Sequent n Γ a b :=
  two (.order (.empty x)) s h (h.ctx.goal l r) rfl

def neg (p : Sequent n Γ a b) : Sequent n Γ (.neg b) (.neg a) :=
  one (.order .neg) p (p.ctx.goal p.dst p.src) rfl

def disjoint (p : Sequent n Γ a (.neg b)) : Sequent n Γ b (.neg a) :=
  one (.order .disjoint) p (p.ctx.goal p.dst p.src) rfl

def clash (p : Fact n Γ x) (q : Fact n Γ (notP x))
    (l : a.valid n) (r : b.valid n) : Sequent n Γ a b :=
  two (.derived (.contradiction x)) p q (p.ctx.goal l r) rfl

def refute (s : Fact n Γ (single x)) (p : Sequent n Γ x a)
    (q : Sequent n Γ x (.neg a)) : Fact n Γ (notP (inc x a)) := by
  let e := (s.term ((refl s.ctx p.src).both q)).squashIntro
  have contra : Sequent n Γ (inc x a) (.neg (squash (diff x a))) :=
    (refl s.ctx (a := .neg (squash (diff x a))) e.dst).right rfl
  exact (refl s.ctx rfl).both (e.trans contra.disjoint)

def contradiction (u : Sequent n Γ a b) (v : Sequent n Γ a (.neg b)) :
    Sequent n Γ a .bot := by
  apply cut (u.both v)
  apply value
  -- The witness must be introduced under the cut so the premise lifts.
  let s := u.ctx.cons u.src (u.both v).dst
  let w := fresh s u.src
  have old : Sequent (n+1) _ a.up (diff b.up b.up) := hyp w.ctx 2
  let p := w.sub.trans old
  exact clash p.fst.reflect (refute w.fst p.fst p.snd) w.sub.src rfl

def against (p : Fact n Γ (notP x)) (q : Fact n Γ x)
    (l : a.valid n) (r : b.valid n) : Sequent n Γ a b := clash q p l r

def doubleNeg (h : Scoped n Γ) (s : a.valid n) : Sequent n Γ (.neg (.neg a)) a := by
  let t := Term.neg (.neg a)
  have st : t.valid n := s
  apply split t a (hyp (h.cons st s) 0)
  let w := fresh h (a := diff t a) (by simp [diff,valid,s,st])
  exact empty w.fst (contradiction w.sub.snd w.sub.fst) w.sub.fst.dst w.sub.snd.dst

def exclude (u : Sequent n Γ (.meet a b) .bot) : Sequent n Γ a (.neg b) := by
  apply cut u
  let c := u.ctx.cons u.src u.dst
  let s := Bool.and_eq_true_iff.mp u.src
  apply split a (.neg b) (hyp (c.cons s.1 (b := .neg b) s.2) 0)
  let w := fresh c (a := diff a (.neg b)) u.src
  let m := w.sub.snd.trans (doubleNeg w.ctx (valid_up s.2))
  have no : Sequent (n+1) _ (.meet a.up b.up) .bot := hyp w.ctx 2
  exact empty w.fst ((w.sub.fst.both m).trans no) w.sub.fst.dst m.dst

def inl (u : Sequent n Γ a b) (s : c.valid n) : Sequent n Γ a (.join b c) :=
  one (.order .inl) u (u.ctx.goal u.src (Bool.and_eq_true_iff.mpr ⟨u.dst,s⟩)) rfl
def inr (u : Sequent n Γ a b) (s : c.valid n) : Sequent n Γ a (.join c b) :=
  one (.order .inr) u (u.ctx.goal u.src (Bool.and_eq_true_iff.mpr ⟨s,u.dst⟩)) rfl
def casesOf (u : Sequent n Γ a c) (v : Sequent n Γ b c) : Sequent n Γ (.join a b) c :=
  two (.order .casesOf) u v (u.ctx.goal (Bool.and_eq_true_iff.mpr ⟨u.src,v.src⟩) u.dst) rfl

end Sequent
end ProofSTT.Foundation.Universe
