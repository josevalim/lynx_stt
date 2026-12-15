import ProofSTT.Foundation.Universe.Sorts.Proof.Replay

/-! Elementary inclusions, derived equality and singleton judgments. -/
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

def refl (h : Scoped n Γ) (s : a.valid n) : Sequent n Γ a a :=
  close (.order .refl) (h.goal s s) (by simp [Rule.step,Omega.Check.Order.step])

def greatest (h : Scoped n Γ) (s : a.valid n) : Sequent n Γ a top :=
  close (.order .top) (h.goal s rfl) (by simp [Rule.step,Omega.Check.Order.step])

def absurd (h : Scoped n Γ) (s : a.valid n) : Sequent n Γ .bot a :=
  close (.order .bot) (h.goal rfl s) (by simp [Rule.step,Omega.Check.Order.step])

def hyp (h : Scoped n Γ) (k : Nat) (e : Γ[k]? = some (a,b) := by rfl) : Sequent n Γ a b := by
  have ok := List.all_eq_true.mp h _ (List.mem_of_getElem? e)
  exact close (.order (.hyp k)) (Bool.and_eq_true_iff.mpr ⟨ok,h⟩)
    (by simp [Rule.step,Omega.Check.Order.step,e])

def trans (u : Sequent n Γ a b) (v : Sequent n Γ b c) : Sequent n Γ a c :=
  two (.order (.trans b)) u v (u.ctx.goal u.src v.dst) rfl

def cut (u : Sequent n Γ a b) (v : Sequent n ((a,b)::Γ) c d) : Sequent n Γ c d :=
  two (.order (.cut a b)) u v (u.ctx.goal v.src v.dst) rfl

/-- Bind a proof once even when several eliminations will use it. -/
def share (u : Sequent n Γ a b)
    (k : Sequent n ((a,b)::Γ) a b → Sequent n ((a,b)::Γ) c d) : Sequent n Γ c d :=
  cut u (k (hyp (u.ctx.cons u.src u.dst) 0))

def left (u : Sequent n Γ a b) (s : c.valid n) : Sequent n Γ (.meet a c) b :=
  one (.order .left) u (u.ctx.goal (Bool.and_eq_true_iff.mpr ⟨u.src,s⟩) u.dst) rfl
def right (u : Sequent n Γ a b) (s : c.valid n) : Sequent n Γ (.meet c a) b :=
  one (.order .right) u (u.ctx.goal (Bool.and_eq_true_iff.mpr ⟨s,u.src⟩) u.dst) rfl
def both (u : Sequent n Γ a b) (v : Sequent n Γ a c) : Sequent n Γ a (.meet b c) :=
  two (.order .both) u v (u.ctx.goal u.src (Bool.and_eq_true_iff.mpr ⟨u.dst,v.dst⟩)) rfl
def fst (u : Sequent n Γ a (.meet b c)) : Sequent n Γ a b :=
  let v := Bool.and_eq_true_iff.mp u.dst
  u.trans ((refl u.ctx v.1).left v.2)
def snd (u : Sequent n Γ a (.meet b c)) : Sequent n Γ a c :=
  let v := Bool.and_eq_true_iff.mp u.dst
  u.trans ((refl u.ctx v.2).right v.1)

def reflect (u : Sequent n Γ a b) : Fact n Γ (inc a b) :=
  one (.derived (.internal a b)) u (u.ctx.goal rfl (by simp [u.src,u.dst]))
    (by simp [Rule.step,Check.derivedStep,Omega.Check.Derived.step])
def read (u : Fact n Γ (inc a b)) : Sequent n Γ a b := by
  have s := u.dst
  simp only [Scope.valid_inc,Bool.and_eq_true] at s
  exact one (.derived .external) u (u.ctx.goal s.1 s.2) rfl
def equal (u : Sequent n Γ a b) (v : Sequent n Γ b a) : Fact n Γ (eqv a b) :=
  u.reflect.both v.reflect
def symm (u : Fact n Γ (eqv a b)) : Fact n Γ (eqv b a) :=
  share u (fun w => w.snd.both w.fst)
def same (h : Scoped n Γ) (s : a.valid n) : Fact n Γ (eqv a a) :=
  equal (refl h s) (refl h s)
def eqTrans (u : Fact n Γ (eqv a b)) (v : Fact n Γ (eqv b c)) : Fact n Γ (eqv a c) :=
  share (u.both v) fun w =>
    equal (w.fst.fst.read.trans w.snd.fst.read) (w.snd.snd.read.trans w.fst.snd.read)

def unique (s : Fact n Γ (single a)) (t : Fact n Γ (single b)) (u : Sequent n Γ b a) :
    Sequent n Γ a b := three (.order .unique) s t u (u.ctx.goal u.dst u.src) rfl

def literal (h : Scoped n Γ) (v : Val) : Fact n Γ (single (.lit v)) :=
  close (.order (.literal v)) (h.goal rfl rfl) (by simp [Rule.step,Omega.Check.Order.step])

def term (s : Fact n Γ (single a)) (u : Sequent n Γ a b) : Fact n Γ (typed a b) :=
  s.both u.reflect

def sub (u : Fact n Γ (typed a b)) : Sequent n Γ a b := u.snd.read

def weaken (u : Fact n Γ (typed a b)) (p : Sequent n Γ b c) : Fact n Γ (typed a c) :=
  share (u.both p.reflect) fun w =>
    w.fst.fst.term (w.fst.sub.trans w.snd.read)

def box (u : Fact n Γ (eqv a b)) : Sequent n Γ (.box a) (.box b) :=
  two (.derived .box) u.fst.read u.snd.read (u.ctx.goal u.fst.read.src u.fst.read.dst) rfl

def congruence (p : Term) (s : p.valid (n+1)) (u : Fact n Γ (eqv a b)) :
    Fact n Γ (eqv (p.inst a) (p.inst b)) :=
  share u fun u =>
  let l := valid_inst s u.fst.read.src
  let r := valid_inst s u.fst.read.dst
  equal (two (.order (.replace p a b)) u.fst.read u.snd.read (u.ctx.goal l r)
    (by simp [Rule.step,Omega.Check.Order.step,s]))
    (two (.order (.replace p b a)) u.snd.read u.fst.read (u.ctx.goal r l)
      (by simp [Rule.step,Omega.Check.Order.step,s]))

end Sequent
end ProofSTT.Foundation.Universe
