import ProofSTT.Foundation.Universe.Calculus.Equality

/-! Relative quotient formation, class introduction and soundness,
descent and its β law. Relations are types of ordered pairs. -/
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

def E.under (b : E) := b.rename (T.liftRen Nat.succ)
def E.atClass (b a r : E) := b.under.inst (.classOf a.shift r.shift (.var 0))

theorem E.el_under (b : E) : b.under.el = b.el.under := by
  simp only [E.under,E.el,E.term_rename,Omega.Term.under,E.from_rename,E.bind_read]

theorem E.el_atClass (b a r : E) :
    (b.atClass a r).el = Quotients.atRep a.el r.el b.el := by
  rw [E.atClass,E.el_inst,E.el_under,Quotients.atRep]
  change b.el.under.inst (Quotients.rep a.shift.el r.shift.el (.var 0)) = _
  rw [E.el_shift,E.el_shift]

def quotientName (d : Form h Γ a i) (e : Form h Γ r j) :
    Fact Γ.length (context h Γ) (named (inner (i-1)) (Quotients.quotient a.el r.el)) :=
  let v := d.nameOf.raise (j := i-1+1) (by omega)
  two (.classes (.form (inner (i-1)) a.el r.el)) (Sequent.closed d.ctx (i-1)) v
    (d.ctx.goal rfl (by simp [validEl d,validEl e]))
    (by simp only [Rule.step,Check.Classes.step,Check.claim]; rw [ite_eq_left ⟨trivial,rfl⟩]; rfl)

def quotientForm (d : Form h Γ a i) (e : Form h Γ r j) :
    Form h Γ (.quot a r) (i-1+1) := (quotientName d e).asCode

def rawClass (d : Form h Γ a i) (e : Form h Γ r j) (u : Has h Γ x a) :
    Fact Γ.length (context h Γ) (typed (E.classOf a r x).term (Quotients.quotient a.el r.el)) :=
  two (.classes (.intro a.el r.el x.term)) d.nameOf.smallOf u
    (d.ctx.goal rfl (by simp [E.term,validEl d,validEl e,d.sub.src,e.sub.src,u.sub.src]))
    (by simp only [Rule.step,Check.Classes.step,Check.claim]; rw [ite_eq_left ⟨trivial,rfl⟩]; rfl)

def classIntro (d : Form h Γ a i) (e : Form h Γ r j) (u : Has h Γ x a) :
    Has h Γ (.classOf a r x) (.quot a r) :=
  (rawClass d e u).weaken (quotientName d e).smallOf.decode.snd.read

def identify (u : Has h Γ x a) (v : Has h Γ y a) (e : Has h Γ (.pair x y) r) :
    Equal h Γ (.classOf a r x) (.classOf a r y) := by
  have k : a.term.valid Γ.length := by simpa [E.el] using u.sub.dst
  have l : r.term.valid Γ.length := by simpa [E.el] using e.sub.dst
  exact three (.classes (.identify a.el r.el x.term y.term)) u v e.sub
    (u.ctx.goal rfl (by simp [E.term,k,l,u.sub.src,v.sub.src]))
    (by simp only [Rule.step,Check.Classes.step,Check.claim]; rw [ite_eq_left ⟨trivial,rfl⟩]; rfl)

abbrev Along (h : Nat) (Γ : List E) (a r t : E) :=
  Fact (Γ.length+2) (Check.Classes.along (context h Γ) a.el r.el) (eqv t.term.up t.term.under)

abbrev Respects (h : Nat) (Γ : List E) (a r t : E) :=
  Fact Γ.length (context h Γ) (Quotients.respects a.el r.el t.term)

def agree (d : Form h Γ a i) (e : Form h Γ r j) (p : Along h Γ a r t) :
    Respects h Γ a r t := by
  have k := p.dst
  exact Sequent.one (.classes (.respect a.el r.el t.term)) p
    (d.ctx.goal rfl (by simp only [Quotients.respects,Scope.valid_every,imp,notP,diff,valid,k,
      Scope.valid_inc,Omega.Term.valid_up_iff,validEl d,validEl e]; rfl))
    (by simp only [Rule.step,Check.Classes.step,Check.claim]; rw [ite_eq_left ⟨trivial,rfl⟩]; rfl)

def descend (d : Form h Γ a i) (e : Form h Γ r j) (s : b.scopedAt (Γ.length+1))
    (p : Has h Γ q (.quot a r)) (u : Has h (a::Γ) t (b.atClass a r))
    (c : Respects h Γ a r t) : Has h Γ (.descend q t) (b.inst q) := by
  let k := p.weaken (quotientName d e).smallOf.decode.fst.read
  rw [Has,E.el_atClass] at u
  rw [Has,E.el_inst]
  exact three (.classes (.elim a.el r.el b.el t.term q.term)) c k u
    (d.ctx.goal rfl (by
      have l : b.el.valid (Γ.length+1) := by simp [E.el,E.typed_scope s]
      have m : t.term.valid (Γ.length+1) := u.sub.src
      simp [E.term,m,p.sub.src,Omega.Term.valid_inst l p.sub.src]))
    (by simp only [Rule.step,Check.Classes.step,Check.claim]; rw [ite_eq_left ⟨trivial,rfl⟩]; rfl)

def quotientBeta (d : Form h Γ a i) (e : Form h Γ r j) (s : t.scopedAt (Γ.length+1))
    (u : Has h Γ x a) (c : Respects h Γ a r t) :
    Equal h Γ (.descend (.classOf a r x) t) (t.inst x) := by
  rw [Equal,E.term_inst]
  exact three (.classes (.beta a.el r.el t.term x.term)) d.nameOf.smallOf c u
    (d.ctx.goal rfl (by simp [E.term,d.sub.src,e.sub.src,u.sub.src,E.typed_scope s,
      Omega.Term.valid_inst (E.typed_scope s) u.sub.src]))
    (by simp only [Rule.step,Check.Classes.step,Check.claim]; rw [ite_eq_left ⟨trivial,rfl⟩]; rfl)

end ProofSTT.Foundation.Universe.Calculus
