import ProofSTT.Foundation.Universe.Calculus.Compile

/-! Regularity. Each closed typing proof also computes a separate
certificate that the type it returns lies in a definite sort. -/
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

def instantiateForm (p : Form h (a::Γ) b j) (u : Has h Γ x a) : Form h Γ (b.inst x) j := by
  have k := Sequent.specialize (Sequent.universal p) u
  rw [Omega.Term.inst_typed, Omega.Term.inst_zero (Sorts.sort_valid 0 j)] at k
  rw [Form,E.term_inst]
  exact k

def motiveForm (d : Form h ((E.equal x.shift (.var 0))::a::Γ) b j)
    (v : Has h Γ y a) (e : Has h Γ p (.equal x y)) : Form h Γ (b.motive y p) j := by
  have first := Sequent.specialize (Sequent.universal (Sequent.universal d)) v
  let σ := Omega.Term.liftSub (Foundation.push y.term Term.var)
  have st : Fact Γ.length (context h Γ) (every ((E.equal x.shift (.var 0)).el.inst y.term)
      (typed (b.term.bind σ) (Sorts.sort j))) := by
    have z (t u : Term) (s : Nat → Term) :
        (typed t u).bind s = typed (t.bind s) (u.bind s) := by
      unfold typed
      rw [Omega.Term.bind,Omega.Term.bind_single]
      rfl
    change Fact Γ.length (context h Γ) (every ((E.equal x.shift (.var 0)).el.inst y.term)
      ((typed b.term (Sorts.sort j)).bind σ)) at first
    rw [z, Omega.Term.bind_closed (Sorts.sort_valid 0 _)] at first
    exact first
  have m : (E.equal x.shift (.var 0)).el.inst y.term = (E.equal x y).el := by
    rw [E.el, Omega.Term.inst, E.bind_read]
    change readSet (.box (identity (x.shift.term.inst y.term) y.term)) = _
    rw [E.term_shift,Omega.Term.inst_up]
    rfl
  rw [m] at st
  have q := st.specialize e
  rw [Omega.Term.inst_typed,Omega.Term.inst_zero (Sorts.sort_valid 0 j)] at q
  rw [Form,E.motive,E.term_inst,E.term_inst,E.term_shift,Omega.Term.inst_inst,Omega.Term.inst_up]
  exact q

/-- A context supplies formation evidence for each lookup, with the
type correctly weakened over all declarations to its left. -/
def Ready (h : Nat) (Γ : List E) := ∀ {i a}, Lookup Γ i a → Σ j, Form h Γ a j

def Ready.nil (h) : Ready h [] := fun l => nomatch l

theorem motiveContext (u : Has h Γ x a) :
    Good h ((E.equal x.shift (.var 0))::a::Γ) := by
  apply Good.push (Good.push u.ctx u.sub.dst)
  simp [E.el,E.term,E.term_shift,identity,valid,u.sub.src]

namespace Deriv

def formation (d : Deriv h Γ (.typed t a)) (w : Good h Γ) (env : Ready h Γ) :
    Σ i, Form h Γ a i := by
  cases d with
  | coreValue p _ => exact ⟨_,p.compile w⟩
  | var l => exact env l
  | name _ k => exact ⟨_,universeProof w k⟩
  | point v => exact ⟨_,Calculus.singleton w v⟩
  | lam p q _ => exact ⟨_,(Deriv.product p q).compile w⟩
  | app p q _ u =>
    exact ⟨_,instantiateForm (q.compile (extended (p.compile w))) (u.compile w)⟩
  | pair p q _ _ => exact ⟨_,(Deriv.sigma p q).compile w⟩
  | fst p _ _ => exact ⟨_,p.compile w⟩
  | snd p q u =>
    exact ⟨_,instantiateForm (q.compile (extended (p.compile w))) ((Deriv.fst p q u).compile w)⟩
  | classOf d e _ => exact ⟨_,(Deriv.quot d e).compile w⟩
  | descend _ d e m p _ _ =>
    let l := extended ((Deriv.quot d e).compile w)
    exact ⟨_,instantiateForm (m.compile l) (p.compile w)⟩
  | intro u v _ => exact ⟨0,(Deriv.equality u v).compile w⟩
  | J _ u v m e _ =>
    exact ⟨_,motiveForm (m.compile (motiveContext (u.compile w))) (v.compile w) (e.compile w)⟩
  | convert _ v _ => exact ⟨_,v.compile w⟩
  | witness d _ => exact ⟨_,(Deriv.trunc d).compile w⟩
  | collapse _ d m e _ _ =>
    exact ⟨_,instantiateForm (m.compile (extended (Calculus.trunc (d.compile w)))) (e.compile w)⟩

def regular (d : Deriv h [] (.typed t a)) : Σ i, Form h [] a i :=
  d.formation (Good.nil h) (Ready.nil h)

def typeCert (d : Deriv h [] (.typed t a)) := d.regular.2.certificate

theorem type_checked (d : Deriv h [] (.typed t a)) : d.typeCert.check :=
  d.regular.2.accepted

theorem typed_sound (d : Deriv h [] (.typed t a)) (k : Supports.{u} h) (ρ : Env.{u}) :
    holds ρ (typed a.term (Sorts.sort d.regular.1)) ∧ holds ρ (typed t.term a.el) :=
  ⟨Certificate.sound d.type_checked ρ (by simpa [typeCert,Sequent.certificate,levels] using k)
    _ rfl, d.closed k ρ⟩

end Deriv

end ProofSTT.Foundation.Universe.Calculus
