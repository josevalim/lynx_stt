import ProofSTT.Foundation.Hierarchy.Proof.Order

/-! Introduction and elimination with explicit level and singleton witnesses. -/
namespace ProofSTT.Foundation.Hierarchy
open Term

variable {Γ : Scope} {Δ : Context} {i j : Nat} {a b c d x : Term}

theorem Scoped.parent (w : Scoped (i::Γ) (Hierarchy.extend Δ i a)) : Scoped Γ Δ := w.tail.tail.drop
theorem Scoped.domain (w : Scoped (i::Γ) (Hierarchy.extend Δ i a)) : a.valid Γ i :=
  of_valid_up (a := a) w.tail.head.2

namespace Derivation

def fresh (w : Scoped (i::Γ) (extend Δ i a)) :
    Proof (i::Γ) (extend Δ i a) (single i (.var 0)) := hyp w 0

def bound (w : Scoped (i::Γ) (extend Δ i a)) :
    Derivation (i::Γ) (extend Δ i a) i (.var 0) a.up := hyp w 1

def value (p : Derivation (i::Γ) (extend Δ i a) i (.var 0) b.up) :
    Derivation Γ Δ i a b :=
  one (.bind .value) p (p.ctx.parent.goal p.ctx.domain (of_valid_up p.dst)) rfl

def unionL (p : Derivation (i::Γ) (extend Δ i a) j b c.up) :
    Derivation Γ Δ j (.iUnion i a b) c :=
  one (.bind .unionL) p
    (p.ctx.parent.goal (valid_union p.ctx.domain p.src) (of_valid_up p.dst)) rfl

def unionR (h : b.valid (i::Γ) j) (s : Proof Γ Δ (single i x)) (u : Derivation Γ Δ i x a)
    (p : Derivation Γ Δ j c (b.inst x)) : Derivation Γ Δ j c (.iUnion i a b) :=
  three (.bind (.unionR x)) s u p (p.ctx.goal p.src (valid_union u.dst h)) rfl

def unionMono (p : Derivation Γ Δ i a c) (q : Derivation (i::Γ) (extend Δ i a) j b d) :
    Derivation Γ Δ j (.iUnion i a b) (.iUnion i c d) :=
  two (.bind .unionMono) p q (p.ctx.goal (valid_union p.src q.src) (valid_union p.dst q.dst))
    (by simp [Rule.step,Binder.step])

def interL (h : b.valid (i::Γ) j) (s : Proof Γ Δ (single i x)) (u : Derivation Γ Δ i x a)
    (p : Derivation Γ Δ j (b.inst x) c) : Derivation Γ Δ j (inter i a b) c :=
  three (.bind (.interL x)) s u p (p.ctx.goal (valid_union u.dst h) p.dst) rfl

def interR (p : Derivation (i::Γ) (extend Δ i a) j c.up b) :
    Derivation Γ Δ j c (inter i a b) :=
  one (.bind .interR) p
    (p.ctx.parent.goal (of_valid_up p.src) (valid_union p.ctx.domain p.dst)) rfl

def allL (h : b.valid (i::Γ) j) (m : x.valid Γ i)
    (p : Derivation Γ Δ j (b.inst x) c) : Derivation Γ Δ j (.all i b) c :=
  one (.bind (.allL x)) p (p.ctx.goal h p.dst) (by simp [Rule.step,Binder.step,m])

def allR (p : Derivation (i::Γ) (liftCtx Δ) j a.up b) :
    Derivation Γ Δ j a (.all i b) :=
  one (.bind .allR) p (p.ctx.drop.goal (of_valid_up p.src) p.dst) rfl

def exL (p : Derivation (i::Γ) (liftCtx Δ) j b a.up) :
    Derivation Γ Δ j (ex i b) a :=
  one (.bind .exL) p (p.ctx.drop.goal p.src (of_valid_up p.dst)) rfl

def exR (h : b.valid (i::Γ) j) (m : x.valid Γ i)
    (p : Derivation Γ Δ j c (b.inst x)) : Derivation Γ Δ j c (ex i b) :=
  one (.bind (.exR x)) p (p.ctx.goal p.src h) (by simp [Rule.step,Binder.step,ex,m])

def literal (w : Scoped Γ Δ) (v : Val) : Proof Γ Δ (single 0 (.lit v)) :=
  close (.bridge (.literal v)) (w.goal rfl (valid_single (i := 0) (a := .lit v) rfl))
    (by simp [Rule.step,Bridge.step])

def boxed (w : Scoped Γ Δ) (h : a.valid Γ i) : Proof Γ Δ (single (i+1) (.box a)) :=
  close (.bridge (.boxed i a)) (w.goal rfl (valid_single (i := i+1) (a := .box a) h))
    (by simp [Rule.step,Bridge.step])

def paired (s : Proof Γ Δ (single i a)) (t : Proof Γ Δ (single i b)) :
    Proof Γ Δ (single i (.prod a b)) :=
  two (.bridge (.paired i a b)) s t (s.ctx.goal rfl
    (valid_single (valid_prod (valid_of_single s.dst) (valid_of_single t.dst))))
    (by simp [Rule.step,Bridge.step])

def box (p : Derivation Γ Δ i a b) (q : Derivation Γ Δ i b a) :
    Derivation Γ Δ (i+1) (.box a) (.box b) :=
  two (.bridge .box) p q (p.ctx.goal p.src p.dst) rfl

def unbox (p : Derivation Γ Δ (i+1) (.box a) (.box b)) : Derivation Γ Δ i a b :=
  one (.bridge .unbox) p (p.ctx.goal p.src p.dst) rfl

def graph (s : Proof Γ Δ (single 0 x)) (p : Derivation Γ Δ 0 x (total a b))
    (h : a.valid Γ 0) (k : b.valid Γ 0) : Derivation Γ Δ 1 (asMap x a) (space 0 a b) :=
  two (.bridge (.graph x a b)) s p (p.ctx.goal (valid_asMap p.src h) (valid_space h k))
    (by simp [Rule.step,Bridge.step])

def base (w : Scoped Γ Δ) {u : Foundation.Bundle} (h : u.check) :
    Derivation Γ Δ 0 (Term.base u.main.lhs) (Term.base u.main.rhs) :=
  let v := Certificate.sorted ((Certificate.ground_iff u).mpr h)
  close (.bridge (.base u)) (w.goal (valid_append (Γ := []) v.1 Γ) (valid_append (Γ := []) v.2 Γ))
    (by simp [Rule.step,Bridge.step,h])

end Derivation
end ProofSTT.Foundation.Hierarchy
