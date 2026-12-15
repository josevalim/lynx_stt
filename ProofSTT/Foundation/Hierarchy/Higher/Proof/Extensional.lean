import ProofSTT.Foundation.Hierarchy.Higher.Proof.Reify
import ProofSTT.Foundation.Hierarchy.Proof.Extensional

/-! Propositional extensionality from disjoint singleton data and
Boolean subtyping. Both sides have to be typed as truth values. -/
namespace ProofSTT.Foundation.Hierarchy
open Term

variable {Γ : Scope} {Δ : Context} {i : Nat} {x y p q : Term}

namespace Derivation

def resolve (u : Derivation Γ Δ i x (.join p q)) (n : Derivation Γ Δ i x (.neg p)) :
    Derivation Γ Δ i x q :=
  let v : q.valid Γ i := (Bool.and_eq_true_iff.mp u.dst).2
  let e := refl u.ctx (a := .neg q) v
  let bad := disjoint (casesOnJoin (n.left e.src).disjoint (e.right u.src).disjoint)
  byCases ((refl u.ctx v).right u.src) (((u.left e.src).contradiction bad).trans (bot u.ctx v))

def introNot (u : Proof Γ (⟨0,truth,p⟩::Δ) .bot) : Proof Γ Δ (notP p) :=
  let s := Higher.Bits.valid_not (p := p) u.ctx.head.2
  split (u.trans (bot u.ctx s)) (negative (u.ctx.tail.extend s))

def mt (f : Proof Γ Δ (imp p q)) (n : Proof Γ Δ (notP q)) : Proof Γ Δ (notP p) :=
  let h := f.both n
  let v : p.valid Γ 0 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp f.dst).1).2
  let w := (h.ctx.cons h.src h.dst).cons (a := truth) rfl v
  let k : Proof _ _ (.meet (imp p q) (notP q)) := hyp w 1
  cut h (introNot ((k.projectL.mp (hyp w 0)).contradiction k.projectR.projectR))

def common (s : Proof Γ Δ (single i x))
    (l : Derivation Γ Δ i p x) (r : Derivation Γ Δ i q x)
    (u : Proof Γ Δ (single i p)) (v : Proof Γ Δ (single i q)) :
    Proof Γ Δ (eqv i p q) :=
  reflectEq (l.trans (unique s v r)) (r.trans (unique s u l))

end Derivation

namespace Higher.Bits
open Derivation

def isFalse (s : Proof Γ Δ (typed 0 x bits)) (h : Proof Γ Δ (notP (Higher.read x))) :
    Derivation Γ Δ 0 x no := by
  let c := s.both h
  let w := c.ctx.cons c.src c.dst
  let k := w.cons (b := truth) s.point rfl
  let yes : Derivation _ _ 0 x truth := hyp k 0
  let old : Proof _ _ (.meet (typed 0 x bits) (notP (Higher.read x))) := hyp k 1
  let bad := yes.reflect.contradiction old.projectR.projectR
  let z := empty (literal k .nil) bad s.point (d := no) rfl
  let m := w.extend (valid_diff (b := truth) s.point rfl)
  let info : Proof _ _ (.meet (typed 0 x.up bits) (notP (Higher.read x.up))) :=
    hyp m 2 (by simp only [typed,← up_single]; rfl)
  let n := (unique info.projectL.projectL (fresh m) (bound m).projectL).trans (bound m).projectR
  exact cut c (split z (resolve info.projectL.projectR.read n))

def agree (v : Val) (s : Proof Γ Δ (single 0 x)) (u : Proof Γ Δ (single 0 y))
    (l : Derivation Γ Δ 0 x (.lit v)) (r : Derivation Γ Δ 0 y (.lit v)) :
    Proof Γ Δ (eqv 0 x y) :=
  common (literal s.ctx v) l r s u

def ext (s : Proof Γ Δ (typed 0 x bits)) (t : Proof Γ Δ (typed 0 y bits))
    (f : Proof Γ Δ (imp (Higher.read x) (Higher.read y)))
    (g : Proof Γ Δ (imp (Higher.read y) (Higher.read x))) :
    Proof Γ Δ (eqv 0 x y) := by
  let c := (s.both t).both (f.both g)
  let w := c.ctx.cons c.src c.dst
  let k := w.cons (a := truth) rfl (valid_read s.point)
  let values := Term.meet (typed 0 x bits) (typed 0 y bits)
  let r := Higher.read x
  let u := Higher.read y
  let fact : Proof _ _ (.meet values (.meet (imp r u) (imp u r))) := hyp k 1
  let hx : Proof _ _ r := hyp k 0
  let hy := fact.projectR.projectL.mp hx
  let yes := agree .nil fact.projectL.projectL.projectL fact.projectL.projectR.projectL
    hx.read hy.read
  let m := w.extend (valid_not (valid_read s.point))
  let old : Proof _ _ (.meet values.up (Term.meet (imp r u) (imp u r)).up) := hyp m 2
  let vs := old.projectL.convert rfl (show values.up = .meet (typed 0 x.up bits) (typed 0 y.up bits)
    by change Term.meet (.meet (single 0 x).up _) (.meet (single 0 y).up _) = _
       rw [up_single,up_single]; rfl)
  let nx := negative m
  let ny := old.projectR.projectR.mt nx
  let no := agree (.atom "false") vs.projectL.projectL vs.projectR.projectL
    (isFalse vs.projectL nx) (isFalse vs.projectR ny)
  exact cut c (split yes no)

end Higher.Bits
end ProofSTT.Foundation.Hierarchy
