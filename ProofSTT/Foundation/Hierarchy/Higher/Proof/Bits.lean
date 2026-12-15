import ProofSTT.Foundation.Hierarchy.Higher.Proof.Numerals
import ProofSTT.Foundation.Extensional

/-!
Switch between truth as data and a proposition as a subset of {[]}.
Both directions, including falsity, are derivations of inclusions.
-/
namespace ProofSTT.Foundation.Hierarchy
open Term

variable {Γ : Scope} {Δ : Context} {i j : Nat} {a b x p : Term}

namespace Derivation

def singleOf (s : Proof Γ Δ (single i x)) (l : Derivation Γ Δ i x a)
    (r : Derivation Γ Δ i a x) : Proof Γ Δ (single i a) := by
  let body := valid_inc (valid_up l.dst i) (valid_here Γ i)
  apply unionR body s l
  exact r.reflect.convert rfl (congrArg (fun t => inc i t x) (inst_up a x).symm)

def unionEmpty (h : b.valid (i::Γ) j) (u : Derivation Γ Δ i x .bot) :
    Derivation Γ Δ j (.iUnion i x b) .bot :=
  let w := (u.ctx.cons u.src u.dst).extend u.src
  let n : Derivation _ _ i x.up .bot := hyp w 2
  cut u (unionL (empty (fresh w) ((bound w).trans n) h rfl))

def selectL (w : Scoped Γ Δ) (s : p.valid Γ 0) (h : a.valid Γ i) :
    Derivation Γ Δ i (select p a) a :=
  unionL (refl (w.extend (valid_meet (a := truth) rfl s)) (valid_up h 0))

def denied (d : Proof Γ Δ (notP p)) (h : a.valid Γ i) :
    Derivation Γ Δ i (select p a) .bot :=
  let v : p.valid Γ 0 := (Bool.and_eq_true_iff.mp d.dst).2
  unionEmpty (valid_up h 0)
    (contradiction ((refl d.ctx v).right d.src) (d.projectR.left v))

def double (d : Proof Γ Δ p) : Proof Γ Δ (notP (notP p)) :=
  let n := contradiction (d.left (c := .neg p) d.dst) ((refl d.ctx (a := .neg p) d.dst).right d.src)
  (idTruth d.ctx).both (disjoint (n.trans (bot d.ctx (a := .neg truth) rfl)))

end Derivation

namespace Higher.Bits
open Derivation

abbrev no := Term.lit (.atom "false")

theorem valid_not (s : p.valid Γ 0) : (notP p).valid Γ 0 := valid_diff (a := truth) rfl s

def apart (w : Scoped Γ Δ) : Derivation Γ Δ 0 no (.neg truth) :=
  let c := (D.apart (u := .atom "false") (v := .nil) (Γ := []) (by decide)).certificate
  let h : Bundle.check ⟨[],c⟩ := by decide +kernel
  Derivation.base w h

def decideYes (d : Proof Γ Δ p) : Derivation Γ Δ 0 (decideP p) truth :=
  casesOnJoin (selectL d.ctx d.dst rfl)
    ((denied d.double (a := no) (i := 0) rfl).trans (bot d.ctx d.src))

def decideNo (d : Proof Γ Δ (notP p)) : Derivation Γ Δ 0 (decideP p) no :=
  casesOnJoin ((denied d d.src).trans (bot d.ctx (a := no) rfl)) (selectL d.ctx d.dst rfl)

def chooseYes (d : Proof Γ Δ p) : Derivation Γ Δ 0 truth (decideP p) :=
  (selectR d d.src).inl (valid_select (valid_not d.dst) (a := no) rfl)

def chooseNo (d : Proof Γ Δ (notP p)) : Derivation Γ Δ 0 no (decideP p) :=
  (selectR d (i := 0) (a := no) rfl).inr
    (valid_select (p := p) (Bool.and_eq_true_iff.mp d.dst).2 d.src)

def decideTyped (w : Scoped Γ Δ) (s : p.valid Γ 0) : Proof Γ Δ (typed 0 (decideP p) bits) :=
  let k := w.cons (a := truth) rfl s
  let d : Proof _ _ p := hyp k 0
  let yes := singleOf (literal k .nil) (chooseYes d) (decideYes d)
  let m := w.extend (valid_not s)
  let n := negative m
  let f := singleOf (literal m (.atom "false")) (chooseNo n) (decideNo n)
  let good := typing yes ((decideYes d).inl (c := no) rfl)
  let bad := typing f ((decideNo n).inr (c := truth) rfl)
  split good (bad.convert rfl (by
    change typed 0 (decideP p.up) bits = Term.meet (single 0 (decideP p)).up _
    rw [up_single]; rfl))

def introduce (d : Proof Γ Δ p) : Proof Γ Δ (Higher.read (decideP p)) := (decideYes d).reflect

def eliminate (s : p.valid Γ 0) (d : Proof Γ Δ (Higher.read (decideP p))) :
    Proof Γ Δ p :=
  let w := d.ctx.cons d.src d.dst
  let m := w.cons (a := truth) rfl (valid_not s)
  let t : Proof _ _ (Higher.read (decideP p)) := hyp m 1
  let n : Proof _ _ (notP p) := hyp m 0
  let e := ((chooseNo n).trans t.read).contradiction (apart m)
  cut d (byContra (empty (literal m (.atom "false")) e rfl rfl))

def falseIntro (d : Proof Γ Δ .bot) : Proof Γ Δ (Higher.read no) :=
  d.trans (bot d.ctx (valid_read (x := no) rfl))

def falseElim (d : Proof Γ Δ (Higher.read no)) : Proof Γ Δ .bot :=
  empty (literal d.ctx (.atom "false")) (d.read.contradiction (apart d.ctx)) rfl rfl

end Higher.Bits
end ProofSTT.Foundation.Hierarchy
