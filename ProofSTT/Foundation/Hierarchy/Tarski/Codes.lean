import ProofSTT.Foundation.Hierarchy.Tarski.Singleton

/-!
Tarski-style universes of set codes. Formation, decoding, reconstruction
and extensionality are admissible, including when a code is a variable.
No conversion or universe-specific inference goes into the checker.
-/
namespace ProofSTT.Foundation.Hierarchy
open Term

variable {Γ : Scope} {Δ : Context} {i j : Nat} {a b c d : Term}

namespace Term

theorem up_decode (i a) : (decodeSet i a).up = decodeSet i a.up := by
  have e := bind_decode (Term.var ∘ Nat.succ) i a
  simpa only [Term.up,← bind_rename,bind_id] using e

theorem inst_decode (i a x) : (decodeSet i a).inst x = decodeSet i (a.inst x) := bind_decode ..

theorem up_universe (i) : (universeOf i).up = universeOf i := up_closed (valid_universe [] i)

end Term

namespace Derivation

def quote (w : Scoped Γ Δ) (s : a.valid Γ i) :
    Proof Γ Δ (typed (i+1) (.box a) (universeOf i)) :=
  typing (boxed w s)
    (exR (valid_box (valid_here Γ i)) s (refl w (valid_box s)))

def sort (w : Scoped Γ Δ) (i) :
    Proof Γ Δ (typed (i+2) (.box (universeOf i)) (universeOf (i+1))) :=
  quote w (valid_universe Γ i)

def toDecode (w : Scoped Γ Δ) (s : a.valid Γ i) :
    Derivation Γ Δ i a (decodeSet i (.box a)) := by
  let k := valid_here Γ i
  apply exR (valid_select (valid_member k (valid_up (valid_box s) i)) k) s
  rw [inst_select]
  have e : (memberOf i (.var 0) a.box.up).inst a = inc (i+1) a.box a.box := by
    change inc _ a.box (a.box.up.inst a) = _
    rw [inst_up]
  rw [e]
  exact selectR (refl w (valid_box s)).reflect s

def fromDecode (w : Scoped Γ Δ) (s : a.valid Γ i) :
    Derivation Γ Δ i (decodeSet i (.box a)) a := by
  let k := valid_here Γ i
  let m := valid_member k (valid_up (valid_box s) i)
  let r := (w.lift i).extend (valid_meet (a := truth) rfl m)
  exact exL (unionL (unbox (selected r).read))

def decodeQuote (w : Scoped Γ Δ) (s : a.valid Γ i) :
    Proof Γ Δ (eqv i (decodeSet i (.box a)) a) :=
  reflectEq (fromDecode w s) (toDecode w s)

/-- If a singleton is in the universe, decoding and boxing it
recovers that very point. The universe premise is essential. -/
def reboxRight (p : Proof Γ Δ (typed (i+1) c (universeOf i))) :
    Derivation Γ Δ (i+1) c (.box (decodeSet i c)) := by
  have s := p.projectL
  have m := p.projectR.read
  let w := s.ctx.cons s.src s.dst
  let k := valid_here Γ i
  let x := valid_box k
  let y := valid_up p.point i
  let v := w.lift i
  let u := boxed v k
  let z := (v.cons u.src u.dst).cons x y
  have eq : Derivation _ _ _ (.box (.var 0)) c.up := hyp z 0
  have point : Proof _ _ (single (i+1) c.up) := hyp z 2 (by rw [← up_single]; rfl)
  let sym := unique point (boxed z k) eq
  have code := congruence (valid_decode (valid_here (i::Γ) (i+1))) (reflectEq eq sym)
  rw [inst_decode,inst_decode] at code
  have e := reflectEq ((toDecode z k).trans code.readEq) (code.projectR.read.trans (fromDecode z k))
  have b : Derivation _ _ (i+1) (.box (.var 0)) (.box (decodeSet i c.up)) :=
    box e.readEq e.projectR.read
  have l := pointCase u y b
  rw [← up_decode] at l
  have all : Derivation Γ _ (i+1) (universeOf i) (.join (.neg c) (.box (decodeSet i c))) :=
    exL l
  exact eliminateLeft (m.trans (cut s all))

def rebox (p : Proof Γ Δ (typed (i+1) c (universeOf i))) :
    Proof Γ Δ (eqv (i+1) (.box (decodeSet i c)) c) :=
  let e := reboxRight p
  reflectEq (unique (boxed p.ctx (valid_decode p.point)) p.projectL e) e

def codeExt (p : Proof Γ Δ (typed (i+1) c (universeOf i)))
    (q : Proof Γ Δ (typed (i+1) d (universeOf i)))
    (e : Proof Γ Δ (eqv i (decodeSet i c) (decodeSet i d))) :
    Proof Γ Δ (eqv (i+1) c d) :=
  let l := (rebox p).projectR.read.trans ((box e.readEq e.projectR.read).trans (rebox q).readEq)
  reflectEq l (unique q.projectL p.projectL l)

end Derivation
end ProofSTT.Foundation.Hierarchy
