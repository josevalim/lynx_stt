import ProofSTT.Foundation.Hierarchy.Tarski.Lift

/-!
Decoding a whole collection unions the sets it names. These are
inclusion principles for this operation. In particular the union of
the singleton images of elements of A is A at its original rank.
-/
namespace ProofSTT.Foundation.Hierarchy.Derivation
open Term

variable {Γ : Scope} {Δ : Context} {i : Nat} {a b c d x : Term}

def decodeIn (p : Derivation Γ Δ (i+1) (.box a) c) :
    Derivation Γ Δ i a (decodeSet i c) := by
  let k := valid_here Γ i
  apply exR (valid_select (valid_member k (valid_up p.dst i)) k) p.src
  rw [inst_select]
  have e : (memberOf i (.var 0) c.up).inst a = inc (i+1) (.box a) c := by
    change inc _ a.box (c.up.inst a) = _
    rw [inst_up]
  rw [e]
  exact selectR p.reflect p.src

def decodeMono (p : Derivation Γ Δ (i+1) c d) :
    Derivation Γ Δ i (decodeSet i c) (decodeSet i d) := by
  let h := valid_member (valid_here Γ i) (valid_up p.src i)
  let r := ((p.ctx.cons p.src p.dst).lift i).extend (valid_meet (a := truth) rfl h)
  have old : Derivation _ _ (i+1) c.up.up d.up.up := hyp r 2
  have v := decodeIn ((selected r).read.trans old)
  rw [← up_decode,← up_decode] at v
  exact cut p (exL (unionL v))

def liftSubset (p : Derivation Γ Δ (i+1) (.box x) (liftSet i a)) :
    Derivation Γ Δ i x a :=
  let v : x.valid Γ i := p.src
  (toDecode p.ctx v).trans (liftOut (typing (boxed p.ctx v) p)).projectR.read

def decodeLift (w : Scoped Γ Δ) (s : a.valid Γ i) :
    Proof Γ Δ (eqv i (decodeSet i (liftSet i a)) a) := by
  apply reflectEq
  · let h := valid_member (valid_here Γ i) (valid_up (valid_lift s) i)
    let r := (w.lift i).extend (valid_meet (a := truth) rfl h)
    exact exL (unionL (liftSubset (selected r).read))
  · let v := variable0 (w.extend s)
    have j := decodeIn (liftIn v).projectR.read
    rw [← up_lift,← up_decode] at j
    exact value j

/-- Power contains every named subset of the input. -/
def powerIn (d : Derivation Γ Δ i b a) :
    Derivation Γ Δ (i+1) (.box b) (power i a) := by
  let k := valid_here Γ i
  apply exR (valid_select (valid_inc k (valid_up d.dst i)) (valid_box k)) d.src
  rw [inst_select]
  have e : (inc i (.var 0) a.up).inst b = inc i b a := by
    change inc _ b (a.up.inst b) = _
    rw [inst_up]
  rw [e]
  exact selectR d.reflect (valid_box d.src)

def powerUniverse (w : Scoped Γ Δ) (s : a.valid Γ i) :
    Derivation Γ Δ (i+1) (power i a) (universeOf i) := by
  let h := valid_inc (valid_here Γ i) (valid_up s i)
  let r := (w.lift i).extend (valid_meet (a := truth) rfl h)
  have u := (quote r (valid_up (valid_here Γ i) 0)).projectR.read
  exact exL (unionL (u.convert rfl (by rw [up_universe,up_universe])))

theorem bind_power (σ i a) : (power i a).bind σ = power i (a.bind σ) := by
  simp only [power,ex,Term.bind,bind_select,bind_inc,bind_up]
  rfl

theorem up_power (i a) : (power i a).up = power i a.up := by
  simpa only [Term.up,← bind_rename,bind_id] using bind_power (Term.var ∘ Nat.succ) i a

def powerMono (d : Derivation Γ Δ i a b) :
    Derivation Γ Δ (i+1) (power i a) (power i b) := by
  let h := valid_inc (valid_here Γ i) (valid_up d.src i)
  let r := ((d.ctx.cons d.src d.dst).lift i).extend (valid_meet (a := truth) rfl h)
  have old : Derivation _ _ i a.up.up b.up.up := hyp r 2
  have p := powerIn ((selected r).read.trans old)
  rw [← up_power,← up_power] at p
  exact cut d (exL (unionL p))

end ProofSTT.Foundation.Hierarchy.Derivation
