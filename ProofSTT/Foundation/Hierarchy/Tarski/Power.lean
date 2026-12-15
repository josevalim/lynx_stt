import ProofSTT.Foundation.Hierarchy.Tarski.Extensionality

/-! A code belongs to the power type precisely when the set it names
is included in the bound. The equivalence also holds for provability. -/
namespace ProofSTT.Foundation.Hierarchy
open Term

namespace Derivation
variable {Γ : Scope} {Δ : Context} {i : Nat} {a b c x : Term}

def powerSubset (s : a.valid Γ i) (d : Derivation Γ Δ (i+1) (.box x) (power i a)) :
    Derivation Γ Δ i x a := by
  let k := valid_here Γ i
  let h := valid_inc k (valid_up s i)
  let r := (d.ctx.lift i).extend (valid_meet (a := truth) rfl h)
  let old := (selected r).read
  let u := boxed (r.cons old.src old.dst) (valid_up k 0)
  let t : x.valid Γ i := d.src
  let y := valid_up (valid_up t i) 0
  let z := (u.ctx.cons u.src u.dst).cons (valid_box (valid_up k 0)) (valid_box y)
  have link : Derivation _ _ (i+1) (.box (.var 1)) (.box x.up.up) := hyp z 0
  have bound : Derivation _ _ i (.var 1) a.up.up := hyp z 2
  have e := (unbox (unique (boxed z y) (boxed z (valid_up k 0)) link)).trans bound
  let step := (top z link.src).trans (selectR e.reflect (a := Term.top) (i := i+1) rfl)
  have l := cut old (pointCase u (valid_box y) step)
  change Derivation _ _ _ _ (.join (.neg x.box.up.up) (select (inc i x a).up.up Term.top.up.up)) at l
  rw [← up_select,← up_select] at l
  have v : Derivation Γ Δ (i+1) (power i a) (.join (.neg x.box) (select (inc i x a) Term.top)) :=
    exL (unionL l)
  exact (fromSelection (boxed d.ctx t) (eliminateLeft (d.trans v))).read

def decodePower (w : Scoped Γ Δ) (s : a.valid Γ i) :
    Proof Γ Δ (eqv i (decodeSet i (power i a)) a) := by
  let h := valid_member (valid_here Γ i) (valid_up (valid_power s) i)
  let r := (w.lift i).extend (valid_meet (a := truth) rfl h)
  have old := (selected r).read
  let d : Derivation _ _ (i+1) (.box (.var 1)) (power i a.up.up) :=
    old.convert rfl (by change (power i a).up.up = _; rw [up_power,up_power])
  exact reflectEq (exL (unionL (powerSubset (valid_up (valid_up s _) _) d)))
    (decodeIn (powerIn (refl w s)))

def powerOut (s : a.valid Γ i) (p : Derivation Γ Δ (i+1) c (power i a)) :
    Derivation Γ Δ i (decodeSet i c) a :=
  p.decodeMono.trans (decodePower p.ctx s).readEq

def powerOf (p : Proof Γ Δ (typed (i+1) c (universeOf i)))
    (s : Derivation Γ Δ i (decodeSet i c) a) :
    Proof Γ Δ (typed (i+1) c (power i a)) :=
  typing p.projectL ((reboxRight p).trans s.powerIn)

end Derivation

namespace Tarski.Has
variable {Γ : Telescope} {i : Nat} {a b c : E}

def powerElim (s : Γ.Form i a) (d : Has Γ (i+1) c (.power i a)) :
    Proves Γ (.incl i (.el i c) a) :=
  .subset (Derivation.powerOut s d.compile.projectR.read)

def powerOf (d : Has Γ (i+1) c (.univ i)) (h : Proves Γ (.incl i (.el i c) a)) :
    Has Γ (i+1) c (.power i a) := ofEvidence (d.compile.powerOf h.inclusion)

theorem power_iff (s : Γ.Form i a) (d : Has Γ (i+1) c (.univ i)) :
    Nonempty (Has Γ (i+1) c (.power i a)) ↔ Nonempty (Proves Γ (.incl i (.el i c) a)) :=
  ⟨fun ⟨k⟩ => ⟨powerElim s k⟩,fun ⟨h⟩ => ⟨powerOf d h⟩⟩

theorem member_iff (s : Γ.Form i a) :
    Nonempty (Has Γ (i+1) (.code b) (.power i a)) ↔ Nonempty (Proves Γ (.incl i b a)) :=
  ⟨fun ⟨k⟩ => ⟨.subset (Derivation.powerSubset s k.compile.projectR.read)⟩,
    fun ⟨h⟩ => ⟨powerIntro h⟩⟩

def unionPower (w : Γ.Ok) (s : Γ.Form i a) : Proves Γ (.eq i (.el i (.power i a)) a) :=
  ofStatement (Derivation.decodePower w s)

end Tarski.Has
end ProofSTT.Foundation.Hierarchy
