import ProofSTT.Foundation.Hierarchy.Tarski.Image

/-!
Cumulativity by explicit transport. Lifting a type takes its direct
image under singleton boxing. Lowering a lifted value is total on
that image. Both round trips have evidence.
-/
namespace ProofSTT.Foundation.Hierarchy
open Term

variable {Γ : Scope} {Δ : Context} {i j : Nat} {a b x y : Term}

namespace Term

theorem up_lift (i a) : (liftSet i a).up = liftSet i a.up := rfl
theorem inst_lift (i a x) : (liftSet i a).inst x = liftSet i (a.inst x) := rfl

end Term

namespace Derivation

def liftIn (d : Proof Γ Δ (typed i x a)) :
    Proof Γ Δ (typed (i+1) (.box x) (liftSet i a)) :=
  typing (boxed d.ctx d.point) (unionR (valid_box (valid_here Γ i))
    d.projectL d.projectR.read (refl d.ctx (valid_box d.point)))

def liftMono (d : Derivation Γ Δ i a b) :
    Derivation Γ Δ (i+1) (liftSet i a) (liftSet i b) :=
  unionMono d (refl (d.ctx.extend d.src) (valid_box (valid_here ..)))

def inUniverse (d : Proof Γ Δ (typed (i+1) y (liftSet i a))) :
    Proof Γ Δ (typed (i+1) y (universeOf i)) := by
  let v : a.valid Γ i := (Bool.and_eq_true_iff.mp d.carrier).1
  let w := d.ctx.extend v
  have eq := (quote w (valid_here Γ i)).projectR.read
  exact d.widen (unionL (eq.convert rfl (up_universe i).symm))

def liftOut (d : Proof Γ Δ (typed (i+1) y (liftSet i a))) :
    Proof Γ Δ (typed i (decodeSet i y) a) := by
  let v : a.valid Γ i := (Bool.and_eq_true_iff.mp d.carrier).1
  let k := valid_here Γ i
  let w := caseScoped d.ctx v (valid_box k) d.point
  let s := boxed ((d.ctx.cons d.src d.projectL.dst).extend v) k
  let same := chain (decodeEq (caseEq w)) (decodeQuote w k)
  let r := (caseInput w).changeValue same.symm
  apply imageElim d s
  rw [up_typed,up_decode]
  exact r

def lowerRaise (d : Proof Γ Δ (typed i x a)) :
    Proof Γ Δ (eqv i (decodeSet i (.box x)) x) :=
  decodeQuote d.ctx d.point

def raiseLower (d : Proof Γ Δ (typed (i+1) y (liftSet i a))) :
    Proof Γ Δ (eqv (i+1) (.box (decodeSet i y)) y) :=
  rebox (inUniverse d)

def liftReflect (d : Derivation Γ Δ (i+1) (liftSet i a) (liftSet i b)) :
    Derivation Γ Δ i a b := by
  have u : a.valid Γ i := (Bool.and_eq_true_iff.mp d.src).1
  let w := (d.ctx.cons d.src d.dst).extend u
  have e : Derivation _ _ (i+1) (liftSet i a.up) (liftSet i b.up) := hyp w 2
  have k := liftOut ((liftIn (variable0 w)).widen e)
  exact cut d (value ((k.changeValue (decodeQuote w (valid_here Γ i))).projectR.read))

theorem lift_provable_iff :
    Nonempty (Derivation Γ Δ (i+1) (liftSet i a) (liftSet i b)) ↔
      Nonempty (Derivation Γ Δ i a b) :=
  ⟨fun ⟨d⟩ => ⟨d.liftReflect⟩,fun ⟨d⟩ => ⟨d.liftMono⟩⟩

end Derivation
end ProofSTT.Foundation.Hierarchy
