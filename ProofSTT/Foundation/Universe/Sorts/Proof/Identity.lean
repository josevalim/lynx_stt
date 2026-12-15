import ProofSTT.Foundation.Universe.Sorts.Proof.Products

/-! Proof terms of equality. The dependent J operation converts both
slots of the motive using only proof irrelevance and substitution. -/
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
open Sorts (sort hasSort productAt lambdaAt applyAt imax)
open Sorts (motiveAt)

def idIntro (u : Fact n Γ (single x)) : Fact n Γ (typed truth (identity x x)) :=
  let v : x.valid n := by simpa using u.dst
  let id := refl u.ctx v
  fromProof (squashIntro (u.term (id.both id)))

def idBound (u : x.valid n) (v : y.valid n) (h : Scoped n Γ) :
    Sequent n Γ (identity x y) truth :=
  squashBound h (Bool.and_eq_true_iff.mpr ⟨u,v⟩)

def idRead (u : Fact n Γ (single x)) (v : Fact n Γ (single y))
    (p : Fact n Γ (identity x y)) : Fact n Γ (eqv x y) := by
  let m := u.both v
  have l : x.valid n := by simpa using u.dst
  have r : y.valid n := by simpa using v.dst
  let h := m.ctx.cons m.src m.dst
  let w := fresh h (a := .meet x y) (Bool.and_eq_true_iff.mpr ⟨l,r⟩)
  apply p.trans
  apply cut m
  apply unionL
  have olds : Fact (n+1) _ (.meet (single x).up (single y).up) := hyp w.ctx 2
  rw [up_single,up_single] at olds
  let i := unique olds.fst w.fst w.sub.fst
  let j := unique olds.snd w.fst w.sub.snd
  exact equal (i.trans w.sub.snd) (j.trans w.sub.fst)

theorem shift_motive (v : b.valid (n+2)) (s : y.valid n) :
    (b.bind (Omega.Term.liftSub (Foundation.push y Term.var))).valid (n+1) := by
  apply Omega.Term.valid_bind v
  rintro (_|(_|i)) h
  · simp [valid,Omega.Term.liftSub,Foundation.push]
  · exact valid_up s
  · change decide (i + 1 < n + 1) = true
    exact decide_eq_true (by omega)

theorem motive_at (b x p : Term) :
    motiveAt b x p = (b.bind (Omega.Term.liftSub (Foundation.push x Term.var))).inst p := by
  rw [motiveAt,Omega.Term.inst_inst,Omega.Term.inst_up]

def J (s : b.valid (n+2)) (u : Fact n Γ (typed x a)) (v : Fact n Γ (typed y a))
    (e : Fact n Γ (typed p (identity x y))) (k : Fact n Γ (typed t (motiveAt b x truth))) :
    Fact n Γ (typed t (motiveAt b y p)) := by
  let c := idBound u.sub.src v.sub.src u.ctx
  let i := idRead u.fst v.fst (truthOf c e)
  let r := congruence _ (valid_inst s (x := truth.up) rfl) i
  have z : Fact n Γ (eqv (motiveAt b y truth) (motiveAt b y p)) := by
    rw [motive_at,motive_at]
    exact congruence _ (shift_motive s v.sub.src) (proofEq c e).symm
  exact k.weaken (r.fst.read.trans z.fst.read)

def proofCast (s : b.valid (n+1)) (h : Sequent n Γ p truth)
    (u : Fact n Γ (typed x p)) (v : Fact n Γ (typed y p))
    (k : Fact n Γ (typed t (b.inst x))) : Fact n Γ (typed t (b.inst y)) :=
  k.weaken (congruence _ s (irrelevant h u v)).fst.read

end Sequent
end ProofSTT.Foundation.Universe
