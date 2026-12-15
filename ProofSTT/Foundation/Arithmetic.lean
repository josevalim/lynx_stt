import ProofSTT.Foundation.Upper
import ProofSTT.Algebra.Pure
import ProofSTT.Foundation.Transfer

/-!
The converse direction uses only ⊥, [], variables, the Boolean algebra,
pairs and the two binders. Even the valuation of an arrow can be replaced
by an arbitrary operation without affecting this lower bound.
-/
namespace ProofSTT.Foundation
open Ty

def T.minimal : T → Bool
  | .bot | .lit .nil | .var _ => true
  | .join a b | .meet a b | .prod a b | .iUnion a b => minimal a && minimal b
  | .neg a | .all a => minimal a
  | _ => false

namespace Upper
open Algebra.Arithmetic Algebra.Upper

def test (a _ : T) := T.whenTrue (T.inc a .bot) T.top
abbrev erase := Legacy.translate test

theorem erase_scope {a : Algebra.T} {n} (s : a.scopedAt n) : (erase a).scopedAt n := by
  apply Legacy.translate_scope _ s
  intro a b n h _
  simp [test,T.whenTrue,T.inc,T.notP,T.squash,T.diff,T.top,T.up,T.rename,T.truth,T.nil,
    T.scopedAt,h]

theorem minimal {a : Algebra.T} (h : a.bare) : (erase a).minimal := by
  induction a with
  | arr a b i j =>
    cases b <;> try contradiction
    simp [erase,Legacy.translate,test,T.whenTrue,T.inc,T.notP,T.squash,T.diff,T.up,T.rename,
      T.minimal,T.top,T.truth,T.nil]
    exact i h
  | neg a i | all a i => exact i h
  | join a b i j | meet a b i j | prod a b i j =>
    simp only [Algebra.T.bare,Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨i h.1,j h.2⟩
  | _ => first | rfl | contradiction

theorem erase_independent (op : Arrow) (ρ : Model) {a : Algebra.T} (h : a.independent) :
    T.eval op ρ (erase a) = a.den ρ := by
  unfold erase
  induction a generalizing ρ with
  | bot | nil | var | atom | lam => rfl
  | join a b i j | meet a b i j | prod a b i j =>
    simp only [Algebra.T.independent,Bool.and_eq_true] at h
    rw [Legacy.translate,T.eval,i _ h.1,j _ h.2]
    first | rfl | exact Legacy.pair_eq _ _
  | neg a i => exact congrArg Ty.neg (i ρ h)
  | all b i =>
    funext v
    exact propext (forall_congr' fun A => by rw [i _ h,Legacy.push_eq])
  | arr a b i _ =>
    cases b <;> try contradiction
    funext v; apply propext
    rw [Legacy.translate,test,T.eval_when]
    simp only [T.eval_inc,T.eval_top,T.eval_bot,any,and_true,exists_eq_left,i _ h]
    constructor
    · exact fun sub f m => (sub f m).elim
    · intro u x m
      obtain ⟨_,_,e⟩ := u x m
      exact e

theorem erase_den (op : Arrow) (ρ : Model) {a : Algebra.T} (h : a.bare) :
    T.eval op ρ (erase a) = a.den ρ := by
  apply erase_independent
  induction a with
  | join _ _ l r | meet _ _ l r | prod _ _ l r =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨l hl,r hr⟩
  | neg _ u | all _ u => exact u h
  | arr _ b u _ => cases b <;> first | contradiction | exact u h
  | _ => rfl

def formula (p : Formula) : T := .meet .truth (erase (Algebra.Arithmetic.translate p))

theorem fragment (p : Formula) :
    (formula p).minimal ∧ (formula p).scopedAt 0 ∧ (formula p).Proposition := by
  refine ⟨Bool.and_eq_true_iff.mpr ⟨rfl,minimal (Algebra.Arithmetic.bare _)⟩,
    Bool.and_eq_true_iff.mpr ⟨rfl,erase_scope (Algebra.Arithmetic.closed p)⟩,
    fun _ _ _ h => h.1⟩

theorem formula_iff (p : Formula) (op : Arrow) (ρ : Model) :
    T.holds op ρ (formula p) ↔ TrueInNat p := by
  rw [T.holds,formula,T.eval_meet,erase_den op ρ (Algebra.Arithmetic.bare _)]
  exact (and_iff_right rfl).trans (p.correct _ (fun _ => rfl) (fun _ _ => Iff.rfl))

theorem lower (p : Formula) : TrueInNat p ↔ Valid T.truth (formula p) := by
  constructor
  · intro h ρ
    exact (T.one_sub ..).mpr ((formula_iff ..).mpr h)
  · intro h; exact (formula_iff ..).mp (h (fun _ => empty) _ rfl)

theorem round_trip (p : Formula) :
    TrueInNat (sentence T.truth (formula p)) ↔ TrueInNat p :=
  (sentence_iff ..).trans (lower _).symm

/-- Elimination is for closed *questions of validity*, not for the
pointwise denotation of every type or the certificates of every theorem. -/
theorem eliminate (a b : T) :
    let goal := formula (sentence a b)
    goal.minimal ∧ goal.scopedAt 0 ∧ goal.Proposition ∧ (Valid a b ↔ Valid T.truth goal) :=
  ⟨(fragment _).1,(fragment _).2.1,(fragment _).2.2,(sentence_iff ..).symm.trans (lower _)⟩

theorem to_old (a b : T) :
    let goal := Algebra.Arithmetic.translate (sentence a b)
    goal.scopedAt 0 ∧ (Valid a b ↔ ValidInclusion Algebra.T.top goal) :=
  ⟨Algebra.Arithmetic.closed _,(sentence_iff ..).symm.trans (Algebra.Upper.lower _).2.2⟩

/-- A proof-theoretic result, separate from the semantic reductions.
Every derivation in the existing explicit arithmetic calculus still
has a replayable certificate, including open sequents. -/
theorem proofs {Γ : List Formula} {p : Formula} (d : Proof Γ p) :
    (Bundle.transfer d.close.certificate).check := (Bundle.transfer_iff _).mpr d.close_accepted

end Upper
end ProofSTT.Foundation
