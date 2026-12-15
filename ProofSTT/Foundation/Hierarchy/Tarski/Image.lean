import ProofSTT.Foundation.Hierarchy.Tarski.Conversion

/-!
Dependent elimination for a union of singleton types. A proof about
an arbitrary output may use a fresh input and equality with the
corresponding result. Equality is a pair of explicit inclusions.
-/
namespace ProofSTT.Foundation.Hierarchy.Derivation
open Term

variable {Γ : Scope} {Δ : Context} {i j : Nat} {a b x p : Term}

/-- A known singleton in a selected type gives evidence of the guard. -/
def fromSelection (s : Proof Γ Δ (single i x)) (d : Derivation Γ Δ i x (select p a)) :
    Proof Γ Δ p := by
  have v : (Term.meet truth p).valid Γ 0 := (Bool.and_eq_true_iff.mp d.dst).1
  have t : p.valid Γ 0 := (Bool.and_eq_true_iff.mp v).2
  have n : (notP p).valid Γ 0 := valid_diff (a := truth) rfl t
  let q := typing s d
  let w := (d.ctx.cons q.src q.dst).cons (a := truth) rfl n
  apply cut q; apply byContra
  have known : Proof Γ _ (typed i x (select p a)) := hyp w 1
  let m := known.projectR.read
  let u := known.projectL
  let e := w.extend v
  have h : Proof (0::Γ) _ (notP p.up) := hyp e 2
  have k := (selected e).contradiction h.projectR
  have no : Derivation Γ _ i (select p a) .bot :=
    unionL (empty (literal e .nil) k (valid_up (of_valid_up
      (a := a) (Bool.and_eq_true_iff.mp d.dst).2) 0) rfl)
  exact empty u (m.trans no) rfl rfl

/-- Under this context, x is the singleton represented by the result
b of the family at the newly introduced element of a. -/
def Case (Δ : Context) (i j : Nat) (a b x : Term) : Context :=
  ⟨j,b,x.up⟩ :: ⟨0,truth,single j b⟩ ::
    extend (⟨0,truth,single j x⟩ :: Δ) i a

def withPoint (Δ : Context) (i j : Nat) (a x : Term) :=
  extend (⟨0,truth,single j x⟩ :: Δ) i a

theorem caseScoped (w : Scoped Γ Δ) (s : a.valid Γ i) (t : b.valid (i::Γ) j) (h : x.valid Γ j) :
    Scoped (i::Γ) (Case Δ i j a b x) :=
  (((w.cons (a := truth) rfl (valid_single h)).extend s).cons (a := truth) rfl
    (valid_single t)).cons t (valid_up h _)

def caseInput (w : Scoped (i::Γ) (Case Δ i j a b x)) :
    Proof (i::Γ) (Case Δ i j a b x) (typed i (.var 0) a.up) :=
  typing (hyp w 2) (hyp w 3)

def caseEq (w : Scoped (i::Γ) (Case Δ i j a b x)) :
    Proof (i::Γ) (Case Δ i j a b x) (eqv j x.up b) :=
  let t : Proof _ _ (single j x.up) := hyp w 4 (by rw [← up_single]; rfl)
  reflectEq (unique t (hyp w 1) (hyp w 0)) (hyp w 0)

def imageElim (m : Proof Γ Δ (typed j x (.iUnion i a b)))
    (s : Proof (i::Γ) (withPoint Δ i j a x) (single j b))
    (h : Proof (i::Γ) (Case Δ i j a b x) p.up) : Proof Γ Δ p := by
  let t := m.projectL
  let d := m.projectR.read
  have y := valid_up m.point i
  let u := (top h.ctx (valid_of_single s.dst)).trans (selectR h (i := j) (a := Term.top) rfl)
  have e := pointCase s y u
  change Derivation (i::Γ) _ j b (.join (.neg x.up) (select p.up Term.top.up)) at e
  rw [← up_select] at e
  have k : Derivation Γ (⟨0,truth,single j x⟩ :: Δ) j (.iUnion i a b)
      (.join (.neg x) (select p Term.top)) := unionL e
  exact fromSelection t (eliminateLeft (d.trans (cut t k)))

end ProofSTT.Foundation.Hierarchy.Derivation
