import ProofSTT.Algebra.Comprehension

/-! Classical natural deduction with a single kind of atomic formula,
inclusion of two finite type expressions. The source has its own statements,
bindings and inference trees. Compilation erases every logical constructor.
-/
namespace ProofSTT.Algebra.Logic
open T Ty

inductive Claim where
  | falsum
  | sub (a b : T)
  | neg (p : Claim)
  | and (p q : Claim)
  | or (p q : Claim)
  | imp (p q : Claim)
  | all (p : Claim)
  | ex (p : Claim)
  deriving Repr, DecidableEq

namespace Claim

def holds (ρ : Model) : Claim → Prop
  | .falsum => False
  | .sub a b => a.den ρ ⊑ b.den ρ
  | .neg p => ¬ p.holds ρ
  | .and p q => p.holds ρ ∧ q.holds ρ
  | .or p q => p.holds ρ ∨ q.holds ρ
  | .imp p q => p.holds ρ → q.holds ρ
  | .all p => ∀ A : SetV, p.holds (push A ρ)
  | .ex p => ∃ A : SetV, p.holds (push A ρ)

def type : Claim → T
  | .falsum => .bot
  | .sub a b => inc a b
  | .neg p => .neg p.type
  | .and p q => .meet p.type q.type
  | .or p q => .join p.type q.type
  | .imp p q => T.imp p.type q.type
  | .all p => .all p.type
  | .ex p => T.ex p.type

theorem correct (p : Claim) (ρ : Model) (v : Val) : p.type.den ρ v ↔ p.holds ρ := by
  induction p generalizing ρ <;> simp only [type,holds,den_bot,empty,den_inc,den_neg,
    den_meet,den_join,den_imp,den_all,den_ex, *]

theorem uniform (p : Claim) : p.type.uniform := by
  induction p <;> simp [type,T.uniform,T.inc,T.imp,T.ex, *]

def rename (r : Nat → Nat) : Claim → Claim
  | .falsum => .falsum
  | .sub a b => .sub (a.rename r) (b.rename r)
  | .neg p => .neg (p.rename r)
  | .and p q => .and (p.rename r) (q.rename r)
  | .or p q => .or (p.rename r) (q.rename r)
  | .imp p q => .imp (p.rename r) (q.rename r)
  | .all p => .all (p.rename (liftRen r))
  | .ex p => .ex (p.rename (liftRen r))

def bind (s : Nat → T) : Claim → Claim
  | .falsum => .falsum
  | .sub a b => .sub (a.bind s) (b.bind s)
  | .neg p => .neg (p.bind s)
  | .and p q => .and (p.bind s) (q.bind s)
  | .or p q => .or (p.bind s) (q.bind s)
  | .imp p q => .imp (p.bind s) (q.bind s)
  | .all p => .all (p.bind (liftSub s))
  | .ex p => .ex (p.bind (liftSub s))

def up (p : Claim) := p.rename Nat.succ
def inst (p : Claim) (t : T) := p.bind (push t T.var)

theorem type_rename (p : Claim) (r : Nat → Nat) : (p.rename r).type = p.type.rename r := by
  induction p generalizing r <;> simp [rename,type,T.rename,T.inc,T.imp,T.ex, *]

theorem type_bind (p : Claim) (s : Nat → T) : (p.bind s).type = p.type.bind s := by
  induction p generalizing s <;> simp [bind,type,T.bind,T.inc,T.imp,T.ex, *]

@[simp] theorem type_up (p : Claim) : p.up.type = p.type.up := type_rename p _
@[simp] theorem type_inst (p : Claim) (x : T) : (p.inst x).type = p.type.inst x := type_bind p _

def equal (x y : T) := and (sub x y) (sub y x)
def sing (x : T) := and (neg (sub x .bot)) (all (or (sub x.up (.var 0)) (sub x.up (.neg (.var 0)))))
def bound (a : T) := and (sing (.var 0)) (sub (.var 0) a.up)
def every (a : T) (p : Claim) := all (imp (bound a) p)
def someVal (a : T) (p : Claim) := ex (and (bound a) p)
def comprehend (p : Claim) :=
  ex (every top (equal (inc (.var 0) (.var 1)) p.type.under))

theorem equal_iff (ρ : Model) (a b : T) : (equal a b).holds ρ ↔ a.den ρ = b.den ρ :=
  (correct _ _ .nil).symm.trans (den_eqv ..)

theorem every_iff (ρ : Model) (a : T) (p : Claim) :
    (every a p).holds ρ ↔ ∀ x, a.den ρ x → p.holds (push (one x) ρ) := by
  rw [← correct _ ρ .nil]
  change (T.every a p.type).den ρ .nil ↔ _
  simp only [den_every,correct]

theorem someVal_iff (ρ : Model) (a : T) (p : Claim) :
    (someVal a p).holds ρ ↔ ∃ x, a.den ρ x ∧ p.holds (push (one x) ρ) := by
  rw [← correct _ ρ .nil]
  change (T.someVal a p.type).den ρ .nil ↔ _
  simp only [den_someVal,correct]

theorem comprehend_iff (ρ : Model) (p : Claim) :
    (comprehend p).holds ρ ↔ ∃ A : SetV, ∀ x, A x ↔ p.holds (push (one x) ρ) := by
  rw [← correct _ ρ .nil]
  change (Comprehension.schema p.type).den ρ .nil ↔ _
  simp only [Comprehension.meaning p.uniform,correct]

end Claim

def context (Γ : List Claim) : Context := Γ.map fun p => (T.top,p.type)

theorem context_up (Γ : List Claim) : context (Γ.map Claim.up) = liftCtx (context Γ) := by
  induction Γ with
  | nil => rfl
  | cons p Γ h =>
    simp only [context,liftCtx,List.map_cons,Claim.type_up] at h ⊢
    rw [h]
    rfl

/-- De Bruijn hypotheses, with a second, independent index space for
bound types. Existential elimination shifts the conclusion to prevent
the fresh type escaping. -/
inductive Proof : List Claim → Claim → Type where
  | hyp (i : Nat) (found : Γ[i]? = some p) : Proof Γ p
  | absurd : Proof Γ .falsum → Proof Γ p
  | classical : Proof (.neg p :: Γ) .falsum → Proof Γ p
  | notI : Proof (p :: Γ) .falsum → Proof Γ (.neg p)
  | notE : Proof Γ p → Proof Γ (.neg p) → Proof Γ .falsum
  | andI : Proof Γ p → Proof Γ q → Proof Γ (.and p q)
  | andL : Proof Γ (.and p q) → Proof Γ p
  | andR : Proof Γ (.and p q) → Proof Γ q
  | orL : Proof Γ p → Proof Γ (.or p q)
  | orR : Proof Γ q → Proof Γ (.or p q)
  | orE : Proof Γ (.or p q) → Proof (p::Γ) r → Proof (q::Γ) r → Proof Γ r
  | impI : Proof (p::Γ) q → Proof Γ (.imp p q)
  | impE : Proof Γ (.imp p q) → Proof Γ p → Proof Γ q
  | allI : Proof (Γ.map Claim.up) p → Proof Γ (.all p)
  | allE (x : T) : Proof Γ (.all p) → Proof Γ (p.inst x)
  | exI (x : T) : Proof Γ (p.inst x) → Proof Γ (.ex p)
  | exE : Proof Γ (.ex p) → Proof (p::Γ.map Claim.up) q.up → Proof Γ q
  | refl (a : T) : Proof Γ (.sub a a)
  | trans : Proof Γ (.sub a b) → Proof Γ (.sub b c) → Proof Γ (.sub a c)
  | subst (p : Claim) : Proof Γ (.equal x y) → Proof Γ (p.inst x) → Proof Γ (p.inst y)
  | fold (b : T) (positive : b.positive) : Proof Γ (.sub (b.inst b.mu) b.mu)
  | induction (b I : T) : Proof Γ (.sub (b.inst I) I) → Proof Γ (.sub b.mu I)
  | comprehension (p : Claim) : Proof Γ p.comprehend

end ProofSTT.Algebra.Logic

namespace ProofSTT.Algebra.Logic.Proof
open T Ty

variable {Γ : List Claim} {p : Claim}

def compile {Γ : List Claim} {p : Claim} : Proof Γ p → D (context Γ) top p.type
  | .hyp i k => D.hyp i (by simp [context,List.getElem?_map,k])
  | .absurd u => u.compile.trans (D.absurd _)
  | .classical u => D.byContra p.uniform u.compile
  | @Proof.notI a _ u =>
    (D.introH a.uniform u.compile).trans (D.law (imp (.var 0) .bot) (.neg (.var 0)) [a.type])
  | .notE u v => u.compile.contradiction v.compile
  | .andI u v => u.compile.both v.compile
  | .andL u => u.compile.projectL
  | .andR u => u.compile.projectR
  | .orL u => u.compile.inl
  | .orR u => u.compile.inr
  | @Proof.orE _ a b _ u v w => D.orCases u.compile a.uniform b.uniform v.compile w.compile
  | @Proof.impI a _ _ u => D.introH a.uniform u.compile
  | .impE u v => D.mp u.compile v.compile
  | .allI u => D.allR (by rw [← context_up]; exact u.compile)
  | .allE x u => by rw [Claim.type_inst]; exact u.compile.specialize x
  | @Proof.exI _ a x u =>
    D.exR a.type x (by rw [← Claim.type_inst]; exact u.compile)
  | @Proof.exE _ a b u v => u.compile.trans (D.exL (D.assumeH a.uniform (by
      rw [← context_up,← Claim.type_up]
      exact v.compile)))
  | .refl a => (D.refl a).reflect
  | .trans u v => (u.compile.read.trans v.compile.read).reflect
  | @Proof.subst _ x y a u v => by
    rw [Claim.type_inst]
    have w := v.compile
    rw [Claim.type_inst] at w
    exact w.trans (D.replace a.type u.compile.projectL.read u.compile.projectR.read)
  | .fold b h => D.reflect (D.one (.fold b) (D.refl (Γ := context Γ) (b.inst b.mu)) (by simp [Rule.step,h]))
  | .induction b I u => (D.least b I u.compile.read).reflect
  | .comprehension a => Comprehension.proof a.uniform _

def certificate (u : Proof [] p) := u.compile.certificate

theorem accepted (u : Proof [] p) (h : p.type.scopedAt 0) : u.certificate.check = true :=
  u.compile.checked rfl h

/-- An open derivation is valid in every assignment satisfying the assumptions.
The proof passes through the soundness of the emitted instructions. -/
theorem sound (u : Proof Γ p) (ρ : Model) (h : ∀ a ∈ Γ, a.holds ρ) : p.holds ρ := by
  have v : ValidIn runtime ρ (context Γ) := by
    intro b hb
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp hb
    exact fun w _ => (a.correct ρ w).mpr (h a m)
  exact (p.correct ρ .nil).mp (u.compile.proves.valid ρ v .nil (fun k => k))

end ProofSTT.Algebra.Logic.Proof

namespace ProofSTT.Algebra.Logic.Examples

def middle (p : Claim) : Proof [] (.or p (.neg p)) :=
  .classical (.notE
    (.orR (.notI (.notE (.orL (.hyp 0 rfl)) (.hyp 1 rfl))))
    (.hyp 0 rfl))

/-- Push an existential through a universally quantified implication. -/
def pushExists : Claim :=
  let p := Claim.sub (.var 0) (.var 2)
  let q := Claim.sub (.var 0) (.var 1)
  .all (.all (.imp (.all (.imp p q)) (.imp (.ex p) (.ex q))))

def pushProof : Proof [] pushExists :=
  .allI (.allI (.impI (.impI (.exE (.hyp 0 rfl)
    (.exI (.var 0) (.impE
      (.allE (p := .imp (.sub (.var 0) (.var 3)) (.sub (.var 0) (.var 2)))
        (.var 0) (.hyp 2 rfl)) (.hyp 0 rfl)))))))

def contravariance : Claim :=
  let p := Claim.sub (.neg (.var 0)) (.neg (.var 1))
  .all (.all (.imp (.equal (.var 1) (.var 0)) p))

def replaceProof : Proof [] contravariance :=
  .allI (.allI (.impI
    (.subst (.sub (.neg (.var 0)) (.neg (.var 2))) (x := .var 1) (y := .var 0)
      (.hyp 0 rfl) (.refl (.neg (.var 1))))))

def exclude : Certificate := (middle (.sub .nil .bot)).certificate

theorem push_checked : pushProof.certificate.check = true := pushProof.accepted rfl
theorem replace_checked : replaceProof.certificate.check = true := replaceProof.accepted rfl
theorem exclude_checked : exclude.check = true := (middle _).accepted rfl

end ProofSTT.Algebra.Logic.Examples
