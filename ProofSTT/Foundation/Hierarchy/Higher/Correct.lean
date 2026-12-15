import ProofSTT.Foundation.Hierarchy.Higher.Language
import ProofSTT.Foundation.Hierarchy.Kernel

/-!
Preservation and reflection of standard semantics for the finite-type
source language, including open terms and higher-order arguments.
-/
namespace ProofSTT.Foundation.Hierarchy.Higher
open Term Ty

variable {Γ : List Kind} {a : Kind} {ν : Values Γ} {ρ : Assignment}

def Matches {Γ} (ν : Values Γ) (ρ : Assignment) :=
  ∀ {s : Kind} (x : Index Γ s), ρ x.pos s.level = one (s.coding.encode (ν x))

theorem Matches.empty (ρ : Assignment) : Matches emptyEnv ρ := by
  intro _ x; cases x

theorem Matches.extend (h : Matches ν ρ) (x : a.meaning) :
    Matches (extendEnv ν x) (add (one (a.coding.encode x)) ρ) := by
  intro s i
  cases i with
  | here => exact add_here ..
  | next i => exact h i

theorem Form.correct (t : Form Γ a) (h : Matches ν ρ) :
    eval ρ a.level t.compile = one (a.coding.encode (t.value ν)) := by
  induction t generalizing ρ with
  | var x => exact h x
  | num n => rfl
  | succ x k => exact numeral_succ _ (k h)
  | plus x y l r => exact addition _ (l h) (r h)
  | times x y l r => exact multiplication _ (l h) (r h)
  | absurd =>
    change one (Val.atom "false") = one (bit False)
    simp [bit]
  | implies p q l r =>
    apply decide_iff _ (p := p.value ν → q.value ν)
    rw [holds_imp,read_iff _ (l h),read_iff _ (r h)]
  | equal x y l r =>
    rename_i _ s
    exact decide_iff _ (s.coding.equality _ (l h) (r h))
  | every s p k =>
    apply decide_iff _ (p := ∀ x : s.meaning, p.value (extendEnv ν x))
    rw [s.coding.quantify]
    exact forall_congr' fun x => read_iff _ (k (h.extend x))
  | lam s body k =>
    rename_i _ t
    exact s.coding.abstraction t.coding (Promotion.left _ _) (Promotion.right _ _) _
      (F := fun x => body.value (extendEnv ν x)) (fun x => k (h.extend x))
  | app f x l r =>
    rename_i _ s t
    exact s.coding.application t.coding (Promotion.left _ _) (Promotion.right _ _) _ (l h) (r h)

theorem Form.typed (t : Form Γ a) (h : Matches ν ρ) :
    holds ρ (Term.typed a.level t.compile a.carrier) :=
  a.coding.typed ρ _ (t.correct h)

/-- Erase the outer encoding of truth as data when compiling a
statement. A truth value passed to or returned by a function still
uses the two-point representation. -/
private def Form.asStatement {Γ a} : Form Γ a → Term
  | .absurd => .bot
  | .implies p q => imp p.asStatement q.asStatement
  | .equal (a := b) s t => eqv b.level s.compile t.compile
  | .every b p => Term.every b.level b.carrier p.asStatement
  | p => read p.compile

def Form.statement (p : Form Γ .prop) := p.asStatement

private theorem Form.valid_as (p : Form Γ a) (e : a = .prop) :
    p.asStatement.valid (scope Γ) 0 := by
  induction p with
  | num | succ | plus | times | lam => contradiction
  | absurd => rfl
  | implies p q l r =>
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,l rfl⟩,r rfl⟩
  | equal x y => exact valid_eqv x.sorted y.sorted
  | every a p ih => exact valid_every (a.sorted _) (ih rfl)
  | app f x => cases e; exact valid_read (Form.app f x).sorted
  | var x => cases e; exact valid_read (Form.var x).sorted

theorem Form.valid_statement (p : Form Γ .prop) :
    p.statement.valid (scope Γ) 0 := p.valid_as rfl

theorem Form.truth {Γ} {ν : Values Γ} {ρ} (p : Form Γ .prop) (h : Matches ν ρ) :
    holds ρ p.statement ↔ p.value ν := by
  cases p with
  | absurd => exact Iff.rfl
  | implies p q => exact (holds_imp ..).trans (imp_congr (p.truth h) (q.truth h))
  | equal x y =>
    rename_i s
    exact s.coding.equality _ (x.correct h) (y.correct h)
  | every a p =>
    rw [statement,asStatement,value,a.coding.quantify]
    exact forall_congr' fun x => p.truth (h.extend x)
  | app f x => exact read_iff _ ((Form.app f x).correct h)
  | var x => exact read_iff _ ((Form.var x).correct h)

theorem Form.statement_agrees (p : Form Γ .prop) (h : Matches ν ρ) :
    holds ρ p.statement ↔ holds ρ (read p.compile) :=
  (p.truth h).trans (read_iff _ (p.correct h)).symm

/-- The theorem relating provability to truth goes in the sound direction.
The displayed equivalence concerns semantic validity, without proof search. -/
theorem Form.inclusion (p : Form [] .prop) :
    (∀ ρ, eval ρ 0 Term.truth ⊑ eval ρ 0 p.statement) ↔ p.value emptyEnv := by
  constructor
  · intro h; exact (p.truth (Matches.empty zero)).mp (h zero .nil rfl)
  · intro h ρ; exact (one_le ..).mpr ((p.truth (Matches.empty ρ)).mpr h)

def Form.goal (p : Form [] .prop) (steps : List Rule) : Certificate :=
  ⟨0,Term.truth,p.statement,steps⟩

theorem Form.checked (p : Form [] .prop) {steps : List Rule} (ok : (p.goal steps).check) :
    p.value emptyEnv := p.inclusion.mp (Certificate.sound ok)

end ProofSTT.Foundation.Hierarchy.Higher
