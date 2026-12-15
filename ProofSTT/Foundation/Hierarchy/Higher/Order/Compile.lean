import ProofSTT.Foundation.Hierarchy.Higher.Order.Functions

/-!
A second finite-type compiler. Its open terms denote sets. It uses
every set which is the code of a full mathematical object of the given
sort. No denotability or computability restriction on arguments occurs.
-/
namespace ProofSTT.Foundation.Hierarchy.Higher
open Term Ty

def codeScope (Γ : List Kind) : Scope := Γ.map Kind.cost

def MatchesSets {Γ} (ν : Values Γ) (ρ : Assignment) :=
  ∀ {s : Kind} (x : Index Γ s), ρ x.pos s.cost = s.image (ν x)

variable {Γ : List Kind} {a : Kind} {ν : Values Γ} {ρ : Assignment}

theorem MatchesSets.empty (ρ : Assignment) : MatchesSets emptyEnv ρ := by
  intro _ x; cases x

theorem MatchesSets.extend (h : MatchesSets ν ρ) (x : a.meaning) :
    MatchesSets (extendEnv ν x) (add (a.image x) ρ) := by
  intro s i
  cases i with
  | here => exact add_here ..
  | next i => exact h i

namespace Form

def compact {Γ a} : Form Γ a → Term
  | .var x => .var x.pos
  | .num n => .lit (Algebra.T.encode n)
  | .succ x => .prod Term.truth x.compact
  | .plus x y => applyPrim .add x.compact y.compact
  | .times x y => applyPrim .mul x.compact y.compact
  | .absurd => .lit (.atom "false")
  | .implies p q => decideP (imp (read p.compact) (read q.compact))
  | .equal (a := b) s t => decideP (eqv b.cost s.compact t.compact)
  | .every b p => decideP (b.allAt (b.accepts (.var 0)) (read p.compact))
  | .lam b (b := c) t => b.abstractAt c (b.accepts (.var 0)) t.compact
  | .app (a := b) (b := c) f x => b.invoke c f.compact x.compact

theorem compact_correct (t : Form Γ a) (h : MatchesSets ν ρ) :
    eval ρ a.cost t.compact = a.image (t.value ν) := by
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
    apply decide_iff _ (p := x.value ν = y.value ν)
    rw [holds_eqv,l h,r h]
    exact ⟨s.image_inj,congrArg s.image⟩
  | every s p k =>
    apply decide_iff _ (p := ∀ x : s.meaning, p.value (extendEnv ν x))
    rw [Kind.allAt_eval _ (s.gate _)]
    exact forall_congr' fun x => read_iff _ (k (h.extend x))
  | lam s body k =>
    rename_i _ t
    exact Kind.abstract_eval (a := s) (b := t) _ (s.gate _)
      (fun x => body.value (extendEnv ν x)) (fun x => k (h.extend x))
  | app f x l r => exact Kind.invoke_eval _ (l h) (r h)

theorem compact_type (t : Form Γ a) (h : MatchesSets ν ρ) :
    holds ρ (a.accepts t.compact) :=
  (a.accepts_iff ..).mpr ⟨_,t.compact_correct h⟩

def claim (p : Form Γ .prop) := read p.compact

theorem claim_iff (p : Form Γ .prop) (h : MatchesSets ν ρ) :
    holds ρ p.claim ↔ p.value ν := read_iff _ (p.compact_correct h)

theorem compact_inclusion (p : Form [] .prop) :
    (∀ ρ, eval ρ 0 Term.truth ⊑ eval ρ 0 p.claim) ↔ p.value emptyEnv := by
  simp only [eval_truth,one_le]
  exact ⟨fun h => (p.claim_iff (MatchesSets.empty zero)).mp (h zero),
    fun h ρ => (p.claim_iff (MatchesSets.empty ρ)).mpr h⟩

end Form
end ProofSTT.Foundation.Hierarchy.Higher
