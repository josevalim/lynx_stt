import ProofSTT.Foundation.Hierarchy.Rank.Verification
import ProofSTT.Foundation.Hierarchy.Truth.Numbers
import ProofSTT.Foundation.Hierarchy.Kernel

/-!
Applications of the rank bound. These distinguish a concrete closure
verifier from the metatheoretic Lean checker. The latter result has an
explicit representability hypothesis on accepted proofs.
-/
namespace ProofSTT.Foundation.Hierarchy.Rank.Verification
open Term Ty

theorem base_scoping {a : T} {n : Nat} (h : (base a).valid (List.replicate n 0) 0) :
    a.scopedAt n := by
  induction a generalizing n <;>
    simp only [base,valid,T.scopedAt,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  case var i =>
    apply Classical.byContradiction; intro k
    rw [List.getElem?_eq_none (by simp; omega)] at h
    contradiction
  case all b u => exact u h
  case iUnion a b u v => exact ⟨u h.1,v h.2⟩
  case arr a b u v => exact ⟨u h.1.2,v h.2⟩
  all_goals first | rfl | (rename_i l r; exact ⟨l h.1,r h.2⟩) | (rename_i u; exact u h)

theorem base_only {a} (h : ClosedAt 0 a) : ∃ t : T, a = base t ∧ t.scopedAt 0 := by
  obtain ⟨t,rfl⟩ := Truth.Numbers.ground_only h.1 h.2
  exact ⟨t,rfl,base_scoping h.1⟩

theorem base_truth (a b : T) : TrueAt (base a) (base b) ↔ ∀ ρ, a.den ρ ⊑ b.den ρ := by
  simp only [TrueAt,base_eval]
  exact ⟨fun h ρ => h (fun n => slot (i := 0) (ρ n)),fun h ρ => h (ground ρ)⟩

/-- This uses rank-labelled codes of the original expressions. -/
def Checks (f : Val) (a b : T) := AcceptsBy f (base a) (base b)

theorem no_complete_base (f : Val)
    (s : ∀ a b : T, a.scopedAt 0 → b.scopedAt 0 → Checks f a b → ∀ ρ, a.den ρ ⊑ b.den ρ) :
    ∃ a b : T, a.scopedAt 0 ∧ b.scopedAt 0 ∧ (∀ ρ, a.den ρ ⊑ b.den ρ) ∧ ¬Checks f a b := by
  have sound : ∀ a b, ClosedAt 0 a → ClosedAt 0 b → AcceptsBy f a b → TrueAt a b := by
    intro a b l k
    obtain ⟨x,rfl,h⟩ := base_only l
    obtain ⟨y,rfl,d⟩ := base_only k
    exact fun m => (base_truth ..).mpr (s x y h d m)
  obtain ⟨a,b,l,k,h,d⟩ := no_complete_program f sound
  obtain ⟨x,rfl,e⟩ := base_only l
  obtain ⟨y,rfl,g⟩ := base_only k
  exact ⟨x,y,e,g,(base_truth ..).mp h,d⟩

def Proved (a b : Term) := ∃ rs, Certificate.check ⟨0,a,b,rs⟩

/-- The witness representation needs to cover only closed inputs
through n. A stream itself may mention auxiliary types of any rank. -/
def Represents (n : Nat) (r : Term) :=
  ∀ a b, ClosedAt n a → ClosedAt n b → (Accepts r a b ↔ Proved a b)

theorem unproved {n : Nat} {r : Term} (h : ClosedAt n r) (e : Represents n r) :
    TrueAt (name (missing r)) (missing r) ∧
      ∀ rs, Certificate.check ⟨0,name (missing r),missing r,rs⟩ = false := by
  have s : Sound n r := by
    intro a b l k v
    obtain ⟨rs,u⟩ := (e _ _ l k).mp v
    exact Certificate.sound u
  obtain ⟨v,u⟩ := incomplete h s
  exact ⟨v,fun rs => Bool.eq_false_iff.mpr fun k =>
    u ((e (name (missing r)) _ ⟨rfl,rfl⟩ (closed_missing h)).mpr ⟨rs,k⟩)⟩

end ProofSTT.Foundation.Hierarchy.Rank.Verification
