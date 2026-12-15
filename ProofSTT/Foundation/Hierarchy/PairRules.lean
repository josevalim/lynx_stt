import ProofSTT.Foundation.Hierarchy.Projections

/-! Replay for the derived pair laws. A proof cannot project a dependent
witness from an arbitrary member of the ambient product. It must prove
that the package is a singleton of the specified sum. -/
namespace ProofSTT.Foundation.Hierarchy
open Term Ty Mixed

inductive PairRule where
  | intro (domain family x y : Term)
  | elim (domain family p : Term)
  | beta (x y : Term)
  | eta (domain family p : Term)
  deriving Repr

namespace PairRule

def expand {i j k} (u : Promotion i k) (v : Promotion j k) (r : PairRule) (g : Goal) :
    Option (List Goal) :=
  let ⟨Γ,Δ,l,a,b⟩ := g
  if l = 0 ∧ a = truth then
    match r with
    | .intro d t x y =>
      if t.valid (i::Γ) j ∧ b = typed k (pack u v x y) (sum u v d t) then
        some [⟨Γ,Δ,0,truth,typed i x d⟩,⟨Γ,Δ,0,truth,typed j y (t.inst x)⟩]
      else none
    | .elim d t p =>
      if t.valid (i::Γ) j ∧ b = .meet (typed i (first u p) d)
          (typed j (second v p) (t.inst (first u p))) then
        some [⟨Γ,Δ,0,truth,typed k p (sum u v d t)⟩]
      else none
    | .beta x y =>
      if b = .meet (eqv i (first u (pack u v x y)) x) (eqv j (second v (pack u v x y)) y)
      then some [⟨Γ,Δ,0,truth,single i x⟩,⟨Γ,Δ,0,truth,single j y⟩] else none
    | .eta d t p =>
      if b = eqv k (pack u v (first u p) (second v p)) p then
        some [⟨Γ,Δ,0,truth,typed k p (sum u v d t)⟩]
      else none
  else none

theorem sound_expand {i j k : Nat} (u : Promotion i k) (v : Promotion j k)
    (r : PairRule) (g : Goal) (h : Solved (r.expand u v g)) : g.Valid := by
  obtain ⟨Γ,Δ,l,a,b⟩ := g
  intro ρ e
  change Satisfies ρ Δ at e
  change eval ρ l a ⊑ eval ρ l b
  simp only [expand] at h
  split at h <;> try contradiction
  obtain ⟨rfl,rfl⟩ := ‹l = 0 ∧ a = truth›
  rw [eval_truth,one_le]
  change holds ρ b
  cases r <;> simp only at h <;> split at h <;> try contradiction
  case intro.isTrue d t x y cond =>
    obtain ⟨valid,rfl⟩ := cond
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    exact pair_intro u v ρ valid (Goal.fact p e) (Goal.fact q e)
  case elim.isTrue d t p cond =>
    obtain ⟨valid,rfl⟩ := cond
    exact pair_elim u v ρ valid (Goal.fact ((solved_one ..).mp h) e)
  case beta.isTrue x y cond =>
    subst b
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    obtain ⟨_,l⟩ := (holds_single ..).mp (Goal.fact p e)
    obtain ⟨_,r⟩ := (holds_single ..).mp (Goal.fact q e)
    rw [holds_meet,holds_eqv,holds_eqv]
    exact pair_beta u v ρ l r
  case eta.isTrue d t p cond =>
    subst b
    exact (holds_eqv ..).mpr (pair_eta u v ρ (Goal.fact ((solved_one ..).mp h) e))

def step (i j : Nat) (r : PairRule) (g : Goal) : Option (List Goal) :=
  if i-j + (j-i) ≤ g.rhs.height then r.expand (Promotion.left i j) (Promotion.right i j) g
  else none

theorem sound (i j : Nat) (r : PairRule) (g : Goal) (h : Solved (r.step i j g)) : g.Valid := by
  unfold step at h
  split at h
  · exact sound_expand _ _ _ _ h
  · contradiction

end PairRule
end ProofSTT.Foundation.Hierarchy
