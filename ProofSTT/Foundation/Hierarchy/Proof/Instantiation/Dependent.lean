import ProofSTT.Foundation.Hierarchy.Proof.Instantiation.Base

/-! Transform dependent graph and pair instructions, preserving rank
guards. Replacing a variable by a term can only increase height. -/
namespace ProofSTT.Foundation.Hierarchy
open Term Mixed

theorem Term.height_pos (t : Term) : 1 ≤ t.height := by cases t <;> simp [height]

theorem Term.height_bind (σ : Nat → Term) (t : Term) : t.height ≤ (t.bind σ).height := by
  have mono {a b c d : Nat} (l : a ≤ c) (r : b ≤ d) : max a b ≤ max c d := by omega
  induction t generalizing σ with
  | var n => exact height_pos (σ n)
  | bot | lit => exact Nat.le_refl _
  | neg a h | box a h | all _ a h => exact Nat.succ_le_succ (h _)
  | join a b l r | meet a b l r | prod a b l r | arr a b l r | iUnion _ a b l r =>
    exact Nat.succ_le_succ (mono (l _) (r _))

namespace Instantiation.Change
variable (m : Change)

def map : MapRule → MapRule
  | .intro d p t => .intro (d.bind m.σ) (p.bind (liftSub m.σ)) (t.bind (liftSub m.σ))
  | .apply d p f x => .apply (d.bind m.σ) (p.bind (liftSub m.σ)) (f.bind m.σ) (x.bind m.σ)
  | .beta d t x => .beta (d.bind m.σ) (t.bind (liftSub m.σ)) (x.bind m.σ)
  | .eta d p f => .eta (d.bind m.σ) (p.bind (liftSub m.σ)) (f.bind m.σ)

def mapKids : MapRule → List Change
  | .intro .. => [m.extend,m.extend]
  | .apply .. => [m,m]
  | .beta .. | .eta .. => [m]

theorem map_ok (i j : Nat) (r : MapRule) :
    Preserves m (r.step i j) ((m.map r).step i j) (m.mapKids r) := by
  intro Γ Δ Θ Ξ k a b gs f h
  simp only [MapRule.step] at h ⊢
  split at h <;> try contradiction
  rename_i size
  rw [ite_eq_left (Nat.le_trans size (height_bind m.σ b))]
  let u := Promotion.left i j
  let v := Promotion.right i j
  cases r <;> simp only [MapRule.expand] at h <;> split at h <;> try contradiction
  case intro.isTrue d p t cond =>
    obtain ⟨rfl,rfl,rfl⟩ := cond
    cases h
    let l := f.extend i d
    refine ⟨_,?_,l.push 0 truth (single j t) (l.one j t p)⟩
    simp [map,MapRule.expand,bind_lam,bind_pi,extend,lift,cons,bind_single,truth,Term.bind]
  case apply.isTrue d p g x cond =>
    obtain ⟨rfl,rfl,s,rfl⟩ := cond
    cases h
    refine ⟨_,?_,f.push 0 truth (typed (max i j + 1) g (pi u v d p))
      (f.one 0 truth (typed i x d))⟩
    simp [map,MapRule.expand,bind_pi,bind_typed,bind_app,bind_inst,truth,Term.bind,f.family s,u,v]
  case beta.isTrue d t x cond =>
    obtain ⟨rfl,rfl,s,rfl⟩ := cond
    cases h
    refine ⟨_,?_,f.one 0 truth (typed i x d)⟩
    simp [map,MapRule.expand,bind_lam,bind_typed,bind_eqv,bind_app,bind_inst,truth,Term.bind,
      f.family s]
  case eta.isTrue d p g cond =>
    obtain ⟨rfl,rfl,rfl⟩ := cond
    cases h
    refine ⟨_,?_,f.one 0 truth (typed (max i j + 1) g (pi u v d p))⟩
    simp [map,MapRule.expand,bind_lam,bind_typed,bind_eqv,bind_app,bind_up,bind_pi,truth,Term.bind,u,v]
    rfl

def pair : PairRule → PairRule
  | .intro d t x y => .intro (d.bind m.σ) (t.bind (liftSub m.σ)) (x.bind m.σ) (y.bind m.σ)
  | .elim d t p => .elim (d.bind m.σ) (t.bind (liftSub m.σ)) (p.bind m.σ)
  | .beta x y => .beta (x.bind m.σ) (y.bind m.σ)
  | .eta d t p => .eta (d.bind m.σ) (t.bind (liftSub m.σ)) (p.bind m.σ)

def pairKids : PairRule → List Change
  | .intro .. | .beta .. => [m,m]
  | .elim .. | .eta .. => [m]

theorem pair_ok (i j : Nat) (r : PairRule) :
    Preserves m (r.step i j) ((m.pair r).step i j) (m.pairKids r) := by
  intro Γ Δ Θ Ξ k a b gs f h
  simp only [PairRule.step] at h ⊢
  split at h <;> try contradiction
  rename_i size
  rw [ite_eq_left (Nat.le_trans size (height_bind m.σ b))]
  let u := Promotion.left i j
  let v := Promotion.right i j
  simp only [PairRule.expand] at h
  split at h <;> try contradiction
  obtain ⟨rfl,rfl⟩ := ‹k = 0 ∧ a = truth›
  cases r <;> dsimp only at h <;> split at h <;> try contradiction
  case intro.isTrue d t x y cond =>
    obtain ⟨s,rfl⟩ := cond
    cases h
    refine ⟨_,?_,f.push 0 truth (typed i x d) (f.one 0 truth (typed j y (t.inst x)))⟩
    simp [pair,PairRule.expand,bind_typed,bind_pack,bind_sum,bind_inst,truth,Term.bind,f.family s]
  case elim.isTrue d t p cond =>
    obtain ⟨s,rfl⟩ := cond
    cases h
    refine ⟨_,?_,f.one 0 truth (typed (max i j) p (sum u v d t))⟩
    simp [pair,PairRule.expand,bind_typed,bind_first,bind_second,bind_sum,bind_inst,truth,
      Term.bind,f.family s,u,v]
  case beta.isTrue x y cond =>
    subst b; cases h
    refine ⟨_,?_,f.push 0 truth (single i x) (f.one 0 truth (single j y))⟩
    simp [pair,PairRule.expand,bind_single,bind_first,bind_second,bind_pack,bind_eqv,truth,Term.bind]
  case eta.isTrue d t p cond =>
    subst b; cases h
    refine ⟨_,?_,f.one 0 truth (typed (max i j) p (sum u v d t))⟩
    simp [pair,PairRule.expand,bind_typed,bind_first,bind_second,bind_pack,bind_eqv,bind_sum,truth,
      Term.bind,u,v]

end Instantiation.Change
end ProofSTT.Foundation.Hierarchy
