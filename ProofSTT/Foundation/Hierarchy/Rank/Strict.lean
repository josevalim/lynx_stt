import ProofSTT.Foundation.Hierarchy.Rank.Correct
import ProofSTT.Foundation.Hierarchy.Rank.Scope
import ProofSTT.Foundation.Hierarchy.Rank.Limit

/-!
Every step of the hierarchy strictly increases definability, even
for sets of runtime values. Reflecting an inclusion from lower
levels at the next level is a statement about truth. It offers no
instruction for importing a proof of an arbitrary true statement.
-/
namespace ProofSTT.Foundation.Hierarchy.Rank
open Term Ty

theorem bounded_mono {n m} (h : n ≤ m) (t : Term) (b : t.bounded n) : t.bounded m := by
  induction t <;> simp only [bounded,Bool.and_eq_true,decide_eq_true_eq] at b ⊢
  case iUnion a u v l r => exact ⟨⟨Nat.le_trans b.1.1 h,l b.1.2⟩,r b.2⟩
  case all j t ih => exact ⟨Nat.le_trans b.1 h,ih b.2⟩
  all_goals first | rfl | (rename_i l r; exact ⟨l b.1,r b.2⟩) | (rename_i f; exact f b)

def Defines (n : Nat) (X : SetAt 0) :=
  ∃ t : Term, t.valid [] 0 ∧ t.bounded n ∧ eval zero 0 t = X

theorem monotone {n m} (h : n ≤ m) {X : SetAt 0} (d : Defines n X) : Defines m X := by
  obtain ⟨t,s,b,e⟩ := d
  exact ⟨t,s,bounded_mono h t b,e⟩

theorem strict (n : Nat) : Defines (n+1) (eval zero 0 (self n)) ∧ ¬Defines n (eval zero 0 (self n)) :=
  ⟨⟨self n,(Safe.self n).valid,(Safe.self (Γ := []) n).bounded,rfl⟩,
    by rintro ⟨t,s,b,e⟩; exact separates zero n t s b e.symm⟩

theorem order_iff (n m : Nat) :
    (∀ X : SetAt 0, Defines n X → Defines m X) ↔ n ≤ m := by
  refine ⟨fun h => ?_,fun h _ => monotone h⟩
  exact Nat.le_of_not_gt fun k => (strict m).2 (h _ (monotone k (strict m).1))

def reflects (n : Nat) := collect 0 (inc 0 truth (interpret (Nat.zero_le n) (.var 0)))

theorem safe_reflects (n : Nat) : Safe n [] 0 (reflects n) :=
  Safe.collect (Nat.zero_le _) (Safe.inc (Nat.zero_le _) Safe.yes
    (Safe.interpret (Nat.zero_le n) Safe.here))

theorem reflects_subtyping (ρ : Assignment) {i n : Nat} {a b : Term} (l : i ≤ n)
    (s : a.valid [] i) (t : b.valid [] i) (h : a.bounded n) (k : b.bounded n) :
    eval ρ 0 (reflects n) (code (inc i a b)) ↔ ∀ σ, eval σ i a ⊑ eval σ i b := by
  have v := valid_inc s t
  have d : (inc i a b).bounded n := by
    simp [inc,notP,diff,squash,truth,bounded,l,h,k]
  rw [reflects,eval_collect,holds_inc,interpret_code _ n _ _ v d (by simp),eval_truth,one_le]
  change holds zero (inc i a b) ↔ _
  rw [holds_inc]
  exact ⟨fun p σ => by rw [Term.closed s σ zero,Term.closed t σ zero]; exact p,fun p => p zero⟩

end ProofSTT.Foundation.Hierarchy.Rank
