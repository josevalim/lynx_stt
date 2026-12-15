import ProofSTT.Foundation.Omega.Reduction.Syntax

/-! Exact meaning of the finite presentation laws. -/
namespace ProofSTT.Foundation.Omega.Reduction
open Term Ty

variable (ρ : Env) (l e : Term)

theorem cover_iff : holds ρ (cover l) ↔
    ∀ z, Atom z → ∃ i, levels (eval ρ l) i z := by
  rw [cover,holds_inc,eval_atoms]
  apply forall_congr'; intro z
  apply imp_congr_right; intro _
  simp only [eval_union,eval_numerals]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,m⟩
    rw [eval_layer (i := i) rfl,eval_up] at m; exact ⟨i,m⟩
  · rintro ⟨i,m⟩; exact ⟨_,⟨i,rfl⟩,by rwa [eval_layer (i := i) rfl,eval_up]⟩

theorem same_num (i j) : one (num i) = one (num j) ↔ i = j := by
  exact ⟨fun h => num_eq.mp (show one (num j) (num i) by rw [← h]; rfl),by rintro rfl; rfl⟩

theorem separate_iff : holds ρ (separate l) ↔ ∀ i j z,
    levels (eval ρ l) i z → levels (eval ρ l) j z → i = j := by
  simp only [separate,holds_nums]
  apply forall_congr'; intro i
  apply forall_congr'; intro j
  rw [holds_imp,holds_not,holds_eqv,holds_inc,eval_layer (i := i) rfl,eval_neg,
    eval_layer (i := j) rfl,eval_up,eval_up,eval_var,eval_var,push,push,push,same_num]
  exact ⟨fun h z k m => Classical.byContradiction fun p => h p z k m,fun h u z k m => u (h z k m)⟩

private theorem pair_closed (A : Subset) :
    A ⋒ product any any = product A A ↔ ∀ x y, A (.pair x y) ↔ A x ∧ A y := by
  constructor
  · intro h x y
    simpa [Ty.meet,product,Ty.any] using (congrFun h (.pair x y)).to_iff
  · intro h
    funext x; cases x <;> simp [Ty.meet,product,Ty.any,h]

theorem pairing_iff : holds ρ (pairing l) ↔ ∀ i x y,
    levels (eval ρ l) i (.pair x y) ↔ levels (eval ρ l) i x ∧ levels (eval ρ l) i y := by
  rw [pairing,holds_nums]
  apply forall_congr'; intro i
  rw [holds_eqv,eval_meet,pairs,eval_prod,eval_top,eval_prod,eval_layer (i := i) rfl,
    eval_up,pair_closed]

theorem bounded_iff : holds ρ (bounded l e) ↔ ∀ i z, Atom z →
    levels (eval ρ l) (i+1) z → row (eval ρ e) z ⊑ levels (eval ρ l) i := by
  rw [bounded,holds_nums]
  apply forall_congr'; intro i
  rw [holds_every,eval_leaves (i := i) rfl,eval_up]
  apply forall_congr'; intro z
  rw [← and_imp]
  apply imp_congr_right; intro _
  rw [holds_inc,eval_row (u := z) rfl,eval_layer (i := i) rfl]
  simp only [eval_up]

theorem sets_iff (d b) :
    holds ρ (forSets d b) ↔ ∀ X, X ⊑ eval ρ d → holds (push X ρ) b := by
  change eval ρ (forSets d b) (runtime .nil) ↔ _
  simp only [forSets,eval_all,eval_guard,holds_inc,eval_var,push,eval_up]
  rfl

theorem full_iff : holds ρ (full l e) ↔ ∀ i X, X ⊑ levels (eval ρ l) i →
    ∃ z, names (levels (eval ρ l)) (row (eval ρ e)) i X = one z := by
  rw [full,holds_nums]
  apply forall_congr'; intro i
  rw [sets_iff,eval_layer (i := i) rfl,eval_up]
  apply forall_congr'; intro X
  apply imp_congr_right; intro _
  rw [holds_single,eval_label (i := i) rfl]
  simp only [eval_up,eval_var,push]

theorem structure_iff : holds ρ (structureOf l e) ↔ Tower (levels (eval ρ l)) (row (eval ρ e)) := by
  simp only [structureOf,holds_both,holds_eqv,eval_layer (ρ := ρ) (j := truth) (i := 0) rfl,
    eval_base,cover_iff,separate_iff,pairing_iff,bounded_iff,full_iff]
  exact ⟨fun ⟨a,b,c,d,g,h⟩ => ⟨a,b,c,d,g,h⟩,fun h =>
    ⟨h.zero,h.covers,h.unique,h.pairs,h.bounded,h.full⟩⟩

theorem standard_holds : holds (push namesTable (push spec ρ)) (structureOf (.var 1) (.var 0)) := by
  rw [structure_iff,eval_var,eval_var,push,push,push,standard_levels,standard_rows]
  exact standard

end ProofSTT.Foundation.Omega.Reduction
