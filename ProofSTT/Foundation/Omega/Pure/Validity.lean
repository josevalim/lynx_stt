import ProofSTT.Foundation.Omega.Pure.Anonymous

/-!
The anonymous syntax has no distinguished truth value. To ask a validity
question use the set of all non-pair leaves on the left. Relabeling
shows that success at [] under every assignment suffices at every leaf.
-/
namespace ProofSTT.Foundation.Omega.Pure.Small
open Term Ty Reduction

noncomputable def exchange (x z : Obj) :=
  open Classical in
  if z = runtime .nil then x else if z = x then runtime .nil else z

noncomputable def swap (x : Obj) : Obj → Obj
  | .pair a b => .pair (swap x a) (swap x b)
  | z => exchange x z

theorem swap_leaf {x z} (h : Atom z) : swap x z = exchange x z := by
  cases z <;> first | contradiction | rfl

theorem swap_nil (x) : swap x (runtime .nil) = x := by
  rw [swap_leaf (by trivial),exchange,ite_eq_left rfl]

theorem exchanged {x z} (a : Atom x) (h : Atom z) : Atom (swap x z) := by
  rw [swap_leaf h,exchange]
  split <;> first | assumption | (split <;> first | assumption | trivial)

theorem exchange_twice (x z) : exchange x (exchange x z) = z := by
  by_cases u : z = runtime .nil
  · subst z; by_cases h : x = runtime .nil <;> simp [exchange,h]
  by_cases k : z = x
  · subst z; simp [exchange,u]
  · simp [exchange,u,k]

variable {x : Obj} (a : Atom x)
include a

theorem swap_twice (z) : swap x (swap x z) = z := by
  induction z with
  | pair z w p q => rw [swap,swap,p,q]
  | _ =>
    rw [swap_leaf (exchanged a (by trivial)),swap_leaf (by trivial)]
    exact exchange_twice _ _

theorem pair_congr (A B) (z) :
    product A B (swap x z) ↔ product (pull (swap x) A) (pull (swap x) B) z := by
  have no (z : Obj) (p : Atom z) : ¬product A B (swap x z) := by
    have e := exchanged a p
    cases h : swap x z <;> rw [h] at e <;> first | contradiction | exact id
  cases z with
  | pair => rfl
  | _ => exact iff_of_false (no _ trivial) id

theorem symmetry (s : Small) (ρ z) :
    eval ρ s.expand (swap x z) ↔ eval (adjust (swap x) ρ) s.expand z := by
  induction s generalizing ρ z with
  | var => rfl
  | meet _ _ l r => exact and_congr (l ρ z) (r ρ z)
  | neg _ ih => exact not_congr (ih ρ z)
  | prod b c l r =>
    have p : pull (swap x) (eval ρ b.expand) = eval (adjust (swap x) ρ) b.expand :=
      funext fun _ => propext (l ρ _)
    have q : pull (swap x) (eval ρ c.expand) = eval (adjust (swap x) ρ) c.expand :=
      funext fun _ => propext (r ρ _)
    rw [expand,eval_prod,eval_prod,pair_congr a,p,q]
  | test b ih =>
    rw [eval_test,eval_test]
    constructor
    · rintro ⟨y,h⟩; exact ⟨swap x y,(ih _ _).mp (by rwa [swap_twice a])⟩
    · rintro ⟨y,h⟩; exact ⟨swap x y,(ih _ _).mpr h⟩
  | all b ih =>
    rw [expand,eval_all,eval_all]
    constructor
    · intro h A
      have e : pull (swap x) (pull (swap x) A) = A := by
        funext y; rw [pull,pull,swap_twice a]
      have m := (ih _ z).mp (h (pull (swap x) A))
      rwa [adjust_push,e] at m
    · intro h A; apply (ih _ z).mpr; rw [adjust_push]; exact h _

omit a in
theorem any_leaf (s : Small) :
    (∀ ρ, eval ρ leaves.expand ⊑ eval ρ s.expand) ↔ ∀ ρ, holds ρ s.expand := by
  simp only [eval_leaves]
  constructor
  · exact fun k ρ => k ρ _ trivial
  · intro k ρ z m
    simpa only [swap_nil] using (symmetry m s ρ (runtime .nil)).mpr (k _)

omit a in
theorem validity {n a b} (s : valid n a) (k : valid n b) :
    (∀ ρ, eval ρ leaves.expand ⊑ eval ρ (choose (Pure.query n a b)).expand) ↔
      ∀ ρ, eval ρ a ⊑ eval ρ b := by
  rw [any_leaf,← Pure.validity s k]
  simp only [eval_truth,Hierarchy.one_le]
  exact forall_congr' fun ρ => choose_iff (Pure.query_valid s k).2 ρ 0

end ProofSTT.Foundation.Omega.Pure.Small
