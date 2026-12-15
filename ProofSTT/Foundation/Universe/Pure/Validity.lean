import ProofSTT.Foundation.Universe.Pure.Symmetry

/-! Exact numerical definitions and validity problems in six forms.
The checks of the input scope and all proof obligations remain separate. -/
namespace ProofSTT.Foundation.Universe.Pure
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Strata
open Omega.Pure (Small data ClosedAt)
universe u

variable {ρ : Env.{u}} {a b d p j : Term}

variable {A B D U V : Subset.{u}} {x y : Obj.{u}}
variable (c : Hereditary U)

def ask (n : Nat) (a b : Term) : Small := Small.choose (query n a b)
theorem ask_valid {n} (s : valid n a) (k : valid n b) :
    (ask n a b).expand.valid n := Small.choose_valid (query_valid s k).1

include c

theorem any_leaf (t : Small) :
    (∀ ρ, within (domain U) ρ Small.leaves.expand ⊑ within (domain U) ρ t.expand) ↔
      ∀ ρ, satisfies U ρ t.expand := by
  simp only [local_leaves c]
  constructor
  · exact fun k ρ => k ρ _ ⟨all_runtime c.toClosed _,nil_leaf⟩
  · intro k ρ x m
    simpa only [exchange_nil] using (symmetry c m t ρ (runtime .nil)).mpr (k _)

theorem exact_query {n} (s : valid n a) (k : valid n b) :
    (∀ ρ, within (domain U) ρ Small.leaves.expand ⊑ within (domain U) ρ (ask n a b).expand) ↔
    ∀ ρ, within (domain U) ρ a ⊑ within (domain U) ρ b := by
  rw [any_leaf c,← validity c s k]
  exact forall_congr' fun ρ => choose_iff c (query_valid s k).2 ρ 0

omit c in
theorem host_validity {n} (s : valid n a) (k : valid n b) :
    (∀ ρ : Env.{u}, eval ρ Small.leaves.expand ⊑ eval ρ (ask n a b).expand) ↔
    ∀ ρ : Env.{u}, eval ρ a ⊑ eval ρ b := by
  simpa only [outer,within_all] using exact_query outer_hereditary.{u} s k

-- Avoid eagerly expanding the diagonal at checker startup. The
-- compiler itself is executable and can be called on demand.
noncomputable def separator := smallify Limit.diagonal
omit c in
theorem separator_valid : separator.expand.valid 0 := smallify_valid Limit.diagonal_valid

omit c in
theorem strict :
    (∀ n, eval emptyEnv.{u} separator.expand (num n) ↔ Limit.witness n) ∧
      ¬Omega.Defines Limit.witness := by
  refine ⟨fun n => ?_,Limit.beyond_limit⟩
  have t := smallify_iff outer_hereditary.{u} Limit.diagonal_valid emptyEnv n
  rw [outer,within_all,within_all] at t
  exact t.trans (Limit.diagonal_iff ..)

end ProofSTT.Foundation.Universe.Pure
