import ProofSTT.Foundation.Universe.Limit.Agreement

/-! Term-level observations of stack rows. -/
namespace ProofSTT.Foundation.Universe.Limit
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Hierarchy (Domain SetAt Tier)
universe u

def fetch (r e c : Term) := Term.fiber (Term.fiber r e) c
def query (R E C : Subset.{u}) : Subset.{u} :=
  fun y => product C (one y) ⊑ (fun w => product E (one w) ⊑ R)

theorem eval_any_fiber (ρ : Env.{u}) (r e) :
    eval ρ (Term.fiber r e) = (fun z => product (eval ρ e) (one z) ⊑ eval ρ r) := by
  funext z; apply propext
  rw [Term.fiber,eval_collect,holds_inc,eval_prod,eval_up,eval_up]; rfl

theorem eval_fetch (ρ : Env.{u}) (r e c) :
    eval ρ (fetch r e c) = query (eval ρ r) (eval ρ e) (eval ρ c) := by
  rw [fetch,eval_any_fiber,eval_any_fiber]; rfl

theorem query_one (R : Subset.{u}) (e c) : query R (one e) (one (runtime c)) = get R e c := by
  funext y
  simp only [query,product_one,one_le]; rfl

theorem product_runtime (x y) :
    product.{u} (one (runtime x)) (one (runtime y)) = one (runtime (.cons x y)) :=
  product_one ..

theorem every_runtime (ρ : Env.{u}) (p) : holds ρ (every region p) ↔
    ∀ x, holds (push (one (runtime x)) ρ) p := by
  rw [holds_every,eval_region]
  exact ⟨fun h x => h _ ⟨x,trivial,rfl⟩,by rintro h _ ⟨x,_,rfl⟩; exact h x⟩

theorem sets_iff (ρ : Env.{u}) (p) (z) :
    eval ρ (inter (powerTy mixedTy) p) z ↔
      ∀ X, eval (push (one (codeOf X)) ρ) p z := by
  rw [eval_inter,eval_power,mixed_eq]
  exact ⟨fun h X => h _ (powers.mpr ⟨X,rfl⟩),
    by intro h y k; obtain ⟨X,rfl⟩ := powers.mp k; exact h X⟩

theorem every_set (ρ : Env.{u}) (p) :
    holds ρ (every (powerTy mixedTy) p) ↔
      ∀ X, holds (push (one (codeOf X)) ρ) p :=
  ⟨fun h => (sets_iff ..).mp h.2,fun k => ⟨rfl,(sets_iff ..).mpr k⟩⟩

theorem every_object (ρ : Env.{u}) (p) : holds ρ (every top p) ↔
    ∀ x, holds (push (one x) ρ) p := by
  rw [holds_every,eval_top]; simp [any]

theorem read_entry (ρ : Env.{u}) (X) :
    eval (push (one (codeOf X)) ρ) (readSet (.var 0)) = lift X :=
  (read_one _ rfl).trans (contents_eq (code_boxes X))

theorem point_entry (x) : boxes.{u} (one (send x)) = one (codeOf (one x)) := by
  rw [← lift_one]; exact boxed (code_boxes _)

theorem stack_entry (e : Obj.{u}) (X) :
    product (one (codeOf X)) (one e) = one (cons X e) := product_one _ _

end ProofSTT.Foundation.Universe.Limit
