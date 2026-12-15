import ProofSTT.Foundation.Universe.Region

/-!
Quantification over types supplies the relation variable needed to
quantify over families. No host-valued binder body enters the term.
The least closed universe and every finite iterate are closed syntax.
-/
namespace ProofSTT.Foundation.Universe
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)

universe u

def everyIn (u p : Term) := everyType (imp (named u.up (.var 0)) p)
def subsets (u : Term) := everyIn u (everyType
  (imp (inc (.var 0) (.var 1)) (named u.up.up (.var 0))))
def products (u : Term) := everyIn u (everyIn u.up
  (named u.up.up (.prod (.var 1) (.var 0))))
def powers (u : Term) := everyIn u (named u.up (powerTy (.var 0)))
def unions (u : Term) := everyIn u (everyType (imp
  (every (.var 1) (named u.up.up.up (Term.fiber (.var 1) (.var 0))))
  (named u.up.up (.iUnion (.var 1) (Term.fiber (.var 1) (.var 0))))))
def closedTy (u : Term) := Term.meet (inc u names) (.meet (named u region)
  (.meet (subsets u) (.meet (products u) (.meet (powers u) (unions u)))))
def leastTy (s : Term) := Term.all (guard
  (.meet (closedTy (.var 0)) (inc s.up (.var 0))) (.var 0))
def inner : Nat → Term
  | 0 => leastTy .bot
  | i+1 => leastTy (.join (inner i) (.box (inner i)))

variable (ρ : Env.{u}) (d p : Term)

theorem holds_in : holds ρ (everyIn d p) ↔
    ∀ A, InU (eval ρ d) A → holds (push A ρ) p := by
  simp only [everyIn,holds_type,holds_imp,holds_named,eval_up,eval_var,push]

theorem holds_subsets : holds ρ (subsets d) ↔
    ∀ (A B : Subset), InU (eval ρ d) A → B ⊑ A → InU (eval ρ d) B := by
  simp only [subsets,holds_in,holds_type,holds_imp,holds_inc,holds_named,eval_var,eval_up,push]
  exact ⟨fun h a b k => h a k b,fun h a k b => h a b k⟩

theorem holds_products : holds ρ (products d) ↔
    ∀ A B, InU (eval ρ d) A → InU (eval ρ d) B → InU (eval ρ d) (product A B) := by
  simp only [products,holds_in,holds_named,eval_prod,eval_up,eval_var,push]
  exact ⟨fun h a b k => h a k b,fun h a k b => h a b k⟩

theorem holds_powers : holds ρ (powers d) ↔
    ∀ A, InU (eval ρ d) A → InU (eval ρ d) (power A) := by
  simp only [powers,holds_in,holds_named,eval_power,eval_up,eval_var,push]

theorem current_row (R A : Subset.{u}) (x) :
    eval (push (one x) (push R (push A ρ))) (Term.fiber (.var 1) (.var 0)) = fiber R x := by
  funext y
  exact propext (eval_fiber _ _ _ rfl)

theorem eval_rows (R A : Subset.{u}) :
    eval (push R (push A ρ)) (.iUnion (.var 1) (Term.fiber (.var 1) (.var 0))) =
      unionAt A (fiber R) := by
  funext y; simp only [eval_union,eval_var,push,current_row,unionAt]

theorem holds_unions : holds ρ (unions d) ↔
    ∀ A (B : Obj.{u} → Subset.{u}), InU (eval ρ d) A →
      (∀ x, A x → InU (eval ρ d) (B x)) → InU (eval ρ d) (unionAt A B) := by
  simp only [unions,holds_in,holds_type,holds_imp,holds_every,holds_named,
    eval_up,eval_var,push,current_row,eval_rows]
  refine ⟨?_,fun h a k r => h a (fiber r) k⟩
  intro h a b k
  have t := h a k (sums any b)
  have e : fiber (sums any b) = b := by funext x y; simp [fiber,Ty.any]
  rwa [e] at t

theorem holds_closed : holds ρ (closedTy d) ↔ Closed (eval ρ d) := by
  simp only [closedTy,holds_both,holds_inc,eval_names,holds_named,eval_region,
    holds_subsets,holds_products,holds_powers,holds_unions]
  constructor
  · rintro ⟨i,b,s,t,p,u⟩
    exact ⟨i,b,fun {_ _} => s _ _,fun {_ _} => t _ _,fun {_} => p _,fun {_ _} => u _ _⟩
  · intro c
    exact ⟨c.names,c.base,fun _ _ => c.down,fun _ _ => c.prod,fun _ => c.pow,
      fun _ _ => c.union⟩

theorem eval_least : eval ρ (leastTy d) = least (eval ρ d) := by
  funext x
  simp only [leastTy,eval_all,eval_guard,holds_both,holds_closed,holds_inc,eval_up,eval_var,push,
    least,and_imp]

@[simp] theorem eval_inner (i) : eval ρ (inner i) = stage i := by
  induction i generalizing ρ with
  | zero => rw [inner,eval_least,eval_bot,stage]
  | succ i ih => rw [inner,eval_least,eval_join,eval_box,ih,stage]

theorem closed_valid : (closedTy (.var 0)).valid 1 := by decide +kernel

theorem least_valid {s n} (k : valid n s) : valid n (leastTy s) := by
  have t := Term.weaken closed_valid (Nat.succ_le_succ (Nat.zero_le n))
  simp [leastTy,Term.guard,select,inc,notP,diff,squash,truth,top,valid,k,t]

theorem inner_valid (i) : (inner i).valid 0 := by
  induction i with
  | zero => exact least_valid rfl
  | succ i ih => exact least_valid (Bool.and_eq_true_iff.mpr ⟨ih,ih⟩)

theorem small_inner (i) : holds ρ (small (inner i)) ↔ Supports.{u} (i+1) := by
  rw [holds_small,eval_inner,supports_iff]

end ProofSTT.Foundation.Universe
