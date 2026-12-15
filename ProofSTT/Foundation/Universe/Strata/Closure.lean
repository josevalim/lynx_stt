import ProofSTT.Foundation.Universe.Strata.Operations

/-! The object-language closure conditions are absolute. For indexed
unions, only the rows over the indicated index need to be represented
by a relation in the smaller domain. -/
namespace ProofSTT.Foundation.Universe.Strata
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
universe u

variable {ρ : Env.{u}} {a b d p j : Term}

variable {A B D U V : Subset.{u}} {x y : Obj.{u}}
variable (c : Hereditary U)
include c

theorem local_in : satisfies U ρ (everyIn d p) ↔
    ∀ A, InU (within (domain U) ρ d) A → satisfies U (push A ρ) p := by
  simp only [everyIn,local_type,local_imp c,local_named c,local_up,within,push]
  constructor
  · intro h A t
    have e := inhabit c.toClosed (member_bound c (bound c.toClosed ρ d) t)
    exact h A e (by rw [mask e]; exact t)
  · intro h A e k; rw [mask e] at k; exact h A k

theorem current (t : InU (within (domain U) ρ d) A) :
    within (domain U) (push A ρ) (.var 0) = A :=
  mask (inhabit c.toClosed (member_bound c (bound c.toClosed ρ d) t))

theorem local_subsets : satisfies U ρ (Universe.subsets d) ↔
    ∀ A B, InU (within (domain U) ρ d) A → B ⊑ A → InU (within (domain U) ρ d) B := by
  simp only [Universe.subsets,local_in c,local_type,local_imp c,local_inc c,local_named c,
    local_up,within,push]
  constructor
  · intro h A B t k
    have m := inhabit c.toClosed (member_bound c (bound c.toClosed ρ d) t)
    have e := Ty.trans k m
    have r := h _ t _ e; rw [mask m,mask e] at r; exact r k
  · intro h A k B e t
    rw [mask e] at *
    exact h A B k (fun _ m => (t _ m).2)

theorem local_products : satisfies U ρ (products d) ↔
    ∀ A B, InU (within (domain U) ρ d) A → InU (within (domain U) ρ d) B →
      InU (within (domain U) ρ d) (product A B) := by
  simp only [products,local_in c,local_named c,within,local_up,push]
  have r (A) (t : InU (within (domain U) ρ d) A) :=
    mask (inhabit c.toClosed (member_bound c (bound c.toClosed ρ d) t))
  exact ⟨fun h a b k m => by simpa only [r a k,r b m] using h a k b m,
    fun h a k b m => by rw [r a k,r b m]; exact h a b k m⟩

theorem local_powers : satisfies U ρ (powers d) ↔
    ∀ A, InU (within (domain U) ρ d) A → InU (within (domain U) ρ d) (power A) := by
  simp only [powers,local_in c,local_named c,local_up]
  apply forall_congr'; intro A; apply forall_congr'; intro h
  have p := current c h
  rw [local_power c (by rw [p]; exact member_bound c (bound c.toClosed ρ d) h),p]

theorem local_row {R} (t : R ⊑ domain U) (m : domain U x) :
    within (domain U) (push (one x) (push R (push A ρ))) (Term.fiber (.var 1) (.var 0)) =
      fiber R x := by
  have e : within (domain U) (push (one x) (push R (push A ρ))) (.var 0) = one x :=
    mask ((one_le ..).mpr m)
  rw [local_fiber c e,within,push,push,mask t]

theorem local_rows {R} (t : R ⊑ domain U) (e : A ⊑ domain U) :
    within (domain U) (push R (push A ρ)) (.iUnion (.var 1) (Term.fiber (.var 1) (.var 0))) =
      unionAt A (fiber R) := by
  rw [within,within,push,push,mask e]
  funext y; apply propext; apply exists_congr
  intro x; apply and_congr_right
  intro m; rw [local_row c t (e x m)]

theorem local_unions : satisfies U ρ (unions d) ↔
    ∀ A (B : Obj.{u} → Subset.{u}), InU (within (domain U) ρ d) A →
      (∀ x, A x → InU (within (domain U) ρ d) (B x)) →
      InU (within (domain U) ρ d) (unionAt A B) := by
  simp only [unions,local_in c,local_type,local_imp c,local_every c,local_named c,local_up]
  have r {A} (k : InU (within (domain U) ρ d) A) :=
    inhabit c.toClosed (member_bound c (bound c.toClosed ρ d) k)
  constructor
  · intro h A B t k
    have e : sums A B ⊑ domain U := by
      rintro _ ⟨x,a,_,_,rfl,rfl,b⟩
      exact paired c.toClosed (r t _ a) (r (k _ a) _ b)
    have u := h A t _ e
    rw [local_rows c e (r t),within,push,push,mask (r t)] at u
    have m (x) (p : A x) : fiber (sums A B) x = B x := by funext y; simp [fiber,p]
    have w : unionAt A (fiber (sums A B)) = unionAt A B := by
      funext y; apply propext; apply exists_congr
      intro x; apply and_congr_right; intro p; rw [m x p]
    rw [w] at u
    apply u; intro x a
    rw [local_row c e (r t x a),m x a]; exact k x a
  · intro h A t R e k
    rw [local_rows c e (r t)]
    apply h A _ t; intro x a
    rw [within,push,push,mask (r t)] at k
    have p := k x a; rwa [local_row c e (r t x a)] at p

theorem local_closed : satisfies U ρ (closedTy d) ↔ Closed (within (domain U) ρ d) := by
  simp only [closedTy,local_both,local_inc c,local_names c,local_named c,local_region c,
    local_subsets c,local_products c,local_powers c,local_unions c]
  constructor
  · rintro ⟨i,b,s,t,p,u⟩
    exact ⟨Ty.trans i c.names,b,fun {_ _} => s _ _,fun {_ _} => t _ _,fun {_} => p _,fun {_ _} => u _ _⟩
  · intro h
    exact ⟨fun x m => c.recognize (bound c.toClosed ρ d x m) (h.names x m),h.base,fun _ _ => h.down,
      fun _ _ => h.prod,fun _ => h.pow,fun _ _ => h.union⟩

end ProofSTT.Foundation.Universe.Strata
