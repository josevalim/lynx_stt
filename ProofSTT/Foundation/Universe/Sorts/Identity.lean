import ProofSTT.Foundation.Universe.Sorts.Graphs

/-! Equality from quantification. The distinction between predicate
graphs and unrestricted type parameters matters on large carriers. -/
namespace ProofSTT.Foundation.Universe.Sorts
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u

variable {ρ : Env.{u}} {x y a b p q t r s f g : Term}
  {A B U : Subset.{u}} {v w : Obj.{u}} {i j k n : Nat}

/-- The predicate graphs A → Prop use the data-valued product. -/
def predicates (a : Term) := piTy a (sort 0)
def satisfies (g x : Term) := readSet (app g x)

def leibniz (a x y : Term) := every (predicates a)
  (imp (satisfies (.var 0) x.up) (satisfies (.var 0) y.up))

/-- The version using a quantified subset works even at the host. -/
def universalEq (x y : Term) := everyType (imp (inc x.up (.var 0)) (inc y.up (.var 0)))

theorem universal_iff (ρ : Env.{u}) (x y : Term) :
    holds ρ (universalEq x y) ↔ eval ρ y ⊑ eval ρ x := by
  simp only [universalEq,holds_type,holds_imp,holds_inc,eval_up,eval_var,push]
  exact ⟨fun h => h _ (Ty.refl _),fun m _ k => Ty.trans m k⟩

theorem universal_identity (h : eval ρ x = one v) (k : eval ρ y = one w) :
    holds ρ (universalEq x y) ↔ holds ρ (identity x y) := by
  rw [universal_iff,identity_eq h k,h,k,one_le]
  exact eq_comm

def observes (g v : Obj.{u}) := ∃ c, applyTo g v c ∧ contents c (runtime .nil)

theorem observation (d : eval ρ x = one v) (g) :
    holds (push (one g) ρ) (satisfies (.var 0) x.up) ↔ observes g v := by
  unfold holds satisfies
  rw [eval_readSet,eval_app _ (u := g) rfl ((eval_up ..).trans d)]
  rfl

theorem leibniz_iff (d : eval ρ x = one v) (e : eval ρ y = one w) :
    holds ρ (leibniz a x y) ↔
    ∀ g, maps (eval ρ a) (family ρ (sort 0)) g → observes g v → observes g w := by
  simp only [leibniz,holds_every,predicates,eval_pi,holds_imp,observation d,observation e]

theorem test_sort (ρ : Env.{u}) (x y : Term) : holds ρ (hasSort (identity x y) 0) := by
  rw [at_zero]
  exact fun _ h => by obtain ⟨_,_,p⟩ := h; exact p

/-- The characteristic function of equality to a given point has a
finite lambda expression. Its graph is named when its domain is small. -/
def classifier (a x : Term) := lam a (.box (identity x.up (.var 0)))

theorem point_test (d : IsSmall (eval ρ a)) (x) : holds ρ (typed (classifier a x) (predicates a)) :=
  pi_intro d (fun _ _ => holds_typed.mp ((as_term ..).mpr (test_sort ..)))

theorem separates {g : Obj.{u}} {a : Term} (h : eval ρ x = one v)
    (e : eval ρ (classifier a x) = one g) (k : eval ρ a w) :
    observes g w ↔ v = w := by
  let c := identity x.up (.var 0)
  let σ := push (one w) ρ
  have b := small_of (test_sort σ x.up (.var 0))
  have s : contents g = sums (eval ρ a) (family ρ (.box c)) :=
    contents_eq ((congrFun e _).mpr rfl)
  have f : applyTo g w = boxes (eval σ c) := by
    unfold applyTo fiber
    rw [s]
    exact funext fun _ => propext (sums_at.trans (and_iff_right k))
  rw [observes,f,boxed b.witness]
  have z : holds σ c ↔ v = w :=
    identity_eq (x := x.up) (y := .var 0) ((eval_up ..).trans h) rfl
  constructor
  · rintro ⟨_,rfl,u⟩; rw [b.decode] at u; exact z.mp u
  · intro l; exact ⟨_,rfl,by rw [b.decode]; exact z.mpr l⟩

theorem leibniz_exact (d : holds ρ (typed x a)) (e : holds ρ (typed y a)) :
    holds ρ (leibniz a x y) ↔ holds ρ (identity x y) ∨ ¬IsSmall (eval ρ a) := by
  obtain ⟨v,h,m⟩ := holds_typed.mp d
  obtain ⟨w,k,n⟩ := holds_typed.mp e
  rw [leibniz_iff h k,identity_eq h k]
  constructor
  · intro test
    by_cases small : IsSmall (eval ρ a)
    · obtain ⟨g,b,u⟩ := holds_typed.mp (point_test small x)
      rw [predicates,eval_pi] at u
      exact Or.inl ((separates h b n).mp (test g u ((separates h b m).mpr rfl)))
    exact Or.inr small
  · rintro (rfl|p) g z u
    · exact u
    · exact False.elim (p (graph_domain z))

theorem leibniz_identity (h : holds ρ (hasSort a i)) (d : holds ρ (typed x a))
    (e : holds ρ (typed y a)) : holds ρ (leibniz a x y) ↔ holds ρ (identity x y) :=
  (leibniz_exact d e).trans (or_iff_left (fun e => e (small_of h)))

end ProofSTT.Foundation.Universe.Sorts
