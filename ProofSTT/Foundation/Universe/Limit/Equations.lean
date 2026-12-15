import ProofSTT.Foundation.Universe.Limit.Stack

/-! Constraints for a truth table indexed by stacks and raw codes. -/
namespace ProofSTT.Foundation.Universe.Limit
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Hierarchy (Domain SetAt Tier)
universe u
open Hierarchy.Truth (unary binary)

theorem lift_bot : lift.{u} Ty.empty = Ty.empty :=
  Ty.ext (by rintro _ ⟨_,h,_⟩; exact h) (fun _ h => h.elim)
theorem lift_lit (v : Val) : lift.{u} (one (Omega.runtime v)) = one (runtime v) := by
  rw [lift_one,send_runtime]
theorem lift_not (A) : carrier.{u} ⋒ ∼ₜ lift A = lift (∼ₜ A) := by
  apply onCarrier (fun _ h => h.1)
  exact fun _ => ⟨fun h t => h.2 (lift_send.mpr t),
    fun k => ⟨⟨_,trivial,rfl⟩,fun p => k (lift_send.mp p)⟩⟩
theorem lift_join (A B) : lift.{u} A ⋓ lift B = lift (A ⋓ B) := by
  apply onCarrier (fun _ h => h.elim (lift_into _ _) (lift_into _ _))
  simp [join]
theorem lift_meet (A B) : lift.{u} A ⋒ lift B = lift (A ⋒ B) := by
  apply onCarrier (fun _ h => lift_into _ _ h.1)
  simp [meet]

def components (C : Subset.{u}) :=
  unionAt numerals fun i => product (one i) (boxes (fiber rows i ⋒ C))

theorem component_any (ρ : Env.{u}) (s) :
    eval ρ (component s) = components (eval ρ s) := by
  rw [component,eval_iu,eval_numbers,components]
  apply congrArg (unionAt _)
  funext i; unfold family
  rw [eval_prod,eval_box,eval_meet,eval_up]
  have e : eval (push (one i) ρ) (rankAt (.var 0)) = fiber rows i := by
    funext y; rw [rankAt,eval_fiber _ _ _ (u := i) rfl,ladder_eq]; rfl
  rw [e]; rfl

theorem lift_boxes (A) : components.{u} (lift A) = lift (Omega.boxes A) := by
  have t := eval_component (ρ := push (lift.{u} A) emptyEnv) (s := .var 0) rfl
  rw [component_any] at t; exact t

def Initial (R : Subset.{u}) := ∀ c, get R start (unary 2 c) = Ty.empty
def Basic (R : Subset.{u}) (e : Obj.{u}) :=
  get R e (unary 0 .nil) = Ty.empty ∧
  (∀ c, get R e (unary 1 c) = one (runtime c) ∧
    get R e (unary 3 c) = carrier ⋒ ∼ₜ get R e c ∧
    get R e (unary 10 c) = components (get R e c)) ∧
  ∀ c d, get R e (binary 5 c d) = get R e c ⋓ get R e d ∧
    get R e (binary 6 c d) = get R e c ⋒ get R e d ∧
    get R e (binary 7 c d) = product (get R e c) (get R e d) ∧
    get R e (binary 8 c d) = arrow (get R e c) (get R e d)

def Variables (R : Subset.{u}) (e : Obj.{u}) :=
  ∀ X, get R (cons X e) (unary 2 .nil) = lift X ∧
    ∀ c, get R (cons X e) (unary 2 (.cons .nil c)) = get R e (unary 2 c)

def Binders (R : Subset.{u}) (e : Obj.{u}) :=
  (∀ c, get R e (binary 4 .nil c) = fun x => ∀ X, get R (cons X e) c x) ∧
  ∀ c d, get R e (binary 9 .nil (.cons c d)) =
    fun x => ∃ v, get R e c (send v) ∧ get R (cons (one v) e) d x

structure Correct (R : Subset.{u}) : Prop where
  init : Initial R
  basic : ∀ e, Basic R e
  vars : ∀ e, Variables R e
  binders : ∀ e, Binders R e

theorem lift_all (A : Omega.Subset → Omega.Subset) :
    lift.{u} (fun x => ∀ X, A X x) = fun v => ∀ X, lift (A X) v := by
  symm
  apply onCarrier (fun _ h => lift_into _ _ (h Ty.empty))
  intro x; simp only [lift_send]

theorem lift_union (A : Omega.Subset) (B : Omega.Obj → Omega.Subset) :
    lift.{u} (fun x => ∃ v, A v ∧ B v x) =
      fun x => ∃ v, lift A (send v) ∧ lift (B v) x := by
  symm
  apply onCarrier (by rintro _ ⟨v,_,p⟩; exact lift_into _ _ p)
  intro x; simp only [lift_send]

theorem exists_correct : Correct.{u} semantic := by
  constructor
  · intro c; rw [semantic_get,lookup_start]
    exact lift_bot
  · intro e; refine ⟨?_,?_,?_⟩
    · rw [semantic_get]; exact lift_bot
    · intro c; simp only [semantic_get,lift_not,lift_boxes]
      exact ⟨lift_lit c,rfl,rfl⟩
    · intro c d; simp only [semantic_get,lift_join,lift_meet,lift_prod,lift_arrow]
      exact ⟨rfl,rfl,rfl,rfl⟩
  · intro e X; constructor
    · rw [semantic_get,lookup_cons]; rfl
    · intro c; rw [semantic_get,lookup_cons,semantic_get]; rfl
  · intro e; constructor
    · intro c; simp only [semantic_get,lookup_cons]
      exact lift_all (fun X => Term.eval (Foundation.push X (lookup e)) (parse c))
    · intro c d; simp only [semantic_get,lookup_cons]
      exact lift_union (Term.eval (lookup e) (parse c))
        (fun v => Term.eval (Foundation.push (one v) (lookup e)) (parse d))

end ProofSTT.Foundation.Universe.Limit
