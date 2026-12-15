import ProofSTT.Foundation.Universe.Check.Maps

/-! Dependent sums, value equality and transport on named elements. -/
namespace ProofSTT.Foundation.Universe

open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u

def projL (x : Term) := collect (squash (.meet (.prod (.var 0) top) x.up))
def projR (x : Term) := collect (squash (.meet (.prod top (.var 0)) x.up))
def identity (x y : Term) := squash (.meet x y)

variable {a b x y p : Term} {ρ : Env.{u}} {z v : Obj.{u}}

theorem proj_left (h : eval ρ p = one (node z v)) : eval ρ (projL p) = one z := by
  funext t
  simp [projL,eval_collect,holds_squash,eval_meet,meet,eval_up,h,one,eval_prod,eval_var,push,Ty.any,
    eq_comm]

theorem proj_right (h : eval ρ p = one (node z v)) : eval ρ (projR p) = one v := by
  funext t
  simp [projR,eval_collect,holds_squash,eval_meet,meet,eval_up,h,one,eval_prod,eval_var,push,Ty.any,
    eq_comm]

theorem identity_eq (l : eval ρ x = one z) (r : eval ρ y = one v) :
    holds ρ (identity x y) ↔ z = v := by
  simp [identity,holds_squash,eval_meet,meet,l,r,one]

theorem identity_proof (k : holds ρ (identity x y)) :
    eval ρ (identity x y) = one (runtime .nil) :=
  Ty.ext (fun _ m => by obtain ⟨_,_,h⟩ := m; exact h) ((one_le ..).mpr k)

theorem sum_intro (l : holds ρ (typed x a)) (r : holds ρ (typed y (b.inst x))) :
    holds ρ (typed (.prod x y) (sumTy a b)) := by
  obtain ⟨i,u,k⟩ := holds_typed.mp l
  obtain ⟨j,v,m⟩ := holds_typed.mp r
  rw [eval_inst,u] at m
  rw [holds_typed,eval_prod,u,v,product_one,eval_sum]
  exact ⟨_,rfl,sums_at.mpr ⟨k,m⟩⟩

theorem sum_out (k : holds ρ (typed p (sumTy a b))) :
    holds ρ (typed (projL p) a) ∧ holds ρ (typed (projR p) (b.inst (projL p))) ∧
      eval ρ (.prod (projL p) (projR p)) = eval ρ p := by
  obtain ⟨z,e,h⟩ := holds_typed.mp k
  obtain ⟨l,r,rfl,u,v⟩ := sums_iff.mp h
  rw [holds_typed,holds_typed,eval_inst,eval_prod,proj_left e,proj_right e,product_one,e]
  exact ⟨⟨_,rfl,u⟩,⟨_,rfl,v⟩,rfl⟩

namespace Check

inductive Data where
  | pair (a b x y : Term)
  | left (a b p : Term)
  | right (a b p : Term)
  | eta (a b p : Term)
  | betaL (x y : Term)
  | betaR (x y : Term)
  | equal (x y : Term)
  | cast (family x y t : Term)
  | congr (family x y : Term)
  | irrel (x y : Term)
  deriving Repr

namespace Data

def title : Data → Term
  | .pair a b x y => typed (.prod x y) (sumTy a b)
  | .left a _ p => typed (projL p) a
  | .right _ b p => typed (projR p) (b.inst (projL p))
  | .eta _ _ p => eqv (.prod (projL p) (projR p)) p
  | .betaL x y => eqv (projL (.prod x y)) x
  | .betaR x y => eqv (projR (.prod x y)) y
  | .equal x y => identity x y
  | .cast b _ y t => typed t (b.inst y)
  | .congr b x y => eqv (b.inst x) (b.inst y)
  | .irrel x y => eqv (identity x y) truth

def need : Data → List Term
  | .pair a b x y => [typed x a,typed y (b.inst x)]
  | .left a b p | .right a b p | .eta a b p => [typed p (sumTy a b)]
  | .betaL x y | .betaR x y => [single x,single y]
  | .equal x y => [single x,eqv x y]
  | .cast b x y t => [eqv x y,typed t (b.inst x)]
  | .congr _ x y => [eqv x y]
  | .irrel x y => [identity x y]

def step (r : Data) (g : Goal) := claim g r.title (r.need.map (fact g.depth g.ctx))

theorem sound (r : Data) (g : Goal) (h : Solved.{u} (r.step g)) : Valid.{u} g := by
  apply claim_sound h
  intro ρ e k
  cases r <;> simp only [title,need,List.map] at k ⊢
  case pair =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k; exact sum_intro (p.fact e) (q.fact e)
  case left => exact (sum_out (Valid.fact ((solved_one ..).mp k) e)).1
  case right => exact (sum_out (Valid.fact ((solved_one ..).mp k) e)).2.1
  case eta => exact (holds_eqv ..).mpr (sum_out (Valid.fact ((solved_one ..).mp k) e)).2.2
  case betaL | betaR =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    obtain ⟨_,l⟩ := (holds_single ..).mp (p.fact e)
    obtain ⟨_,r⟩ := (holds_single ..).mp (q.fact e)
    apply (holds_eqv ..).mpr
    first | exact (proj_left (by rw [eval_prod,l,r,product_one])).trans l.symm |
      exact (proj_right (by rw [eval_prod,l,r,product_one])).trans r.symm
  case equal =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    obtain ⟨_,l⟩ := (holds_single ..).mp (p.fact e)
    exact (identity_eq l (((holds_eqv ..).mp (q.fact e)).symm.trans l)).mpr rfl
  case cast =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    obtain ⟨v,l,m⟩ := holds_typed.mp (q.fact e)
    rw [eval_inst,(holds_eqv ..).mp (p.fact e)] at m
    exact holds_typed.mpr ⟨v,l,by rwa [eval_inst]⟩
  case congr =>
    rw [holds_eqv,eval_inst,eval_inst,(holds_eqv ..).mp (Valid.fact ((solved_one ..).mp k) e)]
  case irrel => exact (holds_eqv ..).mpr (identity_proof (Valid.fact ((solved_one ..).mp k) e))

end Data
end Check
end ProofSTT.Foundation.Universe
