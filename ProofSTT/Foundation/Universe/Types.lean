import ProofSTT.Foundation.Universe.Recursion

/-!
Derived expressions for nameability, decoding, power sets and
mathematical functions. The intersection with the box tests for an
actual name, avoiding vacuous inclusion when an operand is large.
-/
namespace ProofSTT.Foundation.Universe
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)

universe u

def small (a : Term) := squash (.box a)
def named (u a : Term) := squash (.meet u (.box a))
def names := ex (.box (.var 0))
def readSet (z : Term) := ex (select (named z.up (.var 0)) (.var 0))
def powerTy (a : Term) := ex (select (inc (.var 0) a.up) (.box (.var 0)))
def sumTy (a b : Term) := Term.iUnion a (.prod (.var 0) b)
def app (f x : Term) := Term.fiber (readSet f) x
def piTy (a b : Term) := refineBy (powerTy (sumTy a b))
  (every a.up (single (app (.var 1) (.var 0))))
def lam (a r : Term) := Term.box (sumTy a r)

variable (ρ : Env.{u}) (a b z : Term) (v : Obj.{u})

theorem holds_small : holds ρ (small a) ↔ IsSmall (eval ρ a) := by
  rw [small,holds_squash,eval_box,small_iff]

theorem holds_named : holds ρ (named z a) ↔ InU (eval ρ z) (eval ρ a) := by
  rw [named,holds_squash,eval_meet,eval_box]
  simp [InU,meet,and_comm]

theorem eval_names : eval ρ names = codes := by
  funext x; simp only [names,eval_ex,eval_box,eval_var,push,codes]

theorem eval_readSet : eval ρ (readSet z) v ↔ ∃ x, eval ρ z x ∧ contents x v := by
  simp only [readSet,eval_ex,eval_select,holds_named,eval_up,eval_var,push]
  constructor
  · rintro ⟨A,⟨x,h,k⟩,p⟩; exact ⟨x,k,A,h,p⟩
  · rintro ⟨x,k,A,h,p⟩; exact ⟨A,⟨x,h,k⟩,p⟩

theorem read_one {z : Term} {x} (h : eval ρ z = one x) :
    eval ρ (readSet z) = contents x := by
  funext y; simp [eval_readSet,h,one]

theorem read_box (h : IsSmall (eval ρ a)) : eval ρ (readSet (.box a)) = eval ρ a :=
  (read_one ρ (show eval ρ (.box a) = _ from boxed h.witness)).trans h.decode

theorem eval_power : eval ρ (powerTy a) = power (eval ρ a) := by
  funext x
  simp only [powerTy,eval_ex,eval_select,holds_inc,eval_up,eval_var,push,eval_box,power]

def family (ρ : Env.{u}) (b : Term) (x : Obj.{u}) : Subset.{u} :=
  eval (push (one x) ρ) b

theorem eval_sum : eval ρ (sumTy a b) = sums (eval ρ a) (family ρ b) := rfl

theorem eval_app {f x : Term} {u w}
    (m : eval ρ f = one u) (n : eval ρ x = one w) :
    eval ρ (app f x) = applyTo u w := by
  funext y
  rw [app,eval_fiber ρ _ y n,read_one ρ m]
  rfl

theorem eval_pi : eval ρ (piTy a b) = maps (eval ρ a) (family ρ b) := by
  funext x; apply propext
  simp only [piTy,eval_refine,eval_power,eval_sum,holds_every,eval_up,holds_single]
  unfold maps
  have t (w : Obj.{u}) :
      eval (push (one w) (push (one x) ρ)) (app (.var 1) (.var 0)) = applyTo x w :=
    eval_app _ rfl rfl
  simp only [t]

theorem eval_lam : eval ρ (lam a b) = boxes (sums (eval ρ a) (family ρ b)) := rfl

theorem eval_graph {r : Term} {B : Obj.{u} → Subset.{u}}
    (s : Section (eval ρ a) B)
    (h : ∀ x : Subtype (eval ρ a), family ρ r x.val = one (s x).val) :
    eval ρ (sumTy a r) = graph s := by
  rw [eval_sum]
  apply Ty.ext
  · intro z k
    obtain ⟨x,y,rfl,p,q⟩ := sums_iff.mp k
    have d : y = (s ⟨x,p⟩).val := (congrFun (h ⟨x,p⟩) _).mp q
    exact ⟨⟨x,p⟩,congrArg (node x) d⟩
  · rintro _ ⟨x,rfl⟩
    exact sums_at.mpr ⟨x.property,(congrFun (h x) _).mpr rfl⟩

theorem lambda {r : Term} {B : Obj.{u} → Subset.{u}}
    (k : IsSmall (eval ρ a)) (s : Section (eval ρ a) B)
    (h : ∀ x : Subtype (eval ρ a), family ρ r x.val = one (s x).val) :
    eval ρ (lam a r) = one (encode k s) := by
  rw [lam,eval_box,eval_graph ρ a s h]
  exact boxed (graph_small k s).witness

end ProofSTT.Foundation.Universe
