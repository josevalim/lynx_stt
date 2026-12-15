import ProofSTT.Foundation.Hierarchy.Higher.Correct
import ProofSTT.Foundation.Hierarchy.FunctionRanks.Exact

/-!
Standard order of finite types. Ground types have order zero and
ord(A → B) = max(ord(A)+1, ord(B)). Represent a function by a set of
rows, leaving its graph unboxed until it is used as an argument.
This saves one rank for the highest types in a formula.
-/
namespace ProofSTT.Foundation.Hierarchy.Higher
open Term Ty

namespace Kind
mutual
  def order : Kind → Nat
    | .num | .prop => 0
    | .fn a b => max a.order b.cost + 1
  def cost : Kind → Nat
    | .num | .prop => 0
    | .fn a b => max a.order b.cost
end

theorem order_fn (a b : Kind) : (fn a b).order = max (a.order+1) b.order := by
  cases b <;> simp only [order,cost] <;> omega

theorem cost_eq (a : Kind) : a.cost = a.order - 1 := by cases a <;> rfl

theorem cost_le (a : Kind) (n) : a.cost ≤ n ↔ a.order ≤ n+1 := by rw [cost_eq]; omega

def key : (a : Kind) → Term → Term
  | .num | .prop => id
  | .fn _ _ => Term.box

noncomputable def index : (a : Kind) → (a.meaning → SetAt a.cost) → a.meaning → Domain a.order
  | .num => fun _ => nats.encode
  | .prop => fun _ => props.encode
  | .fn _ _ => fun e x => Hierarchy.box (e x)

def input (a b : Kind) : Promotion a.order (fn a b).cost := Promotion.left a.order b.cost
def output (a b : Kind) : Promotion b.cost (fn a b).cost := Promotion.right a.order b.cost

noncomputable def image : (a : Kind) → a.meaning → SetAt a.cost
  | .num => fun x => one (nats.encode x)
  | .prop => fun p => one (props.encode p)
  | .fn a b => fun f z => ∃ (x : a.meaning) (y : Domain b.cost),
    z = node (fn a b).cost ((input a b).point (a.index (image a) x)) ((output a b).point y) ∧
    image b (f x) y

noncomputable def arg (a : Kind) := a.index a.image

variable {a b : Kind}

theorem arg_inj_of (a : Kind) (h : ∀ {x y}, a.image x = a.image y → x = y)
    {x y : a.meaning} (e : a.arg x = a.arg y) : x = y := by
  cases a with
  | num => exact nats.injective e
  | prop => exact props.injective e
  | fn a b => exact h ((box_eq ..).mp e)

theorem at_arg (h : ∀ {x y}, a.arg x = a.arg y → x = y)
    (f : a.meaning → b.meaning) (x : a.meaning) (y : Domain b.cost) :
    (fn a b).image f (node _ ((input a b).point (a.arg x)) ((output a b).point y)) ↔
      b.image (f x) y := by
  constructor
  · rintro ⟨z,w,e,t⟩
    obtain ⟨p,q⟩ := (node_inj ..).mp e
    cases h ((input a b).inj p)
    cases (output a b).inj q
    exact t
  · exact fun t => ⟨x,y,rfl,t⟩

theorem image_inj (a : Kind) {x y : a.meaning} (e : a.image x = a.image y) : x = y := by
  induction a with
  | num =>
    apply nats.injective
    exact (show num.image y (nats.encode x) by rw [← e]; rfl)
  | prop =>
    apply props.injective
    exact (show prop.image y (props.encode x) by rw [← e]; rfl)
  | fn a b l r =>
    funext w
    apply r
    funext z
    rw [← propext (at_arg (arg_inj_of a l) x w z),e,at_arg (arg_inj_of a l)]

theorem arg_inj (a : Kind) {x y : a.meaning} (e : a.arg x = a.arg y) : x = y :=
  arg_inj_of a (image_inj a) e

theorem key_eval (ρ : Assignment) {t : Term} {x : a.meaning} (h : eval ρ a.cost t = a.image x) :
    eval ρ a.order (a.key t) = one (a.arg x) := by
  cases a with
  | num | prop => exact h
  | fn a b =>
    change one (Hierarchy.box (eval ρ (fn a b).cost t)) = _
    rw [h]; rfl

end Kind
end ProofSTT.Foundation.Hierarchy.Higher
