import ProofSTT.Foundation.Universe.Induction

/-!
Runtime values embed faithfully, including closure bodies and environments.
Arrows inspect the runtime slice only. A set of mathematical functions
will instead be built from names for single-valued relations.
-/
namespace ProofSTT.Foundation.Universe
open Ty

universe u

noncomputable section

def runtime : Val → Obj.{u}
  | .nil => atom .nil trivial
  | .atom a => atom (.atom a) trivial
  | .closure a b => atom (.closure a b) trivial
  | .recList x a b => atom (.recList x a b) trivial
  | .cons a b => node (runtime a) (runtime b)

@[simp] theorem runtime_eq (a b : Val) : runtime.{u} a = runtime b ↔ a = b := by
  cases a with
  | cons x y =>
    cases b with
    | cons l r => rw [runtime,runtime,node_eq,runtime_eq x,runtime_eq y,Val.cons.injEq]
    | _ => simp [runtime,node,atom,Shape.same,-name_pair]
  | _ => cases b <;> simp [runtime,node,atom,Shape.same,-name_pair]

theorem runtime_inj : Function.Injective runtime.{u} := fun a b => (runtime_eq a b).mp

@[simp] theorem runtime_group {I : Type u} {v : Val} {f : I → Obj.{u}} :
    runtime v ≠ group f := by cases v <;> simp [runtime,atom,node,group,Shape.same,-name_pair,-name_family]
@[simp] theorem group_runtime {I : Type u} {v : Val} {f : I → Obj.{u}} :
    group f ≠ runtime v := Ne.symm runtime_group

theorem box_runtime {A : Subset.{u}} {v : Val} : ¬boxes A (runtime v) := by
  rintro ⟨_,_,_,e⟩; exact runtime_group e

def product (A B : Subset.{u}) : Subset.{u} :=
  fun z => ∃ x y, z = node x y ∧ A x ∧ B y

@[simp] theorem at_node {A B : Subset.{u}} {x y : Obj.{u}} :
    product A B (node x y) ↔ A x ∧ B y := by
  constructor
  · rintro ⟨l,r,e,a,b⟩; obtain ⟨rfl,rfl⟩ := node_eq.mp e; exact ⟨a,b⟩
  · exact fun h => ⟨x,y,rfl,h⟩

@[simp] theorem product_one (x y : Obj.{u}) :
    product (one x) (one y) = one (node x y) := by
  apply Ty.ext
  · rintro _ ⟨_,_,rfl,rfl,rfl⟩; rfl
  · rintro _ rfl; exact ⟨_,_,rfl,rfl,rfl⟩

def spread (A : VTy) : Subset.{u} := fun v => ∃ x, A x ∧ v = runtime x
def slice (A : Subset.{u}) : VTy := fun x => A (runtime x)
def arrow (A B : Subset.{u}) : Subset.{u} := spread (ordinary (slice A) (slice B))

@[simp] theorem slice_spread (A : VTy) : slice.{u} (spread A) = A := by
  funext x; simp [slice,spread]

theorem spread_inj {A B : VTy} : spread.{u} A = spread B ↔ A = B := by
  refine ⟨fun h => ?_,by rintro rfl; rfl⟩
  simpa only [slice_spread] using congrArg slice h

@[simp] theorem at_runtime {v : Val} {A : VTy} : spread.{u} A (runtime v) ↔ A v :=
  iff_of_eq (congrFun (slice_spread A) v)

@[simp] theorem arrow_runtime {A B : Subset.{u}} {v : Val} :
    arrow A B (runtime v) ↔ ordinary (slice A) (slice B) v := at_runtime

end
end ProofSTT.Foundation.Universe
