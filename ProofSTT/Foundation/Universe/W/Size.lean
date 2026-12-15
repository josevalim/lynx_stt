import ProofSTT.Foundation.Universe.Internal

/-!
Two closure principles used by the W-type construction. Smallness
of an index alone does not ensure the indexed objects are small. We
also show membership of each singleton in the same universe.
-/
namespace ProofSTT.Foundation.Universe
open Ty

universe u

variable {U A C : Subset.{u}}

theorem Closed.cover (c : Closed U) (t : InU U C)
    (points : ∀ x, A x → InU U (one x))
    (index : Obj.{u} → Obj.{u} → Prop)
    (total : ∀ x, A x → ∃ y, C y ∧ index x y)
    (inj : ∀ {x y z}, A x → A y → index x z → index y z → x = y) :
    InU U A := by
  let bucket (y : Obj.{u}) : Subset.{u} := fun x => A x ∧ index x y
  have b (y : Obj.{u}) : InU U (bucket y) := by
    by_cases h : ∃ x, bucket y x
    · obtain ⟨x,p,q⟩ := h
      exact c.down (points x p) (fun _ k => inj k.1 p k.2 q)
    · exact c.down c.bot (fun x k => (h ⟨x,k⟩).elim)
  apply c.down (c.union (B := bucket) t (fun y _ => b y))
  intro x a
  obtain ⟨y,k,r⟩ := total x a
  exact ⟨y,k,a,r⟩

theorem numeral_inj {i j : Nat} (h : T.encode i = T.encode j) : i = j := by
  induction i generalizing j with
  | zero => cases j <;> first | rfl | contradiction
  | succ i ih =>
    cases j with
    | zero => contradiction
    | succ j => exact congrArg Nat.succ (ih (Val.cons.inj h).2)

theorem Closed.countable (c : Closed U) {B : Nat → Subset.{u}}
    (h : ∀ n, InU U (B n)) : InU U (fun x => ∃ n, B n x) := by
  let D : Subset.{u} := fun x => ∃ i, x = Universe.runtime (T.encode i)
  have m : InU U D := c.down c.base (by rintro _ ⟨i,rfl⟩; exact ⟨_,trivial,rfl⟩)
  let E (x) : Subset.{u} := fun z => ∃ i, x = Universe.runtime (T.encode i) ∧ B i z
  have k (x) (u : D x) : InU U (E x) := by
    obtain ⟨i,rfl⟩ := u
    apply c.down (h i)
    rintro z ⟨j,e,b⟩
    rwa [numeral_inj (runtime_inj e)]
  apply c.down (c.union m k)
  rintro x ⟨i,b⟩; exact ⟨_,⟨i,rfl⟩,i,rfl,b⟩

namespace W

/-- Finite paths through a tree, irrespective of branch cardinality. -/
noncomputable def words (D : Subset.{u}) : Nat → Subset.{u}
  | 0 => one (runtime .nil)
  | n+1 => product D (words D n)
def paths (D : Subset.{u}) : Subset.{u} := fun p => ∃ n, words D n p

theorem paths_nil {D : Subset.{u}} : paths D (runtime .nil) := ⟨0,rfl⟩
theorem paths_cons {D : Subset.{u}} {x p} (a : D x) (t : paths D p) :
    paths D (node x p) := by
  obtain ⟨n,k⟩ := t; exact ⟨n+1,at_node.mpr ⟨a,k⟩⟩

theorem paths_in (c : Closed U) (h : InU U A) : InU U (paths A) := by
  apply c.countable (B := words A)
  intro n
  induction n with
  | zero => exact c.point c.base ⟨.nil,trivial,rfl⟩
  | succ n ih => exact c.prod h ih

end W
end ProofSTT.Foundation.Universe
