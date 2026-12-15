import ProofSTT.Foundation.Syntax

/-!
Semantic domains by external natural-number ranks. A successor domain
contains a disjoint copy of the entire preceding powerset, closed under
finite ordered pairing. Only rank zero contains programs. The construction
of domains makes no reference to the interpretation of syntax.
-/
namespace ProofSTT.Foundation.Hierarchy
open Ty

inductive Tier (α : Type) where
  | box (a : Ty α)
  | pair (x y : Tier α)

@[reducible] def Domain : Nat → Type
  | 0 => Val
  | i+1 => Tier (Domain i)

abbrev SetAt (n : Nat) := Ty (Domain n)

def box {i} (A : SetAt i) : Domain (i+1) := Tier.box A
def decode {i} (v : Domain (i+1)) : SetAt i :=
  match v with
  | .box A => A
  | .pair _ _ => empty

@[simp] theorem decode_box {i} (A : SetAt i) : decode (box A) = A := rfl
@[simp] theorem box_eq {i} (A B : SetAt i) : box A = box B ↔ A = B :=
  ⟨fun h => congrArg decode h,congrArg box⟩

def node : (i : Nat) → Domain i → Domain i → Domain i
  | 0 => Val.cons
  | _+1 => Tier.pair

theorem node_inj (i) (a b x y : Domain i) :
    node i a b = node i x y ↔ a = x ∧ b = y := by
  constructor
  · intro h; cases i with
    | zero => exact Val.cons.inj h
    | succ i => exact Tier.pair.inj h
  · rintro ⟨rfl,rfl⟩; rfl

def product {i} (A B : SetAt i) : SetAt i := fun v =>
  ∃ x y, v = node i x y ∧ A x ∧ B y

theorem at_node {i} (A B : SetAt i) (x y : Domain i) :
    product A B (node i x y) ↔ A x ∧ B y := by
  simp [product,node_inj,and_assoc]

theorem product_one {i} (x y : Domain i) :
    product (i := i) (one x) (one y) = one (node i x y) := by
  funext v; simp [product,one]

theorem base_product (A B : VTy) : product (i := 0) A B = pair A B := by
  funext v
  change Val at v
  cases v <;> simp [product,node,pair,Domain,and_assoc]

theorem one_le {α : Type} (x : α) (A : Ty α) : one x ⊑ A ↔ A x :=
  ⟨fun h => h _ rfl,by rintro h _ rfl; exact h⟩

/-- Type membership in a collection is subtyping of its singleton box. -/
theorem member {i} (A : SetAt i) (F : SetAt (i+1)) :
    one (box A) ⊑ F ↔ F (box A) := one_le ..

def lift {i} (x : Domain i) : Domain (i+1) := box (one x)

theorem lift_inj {i} {x y : Domain i} (h : lift x = lift y) : x = y := by
  have e : one x = one y := (box_eq ..).mp h
  exact (show one y x by rw [← e]; rfl)

/-- Cantor's diagonal in an arbitrary carrier, with no countability assumption. -/
theorem diagonal {α : Type} (r : α → Ty α) : ∃ S, ∀ x, r x ≠ S := by
  let S : Ty α := fun x => ¬r x x
  refine ⟨S,fun x h => ?_⟩
  have bad : r x x ↔ ¬ r x x := iff_of_eq (congrFun h x)
  exact (fun n => n (bad.mpr n)) (fun k => bad.mp k k)

theorem strict (i : Nat) (f : Domain i → Domain (i+1)) : ∃ v, ∀ x, f x ≠ v := by
  obtain ⟨A,h⟩ := diagonal (fun x => decode (f x))
  exact ⟨box A,fun x e => h x (congrArg decode e)⟩

/-- No indexing by lower-level types enumerates all higher collections.
At i = 0 the proposed indices already include every subset of runtime values. -/
theorem no_coding (i : Nat) (f : SetAt i → SetAt (i+1)) :
    ∃ B, ∀ A, f A ≠ B := by
  obtain ⟨B,h⟩ := diagonal (fun x : Domain (i+1) => f (decode x))
  exact ⟨B,fun A => h (box A)⟩

abbrev Slot := (i : Nat) → SetAt i
abbrev Assignment := Nat → Slot

def slot {i} (X : SetAt i) : Slot := fun j =>
  if h : i = j then h ▸ X else empty

@[simp] theorem slot_self {i} (A : SetAt i) : slot A i = A := by simp [slot]

def add {i} (A : SetAt i) (ρ : Assignment) : Assignment := push (slot A) ρ
def zero : Assignment := fun _ _ => empty

@[simp] theorem add_here {i} (A : SetAt i) (ρ : Assignment) : add A ρ 0 i = A := slot_self A
@[simp] theorem add_next {i} (A : SetAt i) (ρ : Assignment) (j : Nat) :
    add A ρ (j+1) = ρ j := rfl

end ProofSTT.Foundation.Hierarchy
