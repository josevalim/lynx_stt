import ProofSTT.Foundation.Omega.Domain

/-!
A larger model, separate from the finite and limit interpretations.
Pairing is primitive in the domain. A collection node can have any
family of children indexed by a small type. Forget enumeration order,
multiplicity and the presentation of each child. This is a semantic
construction in Lean, never a new kind of literal in the grammar.
-/
namespace ProofSTT.Foundation.Universe

universe u v w

inductive Shape : Type (u+1) where
  | leaf (a : Val) (h : Omega.leaf a)
  | pair (x y : Shape)
  | family (I : Type u) (f : I → Shape)

namespace Shape

def same : Shape.{u} → Shape.{v} → Prop
  | .leaf x _, .leaf y _ => x = y
  | .pair x y, .pair a b => same x a ∧ same y b
  | .family _ f, .family _ g =>
      (∀ i, ∃ j, same (f i) (g j)) ∧ ∀ j, ∃ i, same (f i) (g j)
  | _, _ => False
termination_by structural x _ => x

theorem refl (x : Shape.{u}) : same x x := by
  induction x with
  | leaf => exact rfl
  | pair _ _ l r => exact ⟨l,r⟩
  | family _ _ h => exact ⟨fun i => ⟨i,h i⟩,fun i => ⟨i,h i⟩⟩

theorem symm {x : Shape.{u}} {y : Shape.{v}} (h : same x y) : same y x := by
  induction x generalizing y with
  | leaf => cases y <;> first | contradiction | exact Eq.symm h
  | pair _ _ l r => cases y <;> first | contradiction | exact ⟨l h.1,r h.2⟩
  | family _ _ ih =>
    cases y with
    | family _ g =>
      constructor
      · intro j; obtain ⟨i,k⟩ := h.2 j; exact ⟨i,ih i k⟩
      · intro i; obtain ⟨j,k⟩ := h.1 i; exact ⟨j,ih i k⟩
    | _ => contradiction

theorem trans {x : Shape.{u}} {y : Shape.{v}} {z : Shape.{w}}
    (h : same x y) (k : same y z) : same x z := by
  induction x generalizing y z with
  | leaf =>
    cases y <;> try contradiction
    cases z <;> first | contradiction | exact Eq.trans h k
  | pair _ _ l r =>
    cases y <;> try contradiction
    cases z <;> first | contradiction | exact ⟨l h.1 k.1,r h.2 k.2⟩
  | family _ _ ih =>
    cases y <;> try contradiction
    cases z with
    | family _ _ =>
      constructor
      · intro i
        obtain ⟨j,e⟩ := h.1 i
        obtain ⟨m,t⟩ := k.1 j
        exact ⟨m,ih i e t⟩
      · intro m
        obtain ⟨j,e⟩ := k.2 m
        obtain ⟨i,t⟩ := h.2 j
        exact ⟨i,ih i t e⟩
    | _ => contradiction

def setoid : Setoid Shape.{u} := ⟨same,⟨refl,symm,trans⟩⟩
end Shape

abbrev Obj := Quotient Shape.setoid.{u}
abbrev Subset := Ty Obj.{u}

def name (s : Shape.{u}) : Obj.{u} := Quotient.mk Shape.setoid s

@[simp] theorem name_eq {s t : Shape.{u}} : name s = name t ↔ s.same t :=
  ⟨fun h => @Quotient.exact _ Shape.setoid s t h, fun h => @Quotient.sound _ Shape.setoid s t h⟩

noncomputable def rep (x : Obj.{u}) : Shape.{u} := Classical.choose (Quotient.exists_rep x)
@[simp] theorem name_rep (x : Obj.{u}) : name (rep x) = x := Classical.choose_spec (Quotient.exists_rep x)
theorem rep_name (s : Shape.{u}) : (rep (name s)).same s := name_eq.mp (name_rep _)

end ProofSTT.Foundation.Universe
