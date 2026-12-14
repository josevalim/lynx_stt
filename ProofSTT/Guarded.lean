import ProofSTT.Types

/-! A second recursion principle. Guardedness is semantic and allows negative
occurrences when they only inspect strictly smaller observations. -/
namespace ProofSTT
open Ty
universe u

structure Guarded (D : Type u) where
  rank : D → Nat
  step : Ty D → Ty D
  localStep : ∀ x A B, (∀ y, rank y < rank x → (A y ↔ B y)) → (step A x ↔ step B x)

namespace Guarded
variable {D : Type u} (G : Guarded D)

def fix (x : D) : Prop :=
  G.step (fun y => if _h : G.rank y < G.rank x then fix y else False) x
termination_by G.rank x

theorem fixed : G.step G.fix = G.fix := by
  funext x
  apply propext
  conv => rhs; rw [fix]
  apply G.localStep
  intro y h
  simp [h]

theorem unique (A : Ty D) (h : G.step A = A) : G.fix = A := by
  suffices ∀ x, G.fix x ↔ A x from funext fun x => propext (this x)
  intro x
  induction x using WellFounded.induction (measure G.rank).wf with
  | h x ih =>
    exact (iff_of_eq (congrFun G.fixed x)).symm.trans
      ((G.localStep x _ _ ih).trans (iff_of_eq (congrFun h x)))

theorem agrees (F : Operator D) (h : G.step = F.step) : G.fix = F.mu :=
  G.unique F.mu (by rw [h,F.fixed])
end Guarded

namespace Parity
/-- The extra list guard excludes improper tails before taking complement. -/
noncomputable def evenOp (A : VTy) : Guarded Val where
  rank := sizeOf
  step X := one .nil ⋓ cell A (fun _ => lists A ⋒ ∼ₜ X)
  localStep := by
    intro x X Y ih
    cases x <;> try exact Iff.rfl
    rename_i h t
    have e := ih t (by simp; omega)
    simp only [Ty.join,cell,Ty.meet,Ty.neg,e]

def even (A : VTy) := (evenOp A).fix

theorem even_nil (A : VTy) : even A .nil := by
  unfold even
  rw [← (evenOp A).fixed]
  exact .inl rfl

theorem even_cons (A : VTy) (x xs : Val) :
    even A (.cons x xs) ↔ A x ∧ lists A xs ∧ ¬ even A xs := by
  exact (iff_of_eq (congrFun (evenOp A).fixed (.cons x xs))).symm.trans
    ⟨fun h => h.elim (fun e => by cases e) id,Or.inr⟩

theorem not_mono (A : VTy) {x : Val} (a : A x) :
    ¬ (∀ X Y, X ⊑ Y → (evenOp A).step X ⊑ (evenOp A).step Y) := by
  intro m
  have p := m Ty.empty Ty.any (fun _ _ => trivial) (.cons x .nil)
    (.inr ⟨a,lists.nil A,fun h => h⟩)
  rcases p with e | k
  · cases e
  · exact k.2.2 trivial

theorem agrees_length {A : VTy} {xs : Val} {n : Nat} (a : lists.vec A n xs) :
    even A xs ↔ n % 2 = 0 := by
  induction n generalizing xs with
  | zero =>
    have e : xs = .nil := a
    rw [e]
    exact ⟨fun _ => rfl,fun _ => even_nil A⟩
  | succ n ih =>
    cases xs <;> try contradiction
    rename_i x t
    have tail : lists A t := by rw [lists.indexed]; exact ⟨n,a.2⟩
    rw [even_cons,ih a.2]
    have ax : A x := a.1
    simp only [ax,tail,true_and]
    omega
end Parity
end ProofSTT
