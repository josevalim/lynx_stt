import ProofSTT.Core

/-! Indexed natural deduction. Binders use Lean functions, so instantiation is
capture-free. Proofs are data, with their context and conclusion in their type. -/
namespace ProofSTT
open Ty
universe u

inductive Formula (D : Type u) where
  | absurd
  | mem (x : D) (A : Ty D)
  | equal (x y : D)
  | conj (p q : Formula D)
  | disj (p q : Formula D)
  | imp (p q : Formula D)
  | all (A : Ty D) (P : D → Formula D)
  | ex (A : Ty D) (P : D → Formula D)
  | types (P : Ty D → Formula D)

variable {D : Type u}
namespace Formula
def truth : Formula D → Prop
  | .absurd => False
  | .mem x A => A x
  | .equal x y => x = y
  | .conj p q => truth p ∧ truth q
  | .disj p q => truth p ∨ truth q
  | .imp p q => truth p → truth q
  | .all A P => ∀ x, A x → truth (P x)
  | .ex A P => ∃ x, A x ∧ truth (P x)
  | .types P => ∀ A, truth (P A)

def incl (A B : Ty D) := all A (fun x => mem x B)
def not (p : Formula D) := imp p absurd
def refine (A : Ty D) (P : D → Formula D) : Ty D := A ⋒ fun x => (P x).truth
end Formula

open Formula
inductive Proof : List (Formula D) → Formula D → Type u where
  | hyp : p ∈ Γ → Proof Γ p
  | elim : Proof Γ .absurd → Proof Γ p
  | pair : Proof Γ p → Proof Γ q → Proof Γ (.conj p q)
  | left : Proof Γ (.conj p q) → Proof Γ p
  | right : Proof Γ (.conj p q) → Proof Γ q
  | inl : Proof Γ p → Proof Γ (.disj p q)
  | inr : Proof Γ q → Proof Γ (.disj p q)
  | split : Proof Γ (.disj p q) → Proof (p :: Γ) r → Proof (q :: Γ) r → Proof Γ r
  | intro : Proof (p :: Γ) q → Proof Γ (.imp p q)
  | mp : Proof Γ (.imp p q) → Proof Γ p → Proof Γ q
  | gen : (∀ x, Proof (.mem x A :: Γ) (P x)) → Proof Γ (.all A P)
  | inst : Proof Γ (.all A P) → Proof Γ (.mem x A) → Proof Γ (P x)
  | witness : Proof Γ (.mem x A) → Proof Γ (P x) → Proof Γ (.ex A P)
  | unpack : Proof Γ (.ex A P) → (∀ x, Proof (P x :: .mem x A :: Γ) r) → Proof Γ r
  | poly : (∀ A, Proof Γ (P A)) → Proof Γ (.types P)
  | spec : Proof Γ (.types P) → (A : Ty D) → Proof Γ (P A)
  | refl (x : D) : Proof Γ (.equal x x)
  | subst (P : D → Formula D) : Proof Γ (.equal x y) → Proof Γ (P x) → Proof Γ (P y)
  | singleton : Proof Γ (.mem x (one y)) → Proof Γ (.equal x y)
  | self (x : D) : Proof Γ (.mem x (one x))
  | both : Proof Γ (.mem x A) → Proof Γ (.mem x B) → Proof Γ (.mem x (A ⋒ B))
  | separate : Proof Γ (.mem x (A ⋒ B)) → Proof Γ (.conj (.mem x A) (.mem x B))
  | union : Proof Γ (.disj (.mem x A) (.mem x B)) → Proof Γ (.mem x (A ⋓ B))
  | casesOf : Proof Γ (.mem x (A ⋓ B)) → Proof Γ (.disj (.mem x A) (.mem x B))
  | negative : Proof Γ (.not (.mem x A)) → Proof Γ (.mem x (∼ₜ A))
  | exclude : Proof Γ (.mem x (∼ₜ A)) → Proof Γ (.not (.mem x A))
  | branch (x : D) (A : Ty D) : Proof Γ (.mem x (A ⋓ ∼ₜ A))
  | image (f : D → D) (h : ∀ z, A z → B (f z)) : Proof Γ (.mem x A) → Proof Γ (.mem (f x) B)
  | sub (h : A ⊑ B) : Proof Γ (.mem x A) → Proof Γ (.mem x B)
  | pack : Proof Γ (.mem x A) → Proof Γ (P x) → Proof Γ (.mem x (Formula.refine A P))
  | property : Proof Γ (.mem x (Formula.refine A P)) → Proof Γ (P x)
  | fold (F : Ty.Operator D) : Proof Γ (.mem x (F.step F.mu)) → Proof Γ (.mem x F.mu)
  | unfold (F : Ty.Operator D) : Proof Γ (.mem x F.mu) → Proof Γ (.mem x (F.step F.mu))
  | induct (F : Ty.Operator D) (P : D → Formula D) :
      Proof Γ (.all (F.step (Formula.refine F.mu P)) P) → Proof Γ (.all F.mu P)

def Valid (Γ : List (Formula D)) : Prop := ∀ p ∈ Γ, p.truth
theorem Valid.push {Γ : List (Formula D)} {p} (v : Valid Γ) (h : p.truth) : Valid (p :: Γ) := by
  intro q m
  rcases List.mem_cons.mp m with rfl | m
  · exact h
  · exact v q m

namespace Proof
variable {Γ : List (Formula D)} {p : Formula D}
def here : Proof (p :: Γ) p := .hyp List.mem_cons_self

theorem sound (d : Proof Γ p) (v : Valid Γ) : p.truth := by
  induction d with
  | hyp m => exact v _ m
  | elim _ ih => exact False.elim (ih v)
  | pair _ _ i j => exact ⟨i v, j v⟩
  | left _ i => exact (i v).1
  | right _ i => exact (i v).2
  | inl _ i => exact Or.inl (i v)
  | inr _ i => exact Or.inr (i v)
  | split _ _ _ i j k => exact Or.elim (i v) (fun a => j (v.push a)) (fun b => k (v.push b))
  | intro _ i => exact fun a => i (v.push a)
  | mp _ _ i j => exact (i v) (j v)
  | gen _ i => exact fun x a => i x (v.push a)
  | inst _ _ i j => exact (i v) _ (j v)
  | witness _ _ i j => exact Exists.intro _ ⟨i v,j v⟩
  | unpack _ _ i j =>
    obtain ⟨x,a,b⟩ := i v
    exact j x ((v.push (p := .mem x _) a).push b)
  | poly _ i => exact fun A => i A v
  | spec _ A i => exact (i v) A
  | refl | self => exact Eq.refl _
  | subst P _ _ i j => exact Eq.ndrec (motive := fun x => (P x).truth) (j v) (i v)
  | singleton _ i | separate _ i | union _ i | casesOf _ i | negative _ i | exclude _ i => exact i v
  | both _ _ i j | pack _ _ i j => exact ⟨i v,j v⟩
  | property _ i => exact (i v).2
  | branch x A => exact Classical.em (A x)
  | image _ h _ i => exact h _ (i v)
  | sub h _ i => exact h _ (i v)
  | fold F _ i => exact F.fold _ (i v)
  | unfold F _ i => exact F.unfold _ (i v)
  | induct F P _ i => exact F.induction (P := fun x => (P x).truth) (i v)

theorem check (d : Proof [] p) : p.truth := d.sound (by simp [Valid])
theorem consistent : ¬ Nonempty (Proof [] (Formula.absurd (D := D))) :=
  fun ⟨d⟩ => d.check
end Proof
end ProofSTT
