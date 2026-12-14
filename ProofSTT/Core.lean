import Std

/-! A common universe of observations for every Boolean operation. -/
namespace ProofSTT
universe u v
abbrev Ty (D : Type u) := D → Prop

namespace Ty
variable {D : Type u} {E : Type v}
def any : Ty D := fun _ => True
def empty : Ty D := fun _ => False
def one (a : D) : Ty D := fun x => x = a
def join (A B : Ty D) : Ty D := fun x => A x ∨ B x
def meet (A B : Ty D) : Ty D := fun x => A x ∧ B x
def neg (A : Ty D) : Ty D := fun x => ¬ A x
def sub (A B : Ty D) : Prop := ∀ x, A x → B x
scoped infix:50 " ⊑ " => ProofSTT.Ty.sub
scoped infixr:62 " ⋓ " => ProofSTT.Ty.join
scoped infixr:65 " ⋒ " => ProofSTT.Ty.meet
scoped prefix:75 "∼ₜ " => ProofSTT.Ty.neg

variable {A B C : Ty D}
theorem refl (A : Ty D) : A ⊑ A := fun _ => id
theorem trans (h : A ⊑ B) (k : B ⊑ C) : A ⊑ C := fun x a => k x (h x a)
theorem ext (h : A ⊑ B) (k : B ⊑ A) : A = B :=
  funext fun x => propext ⟨h x, k x⟩
theorem sub_iff_empty : A ⊑ B ↔ (A ⋒ ∼ₜ B) ⊑ empty := by
  classical
  simp [sub, meet, neg, empty]
theorem partition (A B : Ty D) : (A ⋒ B) ⋓ (A ⋒ ∼ₜ B) = A := by
  apply ext
  · exact fun _ h => h.elim And.left And.left
  · intro x a
    by_cases b : B x
    · exact .inl ⟨a,b⟩
    · exact .inr ⟨a,b⟩

/-- Extensional total functions and dependent pairs, over arbitrary Lean carriers. -/
def pi (A : Ty D) (B : D → Ty E) : Ty (D → E) := fun f => ∀ x, A x → B x (f x)
def sigma (A : Ty D) (B : D → Ty E) : Ty (D × E) := fun p => A p.1 ∧ B p.1 p.2
theorem pi_sub {P Q : D → Ty E} (dom : B ⊑ A) (cod : ∀ x, B x → P x ⊑ Q x) :
    pi A P ⊑ pi B Q := fun _ h x b => cod x b _ (h x (dom x b))
theorem pi_split (A B : Ty D) (P : D → Ty E) :
    pi (A ⋓ B) P = pi A P ⋒ pi B P := by
  apply ext
  · exact fun _ h => ⟨fun x a => h x (.inl a), fun x b => h x (.inr b)⟩
  · exact fun _ h x ab => ab.elim (h.1 x) (h.2 x)

/-- A least fixed point is usable as a recursive type only with a monotonicity proof. -/
structure Operator (D : Type u) where
  step : Ty D → Ty D
  mono : ∀ {A B}, A ⊑ B → step A ⊑ step B

namespace Operator
variable (F : Operator D)
def mu : Ty D := fun x => ∀ I : Ty D, F.step I ⊑ I → I x
theorem least {I : Ty D} (h : F.step I ⊑ I) : F.mu ⊑ I := fun _ m => m I h
theorem fold : F.step F.mu ⊑ F.mu :=
  fun x h _ c => c x (F.mono (F.least c) x h)
theorem unfold : F.mu ⊑ F.step F.mu := F.least (F.mono F.fold)
theorem fixed : F.step F.mu = F.mu := ext F.fold F.unfold
theorem induction {P : Ty D} (step : F.step (F.mu ⋒ P) ⊑ P) :
    F.mu ⊑ P :=
  have closed : F.step (F.mu ⋒ P) ⊑ F.mu ⋒ P :=
    fun x h => ⟨F.fold x (F.mono (fun _ a => a.1) x h), step x h⟩
  fun x m => (F.least closed x m).2
end Operator

theorem no_negative_fix [Nonempty D] (A : Ty D) : A ≠ ∼ₜ A := by
  obtain ⟨x⟩ := ‹Nonempty D›
  intro e
  have h : A x ↔ ¬A x := iff_of_eq (congrFun e x)
  exact (fun n => n (h.mpr n)) (fun a => h.mp a a)
end Ty
end ProofSTT
