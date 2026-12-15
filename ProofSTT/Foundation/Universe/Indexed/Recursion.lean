import ProofSTT.Foundation.Universe.Indexed.Model

/-! Recursion on the restricted trees. Although the same graph as
the ordinary W recursor suffices, the step only needs to be total
for constructors whose children satisfy the index constraints. -/
namespace ProofSTT.Foundation.Universe.Indexed
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u

variable {ρ : Env.{u}} {x y a b c d p q t r s f g z : Term}
  {A B U : Subset.{u}} {v w l o : Obj.{u}} {i j k n : Nat}
  {B₁ P Q : Obj.{u} → Subset.{u}} {C : Obj.{u} → Obj.{u} → Subset.{u}}
  {L F G X Y : Obj.{u}} {S : W.Step.{u}}

def Ready (A : Subset.{u}) (B : Obj.{u} → Subset.{u}) (C : Obj.{u} → Obj.{u} → Subset.{u})
    (P : Obj.{u} → Subset.{u}) (S : W.Step.{u}) :=
  ∀ l f g, A l → children A B C l f → W.args (B l) f P g →
    ∃ y, S l f g = one y ∧ P (node l f) y

theorem total (d : ∀ a, A a → IsSmall (B₁ a)) (r : Ready A B₁ C P S) :
    W.Total (trees A B₁ C) P (W.result A B₁ S) := by
  intro t h
  apply induction _ h
  intro a f p q ih
  obtain ⟨g,e,k⟩ := W.branches (d a p) (forgetChildren q) ih
  rw [W.equation p (forgetChildren q) e]
  exact r a f g p q k

def Solves (A : Subset.{u}) (B : Obj.{u} → Subset.{u}) (C : Obj.{u} → Obj.{u} → Subset.{u})
    (S : W.Step.{u}) (Q : Obj.{u} → Subset.{u}) :=
  ∀ l f g, A l → children A B C l f → W.args (B l) f Q g → Q (node l f) = S l f g

theorem solves (d : ∀ a, A a → IsSmall (B₁ a)) (r : Ready A B₁ C P S) :
    Solves A B₁ C S (W.result A B₁ S) := by
  intro l f g p q k
  obtain ⟨v,e,_⟩ := W.branches (d l p) (forgetChildren q)
    (fun _ _ w => total d r _ (q.result w).2.1)
  have m : g = v := (congrFun e g).mp k
  exact W.equation p (forgetChildren q) (e.trans (congrArg one m.symm))

theorem unique (d : ∀ a, A a → IsSmall (B₁ a)) (r : Ready A B₁ C P S)
    (k : Solves A B₁ C S Q) (m : trees A B₁ C X) : Q X = W.result A B₁ S X := by
  apply induction _ m
  intro l f p q ih
  obtain ⟨v,e,_⟩ := W.branches (d l p) (forgetChildren q)
    (fun _ _ w => total d r _ (q.result w).2.1)
  have w : W.args (B₁ l) f (W.result A B₁ S) v := (congrFun e v).mpr rfl
  have t : W.args (B₁ l) f Q v := by
    apply w.weaken
    rintro b _ y ⟨z,u,h⟩
    exact ⟨z,u,(congrFun (ih b z u) y).mpr h⟩
  exact (k _ _ _ p q t).trans (W.equation p (forgetChildren q) e).symm

end ProofSTT.Foundation.Universe.Indexed
