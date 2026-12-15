import ProofSTT.Foundation.Universe.Check.Tree

/-! Indexed strictly positive families. Each recursive position carries
an additional restriction on its child. It is fixed before the
recursive variable is introduced. -/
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

def layer (A : Subset.{u}) (B : Obj.{u} → Subset.{u}) (C : Obj.{u} → Obj.{u} → Subset.{u})
    (T : Subset.{u}) := sums A fun l => maps (B l) fun i => T ⋒ C l i

theorem mono (A : Subset.{u}) (B : Obj.{u} → Subset.{u}) (C : Obj.{u} → Obj.{u} → Subset.{u})
    {T U} (p : T ⊑ U) : layer A B C T ⊑ layer A B C U := by
  intro t h
  obtain ⟨l,f,rfl,k,g⟩ := sums_iff.mp h
  exact sums_at.mpr ⟨k,g.weaken (fun _ _ y h => ⟨p y h.1,h.2⟩)⟩

def op (A : Subset.{u}) (B : Obj.{u} → Subset.{u}) (C : Obj.{u} → Obj.{u} → Subset.{u}) :
    Operator Obj.{u} := ⟨layer A B C,mono A B C⟩

def trees (A : Subset.{u}) (B : Obj.{u} → Subset.{u}) (C : Obj.{u} → Obj.{u} → Subset.{u}) :=
  (op A B C).mu

abbrev children (A : Subset.{u}) (B : Obj.{u} → Subset.{u}) (C : Obj.{u} → Obj.{u} → Subset.{u})
    (l : Obj.{u}) := maps (B l) fun i => trees A B C ⋒ C l i

theorem sup (k : A L) (q : children A B₁ C L F) :
    trees A B₁ C (node L F) := (op ..).fold _ (sums_at.mpr ⟨k,q⟩)

theorem casesOf (h : trees A B₁ C X) :
    ∃ l f, X = node l f ∧ A l ∧ children A B₁ C l f :=
  sums_iff.mp ((op A B₁ C).unfold _ h)

@[simp] theorem sup_iff : trees A B₁ C (node L F) ↔ A L ∧ children A B₁ C L F :=
  ⟨fun h => sums_at.mp ((op A B₁ C).unfold _ h),fun h => sup h.1 h.2⟩

theorem induction {M : Obj.{u} → Prop}
    (k : ∀ l f, A l → children A B₁ C l f → (∀ b t, applyTo f b t → M t) → M (node l f))
    (h : trees A B₁ C X) : M X := by
  apply (op A B₁ C).induction (P := M) _ X h
  intro t p
  obtain ⟨a,f,rfl,d,g⟩ := sums_iff.mp p
  exact k a f d (g.weaken (fun _ _ _ l => ⟨l.1.1,l.2⟩)) (fun _ _ u => (g.result u).2.1.2)

theorem forget : trees A B₁ C ⊑ W.trees A B₁ := by
  intro t h
  apply induction _ h
  intro _ _ k q ih
  exact W.sup k (q.retype ih)

theorem forgetChildren (k : children A B₁ C L F) : W.children A B₁ L F :=
  k.weaken fun _ _ _ m => forget _ m.1

theorem formation (c : Closed U) (l : InU U A)
    (d : ∀ a, A a → InU U (B₁ a)) : InU U (trees A B₁ C) := c.down (c.w l d) forget

theorem unrestricted (A : Subset.{u}) (B : Obj.{u} → Subset.{u}) :
    trees A B (fun _ _ => any) = W.trees A B := by
  apply Ty.ext forget
  intro t h
  apply W.induction _ h
  intro _ _ k q ih
  exact sup k (q.retype (fun b t p => ⟨ih b t p,trivial⟩))

end ProofSTT.Foundation.Universe.Indexed
