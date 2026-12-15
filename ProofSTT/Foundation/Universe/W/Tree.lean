import ProofSTT.Foundation.Universe.W.Size

/-! W A B = μ X. Σ a:A. Π b:B(a). X, using graph functions. -/
namespace ProofSTT.Foundation.Universe

open Ty
universe u

variable {A C : Subset.{u}} {B E : Obj.{u} → Subset.{u}} {x y z f : Obj.{u}}

theorem maps.has (h : maps A B f) (p : A x) : ∃ y, applyTo f x y := by
  obtain ⟨y,e⟩ := h.2 x p
  exact ⟨y,(congrFun e y).mpr rfl⟩

theorem maps.det (h : maps A B f) (p : applyTo f x y) (q : applyTo f x z) : y = z := by
  obtain ⟨v,e⟩ := h.2 _ (h.result p).1
  exact Eq.trans ((congrFun e y).mp p) (Eq.symm ((congrFun e z).mp q))

theorem maps.retype (h : maps A B f)
    (k : ∀ x y, applyTo f x y → E x y) : maps A E f := by
  refine ⟨power_iff.mpr ⟨h.code,?_⟩,h.2⟩
  intro z q
  obtain ⟨x,y,rfl,a,_⟩ := sums_iff.mp (h.typed z q)
  exact sums_at.mpr ⟨a,k x y q⟩

namespace W

def step (A : Subset.{u}) (B : Obj.{u} → Subset.{u}) (X : Subset.{u}) :=
  sums A fun a => maps (B a) (fun _ => X)

theorem step_mono (A : Subset.{u}) (B : Obj.{u} → Subset.{u}) {X Y} (p : X ⊑ Y) :
    step A B X ⊑ step A B Y := by
  intro t h
  obtain ⟨a,f,rfl,k,g⟩ := sums_iff.mp h
  exact sums_at.mpr ⟨k,g.weaken (fun _ _ => p)⟩

def op (A : Subset.{u}) (B : Obj.{u} → Subset.{u}) : Operator Obj.{u} :=
  ⟨step A B,step_mono A B⟩

def trees (A : Subset.{u}) (B : Obj.{u} → Subset.{u}) := (op A B).mu

abbrev children (A : Subset.{u}) (B : Obj.{u} → Subset.{u}) (a : Obj.{u}) :=
  maps (B a) (fun _ => trees A B)

theorem sup {a} (p : A a) (q : children A B a f) : trees A B (node a f) :=
  (op A B).fold _ (sums_at.mpr ⟨p,q⟩)

theorem casesOf (h : trees A B z) :
    ∃ a f, z = node a f ∧ A a ∧ children A B a f :=
  sums_iff.mp ((op A B).unfold _ h)

@[simp] theorem sup_iff {a} : trees A B (node a f) ↔ A a ∧ children A B a f :=
  ⟨fun h => sums_at.mp ((op A B).unfold _ h),fun h => sup h.1 h.2⟩

/-- The induction hypothesis covers every branch, with no bound on
the number of immediate children. -/
theorem induction {P : Obj.{u} → Prop}
    (k : ∀ a f, A a → children A B a f → (∀ b t, applyTo f b t → P t) → P (node a f))
    (h : trees A B z) : P z := by
  apply (op A B).induction (P := P) _ z h
  intro t p
  obtain ⟨a,f,rfl,d,g⟩ := sums_iff.mp p
  exact k a f d (g.weaken (fun _ _ _ l => l.1)) (fun _ _ u => (g.result u).2.2)

end W
end ProofSTT.Foundation.Universe
