import ProofSTT.Foundation.Universe.W.Closure

/-!
The computation relation of structural recursion. The step body gets
the label a, the children f and the graph g of recursive results. No
order on the branches is needed.
-/
namespace ProofSTT.Foundation.Universe.W
open Ty

universe u

abbrev Step := Obj.{u} → Obj.{u} → Obj.{u} → Subset.{u}

/-- g(b) belongs to the fiber over f(b). -/
def args (D : Subset.{u}) (f : Obj.{u}) (P : Obj.{u} → Subset.{u}) :=
  maps D fun b => unionAt (applyTo f b) P

def plane (A : Subset.{u}) (B : Obj.{u} → Subset.{u}) (s : Step.{u}) (R : Subset.{u}) :=
  unionAt A fun a => unionAt (children A B a) fun f =>
    unionAt (args (B a) f (fiber R)) fun g => product (one (node a f)) (s a f g)

variable {A : Subset.{u}} {B : Obj.{u} → Subset.{u}} {s : Step.{u}}
  {a f g x y z : Obj.{u}} {P : Obj.{u} → Subset.{u}} {R T : Subset.{u}}

theorem plane_iff : plane A B s R z ↔
    ∃ a f g y, A a ∧ children A B a f ∧ args (B a) f (fiber R) g ∧
      z = node (node a f) y ∧ s a f g y := by
  constructor
  · rintro ⟨a,p,f,q,g,r,_,y,rfl,rfl,k⟩; exact ⟨a,f,g,y,p,q,r,rfl,k⟩
  · rintro ⟨a,f,g,y,p,q,r,rfl,k⟩; exact ⟨a,p,f,q,g,r,_,_,rfl,rfl,k⟩

theorem plane_mono (A : Subset.{u}) (B : Obj.{u} → Subset.{u}) (s : Step.{u})
    (h : R ⊑ T) : plane A B s R ⊑ plane A B s T := by
  rintro z ⟨a,p,f,q,g,r,k⟩
  refine ⟨a,p,f,q,g,r.weaken ?_,k⟩
  rintro b _ y ⟨x,e,d⟩
  exact ⟨x,e,h _ d⟩

def computeOp (A : Subset.{u}) (B : Obj.{u} → Subset.{u}) (s : Step.{u}) :
    Operator Obj.{u} := ⟨plane A B s,plane_mono A B s⟩

def relation (A : Subset.{u}) (B : Obj.{u} → Subset.{u}) (s : Step.{u}) :=
  (computeOp A B s).mu

def result (A : Subset.{u}) (B : Obj.{u} → Subset.{u}) (s : Step.{u}) :=
  fiber (relation A B s)

theorem compute (p : A a) (q : children A B a f) :
    result A B s (node a f) = unionAt (args (B a) f (result A B s)) (s a f) := by
  apply Ty.ext
  · intro y k
    obtain ⟨c,l,g,v,_,_,r,e,d⟩ := plane_iff.mp ((computeOp A B s).unfold _ k)
    obtain ⟨m,rfl⟩ := node_eq.mp e
    obtain ⟨rfl,rfl⟩ := node_eq.mp m
    exact ⟨g,r,d⟩
  · rintro y ⟨g,r,k⟩
    exact (computeOp A B s).fold _ (plane_iff.mpr ⟨a,f,g,y,p,q,r,rfl,k⟩)

theorem equation (p : A a) (q : children A B a f)
    (r : args (B a) f (result A B s) = one g) :
    result A B s (node a f) = s a f g := by
  rw [compute p q,r]
  funext v; simp [unionAt,one]

/-- Typing obligation for a dependent recursor. -/
def Ready (A : Subset.{u}) (B P : Obj.{u} → Subset.{u}) (s : Step.{u}) :=
  ∀ a f g, A a → children A B a f → args (B a) f P g →
    ∃ y, s a f g = one y ∧ P (node a f) y

def Total (D : Subset.{u}) (P R : Obj.{u} → Subset.{u}) :=
  ∀ x, D x → ∃ y, R x = one y ∧ P x y

theorem output (k : Total (trees A B) P (result A B s)) : relation A B s ⊑ sums (trees A B) P := by
  intro z h
  obtain ⟨a,f,g,y,p,q,_,rfl,_⟩ := plane_iff.mp ((computeOp A B s).unfold _ h)
  obtain ⟨v,e,m⟩ := k _ (sup p q)
  have d : y = v := (congrFun e y).mp h
  exact sums_at.mpr ⟨sup p q,d.symm ▸ m⟩

end ProofSTT.Foundation.Universe.W
