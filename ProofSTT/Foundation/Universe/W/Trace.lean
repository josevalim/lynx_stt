import ProofSTT.Foundation.Universe.W.Tree

/-!
An extensional tree is determined by the labels at its finite paths.
This avoids any assumption that the tree has finite height or is
presented by a small Lean inductive family.
-/
namespace ProofSTT.Foundation.Universe.W
open Ty

universe u

def visit : Nat → Obj.{u} → Obj.{u} → Obj.{u} → Prop
  | 0, t, p, a => p = runtime .nil ∧ ∃ f, t = node a f
  | n+1, t, p, a =>
    ∃ c f b q s, t = node c f ∧ p = node b q ∧ applyTo f b s ∧ visit n s q a

def table (t : Obj.{u}) : Subset.{u} :=
  fun z => ∃ n p a, z = node p a ∧ visit n t p a

variable {A U : Subset.{u}} {B : Obj.{u} → Subset.{u}}
  {a b p f t x y z : Obj.{u}}

theorem nil_ne_node : runtime .nil ≠ node x y := node_atom.symm

@[simp] theorem label : table (node a f) (node (runtime .nil) x) ↔ x = a := by
  constructor
  · rintro ⟨n,p,d,e,k⟩
    obtain ⟨rfl,rfl⟩ := node_eq.mp e
    cases n with
    | zero =>
      obtain ⟨_,_,u⟩ := k; exact (node_eq.mp u).1.symm
    | succ n =>
      obtain ⟨_,_,_,_,_,_,e,_⟩ := k; exact (nil_ne_node e).elim
  · rintro rfl; exact ⟨0,_,_,rfl,rfl,f,rfl⟩

theorem child : table (node a f) (node (node b p) x) ↔
    ∃ y, applyTo f b y ∧ table y (node p x) := by
  constructor
  · rintro ⟨n,u,d,e,k⟩
    obtain ⟨rfl,rfl⟩ := node_eq.mp e
    cases n with
    | zero => exact (nil_ne_node k.1.symm).elim
    | succ n =>
      obtain ⟨c,g,i,q,s,h,j,l,m⟩ := k
      obtain ⟨rfl,rfl⟩ := node_eq.mp h
      obtain ⟨rfl,rfl⟩ := node_eq.mp j
      exact ⟨s,l,n,_,_,rfl,m⟩
  · rintro ⟨y,h,n,q,d,e,k⟩
    obtain ⟨rfl,rfl⟩ := node_eq.mp e
    exact ⟨n+1,_,_,rfl,_,_,_,_,_,rfl,rfl,h,k⟩

theorem bound (h : trees A B t) : table t ⊑ product (paths (unionAt A B)) A := by
  rintro _ ⟨n,p,d,rfl,k⟩
  apply at_node.mpr
  induction n generalizing p t with
  | zero =>
    obtain ⟨rfl,f,rfl⟩ := k
    exact ⟨paths_nil,(sup_iff.mp h).1⟩
  | succ n ih =>
    obtain ⟨c,f,b,q,s,rfl,rfl,l,m⟩ := k
    obtain ⟨u,v⟩ := sup_iff.mp h
    obtain ⟨b₁,h₁⟩ := v.result l
    obtain ⟨q₁,d₁⟩ := ih h₁ q m
    exact ⟨paths_cons ⟨_,u,b₁⟩ q₁,d₁⟩

private theorem agrees {g} (h : children A B a f) (k : children A B a g)
    (e : table (node a f) = table (node a g))
    (p : applyTo f b x) (q : applyTo g b y) : table x = table y := by
  have transfer {u v l r} (m : children A B a v)
      (d : table (node a u) = table (node a v))
      (s : applyTo u b l) (t : applyTo v b r) : table l ⊑ table r := by
    rintro z w
    obtain ⟨n,j,i,rfl,r₁⟩ := w
    have j := child.mp ((congrFun d _).mp (child.mpr ⟨_,s,n,j,i,rfl,r₁⟩))
    obtain ⟨_,p,k⟩ := j
    exact (m.det p t) ▸ k
  exact Ty.ext (transfer k e p q) (transfer h e.symm q p)

theorem table_inj (h : trees A B x) (k : trees A B y) (e : table x = table y) : x = y := by
  revert y
  apply induction _ h
  intro a f p q ih y t d
  obtain ⟨c,g,rfl,_,r⟩ := casesOf t
  have eq : a = c := label.mp ((congrFun d _).mp (label.mpr rfl))
  subst c
  apply congrArg (node a)
  apply maps.ext q r
  intro b m
  obtain ⟨u,g₁⟩ := q.2 b m
  obtain ⟨v,g₂⟩ := r.2 b m
  have s : applyTo f b u := (congrFun g₁ _).mpr rfl
  have w : applyTo g b v := (congrFun g₂ _).mpr rfl
  have z := ih b u s (r.result w).2 (agrees q r d s w)
  rw [g₁,g₂,z]

end ProofSTT.Foundation.Universe.W
