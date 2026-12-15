import ProofSTT.Foundation.Universe.Size.Edges

/-!
A label distinguishes the three constructors at the root and records
the payload of a leaf. Reading labels along finite paths captures even
trees of transfinite rank. No bound on a path length is assumed.
-/
namespace ProofSTT.Foundation.Universe.Size
open Ty
universe u

variable {A D S : Subset.{u}} {x y z p d l : Obj.{u}}

def Label (x l : Obj.{u}) :=
  (∃ v h, x = atom v h ∧ l = runtime (.cons .nil v)) ∨
  (∃ a b, x = node a b ∧ l = runtime .nil) ∨ (codes x ∧ l = runtime token)

theorem Label.exists (x : Obj.{u}) : ∃ l, Label x l := by
  induction x using structural with
  | l a h => exact ⟨_,.inl ⟨a,h,rfl,rfl⟩⟩
  | p a b => exact ⟨_,.inr (.inl ⟨a,b,rfl,rfl⟩)⟩
  | g I f => exact ⟨_,.inr (.inr ⟨⟨_,isGroup f⟩,rfl⟩)⟩

theorem Label.leaf {v} (h : Omega.leaf v) (k : Label x (runtime (.cons .nil v))) :
    x = atom v h := by
  rcases k with ⟨w,_,rfl,e⟩|⟨_,_,_,e⟩|⟨_,e⟩
  · obtain rfl := (Val.cons.inj (runtime_inj e)).2
    rfl
  · cases runtime_inj e
  · cases runtime_inj e

theorem Label.pair (k : Label x (runtime .nil)) : ∃ a b, x = node a b := by
  rcases k with ⟨_,_,_,e⟩|⟨a,b,e,_⟩|⟨_,e⟩
  · cases runtime_inj e
  · exact ⟨a,b,e⟩
  · cases runtime_inj e

theorem Label.group (k : Label x (runtime token)) : codes x := by
  rcases k with ⟨_,_,_,e⟩|⟨_,_,_,e⟩|⟨p,_⟩
  · cases runtime_inj e
  · cases runtime_inj e
  · exact p

inductive Trace (D : Subset.{u}) : Obj.{u} → Obj.{u} → Obj.{u} → Prop
  | here {x l : Obj.{u}} : Label x l → Trace D x (runtime .nil) l
  | step {x d y p l : Obj.{u}} : Edge D x d y → Trace D y p l → Trace D x (node d p) l

theorem Trace.root : Trace D x (runtime .nil) l ↔ Label x l := by
  refine ⟨fun p => ?_,Trace.here⟩
  generalize e : runtime .nil = z at p
  cases p with
  | here h => exact h
  | step => exact (atom_node e).elim

theorem Trace.child : Trace D x (node d p) l ↔ ∃ y, Edge D x d y ∧ Trace D y p l := by
  refine ⟨fun k => ?_,by rintro ⟨_,h,t⟩; exact .step h t⟩
  generalize e : node d p = z at k
  cases k with
  | here => exact (node_atom e).elim
  | step h t => obtain ⟨rfl,rfl⟩ := node_eq.mp e; exact ⟨_,h,t⟩

def space (D : Subset.{u}) := product (W.paths (D ⋓ spread any)) (spread any)

def table (D : Subset.{u}) (x : Obj.{u}) : Subset.{u} :=
  fun z => ∃ p l, z = node p l ∧ Trace D x p l

theorem table_at : table D x (node p l) ↔ Trace D x p l := by
  refine ⟨?_,fun h => ⟨_,_,rfl,h⟩⟩
  rintro ⟨_,_,e,k⟩; obtain ⟨rfl,rfl⟩ := node_eq.mp e; exact k

theorem table_bound (D : Subset.{u}) (x : Obj.{u}) : table D x ⊑ space D := by
  rintro _ ⟨p,l,rfl,t⟩
  apply at_node.mpr
  induction t with
  | here k =>
    refine ⟨W.paths_nil,?_⟩
    rcases k with ⟨_,_,_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,rfl⟩ <;> exact ⟨_,trivial,rfl⟩
  | step h _ ih => exact ⟨W.paths_cons h.symbol ih.1,ih.2⟩

theorem space_in {U : Subset.{u}} (c : Closed U) (t : InU U D) : InU U (space D) :=
  c.prod (W.paths_in c (c.join t c.base)) c.base

theorem space_small (h : IsSmall D) : IsSmall (space D) :=
  (space_in codes_closed (inU_codes.mpr h)).small

end ProofSTT.Foundation.Universe.Size
