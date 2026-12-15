import ProofSTT.Foundation.Recognizable
import ProofSTT.Foundation.Programs

/-!
The directed comparison orders divergence below a successful
computation, and any success below failure. This particular order
comes from testing divergence in every program context. Symmetric
comparison distinguishes the three effects.

A list destructor must traverse the tail before reading the head.
Consequently a failed traversal never exposes the components of an
improper list. The data clause below reflects this evaluation order.
-/
namespace ProofSTT.Foundation.Behavior
open Ty Execution

variable {x y z f g a b u v : Val} {σ τ : Env} {c d e : Cmd} {r s : Result}

abbrev Relation := Val → Val → Prop
def Sub (R S : Relation) := ∀ {a b}, R a b → S a b

def Out (R : Relation) : Result → Result → Prop
  | _, .error => True
  | .ok x, .ok y => R x y
  | .error, .ok _ => False

def Lift (R : Relation) (c d : Cmd) :=
  ∀ r, Ends c r → ∃ s, Ends d s ∧ Out R r s

def Proper := lists any

theorem proper_cons : Proper (.cons x y) ↔ Proper y :=
  ⟨fun h => ((listOp any).unfold _ h).elim (fun k => by cases k) And.right,
   fun h => lists.cons trivial h⟩

theorem cases_proper (h : Proper y) : y = .nil ∨ ∃ a b, y = .cons a b ∧ Proper b := by
  rcases (listOp any).unfold y h with k|k
  · exact .inl k
  · cases y <;> try contradiction
    exact .inr ⟨_,_,rfl,k.2⟩

theorem not_proper {v : Val} (k : callable v) : ¬ Proper v := by
  intro h; rcases cases_proper h with rfl|⟨a,b,rfl,_⟩ <;> exact k

def Cell (R : Relation) (x y : Val) :=
  ∀ a b, y = .cons a b → Proper b →
    ∃ h t, x = .cons h t ∧ Proper t ∧ R h a ∧ R t b

structure Step (R : Relation) (x y : Val) : Prop where
  shape : Cmd.isNil x = Cmd.isNil y
  cell : Cell R x y
  app : ∀ a, Lift R (.call x a) (.call y a)

def Simulation (R : Relation) := Sub R (Step R)

def Below (x y : Val) := ∃ R, Simulation R ∧ R x y
def Same (x y : Val) := Below x y ∧ Below y x

variable {R S : Relation}

theorem Out.mono (k : Sub R S) (p : Out R r s) : Out S r s := by
  cases r <;> cases s <;> first | trivial | contradiction | exact k p

theorem Lift.mono (k : Sub R S) (p : Lift R c d) : Lift S c d := by
  intro r t; obtain ⟨s,m,q⟩ := p _ t
  exact ⟨s,m,Out.mono k q⟩

theorem Step.mono (k : Sub R S) (p : Step R x y) : Step S x y := by
  refine ⟨p.shape,?_,fun a => (p.app a).mono k⟩
  intro a b e m
  obtain ⟨h,t,l,u,v,w⟩ := p.cell a b e m
  exact ⟨h,t,l,u,k v,k w⟩

theorem coinduct (h : Simulation R) : Sub R Below := fun t => ⟨R,h,t⟩

theorem unfold (h : Below x y) : Step Below x y := by
  obtain ⟨R,m,p⟩ := h
  exact (m p).mono (coinduct m)

theorem fold (h : Step Below x y) : Below x y :=
  coinduct (R := Step Below) (fun p => p.mono (fun k => unfold k)) h

theorem refl (x : Val) : Below x x := by
  apply coinduct (R := Eq) _ rfl
  rintro a _ rfl
  refine ⟨rfl,?_,?_⟩
  · rintro b c rfl h
    exact ⟨_,_,rfl,h,rfl,rfl⟩
  · intro b r k
    exact ⟨r,k,by cases r <;> first | rfl | trivial⟩

def Compose (R S : Relation) (x z : Val) := ∃ y, R x y ∧ S y z

theorem Lift.chain (l : Lift R c d) (m : Lift S d e) : Lift (Compose R S) c e := by
  intro r p
  obtain ⟨s,k,q⟩ := l r p
  obtain ⟨t,n,u⟩ := m s k
  refine ⟨t,n,?_⟩
  cases r <;> cases s <;> cases t <;> first | trivial | contradiction | exact ⟨_,q,u⟩

theorem trans (l : Below x y) (m : Below y z) : Below x z := by
  apply coinduct (R := Compose Below Below) _ ⟨_,l,m⟩
  rintro a c ⟨b,i,j⟩
  have p := unfold i
  have q := unfold j
  refine ⟨p.shape.trans q.shape,?_,fun x => (p.app x).chain (q.app x)⟩
  intro h t e d
  obtain ⟨h',t',k,w,o,r⟩ := q.cell _ _ e d
  obtain ⟨h'',t'',k',w',o',r'⟩ := p.cell _ _ k w
  exact ⟨_,_,k',w',⟨_,o',o⟩,⟨_,r',r⟩⟩

end ProofSTT.Foundation.Behavior
