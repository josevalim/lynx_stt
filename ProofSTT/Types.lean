import ProofSTT.Machine

namespace ProofSTT
open Ty Cmd
abbrev VTy := Ty Val

def callable : VTy
  | .closure .. | .recList .. => True
  | _ => False

/-- Domain and range use the same carrier as the function itself. -/
def dep (A : VTy) (B : Val → VTy) : VTy :=
  fun f => callable f ∧ ∀ x, A x → (call f x).Has (B x)

def arr (A B : VTy) := dep A (fun _ => B)
scoped infixr:60 " ⇛ " => ProofSTT.arr

theorem arr_graph (A B : VTy) (f : Val) :
    (A ⇛ B) f ↔ callable f ∧
      ∀ g, Graph.Sample (fun x => (call f x).Runs) B g → Graph.arrow A B g := by
  rw [Graph.samples_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h x a
    obtain ⟨y,r,_⟩ := h x a
    exact ⟨⟨y,r⟩,fun _ => (h x a).result⟩
  · intro h x a
    obtain ⟨⟨y,r⟩,k⟩ := h x a
    exact ⟨y,r,k y r⟩

theorem dep_sub {A C : VTy} {B E : Val → VTy}
    (dom : C ⊑ A) (cod : ∀ x, C x → B x ⊑ E x) :
    dep A B ⊑ dep C E := fun _ h =>
  ⟨h.1,fun x c => (h.2 x (dom x c)).weaken (cod x c)⟩

theorem dep_split (A B : VTy) (P : Val → VTy) :
    dep (A ⋓ B) P = dep A P ⋒ dep B P := by
  apply Ty.ext
  · exact fun _ h => ⟨⟨h.1,fun x a => h.2 x (.inl a)⟩,⟨h.1,fun x b => h.2 x (.inr b)⟩⟩
  · exact fun _ h => ⟨h.1.1,fun x ab => ab.elim (h.1.2 x) (h.2.2 x)⟩

/-- Overlap means both postconditions on the very same result. -/
theorem overload (A C : VTy) (B E : Val → VTy) :
    dep A B ⋒ dep C E =
    dep (A ⋓ C) (fun x y => (A x → B x y) ∧ (C x → E x y)) := by
  apply Ty.ext
  · intro f h
    refine ⟨h.1.1,fun x u => ?_⟩
    have r : ∃ y, (call f x).Runs y := by
      rcases u with a | c
      · obtain ⟨y,r,_⟩ := h.1.2 x a
        exact ⟨y,r⟩
      · obtain ⟨y,r,_⟩ := h.2.2 x c
        exact ⟨y,r⟩
    obtain ⟨y,r⟩ := r
    exact ⟨y,r,fun a => (h.1.2 x a).result r,fun c => (h.2.2 x c).result r⟩
  · exact fun _ h =>
      ⟨⟨h.1,fun x a => (h.2 x (.inl a)).weaken (fun _ t => t.1 a)⟩,
       ⟨h.1,fun x c => (h.2 x (.inr c)).weaken (fun _ t => t.2 c)⟩⟩

/-- Dependent cons. The second component may depend on the first. -/
def cell (A : VTy) (B : Val → VTy) : VTy
  | .cons x y => A x ∧ B x y
  | _ => False

def listOp (A : VTy) : Operator Val where
  step X := one .nil ⋓ cell A (fun _ => X)
  mono := by
    intro X Y s v h
    rcases h with e | p
    · exact .inl e
    · right
      cases v <;> try contradiction
      exact ⟨p.1,s _ p.2⟩

def lists (A : VTy) := (listOp A).mu

namespace lists
variable {A B : VTy}
theorem nil (A : VTy) : lists A .nil := (listOp A).fold _ (.inl rfl)
theorem cons {x xs} (h : A x) (t : lists A xs) : lists A (.cons x xs) :=
  (listOp A).fold _ (.inr ⟨h,t⟩)
theorem induction {P : VTy} (z : P .nil)
    (s : ∀ x xs, A x → lists A xs → P xs → P (.cons x xs)) : lists A ⊑ P := by
  refine (listOp A).induction (P := P) ?_
  intro v h
  rcases h with e | p
  · exact (show v = .nil from e).symm ▸ z
  · cases v <;> try contradiction
    exact s _ _ p.1 p.2.1 p.2.2

theorem mono (h : A ⊑ B) : lists A ⊑ lists B :=
  induction (nil B) (fun x _ a _ ih => cons (h x a) ih)

def vec (A : VTy) : Nat → VTy
  | 0 => one .nil
  | n+1 => cell A (fun _ => vec A n)

theorem indexed (A : VTy) : lists A = fun v => ∃ n, vec A n v := by
  apply Ty.ext
  · apply induction
    · exact ⟨0,rfl⟩
    · rintro x xs a _ ⟨n,h⟩
      exact ⟨n+1,a,h⟩
  · rintro v ⟨n,h⟩
    induction n generalizing v with
    | zero => exact (show v = .nil from h).symm ▸ nil A
    | succ n ih =>
      cases v <;> try contradiction
      exact cons h.1 (ih _ h.2)
end lists
end ProofSTT
