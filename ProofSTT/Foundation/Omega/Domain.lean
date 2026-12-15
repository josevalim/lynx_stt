import ProofSTT.Foundation.Hierarchy.Domain

/-!
A separate limit experiment. Take every finite domain, preserving its
pairs, and allow mixed pairs too. An object contains no set of objects
at the limit. Each set leaf names a subset of a *finite* domain.
-/
namespace ProofSTT.Foundation.Omega
open Ty
open Hierarchy (Domain SetAt Tier)

def leaf : Val → Prop
  | .cons _ _ => False
  | _ => True

inductive Obj where
  | base (v : Val) (h : leaf v)
  | box (i : Nat) (X : SetAt i)
  | pair (x y : Obj)

abbrev Subset := Ty Obj

def runtime : Val → Obj
  | .cons a b => .pair (runtime a) (runtime b)
  | .nil => .base .nil trivial
  | .atom a => .base (.atom a) trivial
  | .closure a b => .base (.closure a b) trivial
  | .recList x a b => .base (.recList x a b) trivial

def erase : Obj → Val
  | .base v _ => v
  | .box _ _ => .nil
  | .pair a b => .cons (erase a) (erase b)

@[simp] theorem erase_runtime (v : Val) : erase (runtime v) = v := by
  cases v with
  | cons a b => rw [runtime,erase,erase_runtime a,erase_runtime b]
  | _ => rfl

theorem runtime_inj : Function.Injective runtime := by
  intro x y e
  simpa only [erase_runtime] using congrArg erase e

def tree {i} : Tier (Domain i) → Obj
  | .box X => .box i X
  | .pair a b => .pair (tree a) (tree b)

theorem tree_inj {i} {x y : Tier (Domain i)} (h : tree x = tree y) : x = y := by
  induction x generalizing y with
  | box X =>
    cases y with
    | pair => contradiction
    | box Y =>
      have e : X = Y := eq_of_heq (Obj.box.inj h).2
      rw [e]
  | pair a b l r =>
    cases y with
    | box => contradiction
    | pair x y =>
      obtain ⟨p,q⟩ := Obj.pair.inj h
      rw [l p,r q]

def embed : (i : Nat) → Domain i → Obj
  | 0 => runtime
  | _+1 => tree

theorem injective (i) : Function.Injective (embed i) := by
  cases i with
  | zero => exact runtime_inj
  | succ => exact fun _ _ h => tree_inj h

@[simp] theorem embed_eq {i} {x y : Domain i} : embed i x = embed i y ↔ x = y :=
  ⟨fun h => injective _ h,congrArg (embed i)⟩

@[simp] theorem embed_pair (i) (x y : Domain i) :
    embed i (Hierarchy.node i x y) = .pair (embed i x) (embed i y) := by cases i <;> rfl

@[simp] theorem embed_box {i} (X : SetAt i) : embed (i+1) (Hierarchy.box X) = .box i X := rfl

def height : Obj → Nat
  | .base _ _ => 0
  | .box i _ => i+1
  | .pair a b => max (height a) (height b)

@[simp] theorem height_runtime (v : Val) : height (runtime v) = 0 := by
  cases v with
  | cons a b => rw [runtime,height,height_runtime a,height_runtime b]; rfl
  | _ => rfl

@[simp] theorem height_embed (i) (x : Domain i) : height (embed i x) = i := by
  cases i with
  | zero => exact height_runtime x
  | succ i =>
    change Tier (Domain i) at x
    induction x with
    | box => rfl
    | pair a b l r =>
      change max (height (embed (i+1) a)) (height (embed (i+1) b)) = _
      rw [l,r,Nat.max_self]

def carrier (i : Nat) : Subset := fun v => ∃ x, v = embed i x
def spread {i} (X : SetAt i) : Subset := fun v => ∃ x, X x ∧ v = embed i x
def slice (i : Nat) (A : Subset) : SetAt i := fun x => A (embed i x)

theorem belongs {i} (x : Domain i) : carrier i (embed i x) := ⟨x,rfl⟩
theorem level {v i} (h : carrier i v) : height v = i := by
  obtain ⟨x,rfl⟩ := h; exact height_embed i x

theorem unique {v i j} (h : carrier i v) (k : carrier j v) : i = j :=
  (level h).symm.trans (level k)

@[simp] theorem slice_spread {i} (X : SetAt i) : slice i (spread X) = X := by
  funext x; simp [slice,spread]

theorem spread_one {i} (x : Domain i) : spread (i := i) (one x) = one (embed i x) := by
  funext v; simp [spread,one]

theorem spread_in {i} (X : SetAt i) : spread X ⊑ carrier i :=
  fun _ ⟨x,_,e⟩ => ⟨x,e⟩

theorem spread_slice {i} {A : Subset} (h : A ⊑ carrier i) : spread (slice i A) = A := by
  funext v; apply propext
  constructor
  · rintro ⟨x,k,rfl⟩; exact k
  · intro p
    obtain ⟨x,rfl⟩ := h v p
    exact ⟨x,p,rfl⟩

def contents : Obj → Subset
  | .box _ X => spread X
  | _ => Ty.empty

theorem lower {x y} (h : contents y x) : height x < height y := by
  cases y with
  | box i X =>
    obtain ⟨x,_,rfl⟩ := h
    rw [height_embed,height]; exact Nat.lt_succ_self _
  | _ => contradiction

theorem no_self (x) : ¬contents x x := fun h => Nat.lt_irrefl _ (lower h)

theorem founded : WellFounded (fun x y => contents y x) :=
  Subrelation.wf (@lower) (measure height).wf

/-- Pointwise lifting has one box per rank. It cannot box a subset
of the limit as a single value at the limit. -/
def boxes (A : Subset) : Subset := fun z => ∃ i, z = Obj.box i (slice i A)

theorem box_eq {i} (X : SetAt i) (A : Subset) :
    boxes A (.box i X) ↔ X = slice i A := by
  constructor
  · rintro ⟨j,h⟩
    obtain rfl := (Obj.box.inj h).1
    exact eq_of_heq (Obj.box.inj h).2
  · rintro rfl; exact ⟨_,rfl⟩

theorem slice_boxes (i) (A : Subset) :
    slice (i+1) (boxes A) = one (Hierarchy.box (slice i A)) := by
  funext x
  change Tier (Domain i) at x
  cases x with
  | box X => exact propext ((box_eq X A).trans (Tier.box.injEq ..).to_iff.symm)
  | pair a b =>
    change boxes A (.pair _ _) = (Tier.pair a b = Tier.box _)
    exact propext ⟨fun ⟨_,h⟩ => Obj.noConfusion h,fun h => nomatch h⟩

theorem no_universal_box : ¬∃ f : Subset → Obj, ∀ A, contents (f A) = A := by
  rintro ⟨f,h⟩
  let A : Subset := fun x => x = x
  have p : contents (f A) (f A) := by rw [h]
  exact no_self _ p

end ProofSTT.Foundation.Omega
