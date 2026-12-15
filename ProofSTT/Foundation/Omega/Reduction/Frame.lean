import ProofSTT.Foundation.Omega.Reduction.Structure

/-!
Categoricity, one layer at a time. Fullness uses arbitrary subsets,
including those that have no definition in the algebra.
-/
namespace ProofSTT.Foundation.Omega.Reduction
open Ty
open Hierarchy (Domain SetAt Tier)

def treeMap {α : Type} (f : Ty α → Obj) : Tier α → Obj
  | .box X => f X
  | .pair x y => .pair (treeMap f x) (treeMap f y)

theorem tree_frame {α : Type} {f : Ty α → Obj} {A : Subset}
    (h : Frame f (Atom ⋒ A)) (k : ∀ x y, A (.pair x y) ↔ A x ∧ A y) :
    Frame (treeMap f) A where
  inj := by
    intro x y e
    induction x generalizing y with
    | box X =>
      cases y with
      | box Y => rw [h.inj (show f X = f Y from e)]
      | pair =>
        have p := (h.into X).1
        rw [treeMap,treeMap] at e
        rw [e] at p; contradiction
    | pair a b l r =>
      cases y with
      | box Y =>
        have p := (h.into Y).1
        rw [treeMap,treeMap] at e
        rw [← e] at p; contradiction
      | pair =>
        obtain ⟨u,v⟩ := Obj.pair.inj e
        rw [l u,r v]
  into := by
    intro x
    induction x with
    | box X => exact (h.into X).2
    | pair x y l r => exact (k ..).mpr ⟨l,r⟩
  onto := by
    intro z m
    induction z with
    | pair x y l r =>
      obtain ⟨u,v⟩ := (k ..).mp m
      obtain ⟨a,rfl⟩ := l u
      obtain ⟨b,rfl⟩ := r v
      exact ⟨.pair a b,rfl⟩
    | _ =>
      obtain ⟨X,p⟩ := h.onto _ ⟨by exact trivial,m⟩
      exact ⟨.box X,p⟩

namespace Tower

variable {L : Layers} {E : Row} (m : Tower L E)

noncomputable def pick (i : Nat) (X : Subset) : Obj :=
  open Classical in
  if h : X ⊑ L i then Classical.choose (m.full i X h) else runtime .nil

theorem pick_eq {i X} (h : X ⊑ L i) : names L E i X = one (m.pick i X) := by
  rw [pick,dite_eq_left h]
  exact Classical.choose_spec (m.full i X h)

theorem picked {i X} (h : X ⊑ L i) :
    names L E i X (m.pick i X) := by rw [m.pick_eq h]; rfl

theorem pick_frame {i} {f : Domain i → Obj} (k : Frame f (L i)) :
    Frame (fun X => m.pick i (image f X)) (Atom ⋒ L (i+1)) where
  inj := by
    intro X Y e
    have u := (m.picked (k.image_in X)).2.2
    change m.pick i (image f X) = _ at e
    rw [e,(m.picked (k.image_in Y)).2.2] at u
    exact k.image_inj u.symm
  into := fun X =>
    let h := m.picked (k.image_in X)
    ⟨h.1,h.2.1⟩
  onto := by
    rintro z ⟨h,t⟩
    have u := m.bounded i z h t
    refine ⟨fun x => E z (f x),?_⟩
    rw [k.restore u]
    exact (show one (m.pick i (E z)) z by rw [← m.pick_eq u]; exact ⟨h,t,rfl⟩)

noncomputable def realize : (i : Nat) → Domain i → Obj
  | 0 => runtime
  | i+1 => treeMap (fun X => m.pick i (image (realize i) X))

theorem frame (i : Nat) : Frame (m.realize i) (L i) := by
  induction i with
  | zero =>
    rw [m.zero]
    exact ⟨runtime_inj,belongs (i := 0),fun _ h => h⟩
  | succ i ih => exact tree_frame (m.pick_frame ih) (m.pairs _)

noncomputable def permute : Obj → Obj
  | .base v h => .base v h
  | .box i X => m.pick i (image (m.realize i) X)
  | .pair x y => .pair (permute x) (permute y)

@[simp] theorem permute_runtime (v) : m.permute (runtime v) = runtime v := by
  cases v with
  | cons a b => rw [runtime,permute,permute_runtime a,permute_runtime b]
  | _ => rfl

@[simp] theorem permute_embed (i) (x) : m.permute (embed i x) = m.realize i x := by
  cases i with
  | zero => exact m.permute_runtime x
  | succ i =>
    change Tier (Domain i) at x
    induction x with
    | box => rfl
    | pair a b l r =>
      change Obj.pair (m.permute (embed (i+1) a)) (m.permute (embed (i+1) b)) = _
      rw [l,r]; rfl

theorem permute_box {i} (X : SetAt i) :
    names L E i (image (m.realize i) X) (m.permute (.box i X)) :=
  m.picked ((m.frame i).image_in X)

end Tower
end ProofSTT.Foundation.Omega.Reduction
