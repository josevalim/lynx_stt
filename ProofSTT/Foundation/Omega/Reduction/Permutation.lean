import ProofSTT.Foundation.Omega.Reduction.Frame

/-!
Changing the presentation changes the labels on the abstract leaves.
It fixes every executable value and acts componentwise on pairs.
-/
namespace ProofSTT.Foundation.Omega.Reduction
open Ty

structure Symmetry (p : Obj → Obj) : Prop where
  inj : Function.Injective p
  onto : Function.Surjective p
  runtime : ∀ v, p (Omega.runtime v) = Omega.runtime v
  pair : ∀ x y, p (.pair x y) = .pair (p x) (p y)

def pull (p : Obj → Obj) (A : Subset) : Subset := fun x => A (p x)
def boxFor (L : Layers) (E : Row) (A : Subset) : Subset :=
  fun z => ∃ i, names L E i (L i ⋒ A) z

theorem standard_box (A) : boxFor carrier contents A = boxes A := by
  funext z; apply propext
  apply exists_congr; intro i
  rw [standard_names (i := i) (X := carrier i ⋒ A) (fun _ m => m.1)]
  have k : slice i (carrier i ⋒ A) = slice i A :=
    funext fun _ => propext (and_iff_right (belongs _))
  rw [k]; rfl

namespace Tower
variable {L : Layers} {E : Row} (m : Tower L E)

theorem atom_iff (z) : Atom (m.permute z) ↔ Atom z := by
  cases z with
  | base | pair => rfl
  | box i X => exact ⟨fun _ => trivial,fun _ => (m.permute_box X).1⟩

theorem inject_atoms {x y} (a : Atom x) (b : Atom y) (e : m.permute x = m.permute y) : x = y := by
  obtain ⟨i,u,rfl⟩ := atom_has_level a
  obtain ⟨j,v,rfl⟩ := atom_has_level b
  rw [permute_embed,permute_embed] at e
  have t := (m.frame j).into v
  rw [← e] at t
  obtain rfl := m.unique _ _ _ ((m.frame i).into u) t
  rw [(m.frame i).inj e]

theorem inj : Function.Injective m.permute := by
  intro x y e
  induction x generalizing y with
  | pair a b l r =>
    have k : ¬Atom y := fun h =>
      (show ¬Atom (m.permute (.pair a b)) from id) (e.symm ▸ (m.atom_iff y).mpr h)
    cases y with
    | pair =>
      obtain ⟨u,v⟩ := Obj.pair.inj e
      rw [l u,r v]
    | _ => exact False.elim (k trivial)
  | _ =>
    refine m.inject_atoms trivial ((m.atom_iff y).mp ?_) e
    rw [← e,m.atom_iff]; trivial

theorem onto_atom {z} (a : Atom z) : ∃ v, m.permute v = z := by
  obtain ⟨i,u⟩ := m.covers z a
  obtain ⟨x,rfl⟩ := (m.frame i).onto _ u
  exact ⟨_,m.permute_embed ..⟩

theorem onto : Function.Surjective m.permute := by
  intro z
  induction z with
  | pair a b l r =>
    obtain ⟨x,rfl⟩ := l
    obtain ⟨y,rfl⟩ := r
    exact ⟨.pair x y,rfl⟩
  | _ => exact m.onto_atom trivial

theorem symmetry : Symmetry m.permute :=
  ⟨m.inj,m.onto,m.permute_runtime,fun _ _ => rfl⟩

theorem region (i : Nat) : pull m.permute (L i) = carrier i := by
  funext v; apply propext
  constructor
  · intro h
    obtain ⟨x,k⟩ := (m.frame i).onto _ h
    exact ⟨x,m.inj (k.trans (m.permute_embed i x).symm)⟩
  · rintro ⟨x,rfl⟩; rw [pull,m.permute_embed]; exact (m.frame i).into _

theorem slice_image (i : Nat) (A : Subset) :
    image (m.realize i) (slice i (pull m.permute A)) = L i ⋒ A := by
  have k := (m.frame i).restore (X := L i ⋒ A) (fun _ u => u.1)
  have e : slice i (pull m.permute A) = (fun x => (L i ⋒ A) (m.realize i x)) := by
    funext x; simp [slice,pull,permute_embed,Ty.meet,(m.frame i).into x]
  rw [e,k]

theorem representation (A : Subset) :
    pull m.permute (boxFor L E A) = boxes (pull m.permute A) := by
  funext v; apply propext
  apply exists_congr; intro i
  rw [← m.slice_image, m.pick_eq ((m.frame i).image_in _)]
  exact ⟨fun e => m.inj e,by rintro rfl; rfl⟩

end Tower
end ProofSTT.Foundation.Omega.Reduction
