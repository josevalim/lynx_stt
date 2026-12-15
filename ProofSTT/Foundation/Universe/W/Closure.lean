import ProofSTT.Foundation.Universe.W.Trace

/-!
Arbitrary-branching inductive trees belong to the same universe as
the labels and branching types. This follows from the original closure
conditions. No extra W-closure condition is imposed on the model.
-/
namespace ProofSTT.Foundation.Universe
open Ty

universe u

variable {A U : Subset.{u}} {B : Obj.{u} → Subset.{u}}
  (c : Closed U) (l : InU U A) (d : ∀ a, A a → InU U (B a))

include c l d

theorem W.points {t} (h : W.trees A B t) : InU U (one t) := by
  apply W.induction (P := fun y => InU U (one y)) _ h
  intro a f p q ih
  have k := d a p
  have m : InU U (unionAt (B a) (applyTo f)) := by
    apply c.union k
    intro b s
    obtain ⟨y,e⟩ := q.2 b s
    rw [e]
    exact ih b y ((congrFun e y).mpr rfl)
  have r : maps (B a) (fun _ => unionAt (B a) (applyTo f)) f :=
    q.retype (fun b _ e => ⟨b,(q.result e).1,e⟩)
  have w := c.pi (B := fun _ => unionAt (B a) (applyTo f)) k (fun _ _ => m)
  exact c.point (c.prod l w) (at_node.mpr ⟨p,r⟩)

theorem Closed.w : InU U (W.trees A B) := by
  have e := c.pow (c.prod (W.paths_in c (c.union l d)) l)
  apply c.cover e (fun _ h => W.points c l d h) (fun t x => boxes (W.table t) x)
  · intro t h
    have r := W.bound h
    have s := (c.prod (W.paths_in c (c.union l d)) l).small.sub r
    exact ⟨_,⟨_,r,s.witness⟩,s.witness⟩
  · intro x y _ p q m n
    exact W.table_inj p q (box_ext m n)

omit c l d in
theorem IsSmall.w (s : IsSmall A) (k : ∀ a, A a → IsSmall (B a)) :
    IsSmall (W.trees A B) :=
  (codes_closed.w (inU_codes.mpr s) (fun a p => inU_codes.mpr (k a p))).small

end ProofSTT.Foundation.Universe
