import ProofSTT.Foundation.Omega.Logic

/-!
Derive the finite levels themselves inside the uniform algebra. Removing
a point changes exactly the box on its own level. No rank inspection
operation is present in the grammar.
-/
namespace ProofSTT.Foundation.Omega
open Ty
open Hierarchy (SetAt Domain)

def marker (i) := Obj.box i Ty.any

theorem inhabited (i) : ∃ v, carrier i v := by
  cases i with
  | zero => exact ⟨_,belongs (i := 0) Val.nil⟩
  | succ i => exact ⟨_,belongs (Hierarchy.box (i := i) Ty.empty)⟩

theorem mark_in (i) : carrier (i+1) (marker i) := belongs (Hierarchy.box _)

namespace Term
def changed (a : Term) := diff (box top) (box (neg a))
def peers (a : Term) := collect (squash (meet (changed (.var 0)) (changed a.up)))
def next (a : Term) := peers (changed a)
def region : Nat → Term
  | 0 => peers truth
  | i+1 => next (region i)

variable (ρ : Env) (a : Term) (v : Obj)

theorem eval_changed : eval ρ (changed a) v ↔
    ∃ i x, eval ρ a (embed i x) ∧ v = marker i := by
  change boxes (eval ρ top) v ∧ ¬boxes (∼ₜ eval ρ a) v ↔ _
  rw [eval_top]
  have miss (i) : boxes (∼ₜ eval ρ a) (marker i) ↔ ∀ x, ¬eval ρ a (embed i x) := by
    rw [marker,box_eq]
    constructor
    · exact fun h x => (congrFun h x).mp trivial
    · exact fun h => funext fun x => propext ⟨fun _ => h x,fun _ => trivial⟩
  constructor
  · rintro ⟨⟨i,rfl⟩,h⟩
    obtain ⟨x,k⟩ := Classical.not_forall.mp (mt (miss i).mpr h)
    exact ⟨i,x,Classical.byContradiction k,rfl⟩
  · rintro ⟨i,x,h,rfl⟩
    exact ⟨⟨i,rfl⟩,fun k => (miss i).mp k x h⟩

variable {ρ a}

theorem changed_one {i} {x : Domain i} (h : eval ρ a = one (embed i x)) :
    eval ρ (changed a) = one (marker i) := by
  funext v; apply propext; rw [eval_changed,h]
  constructor
  · rintro ⟨j,y,k,rfl⟩
    have d := unique (belongs y) (show carrier i (embed j y) from ⟨x,k⟩)
    exact congrArg marker d
  · rintro rfl; exact ⟨_,x,rfl,rfl⟩

theorem changed_level {i} (h : eval ρ a = carrier i) :
    eval ρ (changed a) = one (marker i) := by
  funext v; apply propext; rw [eval_changed,h]
  constructor
  · rintro ⟨j,y,k,rfl⟩; exact congrArg marker (unique (belongs y) k)
  · rintro rfl
    obtain ⟨_,x,rfl⟩ := inhabited i
    exact ⟨i,x,belongs _,rfl⟩

theorem peers_at {i} (h : eval ρ (changed a) = one (marker i)) :
    eval ρ (peers a) = carrier i := by
  funext x; apply propext; rw [peers,eval_collect,holds_squash]
  simp only [eval_meet,Ty.meet]
  constructor
  · rintro ⟨y,k,m⟩
    have r : eval (push (one x) ρ) (changed a.up) = one (marker i) := by
      rw [show changed a.up = (changed a).up from rfl,eval_up,h]
    rw [r] at m
    obtain ⟨j,z,p,u⟩ := (eval_changed ..).mp k
    have same := Obj.box.inj (u.symm.trans m)
    have e : j = i := same.1
    subst j; exact ⟨z,Eq.symm p⟩
  · rintro ⟨z,rfl⟩
    refine ⟨marker i,?_,?_⟩
    · exact (eval_changed ..).mpr ⟨i,z,rfl,rfl⟩
    · change eval (push _ _) (changed a).up _
      rw [eval_up,h]; rfl

theorem peers_one {i} {x : Domain i} (h : eval ρ a = one (embed i x)) :
    eval ρ (peers a) = carrier i := peers_at (changed_one h)

theorem next_level {i} (h : eval ρ a = carrier i) :
    eval ρ (next a) = carrier (i+1) :=
  peers_one (x := Hierarchy.box (i := i) any) (changed_level h)

theorem region_eq (ρ i) : eval ρ (region i) = carrier i := by
  induction i with
  | zero => exact peers_one (i := 0) (x := Val.nil) rfl
  | succ i ih => exact next_level ih

theorem valid_changed {a n} (s : valid n a) : valid n (changed a) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,s⟩

theorem valid_peers {a n} (s : valid n a) : valid n (peers a) := by
  simp [peers,collect,refineBy,select,squash,changed,top,truth,diff,valid,s]

theorem valid_region (i n) : valid n (region i) := by
  induction i with
  | zero => exact valid_peers rfl
  | succ i ih => exact valid_peers (valid_changed ih)

end Term
end ProofSTT.Foundation.Omega
