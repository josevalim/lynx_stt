import ProofSTT.Foundation.Universe.Numbers

/-!
A countably branching tree whose immediate children have every finite
height. A finite path distinguishes any two of these children. There
is no finite approximation containing the whole tree.
-/
namespace ProofSTT.Foundation.Universe.W.Fan

open Ty
universe u

noncomputable section

def label := runtime.{u} (.atom "branch")
def labels : Subset.{u} := one (num 0) ⋓ one label
def slots (a : Obj.{u}) : Subset.{u} := fun x => a = label ∧ numerals x

theorem labels_in {U : Subset.{u}} (c : Closed U) : InU U labels :=
  c.join (c.point c.num (num_in 0)) (c.point c.base ⟨_,trivial,rfl⟩)

theorem slots_in {U : Subset.{u}} (c : Closed U) (x) : InU U (slots x) :=
  c.down c.num (fun _ a => a.2)

theorem label_ne : num.{u} 0 ≠ label := by simp [num_zero,label]
@[simp] theorem slots_leaf : slots.{u} (num 0) = Ty.empty :=
  Ty.ext (fun _ p => (label_ne p.1).elim) (fun _ p => p.elim)
@[simp] theorem slots_branch : slots.{u} label = numerals :=
  Ty.ext (fun _ p => p.2) (fun _ p => ⟨rfl,p⟩)

abbrev Forest := trees.{u} labels slots
def leaf := node.{u} (num 0) IsSmall.bot.code

def rows (f : Nat → Obj.{u}) : Subset.{u} := fun x => ∃ i, x = node (num i) (f i)

theorem rows_small (f : Nat → Obj.{u}) : IsSmall (rows f) := by
  refine ⟨ULift.{u} Nat,fun i => node (num i.down) (f i.down),Ty.ext ?_ ?_⟩
  · rintro _ ⟨i,rfl⟩; exact ⟨⟨i⟩,rfl⟩
  · rintro _ ⟨i,rfl⟩; exact ⟨i.down,rfl⟩

def branch (f : Nat → Obj.{u}) := node label (rows_small f).code

@[simp] theorem call (f : Nat → Obj.{u}) (i : Nat) :
    applyTo (rows_small f).code (num i) = one (f i) := by
  funext y
  simp [applyTo,fiber,rows,one]

theorem leaf_in : Forest.{u} leaf := by
  apply sup (Or.inl rfl)
  unfold children
  rw [slots_leaf]
  refine ⟨⟨_,fun _ k => False.elim k,IsSmall.bot.witness⟩,?_⟩
  exact fun _ e => e.elim

theorem branch_iff {f : Nat → Obj.{u}} {X : Subset.{u}} :
    step labels slots X (branch f) ↔ ∀ i, X (f i) := by
  rw [branch,step,sums_at,slots_branch]
  constructor
  · intro p i
    exact (p.2.result (x := num i) ((congrFun (call f i) _).mpr rfl)).2
  · intro p
    refine ⟨.inr rfl,⟨_,?_,(rows_small f).witness⟩,?_⟩
    · rintro _ ⟨i,rfl⟩; exact sums_at.mpr ⟨num_in i,p i⟩
    · rintro _ ⟨i,rfl⟩; exact ⟨_,call f i⟩

theorem branch_in {f : Nat → Obj.{u}} (p : ∀ i, Forest (f i)) : Forest (branch f) :=
  (op labels slots).fold _ (branch_iff.mpr p)

def finite : Nat → Obj.{u}
  | 0 => leaf
  | i+1 => branch (fun _ => finite i)

def fan := branch.{u} finite
def approx : Nat → Subset.{u}
  | 0 => Ty.empty
  | i+1 => step labels slots (approx i)

theorem finite_in (i) : Forest.{u} (finite i) := by
  induction i with
  | zero => exact leaf_in
  | succ i ih => exact branch_in (fun _ => ih)

theorem fan_in : Forest.{u} fan := branch_in finite_in

theorem misses (i) : ¬approx.{u} i (finite i) := by
  induction i with
  | zero => exact id
  | succ i ih => exact fun m => ih (branch_iff.mp m 0)

theorem no_finite (i) : ¬approx.{u} i fan := by
  cases i with
  | zero => exact id
  | succ i => exact fun h => misses i (branch_iff.mp h i)

end
end ProofSTT.Foundation.Universe.W.Fan
