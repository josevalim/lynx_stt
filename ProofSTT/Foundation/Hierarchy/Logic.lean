import ProofSTT.Foundation.Hierarchy.Binding

/-!
Logical tests still live at level zero. The same indexed union lets their
results select sets at any other level. The level on a quantifier specifies
the values or sets being quantified over, independently of the result level.
-/
namespace ProofSTT.Foundation.Hierarchy.Term
open Ty

def truth := lit .nil
def top := neg bot
def diff (a b : Term) := meet a (neg b)
def inter (j : Nat) (a b : Term) := neg (iUnion j a (neg b))
def ex (j : Nat) (b : Term) := neg (all j (neg b))
def squash (i : Nat) (a : Term) := iUnion i a truth
def notP (p : Term) := diff truth p
def imp (p q : Term) := join (notP p) q
def inc (i : Nat) (a b : Term) := notP (squash i (diff a b))
def eqv (i : Nat) (a b : Term) := meet (inc i a b) (inc i b a)
def single (i : Nat) (a : Term) := iUnion i a (inc i a.up (.var 0))
def every (i : Nat) (a p : Term) := meet truth (inter i a p)
def everyType (i : Nat) (p : Term) := meet truth (all i p)
def select (p a : Term) := iUnion 0 (meet truth p) a.up
def refineBy (i : Nat) (a p : Term) := iUnion i a (select p (.var 0))
def collect (i : Nat) (p : Term) := refineBy i top p
def fiber (i : Nat) (r x : Term) := collect i (inc i (.prod x.up (.var 0)) r.up)

def holds (ρ : Assignment) (p : Term) := eval ρ 0 p Val.nil

variable (ρ : Assignment) (i j : Nat) (a b p q : Term) (v : Domain i)
@[simp] theorem eval_top : eval ρ i top v := fun h => h
@[simp] theorem eval_bot : eval ρ i bot = empty := rfl
@[simp] theorem eval_var (n : Nat) : eval ρ i (.var n) = ρ n i := rfl
@[simp] theorem eval_box : eval ρ (i+1) (.box a) = one (Hierarchy.box (eval ρ i a)) := rfl
@[simp] theorem eval_prod : eval ρ i (.prod a b) = product (eval ρ i a) (eval ρ i b) := rfl
@[simp] theorem eval_meet : eval ρ i (.meet a b) v ↔ eval ρ i a v ∧ eval ρ i b v := Iff.rfl
@[simp] theorem eval_join : eval ρ i (.join a b) v ↔ eval ρ i a v ∨ eval ρ i b v := Iff.rfl
@[simp] theorem eval_neg : eval ρ i (.neg a) v ↔ ¬eval ρ i a v := Iff.rfl
@[simp] theorem eval_iUnion :
    eval ρ i (.iUnion j a b) v ↔ ∃ x, eval ρ j a x ∧ eval (add (one x) ρ) i b v := Iff.rfl
@[simp] theorem eval_all :
    eval ρ i (.all j b) v ↔ ∀ A : SetAt j, eval (add A ρ) i b v := Iff.rfl
@[simp] theorem eval_inter :
    eval ρ i (inter j a b) v ↔ ∀ x, eval ρ j a x → eval (add (one x) ρ) i b v := by
  simp [inter]
@[simp] theorem eval_ex :
    eval ρ i (ex j b) v ↔ ∃ A : SetAt j, eval (add A ρ) i b v := by simp [ex]
@[simp] theorem eval_diff : eval ρ i (diff a b) v ↔ eval ρ i a v ∧ ¬eval ρ i b v := Iff.rfl
@[simp] theorem eval_truth : eval ρ 0 truth = one Val.nil := rfl

variable (w : Val)

@[simp] theorem eval_inc :
    eval ρ 0 (inc i a b) w ↔ w = .nil ∧ eval ρ i a ⊑ eval ρ i b := by
  simp only [inc,notP,eval_diff,squash,eval_iUnion,eval_truth]
  constructor
  · rintro ⟨rfl,k⟩
    exact ⟨rfl,fun x u => Classical.byContradiction fun n => k ⟨x,⟨u,n⟩,rfl⟩⟩
  · rintro ⟨rfl,k⟩
    exact ⟨rfl,fun ⟨x,⟨h,n⟩,_⟩ => n (k x h)⟩

@[simp] theorem eval_eqv :
    eval ρ 0 (eqv i a b) w ↔ w = .nil ∧ eval ρ i a = eval ρ i b := by
  simp only [eqv,eval_meet,eval_inc]
  exact ⟨fun h => ⟨h.1.1,Ty.ext h.1.2 h.2.2⟩,fun ⟨e,k⟩ =>
    ⟨⟨e,k ▸ Ty.refl _⟩,⟨e,k ▸ Ty.refl _⟩⟩⟩

@[simp] theorem holds_squash : holds ρ (squash i a) ↔ ∃ x, eval ρ i a x := by
  simp [holds,squash,one]
@[simp] theorem holds_inc : holds ρ (inc i a b) ↔ eval ρ i a ⊑ eval ρ i b := by simp [holds]
@[simp] theorem holds_eqv : holds ρ (eqv i a b) ↔ eval ρ i a = eval ρ i b := by simp [holds]
@[simp] theorem holds_not : holds ρ (notP p) ↔ ¬holds ρ p := by simp [holds,notP,one]
@[simp] theorem holds_meet : holds ρ (.meet p q) ↔ holds ρ p ∧ holds ρ q := Iff.rfl
@[simp] theorem holds_join : holds ρ (.join p q) ↔ holds ρ p ∨ holds ρ q := Iff.rfl
@[simp] theorem holds_imp : holds ρ (imp p q) ↔ (holds ρ p → holds ρ q) := by
  rw [imp,holds_join,holds_not]
  exact Classical.or_iff_not_imp_left.trans (by simp)
@[simp] theorem holds_single : holds ρ (single i a) ↔ ∃ x, eval ρ i a = one x := by
  simp only [holds,single,eval_iUnion,eval_inc,eval_up,eval_var,add_here]
  constructor
  · rintro ⟨x,h,_,k⟩
    exact ⟨x,Ty.ext k ((one_le ..).mpr h)⟩
  · rintro ⟨x,h⟩
    rw [h]; exact ⟨x,rfl,trivial,Ty.refl _⟩
@[simp] theorem holds_some : holds ρ (.iUnion i a p) ↔
    ∃ x, eval ρ i a x ∧ holds (add (one x) ρ) p := Iff.rfl
@[simp] theorem holds_every : holds ρ (every i a p) ↔
    ∀ x, eval ρ i a x → holds (add (one x) ρ) p := by simp [holds,every,one]
@[simp] theorem holds_everyType : holds ρ (everyType i p) ↔
    ∀ A : SetAt i, holds (add A ρ) p := by simp [holds,everyType,one]
@[simp] theorem holds_ex : holds ρ (ex i p) ↔
    ∃ A : SetAt i, holds (add A ρ) p := eval_ex ..

@[simp] theorem eval_select : eval ρ i (select p a) v ↔ holds ρ p ∧ eval ρ i a v := by
  simp [select,holds,one]

@[simp] theorem eval_refine :
    eval ρ i (refineBy i a p) v ↔ eval ρ i a v ∧ holds (add (one v) ρ) p := by
  simp [refineBy,one]

@[simp] theorem eval_collect :
    eval ρ i (collect i p) v ↔ holds (add (one v) ρ) p := by simp [collect]

theorem eval_fiber {x : Domain i} (h : eval ρ i b = one x) :
    eval ρ i (fiber i a b) v ↔ eval ρ i a (node i x v) := by
  simp [fiber,h,product_one,one_le]

section Scoping

variable {i j : Nat} {a b p q : Term} {Γ : Scope}

theorem valid_ex (h : b.valid (j::Γ) i) : (ex j b).valid Γ i := h
theorem valid_inc (h : a.valid Γ i) (k : b.valid Γ i) : (inc i a b).valid Γ 0 := by
  simp [inc,notP,squash,diff,truth,valid,h,k]
theorem valid_eqv (h : a.valid Γ i) (k : b.valid Γ i) : (eqv i a b).valid Γ 0 := by
  simp [eqv,valid,valid_inc h k,valid_inc k h]
theorem valid_single (h : a.valid Γ i) : (single i a).valid Γ 0 := by
  have t : (var 0).valid (i::Γ) i := by simp [valid]
  simp [single,valid,h,valid_inc (valid_up h i) t]
theorem valid_every (h : a.valid Γ i) (k : p.valid (i::Γ) 0) : (every i a p).valid Γ 0 := by
  simp [every,truth,inter,valid,h,k]
theorem valid_select (h : p.valid Γ 0) (k : a.valid Γ i) : (select p a).valid Γ i := by
  simp [select,truth,valid,h,valid_up k 0]
theorem valid_collect (h : p.valid (i::Γ) 0) : (collect i p).valid Γ i := by
  have t : (var 0).valid (i::Γ) i := by simp [valid]
  simp [collect,refineBy,top,valid,valid_select h t]
theorem valid_fiber (h : a.valid Γ i) (k : b.valid Γ i) : (fiber i a b).valid Γ i := by
  apply valid_collect
  apply valid_inc _ (valid_up h i)
  simp [valid,valid_up k i]

end Scoping
end ProofSTT.Foundation.Hierarchy.Term
