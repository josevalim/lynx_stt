import ProofSTT.Foundation.Omega.Binding

/-! All tests on limit objects are themselves types. -/
namespace ProofSTT.Foundation.Omega.Term
open Ty

def truth := lit .nil
def top := neg bot
def diff (a b) := meet a (neg b)
def inter (a b) := neg (iUnion a (neg b))
def ex (b) := neg (all (neg b))
def squash (a) := iUnion a truth
def notP (a) := diff truth a
def imp (a b) := join (notP a) b
def inc (a b) := notP (squash (diff a b))
def eqv (a b) := meet (inc a b) (inc b a)
def single (a : Term) := iUnion a (inc a.up (.var 0))
def every (a b) := meet truth (inter a b)
def everyType (b) := meet truth (all b)
def select (p : Term) (a : Term) := iUnion (meet truth p) a.up
def guard (p a) := join (neg (select p top)) a
def refineBy (a p) := iUnion a (select p (.var 0))
def collect (p) := refineBy top p
def fiber (r x : Term) := collect (inc (.prod x.up (.var 0)) r.up)
def holds (ρ p) := eval ρ p (runtime .nil)

variable (ρ : Env) (a b p : Term) (v : Obj)

@[simp] theorem eval_top : eval ρ top = any :=
  funext fun _ => propext ⟨fun _ => trivial,fun _ e => e⟩
theorem eval_truth : eval ρ truth = one (runtime .nil) := rfl
theorem eval_lit (x) : eval ρ (.lit x) = one (runtime x) := rfl
theorem eval_bot : eval ρ .bot = empty := rfl
theorem eval_var (n) : eval ρ (.var n) = ρ n := rfl
theorem eval_join : eval ρ (.join a b) = eval ρ a ⋓ eval ρ b := rfl
theorem eval_meet : eval ρ (.meet a b) = eval ρ a ⋒ eval ρ b := rfl
theorem eval_neg : eval ρ (.neg a) = ∼ₜ eval ρ a := rfl
theorem eval_prod : eval ρ (.prod a b) = product (eval ρ a) (eval ρ b) := rfl
theorem eval_arr : eval ρ (.arr a b) = arrow (eval ρ a) (eval ρ b) := rfl
theorem eval_box : eval ρ (.box a) = boxes (eval ρ a) := rfl
theorem eval_all : eval ρ (.all b) v ↔ ∀ X, eval (push X ρ) b v := Iff.rfl
theorem eval_ex : eval ρ (ex b) v ↔ ∃ X, eval (push X ρ) b v := by
  simp [ex,eval,Ty.neg]
theorem eval_union : eval ρ (.iUnion a b) v ↔ ∃ x, eval ρ a x ∧ eval (push (one x) ρ) b v :=
  Iff.rfl
theorem eval_inter : eval ρ (inter a b) v ↔ ∀ x, eval ρ a x → eval (push (one x) ρ) b v := by
  simp [inter,eval,Ty.neg]
theorem holds_inc : holds ρ (inc a b) ↔ eval ρ a ⊑ eval ρ b := by
  change (runtime .nil = runtime .nil ∧ ¬(∃ x, (eval ρ a x ∧ ¬eval ρ b x) ∧
    runtime .nil = runtime .nil)) ↔ _
  simp [Ty.sub]
theorem holds_eqv : holds ρ (eqv a b) ↔ eval ρ a = eval ρ b := by
  change holds _ (inc a b) ∧ holds _ (inc b a) ↔ _
  rw [holds_inc,holds_inc]
  exact ⟨fun h => Ty.ext h.1 h.2,by intro h; rw [h]; exact ⟨Ty.refl _,Ty.refl _⟩⟩
theorem holds_imp : holds ρ (imp a b) ↔ (holds ρ a → holds ρ b) := by
  change (runtime .nil = runtime .nil ∧ ¬holds ρ a) ∨ holds ρ b ↔ _
  simp [Classical.or_iff_not_imp_left]
theorem holds_not : holds ρ (notP p) ↔ ¬holds ρ p :=
  ⟨fun m => m.2,fun m => ⟨rfl,m⟩⟩
theorem holds_squash : holds ρ (squash a) ↔ ∃ x, eval ρ a x :=
  ⟨fun ⟨x,h,_⟩ => ⟨x,h⟩,fun ⟨x,h⟩ => ⟨x,h,rfl⟩⟩
theorem holds_single : holds ρ (single a) ↔ ∃ x, eval ρ a = one x := by
  change (∃ x, eval ρ a x ∧ holds (push (one x) ρ) (inc a.up (.var 0))) ↔ _
  simp only [holds_inc,eval_up,eval_var,push]
  constructor
  · rintro ⟨x,h,k⟩
    exact ⟨x,Ty.ext k ((Hierarchy.one_le ..).mpr h)⟩
  · rintro ⟨x,h⟩; rw [h]; exact ⟨x,rfl,Ty.refl _⟩
theorem holds_both : holds ρ (.meet a b) ↔ holds ρ a ∧ holds ρ b := Iff.rfl
theorem holds_every : holds ρ (every a p) ↔
    ∀ x, eval ρ a x → holds (push (one x) ρ) p :=
  ⟨fun h => (eval_inter ..).mp h.2,fun h => ⟨rfl,(eval_inter ..).mpr h⟩⟩
theorem holds_type : holds ρ (everyType p) ↔ ∀ X, holds (push X ρ) p :=
  ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩
theorem holds_some : holds ρ (.iUnion a p) ↔
    ∃ x, eval ρ a x ∧ holds (push (one x) ρ) p := Iff.rfl

theorem eval_select : eval ρ (select p a) v ↔ holds ρ p ∧ eval ρ a v := by
  simp only [select,eval_union,eval_up]
  constructor
  · rintro ⟨x,⟨rfl,u⟩,m⟩; exact ⟨u,m⟩
  · rintro ⟨u,m⟩; exact ⟨_,⟨rfl,u⟩,m⟩
theorem eval_guard : eval ρ (guard p a) v ↔ (holds ρ p → eval ρ a v) := by
  change (¬eval ρ (select p top) v) ∨ eval ρ a v ↔ _
  rw [eval_select,eval_top]
  simp [Ty.any,Classical.or_iff_not_imp_left]
theorem eval_refine : eval ρ (refineBy a p) v ↔ eval ρ a v ∧ holds (push (one v) ρ) p := by
  simp [refineBy,eval_union,eval_select,eval_var,push,one]
theorem eval_collect : eval ρ (collect p) v ↔ holds (push (one v) ρ) p := by
  simp [collect,eval_refine,Ty.any]
theorem eval_fiber {x u} (h : eval ρ x = one u) :
    eval ρ (fiber a x) v ↔ eval ρ a (.pair u v) := by
  rw [fiber,eval_collect,holds_inc,eval_prod,eval_up,eval_up,h,eval_var]
  change product (one u) (one v) ⊑ _ ↔ _
  rw [product_one,Hierarchy.one_le]

variable {n : Nat}
theorem valid_shift {r} {m} (e : ∀ i, r i < m ↔ i < n) (t : Term) :
    (t.rename r).valid m = t.valid n := by
  have ext {m n} {r : Nat → Nat} (e : ∀ i, r i < m ↔ i < n) (i) :
      T.liftRen r i < m+1 ↔ i < n+1 := by cases i <;> simp [T.liftRen,push,e]
  induction t generalizing m n r <;> simp only [rename,valid]
  case var i => exact decide_eq_decide.mpr (e i)
  case iUnion l k => rw [l e,k (ext e)]
  case all k => rw [k (ext e)]
  all_goals first | rfl | (rename_i l k; rw [l e,k e]) | (rename_i k; rw [k e])

@[simp] theorem valid_up_iff (n) (t : Term) : t.up.valid (n+1) = t.valid n :=
  valid_shift (fun _ => Nat.succ_lt_succ_iff) _

end ProofSTT.Foundation.Omega.Term
