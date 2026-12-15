import ProofSTT.Foundation.Visibility.Decision.Formula

/-! Any nontrivial extensional property of closed types escapes the
base language, even under a promise about their denotation. The
argument uses a finite syntactic conditional on a self-application. -/
namespace ProofSTT.Foundation.Boundary.Visibility.Decision
open Ty Execution T
open Hierarchy.Truth (code parse unary binary index)

variable {a b t : T} {A B M : VTy} {ρ σ : Model} {v x y z f e : Val} {n k : Nat}
variable {mode side : Bool}

def inputType (low high t : T) : T :=
  .join (.iUnion (.meet (.lit (code t)) (.neg t)) low)
        (.iUnion (.meet (.lit (code t)) t) high)

theorem input_scoped (u : a.scopedAt 0) (v : b.scopedAt 0) (h : t.scopedAt 0) :
    (inputType a b t).scopedAt 0 := by
  simp [inputType,scopedAt,h,T.weaken u (Nat.zero_le 1),T.weaken v (Nat.zero_le 1)]

open Classical in
theorem input_eq (l : a.scopedAt 0) (r : b.scopedAt 0) (t : T) :
    (inputType a b t).den blank =
      if t.den blank (code t) then b.den blank else a.den blank := by
  funext x; apply propext
  have arm (u v : T) (s : v.scopedAt 0) :
      (T.iUnion (.meet (.lit (code t)) u) v).den blank x ↔
      u.den blank (code t) ∧ v.den blank x := by
    constructor
    · rintro ⟨y,⟨rfl,p⟩,k⟩
      exact ⟨p,by unfold blank; rw [← closed (push (one (code t)) blank) s]; exact k⟩
    rintro ⟨p,k⟩
    exact ⟨_,⟨rfl,p⟩,by
      change v.den _ _
      rw [closed _ s]
      exact k⟩
  have m := or_congr (arm (.neg t) a l) (arm t b r)
  apply m.trans
  change (¬ t.den blank (code t) ∧ a.den blank x) ∨ (t.den blank (code t) ∧ b.den blank x) ↔ _
  split <;> simp_all only [false_and,true_and,not_true_eq_false,or_false,false_or,not_false_eq_true]

/-- Build the code of the conditional when x stands for the code
of the expression inspected in its own membership test. -/
def name (a b x : T) : T :=
  bin 5 (bin 9 (bin 6 (tag 1 x) (tag 3 x)) (.lit (code a)))
    (bin 9 (bin 6 (tag 1 x) x) (.lit (code b)))

def self (a b r : T) : T := collect (inc (name a b (.var 0)) r.up)

theorem self_scoped (h : t.scopedAt 0) : (self a b t).scopedAt 0 := by
  simp [self,name,collect,refinement,whenTrue,top,inc,notP,diff,nil,truth,squash,tag,bin,
    scopedAt,scoped_up h]
  rfl

theorem self_iff (a b r t : T) :
    (self a b r).den blank (code t) ↔ r.den blank (code (inputType a b t)) := by
  rw [self,den,collect_iff _ _ _ (inc_prop _ _),holds_inc]
  simp only [name,bin,tag,product,eval_var,push,eval_lit,pair_one,one_sub,eval_up]
  rfl

def Permitted (F : VTy → Prop) (a : T) := a.scopedAt 0 ∧ F (a.den blank)

def Tests (F P : VTy → Prop) (r : T) :=
  ∀ a : T, Permitted F a → (r.den blank (code a) ↔ P (a.den blank))

def ConstantOn (F P : VTy → Prop) :=
  ∀ a b, Permitted F a → Permitted F b → P (a.den blank) → P (b.den blank)

variable {F P : VTy → Prop}

theorem Tests.constant (s : t.scopedAt 0) (h : Tests F P t) : ConstantOn F P := by
  intro a b l r k
  let d := self a b t
  let i := inputType a b d
  have e := input_eq l.1 r.1 d
  have m : Permitted F i := by
    refine ⟨input_scoped l.1 r.1 (self_scoped s),?_⟩
    unfold i
    rw [e]
    split
    · exact r.2
    exact l.2
  have w := (self_iff a b t d).trans (h i m)
  rw [e] at w
  split at w
  · exact w.mp (by assumption)
  · rename_i u; exact (u (w.mpr k)).elim

theorem property_iff (F P) :
    (∃ t, t.scopedAt 0 ∧ Tests F P t) ↔ ConstantOn F P := by
  constructor
  · rintro ⟨t,s,h⟩; exact h.constant s
  intro h
  by_cases k : ∃ a, Permitted F a ∧ P (a.den blank)
  · obtain ⟨a,p,t⟩ := k
    exact ⟨top,rfl,fun _ m => iff_of_true (fun u => u) (h _ _ p m t)⟩
  exact ⟨.bot,rfl,fun _ m => iff_of_false id (fun e => k ⟨_,m,e⟩)⟩

end ProofSTT.Foundation.Boundary.Visibility.Decision
