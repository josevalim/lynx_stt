import ProofSTT.Foundation.Binding

/-!
Truth is the singleton containing the empty list. All theorems here
hold for an arbitrary interpretation of the ordinary arrow, including
one that ignores both arguments. No arrow is used to reflect inclusion.
-/
namespace ProofSTT.Foundation.T
open Ty

def truth := nil
def falsity := bot
def squash (a : T) := iUnion a truth
def notP (p : T) := diff truth p
def andP (p q : T) := meet p q
def orP (p q : T) := join p q
def imp (p q : T) := join (notP p) q
def iffP (p q : T) := meet (imp p q) (imp q p)
def inc (a b : T) := notP (squash (diff a b))
def mem (x a : T) := squash (.meet x a)
def same (x y : T) := mem x y
def eqv (a b : T) := meet (inc a b) (inc b a)
def existsV (a p : T) := iUnion a p
def every (a p : T) := meet truth (iInter a p)
def everyType (p : T) := meet truth (all p)
def existsType (p : T) := ex p
def whenTrue (p a : T) := iUnion p a.up
def single (a : T) := iUnion a (inc a.up (.var 0))
def isProp (p : T) := inc p truth
def everyProp (p : T) := everyType (imp (isProp (.var 0)) p)

/-- Semantic specifications used in proofs about the syntax. -/
def holds (op : Arrow) (ρ : Model) (p : T) := eval op ρ p .nil
def Proposition (p : T) := ∀ op ρ, eval op ρ p ⊑ one .nil

variable (op : Arrow) (ρ : Model) (a b p q : T) (v : Val)

@[simp] theorem eval_truth : eval op ρ truth = one .nil := rfl
@[simp] theorem eval_squash :
    eval op ρ (squash a) v ↔ v = .nil ∧ ∃ x, eval op ρ a x := by
  simp [squash,one,and_comm]

theorem squash_cases : eval op ρ (squash a) = one .nil ∨ eval op ρ (squash a) = empty := by
  by_cases h : ∃ v, eval op ρ a v
  · left; funext v; simp [h,one]
  · right; funext v; simp [h,empty]

@[simp] theorem eval_notP : eval op ρ (notP p) v ↔ v = .nil ∧ ¬eval op ρ p v := Iff.rfl

@[simp] theorem eval_inc : eval op ρ (inc a b) v ↔ v = .nil ∧ eval op ρ a ⊑ eval op ρ b := by
  simp only [inc,eval_notP,eval_squash,eval_diff]
  constructor
  · rintro ⟨rfl,k⟩
    exact ⟨rfl,fun x u => Classical.byContradiction fun n => k ⟨rfl,x,u,n⟩⟩
  · rintro ⟨rfl,k⟩
    exact ⟨rfl,fun ⟨_,x,h,n⟩ => n (k x h)⟩

@[simp] theorem eval_eqv : eval op ρ (eqv a b) v ↔ v = .nil ∧ eval op ρ a = eval op ρ b := by
  simp only [eqv,eval_meet,eval_inc]
  exact ⟨fun h => ⟨h.1.1,Ty.ext h.1.2 h.2.2⟩,fun ⟨e,k⟩ =>
    ⟨⟨e,k ▸ Ty.refl _⟩,⟨e,k ▸ Ty.refl _⟩⟩⟩

@[simp] theorem eval_when :
    eval op ρ (whenTrue p a) v ↔ (∃ x, eval op ρ p x) ∧ eval op ρ a v := by
  simp [whenTrue]

theorem when_prop (h : p.Proposition) :
    eval op ρ (whenTrue p a) v ↔ holds op ρ p ∧ eval op ρ a v := by
  rw [eval_when]
  apply and_congr_left
  intro _
  exact ⟨by rintro ⟨x,u⟩; cases h op ρ x u; exact u,fun k => ⟨_,k⟩⟩

@[simp] theorem eval_single :
    eval op ρ (single a) v ↔ v = .nil ∧ ∃ x, eval op ρ a = one x := by
  simp only [single,eval_iUnion,eval_inc,eval_up,eval_var,push]
  constructor
  · rintro ⟨x,h,rfl,k⟩
    exact ⟨rfl,x,Ty.ext k ((one_sub ..).mpr h)⟩
  · rintro ⟨rfl,x,h⟩
    rw [h]; exact ⟨x,rfl,rfl,Ty.refl _⟩

@[simp] theorem eval_every :
    eval op ρ (every a p) v ↔ v = .nil ∧
      ∀ x, eval op ρ a x → eval op (push (one x) ρ) p v := by
  simp [every,one]

theorem holds_inc : holds op ρ (inc a b) ↔ eval op ρ a ⊑ eval op ρ b := by simp [holds]
theorem holds_eqv : holds op ρ (eqv a b) ↔ eval op ρ a = eval op ρ b := by simp [holds]
theorem holds_squash : holds op ρ (squash a) ↔ ∃ x, eval op ρ a x := by simp [holds]
theorem holds_single : holds op ρ (single a) ↔ ∃ x, eval op ρ a = one x := by simp [holds]
theorem holds_truth : holds op ρ truth := rfl
theorem not_falsity : ¬holds op ρ falsity := id
theorem holds_not : holds op ρ (notP p) ↔ ¬holds op ρ p := by simp [holds]
theorem holds_and : holds op ρ (andP p q) ↔ holds op ρ p ∧ holds op ρ q := Iff.rfl
theorem holds_or : holds op ρ (orP p q) ↔ holds op ρ p ∨ holds op ρ q := Iff.rfl
theorem holds_imp : holds op ρ (imp p q) ↔ (holds op ρ p → holds op ρ q) := by
  rw [imp,← orP,holds_or,holds_not]
  exact Classical.or_iff_not_imp_left.trans (by simp)

theorem holds_iff : holds op ρ (iffP p q) ↔ (holds op ρ p ↔ holds op ρ q) := by
  change holds op ρ (andP _ _) ↔ _
  rw [holds_and,holds_imp,holds_imp]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

theorem holds_mem {t : T} {x : Val} (h : eval op ρ t = one x) :
    holds op ρ (mem t a) ↔ eval op ρ a x := by simp [mem,holds,h,one]

theorem holds_same {t u : T} {x y : Val} (h : eval op ρ t = one x) (k : eval op ρ u = one y) :
    holds op ρ (same t u) ↔ x = y := by rw [same,holds_mem _ _ _ h,k]; rfl

theorem holds_existsV : holds op ρ (existsV a p) ↔
    ∃ x, eval op ρ a x ∧ holds op (push (one x) ρ) p := Iff.rfl

theorem holds_every : holds op ρ (every a p) ↔
    ∀ x, eval op ρ a x → holds op (push (one x) ρ) p := by simp [holds]

theorem holds_everyType : holds op ρ (everyType p) ↔
    ∀ A : VTy, holds op (push A ρ) p := by simp [everyType,holds,one]
theorem holds_existsType : holds op ρ (existsType p) ↔
    ∃ A : VTy, holds op (push A ρ) p := eval_ex ..

theorem two_truths (P : VTy) : P ⊑ one .nil ↔ P = empty ∨ P = one .nil := by
  constructor
  · intro h
    by_cases e : P .nil
    · exact .inr (Ty.ext h ((one_sub ..).mpr e))
    · exact .inl (Ty.ext (fun v k => e ((show v = .nil from h v k) ▸ k)) (fun _ z => False.elim z))
  · rintro (rfl | rfl)
    · exact fun _ z => False.elim z
    · exact Ty.refl _

theorem holds_everyProp : holds op ρ (everyProp p) ↔
    holds op (push empty ρ) p ∧ holds op (push (one .nil) ρ) p := by
  simp only [everyProp,holds_everyType,holds_imp,isProp,holds_inc,eval_var,push,eval_truth,two_truths]
  exact ⟨fun h => ⟨h _ (.inl rfl),h _ (.inr rfl)⟩,by rintro ⟨h,k⟩ _ (rfl|rfl) <;> assumption⟩

theorem inc_prop : (inc a b).Proposition := fun _ _ _ h => ((eval_inc ..).mp h).1
theorem squash_prop : a.squash.Proposition := fun _ _ _ h => ((eval_squash ..).mp h).1
theorem not_prop : p.notP.Proposition := fun _ _ _ h => h.1
theorem every_prop : (every a p).Proposition := fun _ _ _ h => h.1
theorem single_prop : a.single.Proposition := fun _ _ _ h => ((eval_single ..).mp h).1
theorem eqv_prop : (eqv a b).Proposition := fun _ _ _ h => ((eval_eqv ..).mp h).1
theorem imp_prop (h : q.Proposition) : (imp p q).Proposition :=
  fun op ρ x k => k.elim (fun v => v.1) (h op ρ x)
theorem exists_prop (h : p.Proposition) : (existsV a p).Proposition := by
  rintro op ρ v ⟨x,_,k⟩
  exact h op _ v k

end ProofSTT.Foundation.T
