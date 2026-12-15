import ProofSTT.Foundation.LogicalProof

/-!
Compile the variance check into ordinary proof steps. The changed
variable has one inclusion hypothesis, shifted when crossing a binder.
No monotonicity rule is needed in the checker.
-/
namespace ProofSTT.Foundation.D
open T

private abbrev Direction (Γ : Context) (p : Bool) (a b : T) :=
  D Γ (if p then a else b) (if p then b else a)

private theorem next_index {r s : Nat → T} {i : Nat} (e : ∀ j, j ≠ i → r j = s j) :
    ∀ j, j ≠ i+1 → liftSub r j = liftSub s j := by
  intro j u
  cases j with
  | zero => rfl
  | succ j => simp [liftSub,push,e j (fun k => u (congrArg Nat.succ k))]

private theorem next_hyp {Γ : Context} {k : Nat} {x y : T} (h : Γ[k]? = some (x,y)) :
    (liftCtx Γ)[k]? = some (x.up,y.up) := by simp [liftCtx,List.getElem?_map,h]

private theorem next_value {Γ : Context} {k : Nat} {x y : T} (a : T) (h : Γ[k]? = some (x,y)) :
    (extend Γ a)[k+2]? = some (x.up,y.up) := next_hyp h

private def derive (t : T) {Γ : Context} {r s : Nat → T} {i k : Nat} {p : Bool}
    (h : t.variance i p) (e : ∀ j, j ≠ i → r j = s j) (u : Γ[k]? = some (r i,s i)) :
    Direction Γ p (t.bind r) (t.bind s) := by
  cases t with
  | bot | lit => cases p <;> exact refl _
  | var j =>
    by_cases v : j = i
    · subst j
      simp [variance] at h
      subst p
      exact hyp k u
    · simp only [T.bind,e _ v]
      cases p <;> exact refl _
  | neg a =>
    let d := derive a (p := !p) h e u
    cases p <;> exact neg d
  | join a b =>
    simp only [variance,Bool.and_eq_true] at h
    let l := derive a h.1 e u
    let j := derive b h.2 e u
    cases p <;> exact casesOnJoin l.inl j.inr
  | meet a b =>
    simp only [variance,Bool.and_eq_true] at h
    let l := derive a h.1 e u
    let j := derive b h.2 e u
    cases p <;> exact both l.left j.right
  | prod a b =>
    simp only [variance,Bool.and_eq_true] at h
    let l := derive a h.1 e u
    let j := derive b h.2 e u
    cases p <;> exact prod l j
  | arr a b =>
    simp only [variance,Bool.and_eq_true] at h
    let l := derive a h.1 e u
    let j := derive b h.2 e u
    cases p <;> exact arr l j
  | all b =>
    let j := derive b (p := p) (i := i+1) h (next_index e) (next_hyp u)
    cases p <;> exact allMono j
  | iUnion a b =>
    simp only [variance,Bool.and_eq_true] at h
    let l := derive a h.1 e u
    let j := derive b h.2 (next_index e) (next_value (if p then a.bind r else a.bind s) u)
    cases p <;> exact unionMono l j

termination_by structural t

variable {Γ : Context} {x y : T}

def mono (b : T) (h : b.positive) (u : D Γ x y) : D Γ (b.inst x) (b.inst y) :=
  cut u (derive b (i := 0) (p := true) (r := push x T.var) (s := push y T.var) (k := 0)
    h (by intro j v; cases j <;> first | contradiction | rfl) rfl)

def increasing (b : T) (h : b.positive) : D Γ truth b.increasing := by
  apply generalize
  apply generalize
  apply introH
  apply reflect
  let r := T.var ∘ Nat.succ
  let s := T.var ∘ T.liftRen Nat.succ
  have up : b.up = b.bind r := by
    have z := bind_rename b Nat.succ T.var
    rw [T.bind_id] at z
    exact z
  have under : b.under = b.bind s := by
    have z := bind_rename b (T.liftRen Nat.succ) T.var
    rw [T.bind_id] at z
    exact z
  rw [up,under]
  apply cut (a := .var 1) (b := .var 0) (read (hyp 0))
  exact derive b (p := true) (i := 0) (k := 0) (r := r) (s := s)
    h (by intro j v; cases j <;> first | contradiction | rfl) rfl

end ProofSTT.Foundation.D
