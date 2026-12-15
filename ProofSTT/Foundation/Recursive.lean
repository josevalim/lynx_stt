import ProofSTT.Foundation.Dependent

/-!
The language has no recursive constructor. We intersect all pre-fixed
points, using a conditional on the proposition of closure. Positivity is
a decidable sufficient condition for the two directions of unfolding.
-/
namespace ProofSTT.Foundation
open Ty

namespace T

def guard (p a : T) := join (neg (whenTrue p top)) a

def mu (body : T) := all (guard (inc body (.var 0)) (.var 0))

theorem eval_guard (op : Arrow) (ρ : Model) (p a : T) (v : Val) :
    eval op ρ (guard p a) v ↔ ((∃ x, eval op ρ p x) → eval op ρ a v) := by
  simp [guard,any,Classical.or_iff_not_imp_left]

theorem eval_mu (op : Arrow) (ρ : Model) (b : T) (v : Val) :
    eval op ρ b.mu v ↔ ∀ X, eval op (push X ρ) b ⊑ X → X v := by
  simp only [mu,eval_all,eval_guard,eval_inc,eval_var,push,exists_eq_left]

theorem den_mu (ρ : Model) (b : T) (v : Val) :
    b.mu.den ρ v ↔ ∀ X, b.den (push X ρ) ⊑ X → X v := eval_mu ..

theorem scoped_mu {n} {b : T} (h : b.scopedAt (n+1)) : b.mu.scopedAt n := by
  simp [mu,guard,whenTrue,inc,notP,squash,truth,diff,nil,top,up,rename,scopedAt,h]

def variance (index : Nat) (positive : Bool) : T → Bool
  | .var i => i != index || positive
  | .neg a => variance index (!positive) a
  | .arr a b => variance index (!positive) a && variance index positive b
  | .join a b | .meet a b | .prod a b =>
    variance index positive a && variance index positive b
  | .iUnion a b => variance index positive a && variance (index+1) positive b
  | .all b => variance (index+1) positive b
  | _ => true

private def Rel (positive : Bool) (A B : VTy) : Prop :=
  if positive then A ⊑ B else B ⊑ A

private theorem variance_sound {t : T} {ρ σ : Model} {i : Nat} {p : Bool}
    (h : t.variance i p) (e : ∀ j, j ≠ i → ρ j = σ j) (s : ρ i ⊑ σ i) :
    Rel p (t.den ρ) (t.den σ) := by
  induction t generalizing p ρ σ i with
  | bot | lit => cases p <;> exact Ty.refl _
  | var j =>
    by_cases v : j = i
    · subst j
      simp [variance] at h
      subst p
      exact s
    · rw [den,den,eval_var, eval_var, e j v]
      cases p <;> exact Ty.refl _
  | neg a ih =>
    have u := ih (p := !p) h e s
    cases p <;> exact fun x n m => n (u x m)
  | join a b ia ib =>
    simp only [variance,Bool.and_eq_true] at h
    have u := ia h.1 e s
    have w := ib h.2 e s
    cases p <;> exact fun x m => Or.imp (u x) (w x) m
  | meet a b ia ib =>
    simp only [variance,Bool.and_eq_true] at h
    have u := ia h.1 e s
    have w := ib h.2 e s
    cases p <;> exact fun x m => ⟨u x m.1,w x m.2⟩
  | prod a b ia ib =>
    simp only [variance,Bool.and_eq_true] at h
    have u := ia h.1 e s
    have w := ib h.2 e s
    cases p <;> exact pair_sub u w
  | arr a b ia ib =>
    simp only [variance,Bool.and_eq_true] at h
    have u := ia h.1 e s
    have w := ib h.2 e s
    cases p <;> exact ordinary.mono u w
  | iUnion a b ia ib =>
    simp only [variance,Bool.and_eq_true] at h
    have d := ia h.1 e s
    have u (A : VTy) : Rel p (b.den (push A ρ)) (b.den (push A σ)) := by
      refine ib (i := i+1) h.2 ?_ s
      intro j ne
      cases j with
      | zero => rfl
      | succ j => exact e j (fun eq => ne (congrArg Nat.succ eq))
    cases p <;> rintro x ⟨y,m,k⟩ <;> exact ⟨y,d y m,u (one y) x k⟩
  | all b ih =>
    have u (A : VTy) : Rel p (b.den (push A ρ)) (b.den (push A σ)) := by
      refine ih (i := i+1) h ?_ s
      intro j ne
      cases j with
      | zero => rfl
      | succ j => exact e j (fun eq => ne (congrArg Nat.succ eq))
    cases p <;> exact fun x m A => u A x (m A)

def positive (body : T) := body.variance 0 true

theorem mono {b : T} (h : b.positive) (ρ : Model) {A B : VTy} (s : A ⊑ B) :
    b.den (push A ρ) ⊑ b.den (push B ρ) := by
  apply variance_sound (t := b) (p := true) (i := 0) h _ s
  intro i ne
  cases i with
  | zero => contradiction
  | succ => rfl


/-- The order on semantic types is itself available as an internal
proposition. The inner variable is the larger of the two arguments. -/
def increasing (b : T) :=
  everyType (everyType (imp (inc (.var 1) (.var 0)) (inc b.up b.under)))

def MonotoneAt (b : T) (ρ : Model) :=
  ∀ {A B : VTy}, A ⊑ B → b.den (push A ρ) ⊑ b.den (push B ρ)

theorem eval_under (op : Arrow) (ρ : Model) (a : T) (X Y : VTy) :
    eval op (push Y (push X ρ)) a.under = eval op (push Y ρ) a := by
  rw [under,eval_rename]
  congr 1
  funext i; cases i <;> rfl

theorem increasing_iff (ρ : Model) (b : T) :
    holds ordinary ρ b.increasing ↔ MonotoneAt b ρ := by
  simp only [increasing,holds_everyType,holds_imp,holds_inc,eval_var,push,eval_up,eval_under]
  rfl

def operator (ρ : Model) (b : T) (h : b.MonotoneAt ρ) : Operator Val where
  step X := b.den (push X ρ)
  mono := h

theorem mu_eq (ρ : Model) {b : T} (h : b.MonotoneAt ρ) :
    b.mu.den ρ = (operator ρ b h).mu := funext fun _ => propext (den_mu ..)

theorem fixed_of_mono (ρ : Model) {b : T} (h : b.MonotoneAt ρ) :
    (b.inst b.mu).den ρ = b.mu.den ρ := by
  rw [den_inst,mu_eq ρ h]
  exact (operator ρ b h).fixed

theorem fixed (ρ : Model) {b : T} (h : b.positive) :
    (b.inst b.mu).den ρ = b.mu.den ρ := fixed_of_mono ρ (mono h ρ)

theorem fold (ρ : Model) {b : T} (h : b.positive) :
    (b.inst b.mu).den ρ ⊑ b.mu.den ρ := by rw [fixed ρ h]; exact Ty.refl _

theorem unroll (ρ : Model) {b : T} (h : b.positive) :
    b.mu.den ρ ⊑ (b.inst b.mu).den ρ := by rw [fixed ρ h]; exact Ty.refl _

def recursive? (b : T) := if b.positive then some b.mu else none

theorem recursive_sound (ρ : Model) {b t : T} (h : b.recursive? = some t) :
    (b.inst t).den ρ = t.den ρ ∧ ∀ X, b.den (push X ρ) ⊑ X → t.den ρ ⊑ X := by
  simp only [recursive?] at h
  split at h
  · cases h; exact ⟨fixed ρ ‹b.positive›,fun X k v m => (den_mu ..).mp m X k⟩
  · contradiction

theorem least (ρ : Model) {b I : T} (closed : (b.inst I).den ρ ⊑ I.den ρ) :
    b.mu.den ρ ⊑ I.den ρ := by
  rw [den_inst] at closed
  exact fun v m => (den_mu ρ b v).mp m _ closed

theorem induction (ρ : Model) {b I : T} (h : b.positive)
    (step : (b.inst (.meet b.mu I)).den ρ ⊑ I.den ρ) : b.mu.den ρ ⊑ I.den ρ := by
  rw [den_inst] at step
  change b.den (push (b.mu.den ρ ⋒ I.den ρ) ρ) ⊑ I.den ρ at step
  rw [mu_eq ρ (mono h ρ)] at step
  rw [mu_eq ρ (mono h ρ)]
  exact (operator ρ b (mono h ρ)).induction step

/-- A negative equation is genuinely false, even though its least pre-fixed
point is defined. The checker must not use a fixed point rule here. -/
theorem negative_counterexample (ρ : Model) :
    let b := neg (var 0)
    ¬ (eqv b.mu (b.inst b.mu)).den ρ .nil := by
  intro b
  change ¬holds ordinary ρ (eqv _ _)
  rw [holds_eqv]
  change b.mu.den ρ ≠ (b.inst b.mu).den ρ
  rw [den_inst]
  letI : Nonempty Val := ⟨.nil⟩
  exact Ty.no_negative_fix _

def listBody (a : T) : T := .join .nil (.prod a.up (.var 0))
def listOf (a : T) : T := mu (listBody a)
def natBody : T := .join .nil (.prod .nil (.var 0))
def nat : T := mu natBody
def succ (n : T) := prod nil n
def numeral : Nat → T
  | 0 => nil
  | n+1 => succ (numeral n)

def encode : Nat → Val
  | 0 => .nil
  | n+1 => .cons .nil (encode n)

theorem numeral_den (ρ : Model) (n : Nat) : (numeral n).den ρ = one (encode n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pair (one .nil) ((numeral n).den ρ) = _
    rw [ih,pair_one]
    rfl

theorem nat_den (ρ : Model) (v : Val) : nat.den ρ v ↔ ∃ n, v = encode n := by
  constructor
  · intro h
    apply (den_mu ρ natBody v).mp h (fun x => ∃ n, x = encode n)
    intro x hx
    rcases hx with e | p
    · exact ⟨0,e⟩
    · cases x <;> try contradiction
      obtain ⟨e,n,rfl⟩ := p
      exact ⟨n+1,congrArg (fun y => Val.cons y _) e⟩
  · rintro ⟨n,rfl⟩
    rw [nat,den_mu]
    intro X c
    induction n with
    | zero => exact c _ (.inl rfl)
    | succ n ih => exact c _ (.inr ⟨rfl,ih⟩)

end T

theorem T.variance_rename (t : T) (p : Bool) {i j : Nat} {r : Nat → Nat}
    (h : ∀ k, r k = j ↔ k = i) : (t.rename r).variance j p = t.variance i p := by
  have lift {r : Nat → Nat} {i j} (q : ∀ k, r k = j ↔ k = i) :
      ∀ k, liftRen r k = j+1 ↔ k = i+1 := by
    intro k; cases k <;> simp [liftRen,push,q]
  induction t generalizing p i j r <;> simp only [rename,variance]
  case var k =>
    have e : (r k != j) = (k != i) := by
      apply Bool.eq_iff_iff.mpr
      simp only [bne_iff_ne,ne_eq,h]
    rw [e]
  case iUnion a b u v => rw [u _ h,v _ (lift h)]
  case all a u => exact u _ (lift h)
  case neg a u => exact u _ h
  all_goals first | rfl | (rename_i u v; rw [u _ h,v _ h])

theorem T.variance_up (t : T) (p : Bool) (i : Nat) :
    t.up.variance (i+1) p = t.variance i p := variance_rename t p (by simp)

theorem T.positive_under (t : T) : t.under.positive = t.positive :=
  variance_rename t true (by intro k; cases k <;> simp [liftRen,push])

end ProofSTT.Foundation
