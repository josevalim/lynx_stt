import ProofSTT.Algebra.Derived

/-! Variance and induction for arbitrary recursive bodies. The least pre-fixed
point is syntax sugar, so users cannot postulate a recursive equation. -/
namespace ProofSTT.Algebra
open Ty

theorem pair_sub {A B C D : SetV} (h : A ⊑ C) (k : B ⊑ D) :
    pair A B ⊑ pair C D := by
  intro v m
  cases v <;> try contradiction
  exact ⟨h _ m.1,k _ m.2⟩

theorem Behavior.arrow_sub (r : Behavior) {A B C D : SetV} (h : C ⊑ A) (k : B ⊑ D) :
    r.arrow A B ⊑ r.arrow C D := by
  intro f m x p
  obtain ⟨y,e,w⟩ := m x (h x p)
  exact ⟨y,e,k y w⟩

theorem contract_sub {A B C D : SetV} (h : C ⊑ A) (k : B ⊑ D) :
    contract A B ⊑ contract C D := runtime.arrow_sub h k

namespace T
def variance (index : Nat) (positive : Bool) : T → Bool
  | .var i => i != index || positive
  | .neg a => variance index (!positive) a
  | .arr a b => variance index (!positive) a && variance index positive b
  | .join a b | .meet a b | .prod a b =>
    variance index positive a && variance index positive b
  | .all b => variance (index+1) positive b
  | _ => true

private def Rel (positive : Bool) (A B : SetV) : Prop :=
  if positive then A ⊑ B else B ⊑ A

private theorem variance_sound (r : Behavior) {t : T} {ρ σ : Model} {i : Nat} {p : Bool}
    (h : t.variance i p) (e : ∀ j, j ≠ i → ρ j = σ j) (s : ρ i ⊑ σ i) :
    Rel p (t.interp r ρ) (t.interp r σ) := by
  induction t generalizing p ρ σ i with
  | bot | nil | atom | lam => cases p <;> exact Ty.refl _
  | var j =>
    by_cases v : j = i
    · subst j
      simp [variance] at h
      subst p
      exact s
    · rw [interp_var, interp_var, e j v]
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
    cases p <;> exact r.arrow_sub u w
  | all b ih =>
    have u (A : SetV) : Rel p (b.interp r (push A ρ)) (b.interp r (push A σ)) := by
      refine ih (i := i+1) h ?_ s
      intro j ne
      cases j with
      | zero => rfl
      | succ j => exact e j (fun eq => ne (congrArg Nat.succ eq))
    cases p <;> exact fun x m A => u A x (m A)

def positive (body : T) := body.variance 0 true

theorem monoIn (r : Behavior) {b : T} (h : b.positive) (ρ : Model) {A B : SetV} (s : A ⊑ B) :
    b.interp r (push A ρ) ⊑ b.interp r (push B ρ) := by
  apply variance_sound r (t := b) (p := true) (i := 0) h _ s
  intro i ne
  cases i with
  | zero => contradiction
  | succ => rfl

def operatorIn (r : Behavior) (ρ : Model) (b : T) (h : b.positive) : Operator Val where
  step X := b.interp r (push X ρ)
  mono := monoIn r h ρ

theorem mu_eqIn (r : Behavior) (ρ : Model) {b : T} (h : b.positive) :
    b.mu.interp r ρ = (operatorIn r ρ b h).mu := funext fun _ => propext (interp_mu ..)

theorem mono {b : T} (h : b.positive) (ρ : Model) {A B : SetV} (s : A ⊑ B) :
    b.den (push A ρ) ⊑ b.den (push B ρ) := monoIn runtime h ρ s

abbrev operator := operatorIn runtime

theorem mu_eq (ρ : Model) {b : T} (h : b.positive) :
    b.mu.den ρ = (operator ρ b h).mu := mu_eqIn runtime ρ h

theorem least (ρ : Model) {b I : T} (closed : (b.inst I).den ρ ⊑ I.den ρ) :
    b.mu.den ρ ⊑ I.den ρ := by
  rw [den_inst] at closed
  exact fun v m => (den_mu ρ b v).mp m _ closed

theorem foldIn (r : Behavior) (ρ : Model) {b : T} (h : b.positive) :
    (b.inst b.mu).interp r ρ ⊑ b.mu.interp r ρ := by
  rw [interp_inst,mu_eqIn r ρ h]
  exact (operatorIn r ρ b h).fold

theorem fold (ρ : Model) {b : T} (h : b.positive) :
    (b.inst b.mu).den ρ ⊑ b.mu.den ρ := foldIn runtime ρ h

theorem unrollIn (r : Behavior) (ρ : Model) {b : T} (h : b.positive) :
    b.mu.interp r ρ ⊑ (b.inst b.mu).interp r ρ := by
  rw [interp_inst,mu_eqIn r ρ h]
  exact (operatorIn r ρ b h).unfold

theorem unroll (ρ : Model) {b : T} (h : b.positive) :
    b.mu.den ρ ⊑ (b.inst b.mu).den ρ := unrollIn runtime ρ h

theorem induction (ρ : Model) {b I : T} (h : b.positive)
    (step : (b.inst (.meet b.mu I)).den ρ ⊑ I.den ρ) : b.mu.den ρ ⊑ I.den ρ := by
  rw [den_inst] at step
  change b.den (push (b.mu.den ρ ⋒ I.den ρ) ρ) ⊑ I.den ρ at step
  rw [mu_eq ρ h] at step
  rw [mu_eq ρ h]
  exact (operator ρ b h).induction step

/-- A negative equation is genuinely false, even though its least pre-fixed
point is defined. The checker must not use a fixed point rule here. -/
theorem negative_counterexample (ρ : Model) :
    let b := neg (var 0)
    ¬ (eqv b.mu (b.inst b.mu)).den ρ .nil := by
  intro b
  rw [den_eqv,den_inst]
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
end ProofSTT.Algebra
