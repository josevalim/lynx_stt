import ProofSTT.Foundation.Omega.Reduction.Syntax

/-!
Addition and multiplication over unary lists. Both graphs are positive
least fixed points. The proof uses the pre-fixed point definition of
μ directly, including universally quantified sets of triples.
-/
namespace ProofSTT.Foundation.Omega.Pure
open Term Ty Reduction

def triple (i j k : Nat) := Obj.pair (.pair (num i) (num j)) (num k)

/-- In the base case the free slot is i. In the step the slots
are the previous result, j, i and the candidate relation. -/
def layer (a b : Term) :=
  Term.join (.iUnion numerals (.prod (.prod (.var 0) truth) a))
    (.iUnion numerals (.iUnion numerals
      (.iUnion (.meet numerals (fiber (.var 2) (.prod (.var 1) (.var 0))))
        (.prod (.prod (.var 2) (.prod truth (.var 1))) b))))

def op (a b : Term) := Term.mu (layer a b)
def sum := op (.var 0) (.prod truth (.var 0))
def sumOf (a b : Term) := fiber sum (.prod a b)
def times := op truth (sumOf (.var 0) (.var 2))

theorem sum_positive : positive (layer (.var 0) (.prod truth (.var 0))) := by decide +kernel
theorem times_positive : positive (layer truth (sumOf (.var 0) (.var 2))) := by decide +kernel

abbrev bindNum (n : Nat) (ρ : Env) := push (one (num n)) ρ

theorem eval_layer {a b : Term} (ρ : Env) (X : Subset) (z : Obj) (start : Nat → Nat)
    (step : Nat → Nat → Nat → Nat)
    (zero : ∀ ρ i, eval (bindNum i ρ) a = one (num (start i)))
    (next : ∀ ρ i j k, eval (bindNum k (bindNum j (bindNum i ρ))) b = one (num (step i j k))) :
    eval (push X ρ) (layer a b) z ↔
      (∃ i, z = triple i 0 (start i)) ∨
      ∃ i j k, X (triple i j k) ∧ z = triple i (j+1) (step i j k) := by
  simp only [layer,eval_join,Ty.join,eval_union,eval_numerals,eval_meet,Ty.meet]
  have by_num (p : Obj → Prop) : (∃ x, (∃ i, x = num i) ∧ p x) ↔ ∃ i, p (num i) := by
    constructor
    · rintro ⟨_,⟨i,rfl⟩,h⟩; exact ⟨i,h⟩
    · rintro ⟨i,h⟩; exact ⟨_,⟨i,rfl⟩,h⟩
  simp only [and_assoc,by_num]
  apply or_congr
  · apply exists_congr; intro i
    rw [eval_prod,eval_prod,eval_var,eval_truth,zero,push,
      product_one,product_one]; rfl
  · apply exists_congr; intro i
    apply exists_congr; intro j
    let σ := bindNum j (bindNum i (push X ρ))
    have e : eval σ (.prod (.var 1) (.var 0)) = one (.pair (num i) (num j)) := product_one ..
    have row (v) : eval σ (fiber (.var 2) (.prod (.var 1) (.var 0))) v ↔
        X (.pair (.pair (num i) (num j)) v) := eval_fiber _ _ _ e
    apply exists_congr; intro k
    apply and_congr (row _)
    rw [eval_prod,eval_prod,eval_prod,next]
    change product (product (one (num i)) (product (one (num 0)) (one (num j))))
      (one (num _)) _ ↔ _
    rw [product_one,product_one,product_one]
    rfl

theorem eval_op {a b : Term} (ρ : Env) (z : Obj) (f : Nat → Nat → Nat)
    (step : Nat → Nat → Nat → Nat)
    (eq : ∀ i j, step i j (f i j) = f i (j+1))
    (zero : ∀ ρ i, eval (bindNum i ρ) a = one (num (f i 0)))
    (next : ∀ ρ i j k, eval (bindNum k (bindNum j (bindNum i ρ))) b = one (num (step i j k))) :
    eval ρ (op a b) z ↔ ∃ i j, z = triple i j (f i j) := by
  have E := fun X z => eval_layer ρ X z (fun i => f i 0) step zero next
  rw [op,eval_mu]
  constructor
  · intro h
    apply h (fun u => ∃ i j, u = triple i j (f i j))
    intro u k
    rcases (E _ _).mp k with ⟨i,rfl⟩|⟨i,j,k,⟨l,m,e⟩,rfl⟩
    · exact ⟨i,0,rfl⟩
    · simp [triple] at e
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
      exact ⟨i,j+1,by rw [eq]⟩
  · rintro ⟨i,j,rfl⟩ X c
    induction j with
    | zero => exact c _ ((E _ _).mpr (.inl ⟨i,rfl⟩))
    | succ j ih => exact c _ ((E _ _).mpr (.inr ⟨i,j,_,ih,by rw [eq]⟩))

theorem compute {ρ a b i j} (r : Term) (f : Nat → Nat → Nat)
    (k : ∀ z, eval ρ r z ↔ ∃ i j, z = triple i j (f i j))
    (l : eval ρ a = one (num i)) (m : eval ρ b = one (num j)) :
    eval ρ (fiber r (.prod a b)) = one (num (f i j)) := by
  have u : eval ρ (.prod a b) = one (.pair (num i) (num j)) := by rw [eval_prod,l,m,product_one]
  funext z; apply propext
  rw [eval_fiber _ _ _ u,k]
  simp [triple,one,and_assoc]

theorem eval_sum {ρ a b i j} (l : eval ρ a = one (num i)) (m : eval ρ b = one (num j)) :
    eval ρ (sumOf a b) = one (num (i+j)) := by
  apply compute _ Nat.add _ l m
  intro z
  exact eval_op ρ z Nat.add (fun _ _ k => k+1) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ _ => product_one ..)

theorem eval_times {ρ a b i j} (l : eval ρ a = one (num i)) (m : eval ρ b = one (num j)) :
    eval ρ (fiber times (.prod a b)) = one (num (i*j)) := by
  apply compute _ Nat.mul _ l m
  intro z
  exact eval_op ρ z Nat.mul (fun i _ k => k+i) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ _ => eval_sum rfl rfl)

end ProofSTT.Foundation.Omega.Pure
