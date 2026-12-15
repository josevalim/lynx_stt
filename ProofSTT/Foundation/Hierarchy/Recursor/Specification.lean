import ProofSTT.Foundation.Hierarchy.Recursor.Meaning

/-!
Semantic universal property. Every algebraic family, at any fixed
finite output rank, admits recursion with a base point and a typed
step. The semantic hypotheses here do not grant any proof rule.
The previous files compile evidence for those hypotheses.
-/
namespace ProofSTT.Foundation.Hierarchy.Recursor
open Term Ty Higher Higher.Peano

def fiberAt (ρ : Assignment) (j : Nat) (b : Term) (n : Nat) := eval (atNumber ρ n) j b

structure Data (ρ : Assignment) (j : Nat) (b z s : Term) : Prop where
  start : ∃ y, eval ρ j z = one y ∧ fiberAt ρ j b 0 y
  step : ∀ n y, fiberAt ρ j b n y →
    ∃ r, stepAt ρ j s n y = one r ∧ fiberAt ρ j b (n+1) r

structure Solution (ρ : Assignment) (j : Nat) (z s : Term) (f : Nat → Domain j) : Prop where
  start : eval ρ j z = one (f 0)
  step : ∀ n, stepAt ρ j s n (f n) = one (f (n+1))

variable {ρ : Assignment} {j : Nat} {s z x b : Term} {f g : Nat → Domain j}

theorem agrees (t : Solution ρ j z s f) (n) : runs ρ j z s n = one (f n) := by
  induction n with
  | zero => exact t.start
  | succ n ih =>
    funext y
    apply propext
    rw [runs,ih]
    simp [one,t.step]

theorem unique_solution (t : Solution ρ j z s f) (u : Solution ρ j z s g) : f = g := by
  funext n
  exact show one (g n) (f n) by rw [← agrees u n,agrees t n]; rfl

theorem solve (d : Data ρ j b z s) :
    ∃ f, Solution ρ j z s f ∧ ∀ n, fiberAt ρ j b n (f n) := by
  have t (n : Nat) : ∃ y, runs ρ j z s n = one y ∧ fiberAt ρ j b n y := by
    induction n with
    | zero => exact d.start
    | succ n ih =>
      obtain ⟨y,e,h⟩ := ih
      obtain ⟨r,k,m⟩ := d.step n y h
      refine ⟨r,?_,m⟩
      funext v
      apply propext
      rw [runs,e]
      simp [one,k]
  let f := fun n => Classical.choose (t n)
  have e (n) : runs ρ j z s n = one (f n) := (Classical.choose_spec (t n)).1
  refine ⟨f,⟨e 0,?_⟩,fun n => (Classical.choose_spec (t n)).2⟩
  intro n
  have h := e (n+1)
  rw [runs,e n] at h
  simpa [one] using h

theorem eval_body (ρ : Assignment) (j z s n) :
    fiberAt ρ j (body j z s) n = runs ρ j z s n := by
  funext y
  apply propext
  have k : eval (atNumber ρ n) 0 (.var 0) = one (number n) := by simp [atNumber]
  rw [fiberAt,body,compute,← up_graph,eval_out k,atNumber,eval_up,eval_graph,at_key]

theorem eval_call {n} (e : eval ρ 0 x = one (number n)) :
    eval ρ j (call j (function j z s) x) = runs ρ j z s n :=
  (Mixed.compute (left j) (right j) ρ numbers (body j z s) (nats.mem _ n) e).trans
    (eval_body ρ j z s n)

theorem represents (d : Data ρ j b z s) :
    holds ρ (typed (rank j+1) (function j z s) (space j b)) := by
  obtain ⟨f,u,h⟩ := solve d
  have k : eval ρ (rank j+1) (function j z s) ⊑ eval ρ (rank j+1) (space j b) := by
    apply Mixed.intro
    intro x m
    obtain ⟨n,rfl⟩ := (numbers_iff ..).mp m
    exact ⟨f n,(eval_body ρ j z s n).trans (agrees u n),h n⟩
  apply (holds_typed ..).mpr
  let c := Hierarchy.box (eval ρ (rank j) (Mixed.sum (left j) (right j) numbers (body j z s)))
  exact ⟨c,rfl,k _ rfl⟩

end ProofSTT.Foundation.Hierarchy.Recursor
