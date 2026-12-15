import ProofSTT.Algebra.Guarded

/-! Limits of the two translations. -/
namespace ProofSTT.Algebra.Guarded
open Ty

/-- At a data leaf, guarded arrows and products are always false. Only the
membership bits of the free variables at this very leaf can affect the answer. -/
theorem local_nil (t : T) {ρ σ : Model} (h : ∀ i, ρ i .nil ↔ σ i .nil) :
    G t ρ .nil ↔ G t σ .nil := by
  induction t generalizing ρ σ with
  | var i => exact h i
  | join _ _ i j => exact or_congr (i h) (j h)
  | meet _ _ i j => exact and_congr (i h) (j h)
  | neg _ i => exact not_congr (i h)
  | all _ i =>
    apply forall_congr'
    intro X
    apply i
    intro n
    cases n with
    | zero => rfl
    | succ n => exact h n
  | arr => exact ⟨fun p => False.elim p.1,fun p => False.elim p.1⟩
  | _ => rfl

/-- There is no single guarded type expression which becomes Top for an
empty variable and Bottom otherwise. This explains the observer in checkAt. -/
theorem no_uniform_emptiness :
    ¬ ∃ t : T, ∀ (ρ : Model) v, G t ρ v ↔ ρ 0 ⊑ empty := by
  rintro ⟨t,h⟩
  let ρ : Model := fun _ => empty
  let σ : Model := fun _ => one (.atom "other")
  have e : ∀ i, ρ i .nil ↔ σ i .nil := by simp [ρ,σ,empty,one]
  have z := (h ρ .nil).mpr (Ty.refl _)
  exact (h σ .nil).mp ((local_nil t e).mp z) _ rfl

/-- A finite graph can say nothing about an input. An empty codomain
therefore fails to reflect emptiness at the empty graph. -/
theorem graph_counterexample :
    Graph.arrow (one Val.nil) empty [] ∧ ¬ (one Val.nil ⊑ empty) :=
  ⟨Graph.vacuous _ _,fun h => h .nil rfl⟩

/-- Even for a fixed nonempty graph, a finite observation cannot classify
emptiness for all possible inputs. -/
theorem no_finite_probe (g : Graph Val) :
    ¬ ∀ A : SetV, Graph.arrow A empty g ↔ A ⊑ empty := by
  intro h
  have none := (h empty).mpr (Ty.refl _)
  let depth : Val → Nat := fun v => sizeOf v
  let bound := g.map (fun p => (p.1.map depth).getD 0)
  have big (n : Nat) : ∃ v, n < depth v := by
    induction n with
    | zero => exact ⟨.nil,by decide⟩
    | succ n ih =>
      obtain ⟨v,hv⟩ := ih
      exact ⟨.cons .nil v,by simp [depth] at *; omega⟩
  have le (n : Nat) (l : List Nat) (m : n ∈ l) : n ≤ l.sum := by
    induction l with
    | nil => contradiction
    | cons x xs ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp m with rfl | k
      · omega
      · exact Nat.le_trans (ih k) (Nat.le_add_left _ _)
  obtain ⟨v,hv⟩ := big bound.sum
  have missing : Graph.arrow (one v) empty g := by
    intro i o m a
    cases i with
    | none => exact none _ _ m trivial
    | some x =>
      change x = v at a
      subst x
      have u : depth v ∈ bound := List.mem_map.mpr ⟨(_,o),m,rfl⟩
      exact False.elim ((Nat.not_le_of_lt hv) (le _ _ u))
  exact (h _).mp missing _ rfl

end ProofSTT.Algebra.Guarded
