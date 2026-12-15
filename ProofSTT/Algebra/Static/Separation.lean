import ProofSTT.Algebra.Static.Translation

/-!
The infinite observation can be detected without naming it. The resulting
closed test also supplies a counterexample to reusing the finite model's
guarded recursion criterion in the extended model.
-/
namespace ProofSTT.Algebra.Static.Observer
open Ty

/-- All observed edges preserve every type, and at least one edge
accepts any set containing the observation itself. -/
def identify : Form :=
  let x := Form.var 0
  .meet (.all (.arr x x)) (.all (imp x (.neg (.arr x .bot))))

theorem identify_closed : simple 0 identify := rfl

private theorem in_children {v : Value} {o : Option Value} {g : Edges}
    (m : (some v,o) ∈ g.get) : v ∈ g.values := by
  cases g with
  | nil => contradiction
  | add i j g =>
    simp only [Edges.values,List.mem_append]
    rcases List.mem_cons.mp m with h | h
    · have eq := (Prod.mk.inj h).1
      cases i with
      | marker => contradiction
      | val x =>
        obtain rfl := Option.some.inj eq
        exact .inl (.inl (.head _))
    · exact .inr (in_children h)

private theorem cannot_see_self (g : Edges) (h : Graph.arrow empty empty g.get) :
    Graph.arrow (one (Value.graph g)) empty g.get := by
  intro i o m a
  cases i with
  | none => exact h _ _ m trivial
  | some v =>
    change v = Value.graph g at a
    subst v
    exact (Nat.lt_irrefl _ (smaller (y := .graph g) (in_children m))).elim

private theorem finite_failure {v : Value} (h : arrow empty empty v) :
    arrow (one v) empty v := by
  cases v <;> try contradiction
  exact cannot_see_self _ h

theorem finite_empty (ρ : Assignment) : identify.den ρ = empty := by
  apply Ty.ext _ (fun _ m => False.elim m)
  intro v m
  have k := finite_failure (m.1 empty)
  exact (m.2 (one v)).elim (fun n => n rfl) (fun n => n k)

theorem hybrid_identify (ρ : Assignment) : E identify ρ = one .observer := by
  apply Ty.ext
  · intro v m
    by_cases h : v = .observer
    · exact h
    · have k := finite_failure ((unchanged _ _ h).mp (m.1 empty))
      exact (m.2 (one v)).elim (fun n => (n rfl).elim) (fun n => (n ((unchanged _ _ h).mpr k)).elim)
  · rintro _ rfl
    refine ⟨fun _ => Ty.refl _,fun A => ?_⟩
    by_cases h : A .observer
    · exact .inr (fun n => n _ h)
    · exact .inl h

/-- The arithmetic comparison needs no literal naming the observer. -/
theorem anonymous (p : Arithmetic.Formula) (ρ : Assignment) :
    E identify ρ ⊑ E (arithmetic p) ρ ↔ Upper.TrueInNat p := by
  rw [hybrid_identify]
  exact arithmetic_iff _ _

theorem separate (ρ σ : Assignment) :
    identify.den ρ ⊑ Form.bot.den ρ ∧ ¬ E identify σ ⊑ E .bot σ := by
  rw [finite_empty,hybrid_identify]
  exact ⟨Ty.refl _,fun h => h _ rfl⟩

theorem translate {a b : T} (ha : a.scopedAt 0) (hb : b.scopedAt 0) (ρ : Assignment) :
    simple 0 identify ∧ simple 0 (lower a b) ∧
    (E identify ρ ⊑ E (lower a b) ρ ↔ Upper.ValidInclusion a b) :=
  ⟨identify_closed,closed _,(anonymous _ ρ).trans (Upper.upper false ha hb)⟩

def feedback : Form := .meet identify (.arr (.var 0) .bot)

theorem guarded_failure (ρ : Assignment) :
    feedback.guards 0 ∧
    (∀ X : SetD, feedback.den (push X ρ) = empty) ∧
    ¬ ∃ X : SetD, X = E feedback (push X ρ) := by
  refine ⟨rfl,?_,?_⟩
  · intro X
    change identify.den _ ⋒ _ = _
    rw [finite_empty]
    funext x
    simp [Ty.meet,empty]
  · rintro ⟨X,h⟩
    change X = E identify (push X ρ) ⋒ hybrid X empty at h
    rw [hybrid_identify] at h
    have e : X ⊑ empty := by
      intro v m
      have q := m
      rw [h] at q
      obtain ⟨rfl,k⟩ := q
      exact k _ m
    apply e .observer
    rw [h]
    exact ⟨rfl,e⟩

end ProofSTT.Algebra.Static.Observer
