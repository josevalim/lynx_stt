import ProofSTT.Trees

/-! Indexed strictly positive declarations. A node has a nonrecursive label,
a side condition and one recursive premise per position. A reference to the
family being defined can occur only through the child indices. -/
namespace ProofSTT

namespace Schema
universe u v w
variable {I : Type u} {S : Type v} {P : S → Type w} (R : Schema I P)

/-- Forget the witness tree. The same signature now generates a proposition. -/
def rules : Ty.Operator I where
  step X i := ∃ s, R.label i s ∧ ∀ p, X (R.child i s p)
  mono := by
    rintro A B h i ⟨s,a,f⟩
    exact ⟨s,a,fun p => h _ (f p)⟩

def Holds := R.rules.mu

theorem introduce (i : I) (s : S) (a : R.label i s)
    (sub : ∀ p, R.Holds (R.child i s p)) : R.Holds i :=
  R.rules.fold i ⟨s,a,sub⟩

theorem induct {C : I → Prop}
    (step : ∀ i s, R.label i s → (∀ p, R.Holds (R.child i s p)) →
      (∀ p, C (R.child i s p)) → C i) : Ty.sub R.Holds C := by
  refine R.rules.induction (P := C) ?_
  rintro i ⟨s,a,h⟩
  exact step i s a (fun p => (h p).1) (fun p => (h p).2)

/-- The propositional interpretation is exactly inhabitation of the data
interpretation, including for infinitely branching constructors. -/
theorem inhabited (i : I) : R.Holds i ↔ Nonempty (R.fiber i).El := by
  constructor
  · refine R.induct (C := fun j => Nonempty (R.fiber j).El) ?_ i
    exact fun j s a _ h => ⟨R.make j s a (fun p => Classical.choice (h p))⟩
  · rintro ⟨t⟩
    have h : Ty.sub R.op.mu (fun p => R.Holds p.1) := by
      refine R.op.least ?_
      rintro ⟨j,⟨s,f⟩⟩ ⟨a,k⟩
      exact R.introduce j s a k
    exact h (i,t.val) t.property

/-- Elimination into propositions, including motives that inspect the tree. -/
theorem casesInd (C : (i : I) → (R.fiber i).El → Prop)
    (step : ∀ i s a f, (∀ p, C (R.child i s p) (f p)) → C i (R.make i s a f))
    (i : I) (t : (R.fiber i).El) : C i t :=
  (R.elim (fun j x => PLift (C j x))
    (fun j s a f h => ⟨step j s a f (fun p => (h p).down)⟩) i t).down
end Schema
end ProofSTT
