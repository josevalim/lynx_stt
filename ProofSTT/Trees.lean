import ProofSTT.Families

/-! Indexed well-founded trees. The representation is independent of the index
and label predicate, so different refinements can be freely combined. -/
namespace ProofSTT
open Ty
universe u v w z

inductive Tree {S : Type u} (P : S → Type v) where
  | node (s : S) (children : P s → Tree P)

structure Schema (I : Type w) {S : Type u} (P : S → Type v) where
  label : I → Ty S
  child : I → (s : S) → P s → I

namespace Schema
variable {I : Type w} {S : Type u} {P : S → Type v} (R : Schema I P)

def op : Operator (I × Tree P) where
  step X
    | (i,.node s f) => R.label i s ∧ ∀ p, X (R.child i s p,f p)
  mono := by
    rintro X Y sub ⟨i,⟨s,f⟩⟩ ⟨a,h⟩
    exact ⟨a,fun p => sub _ (h p)⟩

def atIndex (i : I) : Ty (Tree P) := fun t => R.op.mu (i,t)
def fiber (i : I) : Space := ⟨Tree P,R.atIndex i⟩

theorem node_iff {i : I} {s : S} {f : P s → Tree P} :
    R.atIndex i (.node s f) ↔ R.label i s ∧ ∀ p, R.atIndex (R.child i s p) (f p) :=
  ⟨R.op.unfold _,R.op.fold (i,.node s f)⟩

def make (i : I) (s : S) (a : R.label i s)
    (f : ∀ p, (R.fiber (R.child i s p)).El) : (R.fiber i).El :=
  ⟨Tree.node s (fun p => (f p).val),R.node_iff.mpr ⟨a,fun p => (f p).property⟩⟩

/-- Proof-relevant dependent elimination uses structural recursion on the
underlying well-founded tree, not elimination from a membership proof into Type. -/
def elim (C : (i : I) → (R.fiber i).El → Type z)
    (step : ∀ i s a f, (∀ p, C (R.child i s p) (f p)) → C i (R.make i s a f))
    (i : I) (t : (R.fiber i).El) : C i t :=
  go t.val i t.property
where
  go (t : Tree P) (i : I) (h : R.atIndex i t) : C i ⟨t,h⟩ :=
    match t with
    | .node s f =>
      let a := R.node_iff.mp h
      step i s a.1 (fun p => ⟨f p,a.2 p⟩) (fun p => go (f p) _ (a.2 p))

theorem elim_beta (C : (i : I) → (R.fiber i).El → Type z)
    (step : ∀ i s a f, (∀ p, C (R.child i s p) (f p)) → C i (R.make i s a f))
    (i s a f) : R.elim C step i (R.make i s a f) =
      step i s a f (fun p => R.elim C step (R.child i s p) (f p)) := rfl

theorem widen (Q : Schema I P) (lab : ∀ i, R.label i ⊑ Q.label i)
    (same : R.child = Q.child) (i : I) : R.atIndex i ⊑ Q.atIndex i := by
  have h : R.op.mu ⊑ Q.op.mu := by
    refine R.op.least ?_
    rintro ⟨j,⟨s,f⟩⟩ ⟨a,k⟩
    exact Q.op.fold _ ⟨lab j s a,by rw [← same]; exact k⟩
  exact fun _ m => h _ m
end Schema
end ProofSTT
