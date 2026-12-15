import ProofSTT.Foundation.Hierarchy.Proof.Instantiation.Replay

/-!
Arbitrary proof substitution. The target need not literally contain
the substituted hypotheses. We can supply derivations for them, use
ordinary cut to discharge each one, and obtain an open ranked proof
in an unrelated context. This includes assumptions about value
membership as well as type containment.
-/
namespace ProofSTT.Foundation.Hierarchy
open Term

namespace Instantiation

inductive Evidence (Θ : Scope) (Ξ : Context) (σ : Nat → Term) : Context → Type where
  | nil : Evidence Θ Ξ σ []
  | cons {i a b Δ} (head : Derivation Θ Ξ i (Term.bind σ a) (Term.bind σ b))
      (tail : Evidence Θ Ξ σ Δ) : Evidence Θ Ξ σ (⟨i,a,b⟩::Δ)

namespace Evidence
variable {Θ : Scope} {Ξ Δ : Context} {σ : Nat → Term} {i : Nat} {a b : Term}

theorem scope (e : Evidence Θ Ξ σ Δ) (w : Scoped Θ Ξ) :
    Scoped Θ (Δ.map (Claim.subst σ) ++ Ξ) := by
  induction e with
  | nil => exact w
  | cons u _ ih => exact ih.cons u.src u.dst

def add {Δ : Context} (e : Evidence Θ Ξ σ Δ) (u : Derivation Θ Ξ i a b) :
    Derivation Θ (Δ.map (Claim.subst σ) ++ Ξ) i a b :=
  match e with
  | .nil => u
  | .cons h t => (t.add u).insert h.src h.dst

def eliminate {Δ : Context} (e : Evidence Θ Ξ σ Δ) :
    Derivation Θ (Δ.map (Claim.subst σ) ++ Ξ) i a b → Derivation Θ Ξ i a b :=
  match e with
  | .nil => id
  | .cons h t => fun u => t.eliminate ((t.add h).cut u)

def extend {Δ : Context} (e : Evidence Θ Ξ σ Δ) (x : Term) :
    Evidence Θ Ξ (push x σ) (liftCtx Δ) :=
  match e with
  | .nil => .nil
  | .cons h t => .cons (h.convert (by rw [up,bind_rename]; rfl)
    (by rw [up,bind_rename]; rfl)) (t.extend x)

end Evidence
end Instantiation

/-- All discharged assumptions are ordinary proof streams. -/
def Derivation.substitute {Γ Θ : Scope} {Δ Ξ : Context} {i : Nat} {a b : Term}
    (q : Derivation Γ Δ i a b) {σ : Nat → Term} (w : Scoped Θ Ξ)
    (v : ∀ n j, Γ[n]? = some j → (σ n).valid Θ j) (e : Instantiation.Evidence Θ Ξ σ Δ) :
    Derivation Θ Ξ i (a.bind σ) (b.bind σ) := by
  have f : Instantiation.Fits ⟨σ,id⟩ Γ Δ Θ (Δ.map (Claim.subst σ) ++ Ξ) := by
    refine ⟨v,?_,fun _ => e.scope w⟩
    intro n c h
    obtain ⟨r,k⟩ := List.getElem?_eq_some_iff.mp h
    simp [List.getElem?_append_left,r,k]
  exact e.eliminate (q.instantiateIn f)

end ProofSTT.Foundation.Hierarchy
