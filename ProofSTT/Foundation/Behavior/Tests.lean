import ProofSTT.Foundation.Behavior.Consequences

/-! Give the one-step relation using only error, divergence,
success, application and comparison with the empty list. The head
and tail projections are ordinary executable closures. -/
namespace ProofSTT.Foundation.Behavior
open Ty Execution

variable {x y z f g a b u v : Val} {σ τ : Env} {c d e : Cmd} {r s : Result}

variable {R : Relation}

theorem Lift.of_results (l : c.Runs x) (m : d.Runs y) (t : R x y) : Lift R c d := by
  intro r p
  cases unique p ((success ..).mpr l)
  exact ⟨_,(success ..).mpr m,t⟩

theorem Lift.of_error (k : Fails d) : Lift R c d :=
  fun r _ => ⟨_,k,by cases r <;> trivial⟩

theorem lift_iff :
    Lift R c d ↔ Fails d ∨ Diverges c ∨ ∃ u v, c.Runs u ∧ d.Runs v ∧ R u v := by
  constructor
  · intro l
    rcases trichotomy c with ⟨u,h⟩|h|h
    · obtain ⟨s,t,p⟩ := l _ ((success ..).mpr h)
      cases s with
      | error => exact .inl t
      | ok v => exact .inr (.inr ⟨_,_,h,(success ..).mp t,p⟩)
    · exact .inl (l.fails h)
    · exact .inr (.inl h)
  · rintro (p|p|⟨u,v,k,t,h⟩)
    · exact .of_error p
    · exact fun _ k => (never p k).elim
    · exact .of_results k t h

theorem nil_shape :
    Cmd.isNil x = Cmd.isNil y ↔ (x = .nil ↔ y = .nil) := by
  cases x <;> cases y <;> simp [Cmd.isNil]

theorem cell_iff (k : Cmd.isNil x = Cmd.isNil y) :
    Cell R x y ↔ y = .nil ∨
      Lift R (.call head x) (.call head y) ∧ Lift R (.call tail x) (.call tail y) := by
  constructor
  · intro h
    by_cases q : Proper y
    · rcases cases_proper q with rfl|⟨a,b,rfl,t⟩
      · exact .inl rfl
      obtain ⟨u,v,rfl,w,i,j⟩ := h a b rfl t
      exact .inr ⟨.of_results (project w u).1 (project t a).1 i,
        .of_results (project w u).2 (project t a).2 j⟩
    · exact .inr ⟨.of_error (malformed _ _ _ _ q),.of_error (malformed _ _ _ _ q)⟩
  · rintro h a b rfl q
    obtain (h|⟨l,r⟩) := h
    · contradiction
    have t : Proper x := Classical.byContradiction fun n =>
      l.no_error (project q a).1 (malformed _ _ _ _ n)
    rcases cases_proper t with rfl|⟨u,v,rfl,w⟩
    · contradiction
    exact ⟨_,_,rfl,w,l.outputs (project w u).1 (project q a).1,
      r.outputs (project w u).2 (project q a).2⟩

end ProofSTT.Foundation.Behavior
