import ProofSTT.Foundation.Behavior.Congruence

/-!
Test with all executable one-hole contexts. Captured values may
include arbitrary higher-order inputs. Testing only for divergence
suffices for the directed comparison, because a continuation can
force a successful call to diverge without masking a failure.
-/
namespace ProofSTT.Foundation.Behavior
open Ty Execution

variable {x y z f g a b u v : Val} {σ τ : Env} {c d e : Cmd} {r s : Result}

open Observation (seq seq_after seq_failure seq_then)

def Tests (x y : Val) := ∀ f, Diverges (.call f y) → Diverges (.call f x)

theorem never (p : Diverges c) (k : Ends c r) : False := by
  obtain ⟨n,h⟩ := k; rw [p] at h; contradiction

theorem Lift.diverges {R} (p : Lift R c d) (h : Diverges d) : Diverges c := by
  intro n
  cases t : run n c with
  | none => rfl
  | some r =>
    obtain ⟨_,u,_⟩ := p r ⟨n,t⟩
    exact (never h u).elim

theorem Lift.outputs {R} (p : Lift R c d) (h : c.Runs x) (t : d.Runs y) : R x y := by
  obtain ⟨s,k,m⟩ := p (.ok x) ((success ..).mpr h)
  cases unique k ((success ..).mpr t)
  exact m

theorem Lift.no_error {R} (p : Lift R c d) (t : d.Runs y) : ¬Fails c := by
  intro h; obtain ⟨s,k,m⟩ := p .error h
  cases unique k ((success ..).mpr t)
  exact m

theorem Tests.call (p : Tests x y) (f) : Lift Tests (.call f x) (.call f y) := by
  intro r k
  rcases trichotomy (.call f y) with ⟨a,t⟩|t|t
  · refine ⟨_,(success ..).mpr t,?_⟩
    cases r with
    | error =>
      exact (never (p _ (seq_then t (forever_diverges a))) (seq_failure forever k)).elim
    | ok b =>
      intro g u
      have m := p _ (seq_then t u)
      exact (diverges_iff ..).mpr
        ⟨fun h => never m (seq_after ((success ..).mp k) h),
          fun ⟨_,h⟩ => never m (seq_after ((success ..).mp k) ((success ..).mpr h))⟩
  · exact ⟨_,t,by cases r <;> trivial⟩
  · exact (never (p _ t) k).elim

def argument (x : Val) : Val := .closure (.app (.var 0) (.var 1)) [x]

theorem argument_ends : Ends (.call (argument a) f) r ↔ Ends (.call f a) r := by
  have t (n) : run (n+2) (.call (argument a) f) = run n (.call f a) := by cases n <;> rfl
  constructor
  · rintro ⟨(_|_|n),h⟩ <;> try contradiction
    exact ⟨n,by rwa [← t]⟩
  · rintro ⟨n,h⟩; exact ⟨n+2,by rwa [t]⟩

theorem Tests.app (p : Tests x y) (a) : Lift Tests (.call x a) (.call y a) := by
  intro r k
  obtain ⟨s,m,t⟩ := p.call (argument a) r (argument_ends.mpr k)
  exact ⟨s,argument_ends.mp m,t⟩

def nilOnly := Val.closure (.ifNil (.var 0) .nil (.app (.var 1) .nil)) [forever]

theorem skip_other (h : x ≠ .nil) : Diverges (.call nilOnly x) := by
  intro n
  match n with
  | 0 | 1 | 2 | 3 => cases x <;> first | rfl | contradiction
  | n+4 => cases x <;> first | exact forever_diverges _ (n+1) | contradiction

theorem Tests.shape (p : Tests x y) : Cmd.isNil x = Cmd.isNil y := by
  by_cases k : y = .nil
  · subst y
    by_cases q : x = .nil
    · rw [q]
    · exact (never (p _ Observation.probe_nil)
        ((success ..).mpr (Observation.probe_other q))).elim
  · have t : x ≠ .nil := by
      intro q; subst x
      exact never (p _ (skip_other k)) (r := .ok .nil) ⟨3,rfl⟩
    cases x <;> cases y <;> first | rfl | contradiction

end ProofSTT.Foundation.Behavior
