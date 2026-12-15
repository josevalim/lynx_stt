import ProofSTT.Foundation.Visibility.Certificate
import ProofSTT.Foundation.Visibility.Decision.Rewriting
import ProofSTT.Foundation.Examples

/-! Exact scope of elimination and proof-producing specializations. -/
namespace ProofSTT.Foundation.Boundary.Visibility.Tests
open T Ty Compiler
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

example (v) : nested v → Expressive (one v) := individually
example : ¬Expressive nested := unbounded
example : Expressive awake := expressive
example : ¬∃ t, Probe awake t ∧ radius t ≤ 1 := fun k => by
  have := (optimal 1).mp k
  contradiction
example : ¬ Expressive (one Val.nil) := by
  intro h
  obtain ⟨n,k⟩ := (Visibility.exact _).mp h
  cases (nil_ball ..).mp (k _ rfl)

def nestedOpen := T.iUnion (.var 0)
  (.all (.prod (.var 1) (.arr (.var 0) (.var 2))))
example : (Compiler.compile nestedOpen).scopedAt 1 := Compiler.scoped_compile rfl
example : plain (Compiler.compile nestedOpen) := plain_compile _
example (ρ : Model) : (Compiler.compile nestedOpen).den ρ = (restrict nestedOpen).den ρ :=
  same_restriction _ _
example (ρ : Model) : ¬(Compiler.compile (totality .nil)).den ρ Selective.fn :=
  fun m => inactive ((compile_iff ..).mp m).1
example (ρ : Model) : (Case.wide.run .nil).den ρ ≠ (totality .nil).den ρ := by
  intro e
  obtain ⟨_,rfl,u⟩ := (Case.correct_iff ..).mp e
  exact u rfl

example : ¬∃ r, Generates Decision.twoChoices r := by
  intro h
  exact Decision.no_selector ((weak_iff _).mpr h)
example : ¬Decision.Compiles Decision.twoChoices Point.idFn := Decision.no_program _
example (s) : ¬Decision.Rewrites Decision.twoChoices s := Decision.no_rewriter s

def result (a b : T) (u : D [] a b) := convert ⟨[],u.certificate⟩
example : Evidence ⟨[],Examples.wideDomain.certificate⟩ .wide T.nat :=
  ⟨Examples.wideDomain.checked rfl rfl,rfl,rfl⟩
example : Evidence ⟨[],Selective.exact.certificate⟩ .nil (domain (.lit Selective.fn)) :=
  ⟨Selective.exact.checked rfl rfl,rfl,rfl⟩
example : Evidence ⟨[],Examples.emptyDomain.certificate⟩ .empty (diff T.nat T.nat) :=
  ⟨Examples.emptyDomain.checked rfl rfl,rfl,rfl⟩

-- A similar shape, an invalid premise and an open term cannot trigger conversion.
#guard (result _ _ (D.refl (squash (diff .nil .nil)))).isNone
#guard (convert ⟨[],⟨truth,squash (diff .nil .nil),[.order .refl]⟩⟩).isNone
#guard (convert ⟨[],⟨.var 0,.bot,[.order .bot]⟩⟩).isNone
#guard (result _ _ (D.refl .bot)).isSome
#guard (result _ _ (D.reflectEq (D.refl .nil) (D.refl _))).isSome
#guard (result _ _ Examples.wideDomain).isSome
#guard !(Certificate.check ⟨truth,Compiler.compile truth,[.call .expose,.order .refl]⟩)
#guard !(Certificate.check ⟨Compiler.compile truth,.bot,[.call .restore]⟩)

end ProofSTT.Foundation.Boundary.Visibility.Tests
