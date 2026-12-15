import ProofSTT.Foundation.Trace.Limits

/-! Graph comparison in both directions. -/
namespace ProofSTT.Foundation.Trace.Tests
open Ty
open T (encode)

-- The decoder can run arbitrary values or explicitly fail.
example : observes (decode [some .nil,none,some idVal]) (encode 2) (some idVal) :=
  decode_runs rfl
example : Execution.Fails (.call (decode [some .nil,none]) (encode 1)) :=
  decode_runs (n := 1) (o := none) (os := [some .nil,none]) rfl
example : (Cmd.call (test 3) (encode 3)).Runs .nil := by
  obtain ⟨_,u,k⟩ := test_runs 3 3
  exact (k.mpr rfl) ▸ u

-- Simultaneous equivalence includes probes, errors and repeated inputs.
example : Agree [numerals] := full.agree
example : Routable [numerals] := full.routable
example : ¬Agree [any] := infinity_insufficient.2
example : ¬Routable [empty] := by
  intro k
  obtain ⟨_,p,_⟩ := k.rich _ (.head _) none trivial []
  exact p.1
example (ρ : Model) (σ : Algebra.Static.Assignment) :
    Canonical.Equivalent [Canonical.natForm] ρ σ := Canonical.naturals ρ σ
example (ρ : Model) (σ : Algebra.Static.Assignment) :
    ¬Canonical.Equivalent [.nil] ρ σ := Canonical.no_singleton _ _
example (ρ : Model) (σ : Algebra.Static.Assignment) :
    ¬Static.Relation.Sub σ (Canonical.form Canonical.source) (Canonical.form Canonical.target) :=
  (Canonical.gap ρ σ).2

-- Removing all strictly positive numbers from the numerals leaves only zero.
def positive := numerals ⋒ ∼ₜone Val.nil
example : ¬Agree [numerals,positive] := by
  intro h
  have b := rich_iff.mp h.reverse.routable.rich
  let P := fun A => A = positive
  have w : leftover [numerals,positive] numerals P .nil :=
    ⟨⟨0,rfl⟩,by rintro _ _ rfl m; exact m.2 rfl⟩
  obtain ⟨x,⟨k,e⟩,u⟩ := (b _ (.head _)).2 P ⟨_,w⟩ [.nil]
  exact e positive (.tail _ (.head _)) rfl ⟨k,fun m => u (List.mem_singleton.mpr m)⟩

end ProofSTT.Foundation.Trace.Tests
