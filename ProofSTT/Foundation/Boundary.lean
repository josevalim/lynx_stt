import ProofSTT.Foundation.Locality
import ProofSTT.Foundation.Selective

/-! No plain constructor tests totality uniformly on all inhabited domains. -/
namespace ProofSTT.Foundation.Boundary
open T Ty Execution

def visible := one Val.nil ⋓ one Selective.fn

theorem visible_closed : Closed visible where
  components := by rintro x y (e|e) <;> cases e
  call := by
    rintro _ (rfl|rfl) h x m
    · contradiction
    by_cases q : x = .nil
    · exact .inl q
    have d := (@Selective.outside []).proves.valid (fun _ => empty) (by simp [Satisfies])
      Selective.fn rfl
    exact (m ((ordinary.diverges ..).mp ((ordinary.one_iff ..).mpr ⟨h,d.2 x q⟩)).2).elim
  result := by
    rintro _ (rfl|rfl) x y m
    · exact False.elim (ordinary.success_callable m)
    have h : successfulDomain Selective.fn x := ⟨y,m⟩
    rw [Selective.successful] at h
    cases h
    exact .inl (Cmd.deterministic m ⟨3,rfl⟩)

/-- The two test inputs both contain [] and agree on every observation
available at the selective closure. They differ on one diverging input. -/
theorem no_total_inhabited :
    ¬∃ t : T, plain t ∧ ∀ ρ : Model, ρ 0 .nil → t.den ρ = (totality (.var 0)).den ρ := by
  rintro ⟨t,p,e⟩
  let ρ : Model := fun _ => one .nil
  let σ : Model := fun _ => one .nil ⋓ one (.atom "other")
  have agree : Agrees visible ρ σ := by
    rintro n _ (rfl|rfl) <;> simp [σ,ρ,Ty.join,one,Selective.fn]
  have k := locality visible_closed p agree Selective.fn (.inr rfl)
  rw [e ρ rfl,e σ (.inl rfl),totality_iff,totality_iff,Selective.successful] at k
  have bad := (k.mp ⟨trivial,Ty.refl _⟩).2 (.atom "other") (.inr rfl)
  cases bad

end ProofSTT.Foundation.Boundary
