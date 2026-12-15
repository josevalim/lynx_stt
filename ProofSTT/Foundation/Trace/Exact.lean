import ProofSTT.Foundation.Trace.FiniteTests

/-! Exact reverse-transfer criterion for Boolean combinations of
arrows with domains from a finite menu of closed data types. -/
namespace ProofSTT.Foundation.Trace.Canonical
open Ty Algebra.Static
open ProofSTT.Foundation.Static (data convert embed preserves embed_injective matching_edges canonical_embed)
open ProofSTT.Foundation.Static.Relation (Canonical covers send send_inj bijection canonical_graph)

variable {ds : List Form} {ρ : Model} {σ : Assignment} {x : Val} {v : Value}

theorem Equivalent.routable (w : usable ds) (h : Equivalent ds ρ σ) :
    Routable (domains ds ρ) := by
  intro xs
  obtain ⟨qs,t⟩ := lift_keys (nameable ρ ds xs)
  obtain ⟨f,k⟩ := (equivalent_iff w ρ σ).mp h qs (labels xs)
  have matched : ∀ A B, (A,B) ∈ checks (domains ds ρ) xs →
      (ordinary A B f ↔ Graph.arrow A B (labels xs)) := by
    intro A B m
    rw [← t] at m
    obtain ⟨q,z,e⟩ := List.mem_map.mp m
    have d := k q z
    unfold closures raw at d
    rw [e] at d
    exact d
  cases v : domains ds ρ with
  | nil => exact ⟨Execution.forever,trivial,by simp⟩
  | cons A S =>
    have a : A ∈ domains ds ρ := by rw [v]; exact .head _
    have c := ((matched A _ (List.mem_flatMap.mpr ⟨A,a,.head _⟩)).mpr (label_safe A xs)).1
    rw [← v]
    exact ⟨f,routes_of_checks c matched⟩

theorem exact (w : usable ds) (ρ σ) :
    Equivalent ds ρ σ ↔ Routable (domains ds ρ) :=
  ⟨Equivalent.routable w,fun k => of_reverse w k.reverse σ⟩

theorem separated (w : usable ds) (σ : Assignment) (s : Separated (active (domains ds ρ))) :
    Equivalent ds ρ σ ↔ Unbounded (domains ds ρ) := by
  rw [exact w,← rich_iff]
  exact ⟨Routable.rich,fun k => k.routable s⟩

theorem numeric (w : usable ds) (σ : Assignment) (s : active (domains ds ρ) ⊑ numerals) :
    Equivalent ds ρ σ ↔ Unbounded (domains ds ρ) :=
  separated w σ (numerals_separated s)

theorem one (a : Form) (w : data a) (ρ σ) (s : (convert a).den ρ ⊑ numerals) :
    Equivalent [a] ρ σ ↔ Infinite ((convert a).den ρ) := by
  rw [exact (fun t m => by cases List.mem_singleton.mp m; exact w),← criterion]
  exact single_iff s

def natForm := Form.least (.join .nil (.prod .nil (.var 0)))

theorem natForm_den (ρ : Model) : (convert natForm).den ρ = numerals :=
  funext fun v => propext (T.nat_den ρ v)

theorem naturals (ρ σ) : Equivalent [natForm] ρ σ := by
  have k := natForm_den ρ
  exact (one _ rfl ρ σ (by rw [k]; exact Ty.refl _)).mpr (by rw [k]; exact infinite_numbers)

theorem no_singleton (ρ σ) : ¬Equivalent [.nil] ρ σ := by
  intro h
  have p := (one .nil rfl ρ σ (fun _ m => ⟨0,m⟩)).mp h
  have q : Infinite (Ty.one .nil) := p
  obtain ⟨x,rfl,t⟩ := q [.nil]
  exact t (.head _)

end ProofSTT.Foundation.Trace.Canonical
