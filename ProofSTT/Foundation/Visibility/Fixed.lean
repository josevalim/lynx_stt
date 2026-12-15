import ProofSTT.Foundation.Visibility.Active

/-! No single plain constructor works for every input type, even if it is
promised to be inhabited. Fixing the domain is quite different. -/
namespace ProofSTT.Foundation.Boundary.Visibility
open Ty Execution T
open Point (idFn atId)

variable {a b : T} {A B S : VTy} {ρ σ : Model} {v x y z f : Val} {n k : Nat}

def Wide (A : VTy) := ∃ x, A x ∧ x ≠ .nil

theorem narrow (h : ¬ Wide A) : A = empty ∨ A = one .nil := by
  by_cases e : A .nil
  · right
    exact Ty.ext (fun x m => Classical.byContradiction (fun u => h ⟨x,m,u⟩))
      ((one_sub ..).mpr e)
  left
  exact Ty.ext (fun x m => h ⟨x,m,by rintro rfl; contradiction⟩) (fun _ m => m.elim)

theorem required (d : Wide (a.den ρ)) (h : (total a b).den ρ f) : awake f := by
  obtain ⟨x,p,m⟩ := d
  obtain ⟨y,e,_⟩ := ((total_iff ..).mp h).2 x p
  exact productive e m

theorem on_wide (d : Wide (a.den ρ)) :
    (restrict (total a b)).den ρ = (total a b).den ρ := by
  rw [restrict_eq]
  exact Ty.ext (fun _ h => h.2) (fun _ h => ⟨required d h,h⟩)

def atNil (b : T) : T := .diff (.arr .nil b) (.arr .nil .bot)

theorem on_nil (h : a.den ρ = one .nil) :
    (atNil b).den ρ = (total a b).den ρ := by
  rw [den_total,h]
  funext f; apply propext
  change (ordinary (one .nil) (b.den ρ) ⋒ ∼ₜ ordinary (one .nil) empty) f ↔ _
  rw [show (ordinary (one .nil) (b.den ρ) ⋒ ∼ₜ ordinary (one .nil) empty) f ↔
      (Cmd.call f .nil).Has (b.den ρ) from ordinary.success ..]
  exact ⟨fun m => ⟨ordinary.success_callable m.choose_spec.1,by rintro _ rfl; exact m⟩,
    fun k => k.2 _ rfl⟩

theorem on_empty (h : a.den ρ = empty) : funs.den ρ = (total a b).den ρ := by
  rw [den_total,h,den_funs]
  exact Ty.ext (fun _ p => ⟨p,fun _ e => e.elim⟩) (fun _ k => k.1)

theorem scope_total (h : a.scopedAt k) (t : b.scopedAt k) : (total a b).scopedAt k := by
  simp [total,diff,scopedAt,h,t]

theorem closed (ρ : Model) (h : a.scopedAt 0) : a.den ρ = a.den (fun _ => empty) :=
  T.closed_eval h (by intro i q; omega) _

/-- A fixed closed domain has a plain totality type, even if its domain
expression contains indexed unions. Choosing a case here is semantic. -/
theorem fixed_domain (h : a.scopedAt 0) (p : plain b) (s : b.scopedAt n) :
    ∃ t, plain t ∧ t.scopedAt n ∧ ∀ ρ, t.den ρ = (total a b).den ρ := by
  by_cases w : Wide (a.den (fun _ => empty))
  · have u : a.scopedAt n := T.weaken h (Nat.zero_le _)
    exact ⟨_,plain_restrict _,scoped_restrict (scope_total u s),
      fun ρ => on_wide ((closed ρ h).symm ▸ w)⟩
  rcases narrow w with d|d
  · exact ⟨funs,rfl,rfl,fun ρ => on_empty ((closed ρ h).trans d)⟩
  · exact ⟨atNil b,by simp [atNil,diff,plain,nil,fragment,p],
      by simp [atNil,diff,nil,scopedAt,s],fun ρ => on_nil ((closed ρ h).trans d)⟩

theorem fixed_totality (h : a.scopedAt 0) :
    ∃ t, plain t ∧ t.scopedAt 0 ∧ ∀ ρ, t.den ρ = (totality a).den ρ :=
  fixed_domain (b := top) h rfl rfl

end ProofSTT.Foundation.Boundary.Visibility
