import ProofSTT.Foundation.FixedProof
import ProofSTT.Foundation.Postfixed

/-! Derive coinduction, folding and unfolding from existing proof
instructions. No additional fixed point rule is required. -/
namespace ProofSTT.Foundation
namespace D
open T

variable {Γ : Context} {x y a b : T}

def coinduct (t inv : T) (u : D Γ inv (t.inst inv)) : D Γ inv t.nu :=
  exR _ inv (whenIntro u.reflect inv)

def coUnrollOf (t : T) (h : D Γ truth t.increasing) : D Γ t.nu (t.inst t.nu) := by
  apply cut h
  apply exL
  apply split (.var 0) t
  · let Δ := (T.var 0,t) :: liftCtx ((truth,t.increasing)::Γ)
    have k : D Δ truth t.under.increasing := hyp 1 (by rw [← T.up_increasing]; rfl)
    have w : D Δ (.var 0) t.under.nu := coinduct _ _ (by rw [here]; exact hyp 0)
    have d := applyIncreasing t.under k w
    rw [here,← T.up_nu,inst_shift] at d
    exact (unionL (refl _)).trans ((hyp 0).trans d)
  · have w := squashIntro (fresh (liftCtx ((truth,t.increasing)::Γ)) (diff (.var 0) t)) (bound _ _)
    have k := contradiction w.left (right (refl _))
    exact (unionEmpty (.var 2) k).trans (absurd _)

def coFoldOf (t : T) (h : D Γ truth t.increasing) : D Γ (t.inst t.nu) t.nu :=
  coinduct _ _ (applyIncreasing t h (coUnrollOf t h))

def coinductionOf (t inv : T) (h : D Γ truth t.increasing)
    (step : D Γ inv (t.inst (.join t.nu inv))) : D Γ inv t.nu :=
  (refl inv).inr.trans (coinduct t (.join t.nu inv)
    (casesOnJoin ((coUnrollOf t h).trans (applyIncreasing t h (refl _).inl)) step))

def coUnroll (t : T) (h : t.positive := by decide) : D Γ t.nu (t.inst t.nu) :=
  coUnrollOf t (increasing t h)

def coFold (t : T) (h : t.positive := by decide) : D Γ (t.inst t.nu) t.nu :=
  coFoldOf t (increasing t h)

def coinduction (t inv : T) (step : D Γ inv (t.inst (.join t.nu inv)))
    (h : t.positive := by decide) : D Γ inv t.nu :=
  coinductionOf t inv (increasing t h) step

end D
end ProofSTT.Foundation
