import ProofSTT.Foundation.ContractProof

/-!
Extensionality for total sections with a common singleton result at
each index. The conclusion compares successful graphs. It can also
compare all three outcomes when the input type is the whole domain.
-/
namespace ProofSTT.Foundation.D
open T

variable {Γ : Context} {a b f g x : T}

def piParts (a b : T) : D Γ (.pi a b) (.meet (.partialPi a b) a.totality) := by
  let k := piElim (f := .pi a.up b.under) (b := b.under) (refl _)
    (fresh Γ a) (bound _ _)
  rw [here] at k
  exact ((left (refl _)).both (interR k.projectL)).both
    ((piMono (refl _) (greatest b)).trans (piTotal a top))

def fromParts (a b : T) : D Γ (.meet (.partialPi a b) a.totality) (.pi a b) := by
  apply piIntro (left (left (refl _)))
  have partialAt := interL (.arr (.var 0) b.under) (fresh Γ a) (bound _ _) (refl _)
  change D _ _ (.arr (.var 0) (b.under.inst (.var 0))) at partialAt
  rw [here] at partialAt
  exact ((left (right partialAt)).both
    (right (total (bound _ _) (refl _)))).trans (combine _ _)

def piLaw (a b : T) : D Γ truth (eqv (.pi a b) (.meet (.partialPi a b) a.totality)) :=
  reflectEq (piParts ..) (fromParts ..)

/-- An input-indexed specification by singleton types determines
the successful graph of a total program on its domain. -/
def graphSub (hf : D Γ truth (typed f (.pi a b)))
    (hg : D Γ truth (typed g (.pi a b)))
    (point : D Γ truth (every a (single b))) : D Γ (graphOn f a) (graphOn g a) := by
  let facts := T.meet (typed f (.pi a b)) (.meet (typed g (.pi a b)) (every a (single b)))
  apply cut (hf.both (hg.both point))
  apply sigmaMono (refl _)
  let Δ := extend ((truth,facts)::Γ) a
  have k : D Δ truth (.meet (typed f.up (.pi a.up b.under))
      (.meet (typed g.up (.pi a.up b.under)) ((every a (single b)).up))) :=
    hyp 2 (by simp only [typed,← up_single]; rfl)
  let s := fresh ((truth,facts)::Γ) a
  let d := bound ((truth,facts)::Γ) a
  have m := specializeV (p := (single b).under) k.projectR.projectR s d
  rw [here] at m
  have u := application k.projectL (s.both d.reflect)
  have v := application k.projectR.projectL (s.both d.reflect)
  rw [here] at u v
  exact u.projectR.read.trans (unique m v.projectL v.projectR.read)

def graphEq (hf : D Γ truth (typed f (.pi a b)))
    (hg : D Γ truth (typed g (.pi a b)))
    (point : D Γ truth (every a (single b))) : D Γ truth (agreeOn a f g) :=
  reflectEq (graphSub hf hg point) (graphSub hg hf point)

def noErrors (u : D Γ f (.arr top top)) : D Γ f.errors .bot := by
  apply cut u
  apply unionL
  apply unionL
  let Δ := extend (extend ((f,.arr top top)::Γ) top) (failsAt f.up (.var 0))
  have claim : D Δ f.up.up (.arr (.var 1) top) :=
    (hyp 4).trans (arr (greatest _) (refl _))
  have failed : D Δ (.var 0) (failsAt f.up.up (.var 1)) := hyp 1
  exact empty (hyp 0) ((failed.projectL.trans claim.reflect).contradiction failed.projectR)

def full (h : D Γ truth (typed f (.pi top b))) : D Γ f (.arr top top) :=
  (h.projectR.read.trans (piParts ..)).projectR.projectL

def behavior (hf : D Γ truth (typed f (.pi top b)))
    (hg : D Γ truth (typed g (.pi top b)))
    (point : D Γ truth (every top (single b))) : D Γ truth (behavioral f g) :=
  (graphEq hf hg point).both (reflectEq ((noErrors (full hf)).trans (absurd _))
    ((noErrors (full hg)).trans (absurd _)))

def identities (σ τ : Env) :
    D Γ truth (behavioral (.lam (.var 0) σ) (.lam (.var 0) τ)) :=
  behavior (b := .var 0) ((literal _).both (idPi top σ).reflect)
    ((literal _).both (idPi top τ).reflect) (universal (fresh _ _))

def apart {u v : Val} (h : u ≠ v) : D Γ (.lit u) (.neg (.lit v)) :=
  close (.order .apart) (by simp [Rule.step,Order.step,h])

def unequal {u v : Val} (h : u ≠ v) : D Γ truth (notP (same (.lit u) (.lit v))) :=
  (refl _).both ((squashEmpty (contradiction (right (refl _)) (left (apart h)))).trans
    (absurd _)).disjoint

def separate {σ τ : Env} (h : σ ≠ τ) : D Γ truth
    (andP (notP (same (.lam (.var 0) σ) (.lam (.var 0) τ)))
      (behavioral (.lam (.var 0) σ) (.lam (.var 0) τ))) :=
  (unequal (by simpa using h)).both (identities σ τ)

end ProofSTT.Foundation.D
