import ProofSTT.Foundation.Variance

/-!
Deriving leastness, folding, unfolding and induction. Even a monotone
definition outside the syntactic variance fragment can be used if the
user supplies a proof of its algebraic monotonicity proposition.
-/
namespace ProofSTT.Foundation

theorem T.up_mu (b : T) : b.mu.up = b.under.mu := rfl

theorem T.up_increasing (b : T) : b.increasing.up = b.under.increasing := by
  let r := liftRen (liftRen Nat.succ)
  have f : b.up.rename r = b.under.up := by
    simp only [up,under,rename_comp]
    congr 1
  have g : b.under.rename r = b.under.under := by
    simp only [under,rename_comp]
    congr 1
    funext j; cases j <;> rfl
  change everyType (everyType (imp (inc (.var 1) (.var 0))
    (inc (b.up.rename r) (b.under.rename r)))) = _
  rw [f,g]; rfl

namespace D
open T

variable {Γ : Context} {x y a b : T}

def applyIncreasing (t : T) (h : D Γ truth t.increasing) (u : D Γ x y) :
    D Γ (t.inst x) (t.inst y) := by
  let v := h.instantiate x
  change D Γ truth (everyType (imp (inc x.up (.var 0))
    (inc (t.up.bind (liftSub (push x T.var))) (t.under.bind (liftSub (push x T.var)))))) at v
  rw [bind_up,inst_under] at v
  let k := v.instantiate y
  change D Γ truth (imp (inc (x.up.inst y) y) (inc ((t.inst x).up.inst y) (t.inst y))) at k
  rw [inst_up,inst_up] at k
  exact read (k.mp u.reflect)

def unionEmpty (a : T) (u : D Γ x .bot) : D Γ (.iUnion x a) .bot :=
  cut u (unionL (empty (fresh _ _) ((bound _ _).trans (hyp 2))))

def guardIntro (x y : T) (u : D ((x,y)::Γ) a b) : D Γ a (guard (inc x y) b) := by
  apply split x y u.inr
  have w := squashIntro (fresh Γ (diff x y)) (bound _ _)
  have k : D (extend Γ (diff x y)) (inc x.up y.up) .bot := contradiction w.left (right (refl _))
  exact ((unionEmpty T.top.up k).trans (absurd _)).disjoint.inl

def least (t inv : T) (u : D Γ (t.inst inv) inv) : D Γ t.mu inv :=
  allL _ inv (casesOnJoin (exclude (whenIntro u.reflect top)) (refl _))

def foldOf (t : T) (h : D Γ truth t.increasing) : D Γ (t.inst t.mu) t.mu := by
  apply cut h
  apply allR
  apply guardIntro t (.var 0)
  let Δ := (t,T.var 0) :: liftCtx ((truth,t.increasing)::Γ)
  have k : D Δ truth t.under.increasing := hyp 1 (by rw [← T.up_increasing]; rfl)
  have w : D Δ t.under.mu (.var 0) := least _ _ (by rw [here]; exact hyp 0)
  have d := applyIncreasing t.under k w
  rw [here,← T.up_mu,inst_shift] at d
  exact d.trans (hyp 0)

def unrollOf (t : T) (h : D Γ truth t.increasing) : D Γ t.mu (t.inst t.mu) :=
  least _ _ (applyIncreasing t h (foldOf t h))

def inductionOf (t inv : T) (h : D Γ truth t.increasing)
    (step : D Γ (t.inst (.meet t.mu inv)) inv) : D Γ t.mu inv :=
  (least t (.meet t.mu inv)
    (((applyIncreasing t h (left (refl _))).trans (foldOf t h)).both step)).projectR

def fold (t : T) (h : t.positive := by decide) : D Γ (t.inst t.mu) t.mu :=
  foldOf t (increasing t h)

def unroll (t : T) (h : t.positive := by decide) : D Γ t.mu (t.inst t.mu) :=
  unrollOf t (increasing t h)

def induction (t inv : T) (step : D Γ (t.inst (.meet t.mu inv)) inv)
    (h : t.positive := by decide) : D Γ t.mu inv :=
  inductionOf t inv (increasing t h) step

end D
end ProofSTT.Foundation
