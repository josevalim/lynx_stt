import ProofSTT.Foundation.RefinementProof

/-!
Deriving termination and dependent postconditions for general recursive
closures. A proof may restrict recursive calls to any previously justified
set X. Unlike structural recursion on a runtime list, the measure is an
object-language least fixed point and does not change the execution.
-/
namespace ProofSTT.Foundation
open T

/-- The inputs on which f returns successfully with postcondition b. -/
def T.good (f b : T) := collect (inc f.up (.total (.var 0) b))

theorem T.up_under (a : T) : a.up.under = a.up.up := by
  simp only [up,under,rename_comp]; rfl

theorem T.up_good (f b : T) : (good f b).up = good f.up b.under := by
  change collect (inc f.up.under (.total (.var 0) b.under)) = _
  rw [up_under]; rfl

theorem T.good_iff (ρ : Model) {f : T} (b : T) {F : Val}
    (h : f.den ρ = Ty.one F) (x : Val) :
    (good f b).den ρ x ↔ (Cmd.call F x).Has (b.den (push (Ty.one x) ρ)) := by
  rw [good,den,collect_iff _ _ _ (inc_prop _ _),holds_inc,eval_up]
  rw [show eval ordinary ρ f = Ty.one F from h,one_sub]
  change (total (.var 0) b).den _ F ↔ _
  rw [total_iff]
  constructor
  · exact fun k => k.2 x rfl
  · rintro ⟨y,r,m⟩
    exact ⟨ordinary.success_callable r,by rintro _ rfl; exact ⟨y,r,m⟩⟩

namespace D

variable {Γ : Context} {a b f t x : T}

def goodIn (b : T) (s : D Γ truth (single x)) (h : D Γ f (.total x (b.inst x))) :
    D Γ x (good f b) := by
  apply collectIn _ s
  change D Γ truth (inc (f.up.inst x) (.total x (b.inst x)))
  rw [inst_up]
  exact h.reflect

def goodOut (s : D Γ truth (single x)) (h : D Γ x (good f b)) :
    D Γ f (.total x (b.inst x)) := by
  have k := extractInc s h
  rw [inst_up] at k
  exact k

def restrictPi (m : D Γ f (.pi a b)) : D Γ a (good f b) := by
  apply cut m
  apply value
  rw [up_good]
  exact goodIn _ (fresh _ _) (piElim (hyp 2) (fresh _ _) (bound _ _))

def extendPi (c : D Γ f funs) (m : D Γ a (good f b)) : D Γ f (.pi a b) := by
  apply both c
  apply cut m
  let Δ := (a,good f b) :: Γ
  have k : D (extend Δ a) (.var 0) (good f.up b.under) :=
    (bound _ _).trans (hyp 2 (by rw [← up_good]; rfl))
  have v := goodOut (fresh _ _) k
  rw [here] at v
  exact interR v

/-- An induction hypothesis on X, independent of the program syntax.
The second index of b refers back to the original context. -/
def recursiveStep (t f b : T) :=
  everyType (imp (inc (.var 0) t.mu.up)
    (imp (inc f.up (.pi (.var 0) b.under)) (inc f.up (.pi t b.under))))

def applyStep (h : D Γ truth (recursiveStep t f b))
    (sub : D Γ x t.mu) (m : D Γ f (.pi x b)) : D Γ f (.pi (t.inst x) b) := by
  have k := h.instantiate x
  change D Γ truth (imp (inc x (t.mu.up.inst x))
    (imp (inc (f.up.inst x) (.pi x (b.under.bind (liftSub (push x T.var)))))
      (inc (f.up.inst x) (.pi (t.inst x) (b.under.bind (liftSub (push x T.var))))))) at k
  rw [inst_up,inst_up,inst_under] at k
  exact read ((k.mp sub.reflect).mp m.reflect)

def recursiveOf (t f b : T) (c : D Γ f funs) (mono : D Γ truth t.increasing)
    (h : D Γ truth (recursiveStep t f b)) : D Γ f (.pi t.mu b) := by
  apply extendPi c
  apply inductionOf t _ mono
  apply restrictPi
  exact applyStep h (left (refl _)) (extendPi c (right (refl _)))

def assumeInc {p : T} (u : D ((a,b)::Γ) truth p) : D Γ truth (imp (inc a b) p) := by
  apply split a b u.inr
  have pos := squashIntro (fresh Γ (diff a b)) (bound _ _)
  have no : D (extend Γ (diff a b)) (inc a.up b.up) (.neg truth) :=
    (contradiction pos.left (right (refl _))).trans (absurd _)
  exact ((refl truth).both no.disjoint).inl

def recursive (t f b : T) (c : D Γ f funs)
    (step : D ((f.up,.pi (.var 0) b.under)::(.var 0,t.mu.up)::liftCtx Γ)
      f.up (.pi t b.under)) (pos : t.positive := by decide) : D Γ f (.pi t.mu b) := by
  apply recursiveOf t f b c (increasing t pos)
  -- Treat both induction premises as local subtype hypotheses.
  apply generalize
  exact assumeInc (assumeInc step.reflect)

end D
end ProofSTT.Foundation
