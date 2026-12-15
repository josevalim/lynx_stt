import ProofSTT.Foundation.InductiveCalls

/-!
Derivations of the arrow decomposition, the exact-domain law and
success-to-strong subtyping. These compile to ordinary proof steps.
No instruction is added for domains, ranges, strictness or behavior.
-/
namespace ProofSTT.Foundation
open T

theorem T.up_image (f x : T) : (image f x).up = image f.up x.up := by
  change collect (returns f.up.under x.up.under (.var 0)) = _
  rw [up_under,up_under]; rfl

theorem T.bind_image (f x : T) (s : Nat → T) :
    (image f x).bind s = image (f.bind s) (x.bind s) := by
  change collect (returns (f.up.bind (liftSub s)) (x.up.bind (liftSub s)) (.var 0)) = _
  rw [bind_up,bind_up]; rfl

theorem T.inst_image (f x y : T) : (image f x).inst y = image (f.inst y) (x.inst y) :=
  bind_image ..

theorem T.up_domain (f : T) : f.domain.up = f.up.domain := by
  change collect (squash ((image f.up (.var 0)).rename (liftRen Nat.succ))) = _
  have h (f x : T) : (image f x).rename (liftRen Nat.succ) = image f.under x.under := by
    have e (a : T) : a.up.rename (liftRen (liftRen Nat.succ)) = a.under.up := by
      simp only [up,under,rename_comp]; rfl
    change collect (returns (f.up.rename (liftRen (liftRen Nat.succ)))
      (x.up.rename (liftRen (liftRen Nat.succ))) (.var 0)) = _
    rw [e,e]; rfl
  rw [h,up_under]; rfl

theorem T.inst_domain (f x : T) : f.domain.inst x = (f.inst x).domain := by
  change collect (squash ((image f.up (.var 0)).bind (liftSub (push x T.var)))) = _
  rw [bind_image,bind_up]; rfl

theorem T.inst_range (f x : T) : f.range.inst x = (f.inst x).range := by
  change iUnion top ((image f.up (.var 0)).bind (liftSub (push x T.var))) = _
  rw [bind_image,bind_up]; rfl

theorem T.up_strictDomain (a : T) : a.strictDomain.up = a.up.strictDomain := by
  change refinement funs (inc (domain (.var 0)) a.up.under) = _
  rw [up_under]; rfl

theorem T.up_strictCodomain (a : T) : a.strictCodomain.up = a.up.strictCodomain := by
  change refinement funs (inc (range (.var 0)) a.up.under) = _
  rw [up_under]; rfl

namespace D
variable {Γ : Context} {a b c f g x y : T}

def kind (a b : T) : D Γ (.arr a b) funs := close (.call .kind) rfl

def decompose (a b : T) : D Γ (.total a b) (.meet (.arr a b) (.totality a)) :=
  (left (refl _)).both (total (refl _) (greatest _))

def combine (a b : T) : D Γ (.meet (.arr a b) (.totality a)) (.total a b) :=
  (left (refl _)).both (right (right (refl _)))

def totalLaw (a b : T) : D Γ truth (eqv (.total a b) (.meet (.arr a b) (.totality a))) :=
  reflectEq (decompose _ _) (combine _ _)

def imageIn (s : D Γ truth (single y)) (h : D Γ f (.total x y)) :
    D Γ y (image f x) := by
  apply collectIn _ s
  change D Γ truth (inc (f.up.inst y) (.total (x.up.inst y) y))
  rw [inst_up,inst_up]; exact h.reflect

def imageOut (s : D Γ truth (single y)) (h : D Γ y (image f x)) :
    D Γ f (.total x y) := by
  have k := extractInc s h
  change D Γ (f.up.inst y) (.total (x.up.inst y) y) at k
  rw [inst_up,inst_up] at k; exact k

def domainIn (sf : D Γ truth (single f)) (sx : D Γ truth (single x))
    (h : D Γ f (.total x y)) : D Γ x f.domain := by
  apply collectIn _ sx
  change D Γ truth (squash ((image f.up (.var 0)).inst x))
  rw [inst_image,inst_up]
  exact squashIntro (result sf sx h).projectL (refl _)

def domainLower (sf : D Γ truth (single f)) (h : D Γ f a.totality) :
    D Γ a f.domain := by
  apply cut (sf.both h.reflect)
  apply value
  rw [up_domain]
  have k : D (extend ((truth,.meet (single f) (inc f a.totality))::Γ) a) truth
      (.meet (single f.up) (inc f.up a.up.totality)) := hyp 2 (by rw [← up_single]; rfl)
  exact domainIn k.projectL (fresh _ _) (k.projectR.read.trans (total (bound _ _) (refl _)))

def domainUpper (sf : D Γ truth (single f)) (h : D Γ f a.strictDomain) :
    D Γ f.domain a := by
  have k := extractInc sf h
  rw [inst_domain,inst_up] at k
  exact k

def exactDomain (a b : T) :
    D Γ truth (every (.meet (success a b) a.totality) (eqv (domain (.var 0)) a.up)) := by
  apply universal
  have k := bound Γ (.meet (success a b) a.totality)
  change D _ _ (.meet (.meet (.arr a.up b.up) a.strictDomain.up) a.up.totality) at k
  rw [up_strictDomain] at k
  exact reflectEq (domainUpper (fresh _ _) k.projectL.projectR)
    (domainLower (fresh _ _) k.projectR)

def rangeUpper (sf : D Γ truth (single f)) (h : D Γ f (.arr a b))
    (d : D Γ f.domain a) : D Γ f.range b := by
  let facts := T.meet (single f) (.meet (inc f (.arr a b)) (inc f.domain a))
  apply cut (sf.both (h.reflect.both d.reflect))
  apply unionL
  apply value
  let Δ := extend (extend ((truth,facts)::Γ) top) (image f.up (.var 0))
  have k : D Δ truth (.meet (single f.up.up) (.meet (inc f.up.up (.arr a.up.up b.up.up))
      (inc f.up.up.domain a.up.up))) :=
    hyp 4 (by rw [← up_single,← up_single,← up_domain,← up_domain]; rfl)
  have m : D Δ (.var 0) (image f.up.up (.var 1)) := by
    rw [← show (image f.up (.var 0)).up = image f.up.up (.var 1) from up_image ..]
    exact hyp 1
  have ok := imageOut (fresh _ _) m
  have x := domainIn k.projectL (hyp 2) ok
  have membership := x.trans k.projectR.projectR.read
  have output := k.projectR.projectL.read.trans (arr membership (refl _))
  have full := (output.both (ok.trans (total (refl _) (greatest _)))).trans (combine _ _)
  exact m.trans (result k.projectL (hyp 2) full).projectR.read

def strictOutput (sf : D Γ truth (single f)) (h : D Γ f (.arr a b))
    (d : D Γ f.domain a) : D Γ f b.strictCodomain := by
  apply refinementIn _ sf (h.trans (kind _ _))
  change D Γ truth (inc ((range (.var 0)).inst f) (b.up.inst f))
  rw [inst_range,inst_up]
  exact (rangeUpper sf h d).reflect

def successStrong (a b : T) : D Γ (success a b) (strong a b) := by
  apply value
  have k := bound Γ (success a b)
  change D _ _ (.meet (.arr a.up b.up) a.strictDomain.up) at k
  rw [up_strictDomain] at k
  change D _ _ (.meet (.arr a.up b.up) b.strictCodomain.up)
  rw [up_strictCodomain]
  exact k.projectL.both (strictOutput (fresh _ _) k.projectL
    (domainUpper (fresh _ _) k.projectR))

/-- A call that can only diverge cannot produce an image member. -/
def noResult (sf : D Γ truth (single f)) (sx : D Γ truth (single x)) (h : D Γ f (.arr x .bot)) :
    D Γ (image f x) .bot := by
  apply cut (sf.both (sx.both h.reflect))
  apply value
  let facts := T.meet (single f) (.meet (single x) (inc f (.arr x .bot)))
  let Δ := extend ((truth,facts)::Γ) (image f x)
  have k : D Δ truth (.meet (single f.up) (.meet (single x.up) (inc f.up (.arr x.up .bot)))) :=
    hyp 2 (by rw [← up_single,← up_single]; rfl)
  have v := bound ((truth,facts)::Γ) (image f x)
  rw [up_image] at v
  have side := (imageOut (hyp 0) v).projectR
  -- {x} → Bottom witnesses the forbidden indexed union for any
  -- concrete input. Extract that input from the call premise.
  apply empty k.projectL
  apply contradiction _ side
  exact unionR (.arr (.var 0) .bot) k.projectR.projectL (refl x.up) k.projectR.projectR.read

def onlyOn (sf : D Γ truth (single f)) (h : D Γ f (.arr (.neg a) .bot)) :
    D Γ f.domain a := by
  apply trans _ (cancelNeg a)
  apply disjoint
  apply cut (sf.both h.reflect)
  apply value
  rw [show (T.neg f.domain).up = .neg f.domain.up from rfl,up_domain]
  let Δ := extend ((truth,.meet (single f) (inc f (.arr (.neg a) .bot)))::Γ) (.neg a)
  have k : D Δ truth (.meet (single f.up) (inc f.up (.arr (.neg a.up) .bot))) :=
    hyp 2 (by rw [← up_single]; rfl)
  have m : D Δ (.var 0) (.neg a.up) := hyp 1
  have no := noResult k.projectL (hyp 0) (k.projectR.read.trans (arr m (refl _)))
  apply disjoint
  apply away (hyp 0) _ (unionL (c := truth) (a := (image f.up.up (.var 0)).up) (b := truth) (refl truth))
  apply both (refl _)
  apply disjoint
  change D Δ (squash ((image f.up.up (.var 0)).inst (.var 0))) (.neg truth)
  rw [inst_image,inst_up]
  exact (squashEmpty no).trans (absurd _)

def strictInput (sf : D Γ truth (single f)) (h : D Γ f (.arr (.neg a) .bot)) :
    D Γ f a.strictDomain := by
  apply refinementIn _ sf (h.trans (kind _ _))
  change D Γ truth (inc ((domain (.var 0)).inst f) (a.up.inst f))
  rw [inst_domain,inst_up]
  exact (onlyOn sf h).reflect

end D
end ProofSTT.Foundation
