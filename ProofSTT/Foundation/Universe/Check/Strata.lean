import ProofSTT.Foundation.Universe.Strata.Facts

/-!
Derivations for the hierarchy. A numerical universe variable
requires an actual typing derivation. A change of domain requires
evidence of heredity, with separate evidence for each size step.
-/
namespace ProofSTT.Foundation.Universe.Check
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u
open Strata

inductive Layer where
  | outer
  | start
  | grow (d : Term)
  | index (j : Term)
  | limit
  | closed (d : Term)
  | self (d : Term)
  | outside (d : Term)
  | smaller (d e : Term)
  | compare (d e : Term)
  | gap (d e : Term)
  | embed (d e : Term)
  | lift (d e a : Term)
  | size (d : Term)
  | zero
  | stepAt (j : Term)
  | upper (j : Term)
  | least (d : Term)
  | bound (d a : Term)
  | cut (d j : Term)
  | room (d j : Term)
  | ceiling (d : Term)
  | full (a : Term)
  | forallIntro (p : Term)
  | induction (p : Term)
  | specialize (d p : Term)
  deriving Repr

namespace Layer

def title : Layer → Term
  | .outer => stratum names
  | .start => stratum (inner 0)
  | .grow d => stratum (nextTy d)
  | .index j => stratum (towerAt j)
  | .limit => stratum limitTy
  | .closed d => closedTy d
  | .self d => notP (named d d)
  | .outside d => notP (named d (domainTy d))
  | .smaller d e => equivalent (notP (inc e d)) (named e d)
  | .compare d e => .join (named e d) (.join (eqv d e) (named d e))
  | .gap d e => .join (inc d e) (inc (nextTy e) d)
  | .embed d e => inc d e
  | .lift _ e a => named e a
  | .size d => equivalent (small d) (notP (inc names d))
  | .zero => eqv (towerAt truth) (inner 0)
  | .stepAt j => eqv (towerAt (.prod truth j)) (nextTy (towerAt j))
  | .upper j => inc (towerAt j) limitTy
  | .least d => inc limitTy d
  | .bound d a => inc (model d a) (domainTy d)
  | .cut d j => eqv (inModel d j (towerAt (.var 0))) (.meet d (towerAt j))
  | .room d j => equivalent (inModel d j (small (towerAt (.var 0)))) (named d (towerAt j))
  | .ceiling d => eqv (model d limitTy) (.meet d limitTy)
  | .full a => eqv (model names a) a
  | .forallIntro p | .induction p => throughout p
  | .specialize d p => p.inst d

def facts : Layer → List Term
  | .grow d | .closed d | .size d | .ceiling d => [stratum d]
  | .index j | .stepAt j | .upper j => [typed j numbers]
  | .outside d | .bound d _ => [closedTy d]
  | .smaller d e | .compare d e | .gap d e => [stratum d,stratum e]
  | .embed d e => [stratum d,stratum e,named e d]
  | .lift d e a => [stratum d,stratum e,named e d,inc a (domainTy d)]
  | .least d => [closedTy d,every numbers (inc (towerAt (.var 0)) d.up)]
  | .cut d j | .room d j => [stratum d,typed j numbers]
  | .specialize d p => [stratum d,throughout p]
  | _ => []

def need (n : Nat) (Γ : Omega.Check.Context) : Layer → List Omega.Check.Goal
  | .forallIntro p => [fact (n+1) ((truth,stratum (.var 0)) :: Omega.Check.liftCtx Γ) p]
  | .induction p => [fact (n+1) ((truth,prior p) :: (truth,stratum (.var 0)) :: Omega.Check.liftCtx Γ) p]
  | r => r.facts.map (fact n Γ)

def step (r : Layer) (g : Omega.Check.Goal) := claim g r.title (r.need g.depth g.ctx)

theorem sound (r : Layer) (g : Omega.Check.Goal) (h : Solved.{u} (r.step g)) : Valid.{u} g := by
  apply claim_sound h
  intro ρ e k
  cases r <;> simp only [title,need,facts,List.map] at k ⊢
  case outer => rw [holds_stratum,eval_names]; exact outer_hereditary
  case start => rw [holds_stratum,eval_inner]; exact hereditary _
  case grow =>
    rw [holds_stratum,eval_next]
    exact (holds_stratum.mp (Valid.fact ((solved_one ..).mp k) e)).successor
  case index =>
    obtain ⟨_,m⟩ := holds_index (Valid.fact ((solved_one ..).mp k) e)
    rw [holds_stratum,eval_at m]; exact hereditary _
  case limit => rw [holds_stratum,eval_limit]; exact limit_closed
  case closed => exact (holds_closed ..).mpr (holds_stratum.mp (Valid.fact ((solved_one ..).mp k) e)).toClosed
  case self => rw [holds_not,holds_named]; exact no_universe _
  case outside =>
    rw [holds_not,holds_named,eval_domain]
    exact no_domain ((holds_closed ..).mp (Valid.fact ((solved_one ..).mp k) e))
  case smaller =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    rw [holds_equivalent,holds_not,holds_inc,holds_named]
    exact strict_iff (holds_stratum.mp (p.fact e)) (holds_stratum.mp (q.fact e))
  case compare =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    rcases trichotomy (holds_stratum.mp (p.fact e)) (holds_stratum.mp (q.fact e)) with m|m|m
    · exact .inl ((holds_named ..).mpr m)
    · exact .inr (.inl ((holds_eqv ..).mpr m))
    · exact .inr (.inr ((holds_named ..).mpr m))
  case gap =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    rcases Strata.gap (holds_stratum.mp (p.fact e)) (holds_stratum.mp (q.fact e)) with m|m
    · exact .inl ((holds_inc ..).mpr m)
    · exact .inr ((holds_inc ..).mpr (by rw [eval_next]; exact m))
  case embed =>
    obtain ⟨p,q,s⟩ := (solved_three ..).mp k
    exact (holds_inc ..).mpr (contains (holds_stratum.mp (p.fact e))
      (holds_stratum.mp (q.fact e)) ((holds_named ..).mp (s.fact e)))
  case lift =>
    obtain ⟨p,q,s,t⟩ := (solved_four ..).mp k
    have m := (holds_inc ..).mp (t.fact e)
    rw [eval_domain] at m
    exact (holds_named ..).mpr (Strata.subsets (holds_stratum.mp (p.fact e))
      (holds_stratum.mp (q.fact e)) ((holds_named ..).mp (s.fact e)) m)
  case size =>
    rw [holds_equivalent,holds_not,holds_inc]
    exact extra_layer (holds_stratum.mp (Valid.fact ((solved_one ..).mp k) e))
  case zero => rw [holds_eqv,eval_at (i := 0) rfl,eval_inner]
  case stepAt j =>
    obtain ⟨i,m⟩ := holds_index (Valid.fact ((solved_one ..).mp k) e)
    have t : eval ρ (.prod truth j) = one (num (i+1)) := by
      rw [eval_prod,eval_truth,m,product_one]; rfl
    rw [holds_eqv,eval_at t,eval_next,eval_at m]; rfl
  case upper =>
    obtain ⟨i,m⟩ := holds_index (Valid.fact ((solved_one ..).mp k) e)
    rw [holds_inc,eval_at m,eval_limit]; exact stage_limit i
  case least =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    exact (holds_inc ..).mpr ((cofinal ((holds_closed ..).mp (p.fact e))).mpr (q.fact e))
  case bound =>
    rw [holds_inc,eval_model,eval_domain]
    exact Strata.bound ((holds_closed ..).mp (Valid.fact ((solved_one ..).mp k) e)) _ _
  case cut =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    exact (holds_eqv ..).mpr (cut_at (holds_stratum.mp (p.fact e)) (q.fact e))
  case room =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    exact holds_equivalent.mpr (room_at (holds_stratum.mp (p.fact e)) (q.fact e))
  case ceiling =>
    rw [holds_eqv,eval_model,eval_meet,eval_limit]
    exact local_limit (holds_stratum.mp (Valid.fact ((solved_one ..).mp k) e))
  case full => rw [holds_eqv,eval_outer]
  case forallIntro =>
    rw [holds_throughout]
    intro U c
    exact Valid.fact ((solved_one ..).mp k) ((e.lift U).cons (prove (holds_stratum.mpr c)))
  case induction p =>
    apply induction_rule
    rw [holds_progressive]
    intro U c ih
    exact Valid.fact ((solved_one ..).mp k)
      (((e.lift U).cons (prove ((holds_stratum (d := .var 0)).mpr c))).cons (prove ((holds_prior (p := p)).mpr ih)))
  case specialize =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    rw [holds,eval_inst]
    exact holds_throughout.mp (q.fact e) _ (holds_stratum.mp (p.fact e))

end Layer
end ProofSTT.Foundation.Universe.Check
