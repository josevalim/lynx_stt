import ProofSTT.Foundation.Universe.Strata.Polymorphism

/-! Uniform statements for a variable stratum or numerical index. -/
namespace ProofSTT.Foundation.Universe.Strata
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
universe u

variable {ρ : Env.{u}} {a b d p j : Term}
open Omega (typed)

def prior (p : Term) := everyType (imp
  (.meet (stratum (.var 0)) (named (.var 1) (.var 0))) p.under)
def equivalent (a b : Term) := Term.meet (imp a b) (imp b a)
def inModel (d j b : Term) := (model d.up b).inst j

theorem holds_equivalent : holds ρ (equivalent a b) ↔ (holds ρ a ↔ holds ρ b) := by
  rw [equivalent,holds_both,holds_imp,holds_imp]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

theorem holds_prior {U} : holds (push U ρ) (prior p) ↔
    ∀ V, Hereditary V → InU U V → holds (push V ρ) p := by
  have t (V) : holds (push V (push U ρ)) p.under ↔ holds (push V ρ) p := by
    rw [holds,eval_under,holds]
  simp only [prior,holds_type,holds_imp,holds_both,holds_stratum,holds_named,eval_var,push,t,and_imp]

theorem holds_index (h : holds ρ (typed j numbers)) : ∃ i, eval ρ j = one (num i) := by
  obtain ⟨_,e,t⟩ := holds_typed.mp h
  rw [eval_numbers] at t
  obtain ⟨i,rfl⟩ := t
  exact ⟨i,e⟩

theorem eval_inModel {i} (e : eval ρ j = one (num i)) :
    eval ρ (inModel d j b) = within (domain (eval ρ d)) (push (one (num i)) ρ) b := by
  rw [inModel,eval_inst,eval_model,eval_up,e]

theorem cut_at (c : Hereditary (eval ρ d)) (h : holds ρ (typed j numbers)) :
    eval ρ (inModel d j (towerAt (.var 0))) = eval ρ (.meet d (towerAt j)) := by
  obtain ⟨i,e⟩ := holds_index h
  rw [eval_inModel e,eval_meet,eval_at e,local_at (i := i) c (by
    rw [within,push,mask ((one_le ..).mpr (show domain (eval ρ d) (num i) from
      all_runtime c.toClosed _))])]

theorem room_at (c : Hereditary (eval ρ d)) (h : holds ρ (typed j numbers)) :
    holds ρ (inModel d j (small (towerAt (.var 0)))) ↔ holds ρ (named d (towerAt j)) := by
  obtain ⟨i,e⟩ := holds_index h
  rw [holds_named,eval_at e,holds,eval_inModel e]
  have r : within (domain (eval ρ d)) (push (one (num i)) ρ) (.var 0) = one (num i) :=
    mask ((one_le ..).mpr (all_runtime c.toClosed _))
  change satisfies _ _ _ ↔ _
  rw [← local_support (ρ := ρ) c i,local_small c,local_small c,local_inner c,local_at c r]

theorem extra_layer (c : Hereditary (eval ρ d)) :
    holds ρ (small d) ↔ ¬ eval ρ names ⊑ eval ρ d := by
  rw [holds_small,eval_names,proper_iff c]
  exact ⟨fun h m => h (Ty.ext c.names m),by intro m e; apply m; rw [e]; exact Ty.refl _⟩

theorem cofinal (c : Closed (eval ρ d)) :
    eval ρ limitTy ⊑ eval ρ d ↔
    holds ρ (every numbers (inc (towerAt (.var 0)) d.up)) := by
  rw [eval_limit,limit_le c,holds_every,eval_numbers]
  constructor
  · rintro h _ ⟨i,rfl⟩
    rw [holds_inc,eval_up,eval_at (i := i) rfl]; exact h i
  · intro h i
    have e := (holds_inc ..).mp (h _ (num_in i))
    rwa [eval_up,eval_at (i := i) rfl] at e

end ProofSTT.Foundation.Universe.Strata
