import ProofSTT.Foundation.Universe.Limit.Laws

/-!
Semantic truth for arbitrary old terms and for closed old inclusions.
A checker can import an old proof by replay. Merely writing the
truth query never supplies evidence for the result.
-/
namespace ProofSTT.Foundation.Universe.Limit
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Hierarchy (Domain SetAt Tier)
universe u

def interpretIn (e c : Term) :=
  ex (select (equations (.var 0)) (fetch (.var 0) e.up c.up))
def interpret (c : Term) := interpretIn truth c
def reflects := refineBy region (inc truth (interpret (.var 0)))

set_option maxHeartbeats 1500000 in
theorem equations_valid : (equations (.var 0)).valid 1 := by decide +kernel

theorem interpretIn_valid {e c : Term} {n} (s : e.valid n) (k : c.valid n) :
    (interpretIn e c).valid n := by
  have eq := Term.weaken equations_valid (Nat.succ_le_succ (Nat.zero_le n))
  have read : (fetch (.var 0) e.up c.up).valid (n+1) :=
    fiber_valid (fiber_valid (by simp [valid]) (Term.valid_up s)) (Term.valid_up k)
  simp [interpretIn,ex,select,valid,truth,eq,read]

theorem interpret_valid {c : Term} {n} (h : c.valid n) :
    (interpret c).valid n := interpretIn_valid rfl h

theorem reflects_valid : reflects.valid 0 := by
  have u : (interpret (.var 0)).valid 1 := interpret_valid rfl
  simp [reflects,refineBy,select,truth,inc,notP,squash,diff,valid,region_valid,u]

variable {ρ : Env.{u}} {e c : Term} {v : Obj.{u}}

theorem interpretIn_code (t : Term) (st : Stack v)
    (he : eval ρ e = one v) (hc : eval ρ c = one (runtime (code t))) :
    eval ρ (interpretIn e c) = lift (Term.eval (lookup v) t) := by
  funext x; apply propext
  simp only [interpretIn,eval_ex,eval_select,equations_iff,eval_fetch,eval_var,push,
    eval_up,he,hc,query_one]
  constructor
  · rintro ⟨R,k,m⟩; rwa [k.agrees t st] at m
  · exact fun h => ⟨semantic,exists_correct,by rw [exists_correct.agrees t st]; exact h⟩

theorem interpret_code (t : Term) (hc : eval ρ c = one (runtime (code t))) :
    eval ρ (interpret c) = lift (Term.eval Omega.emptyEnv t) := by
  have h := interpretIn_code (ρ := ρ) (e := truth) t .start rfl hc
  rwa [lookup_start] at h

theorem reflects_iff (ρ : Env.{u}) (t : Term) :
    eval ρ reflects (runtime (code t)) ↔ Term.holds Omega.emptyEnv t := by
  rw [reflects,eval_refine,eval_region,and_iff_right (show spread any _ from ⟨_,trivial,rfl⟩),
    holds_inc,eval_truth,one_le,interpret_code t rfl,← send_runtime,lift_send]
  rfl

theorem reflects_subtyping (ρ : Env.{u}) {a b : Term} (s : a.valid 0) (t : b.valid 0) :
    eval ρ reflects (runtime (code (inc a b))) ↔
      ∀ σ, Term.eval σ a ⊑ Term.eval σ b := by
  rw [reflects_iff,Term.holds_inc]
  exact ⟨fun p σ => by rw [Term.closed s σ Omega.emptyEnv,Term.closed t σ Omega.emptyEnv]
                       exact p,fun p => p Omega.emptyEnv⟩

theorem no_old_reflection (d : Term) (h : d.valid 0) (ρ : Env.{u}) :
    ¬∀ a b : Term, a.valid 0 → b.valid 0 →
      (Term.eval Omega.emptyEnv d (Omega.runtime (code (inc a b))) ↔
        eval ρ reflects (runtime (code (inc a b)))) :=
  fun k => Omega.Ceiling.no_inclusion_test d h
    (fun _ _ l r => (k _ _ l r).trans ((reflects_iff ρ _).trans (Term.holds_inc ..)))

end ProofSTT.Foundation.Universe.Limit
