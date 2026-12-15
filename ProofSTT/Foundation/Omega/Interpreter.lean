import ProofSTT.Foundation.Omega.Laws
import ProofSTT.Foundation.Hierarchy.Rank.Limit

/-!
One closed type at the limit expresses truth of *all* closed finite
inclusions. This is a semantic interpretation. The checker still needs
an explicit proof of any translated claim.
-/
namespace ProofSTT.Foundation.Omega
open Ty Term
open Hierarchy (zero)
open Hierarchy.Rank (code)

def interpretIn (e c : Term) :=
  ex (select (equations (.var 0)) (fetch (.var 0) e.up c.up))
def interpret (c : Term) := interpretIn truth c
def uniform (j c : Term) := Term.meet (rankAt j) (interpret c)
def self := refineBy (region 0) (inc (.var 0) (interpret (.var 0)))
def reflects := refineBy (region 0) (inc truth (interpret (.var 0)))

theorem equations_valid : (equations (.var 0)).valid 1 := by decide +kernel

theorem interpretIn_valid {e c : Term} {n} (s : e.valid n) (k : c.valid n) :
    (interpretIn e c).valid n := by
  have eq := weaken equations_valid (Nat.succ_le_succ (Nat.zero_le n))
  have read : (fetch (.var 0) e.up c.up).valid (n+1) :=
    fiber_valid (fiber_valid (by simp [valid]) (valid_up s)) (valid_up k)
  simp [interpretIn,ex,select,valid,truth,eq,read]

theorem interpret_valid {c : Term} {n} (h : c.valid n) : (interpret c).valid n :=
  interpretIn_valid rfl h

theorem uniform_valid {j c : Term} {n} (u : j.valid n) (h : c.valid n) : (uniform j c).valid n :=
  Bool.and_eq_true_iff.mpr ⟨rankAt_valid u,interpret_valid h⟩

theorem self_valid : self.valid 0 := by
  have u : (interpret (.var 0)).valid 1 := interpret_valid rfl
  simp [self,refineBy,select,truth,inc,notP,squash,diff,valid_region,valid,u]

theorem reflects_valid : reflects.valid 0 := by
  have u : (interpret (.var 0)).valid 1 := interpret_valid rfl
  simp [reflects,refineBy,select,truth,inc,notP,squash,diff,valid_region,valid,u]

variable {ρ : Env} {e c j : Term} {u : Obj}

theorem interpretIn_code (t : Hierarchy.Term) (st : Stack u)
    (he : eval ρ e = one u) (hc : eval ρ c = one (runtime (code t))) :
    eval ρ (interpretIn e c) = eval (lookup u) (translate t) := by
  funext x; apply propext
  simp only [interpretIn,eval_ex,eval_select,equations_iff,eval_fetch,eval_var,push,
    eval_up,he,hc,query_one]
  constructor
  · rintro ⟨R,k,m⟩
    rwa [k.agrees t st] at m
  · exact fun h => ⟨semantic,exists_correct,by rw [exists_correct.agrees t st]; exact h⟩

theorem interpret_code (t : Hierarchy.Term) (hc : eval ρ c = one (runtime (code t))) :
    eval ρ (interpret c) = eval emptyEnv (translate t) :=
  interpretIn_code t .start rfl hc

theorem interpret_slice (t : Hierarchy.Term) (i : Nat)
    (hc : eval ρ c = one (runtime (code t))) :
    slice i (eval ρ (interpret c)) = Hierarchy.Term.eval zero i t := by
  rw [interpret_code t hc,translate_eval]; rfl

theorem uniform_code (t : Hierarchy.Term) (i : Nat)
    (hj : eval ρ j = one (num i)) (hc : eval ρ c = one (runtime (code t))) :
    eval ρ (uniform j c) = spread (Hierarchy.Term.eval zero i t) := by
  rw [uniform,eval_meet,rank_eq hj,interpret_code t hc]
  exact (congrArg (fun A => A ⋒ _) (region_eq emptyEnv i).symm).trans (eval_at emptyEnv i t)

theorem self_iff (ρ : Env) (t : Hierarchy.Term) :
    eval ρ self (runtime (code t)) ↔ Hierarchy.Term.eval zero 0 t (code t) := by
  rw [self,eval_refine,region_eq,and_iff_right (show carrier 0 (runtime (code t)) from ⟨_,rfl⟩),
    holds_inc,eval_var,push,Hierarchy.one_le]
  exact (congrFun (interpret_slice (ρ := push (one (runtime (code t))) ρ)
    (c := .var 0) t 0 rfl) (code t)).to_iff

theorem reflects_iff (ρ : Env) (t : Hierarchy.Term) :
    eval ρ reflects (runtime (code t)) ↔ Hierarchy.Term.holds zero t := by
  rw [reflects,eval_refine,region_eq,and_iff_right (show carrier 0 (runtime (code t)) from ⟨_,rfl⟩),
    holds_inc,eval_truth,Hierarchy.one_le]
  exact (congrFun (interpret_slice (ρ := push (one (runtime (code t))) ρ)
    (c := .var 0) t 0 rfl) Val.nil).to_iff

theorem reflects_subtyping (ρ : Env) {i : Nat} {a b : Hierarchy.Term}
    (s : a.valid [] i) (t : b.valid [] i) :
    eval ρ reflects (runtime (code (Hierarchy.Term.inc i a b))) ↔
      ∀ σ, Hierarchy.Term.eval σ i a ⊑ Hierarchy.Term.eval σ i b := by
  rw [reflects_iff,Hierarchy.Term.holds_inc]
  exact ⟨fun p σ => by rw [Hierarchy.Term.closed s σ zero,Hierarchy.Term.closed t σ zero]
                       exact p,fun p => p zero⟩

theorem separates (ρ : Env) (t : Hierarchy.Term) (h : t.valid [] 0) :
    slice 0 (eval ρ self) ≠ Hierarchy.Term.eval zero 0 t := by
  intro k
  apply Hierarchy.Rank.no_self t h
  intro d _
  rw [← k]
  exact self_iff ρ d

end ProofSTT.Foundation.Omega
