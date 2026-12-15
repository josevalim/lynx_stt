import ProofSTT.Foundation.Universe.W.Syntax

/-! Scope preservation for universe, function and recursion macros. -/
namespace ProofSTT.Foundation.Universe
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Term (valid_up valid_rename valid_mu)

variable {a b s t : Term} {n : Nat}

theorem under_valid (h : a.valid (n+1)) : a.under.valid (n+2) := by
  apply valid_rename h
  rintro (_|i) k
  · exact Nat.zero_lt_succ _
  · exact Nat.succ_lt_succ k

theorem under3_valid (h : s.valid (n+3)) : (under3 s).valid (n+4) := by
  apply valid_rename h
  rintro (_|_|_|i) k
  · exact Nat.zero_lt_succ _
  · exact Nat.succ_lt_succ (Nat.zero_lt_succ _)
  · exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))
  · exact Nat.succ_lt_succ k

theorem small_valid (h : a.valid n) : (small a).valid n := by
  simp [small,squash,valid,truth,h]

theorem named_valid (h : a.valid n) (k : b.valid n) : (named a b).valid n := by
  simp [named,squash,valid,truth,h,k]

theorem read_valid (h : a.valid n) : (readSet a).valid n := by
  simp [readSet,ex,select,named,squash,truth,valid,h]

theorem power_valid (h : a.valid n) : (powerTy a).valid n := by
  simp [powerTy,ex,select,inc,notP,diff,squash,truth,valid,h]

theorem sum_valid (h : a.valid n) (k : b.valid (n+1)) : (sumTy a b).valid n := by
  simp [sumTy,valid,h,k]

theorem fiber_valid (h : a.valid n) (k : b.valid n) : (Term.fiber a b).valid n := by
  simp [Term.fiber,collect,refineBy,select,inc,notP,diff,squash,top,truth,valid,h,k]

theorem app_valid (h : a.valid n) (k : b.valid n) : (app a b).valid n :=
  fiber_valid (read_valid h) k

theorem pi_valid (h : a.valid n) (k : b.valid (n+1)) : (piTy a b).valid n := by
  have t := power_valid (sum_valid h k)
  have f : (app (.var 1) (.var 0)).valid (n+2) := by
    apply app_valid <;> simp [valid]
  simp [piTy,refineBy,select,every,inter,single,inc,notP,diff,squash,truth,valid,t,h,f]

theorem w_valid (h : a.valid n) (k : b.valid (n+1)) : (wType a b).valid n := by
  apply valid_mu
  exact sum_valid (valid_up h) (pi_valid (under_valid k) (by simp [valid]))

theorem graph_valid (h : a.valid n) (k : b.valid (n+1)) (l : s.valid (n+3)) :
    (wGraph a b s).valid n := by
  have u := pi_valid (under_valid k) (valid_up (valid_up (valid_up (w_valid h k))))
  have m : (subresults b).valid (n+3) := by
    apply pi_valid (valid_up (under_valid k))
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply app_valid <;> simp [valid]
    · apply fiber_valid <;> simp [valid]
  change (subtrees a b).valid _ at u
  apply valid_mu
  simp [recLayer,valid,h,u,m,under3_valid l]

theorem rec_valid (h : a.valid n) (k : b.valid (n+1)) (l : s.valid (n+3)) (w : t.valid n) :
    (wRec a b s t).valid n := fiber_valid (graph_valid h k l) w

end ProofSTT.Foundation.Universe
