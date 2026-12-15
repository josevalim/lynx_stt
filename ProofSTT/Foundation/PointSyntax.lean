import ProofSTT.Foundation.Point

/-! Syntactic consequences of truth at a single point. -/
namespace ProofSTT.Foundation.Boundary.Point
open Ty T

variable {a b : T} {n : Nat}

theorem scoped_under (h : a.scopedAt (n+1)) : a.under.scopedAt (n+2) := by
  refine scoped_rename h ?_
  intro i e
  cases i with
  | zero => exact Nat.zero_lt_succ _
  | succ i => exact Nat.succ_lt_succ e

theorem scoped_swap (h : a.scopedAt (n+2)) : (swap a).scopedAt (n+2) := by
  refine scoped_rename h ?_
  intro i e
  match i with
  | 0 => exact Nat.succ_lt_succ (Nat.zero_lt_succ _)
  | 1 => exact Nat.zero_lt_succ _
  | _+2 => exact e

theorem scoped_member (h : a.scopedAt n) : (member a).scopedAt (n+1) := by
  induction a generalizing n <;> simp only [scopedAt,Bool.and_eq_true] at h
  case all _ ih => exact scoped_swap (ih h)
  case iUnion _ _ l r =>
    have u := scoped_under (l h.1)
    have v := scoped_swap (r h.2)
    simp [member,someOne,singleton,ex,scopedAt,u,v]
  case prod _ _ l r =>
    have u := scoped_under (l h.1)
    have v := scoped_under (scoped_under (r h.2))
    simp [member,someOne,singleton,ex,scopedAt,u,v]
  case arr _ _ l r =>
    have u := scoped_under (l h.1)
    have v := scoped_under (scoped_under (r h.2))
    simp [member,allOne,implies,singleton,finished,funs,diff,top,scopedAt,u,v]
  case neg _ ih => exact ih h
  case var i => simpa [member,scopedAt] using h
  all_goals first | rfl | (simp [member,scopedAt]; done) |
    (rename_i l r; exact Bool.and_eq_true_iff.mpr ⟨l h.1,r h.2⟩)

theorem plain_under (h : plain a) : plain a.under := fragment_rename h _
theorem plain_swap (h : plain a) : plain (swap a) := fragment_rename h _

theorem plain_member (a : T) : plain (member a) := by
  induction a with
  | bot | lit | var => rfl
  | all _ i => exact plain_swap i
  | neg _ i => exact i
  | join _ _ l r | meet _ _ l r => exact Bool.and_eq_true_iff.mpr ⟨l,r⟩
  | iUnion _ _ l r =>
    exact Bool.and_eq_true_iff.mpr ⟨plain_under l,plain_swap r⟩
  | prod _ _ l r | arr _ _ l r =>
    simp [member,someOne,allOne,ex,singleton,implies,finished,funs,diff,top,plain,fragment,
      plain_under l,plain_under (plain_under r)]

theorem scoped_claim (h : a.scopedAt n) (k : b.scopedAt n) : (claim a b).scopedAt n := by
  simp [claim,allOne,implies,singleton,scopedAt,scoped_member h,scoped_member k]

theorem plain_claim (a b : T) : plain (claim a b) := by
  simp [claim,allOne,implies,singleton,plain,fragment,plain_member a,plain_member b]

end ProofSTT.Foundation.Boundary.Point
