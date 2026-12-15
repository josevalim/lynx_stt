import ProofSTT.Foundation.Universe.Reduction.Translate

/-! No change in free variables and no residual boxing operation. -/
namespace ProofSTT.Foundation.Universe.Reduction
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Reduction (plain base)
universe u

theorem plain_convert (t : Term) {e} (m : plain e) : plain (convert e t) := by
  induction t generalizing e <;> simp only [convert,plain,Bool.and_eq_true]
  case box a ih => exact plain_rebox m (ih m)
  case all b ih => exact ih (by rwa [Omega.Reduction.plain_up])
  case iUnion a b u v => exact ⟨u m,v (by rwa [Omega.Reduction.plain_up])⟩
  all_goals first | rfl | (rename_i l r; exact ⟨l m,r m⟩) | (rename_i u; exact u m)

theorem valid_convert {t : Term} {e n} (m : valid n e) (h : valid n t) :
    valid n (convert e t) := by
  induction t generalizing e n <;> simp only [valid,Bool.and_eq_true] at h <;>
    simp only [convert,valid,Bool.and_eq_true]
  case box a ih => exact valid_rebox m (ih m h)
  case all b ih => exact ih (Term.valid_up m) h
  case iUnion a b u v => exact ⟨u m h.1,v (Term.valid_up m) h.2⟩
  all_goals first | rfl | assumption | (rename_i l r; exact ⟨l m h.1,r m h.2⟩) |
    (rename_i u; exact u m h)

def body (t : Term) := convert (.var 0) t.up
def hide (t : Term) := ex (select witness (body t))
def query (a b : Term) := everyType (imp witness (inc (body a) (body b)))

theorem plain_body (t) : plain (body t) := plain_convert _ rfl
theorem valid_body {n t} (s : valid n t) : valid (n+1) (body t) :=
  valid_convert (by simp [valid]) (Term.valid_up s)

theorem plain_hide (t) : plain (hide t) := by
  simp [hide,ex,select,truth,plain,plain_witness,plain_body]

theorem valid_hide {n t} (s : valid n t) : valid n (hide t) := by
  have k := Term.weaken valid_witness (show 1 ≤ n+1 by omega)
  simp [hide,ex,select,truth,valid,k,valid_body s]

theorem plain_query (a b) : plain (query a b) := by
  simp [query,everyType,imp,inc,notP,diff,squash,truth,plain,plain_body,plain_witness]

theorem valid_query {n a b} (s : valid n a) (k : valid n b) : valid n (query a b) := by
  have u := Term.weaken valid_witness (show 1 ≤ n+1 by omega)
  simp [query,everyType,imp,inc,notP,diff,squash,truth,valid,u,valid_body s,valid_body k]

end ProofSTT.Foundation.Universe.Reduction
