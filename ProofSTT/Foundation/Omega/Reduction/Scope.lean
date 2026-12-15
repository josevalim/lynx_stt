import ProofSTT.Foundation.Omega.Reduction.Translate

/-! No change in free variables and no residual boxing operation. -/
namespace ProofSTT.Foundation.Omega.Reduction
open Term

theorem plain_rename (r) (t : Term) : plain (t.rename r) = plain t := by
  induction t generalizing r <;> simp [Term.rename,plain, *]

@[simp] theorem plain_up (t : Term) : plain t.up = plain t := plain_rename ..

theorem plain_rebox {l e t} (k : plain l) (m : plain e) (h : plain t) :
    plain (rebox l e t) := by
  have n : plain numerals := by decide +kernel
  simp [rebox,label,leaves,step,layer,atoms,pairs,fiber,collect,refineBy,select,eqv,inc,
    notP,diff,squash,truth,top,plain,n,k,m,h]

theorem valid_rebox {n l e t} (k : valid n l) (m : valid n e) (h : valid n t) :
    valid n (rebox l e t) := by
  have a : valid n numerals := weaken (by decide +kernel : valid 0 numerals) (Nat.zero_le n)
  simp [rebox,label,leaves,step,layer,atoms,pairs,fiber,collect,refineBy,select,eqv,inc,
    notP,diff,squash,truth,top,valid,a,k,m,h]

theorem plain_convert (t : Term) {l e} (k : plain l) (m : plain e) :
    plain (convert l e t) := by
  induction t generalizing l e <;> simp only [convert,plain,Bool.and_eq_true]
  case box a ih => exact plain_rebox k m (ih k m)
  case all b ih => exact ih (by rwa [plain_up]) (by rwa [plain_up])
  case iUnion a b u v => exact ⟨u k m,v (by rwa [plain_up]) (by rwa [plain_up])⟩
  all_goals first | rfl | (rename_i left right; exact ⟨left k m,right k m⟩) | (rename_i u; exact u k m)

theorem valid_convert {t : Term} {l e n} (k : valid n l) (m : valid n e) (h : valid n t) :
    valid n (convert l e t) := by
  induction t generalizing l e n <;> simp only [valid,Bool.and_eq_true] at h <;>
    simp only [convert,valid,Bool.and_eq_true]
  case box a ih => exact valid_rebox k m (ih k m h)
  case all b ih => exact ih (valid_up k) (valid_up m) h
  case iUnion a b u v => exact ⟨u k m h.1,v (valid_up k) (valid_up m) h.2⟩
  all_goals first | rfl | assumption | (rename_i left right; exact ⟨left k m h.1,right k m h.2⟩) |
    (rename_i u; exact u k m h)

def witness := structureOf (.var 1) (.var 0)
def body (t : Term) := convert (.var 1) (.var 0) t.up.up
def hide (t : Term) := ex (ex (select witness (body t)))
def query (a b : Term) := everyType (everyType (imp witness (inc (body a) (body b))))

theorem plain_witness : plain witness := by decide +kernel
theorem valid_witness : valid 2 witness := by decide +kernel

theorem plain_body (t) : plain (body t) := plain_convert _ rfl rfl
theorem valid_body {n t} (s : valid n t) : valid (n+2) (body t) :=
  valid_convert (by simp [valid]) (by simp [valid]) (valid_up (valid_up s))

theorem plain_hide (t) : plain (hide t) := by
  simp [hide,ex,select,truth,plain,plain_witness,plain_body]

theorem valid_hide {n t} (s : valid n t) : valid n (hide t) := by
  have k := weaken valid_witness (show 2 ≤ n+2 by omega)
  simp [hide,ex,select,truth,valid,k,valid_body s]

theorem plain_query (a b) : plain (query a b) := by
  simp [query,everyType,imp,inc,notP,diff,squash,truth,plain,plain_body,plain_witness]

theorem valid_query {n a b} (s : valid n a) (k : valid n b) : valid n (query a b) := by
  have u := weaken valid_witness (show 2 ≤ n+2 by omega)
  simp [query,everyType,imp,inc,notP,diff,squash,truth,valid,u,valid_body s,valid_body k]

end ProofSTT.Foundation.Omega.Reduction
