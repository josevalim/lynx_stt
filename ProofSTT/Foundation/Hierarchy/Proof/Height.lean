import ProofSTT.Foundation.Hierarchy.Proof.Logic

/-! Any expanded dependent operation has room for its rank changes.
This discharges the finite checker's preliminary size guard uniformly. -/
namespace ProofSTT.Foundation.Hierarchy
open Term Mixed

namespace Term
variable (i : Nat) (a b : Term)

@[simp] theorem height_rename (r : Nat → Nat) : (a.rename r).height = a.height := by
  induction a generalizing r <;> simp [Term.rename,height, *]

@[simp] theorem height_up : a.up.height = a.height := height_rename ..

theorem height_inc : max a.height b.height ≤ (inc i a b).height := by
  simp only [inc,notP,diff,squash,height]; omega

theorem height_eqv : a.height ≤ (eqv i a b).height := by
  simp only [eqv,height]; have := height_inc i a b; omega

theorem height_typed : a.height ≤ (typed i a b).height := by
  simp only [typed,height]; have := height_inc i a b; omega

theorem height_select : a.height ≤ (select a b).height := by
  simp only [select,height]; omega

theorem height_collect : a.height ≤ (collect i a).height := by
  have := height_select a (.var 0); simp only [collect,refineBy,height]; omega

theorem height_decode : a.height + 1 ≤ (decodeSet i a).height := by
  have := height_select (memberOf i (.var 0) a.up) (.var 0)
  have := height_inc (i+1) (.box (.var 0)) a.up
  simp only [memberOf,decodeSet,ex,height,height_up] at *
  omega

theorem height_apply : b.height ≤ (applyTo i a b).height := by
  have := height_collect i (inc i (.prod b.up (.var 0)) (decodeSet i a).up)
  have := height_inc i (.prod b.up (.var 0)) (decodeSet i a).up
  simp only [applyTo,fiber,height,height_up] at *
  omega

end Term

variable {i j k : Nat} (u : Promotion i k) (v : Promotion j k) (a b : Term)

theorem Promotion.height_send : k ≤ (u.send a).height + i := by
  induction u with
  | id => omega
  | step _ ih => simp only [send,liftSet,height]; omega

theorem Promotion.height_back : a.height + k ≤ (u.back a).height + i := by
  induction u generalizing a with
  | id => exact Nat.le_refl _
  | step p ih =>
    rename_i k
    have := height_decode k a
    specialize ih (decodeSet k a)
    simp only [back]; omega

namespace Mixed

theorem height_pack : i-j + (j-i) ≤ (pack u v a b).height := by
  have := u.height_send a
  have := v.height_send b
  have := u.le
  have := v.le
  simp only [pack,height]; omega

theorem height_sum : i-j + (j-i) ≤ (sum u v a b).height := by
  have := height_pack u v (.var 0) b
  simp only [pack,sum,height] at *; omega

theorem height_pi : i-j + (j-i) ≤ (pi u v a b).height := by
  have := height_sum u v a.up b.under
  have := height_inc k (.var 0) (sum u v a.up b.under)
  have := height_select (isSection u v (.var 0) a.up b.under) (.box (.var 0))
  simp only [pi,ex,height,isSection] at *; omega

theorem height_lam : i-j + (j-i) ≤ (lam u v a b).height := by
  have := height_sum u v a b
  simp only [lam,height]; omega

theorem height_app : i-j + (j-i) ≤ (app u v a b).height := by
  have := v.height_back (applyTo k a (u.send b))
  have := height_apply k a (u.send b)
  have := u.height_send b
  have := u.le
  have := v.le
  unfold app; omega

theorem height_first : max a.height (k-i) ≤ (first u a).height := by
  have := u.height_send (.var 0)
  have := height_collect i (squash k (.meet a.up (.prod (u.send (.var 0)) top)))
  simp only [first,squash,height,height_up] at *; omega

theorem height_second : max a.height (k-j) ≤ (second v a).height := by
  have := v.height_send (.var 0)
  have := height_collect j (squash k (.meet a.up (.prod top (v.send (.var 0)))))
  simp only [second,squash,height,height_up] at *; omega

theorem height_projections (x y : Term) :
    i-j + (j-i) ≤ (Term.meet (typed i (first u a) x) (typed j (second v a) y)).height := by
  have := height_typed i (first u a) x
  have := height_typed j (second v a) y
  have := height_first u a
  have := height_second v a
  have := u.le
  have := v.le
  simp only [height]; omega

theorem height_beta :
    i-j + (j-i) ≤ (Term.meet (eqv i (first u (pack u v a b)) a)
      (eqv j (second v (pack u v a b)) b)).height := by
  have := height_pack u v a b
  have := height_first u (pack u v a b)
  have := height_eqv i (first u (pack u v a b)) a
  simp only [height]; omega

end Mixed
end ProofSTT.Foundation.Hierarchy
