import ProofSTT.Foundation.Hierarchy.Higher.Order.Arithmetic

/-! A rank i point uses type order i. A set of those points uses
order i+1. The predicate of valid point codes stays within that same
bound, including its induction over pairs and boxes. -/
namespace ProofSTT.Foundation.Hierarchy.Higher.Reverse
open Form

variable {Γ : List Kind} {i j n : Nat}

theorem order_shape (i : Nat) : (shape i).order = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [shape,Kind.order_fn,Kind.order_fn,ih]
    simp only [Kind.order]; omega

theorem cost_shape (i : Nat) : (shape i).cost = i-1 := by rw [Kind.cost_eq,order_shape]
theorem cost_pred (i : Nat) : (predKind i).cost = i := by
  rw [predKind,Kind.cost,order_shape,Kind.cost,Nat.max_zero]

theorem point_bound (d : i ≤ n) : (shape i).cost ≤ n := by rw [cost_shape]; omega
theorem pred_bound (d : i ≤ n) : (predKind i).cost ≤ n := by rwa [cost_pred]

theorem fork_limit {l r : Point Γ (i+1)} (d : i+1 ≤ n) (h : l.limited n) (k : r.limited n) :
    (forkF l r).limited n := by
  have v := Nat.le_of_succ_le d
  have w : (Kind.fn .num (.fn (shape i) .prop)).cost ≤ n := point_bound d
  have e : (Kind.fn (shape i) .prop).cost ≤ n := pred_bound v
  simp only [forkF,existsAt,neg,disj,conj,leftRow,rightRow,limited,limited_up,h,k,w,e,true_and,
    and_true,cost_shape]
  simp only [Kind.cost]
  omega

theorem leaf_limit {ok p : Family Γ i} (d : i ≤ n) (h : ok.limited n) (k : p.limited n) :
    (leafF ok p).limited n := by
  simp only [leafF,disj,conj,neg,limited,limited_up,h,k,Kind.cost,Kind.order,order_shape,cost_shape,
    and_true,true_and]
  omega

theorem pairAt_limit {l r : Point Γ i} (d : i ≤ n) (h : l.limited n) (k : r.limited n) :
    (pairAt i l r).limited n := by
  cases i with
  | zero => exact pair_limit h k
  | succ => exact fork_limit d h k

theorem generated_limit {ok : Family Γ i} (d : i+1 ≤ n) (h : ok.limited n) :
    (generated i ok).limited n := by
  have a := pred_bound d
  have b := point_bound d
  have c := pred_bound (Nat.le_of_succ_le d)
  simp only [generated,limited,a,b,c,true_and,and_true]
  exact ⟨leaf_limit (Nat.le_of_succ_le d)
    ((limited_up _).mpr ((limited_up _).mpr ((limited_up _).mpr h))) c,fork_limit d b b⟩

theorem good_limit (d : i ≤ n) : (good (Γ := Γ) i).limited n := by
  induction i with
  | zero =>
    rw [good,limited]
    refine ⟨Nat.zero_le _,?_⟩
    exact runtime_limit (e := fun _ => .var .here) (fun _ => Nat.zero_le _) _
  | succ i ih => exact generated_limit d (ih (Nat.le_of_succ_le d))

theorem each_limit {p : Form (shape i::Γ) .prop} (d : i ≤ n) (h : p.limited n) :
    (each i p).limited n := ⟨point_bound d,⟨good_limit d,point_bound d⟩,h⟩

theorem some_limit {p : Form (shape i::Γ) .prop} (d : i ≤ n) (h : p.limited n) :
    (someAt i p).limited n :=
  limited_exists (point_bound d)
    (limited_conj (p := .app (good i) (.var .here)) ⟨good_limit d,point_bound d⟩ h)

end ProofSTT.Foundation.Hierarchy.Higher.Reverse
