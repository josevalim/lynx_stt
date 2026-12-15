import ProofSTT.Foundation.Hierarchy.Higher.Order.Tree

/-! No hidden increase in order when testing membership or validity.
An environment supplies predicate terms only at ranks actually used. -/
namespace ProofSTT.Foundation.Hierarchy.Higher.Reverse
open Form

variable {Γ : List Kind} {i j n : Nat} {s : Names Γ}

def Limited (n : Nat) (s : Names Γ) := ∀ p i, i ≤ n → (s p i).limited n

theorem Limited.none : Limited n (Names.none (Γ := Γ)) :=
  fun _ _ d => ⟨pred_bound d,trivial⟩

theorem Limited.up (h : Limited n s) {a} : Limited n (s.up (a := a)) :=
  fun p i d => (limited_up _).mpr (h p i d)

theorem Limited.put (h : Limited n s) {x : Family Γ i} (t : x.limited n) :
    Limited n (s.put i x) := by
  rintro (_|p) j d
  · simp only [Names.put,push]
    split
    · subst j; exact t
    · exact ⟨pred_bound d,trivial⟩
  · exact h p j d

theorem Limited.withType (h : Limited n s) (d : i ≤ n) : Limited n (s.withType i) :=
  h.up.put (x := .var .here) (pred_bound d)

theorem Limited.withPoint (h : Limited n s) (d : i ≤ n) : Limited n (s.withPoint i) :=
  h.up.put (i := i) (x := .lam _ (.equal (.var .here) (.var (.next .here))))
    ⟨pred_bound d,point_bound d,point_bound d⟩

theorem member_limit (t : Term) (h : Limited n s) (d : i ≤ n) (w : t.bounded n)
    {q : Point Γ i} (x : q.limited n) : (member s i q t).limited n := by
  induction t generalizing i Γ with
  | bot => trivial
  | lit =>
    cases i with
    | zero => exact ⟨x,trivial⟩
    | succ => trivial
  | var z => exact ⟨h z i d,x⟩
  | join a b l r | meet a b l r =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp w
    first | exact limited_disj (l h d u x) (r h d v x)
          | exact limited_conj (l h d u x) (r h d v x)
  | neg a k => exact limited_neg (k h d w x)
  | prod a b l r =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp w
    rw [member]
    apply some_limit d; apply some_limit d
    apply limited_conj
    · rw [limited]
      exact ⟨(limited_up _).mpr ((limited_up _).mpr x),pairAt_limit d (point_bound d) (point_bound d)⟩
    · apply limited_conj
      · exact l h.up.up d u (q := .var (.next .here)) (point_bound d)
      · exact r h.up.up d v (q := .var .here) (point_bound d)
  | arr a b l r =>
    cases i with
    | succ => trivial
    | zero =>
      obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp w
      rw [member]
      apply limited_conj (function_limit x)
      apply each_limit d; rw [limited]
      refine ⟨l h.up d u (q := .var .here) (point_bound d),?_⟩
      apply limited_conj
      · apply limited_neg; apply error_limit ((limited_up _).mpr x); exact Nat.zero_le _
      · apply each_limit d; rw [limited]
        refine ⟨?_,r h.up.up d v (q := .var .here) (point_bound d)⟩
        apply result_limit ((limited_up _).mpr ((limited_up _).mpr x)) <;> exact Nat.zero_le _
  | iUnion j a b l r =>
    simp only [Term.bounded,Bool.and_eq_true,decide_eq_true_eq] at w
    obtain ⟨⟨d',u⟩,v⟩ := w
    rw [member]
    apply some_limit d'; apply limited_conj
    · exact l h.up d' u (q := .var .here) (point_bound d')
    · exact r (h.withPoint d') d v ((limited_up _).mpr x)
  | all j b r =>
    simp only [Term.bounded,Bool.and_eq_true,decide_eq_true_eq] at w
    exact ⟨pred_bound w.1,r (h.withType w.1) d w.2 ((limited_up _).mpr x)⟩
  | box a l =>
    cases i with
    | zero => trivial
    | succ i =>
      have c := Nat.le_of_succ_le d
      rw [member,limited]
      refine ⟨x,leaf_limit c (good_limit c) ?_⟩
      exact ⟨pred_bound c,l h.up c w (q := .var .here) (point_bound c)⟩

theorem query_limit {a b : Term} (d : i ≤ n) (u : a.bounded n) (v : b.bounded n) :
    (query i a b).limited n :=
  each_limit d ⟨member_limit _ .none d u (q := .var .here) (point_bound d),
    member_limit _ .none d v (q := .var .here) (point_bound d)⟩

theorem predicate_limit {a : Term} (h : a.bounded n) : (predicate a).limited n := by
  apply limited_exists (Nat.zero_le _)
  apply limited_conj
  · apply runtime_limit; rintro (_|i) <;> exact Nat.zero_le _
  · exact member_limit _ .none (Nat.zero_le _) h (q := .var .here) (Nat.zero_le _)

end ProofSTT.Foundation.Hierarchy.Higher.Reverse
