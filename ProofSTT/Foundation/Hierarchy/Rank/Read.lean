import ProofSTT.Foundation.Hierarchy.Rank.Syntax

/-! Interpretation of the table access and the finite conjunction. -/
namespace ProofSTT.Foundation.Hierarchy.Rank
open Term Ty
open Truth (unary binary)

variable {n i j : Nat} {ρ : Assignment} {e c : Term} {E : Env n} {C : Val}

theorem eval_initial (ρ : Assignment) (n) : eval ρ (n+1) initial = one (init n) := rfl

theorem eval_mark (n : Nat) (hc : eval ρ 0 c = one C) :
    eval ρ (n+1) (markT n c) = one (mark n C) :=
  (promote (Nat.zero_le (n+1))).singleton ρ c hc

theorem eval_label (ρ : Assignment) (n i) : eval ρ (n+1) (label n i) = one (tag n i) :=
  eval_mark n (c := .lit (T.encode i)) rfl

theorem eval_extend (h : i ≤ n) (x : Term) (he : eval ρ (n+1) e = one E) :
    eval ρ (n+1) (extend h x e) = one (cons h (eval ρ i x) E) := by
  have t : eval ρ n ((promote h).send x) = spread h (eval ρ i x) :=
    funext fun z => propext ((promote h).image _ _ z)
  rw [extend,eval_prod,eval_prod,eval_label,eval_box,t,he,product_one,product_one]
  rfl

theorem eval_fetch (h : i ≤ n) (r : Term) (he : eval ρ (n+1) e = one E)
    (hc : eval ρ 0 c = one C) :
    eval ρ i (fetch h r e c) = get h (eval ρ (n+1) r) E C := by
  funext x; apply propext
  let σ := add (one x) ρ
  have m : eval σ (n+1) (markT n c.up) = one (mark n C) :=
    eval_mark n ((eval_up ..).trans hc)
  let p := promote (Nat.le_succ_of_le h)
  have w : eval σ (n+1) (p.send (.var 0)) = one (p.point x) :=
    p.singleton _ _ (by simp [σ])
  rw [fetch,eval_collect,holds_inc,eval_prod,eval_prod,eval_prod,eval_label,eval_up,
    he,m,w,eval_up,product_one,product_one,product_one,one_le]
  rfl

theorem eval_head (ρ : Assignment) (i : Nat) (X : SetAt j) :
    eval (add X ρ) i (head i j) = slot X i := by
  by_cases q : i = j
  · subst j; simp [head]
  · simp [head,slot,q,Ne.symm q]

theorem eval_tagged (m : Nat) (hc : eval ρ 0 c = one C) :
    eval ρ 0 (tagged m c) = one (unary m C) := by
  rw [tagged,eval_prod,hc]
  exact product_one (i := 0) _ _

theorem eval_annotated (m j : Nat) (hc : eval ρ 0 c = one C) :
    eval ρ 0 (annotated m j c) = one (binary m (T.encode j) C) :=
  eval_tagged m (eval_tagged j hc)

theorem through_iff (ρ : Assignment) (n : Nat) (f : (i : Nat) → i ≤ n → Term) :
    holds ρ (through n f) ↔ ∀ i (h : i ≤ n), holds ρ (f i h) := by
  induction n with
  | zero =>
    rw [through]
    exact ⟨fun h i p => by cases Nat.eq_zero_of_le_zero p; exact h,fun h => h _ _⟩
  | succ n ih =>
    rw [through,holds_meet,ih]
    constructor
    · rintro ⟨l,r⟩ i p
      rcases Nat.eq_or_lt_of_le p with e|k
      · subst i; exact r
      · exact l i (Nat.le_of_lt_succ k)
    · exact fun h => ⟨fun _ _ => h _ _,h _ _⟩

end ProofSTT.Foundation.Hierarchy.Rank
