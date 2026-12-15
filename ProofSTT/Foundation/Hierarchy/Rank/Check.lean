import ProofSTT.Foundation.Hierarchy.Rank.Read

/-!
The finite equations in the type language have precisely the semantic
meaning used in the induction on expressions. All changes of level are
carried out by the existing set operations.
-/
namespace ProofSTT.Foundation.Hierarchy.Rank
open Term Ty
open Truth (unary binary)

variable {n i j : Nat} (ρ : Assignment)

def query (h : i ≤ n) (R S : Table n) (C : SetAt 0) : SetAt i := fun x =>
  product (one (tag n i)) (product S (product (spread (Nat.zero_le (n+1)) C)
    (one ((promote (Nat.le_succ_of_le h)).point x)))) ⊑ R

theorem query_one (h : i ≤ n) (R : Table n) (e : Domain (n+1)) (c : Domain 0) :
    query h R (one e) (one c) = get h R e c := by
  have t : spread (Nat.zero_le (n+1)) (one c) = one (mark n c) := by
    funext x; simp [spread,one,mark]
  funext x; apply propext
  rw [query,t,product_one,product_one,product_one,one_le]
  rfl

theorem eval_spread (h : i ≤ n) (x : Term) :
    eval ρ n ((promote h).send x) = spread h (eval ρ i x) :=
  funext fun z => propext ((promote h).image _ _ z)

theorem eval_query (h : i ≤ n) (r e c : Term) :
    eval ρ i (fetch h r e c) = query h (eval ρ (n+1) r) (eval ρ (n+1) e) (eval ρ 0 c) := by
  funext x; apply propext
  have w := (promote (Nat.le_succ_of_le h)).singleton (add (one x) ρ) (.var 0)
    (x := x) (by simp)
  rw [fetch,eval_collect,holds_inc,eval_prod,eval_prod,eval_prod,eval_label,eval_up,
    markT,eval_spread,eval_up,w,eval_up]
  rfl

theorem eval_tag (m : Nat) (c : Term) : eval ρ 0 (tagged m c) =
    product (i := 0) (one (T.encode m)) (eval ρ 0 c) := rfl
theorem eval_annotate (m j : Nat) (c : Term) : eval ρ 0 (annotated m j c) =
    product (i := 0) (one (T.encode m)) (product (i := 0) (one (T.encode j)) (eval ρ 0 c)) := rfl
theorem eval_all (i j : Nat) (b : Term) :
    eval ρ i (.all j b) = fun v => ∀ X : SetAt j, eval (add X ρ) i b v := rfl
theorem eval_union (i j : Nat) (a b : Term) :
    eval ρ i (.iUnion j a b) = fun v => ∃ x, eval ρ j a x ∧ eval (add (one x) ρ) i b v := rfl
theorem eval_extend_set (h : i ≤ n) (x e : Term) :
    eval ρ (n+1) (extend h x e) =
      product (one (node (n+1) (tag n i) (box (spread h (eval ρ i x))))) (eval ρ (n+1) e) := by
  rw [extend,eval_prod,eval_prod,eval_label,eval_box,eval_spread,product_one]

theorem nextSlot {k} (X : SetAt k) (i) : add X ρ 1 i = ρ 0 i := rfl
theorem eval_not (i) (t : Term) : eval ρ i (.neg t) = ∼ₜ eval ρ i t := rfl
theorem eval_or (i) (a b : Term) : eval ρ i (.join a b) = eval ρ i a ⋓ eval ρ i b := rfl
theorem eval_and (i) (a b : Term) : eval ρ i (.meet a b) = eval ρ i a ⋒ eval ρ i b := rfl
theorem eval_arrow (a b : Term) : eval ρ 0 (.arr a b) = ordinary (eval ρ 0 a) (eval ρ 0 b) := rfl

variable (r : Term) {e : Term} {E : Env n} (h : i ≤ n) (k : j ≤ n)

theorem nil_iff : holds ρ (nilRule h r) ↔ Initial h (eval ρ (n+1) r) := by
  simp only [nilRule,holds_every,eval_top,true_implies,holds_eqv,eval_query,eval_initial,
    eval_tag,eval_up,eval_var,add_here,product_one (i := 0),query_one (n := n)]
  rfl

theorem basic_iff (he : eval ρ (n+1) e = one E) :
    holds ρ (basic h r e) ↔ Basic h (eval ρ (n+1) r) E := by
  simp only [basic,eval_not,eval_or,eval_and,nextSlot,holds_meet,holds_every,eval_top,true_implies,holds_eqv,Term.eval_prod,
    eval_query,eval_tag,eval_up,eval_var,add_here,eval_truth,he,
    product_one (i := 0),query_one (n := n)]
  rfl

theorem runtime_iff (he : eval ρ (n+1) e = one E) :
    holds ρ (runtime n r e) ↔ Runtime (eval ρ (n+1) r) E := by
  simp only [runtime,nextSlot,eval_arrow,holds_meet,holds_every,eval_top,true_implies,holds_eqv,Term.eval_prod,
    eval_query,eval_tag,eval_up,eval_var,add_here,he,product_one (i := 0),query_one (n := n)]
  rfl

theorem boxing_iff (he : eval ρ (n+1) e = one E) (l : i+1 ≤ n) :
    holds ρ (boxing l r e) ↔ Boxing l (eval ρ (n+1) r) E := by
  simp only [boxing,holds_every,eval_top,true_implies,holds_eqv,eval_box,eval_query,eval_tag,
    eval_up,eval_var,add_here,he,product_one (i := 0),query_one (n := n)]
  rfl

theorem variables_iff (he : eval ρ (n+1) e = one E) :
    holds ρ (variables h k r e) ↔ Variables h k (eval ρ (n+1) r) E := by
  simp only [variables,nextSlot,holds_meet,holds_everyType,holds_every,eval_top,true_implies,
    holds_eqv,eval_query,eval_up,eval_var,add_here,eval_head,eval_extend_set,eval_tag,
    Term.eval_prod,eval_truth,he,product_one (i := 0),product_one (i := n+1),query_one (n := n)]
  rfl

theorem binders_iff (he : eval ρ (n+1) e = one E) :
    holds ρ (binders h k r e) ↔ Binders h k (eval ρ (n+1) r) E := by
  simp only [binders,nextSlot,holds_meet,holds_every,eval_top,true_implies,holds_eqv,
    eval_all,eval_union,eval_query,eval_up,eval_var,add_here,eval_extend_set,
    eval_annotate,Term.eval_prod,he,product_one (i := 0),product_one (i := n+1),query_one (n := n)]
  rfl

end ProofSTT.Foundation.Hierarchy.Rank
