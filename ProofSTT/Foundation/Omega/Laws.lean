import ProofSTT.Foundation.Omega.Operations

/-! One finite list of constraints, independent of all input ranks. -/
namespace ProofSTT.Foundation.Omega
open Ty Term

def tagged (k : Nat) (t : Term) := Term.prod (.lit (T.encode k)) t
def initial (r : Term) :=
  every (region 0) (eqv (fetch r.up truth (tagged 2 (.var 0))) .bot)

def basic (r e : Term) :=
  let u := fun k => fetch r.up e.up (tagged k (.var 0))
  let x := fetch r.up e.up (.var 0)
  let a := fetch r.up.up e.up.up (.var 1)
  let b := fetch r.up.up e.up.up (.var 0)
  let result := fun k => fetch r.up.up e.up.up (tagged k (.prod (.var 1) (.var 0)))
  Term.meet (eqv (fetch r e (tagged 0 truth)) .bot)
    (.meet (every (region 0) (.meet (eqv (u 1) (.var 0))
      (.meet (eqv (u 3) (.neg x)) (eqv (u 10) (.box x)))))
      (every (region 0) (every (region 0) (.meet (eqv (result 5) (.join a b))
        (.meet (eqv (result 6) (.meet a b))
        (.meet (eqv (result 7) (.prod a b)) (eqv (result 8) (.arr a b))))))))

def variables (r e j : Term) :=
  let s := extend (rankAt j.up) (.var 0) e.up
  forSets (rankAt j) (.meet (eqv (fetch r.up s (tagged 2 truth)) (.var 0))
    (every (region 0) (eqv (fetch r.up.up s.up (tagged 2 (.prod truth (.var 0))))
      (fetch r.up.up e.up.up (tagged 2 (.var 0))))))

def readAll (r e j c : Term) :=
  forSets (rankAt j) (fetch r.up (extend (rankAt j.up) (.var 0) e.up) c.up)

def readUnion (r e j a b : Term) :=
  forValues (rankAt j) (fetch r e a)
    (fetch r.up (extend (rankAt j.up) (.var 0) e.up) b.up)

def binders (r e j : Term) :=
  Term.meet (every (region 0)
    (eqv (fetch r.up e.up (tagged 4 (.prod j.up (.var 0)))) (readAll r.up e.up j.up (.var 0))))
    (every (region 0) (every (region 0)
      (eqv (fetch r.up.up e.up.up (tagged 9 (.prod j.up.up (.prod (.var 1) (.var 0)))))
        (readUnion r.up.up e.up.up j.up.up (.var 1) (.var 0)))))

def equations (r : Term) :=
  Term.meet (initial r) (every top (.meet (basic r.up (.var 0))
    (every numbers (.meet (variables r.up.up (.var 1) (.var 0))
      (binders r.up.up (.var 1) (.var 0))))))

variable (ρ : Env) (r : Term)

theorem initial_iff : holds ρ (initial r) ↔ Initial (eval ρ r) := by
  simp only [initial,holds_runtime,holds_eqv,eval_fetch,eval_up,eval_truth,tagged,eval_prod,
    eval_lit,eval_var,push,product_runtime,query_one,eval_bot]
  rfl

theorem basic_iff {e x} (h : eval ρ e = one x) :
    holds ρ (basic r e) ↔ Basic (eval ρ r) x := by
  simp only [basic,holds_both,holds_runtime,holds_eqv,eval_fetch,eval_up,eval_truth,tagged,
    eval_prod,eval_lit,eval_var,push,product_runtime,h,query_one,eval_bot,eval_neg,eval_box,
    eval_meet,eval_join,eval_arr]
  rfl

variable {ρ} {e j : Term} {x : Obj} {i : Nat}

theorem extend_head (h : eval ρ e = one x) (q : eval ρ j = one (num i))
    (X : Hierarchy.SetAt i) :
    eval (push (spread X) ρ) (extend (rankAt j.up) (.var 0) e.up) = one (cons X x) :=
  eval_extend (rank_eq ((eval_up ..).trans q)) rfl ((eval_up ..).trans h)

theorem variables_iff (h : eval ρ e = one x) (q : eval ρ j = one (num i)) :
    holds ρ (variables r e j) ↔ Variables (eval ρ r) x i := by
  rw [variables,holds_forSets (rank_eq q)]
  apply forall_congr'; intro X
  simp only [holds_both,holds_runtime,holds_eqv,eval_fetch,eval_up,eval_truth,tagged,
    eval_prod,eval_lit,eval_var,push,product_runtime,h,extend_head h q X,query_one]
  rfl

theorem readAll_eq {c v} (h : eval ρ e = one x) (q : eval ρ j = one (num i))
    (u : eval ρ c = one (runtime v)) :
    eval ρ (readAll r e j c) = fun z =>
      ∀ X : Hierarchy.SetAt i, get (eval ρ r) (cons X x) v z := by
  funext z; apply propext
  rw [readAll,eval_forSets (rank_eq q)]
  apply forall_congr'; intro X
  rw [eval_fetch,eval_up,eval_up,u,extend_head h q,query_one]

theorem readUnion_eq {a b v w} (h : eval ρ e = one x) (q : eval ρ j = one (num i))
    (u : eval ρ a = one (runtime v)) (t : eval ρ b = one (runtime w)) :
    eval ρ (readUnion r e j a b) = fun z =>
      ∃ y : Hierarchy.Domain i, get (eval ρ r) x v (embed i y) ∧
        get (eval ρ r) (cons (i := i) (one y) x) w z := by
  funext z; apply propext
  rw [readUnion,eval_forValues (rank_eq q)]
  apply exists_congr; intro y
  rw [eval_fetch,h,u,query_one,eval_fetch,eval_up,eval_up,t,extend_head h q,query_one]

theorem binders_iff (h : eval ρ e = one x) (q : eval ρ j = one (num i)) :
    holds ρ (binders r e j) ↔ Binders (eval ρ r) x i := by
  simp only [binders,holds_both,holds_runtime,holds_eqv,Binders]
  apply and_congr
  · apply forall_congr'; intro c
    rw [readAll_eq _ ((eval_up ..).trans h) ((eval_up ..).trans q) (v := c) rfl]
    simp only [eval_fetch,tagged,eval_prod,eval_up,eval_lit,eval_var,push,h,q,num,
      product_runtime,query_one]
    rfl
  · apply forall_congr'; intro c
    apply forall_congr'; intro d
    rw [readUnion_eq _ ((eval_up ..).trans ((eval_up ..).trans h))
      ((eval_up ..).trans ((eval_up ..).trans q)) (v := c) (w := d) rfl rfl]
    simp only [eval_fetch,tagged,eval_prod,eval_up,eval_lit,eval_var,push,h,q,num,
      product_runtime,query_one]
    rfl

theorem equations_iff (ρ : Env) : holds ρ (equations r) ↔ Correct (eval ρ r) := by
  rw [equations,holds_both,initial_iff,holds_every,eval_top]
  have entry (x : Obj) :
      holds (push (one x) ρ) (.meet (basic r.up (.var 0))
        (every numbers (.meet (variables r.up.up (.var 1) (.var 0))
          (binders r.up.up (.var 1) (.var 0))))) ↔
      Basic (eval ρ r) x ∧ ∀ i, Variables (eval ρ r) x i ∧ Binders (eval ρ r) x i := by
    rw [holds_both,basic_iff _ _ (x := x) rfl,eval_up,holds_numbers]
    apply and_congr_right; intro _
    apply forall_congr'; intro i
    rw [holds_both,variables_iff _ (x := x) rfl (i := i) rfl,
      binders_iff _ (x := x) rfl (i := i) rfl,eval_up,eval_up]
  simp only [entry,Ty.any,true_implies]
  exact ⟨fun ⟨u,b⟩ => ⟨u,fun x => (b x).1,fun x i => ((b x).2 i).1,
    fun x i => ((b x).2 i).2⟩,fun w => ⟨w.init,fun x =>
      ⟨w.basic x,fun i => ⟨w.vars x i,w.binders x i⟩⟩⟩⟩

end ProofSTT.Foundation.Omega
