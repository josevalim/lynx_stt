import ProofSTT.Foundation.Universe.Limit.Access

/-! All equations about an arbitrary table use just the finite grammar. -/
namespace ProofSTT.Foundation.Universe.Limit
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Hierarchy (Domain SetAt Tier)
universe u

def tagged (k : Nat) (t : Term) := Term.prod (.lit (T.encode k)) t

def initial (r : Term) :=
  every region (eqv (fetch r.up truth (tagged 2 (.var 0))) .bot)

def basic (r e : Term) :=
  let u := fun k => fetch r.up e.up (tagged k (.var 0))
  let x := fetch r.up e.up (.var 0)
  let a := fetch r.up.up e.up.up (.var 1)
  let b := fetch r.up.up e.up.up (.var 0)
  let out := fun k => fetch r.up.up e.up.up (tagged k (.prod (.var 1) (.var 0)))
  Term.meet (eqv (fetch r e (tagged 0 truth)) .bot)
    (.meet (every region (.meet (eqv (u 1) (.var 0))
      (.meet (eqv (u 3) (.meet mixedTy (.neg x))) (eqv (u 10) (component x)))))
      (every region (every region (.meet (eqv (out 5) (.join a b))
        (.meet (eqv (out 6) (.meet a b))
        (.meet (eqv (out 7) (.prod a b)) (eqv (out 8) (.arr a b))))))))

def variables (r e : Term) :=
  let s := Term.prod (.var 0) e.up
  every (powerTy mixedTy) (.meet (eqv (fetch r.up s (tagged 2 truth)) (readSet (.var 0)))
    (every region (eqv (fetch r.up.up s.up (tagged 2 (.prod truth (.var 0))))
      (fetch r.up.up e.up.up (tagged 2 (.var 0))))))

def readAll (r e c : Term) :=
  inter (powerTy mixedTy) (fetch r.up (.prod (.var 0) e.up) c.up)

def readUnion (r e a b : Term) :=
  Term.iUnion (.meet mixedTy (fetch r e a))
    (fetch r.up (.prod (.box (.var 0)) e.up) b.up)

def binders (r e : Term) :=
  Term.meet (every region
    (eqv (fetch r.up e.up (tagged 4 (.prod truth (.var 0)))) (readAll r.up e.up (.var 0))))
    (every region (every region
      (eqv (fetch r.up.up e.up.up (tagged 9 (.prod truth (.prod (.var 1) (.var 0)))))
        (readUnion r.up.up e.up.up (.var 1) (.var 0)))))

def equations (r : Term) :=
  Term.meet (initial r) (every top (.meet (basic r.up (.var 0))
    (.meet (variables r.up (.var 0)) (binders r.up (.var 0)))))

variable (ρ : Env.{u}) (r : Term)

theorem initial_iff : holds ρ (initial r) ↔ Initial (eval ρ r) := by
  simp only [initial,every_runtime,holds_eqv,eval_fetch,eval_up,eval_truth,tagged,eval_prod,
    eval_lit,eval_var,push,product_runtime,query_one,eval_bot]
  rfl

theorem basic_iff {e x} (h : eval ρ e = one x) :
    holds ρ (basic r e) ↔ Basic (eval ρ r) x := by
  simp only [basic,holds_both,every_runtime,holds_eqv,eval_fetch,eval_up,eval_truth,tagged,
    eval_prod,eval_lit,eval_var,push,product_runtime,h,query_one,eval_bot,eval_neg,component_any,
    mixed_eq,eval_meet,eval_join,eval_arr]
  rfl

variable {ρ} {e : Term} {x : Obj.{u}}

theorem variables_iff (h : eval ρ e = one x) :
    holds ρ (variables r e) ↔ Variables (eval ρ r) x := by
  simp only [variables,every_set,holds_both,every_runtime,holds_eqv,eval_fetch,eval_up,
    eval_truth,tagged,eval_prod,eval_lit,eval_var,push,product_runtime,h,stack_entry,
    query_one,read_entry]
  rfl

theorem readAll_eq {c v} (h : eval ρ e = one x) (u : eval ρ c = one (runtime v)) :
    eval ρ (readAll r e c) = fun z =>
      ∀ X, get (eval ρ r) (cons X x) v z := by
  funext z; apply propext
  simp only [readAll,sets_iff,eval_fetch,eval_prod,eval_up,u,h,eval_var,push,stack_entry,query_one]

theorem readUnion_eq {a b c d} (h : eval ρ e = one x)
    (u : eval ρ a = one (runtime c)) (v : eval ρ b = one (runtime d)) :
    eval ρ (readUnion r e a b) = fun z =>
      ∃ y, get (eval ρ r) x c (send y) ∧ get (eval ρ r) (cons (one y) x) d z := by
  funext z; apply propext
  simp only [readUnion,eval_union,eval_meet,Ty.meet,mixed_eq,eval_fetch,eval_prod,eval_up,
    u,v,h,eval_var,push,eval_box,query_one]
  constructor
  · rintro ⟨_,⟨⟨y,_,rfl⟩,k⟩,m⟩
    rw [point_entry,stack_entry,query_one] at m; exact ⟨y,k,m⟩
  · rintro ⟨y,k,m⟩; exact ⟨_,⟨⟨y,trivial,rfl⟩,k⟩,by rwa [point_entry,stack_entry,query_one]⟩

theorem binders_iff (h : eval ρ e = one x) :
    holds ρ (binders r e) ↔ Binders (eval ρ r) x := by
  rw [binders,holds_both,every_runtime,every_runtime]
  apply and_congr
  · apply forall_congr'; intro c
    rw [holds_eqv,readAll_eq _ ((eval_up ..).trans h) (v := c) rfl]
    simp only [eval_fetch,eval_up,eval_truth,tagged,eval_prod,eval_lit,eval_var,push,
      product_runtime,h,query_one]
    rfl
  · apply forall_congr'; intro c
    rw [every_runtime]
    apply forall_congr'; intro d
    rw [holds_eqv,readUnion_eq _ ((eval_up ..).trans ((eval_up ..).trans h)) (c := c) (d := d) rfl rfl]
    simp only [eval_fetch,eval_up,eval_truth,tagged,eval_prod,eval_lit,eval_var,push,
      product_runtime,h,query_one]
    rfl

theorem equations_iff : holds ρ (equations r) ↔ Correct (eval ρ r) := by
  simp only [equations,holds_both,initial_iff,every_object]
  have b (x) := basic_iff (push (one x) ρ) r.up (e := .var 0) (x := x) rfl
  have v (x) := variables_iff (ρ := push (one x) ρ) r.up (e := .var 0) (x := x) rfl
  have a (x) := binders_iff (ρ := push (one x) ρ) r.up (e := .var 0) (x := x) rfl
  simp only [b,v,a,eval_up]
  exact ⟨fun h => ⟨h.1,fun x => (h.2 x).1,fun x => (h.2 x).2.1,fun x => (h.2 x).2.2⟩,
    fun h => ⟨h.init,fun x => ⟨h.basic x,h.vars x,h.binders x⟩⟩⟩

end ProofSTT.Foundation.Universe.Limit
