import ProofSTT.Foundation.Hierarchy.Truth.Code
import ProofSTT.Foundation.Hierarchy.Realization

/-! A rank-one interpretation table, specified exclusively using terms.
No syntax for inspecting a quoted closure body is needed. A literal node
supplies its own value, whose arrows use the original runtime semantics. -/
namespace ProofSTT.Foundation.Hierarchy.Truth
open Term Ty

def fetch (r e c : Term) := collect 0 (inc 1
  (.prod e.up (.prod (.box c.up) (.box (.var 0)))) r.up)

def query (R E : Relation) (C : SetAt 0) : VTy := fun x =>
  product E (product (one (Hierarchy.box C)) (one (lift (i := 0) x))) ⊑ R

theorem query_one (R : Relation) (e : Domain 1) (c : Domain 0) :
    query R (one e) (one c) = get R e c := by
  funext x; apply propext
  rw [query,product_one,product_one,one_le]
  rfl

theorem eval_fetch (ρ : Assignment) (r e c : Term) :
    eval ρ 0 (fetch r e c) = query (eval ρ 1 r) (eval ρ 1 e) (eval ρ 0 c) := by
  funext v; apply propext
  simp only [fetch,eval_collect,holds_inc,eval_prod,eval_box,eval_up,eval_var,add_here]
  rfl

def tag (n : Nat) (x : Term) := Term.prod (.lit (T.encode n)) x
def extend (a e : Term) := Term.prod (.box a) e
def init := Term.box .bot

-- Free inputs r and e are the proposed relation and the environment.
def nilRule (r : Term) := every 0 top (eqv 0 (fetch r.up init (tag 2 (.var 0))) .bot)
def primitives (r e : Term) := Term.meet (eqv 0 (fetch r e (tag 0 truth)) .bot)
  (every 0 top (eqv 0 (fetch r.up e.up (tag 1 (.var 0))) (.var 0)))
def variables (r e : Term) := everyType 0 (.meet
  (eqv 0 (fetch r.up (extend (.var 0) e.up) (tag 2 truth)) (.var 0))
  (every 0 top (eqv 0 (fetch r.up.up (extend (.var 1) e.up.up) (tag 2 (.prod truth (.var 0))))
    (fetch r.up.up e.up.up (tag 2 (.var 0))))))
def oneArg (r e : Term) := every 0 top (.meet
  (eqv 0 (fetch r.up e.up (tag 3 (.var 0))) (.neg (fetch r.up e.up (.var 0))))
  (eqv 0 (fetch r.up e.up (tag 4 (.var 0)))
    (.all 0 (fetch r.up.up (extend (.var 0) e.up.up) (.var 1)))))
def twoArgs (r e : Term) :=
  let a := fetch r.up.up e.up.up (.var 1)
  let b := fetch r.up.up e.up.up (.var 0)
  let result := fun n => fetch r.up.up e.up.up (tag n (.prod (.var 1) (.var 0)))
  every 0 top (every 0 top (.meet (eqv 0 (result 5) (.join a b))
    (.meet (eqv 0 (result 6) (.meet a b))
    (.meet (eqv 0 (result 7) (.prod a b))
    (.meet (eqv 0 (result 8) (.arr a b))
           (eqv 0 (result 9) (.iUnion 0 a
             (fetch r.up.up.up (extend (.var 0) e.up.up.up) (.var 1)))))))))

def equations (r : Term) := Term.meet (nilRule r) (every 1 top (.meet
  (primitives r.up (.var 0)) (.meet (variables r.up (.var 0))
  (.meet (oneArg r.up (.var 0)) (twoArgs r.up (.var 0))))))

theorem eval_tag (ρ : Assignment) (n : Nat) (x : Term) :
    eval ρ 0 (tag n x) = product (i := 0) (one (T.encode n)) (eval ρ 0 x) := rfl
theorem eval_joinSet (ρ : Assignment) (a b : Term) :
    eval ρ 0 (.join a b) = eval ρ 0 a ⋓ eval ρ 0 b := rfl
theorem eval_meetSet (ρ : Assignment) (a b : Term) :
    eval ρ 0 (.meet a b) = eval ρ 0 a ⋒ eval ρ 0 b := rfl
theorem eval_negSet (ρ : Assignment) (a : Term) :
    eval ρ 0 (.neg a) = ∼ₜ eval ρ 0 a := rfl
theorem eval_allSet (ρ : Assignment) (b : Term) : eval ρ 0 (.all 0 b) =
    fun v => ∀ A : SetAt 0, eval (add A ρ) 0 b v := rfl
theorem eval_unionSet (ρ : Assignment) (a b : Term) : eval ρ 0 (.iUnion 0 a b) =
    fun v => ∃ x, eval ρ 0 a x ∧ eval (add (one x) ρ) 0 b v := rfl

variable (ρ : Assignment) (r : Term) {e : Term} {E : Env1}

theorem nilRule_iff : holds ρ (nilRule r) ↔
    ∀ x, get (eval ρ 1 r) initial (unary 2 x) = empty := by
  simp only [nilRule,holds_every,eval_top,true_implies,holds_eqv,eval_fetch,eval_up,init,
    eval_box,eval_bot,eval_tag,eval_var,add_here,product_one (i := 0)]
  unfold query; simp only [product_one (i := 1),one_le]
  rfl

theorem primitives_iff (he : eval ρ 1 e = one E) : holds ρ (primitives r e) ↔
    get (eval ρ 1 r) E (unary 0 .nil) = empty ∧
    ∀ x, get (eval ρ 1 r) E (unary 1 x) = one x := by
  simp only [primitives,holds_meet,holds_eqv,holds_every,eval_top,true_implies,eval_fetch,
    eval_up,he,eval_tag,eval_var,add_here,eval_truth,eval_bot,product_one (i := 0)]
  unfold query; simp only [product_one (i := 1),one_le]
  rfl

theorem variables_iff (he : eval ρ 1 e = one E) : holds ρ (variables r e) ↔
    ∀ A : SetAt 0, get (eval ρ 1 r) (cons A E) (unary 2 .nil) = A ∧
      ∀ n : Val, get (eval ρ 1 r) (cons A E) (unary 2 (.cons .nil n)) =
        get (eval ρ 1 r) E (unary 2 n) := by
  simp only [variables,holds_everyType,holds_meet,holds_eqv,holds_every,eval_top,true_implies,
    eval_fetch,eval_up,he,eval_tag,extend,eval_prod,eval_box,eval_var,add_here,add_next,
    eval_truth,product_one (i := 0),product_one (i := 1)]
  unfold query; simp only [product_one (i := 1),one_le]
  rfl

theorem oneArg_iff (he : eval ρ 1 e = one E) : holds ρ (oneArg r e) ↔
    ∀ x : Val, get (eval ρ 1 r) E (unary 3 x) = (∼ₜ get (eval ρ 1 r) E x) ∧
      get (eval ρ 1 r) E (unary 4 x) =
        fun v => ∀ A : SetAt 0, get (eval ρ 1 r) (cons A E) x v := by
  simp only [oneArg,holds_every,eval_top,true_implies,holds_meet,holds_eqv,eval_fetch,
    eval_up,he,eval_tag,extend,eval_prod,eval_box,eval_var,add_here,add_next,eval_negSet,
    eval_allSet,product_one (i := 0),product_one (i := 1)]
  unfold query; simp only [product_one (i := 1),one_le]
  rfl

def BinaryRules (R : Relation) (E : Env1) := ∀ x y,
    get R E (binary 5 x y) = (get R E x ⋓ get R E y) ∧
    get R E (binary 6 x y) = (get R E x ⋒ get R E y) ∧
    get R E (binary 7 x y) = pair (get R E x) (get R E y) ∧
    get R E (binary 8 x y) = ordinary (get R E x) (get R E y) ∧
    get R E (binary 9 x y) = fun v => ∃ a, get R E x a ∧ get R (cons (one a) E) y v

theorem twoArgs_iff (he : eval ρ 1 e = one E) : holds ρ (twoArgs r e) ↔ BinaryRules (eval ρ 1 r) E := by
  simp only [twoArgs,holds_every,eval_top,true_implies,holds_meet,holds_eqv,eval_fetch,
    eval_up,he,eval_tag,extend,eval_prod,eval_box,eval_var,add_here,add_next,eval_meetSet,
    eval_joinSet,eval_unionSet,eval_arr,product_one (i := 0),product_one (i := 1)]
  unfold query; simp only [product_one (i := 1),one_le]
  simp only [base_product]
  rfl

theorem equations_iff : holds ρ (equations r) ↔ Correct (eval ρ 1 r) := by
  rw [equations,holds_meet,nilRule_iff,holds_every]
  have z (x : Env1) : eval (add (i := 1) (one x) ρ) 1 (.var 0) = one x := by simp
  simp only [eval_top,true_implies,holds_meet,primitives_iff _ _ (z _),
    variables_iff _ _ (z _),oneArg_iff _ _ (z _),twoArgs_iff _ _ (z _),eval_up]
  constructor
  · rintro ⟨n,k⟩
    exact ⟨fun e => (k e).1.1,fun e => (k e).1.2,n,fun e A => ((k e).2.1 A).1,
      fun e A => ((k e).2.1 A).2,fun e x => ((k e).2.2.1 x).1,fun e x => ((k e).2.2.1 x).2,
      fun e x y => ((k e).2.2.2 x y).1,fun e x y => ((k e).2.2.2 x y).2.1,
      fun e x y => ((k e).2.2.2 x y).2.2.1,fun e x y => ((k e).2.2.2 x y).2.2.2.1,
      fun e x y => ((k e).2.2.2 x y).2.2.2.2⟩
  · intro h
    exact ⟨h.nil,fun e => ⟨⟨h.bot e,h.lit e⟩,fun A => ⟨h.head e A,h.tail e A⟩,
      fun x => ⟨h.neg e x,h.all e x⟩,fun x y =>
        ⟨h.join e x y,h.meet e x y,h.prod e x y,h.arr e x y,h.iUnion e x y⟩⟩⟩

end ProofSTT.Foundation.Hierarchy.Truth
