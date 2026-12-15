import ProofSTT.Foundation.Omega.Strict

/-!
The uniform interpreter stops at finite input levels. A limit
expression admits a finite quote but there is no internal truth set
for its own fragment. This argument uses no effectiveness assumption.
-/
namespace ProofSTT.Foundation.Omega.Ceiling
open Ty Term

/-- Only use ranked terms as an injective syntax tree format. The
zero labels below do not interpret a binder over the runtime domain. -/
def raw : Term → Hierarchy.Term
  | .bot => .bot
  | .lit v => .lit v
  | .var n => .var n
  | .neg t => .neg (raw t)
  | .join a b => .join (raw a) (raw b)
  | .meet a b => .meet (raw a) (raw b)
  | .prod a b => .prod (raw a) (raw b)
  | .arr a b => .arr (raw a) (raw b)
  | .box a => .box (raw a)
  | .all b => .all 0 (raw b)
  | .iUnion a b => .iUnion 0 (raw a) (raw b)

def eraseRank : Hierarchy.Term → Term
  | .bot => .bot
  | .lit v => .lit v
  | .var n => .var n
  | .neg t => .neg (eraseRank t)
  | .join a b => .join (eraseRank a) (eraseRank b)
  | .meet a b => .meet (eraseRank a) (eraseRank b)
  | .prod a b => .prod (eraseRank a) (eraseRank b)
  | .arr a b => .arr (eraseRank a) (eraseRank b)
  | .box a => .box (eraseRank a)
  | .all _ b => .all (eraseRank b)
  | .iUnion _ a b => .iUnion (eraseRank a) (eraseRank b)

@[simp] theorem erase_raw (t : Term) : eraseRank (raw t) = t := by
  induction t <;> simp [raw,eraseRank, *]

def number (t : Term) := Hierarchy.Rank.number (raw t)
def code (t : Term) := runtime (Hierarchy.Rank.code (raw t))
def missing (m : Nat) := ¬ ∃ t : Term, number t = m ∧ t.valid 0 ∧
  eval emptyEnv t (runtime (Algebra.T.encode m))

theorem number_inj : Function.Injective number := by
  intro t s e
  simpa using congrArg eraseRank (Hierarchy.Rank.number_inj e)

theorem at_number (t : Term) (s : t.valid 0) : missing (number t) ↔
    ¬eval emptyEnv t (runtime (Algebra.T.encode (number t))) := by
  apply not_congr
  constructor
  · rintro ⟨a,k,_,m⟩
    rwa [number_inj k] at m
  · exact fun m => ⟨t,rfl,s,m⟩

theorem beyond_limit : ¬Defines missing := by
  rintro ⟨d,s,h⟩
  have wrong := (h (number d)).trans (at_number d s)
  exact (fun n => n (wrong.mpr n)) (fun k => wrong.mp k k)

theorem no_self (d : Term) (s : d.valid 0) :
    ¬∀ t : Term, t.valid 0 → (eval emptyEnv d (code t) ↔ eval emptyEnv t (code t)) := by
  intro h
  have bad := h (.neg d) s
  rw [eval_neg] at bad
  exact (fun n => n (bad.mpr n)) (fun k => bad.mp k k)

theorem no_inclusion_test (q : Term) (s : q.valid 0) :
    ¬∀ a b : Term, a.valid 0 → b.valid 0 →
      (eval emptyEnv q (code (inc a b)) ↔ eval emptyEnv a ⊑ eval emptyEnv b) := by
  intro h
  -- A diagonal inclusion needs no operation for evaluating an arbitrary
  -- program. Only the syntax constructors for product and literal occur.
  let pairCode (k : Nat) (x y : Term) := tagged k (.prod x y)
  let quoteInc (x : Term) :=
    tagged 6 (.prod (.lit (Hierarchy.Rank.code (raw truth)))
      (tagged 3 (pairCode 9 truth (.prod (pairCode 6 (tagged 1 x) (tagged 3 x))
        (.lit (Hierarchy.Rank.code (raw truth)))))))
  let d := refineBy top (notP (inc (quoteInc (.var 0)) q.up))
  have ok : d.valid 0 := by
    simp [d,quoteInc,pairCode,tagged,refineBy,select,top,truth,notP,diff,inc,squash,valid,s]
  let c := Hierarchy.Rank.code (raw d)
  let σ := push (one (runtime c)) emptyEnv
  have e : eval σ (quoteInc (.var 0)) = one (code (inc (.lit c) d)) := by
    simp only [quoteInc,pairCode,tagged,truth,eval_prod,eval_lit,eval_var,σ,push,product_runtime]
    rfl
  have k := h (.lit c) d rfl ok
  rw [eval_lit,Hierarchy.one_le] at k
  have m : eval emptyEnv d (runtime c) ↔ ¬eval emptyEnv q (code (inc (.lit c) d)) := by
    conv => lhs; unfold d
    rw [eval_refine,eval_top,Ty.any,and_iff_right trivial,holds_not,
      holds_inc,e,Hierarchy.one_le,eval_up]
  have z := k.trans m
  exact (fun n => n (z.mpr n)) (fun u => z.mp u u)

end ProofSTT.Foundation.Omega.Ceiling
