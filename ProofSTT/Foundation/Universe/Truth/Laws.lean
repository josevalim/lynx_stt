import ProofSTT.Foundation.Universe.Truth.Access

/-! Equations about all the constructors, as finite syntax. The term
d stands for the lower domain, including the guard on boxing. -/
namespace ProofSTT.Foundation.Universe.Truth
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Strata
open Limit (start parts parts_pair parts_start parse parse_code get fetch tagged)
open Hierarchy.Truth (unary binary)
universe u

variable {U V A B R : Subset.{u}} {x y z s : Obj.{u}}
variable {ρ : Env.{u}} {a b d e p r t : Term}

def basics (d r e : Term) :=
  let u := fun k => fetch r.up e.up (tagged k (.var 0))
  let x := fetch r.up e.up (.var 0)
  let a := fetch r.up.up e.up.up (.var 1)
  let b := fetch r.up.up e.up.up (.var 0)
  let out := fun k => fetch r.up.up e.up.up (tagged k (.prod (.var 1) (.var 0)))
  Term.meet (eqv (fetch r e (tagged 0 truth)) .bot)
    (.meet (every region (.meet (eqv (u 1) (.var 0))
      (.meet (eqv (u 3) (.meet d.up (.neg x))) (eqv (u 10) (.meet d.up (.box x))))))
      (every region (every region (.meet (eqv (out 5) (.join a b))
        (.meet (eqv (out 6) (.meet a b))
        (.meet (eqv (out 7) (.prod a b)) (eqv (out 8) (.arr a b))))))))

def slots (d r e : Term) :=
  let s := Term.prod (.var 0) e.up
  every (powerTy d) (.meet (eqv (fetch r.up s (tagged 2 truth)) (readSet (.var 0)))
    (every region (eqv (fetch r.up.up s.up (tagged 2 (.prod truth (.var 0))))
      (fetch r.up.up e.up.up (tagged 2 (.var 0))))))

def readAll (d r e c : Term) :=
  inter (powerTy d) (fetch r.up (.prod (.var 0) e.up) c.up)

def readUnion (d r e a b : Term) :=
  Term.iUnion (.meet d (fetch r e a)) (fetch r.up (.prod (.box (.var 0)) e.up) b.up)

def quantifiers (d r e : Term) :=
  Term.meet (every region
    (eqv (fetch r.up e.up (tagged 4 (.prod truth (.var 0)))) (readAll d.up r.up e.up (.var 0))))
    (every region (every region
      (eqv (fetch r.up.up e.up.up (tagged 9 (.prod truth (.prod (.var 1) (.var 0)))))
        (readUnion d.up.up r.up.up e.up.up (.var 1) (.var 0)))))

def equations (d r : Term) :=
  Term.meet (Limit.initial r) (every top (.meet (basics d.up r.up (.var 0))
    (.meet (slots d.up r.up (.var 0)) (quantifiers d.up r.up (.var 0)))))

theorem pair (a b : Term) :
    within (domain V) ρ (.prod a b) = product (within (domain V) ρ a) (within (domain V) ρ b) := rfl
theorem meet (a b : Term) :
    within (domain V) ρ (.meet a b) = within (domain V) ρ a ⋒ within (domain V) ρ b := rfl
theorem union (a b : Term) :
    within (domain V) ρ (.join a b) = within (domain V) ρ a ⋓ within (domain V) ρ b := rfl
theorem arr (a b : Term) :
    within (domain V) ρ (.arr a b) = arrow (within (domain V) ρ a) (within (domain V) ρ b) := rfl
theorem neg (a : Term) :
    within (domain V) ρ (.neg a) = domain V ⋒ ∼ₜ within (domain V) ρ a := rfl
theorem box (a : Term) :
    within (domain V) ρ (.box a) = domain V ⋒ boxes (within (domain V) ρ a) := rfl
theorem lit (v : Val) : within (domain V) ρ (.lit v) = one (runtime v) := rfl
theorem bot : within (domain V) ρ .bot = Ty.empty := rfl

theorem unmask (c : Hereditary V) (s) (v) : domain V ⋒ get (within (domain V) ρ r) s v =
    get (within (domain V) ρ r) s v :=
  mask (fun _ k => (c.unpack (c.unpack (bound c.toClosed ρ r _ k)).2).2)

theorem initial_iff (c : Hereditary V) :
    satisfies V ρ (Limit.initial r) ↔ initial (within (domain V) ρ r) := by
  simp only [Limit.initial,on_runtime c,local_eqv c,fetch_query c,local_up,truth,tagged,
    pair,lit,current_runtime c,Limit.product_runtime,Limit.query_one,unmask c,bot]; rfl

variable (h : Step U V)
include h

theorem basics_iff (k : within (domain V) ρ d = domain U) (m : within (domain V) ρ e = one s) :
    satisfies V ρ (basics d r e) ↔ basic U (within (domain V) ρ r) s := by
  simp only [basics,local_both,on_runtime h.dst,local_eqv h.dst,fetch_query h.dst,local_up,
    truth,tagged,pair,lit,current_runtime h.dst,previous_runtime h.dst,Limit.product_runtime,m,k,
    Limit.query_one,unmask h.dst,bot,neg,box,meet,union,arr,absorb h.sub]
  rfl

theorem slots_iff (k : within (domain V) ρ d = domain U) (m : within (domain V) ρ e = one s) :
    satisfies V ρ (slots d r e) ↔ variables h (within (domain V) ρ r) s := by
  rw [slots,every_set h k]
  unfold variables
  apply forall_congr'; intro A; apply forall_congr'; intro q
  simp only [local_both,on_runtime h.dst,local_eqv h.dst,fetch_query h.dst,local_up,
    truth,tagged,pair,lit,current_runtime h.dst,point (entry_in h q),Limit.product_runtime,m,
    product_one (entry h q) s,Limit.query_one,unmask h.dst,read_entry h]
  rfl

end ProofSTT.Foundation.Universe.Truth
