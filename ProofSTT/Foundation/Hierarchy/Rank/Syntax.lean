import ProofSTT.Foundation.Hierarchy.Rank.Equations

/-!
The truth table is specified *in the algebra*. At construction time,
enumerate the finitely many admissible input and output ranks. The
resulting term contains no quantification over ranks, no evaluator
and no test for validity of arbitrary syntax trees.
-/
namespace ProofSTT.Foundation.Hierarchy.Rank
open Term Ty

variable {n i j : Nat}

def markT (n : Nat) (c : Term) := (promote (Nat.zero_le (n+1))).send c
def label (n i : Nat) := markT n (.lit (T.encode i))
def initial := Term.box .bot
def extend (h : i ≤ n) (x e : Term) :=
  Term.prod (.prod (label n i) (.box ((promote h).send x))) e

def fetch (h : i ≤ n) (r e c : Term) := collect i (inc (n+1)
  (.prod (label n i) (.prod e.up (.prod (markT n c.up)
    ((promote (Nat.le_succ_of_le h)).send (.var 0))))) r.up)

def tagged (m : Nat) (c : Term) := Term.prod (.lit (T.encode m)) c
def annotated (m j : Nat) (c : Term) := tagged m (tagged j c)
def head (i j : Nat) := if i = j then Term.var 0 else .bot

def nilRule (h : i ≤ n) (r : Term) :=
  every 0 top (eqv i (fetch h r.up initial (tagged 2 (.var 0))) .bot)

def basic (h : i ≤ n) (r e : Term) :=
  let a := fetch h r.up.up e.up.up (.var 1)
  let b := fetch h r.up.up e.up.up (.var 0)
  let result := fun m => fetch h r.up.up e.up.up (tagged m (.prod (.var 1) (.var 0)))
  Term.meet (eqv i (fetch h r e (tagged 0 truth)) .bot)
    (.meet (every 0 top (eqv i (fetch h r.up e.up (tagged 3 (.var 0)))
      (.neg (fetch h r.up e.up (.var 0)))))
    (every 0 top (every 0 top (.meet (eqv i (result 5) (.join a b))
      (.meet (eqv i (result 6) (.meet a b)) (eqv i (result 7) (.prod a b)))))))

def runtime (n : Nat) (r e : Term) :=
  let read := fetch (Nat.zero_le n)
  Term.meet (every 0 top (eqv 0 (read r.up e.up (tagged 1 (.var 0))) (.var 0)))
    (every 0 top (every 0 top (eqv 0 (read r.up.up e.up.up (tagged 8 (.prod (.var 1) (.var 0))))
      (.arr (read r.up.up e.up.up (.var 1)) (read r.up.up e.up.up (.var 0))))))

def boxing (h : i+1 ≤ n) (r e : Term) := every 0 top (eqv (i+1)
  (fetch h r.up e.up (tagged 10 (.var 0)))
  (.box (fetch (Nat.le_of_succ_le h) r.up e.up (.var 0))))

def boxes : {i : Nat} → i ≤ n → Term → Term → Term
  | 0, _, _, _ => truth
  | _+1, h, r, e => boxing h r e

def variables (h : i ≤ n) (k : j ≤ n) (r e : Term) := everyType j (.meet
  (eqv i (fetch h r.up (extend k (.var 0) e.up) (tagged 2 truth)) (head i j))
  (every 0 top (eqv i
    (fetch h r.up.up (extend k (.var 1) e.up.up) (tagged 2 (.prod truth (.var 0))))
    (fetch h r.up.up e.up.up (tagged 2 (.var 0))))))

def binders (h : i ≤ n) (k : j ≤ n) (r e : Term) :=
  Term.meet (every 0 top (eqv i (fetch h r.up e.up (annotated 4 j (.var 0)))
    (.all j (fetch h r.up.up (extend k (.var 0) e.up.up) (.var 1)))))
    (every 0 top (every 0 top (eqv i
      (fetch h r.up.up e.up.up (annotated 9 j (.prod (.var 1) (.var 0))))
      (.iUnion j (fetch k r.up.up e.up.up (.var 1))
        (fetch h r.up.up.up (extend k (.var 0) e.up.up.up) (.var 1))))))

def through : (m : Nat) → ((l : Nat) → l ≤ m → Term) → Term
  | 0, f => f 0 (Nat.le_refl _)
  | m+1, f => .meet (through m (fun l h => f l (Nat.le_succ_of_le h))) (f (m+1) (Nat.le_refl _))

def equations (n : Nat) (r : Term) :=
  let e := Term.var 0
  Term.meet (through n fun _ h => nilRule h r)
    (every (n+1) top (.meet (runtime n r.up e) (through n fun _ h =>
      .meet (boxes h r.up e) (.meet (basic h r.up e)
        (through n fun _ k => .meet (variables h k r.up e) (binders h k r.up e))))))

def interpret (h : i ≤ n) (c : Term) :=
  ex (n+1) (select (equations n (.var 0)) (fetch h (.var 0) initial c.up))

def self (n : Nat) := collect 0 (inc 0 (.var 0) (interpret (Nat.zero_le n) (.var 0)))

end ProofSTT.Foundation.Hierarchy.Rank
