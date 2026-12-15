import ProofSTT.Foundation.Hierarchy.Recursor.Tarski

/-!
Length-indexed vectors as a mathematical function into a universe.
Inputs are ordinary runtime numerals. Elements can be at any rank.
The base marker is the promotion of [] to the element rank.
-/
namespace ProofSTT.Foundation.Hierarchy.Vectors
open Term Ty Higher Higher.Peano Recursor Derivation

def promote (i : Nat) := Promotion.ofLE (Nat.zero_le i)
def nilAt (i : Nat) := (promote i).raise truth
def base (i : Nat) := Term.box (nilAt i)
def next (i : Nat) (a : Term) := Term.box (.prod a.up.up (decodeSet i (.var 0)))
def codes (i : Nat) (a : Term) := function (i+1) (base i) (next i a)
def vec (i : Nat) (a n : Term) := decodeSet i (call (i+1) (codes i a) n)

def lengthAt (i : Nat) (A : SetAt i) : Nat → SetAt i
  | 0 => one ((promote i).point Val.nil)
  | n+1 => product A (lengthAt i A n)

theorem at_zero (A : VTy) : lengthAt 0 A 0 = one Val.nil := rfl
theorem at_succ {i} (A : SetAt i) (n) (x y : Domain i) :
    lengthAt i A (n+1) (node i x y) ↔ A x ∧ lengthAt i A n y := at_node ..

variable {Γ : Scope} {Δ : Context} {ρ : Assignment} {i : Nat} {a n x xs : Term}

theorem denoted (ρ : Assignment) (i : Nat) (a : Term) :
    Solution ρ (i+1) (base i) (next i a)
      (fun n => Hierarchy.box (lengthAt i (eval ρ i a) n)) := by
  constructor
  · rw [base,eval_box,nilAt,(promote i).eval_raise (z := Val.nil) (by rfl)]
    rfl
  · intro n
    simp only [stepAt,atNumber,next,eval_box,eval_prod,eval_up,eval_decode,eval_var,add_here]
    rw [union_one]; rfl

theorem eval_vec {m} (e : eval ρ 0 n = one (number m)) :
    eval ρ i (vec i a n) = lengthAt i (eval ρ i a) m := by
  rw [vec,codes,eval_decode,eval_call e,agrees (denoted ..),union_one]

theorem valid_nil (Γ : Scope) (i) : (nilAt i).valid Γ i := (promote i).valid_raise rfl
theorem valid_next (v : a.valid Γ i) : (next i a).valid ((i+1)::0::Γ) (i+1) :=
  valid_box (valid_prod (valid_up (valid_up v _) _) (valid_decode (valid_here ..)))
theorem valid_codes (v : a.valid Γ i) : (codes i a).valid Γ (rank (i+1)+1) :=
  valid_function (valid_box (valid_nil Γ i)) (valid_next v)
theorem valid_vec (v : a.valid Γ i) (h : n.valid Γ 0) : (vec i a n).valid Γ i :=
  valid_decode (Mixed.valid_app _ _ (valid_codes v) h)

def init (w : Scoped Γ Δ) (i : Nat) :
    Proof Γ Δ (typed (i+1) (base i) ((universeOf i).inst truth)) := quote w (valid_nil Γ i)

def step (w : Scoped Γ Δ) (v : a.valid Γ i) :
    Step Γ Δ (i+1) (universeOf i) (next i a) :=
  let m := (w.extend (numbersValid Γ)).extend (valid_universe _ i)
  quote m (valid_prod (valid_up (valid_up v _) _) (valid_decode (valid_here ..)))

def formation (w : Scoped Γ Δ) (v : a.valid Γ i) :
    Proof Γ Δ (typed (rank (i+1)+1) (codes i a) (Recursor.space (i+1) (universeOf i))) :=
  build (init w i) (step w v)

theorem step_eq (i a n x) :
    applyStep (next i a) n x = Term.box (.prod a (decodeSet i x)) := by
  rw [apply_eq,next,Term.bind,Term.bind,bind_decode]
  change Term.box (.prod (a.up.up.bind (push x (push n Term.var))) (decodeSet i x)) = _
  simp only [Term.up,bind_rename]
  change Term.box (.prod (a.bind Term.var) _) = _
  rw [bind_id]

def zeroEq (w : Scoped Γ Δ) (v : a.valid Γ i) :
    Proof Γ Δ (eqv i (vec i a truth) (nilAt i)) :=
  let e := betaZero w (valid_box (valid_nil Γ i)) (valid_next v)
  (eqlCongr (valid_decode (valid_here Γ (i+1))) e).convert rfl
    (by rw [inst_decode,inst_decode]; rfl) |>.link (decodeQuote w (valid_nil Γ i))

def succEq (v : a.valid Γ i) (p : Proof Γ Δ (typed 0 n numbers)) :
    Proof Γ Δ (eqv i (vec i a (successor n)) (.prod a (vec i a n))) := by
  have e := betaSucc (init p.ctx i) (step p.ctx v) p
  rw [step_eq] at e
  have k := eqlCongr (valid_decode (valid_here Γ (i+1))) e
  rw [inst_decode,inst_decode] at k
  exact k.link (decodeQuote p.ctx (valid_prod v (valid_vec v p.point)))

def nilIn (w : Scoped Γ Δ) (v : a.valid Γ i) :
    Derivation Γ Δ i (nilAt i) (vec i a truth) := (zeroEq w v).projectR.read

def consIn (p : Proof Γ Δ (typed 0 n numbers))
    (l : Derivation Γ Δ i x a) (r : Derivation Γ Δ i xs (vec i a n)) :
    Derivation Γ Δ i (.prod x xs) (vec i a (successor n)) :=
  (prod l r).trans (succEq l.dst p).projectR.read

end ProofSTT.Foundation.Hierarchy.Vectors
