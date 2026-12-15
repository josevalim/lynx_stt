import ProofSTT.Algebra.Upper.Coding
import ProofSTT.Algebra.Arithmetic

/-! Arithmetic formulas for the codes of expressions, values and environments.
One set encodes three mutually inductive predicates using distinct tags. -/
namespace ProofSTT.Algebra.Upper
open Arithmetic

abbrev N := Num
abbrev F := Formula
abbrev nv := Num.var

/-- Binary numerals in the target avoid a linear list of successors. -/
def lit : Nat → N
  | 0 => .zero
  | n+1 =>
    let half := lit ((n+1)/2)
    let twice := Num.mul (.succ (.succ .zero)) half
    if (n+1)%2 = 0 then twice else .succ twice
termination_by n => n
decreasing_by exact Nat.div_lt_self (Nat.succ_pos _) (by decide)

@[simp] theorem lit_val (ν : Numbers) (n : Nat) : (lit n).value ν = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [lit,Num.value]
    | succ n =>
      have k := ih ((n+1)/2) (Nat.div_lt_self (Nat.succ_pos _) (by decide))
      rw [lit]
      split <;> simp only [Num.value,k] <;> omega

def tuple (x y : N) : N := .add (.mul (.add x y) (.add x y)) x
def key (tag : Nat) (x : N) := tuple (lit tag) x

theorem tuple_val (ν : Numbers) (x y : N) :
    (tuple x y).value ν = pack (x.value ν) (y.value ν) := rfl
theorem key_val (ν : Numbers) (i : Nat) (x : N) :
    (key i x).value ν = pack i (x.value ν) := by rw [key,tuple_val,lit_val]

def conj (p q : F) : F := .imp (.imp p (.imp q .falsum)) .falsum
def neg (p : F) : F := .imp p .falsum
def existsN (p : F) : F := neg (.allNum (neg p))
def both (ps : List F) := ps.foldr conj (.imp .falsum .falsum)

theorem conj_iff (ν : Numbers) (σ : Sets) (p q : F) :
    (conj p q).holds ν σ ↔ p.holds ν σ ∧ q.holds ν σ := by
  simp [conj,Formula.holds]

theorem existsN_iff (ν : Numbers) (σ : Sets) (p : F) :
    (existsN p).holds ν σ ↔ ∃ n, p.holds (push n ν) σ := by
  simp [existsN,neg,Formula.holds]

def E (x : N) := Formula.mem (key 0 x) 0
def V (x : N) := Formula.mem (key 1 x) 0
def G (x : N) := Formula.mem (key 2 x) 0

def exprAt (S : Ty Nat) (x : Nat) := S (pack 0 x)
def valAt (S : Ty Nat) (x : Nat) := S (pack 1 x)
def envAt (S : Ty Nat) (x : Nat) := S (pack 2 x)

structure Grammar (S : Ty Nat) : Prop where
  var (i : Nat) : exprAt S (pack 0 i)
  atom (i : Nat) : exprAt S (pack 1 i)
  nil : exprAt S (pack 2 0)
  cons (x y : Nat) : exprAt S x → exprAt S y → exprAt S (pack 3 (pack x y))
  lam (x : Nat) : exprAt S x → exprAt S (pack 4 x)
  app (x y : Nat) : exprAt S x → exprAt S y → exprAt S (pack 5 (pack x y))
  cond (x y z : Nat) :
    exprAt S x → exprAt S y → exprAt S z → exprAt S (pack 6 (pack x (pack y z)))
  recList (x y : Nat) : exprAt S x → exprAt S y → exprAt S (pack 7 (pack x y))
  sym (i : Nat) : valAt S (pack 0 i)
  empty : valAt S (pack 1 0)
  pair (x y : Nat) : valAt S x → valAt S y → valAt S (pack 2 (pack x y))
  closure (x y : Nat) : exprAt S x → envAt S y → valAt S (pack 3 (pack x y))
  recursor (x y z : Nat) :
    valAt S x → exprAt S y → envAt S z → valAt S (pack 4 (pack x (pack y z)))
  start : envAt S (pack 0 0)
  extend (v e : Nat) : valAt S v → envAt S e → envAt S (pack 1 (pack v e))

def syntaxRules : F :=
  let a := nv 0
  let b := nv 1
  let c := nv 2
  both [
    .allNum (E (key 0 a)), .allNum (E (key 1 a)), E (key 2 .zero),
    .allNum (.allNum (.imp (E b) (.imp (E a) (E (key 3 (tuple b a)))))),
    .allNum (.imp (E a) (E (key 4 a))),
    .allNum (.allNum (.imp (E b) (.imp (E a) (E (key 5 (tuple b a)))))),
    .allNum (.allNum (.allNum (.imp (E c) (.imp (E b) (.imp (E a)
      (E (key 6 (tuple c (tuple b a))))))))),
    .allNum (.allNum (.imp (E b) (.imp (E a) (E (key 7 (tuple b a)))))),
    .allNum (V (key 0 a)), V (key 1 .zero),
    .allNum (.allNum (.imp (V b) (.imp (V a) (V (key 2 (tuple b a)))))),
    .allNum (.allNum (.imp (E b) (.imp (G a) (V (key 3 (tuple b a)))))),
    .allNum (.allNum (.allNum (.imp (V c) (.imp (E b) (.imp (G a)
      (V (key 4 (tuple c (tuple b a))))))))),
    G (key 0 .zero),
    .allNum (.allNum (.imp (V b) (.imp (G a) (G (key 1 (tuple b a))))))]

theorem syntax_iff (ν : Numbers) (σ : Sets) :
    syntaxRules.holds ν σ ↔ Grammar (σ 0) := by
  simp only [syntaxRules,both,List.foldr,conj_iff,E,V,G,Formula.holds,key_val,tuple_val,
    nv,Num.value,push,imp_self,and_true]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩

theorem Grammar.hasExpr {S : Ty Nat} (h : Grammar S) (e : Expr) : exprAt S (expr e) := by
  induction e with
  | var i => exact h.var i
  | atom a => exact h.atom _
  | nil => exact h.nil
  | cons _ _ i j => exact h.cons _ _ i j
  | lam _ i => exact h.lam _ i
  | app _ _ i j => exact h.app _ _ i j
  | ifNil _ _ _ i j k => exact h.cond _ _ _ i j k
  | recList _ _ i j => exact h.recList _ _ i j

theorem Grammar.hasVal {S : Ty Nat} (h : Grammar S) (x : Val) : valAt S (value x) := by
  induction x using Val.rec (motive_2 := fun vs => envAt S (env vs))
  case atom => exact h.sym _
  case nil => exact h.empty
  case cons i j => exact h.pair _ _ i j
  case closure i => exact h.closure _ _ (h.hasExpr _) i
  case recList i j => exact h.recursor _ _ _ i (h.hasExpr _) j
  · exact h.start
  · exact h.extend _ _ (by assumption) (by assumption)

theorem Grammar.hasEnv {S : Ty Nat} (h : Grammar S) (σ : Env) : envAt S (env σ) := by
  induction σ with
  | nil => exact h.start
  | cons _ _ i => exact h.extend _ _ (h.hasVal _) i

def codes : Ty Nat := fun n =>
  (∃ e, n = pack 0 (expr e)) ∨ (∃ v, n = pack 1 (value v)) ∨ (∃ σ, n = pack 2 (env σ))

theorem codeE (n : Nat) : exprAt codes n ↔ ∃ e, n = expr e := by simp [exprAt,codes]
theorem codeV (n : Nat) : valAt codes n ↔ ∃ v, n = value v := by simp [valAt,codes]
theorem codeG (n : Nat) : envAt codes n ↔ ∃ s, n = env s := by simp [envAt,codes]

theorem grammar : Grammar codes := by
  constructor <;> simp only [codeE,codeV,codeG]
  · exact fun i => ⟨.var i,rfl⟩
  · intro i
    obtain ⟨s,rfl⟩ := string_onto i
    exact ⟨.atom s,rfl⟩
  · exact ⟨.nil,rfl⟩
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨.cons a b,rfl⟩
  · rintro _ ⟨b,rfl⟩
    exact ⟨.lam b,rfl⟩
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨.app a b,rfl⟩
  · rintro _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩
    exact ⟨.ifNil a b c,rfl⟩
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨.recList a b,rfl⟩
  · intro i
    obtain ⟨s,rfl⟩ := string_onto i
    exact ⟨.atom s,rfl⟩
  · exact ⟨.nil,rfl⟩
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨.cons a b,rfl⟩
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨.closure a b,rfl⟩
  · rintro _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩
    exact ⟨.recList a b c,rfl⟩
  · exact ⟨[],rfl⟩
  · rintro _ _ ⟨v,rfl⟩ ⟨σ,rfl⟩
    exact ⟨v::σ,rfl⟩

def isExpr (n : N) : F := .allSet (.imp syntaxRules (E n))
def isVal (n : N) : F := .allSet (.imp syntaxRules (V n))
def isEnv (n : N) : F := .allSet (.imp syntaxRules (G n))

theorem isExpr_iff (ν : Numbers) (σ : Sets) (n : N) :
    (isExpr n).holds ν σ ↔ ∃ e, n.value ν = expr e := by
  simp only [isExpr,Formula.holds,syntax_iff,push,E,key_val]
  exact ⟨fun h => (codeE _).mp (h _ grammar),by rintro ⟨e,w⟩ _ h; rw [w]; exact h.hasExpr _⟩

theorem isVal_iff (ν : Numbers) (σ : Sets) (n : N) :
    (isVal n).holds ν σ ↔ ∃ v, n.value ν = value v := by
  unfold isVal
  rw [Formula.holds]
  simp only [Formula.holds,syntax_iff,push,V,key_val]
  exact ⟨fun h => (codeV _).mp (h _ grammar),by rintro ⟨v,w⟩ _ h; rw [w]; exact h.hasVal _⟩

theorem isEnv_iff (ν : Numbers) (σ : Sets) (n : N) :
    (isEnv n).holds ν σ ↔ ∃ e, n.value ν = env e := by
  unfold isEnv
  rw [Formula.holds]
  simp only [Formula.holds,syntax_iff,push,G,key_val]
  exact ⟨fun h => (codeG _).mp (h _ grammar),by rintro ⟨v,w⟩ _ h; rw [w]; exact h.hasEnv _⟩

end ProofSTT.Algebra.Upper
