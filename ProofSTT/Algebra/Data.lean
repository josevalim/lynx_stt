import ProofSTT.Algebra.Programs
import ProofSTT.Algebra.Guarded

/-! Programs over the encodings of lists and naturals. Theorems about their
execution are reflected into inclusions of closed type expressions. -/
namespace ProofSTT.Algebra
open Ty

namespace Program

def param : Program := .thenDo .second (.thenDo .second .first)
def ih : Program := .thenDo .second (.thenDo .second .second)
def tail : Program := .thenDo .second .first
def append : Program := .fold .second (.pair .first ih)
def rev : Program := .thenDo (.pair .input .nil)
  (.fold .nil (.thenDo (.pair ih (.pair .first .nil)) append))
def length : Program := .thenDo (.pair .input .nil) (.fold .nil (.pair .nil ih))
def add : Program := append
def mul : Program := .fold .nil (.thenDo (.pair param ih) add)
def pred : Program := .second
def sub : Program := .fold .second (.thenDo ih pred)

def encodeList : List Val → Val
  | [] => .nil
  | x::xs => .cons x (encodeList xs)

theorem encode_inj {xs ys} (h : encodeList xs = encodeList ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs i =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨rfl,k⟩ := Val.cons.inj h
      rw [i k]

theorem list_iff (ρ : Model) (a : T) (v : Val) :
    (T.listOf a).den ρ v ↔ ∃ xs, v = encodeList xs ∧ ∀ x ∈ xs, a.den ρ x := by
  rw [Guarded.list_agrees]
  constructor
  · apply lists.induction
    · exact ⟨[],rfl,by simp⟩
    · rintro x xs ax _ ⟨ys,rfl,h⟩
      exact ⟨x::ys,rfl,by simp [ax]; exact h⟩
  · rintro ⟨xs,rfl,h⟩
    induction xs with
    | nil => exact lists.nil _
    | cons x xs i =>
      exact lists.cons (h _ (.head _)) (i (fun _ m => h _ (.tail _ m)))

theorem list_top (ρ : Model) (v : Val) :
    (T.listOf T.top).den ρ v ↔ ∃ xs, v = encodeList xs := by
  simp [list_iff,any]

theorem fold_nil (z s : Program) (p : Val) :
    (fold z s).run (.cons .nil p) = z.run (.cons .nil p) := by
  rw [run,recursor]
  simp

theorem fold_cons (z s : Program) (h t p : Val) :
    (fold z s).run (.cons (.cons h t) p) =
      s.run (args h t p ((fold z s).run (.cons t p))) := by
  rw [run,recursor,run]

theorem run_append (xs ys : List Val) :
    append.run (.cons (encodeList xs) (encodeList ys)) = encodeList (xs ++ ys) := by
  induction xs with
  | nil => rw [encodeList,append,fold_nil]; rfl
  | cons x xs i =>
    rw [encodeList,append,fold_cons]
    change Val.cons x (append.run (.cons (encodeList xs) (encodeList ys))) = _
    rw [i]
    rfl

theorem run_rev (xs : List Val) : rev.run (encodeList xs) = encodeList xs.reverse := by
  let f := fold nil (.thenDo (.pair ih (.pair .first .nil)) append)
  change f.run (.cons (encodeList xs) .nil) = _
  induction xs with
  | nil => rw [encodeList,fold_nil]; rfl
  | cons x xs i =>
    rw [encodeList,fold_cons]
    change append.run (.cons (f.run (.cons (encodeList xs) .nil)) (encodeList [x])) = _
    rw [i,run_append,List.reverse_cons]

theorem run_length (xs : List Val) : length.run (encodeList xs) = T.encode xs.length := by
  let f := fold nil (.pair .nil ih)
  change f.run (.cons (encodeList xs) .nil) = _
  induction xs with
  | nil => rw [encodeList,fold_nil]; rfl
  | cons x xs i =>
    rw [encodeList,fold_cons]
    change Val.cons .nil (f.run (.cons (encodeList xs) .nil)) = _
    rw [i]
    rfl

theorem run_add (n m : Nat) :
    add.run (.cons (T.encode n) (T.encode m)) = T.encode (n+m) := by
  induction n with
  | zero => rw [add,append,T.encode,fold_nil,Nat.zero_add]; rfl
  | succ n i =>
    rw [add,append,T.encode,fold_cons,Nat.succ_add]
    change Val.cons .nil (add.run (.cons (T.encode n) (T.encode m))) = _
    rw [i]
    rfl

theorem run_mul (n m : Nat) :
    mul.run (.cons (T.encode n) (T.encode m)) = T.encode (n*m) := by
  induction n with
  | zero => rw [mul,T.encode,fold_nil,Nat.zero_mul]; rfl
  | succ n i =>
    rw [mul,T.encode,fold_cons,Nat.succ_mul,Nat.add_comm]
    change add.run (.cons (T.encode m) (mul.run (.cons (T.encode n) (T.encode m)))) = _
    rw [i,run_add]

theorem run_pred (m : Nat) : pred.run (T.encode m) = T.encode (m-1) := by
  cases m <;> rfl

/-- The subtrahend is first so the recursion consumes it. -/
theorem run_sub (n m : Nat) :
    sub.run (.cons (T.encode n) (T.encode m)) = T.encode (m-n) := by
  induction n with
  | zero => rw [sub,T.encode,fold_nil]; rfl
  | succ n i =>
    rw [sub,T.encode,fold_cons]
    change pred.run (sub.run (.cons (T.encode n) (T.encode m))) = _
    rw [i,run_pred,Nat.sub_sub]

def equation (a : T) (p q : Program) : T :=
  T.every a (T.eqv (p.compile.up.fiber x) (q.compile.up.fiber x))

theorem equation_iff (ρ : Model) (v : Val) (a : T) (p q : Program) :
    (equation a p q).den ρ v ↔ ∀ z, a.den ρ z → p.run z = q.run z := by
  rw [equation,T.den_every]
  apply forall_congr'
  intro z
  apply forall_congr'
  intro _
  have f (r : Program) : (r.compile.up.fiber x).den (push (one z) ρ) = one (r.run z) :=
    fiber_graph ((T.den_up ..).trans (correct _ _)) rfl
  rw [T.den_eqv,f,f]
  exact ⟨fun h => (show one (q.run z) (p.run z) by rw [← h]; rfl), fun e => e ▸ rfl⟩

def involutive : T := equation (T.listOf T.top) (.thenDo rev rev) .input

theorem reversal (ρ : Model) : T.top.den ρ ⊑ involutive.den ρ := by
  intro v _
  rw [involutive,equation_iff]
  intro z m
  obtain ⟨xs,rfl⟩ := (list_top ..).mp m
  change rev.run (rev.run (encodeList xs)) = encodeList xs
  rw [run_rev,run_rev,List.reverse_reverse]

end Program
end ProofSTT.Algebra
