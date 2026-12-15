import ProofSTT.Foundation.Hierarchy.Lifting
import ProofSTT.Foundation.Recursive

/-!
A finite data format for the entire rank-zero grammar. Constructors use
unary numerals for tags. The only other data in a code are the actual
arguments of literal nodes. Total parsing gives a convenient semantics
even for junk inputs. No claim is made about their intended meaning.
-/
namespace ProofSTT.Foundation.Hierarchy.Truth
open Ty

def unary (tag : Nat) (v : Val) := Val.cons (T.encode tag) v
def binary (tag : Nat) (v w : Val) := unary tag (.cons v w)

def code : T → Val
  | .bot => unary 0 .nil
  | .lit v => unary 1 v
  | .var n => unary 2 (T.encode n)
  | .neg t => unary 3 (code t)
  | .all b => unary 4 (code b)
  | .join a b => binary 5 (code a) (code b)
  | .meet a b => binary 6 (code a) (code b)
  | .prod a b => binary 7 (code a) (code b)
  | .arr a b => binary 8 (code a) (code b)
  | .iUnion a b => binary 9 (code a) (code b)

def index : Val → Nat
  | .cons .nil x => (index x).succ
  | _ => 0

@[simp] theorem index_encode (n : Nat) : index (T.encode n) = n := by
  induction n <;> simp [T.encode,index, *]

def parse : Val → T
  | .cons k v =>
    match index k with
    | 0 => .bot
    | 1 => .lit v
    | 2 => .var (index v)
    | 3 => .neg (parse v)
    | 4 => .all (parse v)
    | t+5 => match v with
      | .cons a b =>
        match t with
        | 0 => .join (parse a) (parse b)
        | 1 => .meet (parse a) (parse b)
        | 2 => .prod (parse a) (parse b)
        | 3 => .arr (parse a) (parse b)
        | _ => .iUnion (parse a) (parse b)
      | _ => .bot
  | _ => .bot

@[simp] theorem parse_code (t : T) : parse (code t) = t := by
  induction t <;> simp [code,unary,binary,parse, *]

/-- Environments are finite pairs of boxed types. A lookup beyond the
last entry defaults to the empty set. -/
abbrev Env1 := Domain 1
def initial : Env1 := box (i := 0) empty
def cons (A : SetAt 0) (e : Env1) := node 1 (box A) e

def lookup (e : Env1) : Model
  | 0 => match e with
    | .pair a _ => decode (i := 0) a
    | .box _ => empty
  | n+1 => match e with
    | .pair _ es => lookup es n
    | .box _ => empty

theorem lookup_initial : lookup initial = fun _ => empty := by
  funext n; cases n <;> rfl

theorem lookup_cons (A : SetAt 0) (e : Env1) : lookup (cons A e) = push A (lookup e) := by
  funext n; cases n <;> rfl

def key (e : Env1) (c v : Val) : Domain 1 :=
  node 1 e (node 1 (lift (i := 0) c) (lift (i := 0) v))

theorem key_eq {e e' : Env1} {c v c' v' : Val} (h : key e c v = key e' c' v') :
    e = e' ∧ c = c' ∧ v = v' := by
  rw [key,key,node_inj,node_inj] at h
  exact ⟨h.1,lift_inj h.2.1,lift_inj h.2.2⟩

abbrev Relation := SetAt 1
def get (R : Relation) (e : Env1) (c : Val) : VTy := fun v => R (key e c v)

/-- Compositional equations for a putative interpretation. The binder
clauses range over the full power set and over individual values. -/
structure Correct (R : Relation) : Prop where
  bot (e : Env1) : get R e (unary 0 .nil) = empty
  lit (e : Env1) (v : Val) : get R e (unary 1 v) = one v
  nil (n : Val) : get R initial (unary 2 n) = empty
  head (e : Env1) (A : SetAt 0) : get R (cons A e) (unary 2 .nil) = A
  tail (e : Env1) (A : SetAt 0) (n : Val) :
    get R (cons A e) (unary 2 (.cons .nil n)) = get R e (unary 2 n)
  neg (e : Env1) (x : Val) : get R e (unary 3 x) = ∼ₜ get R e x
  all (e : Env1) (x : Val) : get R e (unary 4 x) =
    fun v => ∀ A : SetAt 0, get R (cons A e) x v
  join (e : Env1) (x y : Val) : get R e (binary 5 x y) = get R e x ⋓ get R e y
  meet (e : Env1) (x y : Val) : get R e (binary 6 x y) = get R e x ⋒ get R e y
  prod (e : Env1) (x y : Val) : get R e (binary 7 x y) = pair (get R e x) (get R e y)
  arr (e : Env1) (x y : Val) : get R e (binary 8 x y) = ordinary (get R e x) (get R e y)
  iUnion (e : Env1) (x y : Val) : get R e (binary 9 x y) =
    fun v => ∃ a, get R e x a ∧ get R (cons (one a) e) y v

def semantic : Relation := fun z =>
  ∃ e c v, z = key e c v ∧ (parse c).den (lookup e) v

theorem semantic_get (e : Env1) (c : Val) : get semantic e c = (parse c).den (lookup e) := by
  funext v; apply propext
  constructor
  · rintro ⟨a,b,w,h,k⟩
    obtain ⟨rfl,rfl,rfl⟩ := key_eq h
    exact k
  · intro h; exact ⟨e,c,v,rfl,h⟩

theorem exists_correct : Correct semantic := by
  constructor <;> intros <;> simp only [semantic_get,lookup_initial,lookup_cons] <;> rfl

def environment : List VTy → Env1
  | [] => initial
  | A::As => cons A (environment As)

variable {R : Relation}

theorem Correct.variable (h : Correct R) (n : Nat) (s : List VTy) :
    get R (environment s) (code (.var n)) = lookup (environment s) n := by
  induction n generalizing s with
  | zero =>
    cases s with
    | nil => exact h.nil _
    | cons => exact h.head _ _
  | succ n ih =>
    cases s with
    | nil => exact h.nil _
    | cons A s => exact (h.tail (environment s) A (T.encode n)).trans (ih s)

theorem Correct.agrees (h : Correct R) (s : List VTy) (t : T) :
    get R (environment s) (code t) = t.den (lookup (environment s)) := by
  induction t generalizing s with
  | bot => exact h.bot _
  | lit v => exact h.lit _ _
  | var n => exact h.variable n s
  | neg a ih => rw [code,h.neg,ih]; rfl
  | join a b l r => rw [code,h.join,l,r]; rfl
  | meet a b l r => rw [code,h.meet,l,r]; rfl
  | prod a b l r => rw [code,h.prod,l,r]; rfl
  | arr a b l r => rw [code,h.arr,l,r]; rfl
  | all b ih =>
    rw [code,h.all]
    funext v; apply propext
    apply forall_congr'
    intro A
    rw [← environment,ih,environment,lookup_cons]
  | iUnion a b l r =>
    rw [code,h.iUnion,l]
    funext v; apply propext
    apply exists_congr
    intro x
    apply and_congr_right
    intro _
    rw [← environment,r,environment,lookup_cons]

end ProofSTT.Foundation.Hierarchy.Truth
