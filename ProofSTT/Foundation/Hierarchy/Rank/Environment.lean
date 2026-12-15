import ProofSTT.Foundation.Hierarchy.Rank.Code
import ProofSTT.Foundation.Hierarchy.Promotion

/-!
For a language with ranks through n, a single environment and a single
membership query fit in D(n+1). The level tag is important because the
same de Bruijn slot can be queried at different ranks in raw syntax.
-/
namespace ProofSTT.Foundation.Hierarchy.Rank
open Ty

abbrev Env (n : Nat) := Domain (n+1)
abbrev Table (n : Nat) := SetAt (n+1)

variable {n i j : Nat}

def promote (h : i ≤ n) := Promotion.ofLE h
def spread (h : i ≤ n) (X : SetAt i) : SetAt n :=
  fun z => ∃ x, X x ∧ z = (promote h).point x

theorem at_point (h : i ≤ n) (X : SetAt i) (x : Domain i) :
    spread h X ((promote h).point x) ↔ X x := by
  constructor
  · rintro ⟨y,m,e⟩
    rwa [(promote h).inj e]
  · exact fun m => ⟨x,m,rfl⟩

def mark (n : Nat) (v : Val) : Env n := (promote (Nat.zero_le (n+1))).point v
def tag (n i : Nat) := mark n (T.encode i)

theorem mark_inj {x y : Val} (h : mark n x = mark n y) : x = y :=
  (promote (Nat.zero_le (n+1))).inj h

theorem tag_inj (h : tag n i = tag n j) : i = j := by
  simpa using congrArg Truth.index (mark_inj h)

def init (n : Nat) : Env n := box (i := n) empty
def cons (h : i ≤ n) (X : SetAt i) (e : Env n) : Env n :=
  node (n+1) (node (n+1) (tag n i) (box (spread h X))) e

open Classical in
noncomputable
def lookup (e : Env n) : Assignment
  | 0 => match e with
    | .pair (.pair a b) _ => fun j =>
      if h : j ≤ n then
        if a = tag n j then fun x => decode b ((promote h).point x) else empty
      else empty
    | _ => fun _ => empty
  | l+1 => match e with
    | .pair _ es => lookup es l
    | .box _ => fun _ => empty

theorem lookup_init : lookup (init n) = zero := by funext l; cases l <;> rfl

theorem lookup_cons (h : i ≤ n) (X : SetAt i) (e : Env n) :
    lookup (cons h X e) = add X (lookup e) := by
  funext l
  cases l with
  | succ => rfl
  | zero =>
    funext j
    by_cases q : i = j
    · subst j
      simp only [cons,node,lookup,dite_eq_left h,ite_true,decode_box,add_here]
      funext x; exact propext (at_point h X x)
    · have ne : tag n i ≠ tag n j := fun t => q (tag_inj t)
      simp [cons,node,lookup,ne,add,push,slot,q]

inductive Stack (n : Nat) : Env n → Prop where
  | init : Stack n (Rank.init n)
  | cons {j e} (h : j ≤ n) (X : SetAt j) (tail : Stack n e) : Stack n (Rank.cons h X e)

def key (h : i ≤ n) (e : Env n) (c : Val) (x : Domain i) : Env n :=
  node (n+1) (tag n i) (node (n+1) e
    (node (n+1) (mark n c) ((promote (Nat.le_succ_of_le h)).point x)))

theorem key_rank {h : i ≤ n} {l : j ≤ n} {e d : Env n} {c t : Val} {x : Domain i} {y : Domain j}
    (m : key h e c x = key l d t y) : i = j :=
  tag_inj ((node_inj ..).mp m).1

theorem key_eq {h : i ≤ n} {e d : Env n} {c t : Val} {x y : Domain i}
    (m : key h e c x = key h d t y) : e = d ∧ c = t ∧ x = y := by
  rw [key,key,node_inj (n+1),node_inj (n+1),node_inj (n+1)] at m
  exact ⟨m.2.1,mark_inj m.2.2.1,(promote (Nat.le_succ_of_le h)).inj m.2.2.2⟩

def get (h : i ≤ n) (R : Table n) (e : Env n) (c : Val) : SetAt i :=
  fun x => R (key h e c x)

noncomputable def semantic (n : Nat) : Table n := fun z =>
  ∃ (i : Nat) (h : i ≤ n) (e : Env n) (c : Val) (x : Domain i),
    z = key h e c x ∧ Term.eval (lookup e) i (parse c) x

theorem semantic_get (h : i ≤ n) (e : Env n) (c : Val) :
    get h (semantic n) e c = Term.eval (lookup e) i (parse c) := by
  funext x; apply propext
  constructor
  · rintro ⟨j,l,d,t,y,m,b⟩
    cases key_rank m
    obtain ⟨rfl,rfl,rfl⟩ := key_eq m
    exact b
  · exact fun b => ⟨i,h,e,c,x,rfl,b⟩

end ProofSTT.Foundation.Hierarchy.Rank
