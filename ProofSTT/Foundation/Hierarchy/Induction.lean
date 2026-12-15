import ProofSTT.Foundation.Hierarchy.Cantor
import ProofSTT.Foundation.Hierarchy.Recursion

/-! Generating proofs about recursive types at higher levels.
All streams are checked against the expanded quantified expressions. -/
namespace ProofSTT.Foundation.Hierarchy
open Term

namespace Derive

private def vary (n k : Nat) : Term → Script
  | .var j => if n = j then hyp k else refl
  | .neg t => .order .neg :: vary n k t
  | .arr a b => .order .arr :: (vary n k a ++ vary n k b)
  | .join a b => .order .casesOf :: .order .inl :: (vary n k a ++ .order .inr :: vary n k b)
  | .meet a b => both (.order .left :: vary n k a) (.order .right :: vary n k b)
  | .prod a b => .order .prod :: (vary n k a ++ vary n k b)
  | .all _ b => .bind .allR :: .bind (.allL (.var 0)) :: vary (n+1) k b
  | .iUnion _ a b => .bind .unionMono :: (vary n k a ++ vary (n+1) (k+2) b)
  | _ => refl

def mono (i : Nat) (t x y : Term) (h : Script) :=
  cut i x y h (vary 0 0 t)

def least (i : Nat) (t inv : Term) (h : Script) : Script :=
  let step := t.inst inv
  let s := select (inc i step inv) top
  let no := trans (diff top s) (both [.order .top] refl)
    (.order .contra :: selectR (reflect i step inv h))
  [.bind (.allL inv),.order .casesOf] ++ trans .bot no [.order .bot] ++ refl

def fold (i : Nat) (t : Term) : Script :=
  let x := Term.var 0
  let small := least i t.under x (hyp 0)
  let yes := Rule.order .inr ::
    trans t (mono i t.under (mu i t).up x small) (hyp 0)
  let d := diff t.up.up x.up.up
  let q := squash i d
  let z := witness (.var 1) (hyp 2) (hyp 3) refl
  let no := [.order .inl,.order .disjoint,.bind .unionL] ++
    explode 0 truth literal (contradiction q z (projR truth (.neg q) (selected (notP q))))
  .bind .allR :: split i t x yes no

def unroll (i : Nat) (t : Term) :=
  let step := t.inst (mu i t)
  least i t step (mono i t step (mu i t) (fold i t))

def induction (i : Nat) (t inv : Term) (step : Script) :=
  let bound := Term.meet (mu i t) inv
  let u := mono i t bound (mu i t) [.order .left,.order .refl]
  let closed := trans (t.inst (mu i t)) u (fold i t)
  projR (mu i t) inv (least i t bound (both closed step))

end Derive

namespace Recursive
open Derive

/-- Lists with boxed sets in each head position. A list is itself a
higher value, and the empty-list tag is the box containing the empty set. -/
def listsBody (i : Nat) := Term.join (.box .bot) (.prod (universeOf i) (.var 0))
def lists (i : Nat) := mu (i+1) (listsBody i)
def unfolding (i : Nat) : Certificate :=
  let t := listsBody i
  ⟨i+1,lists i,t.inst (lists i),unroll (i+1) t⟩

def introduction (i : Nat) : Certificate :=
  let t := listsBody i
  ⟨i+1,t.inst (lists i),lists i,fold (i+1) t⟩

/-- The induction hypothesis supplies the tail invariant. -/
def widen (i : Nat) : Certificate :=
  let t := listsBody i
  let u := Term.join (.box .bot) (.prod top (.var 0))
  let inv := mu (i+1) u
  let step := trans (u.inst inv) [.order .casesOf,.order .inl,.order .refl,
    .order .inr,.order .prod,.order .top,.order .right,.order .refl] (fold (i+1) u)
  ⟨i+1,lists i,inv,Derive.induction (i+1) t inv step⟩

end Recursive
end ProofSTT.Foundation.Hierarchy

namespace ProofSTT.Foundation.Hierarchy.Recursive
open Term Ty

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem fold_checked : (introduction 0).check := by decide +kernel
theorem unroll_checked : (unfolding 0).check := by decide +kernel
theorem widen_checked : (widen 0).check := by decide +kernel

def encode {i} : List (SetAt i) → Domain (i+1)
  | [] => Hierarchy.box (i := i) empty
  | X::xs => node (i+1) (Hierarchy.box X) (encode xs)

theorem layer (ρ : Assignment) (i : Nat) (A : SetAt (i+1)) (v : Domain (i+1)) :
    eval (add A ρ) (i+1) (listsBody i) v ↔ v = encode (i := i) [] ∨
      ∃ (X : SetAt i) (t : Domain (i+1)), v = node (i+1) (Hierarchy.box X) t ∧ A t := by
  rw [listsBody,eval_join,eval_box,eval_bot,eval_prod,eval_var,add_here]
  apply or_congr_right
  constructor
  · rintro ⟨x,y,h,u,k⟩
    obtain ⟨X,rfl⟩ := (eval_universe ..).mp u
    exact ⟨X,y,h,k⟩
  · rintro ⟨X,y,h,k⟩
    exact ⟨_,y,h,(eval_universe ..).mpr ⟨X,rfl⟩,k⟩

theorem exact_lists (ρ : Assignment) (i : Nat) (v : Domain (i+1)) :
    eval ρ (i+1) (lists i) v ↔ ∃ xs : List (SetAt i), v = encode xs := by
  rw [lists,eval_mu]
  constructor
  · intro h
    apply h
    intro w k
    rcases (layer ..).mp k with e|⟨X,_,rfl,xs,rfl⟩
    · exact ⟨[],e⟩
    · exact ⟨X::xs,rfl⟩
  · rintro ⟨xs,rfl⟩ A k
    induction xs with
    | nil => exact k _ ((layer ..).mpr (.inl rfl))
    | cons X xs ih => exact k _ ((layer ..).mpr (.inr ⟨X,_,rfl,ih⟩))

end ProofSTT.Foundation.Hierarchy.Recursive
