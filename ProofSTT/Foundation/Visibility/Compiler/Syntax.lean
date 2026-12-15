import ProofSTT.Foundation.Visibility.Compiler.Member

/-! Closed clauses for de Bruijn operations. The free variable in
each conjunction denotes the candidate table. -/
namespace ProofSTT.Foundation.Boundary.Visibility.Compiler
open Ty T
open Point (idFn member singleton swap)
open Decision (blank Permitted Selected)
open Hierarchy.Truth (code parse unary binary index)

variable {a b t : T} {A B M : VTy} {ρ σ : Model} {v x y z f e : Val} {n k : Nat}
open Decision (bin tag product)

def bindN : Nat → T → T
  | 0, p => p
  | n+1, p => every top (bindN n p)

def i (d : Nat) (c x y : T) := inc (.prod .nil (.prod c (.prod x y))) (.var d)
def r (d : Nat) (c x y : T) := inc (.prod (.atom "") (.prod c (.prod x y))) (.var d)
def m (d : Nat) (x y : T) := inc (.prod (.prod .nil .nil) (.prod x y)) (.var d)
def s (x : T) := T.prod .nil x

def indexRules : T :=
  let x := T.var 0
  let y := T.var 1
  let z := T.var 2
  [i 0 .nil .nil (s .nil),
   bindN 2 (imp (i 2 .nil y x) (i 2 .nil x (s x))),
   i 0 (.lit flip) .nil (s .nil),
   i 0 (.lit flip) (s .nil) .nil,
   bindN 2 (imp (i 2 .nil y x) (i 2 (.lit flip) (s x) (s x))),
   bindN 1 (i 1 (s x) .nil .nil),
   bindN 3 (imp (i 3 z y x) (i 3 (s z) (s y) (s x)))].foldr andP truth

theorem indices_iff (ρ : Model) (M) : holds ordinary (push M ρ) indexRules ↔ Indices M := by
  simp only [indexRules,List.foldr,holds_and,holds_truth,and_true,bindN,holds_every,
    eval_top,any,true_implies,holds_imp,i,s,holds_inc,eval_var,push,product,nil,eval_lit,
    pair_one,one_sub]
  exact ⟨by rintro ⟨a,b,c,d,e,f,g⟩; exact ⟨a,b,c,d,e,f,g⟩,
    fun k => ⟨k.start,k.step,k.first,k.second,k.later,k.zero,k.next⟩⟩

def unaryCase (k : Nat) (u : T) :=
  let x := T.var 1
  let y := T.var 0
  bindN 3 (imp (r 3 u x y) (r 3 (.var 2) (tag k x) (tag k y)))

def binaryCase (k : Nat) (q : T) :=
  let c := T.var 4
  let x := T.var 3
  let y := T.var 2
  let u := T.var 1
  let v := T.var 0
  bindN 5 (imp (r 5 c x u) (imp (r 5 q y v) (r 5 c (bin k x y) (bin k u v))))

def renameRules : T :=
  let x := T.var 0
  let y := T.var 1
  let z := T.var 2
  let u := T.var 4
  [bindN 1 (r 1 x (.lit (code .bot)) (.lit (code .bot))),
   bindN 2 (r 2 y (tag 1 x) (tag 1 x)),
   bindN 3 (imp (i 3 z y x) (r 3 z (tag 2 y) (tag 2 x))),
   unaryCase 3 z,unaryCase 4 (s z),binaryCase 5 u,binaryCase 6 u,
   binaryCase 7 u,binaryCase 8 u,binaryCase 9 (s u)].foldr andP truth

theorem rename_iff (ρ : Model) (M) : holds ordinary (push M ρ) renameRules ↔ Rename M := by
  simp only [renameRules,unaryCase,binaryCase,List.foldr,holds_and,holds_truth,and_true,bindN,holds_every,
    eval_top,any,true_implies,holds_imp,i,r,s,bin,tag,holds_inc,eval_var,push,
    product,nil,atom,eval_lit,pair_one,one_sub]
  exact ⟨by rintro ⟨a,b,c,d,e,f,g,h,i,j⟩; exact ⟨a,b,c,d,e,f,g,h,i,j⟩,
    fun k => ⟨k.bot,k.lit,k.var,k.neg,k.all,k.join,k.meet,k.prod,k.arr,k.iUnion⟩⟩

end ProofSTT.Foundation.Boundary.Visibility.Compiler
