import ProofSTT.Foundation.Visibility.Compiler.Syntax

/-! The compiler itself has a graph in the algebra. A pair belongs
if every closed-under-the-clauses table contains the translation. -/
namespace ProofSTT.Foundation.Boundary.Visibility.Compiler
open Ty T
open Point (idFn member singleton swap)
open Decision (blank Permitted Selected)
open Hierarchy.Truth (code parse unary binary index)

variable {a b t : T} {A B M : VTy} {ρ σ : Model} {v x y z f e : Val} {n k : Nat}
open Decision (bin tag product)

def someCode (p : T) := tag 3 (tag 4 (tag 3 (bin 6 (.lit (code singleton)) p)))
def allCode (p : T) := tag 4 (bin 5 (.lit (code (.neg singleton))) p)
def prodCode (l w : T) :=
  someCode (bin 6 l (someCode (bin 6 w (.lit (code prodEnd)))))
def arrCode (l w : T) := bin 6 (.lit (code arrStart)) (allCode (bin 5 (tag 3 l)
  (bin 6 (.lit (code arrCheck)) (allCode (bin 5 (.lit (code (.neg Point.finished))) w)))))

def simpleCase (k : Nat) := bindN 4 (imp (m 4 (.var 3) (.var 1)) (imp (m 4 (.var 2) (.var 0))
  (m 4 (bin k (.var 3) (.var 2)) (bin k (.var 1) (.var 0)))))

def dependentCase (k : Nat) (out : T) :=
  let u := T.lit under
  bindN 7 (imp (m 7 (.var 6) (.var 4)) (imp (m 7 (.var 5) (.var 3))
    (imp (r 7 u (.var 4) (.var 2)) (imp (r 7 u (.var 3) (.var 1))
      (imp (r 7 u (.var 1) (.var 0)) (m 7 (bin k (.var 6) (.var 5)) out))))))

def unionCase :=
  bindN 6 (imp (m 6 (.var 5) (.var 3)) (imp (m 6 (.var 4) (.var 2))
    (imp (r 6 (.lit under) (.var 3) (.var 1)) (imp (r 6 (.lit flip) (.var 2) (.var 0))
      (m 6 (bin 9 (.var 5) (.var 4)) (someCode (bin 6 (.var 1) (.var 0))))))))

def memberRules : T :=
  let x := T.var 0
  let y := T.var 1
  let z := T.var 2
  let q := T.lit (code (.var 0))
  [m 0 (.lit (code .bot)) (.lit (code .bot)),
   bindN 1 (m 1 (tag 1 x) (bin 8 q (tag 1 x))),
   bindN 2 (imp (i 2 .nil y x) (m 2 (tag 2 y) (bin 8 q (tag 2 x)))),
   bindN 2 (imp (m 2 y x) (m 2 (tag 3 y) (tag 3 x))),
   bindN 3 (imp (m 3 z y) (imp (r 3 (.lit flip) y x) (m 3 (tag 4 z) (tag 4 x)))),
   simpleCase 5,simpleCase 6,dependentCase 7 (prodCode z x),
   dependentCase 8 (arrCode z x),unionCase].foldr andP truth

set_option maxHeartbeats 1400000 in
theorem members_iff (ρ : Model) (M) : holds ordinary (push M ρ) memberRules ↔ Members M := by
  simp only [memberRules,simpleCase,dependentCase,unionCase,someCode,allCode,prodCode,arrCode,
    List.foldr,holds_and,holds_truth,and_true,bindN,holds_every,
    eval_top,any,true_implies,holds_imp,i,r,m,bin,tag,holds_inc,eval_var,push,
    product,nil,atom,eval_lit,pair_one,one_sub]
  exact ⟨by rintro ⟨a,b,c,d,e,f,g,h,i,j⟩; exact ⟨a,b,c,d,e,f,g,h,i,j⟩,
    fun k => ⟨k.bot,k.lit,k.var,k.neg,k.all,k.join,k.meet,k.prod,k.arr,k.iUnion⟩⟩

def rules := andP indexRules (andP renameRules memberRules)

theorem rules_iff (ρ : Model) (M) :
    holds ordinary (push M ρ) rules ↔ Indices M ∧ Rename M ∧ Members M := by
  rw [rules,holds_and,holds_and,indices_iff,rename_iff,members_iff]

def process (x y : T) := everyType (imp rules (m 0 x.up y.up))

theorem process_iff (h : a.den ρ = one (code t)) (k : b.den ρ = one y) :
    holds ordinary ρ (process a b) ↔ y = code (member t) := by
  rw [process,holds_everyType]
  simp only [holds_imp,rules_iff,m,holds_inc,product,nil,eval_var,push,eval_lit,eval_up]
  unfold den at h k
  rw [h,k]
  simp only [pair_one,one_sub]
  constructor
  · intro l
    have z : translates intended (code t) y :=
      l intended ⟨index_solution,rename_solution,member_solution⟩
    obtain ⟨u,e,v⟩ := z
    have d := congrArg parse e
    simp at d
    exact d.symm ▸ v
  · rintro rfl M ⟨i,r,h⟩
    exact h.correct i r t

end ProofSTT.Foundation.Boundary.Visibility.Compiler
