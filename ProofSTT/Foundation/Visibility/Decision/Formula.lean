import ProofSTT.Foundation.Visibility.Decision.Table

/-! The table specification is a finite expression of the base grammar.
It uses only products, Booleans, constants and the two quantifiers. -/
namespace ProofSTT.Foundation.Boundary.Visibility.Decision
open Ty Execution T
open Hierarchy.Truth (code parse unary binary index)

variable {a b t : T} {A B M : VTy} {ρ σ : Model} {v x y z f e : Val} {n k : Nat}
variable {mode side : Bool}

def tag (n : Nat) (x : T) := T.prod (.lit (encode n)) x
def bin (n : Nat) (x y : T) := tag n (.prod x y)
def entry (s : Bool) (e c : T) (n : Nat) :=
  inc (.prod (.lit (flag s)) (.prod e c)) (.var n)
def oneArg (p : T) := every top p
def twoArgs (p : T) := every top (oneArg p)
def threeArgs (p : T) := every top (twoArgs p)
def set (b : Bool) := inc (.lit (flag b)) .nil

def equations (mode s : Bool) : T :=
  let x := T.var 0
  let y := T.var 1
  let z := T.var 2
  let ext := fun l r => entry s (.prod (.prod (.lit (flag l)) (.lit (flag r))) y) x 2
  [oneArg (notP (entry s x (tag 0 .nil) 1)),
   twoArgs (iffP (entry s y (tag 1 x) 2) (inc x (.lit (point mode s)))),
   oneArg (notP (entry s .nil (tag 2 x) 1)),
   threeArgs (iffP (entry s (.prod (.prod y x) z) (tag 2 .nil) 3)
     (inc (if s then x else y) .nil)),
   threeArgs (iffP (entry s (.prod y z) (tag 2 (.prod .nil x)) 3) (entry s z (tag 2 x) 3)),
   twoArgs (iffP (entry s y (tag 3 x) 2) (notP (entry s y x 2))),
   twoArgs (iffP (entry s y (tag 4 x) 2)
     (andP (andP (andP (ext false false) (ext false true)) (ext true false)) (ext true true))),
   threeArgs (iffP (entry s z (bin 5 y x) 3) (orP (entry s z y 3) (entry s z x 3))),
   threeArgs (iffP (entry s z (bin 6 y x) 3) (andP (entry s z y 3) (entry s z x 3))),
   threeArgs (notP (entry s z (bin 7 y x) 3)),
   threeArgs (iffP (entry s z (bin 8 y x) 3)
     (andP (set s) (imp (set mode) (imp (entry false z y 3) (entry false z x 3)))))].foldr andP truth

theorem product (ρ : Model) (a b) :
    eval ordinary ρ (.prod a b) = pair (eval ordinary ρ a) (eval ordinary ρ b) := rfl

theorem set_iff (ρ : Model) (s) : holds ordinary ρ (set s) ↔ s = true := by
  rw [set,holds_inc,eval_lit,nil,eval_lit,one_sub]
  cases s <;> simp [flag,Ty.one]

theorem selected (ρ : Model) (x y : Val) (s : Bool) :
    eval ordinary (push (one x) (push (one y) ρ)) (if s then .var 0 else .var 1) =
    one (if s then x else y) := by cases s <;> rfl

set_option maxHeartbeats 1000000 in
theorem laws_iff (ρ : Model) (M mode s) :
    holds ordinary (push M ρ) (equations mode s) ↔ Laws mode s M := by
  simp only [equations,List.foldr,holds_and,holds_truth,and_true,oneArg,twoArgs,threeArgs,
    holds_every,eval_top,any,true_implies,holds_not,holds_iff,holds_or,holds_imp,set_iff,
    entry,bin,tag,holds_inc,selected,eval_var,push,product,nil,eval_lit,pair_one,one_sub]
  exact ⟨by rintro ⟨a,b,c,d,e,f,g,h,i,j,k⟩; exact ⟨a,b,c,d,e,f,g,h,i,j,k⟩,
    fun k => ⟨k.bot,k.lit,k.start,k.first,k.later,k.neg,k.all,k.join,k.meet,k.prod,k.arr⟩⟩

/-- All codes that pass evaluation at the selected closure, with
every free variable initially empty. -/
def accepts (mode : Bool) : T :=
  collect (existsType (andP (andP (equations mode false) (equations mode true))
    (entry true .nil (.var 1) 0)))

theorem accepts_scoped (mode) : (accepts mode).scopedAt 0 := by cases mode <;> decide

theorem accepts_iff (mode) (ρ : Model) (p : plain t) :
    (accepts mode).den ρ (code t) ↔ t.den blank (point mode true) := by
  have prop : (existsType (andP (andP (equations mode false) (equations mode true))
      (entry true .nil (.var 1) 0))).Proposition := by
    intro op σ v u
    obtain ⟨X,h⟩ := (eval_ex ..).mp u
    exact (inc_prop _ _) op (push X σ) v h.2
  rw [accepts,den,collect_iff _ _ _ prop,holds_existsType]
  simp only [holds_and,laws_iff,entry,holds_inc,product,nil,eval_lit,eval_var,push,pair_one,one_sub]
  rw [← evaluate mode p]
  constructor
  · rintro ⟨M,⟨l,r⟩,k⟩
    have h : ∀ s, Laws mode s M := by rintro (_|_); exact l; exact r
    exact (read h .nil p true).mp k
  exact fun k => ⟨table mode,⟨solution ..,solution ..⟩,(read (solution mode) .nil p true).mpr k⟩

end ProofSTT.Foundation.Boundary.Visibility.Decision
