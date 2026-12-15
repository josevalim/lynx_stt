import ProofSTT.Algebra.Math.LambdaGraph
import ProofSTT.Algebra.Math.Language

/-! A closed type inclusion expressing progress and preservation for
call-by-value reduction. There are no built-in predicates for typing or
reduction. Each is the least solution of a finite collection of clauses. -/
namespace ProofSTT.Algebra.Math.Lambda
open Arithmetic Upper

def simpleF (t : N) : F := .mem (key 0 t) 0
def lookupF (g i a : N) : F := .mem (key 1 (tuple g (tuple i a))) 0
def typedF (g e a : N) : F := .mem (key 2 (tuple g (tuple e a))) 0
def finalF (e : N) : F := .mem (key 3 e) 0
def replaceF (i x b c : N) : F := .mem (key 4 (tuple i (tuple x (tuple b c)))) 0
def stepF (e f : N) : F := .mem (key 5 (tuple e f)) 0

def varN (i : N) := key 0 i
def nilN := key 2 .zero
def consN (a b : N) := key 3 (tuple a b)
def lamN (a : N) := key 4 a
def appN (a b : N) := key 5 (tuple a b)

def clauses : F :=
  let a := nv 0
  let b := nv 1
  let c := nv 2
  let d := nv 3
  let e := nv 4
  let f := nv 5
  both [
    -- simple types and variable lookup
    simpleF nilN,
    qExpr (qExpr (.imp (simpleF b) (.imp (simpleF a) (simpleF (appN b a))))),
    qExpr (qExpr (lookupF (consN b a) .zero b)),
    qExpr (.allNum (qExpr (qExpr (.imp (lookupF d c b) (lookupF (consN a d) (.succ c) b))))),
    -- typing
    qExpr (.allNum (qExpr (.imp (lookupF c b a) (typedF c (varN b) a)))),
    qExpr (typedF a nilN nilN),
    qExpr (qExpr (qExpr (qExpr (.imp (simpleF c) (.imp (typedF (consN c d) b a)
      (typedF d (lamN b) (appN c a))))))),
    qExpr (qExpr (qExpr (qExpr (qExpr (.imp (typedF e d (appN c b)) (.imp (typedF e a c)
      (typedF e (appN d a) b))))))),
    -- values and closed substitution
    finalF nilN,
    qExpr (finalF (lamN a)),
    .allNum (qExpr (replaceF b a (varN b) a)),
    .allNum (qExpr (.allNum (.imp (lt a c) (replaceF c b (varN a) (varN a))))),
    .allNum (qExpr (.allNum (.imp (lt c (.succ a)) (replaceF c b (varN (.succ a)) (varN a))))),
    .allNum (qExpr (replaceF b a nilN nilN)),
    .allNum (qExpr (qExpr (qExpr (.imp (replaceF (.succ d) c b a)
      (replaceF d c (lamN b) (lamN a)))))),
    .allNum (qExpr (qExpr (qExpr (qExpr (qExpr (.imp (replaceF f e d c)
      (.imp (replaceF f e b a) (replaceF f e (appN d b) (appN c a))))))))),
    -- one-step reduction
    qExpr (qExpr (qExpr (.imp (finalF c) (.imp (replaceF .zero c b a)
      (stepF (appN (lamN b) c) a))))),
    qExpr (qExpr (qExpr (.imp (stepF c b) (stepF (appN c a) (appN b a))))),
    qExpr (qExpr (qExpr (.imp (finalF c) (.imp (stepF b a)
      (stepF (appN c b) (appN c a))))))]

theorem clauses_iff (ν : Numbers) (σ : Sets) :
    clauses.holds ν σ ↔ Rules (σ 0) := by
  simp only [clauses,both,List.foldr,conj_iff,qExpr_iff,Formula.holds,lt_iff,simpleF,
    lookupF,typedF,finalF,replaceF,stepF,varN,nilN,consN,lamN,appN,key_val,tuple_val,
    nv,Num.value,push,imp_self,and_true]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s⟩
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s⟩

def least (p : F) : F := .allSet (.imp clauses p)

theorem type_iff {a b c : N} (ν : Numbers) (σ : Sets) {g e t}
    (i : a.value ν = expr g) (j : b.value ν = expr e) (k : c.value ν = expr t) :
    (least (typedF a b c)).holds ν σ ↔ Typed g e t := by
  simp only [least,Formula.holds,clauses_iff,typedF,key_val,tuple_val,push,i,j,k]
  exact ⟨fun m => (typed_iff ..).mp (m _ outcomes_closed), fun h _ r => r.typed h⟩

theorem done_iff {a : N} (ν : Numbers) (σ : Sets) {e} (i : a.value ν = expr e) :
    (least (finalF a)).holds ν σ ↔ Final e := by
  simp only [least,Formula.holds,clauses_iff,finalF,key_val,push,i]
  exact ⟨fun m => (final_iff ..).mp (m _ outcomes_closed), fun h _ r => r.final h⟩

theorem reduces_iff {a b : N} (ν : Numbers) (σ : Sets) {e f}
    (i : a.value ν = expr e) (j : b.value ν = expr f) :
    (least (stepF a b)).holds ν σ ↔ Step e f := by
  simp only [least,Formula.holds,clauses_iff,stepF,key_val,tuple_val,push,i,j]
  exact ⟨fun m => (step_iff ..).mp (m _ outcomes_closed), fun h _ r => r.step h⟩

def exE (p : F) := neg (qExpr (neg p))
theorem exE_iff (ν : Numbers) (σ : Sets) (p : F) :
    (exE p).holds ν σ ↔ ∃ e, p.holds (push (expr e) ν) σ := by
  simp [exE,neg,Formula.holds,qExpr_iff]

def statement : F :=
  let reduces := least (stepF (nv 2) (nv 0))
  qExpr (qExpr (.imp (least (typedF nilN (nv 1) (nv 0)))
    (conj (disj (least (finalF (nv 1))) (exE reduces))
      (qExpr (.imp reduces (least (typedF nilN (nv 0) (nv 1))))))))

theorem meaning (ν : Numbers) (σ : Sets) :
    statement.holds ν σ ↔ ∀ e t, Typed .nil e t →
      (Final e ∨ ∃ f, Step e f) ∧ ∀ f, Step e f → Typed .nil f t := by
  rw [statement,qExpr_iff]
  apply forall_congr'
  intro e
  rw [qExpr_iff]
  apply forall_congr'
  intro t
  let ν' := push (expr t) (push (expr e) ν)
  have tr (f) : (least (stepF (nv 2) (nv 0))).holds (push (expr f) ν') σ ↔ Step e f :=
    reduces_iff _ _ rfl rfl
  have ty (f) : (least (typedF nilN (nv 0) (nv 1))).holds (push (expr f) ν') σ ↔
      Typed .nil f t := type_iff _ _ (by rw [nilN,key_val]; rfl) rfl rfl
  rw [Formula.holds,type_iff (g := .nil) (e := e) (t := t) _ _ (by rw [nilN,key_val]; rfl) rfl rfl,conj_iff,
    disj_iff,done_iff (e := e) _ _ rfl,exE_iff,qExpr_iff]
  dsimp only [ν'] at tr ty
  simp only [Formula.holds,tr,ty]

theorem safety : Theorem statement := by
  rw [theorem_iff,TrueInNat,meaning]
  exact fun _ _ h => ⟨progress h, fun _ => preservation h⟩

end ProofSTT.Algebra.Math.Lambda
