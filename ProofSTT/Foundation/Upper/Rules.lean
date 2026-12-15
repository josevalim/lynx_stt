import ProofSTT.Foundation.Upper.Failure
import ProofSTT.Algebra.Upper.Rules

/-!
The two quantified sets code successful and failing derivations.
Set 0 is the candidate failure relation. Set 1 supplies the successful
subcomputations needed to reach the second argument or a chosen branch.
-/
namespace ProofSTT.Foundation.Upper
open Algebra.Upper Algebra.Arithmetic

def missing (σ i : N) : F := .mem (key 0 (tuple σ i)) 0
def err (σ e : N) : F := .mem (key 1 (tuple σ e)) 0
def failure (f x : N) : F := .mem (key 2 (tuple f x)) 0
def doneEval (σ e x : N) : F := .mem (key 1 (tuple σ (tuple e x))) 1
def doneCall (f a x : N) : F := .mem (key 2 (tuple f (tuple a x))) 1
def condE (t a b : N) : N := key 6 (tuple t (tuple a b))

def syntaxFault : F :=
  let a := nv 0
  let b := nv 1
  let c := nv 2
  let d := nv 3
  let e := nv 4
  let f := nv 5
  both [
    -- lookup beyond the end of the environment
    .allNum (missing (key 0 .zero) a),
    qEnv (qVal (.allNum (.imp (missing c a) (missing (extendEnv b c) (.succ a))))),
    qEnv (.allNum (.imp (missing b a) (err b (key 0 a)))),
    -- strict pairs and application
    qEnv (qExpr (qExpr (.imp (err c b) (err c (key 3 (tuple b a)))))),
    qEnv (qExpr (qExpr (qVal (.imp (doneEval d c a) (.imp (err d b) (err d (key 3 (tuple c b)))))))),
    qEnv (qExpr (qExpr (.imp (err c b) (err c (key 5 (tuple b a)))))),
    qEnv (qExpr (qExpr (qVal (.imp (doneEval d c a) (.imp (err d b) (err d (key 5 (tuple c b)))))))),
    qEnv (qExpr (qExpr (qVal (qVal (.imp (doneEval e d b) (.imp (doneEval e c a)
      (.imp (failure b a) (err e (key 5 (tuple d c)))))))))),
    -- conditional and recursor construction
    qEnv (qExpr (qExpr (qExpr (.imp (err d c) (err d (condE c b a)))))),
    qEnv (qExpr (qExpr (qExpr (.imp (doneEval d c nilV) (.imp (err d b) (err d (condE c b a))))))),
    qEnv (qExpr (qExpr (qExpr (qVal (.imp (neg (.eq a nilV)) (.imp (doneEval e d a)
      (.imp (err e b) (err e (condE d c b))))))))),
    qEnv (qExpr (qExpr (.imp (err c b) (err c (key 7 (tuple b a)))))),
    -- failure in a closure, the recursive call, or the step
    qEnv (qExpr (qVal (.imp (err (extendEnv a c) b) (failure (key 3 (tuple b c)) a)))),
    qEnv (qVal (qExpr (qVal (qVal (.imp (failure (recV d c e) a)
      (failure (recV d c e) (pairV b a))))))),
    qEnv (qVal (qExpr (qVal (qVal (qVal (.imp (doneCall (recV e d f) b a)
      (.imp (err (extendEnv a (extendEnv c (extendEnv b f))) d)
        (failure (recV e d f) (pairV c b))))))))),
    -- the three shapes of non-callable value
    qString (qVal (failure (key 0 b) a)),
    qVal (failure nilV a),
    qVal (qVal (qVal (failure (pairV c b) a))),
    -- the three invalid list arguments
    qEnv (qVal (qExpr (qString (failure (recV c b d) (key 0 a))))),
    qEnv (qVal (qExpr (qExpr (qEnv (failure (recV d c e) (key 3 (tuple b a))))))),
    qEnv (qVal (qExpr (qVal (qExpr (qEnv (failure (recV e d f) (recV c b a)))))))]

private theorem val_nil (v : Val) : value v = pack 1 0 ↔ v = .nil := value_eq v .nil

theorem syntaxFault_iff (ν : Numbers) (σ : Sets) :
    syntaxFault.holds ν σ ↔ FaultLaws (σ 1) (σ 0) := by
  simp only [syntaxFault,both,List.foldr,conj_iff,qEnv_iff,qVal_iff,qExpr_iff,qString_iff,
    missing,err,failure,doneEval,doneCall,condE,extendEnv,nilV,pairV,recV,neg,Formula.holds,
    key_val,tuple_val,nv,Num.value,Algebra.push,val_nil,imp_self,and_true]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u⟩
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u⟩

def fails (f x : N) : F :=
  .allSet (.imp syntaxEval (.allSet (.imp syntaxFault (failure f x))))

theorem fails_iff (ν : Numbers) (σ : Sets) {f x : N} {g v : Val}
    (h : f.value ν = value g) (k : x.value ν = value v) :
    (fails f x).holds ν σ ↔ Execution.Fails (.call g v) := by
  simp only [fails,Formula.holds,syntaxEval_iff,syntaxFault_iff,failure,key_val,tuple_val,
    h,k,Algebra.push]
  exact ⟨fun p => (fail_iff ..).mp (p _ executions_closed _ faults_closed),
    fun r _ ok _ l => l.contains ok r⟩

end ProofSTT.Foundation.Upper
