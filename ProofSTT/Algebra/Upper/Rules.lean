import ProofSTT.Algebra.Upper.Evaluation

/-! The fourteen evaluation and lookup rules as a single arithmetic formula.
Quantifiers below abbreviate restricted number quantifiers. -/
namespace ProofSTT.Algebra.Upper
open Arithmetic

def qExpr (p : F) : F := .allNum (.imp (isExpr (nv 0)) p)
def qVal (p : F) : F := .allNum (.imp (isVal (nv 0)) p)
def qEnv (p : F) : F := .allNum (.imp (isEnv (nv 0)) p)
def qString (p : F) : F := .allNum p
def someV (p : F) : F := existsN (conj (isVal (nv 0)) p)

theorem qExpr_iff (ν : Numbers) (σ : Sets) (p : F) :
    (qExpr p).holds ν σ ↔ ∀ e, p.holds (push (expr e) ν) σ := by
  simp only [qExpr,Formula.holds,isExpr_iff,nv,Num.value,push]
  exact ⟨fun h e => h _ ⟨e,rfl⟩,by rintro h _ ⟨e,rfl⟩; exact h e⟩

theorem qVal_iff (ν : Numbers) (σ : Sets) (p : F) :
    (qVal p).holds ν σ ↔ ∀ v, p.holds (push (value v) ν) σ := by
  simp only [qVal,Formula.holds,isVal_iff,nv,Num.value,push]
  exact ⟨fun h e => h _ ⟨e,rfl⟩,by rintro h _ ⟨e,rfl⟩; exact h e⟩

theorem qEnv_iff (ν : Numbers) (σ : Sets) (p : F) :
    (qEnv p).holds ν σ ↔ ∀ e, p.holds (push (env e) ν) σ := by
  simp only [qEnv,Formula.holds,isEnv_iff,nv,Num.value,push]
  exact ⟨fun h e => h _ ⟨e,rfl⟩,by rintro h _ ⟨e,rfl⟩; exact h e⟩

theorem qString_iff (ν : Numbers) (σ : Sets) (p : F) :
    (qString p).holds ν σ ↔ ∀ s, p.holds (push (string s) ν) σ := by
  constructor
  · exact fun h s => h (string s)
  · intro h n
    obtain ⟨s,rfl⟩ := string_onto n
    exact h s

theorem someV_iff (ν : Numbers) (σ : Sets) (p : F) :
    (someV p).holds ν σ ↔ ∃ v, p.holds (push (value v) ν) σ := by
  simp only [someV,existsN_iff,conj_iff,isVal_iff,nv,Num.value,push]
  exact ⟨by rintro ⟨_,⟨v,rfl⟩,h⟩; exact ⟨v,h⟩,fun ⟨v,h⟩ => ⟨_,⟨v,rfl⟩,h⟩⟩

def lookup (σ i x : N) : F := .mem (key 0 (tuple σ (tuple i x))) 0
def eval (σ e x : N) : F := .mem (key 1 (tuple σ (tuple e x))) 0
def call (f a x : N) : F := .mem (key 2 (tuple f (tuple a x))) 0
def extendEnv (x σ : N) : N := key 1 (tuple x σ)
def nilV : N := key 1 .zero
def pairV (a b : N) := key 2 (tuple a b)
def recV (z b σ : N) := key 4 (tuple z (tuple b σ))

def syntaxEval : F :=
  let a := nv 0
  let b := nv 1
  let c := nv 2
  let d := nv 3
  let e := nv 4
  let f := nv 5
  let g := nv 6
  both [
    -- here, there, variable
    qEnv (qVal (lookup (extendEnv a b) .zero a)),
    qEnv (qVal (.allNum (qVal (.imp (lookup d b a) (lookup (extendEnv c d) (.succ b) a))))),
    qEnv (.allNum (qVal (.imp (lookup c b a) (eval c (key 0 b) a)))),
    -- atom, nil, cons, lambda, application
    qEnv (qString (eval b (key 1 a) (key 0 a))),
    qEnv (eval a (key 2 .zero) nilV),
    qEnv (qExpr (qExpr (qVal (qVal (.imp (eval e d b) (.imp (eval e c a)
      (eval e (key 3 (tuple d c)) (pairV b a)))))))),
    qEnv (qExpr (eval b (key 4 a) (key 3 (tuple a b)))),
    qEnv (qExpr (qExpr (qVal (qVal (qVal (.imp (eval f e c) (.imp (eval f d b)
      (.imp (call c b a) (eval f (key 5 (tuple e d)) a))))))))),
    -- the two branches of ifNil
    qEnv (qExpr (qExpr (qExpr (qVal (.imp (eval e d nilV) (.imp (eval e c a)
      (eval e (key 6 (tuple d (tuple c b))) a))))))),
    qEnv (qExpr (qExpr (qExpr (qVal (qVal (.imp (neg (.eq b nilV)) (.imp (eval f e b)
      (.imp (eval f c a) (eval f (key 6 (tuple e (tuple d c))) a))))))))),
    -- build a recursor, call a closure, base and step
    qEnv (qExpr (qExpr (qVal (.imp (eval d c a)
      (eval d (key 7 (tuple c b)) (recV a b d)))))),
    qEnv (qExpr (qVal (qVal (.imp (eval (extendEnv b d) c a)
      (call (key 3 (tuple c d)) b a))))),
    qEnv (qVal (qExpr (call (recV b a c) nilV b))),
    qEnv (qVal (qExpr (qVal (qVal (qVal (qVal
      (.imp (call (recV f e g) c b)
        (.imp (eval (extendEnv b (extendEnv d (extendEnv c g))) e a)
          (call (recV f e g) (pairV d c) a)))))))))]

private theorem val_nil (v : Val) : value v = pack 1 0 ↔ v = .nil := value_eq v .nil

theorem syntaxEval_iff (ν : Numbers) (σ : Sets) :
    syntaxEval.holds ν σ ↔ EvalLaws (σ 0) := by
  simp only [syntaxEval,both,List.foldr,conj_iff,qEnv_iff,qVal_iff,qExpr_iff,qString_iff,
    lookup,eval,call,extendEnv,nilV,pairV,recV,neg,Formula.holds,key_val,tuple_val,nv,
    Num.value,push,val_nil,imp_self,and_true]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n⟩
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n⟩

def terminates (f a y : N) : F := .allSet (.imp syntaxEval (call f a y))

theorem terminates_iff (ν : Numbers) (σ : Sets) {f a y : N} {g x v : Val}
    (h : f.value ν = value g) (k : a.value ν = value x) (m : y.value ν = value v) :
    (terminates f a y).holds ν σ ↔ (Cmd.call g x).Runs v := by
  simp only [terminates,Formula.holds,syntaxEval_iff,call,key_val,tuple_val,h,k,m,push]
  exact ⟨fun p => (exec_call ..).mp (p _ executions_closed),fun r _ l => l.contains r⟩

end ProofSTT.Algebra.Upper
