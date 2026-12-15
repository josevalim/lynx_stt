import ProofSTT.Algebra.PatternLaws
import ProofSTT.Algebra.ListInduction

/-! Term outputs commute with simultaneous substitution in the type
algebra. This covers captured open terms, not only closed literals. -/
namespace ProofSTT.Algebra
open T

namespace T

theorem bind_as_rename (x : T) (r : Nat → Nat) :
    x.bind (fun i => T.var (r i)) = x.rename r := by
  have h (r : Nat → Nat) :
      liftSub (fun i => T.var (r i)) = fun i => T.var (liftRen r i) := by
    funext i; cases i <;> rfl
  induction x generalizing r <;> simp [bind,rename, *]

theorem bind_single (x : T) (s : Nat → T) : x.single.bind s = (x.bind s).single := by
  simp only [single,inc,bind,bind_up]
  rfl

theorem up_single (x : T) : x.single.up = x.up.single := by
  simp only [up,← bind_as_rename,bind_single]

theorem bind_applyTo (f x : T) (s : Nat → T) :
    (applyTo f x).bind s = applyTo (f.bind s) (x.bind s) := by
  simp only [applyTo,collect,someVal,top,ex,bounded,single,inc,bind,bind_up]
  rfl

theorem bind_call (f x : T) (s : Nat → T) :
    (call f x).bind s = call (f.bind s) (x.bind s) := by
  simp only [call,someVal,ex,bounded,single,inc,bind,bind_up,bind_applyTo]
  rfl

theorem bind_close (ts : List T) (e : Expr) (s : Nat → T) :
    (T.close ts e).bind s = T.close (ts.map (·.bind s)) e := by
  induction ts generalizing e <;> simp [T.close,bind_applyTo, *] <;> rfl

theorem map_up (ts : List T) :
    ts.map (fun x => x.bind (fun i => T.var i.succ)) = ts.map T.up := by
  apply congrArg (fun f => ts.map f)
  exact funext fun a => bind_as_rename a _

theorem up_close (ts : List T) (e : Expr) :
    (T.close ts e).up = T.close (ts.map T.up) e := by
  rw [up,← bind_as_rename,bind_close,map_up]; rfl

theorem scoped_single {a : T} {n} (h : a.scopedAt n) : a.single.scopedAt n := by
  simp [single,inc,scopedAt,h,scoped_up h]

theorem scoped_someVal {a b : T} {n} (h : a.scopedAt n) (k : b.scopedAt (n+1)) :
    (someVal a b).scopedAt n := by
  simp [someVal,ex,bounded,single,inc,scopedAt,k,up,rename]
  exact scoped_up h

theorem scoped_applyTo {a b : T} {n} (h : a.scopedAt n) (k : b.scopedAt n) :
    (applyTo a b).scopedAt n := by
  apply scoped_collect
  exact scoped_inc (scoped_up h) (by simp [scopedAt,scoped_up k])

theorem scoped_call {a b : T} {n} (h : a.scopedAt n) (k : b.scopedAt n) :
    (call a b).scopedAt n :=
  scoped_someVal h (scoped_someVal (scoped_up k)
    (scoped_applyTo (by simp [scopedAt]) (by simp [scopedAt])))

end T

namespace Dependent

theorem bind_typed (x a : T) (s : Nat → T) :
    (typed x a).bind s = typed (x.bind s) (a.bind s) := by
  simp only [typed,T.bind,bind_single,bind_inc]

theorem up_typed (x a : T) : (typed x a).up = typed x.up a.up := by
  simp only [up,← bind_as_rename,bind_typed]

theorem bind_fst (p : T) (s : Nat → T) : (fst p).bind s = fst (p.bind s) := by
  simp only [fst,collect,someVal,top,ex,bounded,single,inc,tuple,T.bind,bind_up]
  rfl

theorem bind_snd (p : T) (s : Nat → T) : (snd p).bind s = snd (p.bind s) := by
  simp only [snd,collect,someVal,top,ex,bounded,single,inc,tuple,T.bind,bind_up]
  rfl

theorem Term.out_bind (e : Term) (ts : List T) (s : Nat → T) :
    (e.out ts).bind s = e.out (ts.map (·.bind s)) := by
  induction e with
  | var i =>
    simp only [out,List.getElem?_map]
    cases ts[i]? <;> rfl
  | nil | atom => rfl
  | pair a b i j => simp [out,tuple,T.bind,i,j]
  | app a b i j => simp [out,bind_call,i,j]
  | fst _ i => simp [out,bind_fst,i]
  | snd _ i => simp [out,bind_snd,i]
  | lam => exact bind_close ..

theorem Term.out_up (e : Term) (ts : List T) :
    (e.out ts).up = e.out (ts.map T.up) := by
  rw [up,← bind_as_rename,Term.out_bind,map_up]; rfl

theorem Term.out_inst (e : Term) (ts : List T) (x : T) :
    (e.out (.var 0 :: ts.map T.up)).inst x = e.out (x :: ts) := by
  rw [inst,out_bind,List.map_cons,List.map_map]
  have k : (fun a : T => a.bind (push x T.var)) ∘ T.up = id :=
    funext fun a => inst_up a x
  rw [k,List.map_id]; rfl

theorem scoped_typed {x a : T} {n} (hx : x.scopedAt n) (ha : a.scopedAt n) :
    (typed x a).scopedAt n := Bool.and_eq_true_iff.mpr ⟨scoped_single hx,scoped_inc hx ha⟩

theorem Term.out_closed (e : Term) : (e.out []).scopedAt 0 := by
  induction e with
  | var i => simp [out,scopedAt]
  | atom | nil | lam => rfl
  | pair a b i j => simp [out,tuple,scopedAt,i,j]
  | app _ _ i j => exact scoped_call i j
  | fst _ i | snd _ i =>
    apply scoped_collect
    apply scoped_someVal rfl
    exact scoped_inc rfl (scoped_up (scoped_up i))

end Dependent
end ProofSTT.Algebra
