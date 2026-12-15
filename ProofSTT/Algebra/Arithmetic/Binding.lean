import ProofSTT.Algebra.PatternLaws

/-!
Two independent namespaces for arithmetic variables. The compilation
equations below are syntactic. In particular they hold for open formulas,
without using the semantics to justify steps during proof compilation.
-/
namespace ProofSTT.Algebra.Arithmetic
open T

namespace Num

def rename (r : Nat → Nat) : Num → Num
  | .var i => .var (r i)
  | .zero => .zero
  | .succ x => .succ (x.rename r)
  | .add x y => .add (x.rename r) (y.rename r)
  | .mul x y => .mul (x.rename r) (y.rename r)

def bind (f : Nat → Num) : Num → Num
  | .var i => f i
  | .zero => .zero
  | .succ x => .succ (x.bind f)
  | .add x y => .add (x.bind f) (y.bind f)
  | .mul x y => .mul (x.bind f) (y.bind f)

def raise (f : Nat → Num) := push (.var 0) (fun i => (f i).rename Nat.succ)

theorem compile_rename (x : Num) (e : Subst) (r : Nat → Nat) :
    (x.rename r).compile e = x.compile (e ∘ r) := by
  induction x <;> simp [rename,compile, *]

theorem compile_bind (x : Num) (e : Subst) (f : Nat → Num) :
    (x.bind f).compile e = x.compile (fun i => (f i).compile e) := by
  induction x <;> simp [bind,compile, *]

theorem bind_compile (x : Num) (e s : Subst) :
    (x.compile e).bind s = x.compile (fun i => (e i).bind s) := by
  induction x <;> simp only [compile,T.succ,bind_fiber,T.bind,closed_bind add_closed,
    closed_bind mul_closed, *]

theorem rename_compile (x : Num) (e : Subst) (r : Nat → Nat) :
    (x.compile e).rename r = x.compile (fun i => (e i).rename r) := by
  have a : Program.add.compile.rename r = Program.add.compile := rename_fixed add_closed (by simp)
  have b : Program.mul.compile.rename r = Program.mul.compile := rename_fixed mul_closed (by simp)
  induction x <;> simp only [compile,T.succ,rename_fiber,T.rename, *]

theorem up_compile (x : Num) (e : Subst) : (x.compile e).up = x.compile (lift e) :=
  x.rename_compile e _

end Num

namespace Formula

def rename (r u : Nat → Nat) : Formula → Formula
  | .falsum => .falsum
  | .eq x y => .eq (x.rename r) (y.rename r)
  | .mem x i => .mem (x.rename r) (u i)
  | .imp a b => .imp (a.rename r u) (b.rename r u)
  | .allNum p => .allNum (p.rename (liftRen r) u)
  | .allSet p => .allSet (p.rename r (liftRen u))

def substitute (f : Nat → Num) : Formula → Formula
  | .falsum => .falsum
  | .eq x y => .eq (x.bind f) (y.bind f)
  | .mem x i => .mem (x.bind f) i
  | .imp a b => .imp (a.substitute f) (b.substitute f)
  | .allNum p => .allNum (p.substitute (Num.raise f))
  | .allSet p => .allSet (p.substitute f)

def upNum := rename Nat.succ id
def upSet := rename id Nat.succ
def instNum (p : Formula) (x : Num) := p.substitute (push x Num.var)
def instSet (p : Formula) (i : Nat) := p.rename id (push i id)

private theorem ext_ren (e : Subst) (r : Nat → Nat) :
    extend e ∘ liftRen r = extend (e ∘ r) := by
  funext i
  cases i <;> rfl

theorem compile_rename (p : Formula) (e s : Subst) (r u : Nat → Nat) :
    (p.rename r u).compile e s = p.compile (e ∘ r) (s ∘ u) := by
  induction p generalizing e s r u <;>
    simp only [rename,compile,Num.compile_rename,ext_ren, *] <;> rfl

theorem compile_substitute (p : Formula) (e s : Subst) (f : Nat → Num) :
    (p.substitute f).compile e s = p.compile (fun i => (f i).compile e) s := by
  induction p generalizing e s f with
  | allNum p ih =>
    rw [substitute,compile,compile,ih]
    have k : (fun i => (Num.raise f i).compile (extend e)) =
        extend (fun i => (f i).compile e) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact ((f i).compile_rename (extend e) Nat.succ).trans ((f i).up_compile e).symm
    rw [k]
  | allSet p ih =>
    rw [substitute,compile,compile,ih]
    have eq : (fun i => (f i).compile (lift e)) = lift (fun i => (f i).compile e) :=
      funext fun i => ((f i).up_compile e).symm
    rw [eq]
  | _ => simp only [substitute,compile,Num.compile_bind, *]

private theorem bind_ext (e u : Subst) :
    (fun i => (extend e i).bind (liftSub u)) = extend (fun i => (e i).bind u) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact bind_up _ _

private theorem bind_lift (e u : Subst) :
    (fun i => (lift e i).bind (liftSub u)) = lift (fun i => (e i).bind u) :=
  funext fun _ => bind_up _ _

theorem bind_compile (p : Formula) (e s t : Subst) :
    (p.compile e s).bind t = p.compile (fun i => (e i).bind t) (fun i => (s i).bind t) := by
  induction p generalizing e s t with
  | allNum p ih =>
    rw [compile,compile,bind_every,ih,bind_ext,bind_lift,closed_bind (scoped_nat 0)]
  | allSet p ih =>
    simp only [compile,T.bind,ih,bind_lift,bind_ext]
  | _ => simp only [compile,bind_eqv,bind_inc,Num.bind_compile,T.imp,T.bind, *]

private theorem ren_up (x : T) (r : Nat → Nat) :
    x.up.rename (liftRen r) = (x.rename r).up := by
  rw [up,rename_comp,rename_comp]
  rfl

private theorem ren_ext (e : Subst) (r : Nat → Nat) :
    (fun i => (extend e i).rename (liftRen r)) = extend (fun i => (e i).rename r) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact ren_up _ _

private theorem ren_lift (e : Subst) (r : Nat → Nat) :
    (fun i => (lift e i).rename (liftRen r)) = lift (fun i => (e i).rename r) :=
  funext fun _ => ren_up _ _

theorem rename_compile (p : Formula) (e s : Subst) (r : Nat → Nat) :
    (p.compile e s).rename r = p.compile (fun i => (e i).rename r) (fun i => (s i).rename r) := by
  induction p generalizing e s r with
  | allNum p ih =>
    have hn : nat.rename r = nat := rename_fixed (scoped_nat 0) (by simp)
    rw [compile,compile,rename_every,ih,ren_ext,ren_lift,hn]
  | allSet p ih => simp only [compile,T.rename,ih,ren_lift,ren_ext]
  | _ => simp only [compile,eqv,inc,T.imp,T.rename,Num.rename_compile, *]

theorem up_compile (p : Formula) (e s : Subst) :
    (p.compile e s).up = p.compile (lift e) (lift s) := p.rename_compile e s _

theorem upNum_compile (p : Formula) (e s : Subst) :
    p.upNum.compile (extend e) (lift s) = (p.compile e s).up := by
  rw [upNum,compile_rename,up_compile]
  rfl

theorem upSet_compile (p : Formula) (e s : Subst) :
    p.upSet.compile (lift e) (extend s) = (p.compile e s).up := by
  rw [upSet,compile_rename,up_compile]
  rfl

theorem instNum_compile (p : Formula) (e s : Subst) (x : Num) :
    (p.instNum x).compile e s = (p.compile (extend e) (lift s)).inst (x.compile e) := by
  rw [instNum,compile_substitute,inst,bind_compile]
  congr 1
  · funext i
    cases i with
    | zero => rfl
    | succ i => exact (inst_up _ _).symm
  · exact funext fun i => (inst_up _ _).symm

theorem instSet_compile (p : Formula) (e s : Subst) (j : Nat) :
    (p.instSet j).compile e s = (p.compile (lift e) (extend s)).inst (s j) := by
  rw [instSet,compile_rename,inst,bind_compile]
  congr 1
  · exact funext fun i => (inst_up _ _).symm
  · funext i
    cases i with
    | zero => rfl
    | succ i => exact (inst_up _ _).symm

theorem under_set (p : Formula) (e s : Subst) :
    p.upSet.compile (extend (lift e)) (lift (extend s)) =
      (p.compile (extend e) (lift s)).under := by
  rw [upSet,compile_rename,under,rename_compile,ren_ext,ren_lift]
  rfl

end Formula
end ProofSTT.Algebra.Arithmetic
