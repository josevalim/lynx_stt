import ProofSTT.Algebra.Arithmetic.Binding
import ProofSTT.Algebra.Reuse
import ProofSTT.Algebra.Peano

/-!
Derive closure of arithmetic terms under their ordinary subtyping
interpretation. Multiplication reuses the already proved addition lemma.
No rule of the checker presupposes a set of numbers.
-/
namespace ProofSTT.Algebra.Arithmetic
open T

namespace Closure

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def op (p : Program) (x y : T) := p.compile.fiber (.prod x y)
def step (p : Program) (x : T) := every nat (inc (op p x.up (.var 0)) nat)
def goal (p : Program) := every nat (step p (.var 0))

theorem bind_op (p : Program) (h : p.compile.scopedAt 0) (x y : T) (s : Subst) :
    (op p x y).bind s = op p (x.bind s) (y.bind s) := by
  rw [op,bind_fiber,closed_bind h]
  rfl

theorem inst_step (p : Program) (h : p.compile.scopedAt 0) (x a : T) :
    (step p x).inst a = step p (x.inst a) := by
  rw [step,inst,bind_every,bind_inc,bind_op p h,bind_up]
  rfl

theorem ren_step (p : Program) (h : p.compile.scopedAt 0) (x : T) :
    (step p x).up = step p x.up := by
  have k : p.compile.rename (liftRen Nat.succ) = p.compile := rename_fixed h (by simp)
  have f : x.up.rename (liftRen Nat.succ) = x.up.up := by
    unfold up
    rw [rename_comp,rename_comp]
    rfl
  rw [step,up,rename_every]
  unfold T.up at f
  simp only [inc,op,T.rename,rename_fiber,f,k]
  rfl

theorem step_scoped (p : Program) (h : p.compile.scopedAt 0) :
    (step p (.var 0)).scopedAt 1 :=
  scoped_every (scoped_nat 1)
    (scoped_inc (scoped_fiber (weaken h 2) rfl) (scoped_nat 2))

theorem closed (p : Program) (h : p.compile.scopedAt 0) : (goal p).scopedAt 0 :=
  scoped_every (scoped_nat 0) (step_scoped p h)

variable {Γ : Context} {x y : T} {p : Program}

def spec (h : p.compile.scopedAt 0) (u : D Γ top (step p x)) (sy : D Γ top y.single)
    (hy : D Γ y nat) : D Γ (op p x y) nat := by
  have k := u.atValue sy hy
  rw [inst,bind_inc,bind_op p h] at k
  change D Γ top (inc (op p (x.up.inst y) y) nat) at k
  rw [inst_up] at k
  exact k.read

def app (h : p.compile.scopedAt 0) (u : D Γ top (goal p)) (sx : D Γ top x.single)
    (hx : D Γ x nat) (sy : D Γ top y.single) (hy : D Γ y nat) :
    D Γ (op p x y) nat := by
  have k := u.atValue sx hx
  rw [inst_step p h] at k
  exact spec h k sy hy

def zero : D Γ .nil nat := D.fold natBody rfl (D.inl (D.refl _))

def next (u : D Γ x .nil) (v : D Γ y nat) : D Γ (.prod x y) nat :=
  D.fold natBody rfl (D.inr (u.pair v))

abbrev baseCtx (Γ : Context) := (top,bounded nat)::liftCtx Γ
abbrev stepCtx (Γ : Context) (p : Program) := baseCtx (D.listCtx Γ .nil (step p (.var 0)))

def baseAdd : D [] top ((step Program.add (.var 0)).inst .nil) := by
  rw [inst_step _ add_closed]
  refine D.allR (D.introH (b := bounded nat) rfl ?_)
  have m : D (baseCtx []) top (bounded nat) := D.hyp 0
  let x := Pattern.var 0
  have eq := D.compute 5 (Peano.add .nil x) x (D.inputs1 m.projectL)
  exact (eq.forward.trans m.projectR.read).reflect

def baseMul : D Γ top ((step Program.mul (.var 0)).inst .nil) := by
  rw [inst_step _ mul_closed]
  refine D.allR (D.introH (b := bounded nat) rfl ?_)
  have m : D (baseCtx Γ) top (bounded nat) := D.hyp 0
  let x := Pattern.var 0
  have eq := D.compute 5 (Peano.mul .nil x) .nil (D.inputs1 m.projectL)
  exact (eq.forward.trans zero).reflect

def tailBound (Γ : Context) (p : Program) :
    D (stepCtx Γ p) top (single (.var 2)) :=
  D.projectL (D.hyp (a := top)
    (b := (bounded (.meet nat (step p (.var 0)).collect)).up.up) 3)

def previous (Γ : Context) (p : Program) (h : p.compile.scopedAt 0) :
    D (stepCtx Γ p) (op p (.var 2) (.var 0)) nat := by
  have ih : D (stepCtx Γ p) top ((step p (.var 0)).inst (.var 1)).up := D.hyp 1
  rw [inst_step _ h,ren_step _ h] at ih
  have x : D (stepCtx Γ p) top (bounded nat) := D.hyp 0
  exact spec h ih x.projectL x.projectR.read

def stepAdd : D (D.listCtx [] .nil (step Program.add (.var 0))) top
    ((step Program.add (.var 0)).inst (.prod (.var 0) (.var 1))) := by
  rw [inst_step _ add_closed]
  refine D.allR (D.introH (b := bounded nat) rfl ?_)
  let Δ := stepCtx [] Program.add
  have x : D Δ top (bounded nat) := D.hyp 0
  have head : D Δ top (bounded .nil).up := D.hyp 2
  let n := Pattern.var 2
  let m := Pattern.var 0
  let h := Pattern.var 1
  have e := D.compute 12 (Peano.add (.pair h n) m) (.pair h (Peano.add n m))
    (D.inputs3 x.projectL head.projectL (tailBound [] Program.add))
  exact (e.forward.trans (next head.projectR.read (previous [] _ add_closed))).reflect

def addition : D [] top (goal Program.add) :=
  D.listInduction .nil (step Program.add (.var 0)) rfl (step_scoped _ add_closed)
    rfl baseAdd stepAdd

abbrev facts : Context := [(top,goal Program.add)]

def stepMul : D (D.listCtx facts .nil (step Program.mul (.var 0))) top
    ((step Program.mul (.var 0)).inst (.prod (.var 0) (.var 1))) := by
  rw [inst_step _ mul_closed]
  refine D.allR (D.introH (b := bounded nat) rfl ?_)
  let Δ := stepCtx facts Program.mul
  have x : D Δ top (bounded nat) := D.hyp 0
  have head : D Δ top (bounded .nil).up := D.hyp 2
  let n := Pattern.var 2
  let m := Pattern.var 0
  let h := Pattern.var 1
  let r := Peano.mul n m
  have e := D.compute 12 (Peano.mul (.pair h n) m) (Peano.add m r)
    (D.inputs3 x.projectL head.projectL (tailBound facts Program.mul))
  have law : D Δ top (goal Program.add).up.up.up := D.hyp 4
  simp only [closed_up (closed _ add_closed)] at law
  have s := D.exactValue r (D.inputs3 x.projectL head.projectL (tailBound facts Program.mul))
  exact (e.forward.trans (app add_closed law x.projectL x.projectR.read s
    (previous facts _ mul_closed))).reflect

def multiplication : D [] top (goal Program.mul) :=
  D.cut addition (D.listInduction .nil (step Program.mul (.var 0)) rfl (step_scoped _ mul_closed)
    rfl baseMul stepMul)

theorem addition_checked : addition.certificate.check = true :=
  addition.checked rfl (closed _ add_closed)

theorem multiplication_checked : multiplication.certificate.check = true :=
  multiplication.checked rfl (closed _ mul_closed)

end Closure
end ProofSTT.Algebra.Arithmetic
