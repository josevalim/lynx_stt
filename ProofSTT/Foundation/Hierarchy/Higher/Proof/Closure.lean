import ProofSTT.Foundation.Hierarchy.Higher.Proof.Induction

/-!
Derive closure under addition and multiplication. The checker only sees
a fixed point for numbers, two graphs of structural programs, and the
steps witnessing all uses of induction and symbolic computation.
-/
namespace ProofSTT.Foundation.Hierarchy.Higher.Peano
open Term Derivation
open Algebra (Program)

def row (p : Program) (x : Term) :=
  every 0 numbers (inc 0 (applyPrim p x.up (.var 0)) numbers)
def closedUnder (p : Program) := every 0 numbers (row p (.var 0))

variable {p : Program} {Γ : Scope} {Δ : Context} {x y : Term}

theorem valid_op (p : Program) (l : x.valid Γ 0) (r : y.valid Γ 0) :
    (applyPrim p x y).valid Γ 0 := Calculation.valid_apply p (valid_prod l r)

theorem row_valid (p : Program) (h : x.valid Γ 0) : (row p x).valid Γ 0 :=
  valid_every (numbersValid _) (valid_inc
    (valid_op p (valid_up h 0) (valid_here ..)) (numbersValid _))

theorem row_inst (p : Program) (x a : Term) : (row p x).inst a = row p (x.inst a) := by
  change every 0 numbers (inc 0 ((applyPrim p x.up (.var 0)).bind (liftSub (push a Term.var)))
    numbers) = _
  rw [bind_prim,bind_up]; rfl

theorem row_up (p : Program) (x : Term) : (row p x).up = row p x.up := by
  change every 0 numbers (inc 0 (applyPrim p x.up (.var 0)).under numbers) = _
  have g : (applyPrim p x.up (.var 0)).under = applyPrim p x.up.up (.var 0) := by
    have e := bind_prim p x.up (.var 0) (Term.var ∘ T.liftRen Nat.succ)
    rw [← bind_rename,← bind_rename,← bind_rename,bind_id,bind_id,bind_id] at e
    have d : x.up.under = x.up.up := by simp only [under,Term.up,rename_comp]; rfl
    exact e.trans (congrArg (fun t => applyPrim p t (.var 0)) d)
  rw [g]; rfl

theorem op_inst (p : Program) (x y : Term) :
    (inc 0 (applyPrim p x.up (.var 0)) numbers).inst y =
      inc 0 (applyPrim p x y) numbers := by
  change inc 0 ((applyPrim p x.up (.var 0)).bind (push y Term.var)) numbers = _
  rw [bind_prim]
  exact congrArg (fun a => inc 0 (applyPrim p a y) numbers) (inst_up x y)

def lookup (h : Proof Γ Δ (row p x)) (s : Proof Γ Δ (single 0 y))
    (d : Derivation Γ Δ 0 y numbers) : Derivation Γ Δ 0 (applyPrim p x y) numbers :=
  ((h.specialize s d).convert rfl (op_inst p x y)).read

def use (h : Proof Γ Δ (closedUnder p)) (l : Proof Γ Δ (typed 0 x numbers))
    (r : Proof Γ Δ (typed 0 y numbers)) :
    Proof Γ Δ (typed 0 (applyPrim p x y) numbers) :=
  let v := (h.specialize l.projectL l.projectR.read).convert rfl (row_inst p (.var 0) x)
  typing (compute p l.projectL r.projectL) (lookup v r.projectL r.projectR.read)

private def begin (p : Program)
    (h : let d := extend Δ 0 numbers
         Derivation (0::Γ) d 0 (applyPrim p truth (.var 0)) numbers) :
    Proof Γ Δ ((row p (.var 0)).inst truth) :=
  (universal h.reflect).convert rfl (row_inst p (.var 0) truth).symm

private abbrev localCtx (Δ : Context) (p : Program) :=
  extend (⟨0,truth,row p (.var 0)⟩ :: stepCtx Δ (row p (.var 0))) 0 numbers

private theorem localScope (w : Scoped Γ Δ) (p : Program) :
    Scoped (0::0::Γ) (localCtx Δ p) :=
  let h := row_valid p (valid_here Γ 0)
  ((stepScope w h).cons (a := truth) rfl h).extend (numbersValid _)

private def previous (w : Scoped (0::0::Γ) (localCtx Δ p)) :
    Proof (0::0::Γ) (localCtx Δ p) (typed 0 (applyPrim p (.var 1) (.var 0)) numbers) :=
  let eq : Proof _ _ (row p (.var 0)).up := hyp w 2
  let sx : Proof _ _ (single 0 (.var 1)) := hyp w 3
  typing (compute p sx (fresh w)) (lookup (eq.convert rfl (row_up p _)) (fresh w) (bound w))

private def advance (p : Program) (w : Scoped Γ Δ)
    (h : Derivation (0::0::Γ) (localCtx Δ p) 0 (applyPrim p (successor (.var 1)) (.var 0)) numbers) :
    Proof (0::Γ) (stepCtx Δ (row p (.var 0)))
      ((row p (.var 0)).under.inst (successor (.var 0))) :=
  let v := row_valid p (valid_here Γ 0)
  let ih := hypothesis v (stepScope w v)
  let next : Proof _ _ (row p (successor (.var 0))) := universal h.reflect
  (cut ih next).convert rfl (by
    have q : (row p (.var 0)).under = row p (.var 0) := by
      unfold row
      have g : (applyPrim p (.var 1) (.var 0)).rename (T.liftRen (T.liftRen Nat.succ)) =
          applyPrim p (.var 1) (.var 0) := by
        let r := T.liftRen (T.liftRen Nat.succ)
        have e := bind_prim p (.var 1) (.var 0) (Term.var ∘ r)
        rw [← bind_rename,← bind_rename,← bind_rename,bind_id,bind_id,bind_id] at e
        exact e
      exact congrArg (fun t => every 0 numbers (inc 0 t numbers)) g
    rw [q,row_inst]; rfl)

def plusClosed (w : Scoped Γ Δ) : Proof Γ Δ (closedUnder .add) :=
  let start := w.extend (numbersValid Γ)
  let first := (zeroAdd (fresh start)).readEq.trans (bound start)
  let m := localScope w .add
  let e := succAdd (x := .var 1) (hyp m 3) (fresh m)
  let step := e.readEq.trans (succ (previous m)).projectR.read
  let s := row_valid .add (valid_here Γ 0)
  conclude s (closeBy s (begin _ first) (advance _ w step))

def timesClosed (w : Scoped Γ Δ) : Proof Γ Δ (closedUnder .mul) :=
  let start := w.extend (numbersValid Γ)
  let first := (zeroMul (fresh start)).readEq.trans (zero start).projectR.read
  let m := localScope w .mul
  let e := succMul (x := .var 1) (hyp m 3) (fresh m)
  let step := e.readEq.trans (use (plusClosed m) (variable0 m) (previous m)).projectR.read
  let s := row_valid .mul (valid_here Γ 0)
  conclude s (closeBy s (begin _ first) (advance _ w step))

end ProofSTT.Foundation.Hierarchy.Higher.Peano
