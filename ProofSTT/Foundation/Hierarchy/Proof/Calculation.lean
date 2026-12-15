import ProofSTT.Foundation.Hierarchy.Proof.Naturality

/-! From symbolic equations to ranked certificates with explicit traces. -/
namespace ProofSTT.Foundation.Hierarchy
open Term Ty
open Algebra (Program Pattern)

namespace Calculation

open Algebra.Program in
theorem program_closed (p : Program) : p.compile.scopedAt 0 := by
  have tab {a : Algebra.T} {n} (s : a.scopedAt (n+1)) :
      (tabulate a).scopedAt n := by
    have q : (Algebra.T.bounded Algebra.T.top).scopedAt (n+1) := by
      simp [Algebra.T.bounded,Algebra.T.inc,Algebra.T.single,Algebra.T.top,
        Algebra.T.up,Algebra.T.rename,Algebra.T.scopedAt]
    simp [tabulate,Algebra.T.sigma,Algebra.T.someVal,Algebra.T.ex,Algebra.T.scopedAt,q,s]
  have row {a : Algebra.T} {n} (h : a.scopedAt n) :
      (a.up.fiber x).scopedAt (n+1) :=
    Algebra.T.scoped_fiber (Algebra.T.scoped_up h) (by simp [x,Algebra.T.scopedAt])
  induction p with
  | input | nil | atom | first | second => rfl
  | pair a b l r => exact tab (Bool.and_eq_true_iff.mpr ⟨row l,row r⟩)
  | thenDo a b l r => exact tab (Algebra.T.scoped_fiber (Algebra.T.scoped_up r) (row l))
  | ifNil a b l r =>
    let u := row l
    let v := row r
    exact tab (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,u⟩,
      Bool.and_eq_true_iff.mpr ⟨rfl,v⟩⟩)
  | fold a b l r =>
    let u := row (Algebra.T.scoped_up l)
    let v := Algebra.T.scoped_fiber (b := stepArgs)
      (Algebra.T.scoped_up (Algebra.T.scoped_up (Algebra.T.scoped_up r))) rfl
    let test := Algebra.T.inc x recursiveInput
    let rowRec := Algebra.T.fiber (.var 1) (.prod x.first.second x.second)
    have q : (Algebra.T.someVal rowRec (b.compile.up.up.up.fiber stepArgs)).scopedAt 2 := by
      change ((Algebra.T.bounded rowRec).scopedAt 3 &&
        (b.compile.up.up.up.fiber stepArgs).scopedAt 3) = true
      exact Bool.and_eq_true_iff.mpr ⟨rfl,v⟩
    have d : test.scopedAt 2 := rfl
    apply Algebra.T.scoped_mu
    unfold body
    apply tab
    simp only [choose,Algebra.T.scopedAt]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨d,q⟩,
      Bool.and_eq_true_iff.mpr ⟨d,u⟩⟩

variable {Γ : Scope} {Δ : Context} {x : Term} {args : List Term}

theorem graph_closed (p : Program) : (base (Upper.erase p.compile)).valid [] 0 :=
  base_valid (Upper.erase_scope (program_closed p))

theorem valid_apply (p : Program) (h : x.valid Γ 0) : (applyProgram p x).valid Γ 0 :=
  valid_fiber (valid_append (Γ := []) (graph_closed p) Γ) h

theorem bind_apply (p : Program) (s : Nat → Term) (x : Term) :
    (applyProgram p x).bind s = applyProgram p (x.bind s) := by
  rw [applyProgram,bind_fiber,bind_closed (graph_closed p)]; rfl

inductive Inputs (Γ : Scope) (Δ : Context) : List Term → Type where
  | nil (s : Scoped Γ Δ) : Inputs Γ Δ []
  | cons {x xs} (h : Proof Γ Δ (single 0 x)) (hs : Inputs Γ Δ xs) : Inputs Γ Δ (x::xs)

namespace Inputs

def code : {xs : List Term} → Inputs Γ Δ xs → List Rule
  | _, .nil _ => []
  | _, .cons p ps => p.code ++ ps.code

theorem ctx (s : Inputs Γ Δ args) : Scoped Γ Δ := by
  cases s with
  | nil w => exact w
  | cons p _ => exact p.ctx

theorem valid (s : Inputs Γ Δ args) (i : Nat) : (args[i]?.getD truth).valid Γ 0 := by
  induction s generalizing i with
  | nil => simp [truth,Term.valid]
  | cons p ps ih =>
    cases i with
    | zero => exact valid_of_single p.dst
    | succ i => exact ih i

theorem sorted (s : Inputs Γ Δ args) (p : Pattern) : (expand args p).valid Γ 0 := by
  induction p with
  | var i => exact s.valid i
  | nil | atom => rfl
  | pair _ _ l r => exact valid_prod l r
  | run p _ ih => exact valid_apply p ih

theorem checked (s : Inputs Γ Δ args) : replay s.code (premises Γ Δ args) := by
  induction s with
  | nil w => rfl
  | cons p ps ih =>
    simp only [code,premises,List.map_cons]
    rw [p.continueWith]
    exact ih

end Inputs

/-- Only the generator takes a step count. The checker receives the actual
intermediates and the final syntactic equation. -/
def trace (t : Pattern) : Nat → List Pattern
  | 0 => []
  | n+1 => next t :: trace (next t) n

end Calculation

namespace Derivation
open Calculation
variable {Γ : Scope} {Δ : Context} {x : Term} {args : List Term}

def execute (p : Program) (s : Proof Γ Δ (single 0 x)) :
    Proof Γ Δ (single 0 (applyProgram p x)) :=
  one (.calculate (.singleton p x)) s (s.ctx.goal rfl
    (valid_single (Calculation.valid_apply p (valid_of_single s.dst))))
    (by simp [Rule.step,Calculation.step])

def calculate (l r : Pattern) (via : List Pattern) (s : Inputs Γ Δ args)
    (indices : inRange l r args) (steps : chain l r via) :
    Proof Γ Δ (eqv 0 (expand args l) (expand args r)) :=
  let v : Goal.sorted ⟨Γ,Δ,0,truth,eqv 0 (expand args l) (expand args r)⟩ :=
    s.ctx.goal rfl (valid_eqv (s.sorted l) (s.sorted r))
  ⟨.calculate (.reduce l r via args) :: s.code,by
    simp [replay,v,Rule.step,Calculation.step,indices,steps,s.checked]⟩

end Derivation
end ProofSTT.Foundation.Hierarchy
