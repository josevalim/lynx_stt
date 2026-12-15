import ProofSTT.Algebra.Recursion.Program
import ProofSTT.Algebra.Dependent.Binding

/-!
The domain of a recursive definition is a type. Its body checks that
every direct recursive argument belongs to the current approximation.
The least solution is exactly accessibility of the operational call relation.
-/
namespace ProofSTT.Algebra
open T Ty

namespace Program

theorem scope_tabulate {b : T} {n} (h : b.scopedAt (n+1)) :
    (tabulate b).scopedAt n := scoped_someVal rfl (by simp [scopedAt,h])

theorem scope_choose {p a b : T} {n} (h : p.scopedAt n) (k : a.scopedAt n) (l : b.scopedAt n) :
    (choose p a b).scopedAt n := by simp [choose,scopedAt,h,k,l]

theorem compile_closed (p : Program) : p.compile.scopedAt 0 := by
  induction p with
  | input | nil | atom | first | second => rfl
  | pair a b i j =>
    apply scope_tabulate
    exact Bool.and_eq_true_iff.mpr
      ⟨scoped_fiber (scoped_up i) rfl,scoped_fiber (scoped_up j) rfl⟩
  | thenDo a b i j =>
    exact scope_tabulate (scoped_fiber (scoped_up j) (scoped_fiber (scoped_up i) rfl))
  | ifNil a b i j =>
    exact scope_tabulate (scope_choose rfl (scoped_fiber (scoped_up i) rfl)
      (scoped_fiber (scoped_up j) rfl))
  | fold a b i j =>
    exact scoped_mu (scope_tabulate (scope_choose rfl
      (scoped_someVal rfl (scoped_fiber (scoped_up (scoped_up (scoped_up j))) rfl))
      (scoped_fiber (scoped_up (scoped_up i)) rfl)))

end Program

namespace Recursion
namespace Path

theorem scope_pre (ds : Path) {t : T} {n} (h : t.scopedAt n) : (pre ds t).scopedAt n := by
  induction ds with
  | nil => exact h
  | cons d ds i => cases d <;> simp [pre,scopedAt,top,i]

theorem positive (ds : Path) : (pre ds (.var 0)).positive := by
  unfold T.positive
  induction ds with
  | nil => rfl
  | cons d ds i => cases d <;> simp [pre,variance,top,i]

theorem inst_pre (ds : Path) (v : T) : (pre ds (.var 0)).inst v = pre ds v := by
  induction ds with
  | nil => rfl
  | cons d ds i =>
    unfold inst at *
    cases d <;> simp [pre,top,T.bind,i]

end Path
namespace Plan

def pre : Plan → T
  | .pure _ => top
  | .pair a b => .meet a.pre b.pre
  | .map _ a => a.pre
  | .branch t a b => .meet (imp t.type a.pre) (imp (.neg t.type) b.pre)
  | .down ds => Path.pre ds (.var 0)
  | .jump p => collect (inc (fiber p.compile (.var 0)) (.var 1))

def domain (p : Plan) := p.pre.mu

theorem scope_pre (p : Plan) : p.pre.scopedAt 1 := by
  induction p with
  | pure => rfl
  | map _ _ i => exact i
  | pair _ _ i j => exact Bool.and_eq_true_iff.mpr ⟨i,j⟩
  | branch t a b i j =>
    simp [pre,imp,scopedAt,Arithmetic.weaken t.closed 1,i,j]
  | down ds => exact Path.scope_pre ds rfl
  | jump p => exact scoped_collect (scoped_inc
      (scoped_fiber (Arithmetic.weaken p.compile_closed 2) rfl) rfl)

theorem domain_closed (p : Plan) : p.domain.scopedAt 0 := scoped_mu p.scope_pre

theorem positive (p : Plan) : p.pre.positive := by
  unfold T.positive
  induction p with
  | pure => rfl
  | map _ _ i => exact i
  | pair _ _ i j => exact Bool.and_eq_true_iff.mpr ⟨i,j⟩
  | branch t a b i j =>
    simp [pre,imp,variance,closed_variance t.closed,i,j]
  | down ds => exact Path.positive ds
  | jump p =>
    have cl : (fiber p.compile (.var 0)).scopedAt 1 :=
      scoped_fiber (Arithmetic.weaken p.compile_closed 1) rfl
    simp [pre,collect,someVal,ex,bounded,inc,top,single,variance,up,rename,closed_variance cl]

theorem pre_iff (p : Plan) (ρ : Model) (R : SetV) (x : Val) :
    p.pre.den (push R ρ) x ↔ ∀ y ∈ p.calls x, R y := by
  induction p with
  | pure => simp [pre,calls,any]
  | map _ _ i => exact i
  | pair a b i j => simp [pre,calls,i,j,or_imp,forall_and]
  | branch t a b i j =>
    simp only [pre,calls,den_meet,den_imp,den_neg,Test.correct,i,j]
    split <;> simp_all
  | down ds => simp [pre,Path.pre_iff,calls,push]
  | jump p =>
    rw [pre,den_collect,den_inc,Program.apply_eq (v := x) (t := .var 0) p rfl,one_sub]
    simp [calls,push]

theorem domain_iff (p : Plan) (ρ : Model) (x : Val) :
    p.domain.den ρ x ↔ p.Terminates x := by
  rw [domain,den_mu,terminates_iff]
  constructor
  · intro h
    apply h (Acc p.callsOn)
    exact fun y m => .intro y ((p.pre_iff ..).mp m)
  · intro h R closed
    induction h with
    | intro x _ ih => exact closed x ((p.pre_iff ..).mpr ih)

def verify (p : Plan) (a : T) (c : Certificate) : Bool :=
  c.check && c.lhs == a && c.rhs == p.domain

theorem verify_sound {p : Plan} {a : T} {c : Certificate}
    (h : p.verify a c) (ρ : Model) {x : Val} (k : a.den ρ x) : p.Terminates x := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq] at h
  apply (domain_iff p ρ x).mp
  rw [← h.2]
  exact Certificate.sound h.1.1 ρ x (h.1.2.symm ▸ k)

end Plan
end Recursion
end ProofSTT.Algebra
