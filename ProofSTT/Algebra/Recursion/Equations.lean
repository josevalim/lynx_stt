import ProofSTT.Algebra.Recursion.Graph
import ProofSTT.Algebra.Recursion.Structural

/-! The compiler's relation is closed and positive for every input program.
Both directions of its unfolding law therefore have ordinary certificates.
This law alone says nothing about totality. -/
namespace ProofSTT.Algebra
open T

theorem T.variance_rename {a : T} {n m : Nat} {b : Bool} (h : a.variance n b)
    {r : Nat → Nat} (e : ∀ i, r i = m → i = n) : (a.rename r).variance m b := by
  induction a generalizing n m b r <;>
    simp only [rename,variance,Bool.and_eq_true] at h ⊢
  case var i =>
    cases b
    · simp at h ⊢
      exact fun q => h (e _ q)
    · simp
  case all _ i =>
    apply i h
    intro j k
    cases j with
    | zero => contradiction
    | succ j => exact congrArg Nat.succ (e _ (Nat.succ.inj k))
  all_goals first | rfl | (try constructor) <;> solve_by_elim [And.left, And.right]

theorem T.variance_up {a : T} {n : Nat} {b : Bool} (h : a.variance n b) :
    a.up.variance (n+1) b := variance_rename h (fun _ => Nat.succ.inj)

theorem T.variance_someVal {a b : T} {n : Nat}
    (i : a.variance n true) (j : b.variance (n+1) true) :
    (someVal a b).variance n true := by
  simp [someVal,ex,bounded,single,inc,variance,j,up,rename]
  exact variance_up i

namespace Recursion
theorem Path.scope_project (ds : Path) {a : T} {n} (h : a.scopedAt n) :
    (Path.project ds a).scopedAt n := by
  induction ds generalizing a with
  | nil => exact h
  | cons d ds ih =>
    cases d <;> apply ih <;> apply scoped_collect <;> apply scoped_someVal rfl <;>
      exact scoped_inc rfl (scoped_up (scoped_up h))

namespace Plan

theorem row_scope (p : Plan) : p.row.scopedAt 2 := by
  induction p with
  | pure f => exact scoped_fiber (Arithmetic.weaken f.compile_closed 2) rfl
  | pair a b i j => exact Bool.and_eq_true_iff.mpr ⟨i,j⟩
  | map f a i =>
    exact scoped_someVal i (scoped_fiber (Arithmetic.weaken f.compile_closed 3) rfl)
  | branch t a b i j =>
    exact Program.scope_choose (scoped_inc rfl (Arithmetic.weaken t.closed 2)) i j
  | jump f =>
    exact scoped_fiber rfl (scoped_fiber (Arithmetic.weaken f.compile_closed 2) rfl)
  | down ds =>
    have h : (Path.project ds (.var 0)).scopedAt 2 := Path.scope_project ds rfl
    exact Bool.and_eq_true_iff.mpr ⟨scoped_someVal h (scoped_fiber rfl rfl),
      Bool.and_eq_true_iff.mpr ⟨scoped_inc h rfl,rfl⟩⟩

theorem graph_closed (p : Plan) : p.graph.scopedAt 0 :=
  scoped_mu (Program.scope_tabulate p.row_scope)

theorem row_positive (p : Plan) : p.row.variance 1 true := by
  induction p with
  | pure f => exact closed_variance (scoped_fiber (Arithmetic.weaken f.compile_closed 1) rfl) _
  | pair a b i j => exact Bool.and_eq_true_iff.mpr ⟨i,j⟩
  | map f a i =>
    exact variance_someVal i (closed_variance (scoped_fiber (Arithmetic.weaken f.compile_closed 2) rfl) _)
  | branch t a b i j =>
    have k : (inc (.var 0) t.type).scopedAt 1 := scoped_inc rfl (Arithmetic.weaken t.closed 1)
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨closed_variance k _,i⟩,
      Bool.and_eq_true_iff.mpr ⟨closed_variance k _,j⟩⟩
  | down ds =>
    have h : (Path.project ds (.var 0)).scopedAt 1 := Path.scope_project ds rfl
    exact Bool.and_eq_true_iff.mpr ⟨variance_someVal (closed_variance h _) rfl,
      closed_variance (a := .meet (inc (Path.project ds (.var 0)) .bot) .nil)
        (n := 1) (Bool.and_eq_true_iff.mpr ⟨scoped_inc h rfl,rfl⟩) _⟩
  | jump f =>
    have h : (fiber f.compile (.var 0)).scopedAt 1 :=
      scoped_fiber (Arithmetic.weaken f.compile_closed 1) rfl
    have e : (fiber f.compile (.var 0)).up.variance 2 false :=
      variance_up (closed_variance h false)
    change (collect (inc (.prod (fiber f.compile (.var 0)).up (.var 0)) (.var 2))).variance 1 true
    exact variance_someVal rfl (Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨e,rfl⟩,rfl⟩,rfl⟩,rfl⟩)

theorem body_positive (p : Plan) : p.body.positive :=
  variance_someVal rfl (Bool.and_eq_true_iff.mpr ⟨rfl,p.row_positive⟩)

def unfoldProof (p : Plan) : D [] top (eqv p.graph (p.body.inst p.graph)) :=
  let step := p.body.inst p.graph
  let fwd : D [] p.graph step := D.one (.unroll p.body) (D.refl (Γ := []) step)
    (by simp [Rule.step,p.body_positive,graph,step])
  fwd.reflect.both (D.fold p.body p.body_positive (D.refl (Γ := []) step)).reflect

theorem unfold_checked (p : Plan) : p.unfoldProof.certificate.check = true :=
  p.unfoldProof.checked rfl (scoped_eqv p.graph_closed
    (scoped_inst (Program.scope_tabulate p.row_scope) p.graph_closed))

theorem equation (p : Plan) (ρ : Model) (x y : Val) :
    p.Runs x y ↔ p.step p.outputs x y := by
  have h := (den_eqv ρ p.graph (p.body.inst p.graph) .nil).mp
    (Certificate.sound p.unfold_checked ρ .nil (fun a => a))
  rw [den_inst,p.correct] at h
  change p.outputs (.cons x y) ↔ _
  rw [h,layer]
  simp [← h,and_assoc]

end Plan
end Recursion
end ProofSTT.Algebra
