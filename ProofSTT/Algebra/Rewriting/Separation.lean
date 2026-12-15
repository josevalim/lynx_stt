import ProofSTT.Algebra.Rewriting.Compiler

/-!
The obstruction for tree machines persists with lambda-free input
syntax. Even arrows in a counterexample have empty codomain. Its syntax
contains only data that the machine can inspect by pattern matching.
-/
namespace ProofSTT.Algebra
open Static

def T.logical : T → Bool
  | .nil | .atom _ | .var _ | .bot => true
  | .meet a b | .join a b | .prod a b => a.logical && b.logical
  | .arr a .bot | .neg a | .all a => a.logical
  | _ => false

theorem Limits.logical_name {t : T} (h : t.logical) : (Limits.name t).logical := by
  have n (i : Nat) : (T.numeral i).logical := by
    induction i <;> simp [T.numeral,T.succ,T.logical, *]
  induction t with
  | nil | bot | atom => rfl
  | lam => contradiction
  | var i => exact n _
  | neg a i | all a i => exact i h
  | meet a b i j | join a b i j | prod a b i j =>
    simp only [T.logical,Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨i h.1,j h.2⟩⟩
  | arr a b i j =>
    cases b <;> try contradiction
    exact Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨i h,rfl⟩⟩

namespace Builder

theorem logical_collect (f : Builder → Builder) (n)
    (u : ((f (level n)).run (n+1)).logical) : ((collect f).run n).logical := by
  simp [collect,T.collect,T.someVal,T.bounded,T.single,T.inc,T.top,T.ex,T.logical,T.up,T.rename,u]

theorem logical_every (f : Builder → Builder) (n)
    (u : ((f (level n)).run (n+1)).logical) : ((every f).run n).logical := by
  simp [every,T.every,T.bounded,T.single,T.imp,T.inc,T.top,T.logical,T.up,T.rename,u]

theorem logical_some (f : Builder → Builder) (n)
    (u : ((f (level n)).run (n+1)).logical) : ((some f).run n).logical :=
  logical_every (fun x => neg (f x)) _ u

theorem logical_and (a b : Builder) (n) (x : (a.run n).logical) (y : (b.run n).logical) :
    ((Builder.and a b).run n).logical := Bool.and_eq_true_iff.mpr ⟨x,y⟩

theorem logical_imp (a b : Builder) (n) (x : (a.run n).logical) (y : (b.run n).logical) :
    ((imp a b).run n).logical := Bool.and_eq_true_iff.mpr ⟨x,y⟩

theorem logical_incl (a b : Builder) (n) (x : (a.run n).logical) (y : (b.run n).logical) :
    ((incl a b).run n).logical := Bool.and_eq_true_iff.mpr ⟨x,y⟩

end Builder

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem Static.Internal.logical : relation.logical := by decide +kernel

set_option maxRecDepth 8192 in
theorem Static.Quotation.Build.logical : relation.logical := by decide +kernel

namespace Rewriting
open Builder

theorem Test.logical (p : Test) : p.type.logical := by
  induction p <;> simp [Test.type,T.logical, *]

theorem graph_logical (M : System) : (graph M).logical := by
  apply logical_collect
  apply logical_some
  apply logical_some
  apply logical_and
  · rfl
  change ((imp _ _).run 4).logical = true
  apply logical_imp
  · rfl
  apply logical_imp
  · apply logical_every
    apply logical_every
    apply logical_imp
    · exact logical_incl _ _ _ rfl (Test.logical _)
    · rfl
  · rfl

theorem smaller_inputs (M : System) :
    ∃ a b, a.scopedAt 0 ∧ b.scopedAt 0 ∧ a.logical ∧ b.logical ∧
    (Upper.ValidInclusion a b ↔
      ¬ ∃ w, outputs M (Gap.input a b) w ∧ Internal.relation.den (fun _ => Ty.empty) w) := by
  let ρ : Model := fun _ => Ty.empty
  let r := Gap.compose (graph M) (graph_closed M)
  have hc : r.scopedAt 0 := closed_scope _
  have lr : r.logical := by
    apply logical_collect
    apply logical_some
    apply logical_and
    · apply logical_incl
      · rfl
      · exact graph_logical M
    · apply logical_incl
      · rfl
      · exact Internal.logical
  let b := T.neg (Gap.diagonal r hc)
  have lb : b.logical := by
    change (Gap.diagonal r hc).logical = true
    apply logical_collect
    apply logical_some
    apply logical_and
    · apply logical_incl
      · rfl
      · exact Quotation.Build.logical
    · apply logical_incl
      · rfl
      · exact lr
  refine ⟨Limits.name b,b,Limits.name_closed _,closed_scope _,Limits.logical_name lb,lb,?_⟩
  refine (Gap.disagrees_at ρ hc).trans (not_congr ?_)
  rw [Gap.compose_iff ρ (graph_closed M)]
  simp only [graph_iff]; rfl

theorem no_logical_compiler (M : System) :
    ¬ ∀ a b : T, a.scopedAt 0 → b.scopedAt 0 → a.logical → b.logical → ∃ u v,
      (∀ w, outputs M (Gap.input a b) w ↔ w = Gap.output u v) ∧
      (Upper.ValidInclusion a b ↔ Coding.Valid u v) := by
  intro p
  obtain ⟨a,b,c,d,e,f,k⟩ := smaller_inputs M
  obtain ⟨u,v,t,m⟩ := p a b c d e f
  simp only [t,exists_eq_left,Gap.output,Internal.represents,m] at k
  exact (fun n => n (k.mpr n)) (fun q => k.mp q q)

end Rewriting
end ProofSTT.Algebra
