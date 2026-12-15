import ProofSTT.Foundation.Trace.Exact

/-! Three distinct, deterministic, probe-free edges already separate
the two carriers. A safe program returning only numerals on arbitrary
inputs can produce at most two of them. -/
namespace ProofSTT.Foundation.Trace
open Ty Execution
open T (encode)

variable {f g x y z p : Val} {r : Result} {i o : Option Val} {A B C : VTy}
variable {S : Family} {xs : Inputs} {G : Graph Val} {n : Nat}

theorem atom_limits (h : ordinary any numerals f) (s : (Cmd.call f x).Runs (encode n))
    (p : x ≠ .nil) : (Cmd.call f (.atom "")).Runs (encode n) := by
  obtain ⟨r,k,u⟩ := Behavior.apply_both (Behavior.refl f)
    (Behavior.atom p "") _ ((success ..).mpr s)
  have z := h.2 (.atom "") trivial
  cases r with
  | error => exact (z.1 k).elim
  | ok y =>
    have t := (success ..).mp k
    obtain ⟨m,rfl⟩ := z.2 _ t
    exact (numbers u).symm ▸ t

theorem two (h : ordinary any numerals f) (s : (Cmd.call f x).Runs z) :
    (Cmd.call f .nil).Runs z ∨ (Cmd.call f (.atom "")).Runs z := by
  by_cases k : x = .nil
  · subst x; exact .inl s
  obtain ⟨n,rfl⟩ := (h.2 _ trivial).2 _ s
  exact .inr (atom_limits h s k)

theorem missing (h : ordinary any numerals f) (e : ¬ordinary any (∼ₜone y) f) :
    (Cmd.call f .nil).Runs y ∨ (Cmd.call f (.atom "")).Runs y := by
  apply Classical.byContradiction
  intro k
  apply e
  refine ⟨h.1,fun v _ => ⟨(h.2 v trivial).1,fun w t z => ?_⟩⟩
  cases z; exact k (two h t)

theorem exclude_three (h : ordinary any numerals f) :
    ordinary any (∼ₜone (encode 0)) f ∨ ordinary any (∼ₜone (encode 1)) f ∨
    ordinary any (∼ₜone (encode 2)) f := by
  by_cases c₀ : ordinary any (∼ₜone (encode 0)) f
  · exact .inl c₀
  by_cases c₁ : ordinary any (∼ₜone (encode 1)) f
  · exact .inr (.inl c₁)
  right; right
  apply Classical.byContradiction
  intro c₂
  have det {x : Val} {n m : Nat} (p : (Cmd.call f x).Runs (encode n))
      (q : (Cmd.call f x).Runs (encode m)) : n = m :=
    numbers (by rw [Cmd.deterministic p q]; apply Behavior.refl)
  rcases missing h c₀ with a|a <;> rcases missing h c₁ with b|b <;>
    rcases missing h c₂ with c|c <;> first
      | exact (by have d := det a b; contradiction)
      | exact (by have d := det b c; contradiction)
      | exact (by have d := det a c; contradiction)

theorem no_top (a : any ∈ S) : ¬Routable S := by
  intro p
  obtain ⟨x,_,k⟩ := p.escapes a (i := none) trivial [.nil,.atom ""]
  by_cases e : x = .nil
  · subst x; exact k _ (.head _) ⟨_,a,trivial⟩ (Behavior.refl _)
  exact k _ (.tail _ (.head _)) ⟨_,a,trivial⟩ (Behavior.atom e _)

theorem infinity_insufficient : Unbounded [any] ∧ ¬Agree [any] := by
  refine ⟨rich_iff.mp ((single_rich _).mpr ?_),fun h => no_top (.head _) h.reverse.routable⟩
  intro ys; obtain ⟨x,_,t⟩ := infinite_numbers ys
  exact ⟨x,trivial,t⟩

namespace Canonical
open Algebra.Static
open ProofSTT.Foundation.Static (convert)

def allInputs := [Form.neg .bot]

def source : BExpr (Test allInputs) := .atom ⟨.neg .bot,natForm,.head _,rfl⟩
def exclude (n : Nat) : BExpr (Test allInputs) := .atom ⟨.neg .bot,.neg (number n),.head _,number_data n⟩
def target : BExpr (Test allInputs) := .or (exclude 0) (.or (exclude 1) (exclude 2))

def three : Graph Val := [0,1,2].map fun n => (some (encode n),some (encode n))

theorem diagonal_edges (i o) (k : (i,o) ∈ three) : ∃ v, i = some v ∧ o = some v := by
  obtain ⟨n,_,e⟩ := List.mem_map.mp k
  cases e; exact ⟨_,rfl,rfl⟩

theorem gap (ρ σ) :
    (convert (form source)).den ρ ⊑ (convert (form target)).den ρ ∧
    ¬Static.Relation.Sub σ (form source) (form target) := by
  have e : (convert (.neg .bot)).den ρ = Ty.any := T.eval_top ..
  have r (n) : (convert (.neg (number n))).den ρ = ∼ₜTy.one (encode n) :=
    congrArg Ty.neg (number_val ρ n)
  constructor
  · rw [runtime_iff]
    simp only [SubIn,Ty.sub,Ty.meet,source,target,exclude,BExpr.denote,closures,key,runtime,Ty.join,natForm_den,e,r]
    exact fun _ k => exclude_three k.2
  rw [static_iff (fun _ m => by cases List.mem_singleton.mp m; rfl) ρ]
  intro k
  simp only [SubIn,Ty.sub,Ty.meet,source,target,exclude,BExpr.denote,raw,key,graph,Ty.join,natForm_den,e,r] at k
  have z : Graph.arrow any numerals three := by
    intro i o m _
    obtain ⟨n,_,d⟩ := List.mem_map.mp m
    cases d; exact ⟨n,rfl⟩
  rcases k three ⟨trivial,z⟩ with u|u|u
  · exact u _ _ (.head _) trivial rfl
  · exact u _ _ (.tail _ (.head _)) trivial rfl
  · exact u _ _ (.tail _ (.tail _ (.head _))) trivial rfl

end Canonical
end ProofSTT.Foundation.Trace
