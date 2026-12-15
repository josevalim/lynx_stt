import ProofSTT.Foundation.Hierarchy.Realization

/-!
A separation entirely expressible in the syntax. For each x the graph has
output :other if x(x) returns [], and [] in every other case (including
error and divergence). No decision procedure for the test is needed.
-/
namespace ProofSTT.Foundation.Hierarchy.Diagonal
open Term Ty

def other := Val.atom "other"
def bools := Term.join truth (.lit other)
def test := returns (.var 0) (.var 0) truth
def output := Term.join (select test (.lit other)) (select (notP test) truth)
def anti := Term.box (sigma 0 top output)

def claim := Term.meet (inc 1 anti (space 0 top bools))
  (every 0 top (notP (realizes (.var 0) top anti.up)))

open Classical in
noncomputable def flip (x : Val) : Val := if (Cmd.call x x).Runs .nil then other else .nil

theorem flip_diff (x : Val) : ¬ (Cmd.call x x).Runs (flip x) := by
  unfold flip
  split
  · intro h
    have e : other = .nil := Cmd.deterministic h (by assumption)
    cases e
  · assumption

variable (ρ : Assignment)

theorem test_iff (x : Val) : holds (add (i := 0) (one x) ρ) test ↔ (Cmd.call x x).Runs .nil := by
  exact returns_iff _ (x := .var 0) (f := .var 0) (y := truth) (by simp) (by simp) rfl

theorem output_iff (x y : Val) : family ρ 0 output x y ↔ y = flip x := by
  rw [family,output,eval_join,eval_select,eval_select,holds_not,test_iff]
  change (_ ∧ y = other ∨ ¬_ ∧ y = Val.nil) ↔ _
  unfold flip
  split <;> simp [*]

theorem flip_mem (x : Val) : eval ρ 0 bools (flip x) := by
  unfold flip; split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem functional : Functional (eval ρ 0 top) (family ρ 0 bools.up) (eval ρ 0 (sigma 0 top output)) := by
  rw [eval_sigma,family_up]
  constructor
  · rintro _ ⟨x,y,rfl,h,u⟩
    rw [output_iff] at u; subst y
    exact ⟨x,_,rfl,h,flip_mem ρ x⟩
  · intro x h
    exact ⟨flip x,funext fun y => propext ((pairs_iff x y).trans
      ((and_iff_right h).trans (output_iff ρ x y)))⟩

theorem total : eval ρ 1 anti ⊑ eval ρ 1 (space 0 top bools) := by
  rw [anti,eval_box,one_le,space,pi_member]
  exact functional ρ

theorem no_realizer {f : Term} {F : Val} (hf : eval ρ 0 f = one F) :
    ¬holds ρ (realizes f top anti) := by
  rw [realized ρ top hf (r := anti) (R := eval ρ 0 (sigma 0 top output)) rfl]
  rintro ⟨_,_,e⟩
  apply flip_diff F
  apply ((observed_at ρ top hf F (flip F)).mp _).2
  rw [e,eval_sigma]
  exact ⟨_,_,rfl,eval_top ρ 0 _,(output_iff ρ F _).mpr rfl⟩

theorem valid : claim.valid [] 0 := by decide

/-- A closed object-language statement about the entire mathematical
function space and the entire runtime domain. -/
theorem separation : holds ρ claim := by
  rw [claim,holds_meet,holds_inc,holds_every]
  refine ⟨total ρ,fun x _ => ?_⟩
  rw [holds_not]
  have h : eval (add (one x) ρ) 0 (.var 0) = one x := by simp
  rw [realizes,holds_meet,holds_eqv,eval_up]
  simpa only [realizes,holds_meet,holds_eqv,closed (t := anti) (i := 1) (by decide) (add (one x) ρ) ρ] using
    no_realizer (add (one x) ρ) h

end ProofSTT.Foundation.Hierarchy.Diagonal
