import ProofSTT.Foundation.ProbeProof
import ProofSTT.Foundation.Regression
import ProofSTT.Algebra.Static.Recursion

/-!
A positive, guarded layer already separates ordinary recursive graph
inclusions from closure inclusions. There is no quantifier in the layer.
For a value that satisfies Top → Top, all successful results must belong
to X. All remaining values are admitted immediately.
-/
namespace ProofSTT.Foundation.Static.Descent
open Ty Algebra.Static

def full : Form := .neg .bot
def shape : Form := .join (.neg (.arr full full)) (.arr full (.var 0))

theorem guarded : shape.guards 0 := rfl
theorem monotone (σ : Assignment) {A B} (h : A ⊑ B) :
    step σ shape A ⊑ step σ shape B := by
  intro v m
  rcases m with k|k
  · exact .inl k
  · exact .inr ((arrow_sub.mpr ⟨Ty.refl _,h⟩) _ k)

theorem graph_fixed (σ : Assignment) : full.den σ = step σ shape (full.den σ) := by
  funext v
  apply propext
  exact ⟨fun _ => (Classical.em (arrow (full.den σ) (full.den σ) v)).symm,
    fun _ h => h⟩

theorem graph_guarded (σ : Assignment) : shape.guarded.den σ = full.den σ :=
  guarded_unique σ guarded (graph_fixed σ)

theorem graph_least (σ : Assignment) : shape.least.den σ = full.den σ :=
  (guarded_eq_least σ guarded (monotone σ)).symm.trans (graph_guarded σ)

open T
def layer : T := .join (.neg (.arr top top)) (.arr top (.var 0))

theorem positive : layer.positive := rfl

theorem another_fixed (ρ : Model) : (layer.inst top).den ρ = top.den ρ := by
  funext v
  apply propext
  exact ⟨fun _ h => h,fun _ => (Classical.em (ordinary (top.den ρ) (top.den ρ) v)).symm⟩

/-- Only follow successful results of values that meet the safety
precondition. A cycle in these edges is distinct from divergent evaluation. -/
def next (y f : Val) := ordinary any any f ∧ ∃ x, (Cmd.call f x).Runs y

private theorem safe (ρ : Model) :
    (T.arr top top).den ρ = ordinary any any := by
  have t : top.den ρ = any := by
    funext v
    exact propext ⟨fun _ => trivial,fun _ e => e⟩
  exact congrArg (fun a => ordinary a a) t

theorem accessible (ρ : Model) (v : Val) : layer.mu.den ρ v ↔ Acc next v := by
  constructor
  · intro h
    apply (den_mu ..).mp h (Acc next)
    intro f m
    constructor
    rintro y ⟨p,x,r⟩
    rcases m with k|k
    · exact (k (by rw [← safe (push (Acc next) ρ)] at p; exact p)).elim
    · exact (k.2 x (fun e => e)).2 y r
  · intro h
    induction h with
    | intro f _ ih =>
      apply T.fold ρ positive
      by_cases k : ordinary any any f
      · exact .inr ⟨k.1,fun x _ => ⟨(k.2 x trivial).1,fun y r => ih y ⟨k,x,r⟩⟩⟩
      · left
        change ¬ (T.arr top top).den ρ f
        rw [safe]
        exact k

open Regression (ident)

theorem self_edge : next ident ident :=
  ⟨⟨trivial,fun x _ => ⟨Execution.success_no_error (Execution.identity x),fun _ _ => trivial⟩⟩,
   ident,Execution.identity ident⟩

theorem excluded (ρ : Model) : ¬layer.mu.den ρ ident := by
  intro h
  have bad (v : Val) (w : Acc next v) : next v v → False := by
    induction w with
    | intro v _ ih => exact fun m => ih v m m
  exact bad ident ((accessible ..).mp h) self_edge

theorem gap (σ : Assignment) (ρ : Model) :
    (full.den σ ⊑ shape.guarded.den σ) ∧ (full.den σ ⊑ shape.least.den σ) ∧
    ¬ (top.den ρ ⊑ layer.mu.den ρ) :=
  ⟨by rw [graph_guarded]; exact Ty.refl _,by rw [graph_least]; exact Ty.refl _,
    fun h => excluded ρ (h ident (fun e => e))⟩

/-- Portable evidence. Use the complement of the identity singleton as
a pre-fixed point. The identity rule itself reduces to executable code. -/
def separate : D [] (.lit ident) (.neg layer.mu) := by
  let c := T.lit ident
  let b := T.arr top (.neg c)
  apply D.disjoint
  apply D.least layer (.neg c)
  apply D.casesOnJoin (D.neg (D.identity [] (D.refl top)))
  change D [] b (.neg c)
  apply D.split c b
  · exact (D.greatest _).trans (D.fromIdentity (D.hyp 0))
  · let step := D.bound [] (diff c b)
    exact D.disjoint ((D.unique (D.literal ident) (D.fresh _ _) step.projectL).trans step.projectR)

end ProofSTT.Foundation.Static.Descent
