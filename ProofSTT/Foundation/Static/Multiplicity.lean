import ProofSTT.Foundation.Static.Data
import ProofSTT.Foundation.Static.Transfer

/-!
The two transfer results cannot even be mixed between endpoints.
A quantified data expression distinguishes one empty graph from a
family of closures that diverge everywhere. The bound variable never
occurs in an arrow, and both endpoints are free of recursive types.
-/
namespace ProofSTT.Foundation.Static.Multiplicity
open Ty Algebra.Static Execution

def silent : Form := .arr (.neg .bot) .bot
def two : Form := .prod silent silent
def diagonal : Form := .all (.join (.prod (.neg (.var 0)) (.neg .bot))
  (.prod (.neg .bot) (.var 0)))

theorem graph_eq (σ : Assignment) (g : Value) :
    silent.den σ g ↔ g = .graph .nil := by
  constructor
  · intro h
    cases g with
    | graph es =>
      cases es with
      | nil => rfl
      | add i o rest =>
        have bad := h i.get o.get (.head _) (by
          cases i with
          | marker => exact trivial
          | val => exact fun m => m)
        cases o <;> exact False.elim bad
    | _ => contradiction
  · rintro rfl; exact Graph.vacuous _ _

theorem graph_diag (σ : Assignment) (x y : Value) :
    diagonal.den σ (.pair x y) ↔ x = y := by
  constructor
  · intro u
    rcases u (one x) with h|h
    · exact (h.1 rfl).elim
    · exact Eq.symm h.2
  · rintro rfl A
    by_cases h : A x
    · exact .inr ⟨fun e => e,h⟩
    · exact .inl ⟨h,fun e => e⟩

theorem graph (σ : Assignment) : two.den σ ⊑ diagonal.den σ := by
  intro v m
  cases v with
  | pair a b =>
    exact (graph_diag σ a b).mpr (((graph_eq σ a).mp m.1).trans ((graph_eq σ b).mp m.2).symm)
  | _ => contradiction

def idle (v : Val) : Val := .closure (.app (.lam self) (.lam self)) [v]

theorem idle_inj : Function.Injective idle := by
  intro x y h
  simpa [idle] using h

theorem diverges (v x : Val) : Diverges (.call (idle v) x) := by
  intro n
  match n with
  | 0 | 1 | 2 => rfl
  | n+3 => exact loopIn [x,v] (n+1)

theorem member (ρ : Model) (v : Val) : (convert silent).den ρ (idle v) := by
  refine ⟨trivial,fun x _ => ?_⟩
  have h := (diverges_iff _).mp (diverges v x)
  exact ⟨h.1,fun y r => h.2 ⟨y,r⟩⟩

theorem closure_diag (ρ : Model) (x y : Val) :
    (convert diagonal).den ρ (.cons x y) ↔ x = y := by
  constructor
  · intro u
    rcases u (one x) with h|h
    · exact (h.1 rfl).elim
    · exact Eq.symm h.2
  · rintro rfl A
    by_cases h : A x
    · exact .inr ⟨fun e => e,h⟩
    · exact .inl ⟨h,fun e => e⟩

theorem gap (σ : Assignment) (ρ : Model) :
    regular two ∧ data diagonal ∧ (two.den σ ⊑ diagonal.den σ) ∧
    ¬ ((convert two).den ρ ⊑ (convert diagonal).den ρ) := by
  refine ⟨rfl,rfl,graph σ,fun h => ?_⟩
  have same := (closure_diag ρ (idle .nil) (idle (.atom "other"))).mp (h _ ⟨member _ _,member _ _⟩)
  exact Val.noConfusion (idle_inj same)

end ProofSTT.Foundation.Static.Multiplicity
