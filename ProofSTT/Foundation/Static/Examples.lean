import ProofSTT.Foundation.Static.Criterion

/-!
Two useful sufficient cases for the exact condition, and a pair of
tests separating finite sets of edges from list presentations.
-/
namespace ProofSTT.Foundation.Static.Relation
open Ty Algebra.Static
open Tests (allows)

private theorem pair_valid {v w} (a : Canonical v) (b : Canonical w) :
    Valid (some v,some w) := by
  intro z h
  rcases h with p|p
  · exact Option.some.inj p ▸ a
  · exact Option.some.inj p ▸ b

/-- All tests miss one input. Varying the output gives infinitely many
compatible edges. This covers data domains excluding functions. -/
theorem missed_input (ts : List Test) {x : Value} (c : Canonical x) (σ : Assignment)
    (miss : ∀ t ∈ ts, ¬t.input.den σ x) : Abundant ts := by
  intro i
  have high : i < endpoint (some (numeral i)) := Nat.lt_succ_of_le (numeral_bound i)
  refine ⟨(some x,some (numeral i)),Nat.lt_of_lt_of_le high (sides ..).2,
    pair_valid c (numeral_canonical _),?_⟩
  intro t m τ p
  have w : t.input.den τ x := p
  rw [graph_closed t.src (σ := τ) (τ := σ) (by intro i h; omega)] at w
  exact False.elim (miss t m w)

/-- All tests accept one output. Now vary the input. -/
theorem common_output (ts : List Test) {y : Value} (c : Canonical y) (σ : Assignment)
    (good : ∀ t ∈ ts, t.output.den σ y) : Abundant ts := by
  intro i
  have high : i < endpoint (some (numeral i)) := Nat.lt_succ_of_le (numeral_bound i)
  refine ⟨(some (numeral i),some y),Nat.lt_of_lt_of_le high (sides ..).1,
    pair_valid (numeral_canonical _) c,?_⟩
  intro t m τ _
  change t.output.den τ y
  rw [graph_closed t.dst (σ := τ) (τ := σ) (by intro i h; omega)]
  exact good t m

def exceptional : List Test :=
  [⟨.neg .nil,.bot,rfl,rfl⟩,⟨.nil,.nil,rfl,rfl⟩]

theorem one_edge (e : Edge) : allows exceptional e ↔ e = (some .nil,some .nil) := by
  constructor
  · intro h
    obtain ⟨x,y⟩ := e
    have p : Graph.accepts (∼ₜ (one Value.nil)) x → Graph.returns Ty.empty y :=
      h _ (.head _) (fun _ => Ty.empty)
    have q : Graph.accepts (one Value.nil) x → Graph.returns (one Value.nil) y :=
      h _ (.tail _ (.head _)) (fun _ => Ty.empty)
    have no : ¬Graph.accepts (∼ₜ (one Value.nil)) x := by
      intro u
      have r := p u
      cases y <;> exact r
    have k : x = some .nil := by
      cases x with
      | none => exact False.elim (no trivial)
      | some x => exact congrArg some (Classical.byContradiction no)
    subst x
    have r := q rfl
    cases y with
    | none => exact False.elim r
    | some y => exact congrArg (fun z : Value => (some Value.nil,some z)) r
  · rintro rfl t m σ k
    simp [exceptional] at m
    rcases m with rfl|rfl
    · exact False.elim (k rfl)
    · exact rfl

theorem different (ρ : Model) (σ : Assignment) :
    Tests.preservesAll exceptional ρ σ ∧ ¬Preserves exceptional ρ σ := by
  let e : Edge := (some .nil,some .nil)
  refine ⟨(Tests.criterion ..).mpr ⟨e,(one_edge e).mpr rfl⟩,?_⟩
  intro h
  obtain ⟨u,l,_,k⟩ := necessary h (index e)
  have w : u = e := (one_edge u).mp k
  rw [w] at l
  exact Nat.lt_irrefl _ l

end ProofSTT.Foundation.Static.Relation
