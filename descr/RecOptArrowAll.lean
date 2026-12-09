module

public import Erlang.program
public import RecOptTowerD
public import RecOptArrow

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The optimized operations of the types with arrows of every depth of a group of contractive equations without
function constructors: under any deep invariant of the group, they run from some call depth at every seen set and give
nested types with arrows of the same depth, of a larger nesting depth, holding the union, intersection or difference of
the operands' values; those nested types make a semantic class with exact checks at the empty seen set. -/

section
variable {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk False S A) {v : Term} (hn : VarOf S v)
  (dis : ArgsDistinct A v)
include env hn dis

theorem env_optFA {L : List Term} {N : Nat} (g : GroupOk (groupNodes k S A v) L N 3)
    (no : NodesOk FunTop (groupNodes k S A v) L N nodeExp) (d : Nat) :
    ∃ C K Ke, SPkg (FA (groupNodes k S A v) L N d) (groupNodes k S A v)
        (TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C)) nodeExp K ∧
      ∀ (S' : List (Term × Term)), OptAt (TDA (groupNodes k S A v) L N d) (TDA (groupNodes k S A v) L N d)
        (TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C)) GW
        (gdw (TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C)) (groupNodes k S A v) nodeExp)
        Ke S' := by
  have acov := acov_env (k := k) env hn dis
  have fo := fnOk_FA g no acov d
  obtain ⟨B, Ke, -, hB, ops⟩ := tdhF_opt_total g no (group_mfx env hn g) (env_covers env hn) fo d
  obtain ⟨C, rfl⟩ : ∃ C, B = d + 1 + C := ⟨B - (d + 1), by omega⟩
  obtain ⟨K, pk⟩ := spkg_FA g no acov d C
  have inp : ∀ {x}, TDA (groupNodes k S A v) L N d x → TDHF (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N d x :=
    fun h => ⟨tda_tdFA (Nat.le_succ d) h, tda_hashD h⟩
  exact ⟨C, K, Ke, pk, fun S' => (ops S').restrict inp inp id (Nat.le_refl _)⟩

end

section
variable {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk False S A) {v : Term} (hn : VarOf S v)
  (dis : ArgsDistinct A v)
include env hn dis

/-- Leveled optimized operations above the types with arrows of every depth: for any number of levels `M`, classes
from the types with arrows of depth `d` up, inside a semantic class with exact checks at the empty seen set, whose
optimized operations climb one class. -/
theorem env_levelsFA {L : List Term} {N : Nat} (g : GroupOk (groupNodes k S A v) L N 3)
    (no : NodesOk FunTop (groupNodes k S A v) L N nodeExp) (d M : Nat) :
    ∃ C K Kl, ∃ F : Nat → Term → Prop,
      SPkg (FA (groupNodes k S A v) L N d) (groupNodes k S A v)
        (TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C)) nodeExp K ∧
      (∀ {i a}, F i a → F (i + 1) a) ∧ (∀ i, F i (.atom "term")) ∧ (∀ i, F i (.map [])) ∧
      (∀ {a}, TDA (groupNodes k S A v) L N d a → F 0 a) ∧
      (∀ {i a}, F i a → TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C) a) ∧
      ∀ (S' : List (Term × Term)), LevelOpsC F GW
        (gdw (TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C)) (groupNodes k S A v) nodeExp)
        Kl M S' := by
  have acov := acov_env (k := k) env hn dis
  have fo := fnOk_FA g no acov d
  obtain ⟨C₀, Kl, F, mono, fT, fN, inF, lev⟩ := tdh_levels g no (group_mfx env hn g) (env_covers env hn) fo d M
  obtain ⟨K, pk⟩ := spkg_FA g no acov d C₀
  obtain ⟨sub, ops⟩ := lev (d + 1 + C₀) (by omega)
  exact ⟨C₀, K, Kl, F, pk, mono, fT, fN, fun h => inF ⟨tda_tdFA (Nat.le_succ d) h, tda_hashD h⟩, sub, ops⟩

end

end Elixir.STTDescrProofsTest.Nest
