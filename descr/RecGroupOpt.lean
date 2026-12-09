module

public import Erlang.program
public import RecGroupNeg
public import RecOptArrow

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Deep invariants of a recursive group for its optimized operations: termination, the nodes' expansions and the
domains of the arrows, which make its types with arrows of every depth exact (`gpkg_of`), and which cover any given
terms (`grp_covers`). The optimized operations of its gradual types are in RecGroupOptLaws. -/

/-- What a deep invariant of a group gives: termination, the nodes' expansions, and the domains of the arrows. -/
structure GrpOk (Nd L : List Term) (N : Nat) : Prop where
  g : GroupOk Nd L N 3
  no : NodesOk FunTop Nd L N nodeExp
  dc : DomClosed N L

/-- Under a deep invariant of a group, its types with arrows of every depth are exact at the empty seen set. -/
theorem gpkg_of {Nd L : List Term} {N : Nat} (G : GrpOk Nd L N) (d : Nat) : ∃ K, GPkg Nd L N d K := by
  obtain ⟨K, ex⟩ := claim_all G.g G.no G.dc d (Nat.le_refl d)
  obtain ⟨K', gcs⟩ := gclassA_uniform G.g G.no d
  refine ⟨K + K', (gcs d (Nat.le_refl _)).monoK (by omega), (ex [] (invA_nil d)).mono (by omega), fun T t => ?_,
    G.g.hN, G.g.leaf⟩
  exact tda_mono (Nat.zero_le d) (tda_zero (td_tyT G.g G.no 0 T t))

/-- The groups of contractive equations have deep invariants covering any given terms. -/
theorem grp_covers {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk False S A) {n : Term}
    (hn : VarOf S n) (dis : ArgsDistinct A n) (extra : List Term) :
    ∃ L N, GrpOk (groupNodes k S A n) L N ∧ ∀ t ∈ extra, HashD N (· ∈ L) t := by
  obtain ⟨L₀, N, g₀, hx⟩ := group_ok_ext (k := k) env hn extra
  obtain ⟨g, dc⟩ := group_dom g₀
  exact ⟨L₀ ++ domLits L₀, N, ⟨g, nodesOk_of env hn dis g, dc⟩,
    fun t mt => closed_mono (fun x m => List.mem_append_left _ m) (Nat.le_refl _) (hx t mt)⟩

end Elixir.STTDescrProofsTest.Nest
