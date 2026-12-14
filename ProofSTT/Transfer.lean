import ProofSTT.GraphCheck
import ProofSTT.Typing

/-! Transport a graph solver result to the executable layer. Only real input
edges are shared across contracts. A universal probe depends on the codomain. -/
namespace ProofSTT
open Ty Cmd

/-- All samples without probes, independent of the contract being tested. -/
def Observed (f : Val) (g : Graph Val) : Prop :=
  ∀ i o, (i,o) ∈ g → match i, o with
    | none, _ => False
    | some x, none => ¬ ∃ y, (call f x).Runs y
    | some x, some y => (call f x).Runs y

theorem observed_iff (A B : VTy) (f : Val) :
    (A ⇛ B) f ↔ callable f ∧ ∀ g, Observed f g → Graph.arrow A B g := by
  rw [arr_graph]
  constructor
  · rintro ⟨c,h⟩
    refine ⟨c,fun g s => h g ?_⟩
    intro i o m
    have r := s i o m
    cases i <;> cases o <;> first | exact r | contradiction
  · rintro ⟨c,h⟩
    refine ⟨c,fun g s i o m a => ?_⟩
    have r := s i o m
    cases i with
    | none => exact r
    | some x =>
      have obs : Observed f [(some x,o)] := by
        intro j p k
        simp at k
        obtain ⟨rfl,rfl⟩ := k
        cases p <;> exact r
      exact h _ obs _ _ (List.mem_singleton_self _) a

/-- Any intersection of graph arrows below a single graph arrow gives a
sound subsumption rule on callable values. The empty family needs callability. -/
theorem transfer {I : Type} (A B : I → VTy) (C E : VTy)
    (inc : (fun g => ∀ i, Graph.arrow (A i) (B i) g) ⊑ Graph.arrow C E) :
    (callable ⋒ (fun f => ∀ i, (A i ⇛ B i) f)) ⊑ (C ⇛ E) := by
  intro f h
  exact (observed_iff _ _ _).mpr ⟨h.1,fun g r =>
    inc g (fun i => ((observed_iff _ _ _).mp (h.2 i)).2 g r)⟩

namespace Graph.Test
def runtime (t : Test Val) := (fun x => t.dom x = true) ⇛ (fun y => t.cod y = true)

def certified (ts : Fin 3 → Test Val) {es : List (Edge Val)} (cover : Covers ts es)
    (ok : Graph.check ts es (.and (.atom 0) (.atom 1)) (.atom 2) = true) :
    Proof [] (.incl ((ts 0).runtime ⋒ (ts 1).runtime) (ts 2).runtime) := by
  have inc : (ts 0).ty ⋒ (ts 1).ty ⊑ (ts 2).ty :=
    (Graph.check_iff ts cover _ _).mp ok
  refine .gen fun _ => .sub ?_ .here
  intro f h
  exact (observed_iff _ _ _).mpr ⟨h.1.1,fun g obs =>
    inc g ⟨((observed_iff _ _ _).mp h.1).2 g obs,((observed_iff _ _ _).mp h.2).2 g obs⟩⟩

def nilTests : Fin 3 → Test Val
  | 0 => ⟨isNil,isNil⟩
  | 1 => ⟨fun x => !isNil x,fun x => !isNil x⟩
  | _ => ⟨fun _ => true,fun _ => true⟩

theorem nilCover : Covers nilTests (edgesOf [.nil,.atom "other"]) := by
  apply covers_of_partition
  intro x
  cases x
  case nil => exact ⟨.nil,by simp,fun _ => ⟨rfl,rfl⟩⟩
  all_goals
    refine ⟨.atom "other",by simp,fun i => ?_⟩
    unfold nilTests
    split <;> exact ⟨rfl,rfl⟩

/-- A proof by reflection on two representatives, valid also on all closures
and cons cells. Feed this certificate directly to the program typing rule. -/
def combined : Proof [] (.incl ((nilTests 0).runtime ⋒ (nilTests 1).runtime)
    (nilTests 2).runtime) := certified nilTests nilCover (by decide)

def subsume {ρ e} (d : Typing ρ e ((nilTests 0).runtime ⋒ (nilTests 1).runtime)) :
    Typing ρ e (nilTests 2).runtime := .sub d combined

end Graph.Test
end ProofSTT
