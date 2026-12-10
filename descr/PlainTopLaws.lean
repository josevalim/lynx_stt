module

public import Erlang.program
public import MapKind

@[expose] public section

namespace Elixir.STTDescrProofsTest
open Lynx Lynx.Term BddProofs

/-! The top type in the negation and De Morgan laws of the plain operations. -/

/-- Intersecting the empty type with a map of fields keeps no field. -/
theorem symmetrical_none_left (d : Dispatcher) (X : List (Term × Term)) :
    Elixir.Module.Types.Descr.«symmetrical_intersection/3» d (.map []) (.map X)
      (.function false "Elixir.Module.Types.Descr" "bare_intersection" 3 #[]) = .ok (.map []) := by
  obtain ⟨I, runI, lookI⟩ := Erlang.maps.intersect_with_lookup d false "Elixir.Module.Types.Descr"
    "bare_intersection" #[] [] X (fun _ _ _ => .nil) (by intro e me; simp at me)
  obtain rfl : I = [] := nil_of_lookup_none I fun q => by rw [lookI]; simp
  obtain ⟨out, runO, lookO⟩ := Erlang.maps.filter_lookup d false "Elixir.Module.Types.Descr"
    "-symmetrical_intersection/3-fun-0-" #[] [] kept (by intro e member; simp at member)
  obtain rfl : out = [] := nil_of_lookup_none out fun q => by rw [lookO]; simp
  unfold Elixir.Module.Types.Descr.«symmetrical_intersection/3»
  simp [runI, runO]

theorem intersection_none_left (depth : Nat) (X : List (Term × Term))
    (static : mapLookup X (.atom "dynamic") = Option.none) :
    Elixir.Module.Types.Descr.«bare_intersection/2»
      (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) (.map []) (.map X) = .ok (.map []) := by
  have absent : mapLookup ([] : List (Term × Term)) (.atom "dynamic") = Option.none := rfl
  unfold Elixir.Module.Types.Descr.«bare_intersection/2»
  simp [getMapKeys_single, static, absent, symmetrical_none_left]

theorem negation_term_none (d : Dispatcher) :
    Elixir.Module.Types.Descr.«bare_negation/1» d (.atom "term") = .ok (.map []) := by
  simp [Elixir.Module.Types.Descr.«bare_negation/1»]

end Elixir.STTDescrProofsTest
