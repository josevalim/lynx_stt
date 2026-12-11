module

public import Erlang.program
public import MapSplitPairs
public import ListsSortCompare

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {t : Term} {n : Nat}

/-- Values allowed at a key: absent, or of a type. -/
def OkAt (den : Term → V → Prop) (e : Term) (o : Option V) : Prop := o = none ∨ ∃ x, o = some x ∧ den e x

/-- The domains an open map of one domain kind holds: values of a type at the kind, and any value at the others. -/
def domL (d : String) (v : Term) : List (Term × Term) :=
  domainKinds.map fun s => (.atom s, if s = d then v else .atom "term")

theorem map_put_domain_one (m : Nat) (k v : Term) :
    Elixir.Module.Types.Descr.«map_put_domain/4» (D m) .nil (Term.list [k]) v v = .ok (Term.list [.tuple #[k, v]]) := by
  rw [Elixir.Module.Types.Descr.«map_put_domain/4».eq_def]
  simp only [Term.list]
  rw [Elixir.Module.Types.Descr.«map_put_domain/4».eq_def]
  rfl

theorem pairs_domain (m : Nat) (d : String) {v : Term} (hv : Static v) (acc : Term) :
    Elixir.Module.Types.Descr.«-map_descr_pairs/1-fun-0-/2» (D m) (.tuple #[Term.list [.atom d], v]) acc =
      Elixir.Module.Types.Descr.«map_descr_domain/3» (D m) (Term.list [.atom d]) v acc := by
  rcases hv with rfl | ⟨X, rfl, -⟩ | ⟨r, st, g, rfl⟩ <;>
    simp [Elixir.Module.Types.Descr.«-map_descr_pairs/1-fun-0-/2», Erlang.erlang.«is_list/1», Term.list]

/-- The domain kinds, as the domains of open maps list them. -/
def domKeysT : Term := Term.list (domainKinds.map Term.atom)

/-- `fields_put_all_new/3` fills the other domain kinds of a domain with `term()`. -/
theorem put_all_dom {d : String} (hd : d ∈ domainKinds) (v : Term) (m : Nat) :
    Elixir.Module.Types.Descr.«fields_put_all_new/3» (D m) (Term.list [.tuple #[.atom d, v]]) domKeysT (.atom "term") =
      .ok (fieldsTerm (domL d v)) := by
  simp only [domainKinds, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) [Elixir.Module.Types.Descr.«fields_put_all_new/3».eq_def, Term.list, domKeysT,
      domainKinds, domL, fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», Erlang.lists.«map/2»,
      Erlang.lists.«map_1/2».eq_def, Erlang.erlang.«is_function/2», Elixir.Module.Types.Descr.«-fields_put_all_new/3-fun-0-/2»,
      Erlang.program.«Elixir.Module.Types.Descr:-fields_put_all_new/3-fun-0-/1».pure]


theorem usort_one (x : Term) : Erlang.lists.«usort/1» (Term.list [x]) = .ok (Term.list [x]) := by
  rw [Erlang.lists.«usort/1».eq_def]; rfl

/-- `usort_one` once `Term.list` is unfolded. -/
theorem usort_cons_nil (x : Term) : Erlang.lists.«usort/1» (.cons x .nil) = .ok (.cons x .nil) := usort_one x

theorem ukeysort_nil : Erlang.lists.«ukeysort/2» (.integer 1) .nil = .ok .nil := by
  rw [Erlang.lists.«ukeysort/2».eq_def]
  simp [Erlang.erlang.«>/2», cmp10, Erlang.erlang.«and/2»]

theorem lookup_domL {kind : String} (hk : kind ∈ domainKinds) (d : String) (v : Term) :
    mapLookup (domL d v) (.atom kind) = some (if kind = d then v else .atom "term") := by
  simp only [domainKinds, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) [domL, domainKinds, lookup_cons_atom]

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {t : Term} {n : Nat}

/-- A point of the next level that is the map of some values. -/
def MapOf (p : PN t n) (w : MW (level t n).V) : Prop := ∀ (Y : List (Term × Term)), denD (.map Y) p ↔ MT t n Y w

/-- Map types whose points are maps of values satisfying a condition. -/
def MapsOf (t : Term) (n : Nat) (H : Term) (Q : MW (level t n).V → Prop) : Prop :=
  DE (level t n).E H ∧ (∀ p : PN t n, denD H p → p.1.1 = "map") ∧ ∀ (p : PN t n) w, MapOf p w → (denD H p ↔ Q w)

theorem mapsOf_one (b : Term) (fb : MField (level t n).E b) :
    MapsOf t n (.map [(.atom "map", b)]) (fun w => MT t n [(.atom "map", b)] w) := by
  refine ⟨mfused_de fb, fun p hp => ?_, fun p w hw => hw _⟩
  rw [denD_map] at hp
  by_cases h : p.1.1 = "map"
  · exact h
  · simp [mapLookup, h, dn_none] at hp

end

end Elixir.STTDescrProofsTest.Nest
