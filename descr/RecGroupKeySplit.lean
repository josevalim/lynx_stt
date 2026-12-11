module

public import Erlang.program
public import MapSplitPairs

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The split of the key types of atoms and kinds, the same at every call depth.

`key_type/2` unites key types of kinds with the uniform unions of the next level of any node, and
`map_split_keys_and_domains/1` only checks the emptiness of single fields, whose result is the same at every call
depth, so the split is fixed before the call depth is chosen (the phase-1 `key_split` gives the same split at each call
depth, with its semantics). -/

section
variable {t : Term} {n : Nat}

/-- `map_split_keys_and_domains/1` on a static key type, at every call depth. -/
theorem split_mapU {Y : List (Term × Term)} (hY : DE (level t n).E (.map Y)) :
    ∃ rs neg ds, ∀ m, (level t n).K + 23 ≤ m →
      Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) (.map Y) = .ok (splitT rs neg ds) := by
  obtain ⟨ds, rd, -⟩ := dom_kinds hY
  have st := (de_map hY).static
  cases ha : mapLookup Y (.atom "atom") with
  | none =>
    refine ⟨[], .atom "nil", ds, fun m hm => ?_⟩
    rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
    simp [getMapKeys_single, st, ha, rd m hm, splitT, Term.list]
  | some x =>
    obtain ⟨⟨pos, S, rfl, -⟩, -⟩ := fieldC_atom ((de_map hY).fields _ _ ha)
    cases pos
    · refine ⟨[], .map S, ds, fun m hm => ?_⟩
      rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
      simp [getMapKeys_single, st, ha, rd m hm, splitT, Term.list]
    · refine ⟨(mapEntries S).map Prod.fst, .atom "nil", ds, fun m hm => ?_⟩
      rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
      simp [getMapKeys_single, st, ha, rd m hm, splitT, Erlang.sets.«to_list/1», Erlang.maps.«keys/1»]

end

theorem splitT_eq {rs neg ds rs' neg' ds'} (h : splitT rs neg ds = splitT rs' neg' ds') :
    rs = rs' ∧ neg = neg' ∧ ds = ds' := by
  simp only [splitT, Term.tuple.injEq, List.cons.injEq, Array.mk.injEq] at h
  exact ⟨list_inj h.1, h.2.2.1, list_inj h.2.2.2.1⟩

/-- `map_split_keys_and_domains/1` on the key type of atoms and kinds selects their keys, with the same key type and
split at every call depth from a bound on. -/
theorem key_split_unif (atoms kinds : List Term) (ha : ∀ a ∈ atoms, ∃ s, a = .atom s)
    (hk : ∀ d ∈ kinds, ∃ s ∈ domainKinds, d = .atom s) :
    ∃ Y rs neg ds B, (∀ m, B ≤ m →
        Elixir.STTDescrProofsTest.«key_type/2» (D m) (Term.list atoms) (Term.list kinds) = .ok (.map Y) ∧
        Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) (.map Y) = .ok (splitT rs neg ds)) ∧
      SplitOk rs neg ds ∧ ∀ κ, SplitKey rs neg ds κ ↔ KeysOf atoms kinds κ := by
  obtain ⟨Y, rY, dY⟩ := key_type_run (t := .nil) (n := 0) atoms kinds ha hk
  obtain ⟨rs, neg, ds, rS⟩ := split_mapU dY.de
  have hm₀ : (level .nil 0).K + 24 ≤ (level .nil 0).K + 24 := Nat.le_refl _
  obtain ⟨Y₁, rs₁, neg₁, ds₁, rY₁, rS₁, ok, sk⟩ := key_split (t := .nil) (n := 0) atoms kinds ha hk hm₀
  have e := (rY _ (by omega)).symm.trans rY₁
  simp only [Except.ok.injEq, Term.map.injEq] at e
  subst e
  have e' := (rS ((level .nil 0).K + 23) (Nat.le_refl _)).symm.trans rS₁
  obtain ⟨rfl, rfl, rfl⟩ := splitT_eq (Except.ok.inj e')
  refine ⟨Y, rs, neg, ds, (level .nil 0).K + 24, fun m hm => ⟨rY m (by omega), ?_⟩, ok, sk⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact rS k (by omega)

end Elixir.STTDescrProofsTest.Nest
