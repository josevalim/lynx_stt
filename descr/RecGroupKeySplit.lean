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

/-- Unions of static map types of the next level, at every call depth. -/
theorem union_mapU {A B : List (Term × Term)} (hA : DE (level t n).E (.map A)) (hB : DE (level t n).E (.map B)) :
    ∃ U, (∀ m, (level t n).K + 23 ≤ m → Elixir.Module.Types.Descr.«bare_union/2» (D m) (.map A) (.map B) = .ok (.map U)) ∧
      DE (level t n).E (.map U) := by
  obtain ⟨U, rU, dU, -⟩ := union_map hA hB (m := (level t n).K + 23) (Nat.le_refl _)
  obtain ⟨c, -, rc, -⟩ := (level t n).nxt.union hA hB
  have e := (rc _ (Nat.le_refl _)).symm.trans rU
  cases e
  exact ⟨U, fun m hm => rc m hm, dU⟩

theorem kind_listU :
    ∃ T, (∀ m, (level t n).K + 23 ≤ m → Elixir.STTDescrProofsTest.«kind_type/1» (D m) (.atom "list") = .ok (.map T)) ∧
      DE (level t n).E (.map T) := by
  have b2 := kind_bit (t := t) (n := n) 2 (by omega)
  simp only [show ((2 ^ 2 : Nat) : Int) = 4 from rfl] at b2
  have dl : DE (level t n).E (.map [(.atom "list", .tuple #[.integer 46675407, .atom "term", .atom "term"])]) :=
    single_de (by simp [names]) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Bdd.leaf_iff.mpr
      ⟨46675407, _, _, rfl, (level t n).lef.term, (level t n).lef.term⟩⟩))))
  obtain ⟨U, rU, dU⟩ := union_mapU b2.de dl
  refine ⟨U, fun m hm => ?_, dU⟩
  simp [Elixir.STTDescrProofsTest.«kind_type/1», Elixir.Module.Types.Descr.«empty_list/0»,
    Elixir.Module.Types.Descr.«term/0», non_empty_list_top, rU m hm]

/-- The key types of the spec's kinds, at every call depth. -/
theorem kind_runU {d : String} (hd : d ∈ domainKinds) :
    ∃ T, (∀ m, (level t n).K + 23 ≤ m → Elixir.STTDescrProofsTest.«kind_type/1» (D m) (.atom d) = .ok (.map T)) ∧
      DE (level t n).E (.map T) := by
  simp only [domainKinds, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, fun _ _ => rfl, (kind_atom (t := t) (n := n)).de⟩
  · exact ⟨_, fun _ _ => rfl, (kind_bit (t := t) (n := n) 0 (by omega)).de⟩
  · exact ⟨_, fun _ _ => rfl, (kind_bit (t := t) (n := n) 1 (by omega)).de⟩
  · exact ⟨_, fun _ _ => rfl, (kind_bit (t := t) (n := n) 4 (by omega)).de⟩
  · exact ⟨_, fun _ _ => rfl, (kind_fun (t := t) (n := n)).de⟩
  · exact ⟨_, fun _ _ => rfl, (kind_bit (t := t) (n := n) 3 (by omega)).de⟩
  · exact kind_listU
  · exact ⟨_, fun _ _ => rfl, (kind_map (t := t) (n := n)).de⟩
  · exact ⟨_, fun _ _ => rfl, (kind_bit (t := t) (n := n) 5 (by omega)).de⟩
  · exact ⟨_, fun _ _ => rfl, (kind_bit (t := t) (n := n) 6 (by omega)).de⟩
  · exact ⟨_, fun _ _ => rfl, (kind_bit (t := t) (n := n) 7 (by omega)).de⟩
  · exact ⟨_, fun _ _ => rfl, (kind_tuple (t := t) (n := n)).de⟩

/-- `kinds_type/2` at every call depth. -/
theorem kinds_type_runU : ∀ (kinds : List Term), (∀ d ∈ kinds, ∃ s ∈ domainKinds, d = .atom s) →
    ∀ (Y : List (Term × Term)), DE (level t n).E (.map Y) → ∃ Y',
      (∀ m, (level t n).K + 23 ≤ m →
        Elixir.STTDescrProofsTest.«kinds_type/2» (D m) (Term.list kinds) (.map Y) = .ok (.map Y')) ∧
      DE (level t n).E (.map Y')
  | [], _, Y, h => ⟨Y, fun m _ => by simp [Elixir.STTDescrProofsTest.«kinds_type/2»], h⟩
  | d :: rest, hd, Y, h => by
    obtain ⟨s, ms, rfl⟩ := hd _ List.mem_cons_self
    obtain ⟨T, rT, dT⟩ := kind_runU (t := t) (n := n) ms
    obtain ⟨U, rU, dU⟩ := union_mapU dT h
    obtain ⟨Y', r', h'⟩ := kinds_type_runU rest (fun d md => hd d (List.mem_cons_of_mem _ md)) U dU
    refine ⟨Y', fun m hm => ?_, h'⟩
    have r'' := r' m hm
    simp only [Term.list] at r'' ⊢
    simp [Elixir.STTDescrProofsTest.«kinds_type/2», rT m hm, rU m hm, r'']

/-- `key_type/2` on atoms and kinds, at every call depth. -/
theorem key_type_runU (atoms kinds : List Term) (ha : ∀ a ∈ atoms, ∃ s, a = .atom s)
    (hk : ∀ d ∈ kinds, ∃ s ∈ domainKinds, d = .atom s) :
    ∃ Y, (∀ m, (level t n).K + 23 ≤ m →
      Elixir.STTDescrProofsTest.«key_type/2» (D m) (Term.list atoms) (Term.list kinds) = .ok (.map Y)) ∧
      DE (level t n).E (.map Y) := by
  cases atoms with
  | nil =>
    have base : DE (level t n).E (.map []) :=
      Or.inr ⟨[], rfl, fun q h => by simp [mapLookup] at h, fun name w h => by simp [mapLookup] at h⟩
    obtain ⟨Y, rY, dY⟩ := kinds_type_runU kinds hk [] base
    exact ⟨Y, fun m hm => by
      simpa [Elixir.STTDescrProofsTest.«key_type/2», Elixir.Module.Types.Descr.«none/0», Term.list] using rY m hm, dY⟩
  | cons a rest =>
    let S := mapPutAll [] ((a :: rest).map (·, Term.nil))
    have hS : ∀ q, (mapLookup S q).isSome = Bool.true ↔ q ∈ a :: rest := by
      intro q
      have := lookup_nil_pairs (a :: rest).reverse (fun x mx => ha x (List.mem_reverse.mp mx)) q
      rw [List.mem_reverse] at this
      have nil : mapLookup ([] : List (Term × Term)) q = none := rfl
      simp only [S]
      rw [mapLookup_mapPutAll, ← List.map_reverse, nil, Option.or_none, this]
    have set : Lynx.Sets.elements? (.map S) = some S := by
      simp only [Lynx.Sets.elements?, List.all_eq_true]
      rw [ite_eq_left_iff.mpr fun h => absurd ?_ h]
      intro e me
      rcases mem_mapPutAll (mem_of_mem_mapEntries me) with h | ⟨p, mp, he⟩
      · cases h
      · obtain ⟨b, -, rfl⟩ := List.mem_map.mp mp
        rw [he]
    have base : DE (level t n).E (.map [(.atom "atom", .tuple #[.atom "union", .map S])]) :=
      single_de (by simp [names]) (Or.inr (Or.inl ⟨rfl, ⟨Bool.true, S, rfl, set⟩, a, by
        simp [amemV, (hS a).mpr List.mem_cons_self]⟩))
    obtain ⟨Y, rY, dY⟩ := kinds_type_runU kinds hk _ base
    refine ⟨Y, fun m hm => ?_, dY⟩
    have pl : Term.properList? (Term.cons a (Term.list rest)) = some (a :: rest) := Term.properList?_list (a :: rest)
    have rY := rY m hm
    simp only [Term.list] at pl rY ⊢
    simp [Elixir.STTDescrProofsTest.«key_type/2», Elixir.Module.Types.Descr.«atom/1»,
      Elixir.Module.Types.Descr.«atom_new/1», Erlang.erlang.«is_list/1», Erlang.sets.«from_list/2»,
      Erlang.sets.«from_list/1», pl]
    exact rY

/-- The domain keys step of a field of a key type, at every call depth. -/
theorem dom_stepU {Y : List (Term × Term)} (hY : DE (level t n).E (.map Y)) {name : String} {x : Term}
    (hx : mapLookup Y (.atom name) = some x) (acc : List Term) :
    ∃ pre, ∀ m, (level t n).K + 23 ≤ m →
      Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4» (D m) (.map Y) (.atom name) x (Term.list acc) =
        .ok (Term.list (pre ++ acc)) := by
  have sY := de_map hY
  obtain ⟨name', mn, e⟩ := sY.keys (.atom name) (by rw [hx]; rfl)
  obtain rfl : name = name' := Term.atom.inj e
  have fx := sY.fields name x hx
  obtain ⟨dF, -⟩ := field_de hY hx
  have emp := fun m (hm : (level t n).K + 23 ≤ m) => next_empty dF hm
  generalize bp (∀ v : PN t n, ¬denD (.map [(.atom name, x)]) v) = b at emp
  simp only [names, List.mem_cons, List.not_mem_nil, or_false] at mn
  rcases mn with rfl | rfl | rfl | rfl | rfl | rfl
  · -- bitmap
    obtain ⟨b, rfl, -, -⟩ := fieldC_bitmap fx
    obtain ⟨pre, run, -⟩ := bitmap_keys b acc
    exact ⟨pre, fun m hm => by
      simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso, run]⟩
  · -- atom
    obtain ⟨⟨pos, S, rfl, -⟩, -⟩ := fieldC_atom fx
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte] at emp
      cases b
      · exact ⟨[.atom "atom"], fun m hm => by
          simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso,
            emp m hm, boolAtom, Term.list]⟩
      · exact ⟨[], fun m hm => by
          simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso,
            emp m hm, boolAtom]⟩
    · exact ⟨[], fun m hm => by
        simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso]⟩
  · -- fun
    cases b
    · exact ⟨[.atom "fun"], fun m hm => by
        simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso,
          emp m hm, boolAtom, Term.list]⟩
    · exact ⟨[], fun m hm => by
        simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso,
          emp m hm, boolAtom]⟩
  · -- list
    cases hb : mapLookup Y (.atom "bitmap") with
    | none =>
      cases b
      · exact ⟨[.atom "list"], fun m hm => by
          simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso,
            emp m hm, boolAtom, Term.list, getMapKeys_single, hb]⟩
      · exact ⟨[], fun m hm => by
          simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso,
            emp m hm, boolAtom, getMapKeys_single, hb]⟩
    | some x' =>
      obtain ⟨bb, rfl, -, -⟩ := fieldC_bitmap (sY.fields _ _ hb)
      have a2 : Erlang.erlang.«band/2» (.integer (bb : Int)) (.integer 4) =
          .ok (.integer (Int.ofNat (bb &&& 2 ^ 2))) := band_nat bb 4
      have n2 := ne_bit bb 2
      have i2 : (if bb &&& 4 = 0 then Term.atom "false" else Term.atom "true") = boolAtom (bb.testBit 2) := by
        have := testBit_and_pow bb 2
        cases h : bb.testBit 2 <;> simp_all [boolAtom]
      cases tb : bb.testBit 2
      · cases b
        · exact ⟨[.atom "list"], fun m hm => by
            simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso,
              emp m hm, boolAtom, Term.list, getMapKeys_single, hb, a2, i2, tb]⟩
        · exact ⟨[], fun m hm => by
            simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso,
              emp m hm, boolAtom, getMapKeys_single, hb, a2, i2, tb]⟩
      · exact ⟨[], fun m hm => by
          simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso,
            getMapKeys_single, hb, a2, i2, tb, boolAtom]⟩
  · -- tuple
    cases b
    · exact ⟨[.atom "tuple"], fun m hm => by
        simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso,
          emp m hm, boolAtom, Term.list]⟩
    · exact ⟨[], fun m hm => by
        simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso,
          emp m hm, boolAtom]⟩
  · -- map
    cases b
    · exact ⟨[.atom "map"], fun m hm => by
        simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso,
          emp m hm, boolAtom, Term.list]⟩
    · exact ⟨[], fun m hm => by
        simp [Elixir.Module.Types.Descr.«-to_domain_keys/1-fun-0-/4», Erlang.erlang.«==/2», Lynx.Except.andAlso,
          emp m hm, boolAtom]⟩

/-- `maps:fold/3` of the domain keys step over fields of a key type, at every call depth. -/
theorem dom_foldU {Y : List (Term × Term)} (hY : DE (level t n).E (.map Y)) :
    ∀ (es : List (Term × Term)), (∀ e ∈ es, mapLookup Y e.1 = some e.2) → ∀ acc : List Term,
      ∃ out, ∀ m, (level t n).K + 23 ≤ m → es.foldlM (fun acc e => Lynx.Dispatcher.pure (D (m + 1))
          (.function false "Elixir.Module.Types.Descr" "-to_domain_keys/1-fun-0-" 3 #[.map Y]) #[e.1, e.2, acc])
          (Term.list acc) = .ok (Term.list (out ++ acc))
  | [], _, acc => ⟨[], fun _ _ => rfl⟩
  | (k, x) :: es, hes, acc => by
    have hk := hes _ List.mem_cons_self
    obtain ⟨name, -, rfl⟩ := (de_map hY).keys k (by rw [hk]; rfl)
    obtain ⟨pre, run⟩ := dom_stepU hY hk acc
    obtain ⟨out, run'⟩ := dom_foldU hY es (fun e me => hes e (List.mem_cons_of_mem _ me)) (pre ++ acc)
    refine ⟨out ++ pre, fun m hm => ?_⟩
    simp only [List.foldlM_cons]
    rw [Erlang.program.«Elixir.Module.Types.Descr:-to_domain_keys/1-fun-0-/3».pure, run m hm]
    simpa using run' m hm

/-- `to_domain_keys/1` on a static key type, at every call depth. -/
theorem dom_keysU {Y : List (Term × Term)} (hY : DE (level t n).E (.map Y)) :
    ∃ ds, ∀ m, (level t n).K + 23 ≤ m →
      Elixir.Module.Types.Descr.«to_domain_keys/1» (D (m + 1)) (.map Y) = .ok (Term.list ds) := by
  obtain ⟨out, run⟩ := dom_foldU hY (mapEntries Y) (fun e me => mapLookup_of_mem_mapEntries me) []
  refine ⟨out, fun m hm => ?_⟩
  rw [Elixir.Module.Types.Descr.«to_domain_keys/1».eq_def]
  simp only [getMapKeys_single, (de_map hY).static, Option.toList_none]
  simpa [Erlang.maps.«fold/3», Term.list] using run m hm

/-- `map_split_keys_and_domains/1` on a static key type, at every call depth. -/
theorem split_mapU {Y : List (Term × Term)} (hY : DE (level t n).E (.map Y)) :
    ∃ rs neg ds, ∀ m, (level t n).K + 23 ≤ m →
      Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) (.map Y) = .ok (splitT rs neg ds) := by
  obtain ⟨ds, rd⟩ := dom_keysU hY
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
  obtain ⟨Y, rY, dY⟩ := key_type_runU (t := .nil) (n := 0) atoms kinds ha hk
  obtain ⟨rs, neg, ds, rS⟩ := split_mapU dY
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
