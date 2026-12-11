module

public import Erlang.program
public import ValidTypesBase

@[expose] public section

-- Valid types hold a non-empty bitmap and atom types of version 2 sets.
namespace Elixir.STTDescrProofsTest
open Lynx Lynx.Term

/-- A binding after putting a key is the new binding, an old one, or an old key exactly equal to the
put key, now bound to the new value. -/
theorem mem_mapPut_cases {e : Term × Term} {key value : Term} {entries : List (Term × Term)}
    (h : e ∈ mapPut key value entries) :
    e = (key, value) ∨ e ∈ entries ∨
      (∃ w, (e.1, w) ∈ entries) ∧ compareExact (fuel key e.1) key e.1 = .eq ∧ e.2 = value := by
  induction entries with
  | nil => simp only [mapPut, List.mem_singleton] at h; exact .inl h
  | cons head rest ih =>
    simp only [mapPut] at h
    split at h
    · rename_i hit
      rcases List.mem_cons.mp h with rfl | h
      · exact .inr (.inr ⟨⟨head.2, List.mem_cons_self⟩, by simpa using hit, rfl⟩)
      · exact .inr (.inl (List.mem_cons_of_mem _ h))
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr (.inl List.mem_cons_self)
      · rcases ih h with h | h | ⟨⟨w, hw⟩, c, v⟩
        · exact .inl h
        · exact .inr (.inl (List.mem_cons_of_mem _ h))
        · exact .inr (.inr ⟨⟨w, List.mem_cons_of_mem _ hw⟩, c, v⟩)

/-- A binding of entries with a pair added after them is that pair or one of the entries. -/
theorem mem_put_seen {e p : Term × Term} {S : List (Term × Term)} : e ∈ S ++ [p] ↔ e = p ∨ e ∈ S := by
  simp [or_comm]

/-- Putting a key the entries do not bind adds it after them, with freshness as the `is_map_key/2` checks of
seen sets give it. -/
theorem mapPut_fresh {key value : Term} {entries : List (Term × Term)}
    (fresh : entries.any (fun e => decide (compareExact (fuel key e.1) key e.1 = .eq)) = Bool.false) :
    mapPut key value entries = entries ++ [(key, value)] := by
  induction entries with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at fresh
    simp only [mapPut, equalExact_eq_decide, fresh.1, ih fresh.2, Bool.false_eq_true, ite_false, List.cons_append]

/-- `mapPut_fresh`, with freshness as a failed lookup. -/
theorem mapPut_of_lookup_none {key value : Term} {entries : List (Term × Term)}
    (h : mapLookup entries key = none) : mapPut key value entries = entries ++ [(key, value)] := by
  apply mapPut_fresh
  simp only [mapLookup, Option.map_eq_none_iff, List.find?_eq_none, equalExact_eq_decide] at h
  simpa [List.any_eq_false] using h

/-! Valid types: every field is a non-empty bitmap or an atom type. -/

/-- Atom sets hold [] for each element, so they are version 2 sets. -/
theorem atom_keys_set (S : List (Term × Term))
    (atoms : «atom_keys?/1» (Term.list ((mapEntries S).map fun e => .tuple #[e.1, e.2])) =
      .ok Term.true) : Lynx.Sets.elements? (.map S) = some S := by
  have empty : ∀ es : List (Term × Term),
      «atom_keys?/1» (Term.list (es.map fun e => .tuple #[e.1, e.2])) = .ok Term.true →
      es.all (fun entry => entry.2 matches .nil) := by
    intro es
    induction es with
    | nil => intro _; rfl
    | cons e rest ih =>
      intro valid
      obtain ⟨k₀, w₀⟩ := e
      rw [«atom_keys?/1».eq_def] at valid
      split at valid
      · rename_i atom tail heq
        simp at heq
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
        simp [Lynx.Except.andAlso_eq_true] at valid
        simp [ih valid.2]
      · rename_i heq; simp at heq
      · simp at valid
  simp only [Lynx.Sets.elements?]
  exact ite_eq_left (empty _ atoms)

/-- Every field of a valid type is a bitmap or an atom field. -/
theorem valid_fields (es : List (Term × Term))
    (valid : «valid_fields?/1» (Term.list (es.map fun e => .tuple #[e.1, e.2])) = .ok Term.true) :
    ∀ p ∈ es, (p.1 = .atom "bitmap" ∧ ∃ b : Nat, p.2 = .integer b ∧ 1 ≤ b ∧ b ≤ 255) ∨
      (p.1 = .atom "atom" ∧ AtomField p.2 ∧ ∀ S, p.2 = .tuple #[.atom "union", .map S] → S ≠ []) := by
  induction es with
  | nil => simp
  | cons e rest ih =>
    obtain ⟨k, w⟩ := e
    have head : ((k = .atom "bitmap" ∧ ∃ b : Nat, w = .integer b ∧ 1 ≤ b ∧ b ≤ 255) ∨
        (k = .atom "atom" ∧ AtomField w ∧ ∀ S, w = .tuple #[.atom "union", .map S] → S ≠ [])) ∧
        «valid_fields?/1» (Term.list (rest.map fun e => .tuple #[e.1, e.2])) = .ok Term.true := by
      rw [«valid_fields?/1».eq_def] at valid
      split at valid
      · rename_i bits fields heq
        simp at heq
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
        simp [Lynx.Except.andAlso_eq_true] at valid
        cases w <;> simp [Erlang.erlang.«is_integer/1»] at valid
        rename_i n
        obtain ⟨⟨low, high⟩, tail⟩ := valid
        exact ⟨Or.inl ⟨rfl, n.toNat, by rw [Int.toNat_of_nonneg (by omega)], by omega, by omega⟩, tail⟩
      · rename_i set fields heq
        simp at heq
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
        simp [Lynx.Except.andAlso_eq_true] at valid
        cases set <;> simp [«atoms?/1»] at valid
        rename_i S
        refine ⟨Or.inr ⟨rfl, ⟨true, S, rfl, atom_keys_set S valid.1.1⟩, fun S' e => ?_⟩, valid.2⟩
        simp at e
        subst e
        rintro rfl
        simp [Erlang.erlang.«map_size/1»] at valid
      · rename_i set fields heq
        simp at heq
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
        simp [Lynx.Except.andAlso_eq_true] at valid
        cases set <;> simp [«atoms?/1»] at valid
        rename_i S
        exact ⟨Or.inr ⟨rfl, ⟨false, S, rfl, atom_keys_set S valid.1⟩, fun S' e => by simp at e⟩, valid.2⟩
      · rename_i heq
        simp at heq
      · simp at valid
    intro p member
    rcases List.mem_cons.mp member with rfl | member
    · exact head.1
    · exact ih head.2 p member

theorem lookup_found (E : List (Term × Term)) (q w : Term) (lookup : mapLookup E q = some w) :
    ∃ p ∈ E, compareExact (fuel q p.1) q p.1 = .eq ∧ p.2 = w := by
  simp only [mapLookup, Option.map_eq_some_iff, equalExact_eq_decide] at lookup
  obtain ⟨p, hp, rfl⟩ := lookup
  exact ⟨p, List.mem_of_find?_eq_some hp, by simpa using List.find?_some hp, rfl⟩

theorem valid_of (X : List (Term × Term)) (valid : «valid?/1» (.map X) = .ok Term.true) : Valid X := by
  simp only [«valid?/1», Erlang.maps.«to_list/1», Lynx.Except.ok_bind] at valid
  have each := valid_fields (mapEntries X) valid
  have entry (q w : Term) (lookup : mapLookup X q = some w) :
      ∃ p ∈ mapEntries X, compareExact (fuel q p.1) q p.1 = .eq ∧ p.2 = w :=
    lookup_found _ q w (by rw [mapLookup_mapEntries]; exact lookup)
  refine ⟨fun q some => ?_, fun w lookup => ?_, fun w lookup => ?_, fun S lookup => ?_⟩
  · obtain ⟨w, lookup⟩ := Option.isSome_iff_exists.mp some
    obtain ⟨p, mp, qp, -⟩ := entry q w lookup
    rcases each p mp with ⟨key, -⟩ | ⟨key, -⟩ <;> rw [key] at qp <;> simp at qp <;> simp [qp]
  · obtain ⟨p, mp, qp, rfl⟩ := entry _ w lookup
    rcases each p mp with ⟨key, field⟩ | ⟨key, -⟩
    · exact field
    · rw [key] at qp; simp at qp
  · obtain ⟨p, mp, qp, rfl⟩ := entry _ w lookup
    rcases each p mp with ⟨key, -⟩ | ⟨key, field, -⟩
    · rw [key] at qp; simp at qp
    · exact field
  · obtain ⟨p, mp, qp, e⟩ := entry _ _ lookup
    rcases each p mp with ⟨key, -⟩ | ⟨key, -, union⟩
    · rw [key] at qp; simp at qp
    · exact union S e

theorem valid_map (descr : Term) (valid : «valid?/1» descr = .ok Term.true) :
    ∃ X, descr = .map X ∧ Valid X := by
  cases descr <;> simp [«valid?/1»] at valid
  exact ⟨_, rfl, valid_of _ (by simpa [«valid?/1»] using valid)⟩

end Elixir.STTDescrProofsTest

-- Unions merge fields with maps:merge_with/3.

-- Intersections intersect fields with maps:intersect_with/3 and drop empty ones.

-- Differences fold over the fields of the right type and drop empty ones.

-- The empty type is the empty map, and intersecting with it empties a type.
namespace Elixir.STTDescrProofsTest
open Lynx Lynx.Term

/-- Intersecting a map of fields with the empty type keeps no field. -/
theorem symmetrical_none (d : Dispatcher) (X : List (Term × Term)) :
    Elixir.Module.Types.Descr.«symmetrical_intersection/3» d (.map X) (.map [])
      (.function false "Elixir.Module.Types.Descr" "bare_intersection" 3 #[]) = .ok (.map []) := by
  obtain ⟨I, runI, lookI⟩ := Erlang.maps.intersect_with_lookup d false "Elixir.Module.Types.Descr"
    "bare_intersection" #[] X [] (fun _ _ _ => .nil) (by intro e _ y hy; simp [mapLookup] at hy)
  obtain rfl : I = [] := nil_of_lookup_none I fun q => by
    rw [lookI]
    cases (mapEntries X).find? (fun e => decide (compareExact (fuel q e.1) q e.1 = .eq)) <;> simp [mapLookup]
  obtain ⟨out, runO, lookO⟩ := Erlang.maps.filter_lookup d false "Elixir.Module.Types.Descr"
    "-symmetrical_intersection/3-fun-0-" #[] [] kept (by intro e member; simp at member)
  obtain rfl : out = [] := nil_of_lookup_none out fun q => by rw [lookO]; simp
  unfold Elixir.Module.Types.Descr.«symmetrical_intersection/3»
  simp [runI, runO]

/-- The intersection of a static type with the empty type is empty, whatever its fields hold. -/
theorem intersection_none_static (depth : Nat) (X : List (Term × Term))
    (static : mapLookup X (.atom "dynamic") = Option.none) :
    Elixir.Module.Types.Descr.«bare_intersection/2»
      (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) (.map X) (.map []) = .ok (.map []) := by
  have absent : mapLookup ([] : List (Term × Term)) (.atom "dynamic") = Option.none := rfl
  unfold Elixir.Module.Types.Descr.«bare_intersection/2»
  simp [getMapKeys_single, static, absent, symmetrical_none]

/-- The intersection of a gradual type with the empty type is empty, when its dynamic
part is the top type or a map of fields. -/
theorem intersection_none_dynamic (depth : Nat) (X : List (Term × Term)) (Dy : Term)
    (dynamic : mapLookup X (.atom "dynamic") = some Dy)
    (inner : Dy = .atom "term" ∨ ∃ Y, Dy = .map Y) :
    Elixir.Module.Types.Descr.«bare_intersection/2»
      (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) (.map X) (.map []) = .ok (.map []) := by
  have part : Elixir.Module.Types.Descr.«bare_intersection/3»
      (Dispatcher.ofTable Erlang.program.fun_table depth) (.atom "dynamic") Dy (.map []) =
        .ok (.integer 0) := by
    simp only [Elixir.Module.Types.Descr.«bare_intersection/3»]
    unfold Elixir.Module.Types.Descr.«dynamic_intersection/3»
    rcases inner with rfl | ⟨Y, rfl⟩
    · simp [Erlang.erlang.«==/2»]
    · simp [symmetrical_none, Erlang.erlang.«==/2»]
  obtain ⟨I, runI, lookI⟩ := Erlang.maps.intersect_with_lookup
    (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) false "Elixir.Module.Types.Descr"
    "bare_intersection" #[] X [(.atom "dynamic", .map [])] (fun _ _ _ => .integer 0) (by
      intro e me y hy
      simp [mapLookup] at hy
      obtain ⟨key, rfl⟩ := hy
      have hx := mapLookup_of_mem_mapEntries me
      rw [key, dynamic] at hx
      cases hx
      rw [Erlang.program.«Elixir.Module.Types.Descr:bare_intersection/3».pure, key, part])
  have zero : ∀ e ∈ mapEntries I, e.2 = .integer 0 := by
    intro e me
    have hx := mapLookup_of_mem_mapEntries me
    rw [lookI] at hx
    split at hx
    · simp at hx
      exact hx.2.symm
    · cases hx
  obtain ⟨out, runO, lookO⟩ := Erlang.maps.filter_lookup
    (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) false "Elixir.Module.Types.Descr"
    "-symmetrical_intersection/3-fun-0-" #[] I kept (by
      intro e _
      rw [Erlang.program.«Elixir.Module.Types.Descr:-symmetrical_intersection/3-fun-0-/2».pure, keep_field])
  obtain rfl : out = [] := nil_of_lookup_none out fun q => by
    rw [lookO]
    cases found : (mapEntries I).find? (fun e => decide (compareExact (fuel q e.1) q e.1 = .eq)) with
    | none => rfl
    | some e => simp [kept, zero e (List.mem_of_find?_eq_some found)]
  have absent : mapLookup ([] : List (Term × Term)) (.atom "dynamic") = Option.none := rfl
  unfold Elixir.Module.Types.Descr.«bare_intersection/2»
  simp [getMapKeys_single, dynamic, absent, Erlang.maps.«put/3»]
  unfold Elixir.Module.Types.Descr.«symmetrical_intersection/3»
  simp [runI, runO]

/-- The empty type is empty. -/
theorem empty_none (d : Dispatcher) :
    Elixir.Module.Types.Descr.«empty?/1» d (.map []) = .ok Term.true := by
  simp only [Elixir.Module.Types.Descr.«empty?/1»]
  rw [Elixir.Module.Types.Descr.«empty_seen?/2».eq_def]
  simp [getMapKeys_single, mapLookup, Erlang.erlang.«==/2», Term.true]

end Elixir.STTDescrProofsTest

-- A function type and its negation hold the same BDDs for each arity, whose
-- differences are bottom, so their intersection drops every arity.
namespace Elixir.STTDescrProofsTest
open Lynx Lynx.Term

/-- A BDD without its own copy is bottom. -/
theorem bdd_difference_self (b : Term) :
    Elixir.Module.Types.Descr.«bdd_difference/2» b b = .ok (.atom "bdd_bot") := by
  unfold Elixir.Module.Types.Descr.«bdd_difference/2»
  simp [Erlang.erlang.«=:=/2»]

/-- Each step of `fun_repr_difference/2` removes an arity whose BDD the accumulator holds as is. -/
theorem repr_step (acc : List (Term × Term)) (key bdd : Term)
    (same : ∀ v, mapLookup acc key = some v → v = bdd) :
    ∃ next, Elixir.Module.Types.Descr.«-fun_repr_difference/2-fun-0-/3» key bdd (.map acc) = .ok (.map next) ∧
      (∀ q, compareExact (fuel q key) q key ≠ .eq → mapLookup next q = mapLookup acc q) ∧
      (∀ q, compareExact (fuel q key) q key = .eq → mapLookup next q = Option.none) := by
  unfold Elixir.Module.Types.Descr.«-fun_repr_difference/2-fun-0-/3»
  cases found : mapLookup acc key with
  | none =>
    refine ⟨acc, by simp [getMapKeys_single, found], fun q _ => rfl, fun q eq => ?_⟩
    rw [mapLookup_congr eq]; exact found
  | some v =>
    obtain rfl := same v found
    refine ⟨acc.filter fun e => !decide (compareExact (fuel key e.1) key e.1 = .eq), ?_, fun q ne => ?_, fun q eq => ?_⟩
    · simp [getMapKeys_single, found, bdd_difference_self, isMember, Erlang.maps.«remove/2»]
    · rw [mapLookup_remove]; simp [ne]
    · rw [mapLookup_remove]; simp [eq]

/-- Folding `fun_repr_difference/2` over arities whose BDDs the accumulator holds as is
removes them. -/
theorem repr_fold (n : Nat) (es acc : List (Term × Term))
    (distinct : es.Pairwise (fun a b => compareExact (fuel a.1 b.1) a.1 b.1 ≠ .eq))
    (same : ∀ e ∈ es, ∀ v, mapLookup acc e.1 = some v → v = e.2) :
    ∃ M, es.foldlM (fun acc entry =>
        (Dispatch.dispatch (Dispatcher.ofTable Erlang.program.fun_table n)
          (.function false "Elixir.Module.Types.Descr" "-fun_repr_difference/2-fun-0-" 3 #[])
          #[entry.1, entry.2, acc] : Except Exception Term)) (.map acc) = .ok (.map M) ∧
      ∀ q, mapLookup M q =
        match es.find? (fun e => decide (compareExact (fuel q e.1) q e.1 = .eq)) with
        | some _ => Option.none
        | none => mapLookup acc q := by
  induction es generalizing acc with
  | nil => exact ⟨acc, rfl, fun q => rfl⟩
  | cons e rest ih =>
    have apart := List.pairwise_cons.mp distinct
    obtain ⟨next, run₁, other, gone⟩ := repr_step acc e.1 e.2 (same e (List.mem_cons_self ..))
    have step : (Dispatch.dispatch (Dispatcher.ofTable Erlang.program.fun_table n)
        (.function false "Elixir.Module.Types.Descr" "-fun_repr_difference/2-fun-0-" 3 #[])
        #[e.1, e.2, .map acc] : Except Exception Term) = .ok (.map next) := by
      rw [dispatch_except, Erlang.program.«Elixir.Module.Types.Descr:-fun_repr_difference/2-fun-0-/3».pure, run₁]
    obtain ⟨M, run, look⟩ := ih next apart.2 (by
      intro e' member v found
      rw [other e'.1 (fun s => apart.1 e' member (Lynx.Term.compareExact_eq_symm s))] at found
      exact same e' (List.mem_cons_of_mem _ member) v found)
    refine ⟨M, by simp only [List.foldlM_cons, step, Lynx.Except.ok_bind]; exact run, fun q => ?_⟩
    rw [look q]
    by_cases s : compareExact (fuel q e.1) q e.1 = .eq
    · have absent : rest.find? (fun p => decide (compareExact (fuel q p.1) q p.1 = .eq)) = Option.none := by
        rw [List.find?_eq_none]
        intro p member hit
        exact apart.1 p member
          (Lynx.Term.compareExact_eq_trans (Lynx.Term.compareExact_eq_symm s) (of_decide_eq_true hit))
      simp only [absent, List.find?_cons, s, decide_true]
      exact gone q s
    · simp only [List.find?_cons, s, decide_false]
      cases rest.find? (fun p => decide (compareExact (fuel q p.1) q p.1 = .eq)) with
      | none => exact other q s
      | some _ => rfl

/-- The difference of a map of arities to BDDs with a map of the same lookups is empty. -/
theorem repr_cancel (n : Nat) (R M : List (Term × Term)) (lookups : ∀ q, mapLookup M q = mapLookup R q) :
    Elixir.Module.Types.Descr.«fun_repr_difference/2» (Dispatcher.ofTable Erlang.program.fun_table n)
      (.map R) (.map M) = .ok (.map []) := by
  obtain ⟨D, run, look⟩ := repr_fold n (mapEntries M) R (mapEntries_distinct M) (by
    intro e member v found
    rw [← lookups, mapLookup_of_mem_mapEntries member] at found
    exact (Option.some.inj found).symm)
  obtain rfl : D = [] := nil_of_lookup_none D fun q => by
    rw [look q]
    cases hit : (mapEntries M).find? (fun e => decide (compareExact (fuel q e.1) q e.1 = .eq)) with
    | some _ => rfl
    | none =>
      have : mapLookup (mapEntries M) q = Option.none := by simp [mapLookup, hit]
      rw [mapLookup_mapEntries, lookups] at this
      exact this
  simp only [Elixir.Module.Types.Descr.«fun_repr_difference/2», Erlang.maps.«fold/3»]
  simpa using run

/-- A function type does not intersect its negation. -/
theorem fun_negation (n : Nat) (w : Term) (field : FunField w) :
    ∃ y, Elixir.Module.Types.Descr.«fun_difference/2» (Dispatcher.ofTable Erlang.program.fun_table n)
        (.tuple #[.atom "negation", .map []]) w = .ok y ∧
      (y = .integer 0 ∨ ∀ m, Elixir.Module.Types.Descr.«fun_intersection/2»
        (Dispatcher.ofTable Erlang.program.fun_table m) w y = .ok (.integer 0)) := by
  obtain ⟨pos, R, rfl⟩ := field
  cases pos with
  | true =>
    obtain ⟨out, merge, look⟩ := Erlang.maps.merge_with_lookup (Dispatcher.ofTable Erlang.program.fun_table n) false
      "Elixir.Module.Types.Descr" "-fun_repr_union/2-fun-0-" #[] [] R (fun _ _ _ => .nil)
      (by intro e _ v found; simp [mapLookup] at found)
    have same : ∀ q, mapLookup out q = mapLookup R q := by
      intro q
      rw [look q, ← mapLookup_mapEntries R]
      simp only [mapLookup, equalExact_eq_decide]
      cases (mapEntries R).find? (fun e => decide (compareExact (fuel q e.1) q e.1 = .eq)) <;> simp
    refine ⟨.tuple #[.atom "negation", .map out], ?_, Or.inr fun m => ?_⟩
    · simp [Elixir.Module.Types.Descr.«fun_difference/2», Elixir.Module.Types.Descr.«fun_repr_union/2»,
        Elixir.Module.Types.Descr.«symmetrical_merge/3», merge, Erlang.erlang.«==/2», Lynx.Except.andAlso]
    · simp [Elixir.Module.Types.Descr.«fun_intersection/2», repr_cancel m R out same, Erlang.erlang.«==/2»,
        Erlang.erlang.«map_size/1», Lynx.Except.andAlso]
  | false =>
    have keep : Elixir.Module.Types.Descr.«fun_repr_difference/2» (Dispatcher.ofTable Erlang.program.fun_table n)
        (.map R) (.map []) = .ok (.map R) := by
      simp [Elixir.Module.Types.Descr.«fun_repr_difference/2», Erlang.maps.«fold/3»]
    by_cases empty : ((R.map Prod.fst).eraseDupsBy (fun a b => decide (compareExact (fuel a b) a b = .eq))).length = 0
    · refine ⟨.integer 0, ?_, Or.inl rfl⟩
      simp [Elixir.Module.Types.Descr.«fun_difference/2», keep, Erlang.erlang.«==/2»,
        Erlang.erlang.«map_size/1», Lynx.Except.andAlso, empty]
    · refine ⟨.tuple #[.atom "union", .map R], ?_, Or.inr fun m => ?_⟩
      · simp [Elixir.Module.Types.Descr.«fun_difference/2», keep, Erlang.erlang.«==/2»,
          Erlang.erlang.«map_size/1», Lynx.Except.andAlso, empty]
      · simp [Elixir.Module.Types.Descr.«fun_intersection/2», repr_cancel m R R (fun _ => rfl),
          Erlang.erlang.«==/2», Erlang.erlang.«map_size/1», Lynx.Except.andAlso]

end Elixir.STTDescrProofsTest

-- Lazy BDDs ordered by their literals: unions, removals, intersections,
-- negations, and differences terminate and compute the propositional
-- connectives, so a BDD that no assignment of its literals satisfies has no line.
namespace Elixir.STTDescrProofsTest
open Lynx Lynx.Term

namespace BddProofs

open Classical in

/-! Unions. -/

theorem Split.head {a lit c u d : Term} (split : Split a lit c u d) : head a = some lit := by
  rcases split with ⟨h, rfl⟩ | ⟨rfl, ⟨k, x, y, rfl⟩, -⟩ <;> simp [BddProofs.head]

/-! Differences. -/

theorem closed_leaf_semI (d : Dispatcher) (f leaf : Term) (okI okL : Term → Prop) (sub : ∀ t, okI t → okL t)
    (P : (Term → Bool) → Prop) (resp : ∀ ρ, P ρ → Resp ρ) (hleaf : okL leaf) (lk : IsLeaf leaf)
    (hf : ∀ a, okI a → ∃ r, d.pure f #[a, leaf] = .ok r ∧ Bdd okL r ∧ ∀ ρ, P ρ → eval ρ r = (ρ a && ρ leaf)) :
    ∀ (ok : Term → Prop) (b : Term), Bdd ok b → (∀ t, ok t → okI t) →
      ∃ r, Elixir.Module.Types.Descr.«bdd_closed_leaf_intersection/3» d b leaf f = .ok r ∧ Bdd okL r ∧
        ∀ ρ, P ρ → eval ρ r = (eval ρ b && ρ leaf) := fun ok b wb lits =>
  let ⟨r, run, rest⟩ := closed_leaf_semF (fun _ : Unit => True) (fun _ => d) f leaf okI okL sub P resp hleaf lk
    (fun a ha => let ⟨r, run, rest⟩ := hf a ha; ⟨r, fun _ _ => run, rest⟩) ok b wb lits
  ⟨r, run () trivial, rest⟩

theorem closed_leaf_sem (d : Dispatcher) (f leaf : Term) (okL : Term → Prop) (P : (Term → Bool) → Prop)
    (resp : ∀ ρ, P ρ → Resp ρ) (hleaf : okL leaf) (lk : IsLeaf leaf)
    (hf : ∀ a, okL a → ∃ r, d.pure f #[a, leaf] = .ok r ∧ Bdd okL r ∧ ∀ ρ, P ρ → eval ρ r = (ρ a && ρ leaf)) :
    ∀ (ok : Term → Prop) (b : Term), Bdd ok b → (∀ t, ok t → okL t) →
      ∃ r, Elixir.Module.Types.Descr.«bdd_closed_leaf_intersection/3» d b leaf f = .ok r ∧ Bdd okL r ∧
        ∀ ρ, P ρ → eval ρ r = (eval ρ b && ρ leaf) :=
  closed_leaf_semI d f leaf okL okL (fun _ h => h) P resp hleaf lk hf

end BddProofs

end Elixir.STTDescrProofsTest

-- Tuple types are the top tuple literal or ordered BDDs of other tuple literals,
-- whose elements are types of bitmaps, atoms, tuples, and lists. Lines of
-- tuples intersect these elements, which stay such types, and what remains
-- of a tuple type and its negation has no line, except for the empty tuple,
-- whose negation holds tuples of other sizes.
namespace Elixir.STTDescrProofsTest
open Lynx Lynx.Term

open BddProofs

/-! Call depth: computations whose result does not depend on it, once it is deep enough. -/

/-- Flat element types: valid types of bitmaps and atoms. -/
abbrev Elem (X : List (Term × Term)) : Prop := Valid X

def ElemTerm (e : Term) : Prop := e = .atom "term" ∨ ∃ X, e = .map X ∧ Elem X

theorem Elem.static {X : List (Term × Term)} (valid : Elem X) : mapLookup X (.atom "dynamic") = Option.none := by
  cases h : mapLookup X (.atom "dynamic") with
  | none => rfl
  | some w =>
    rcases valid.keys _ (by rw [h]; rfl) with bad | bad <;> simp only [Term.atom.injEq] at bad <;>
      exact absurd bad (by decide)

/-- The shape of a field of an element type. -/
def ElemField (q w : Term) : Prop :=
  (q = .atom "bitmap" ∧ ∃ b : Nat, w = .integer b ∧ 1 ≤ b ∧ b ≤ 255) ∨
    (q = .atom "atom" ∧ AtomField w ∧ ∀ S, w = .tuple #[.atom "union", .map S] → S ≠ [])

theorem Elem.field {X : List (Term × Term)} (valid : Elem X) {q w : Term} (h : mapLookup X q = some w) :
    ElemField q w := by
  rcases valid.keys q (by simp [h]) with rfl | rfl
  · exact Or.inl ⟨rfl, valid.bitmap w h⟩
  · exact Or.inr ⟨rfl, valid.atom w h, fun S e => valid.atomUnion S (e ▸ h)⟩

/-! Walking the lines of map, tuple, and list BDDs. -/

/-- Unsatisfiable tuple BDDs have no line, whatever the elements of their literals. -/
theorem tuple_bdd_empty_unsat (ops : ElemOk E K) {m : Nat} (hm : K + 1 ≤ m) {ok : Term → Prop} {r : Term}
    (wr : Bdd ok r) (lits : ∀ t, ok t → TupleLit E t) (unsat : Unsat r) :
    ∀ pos negs seen, TuplePos E pos →
      Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "tuple") pos negs r (.atom "bdd_top") seen =
        .ok (.atom "true") := by
  intro pos negs seen hp
  refine lines_empty_unsat (D m) (.atom "tuple") seen (TuplePos E) (TupleLit E) (fun p t hp ht => ?_) wr lits unsat
    pos negs hp
  simp only [Elixir.Module.Types.Descr.«bdd_line_intersection/4»]
  rcases line_ok ops hp ht with line | ⟨p', hp', line⟩
  · exact Or.inl (line m seen hm)
  · refine Or.inr ⟨p', hp', ?_, line m seen hm⟩
    obtain ⟨_, _, rfl, _⟩ := hp'
    exact ⟨_, _, rfl⟩

/-- Empty list BDDs are empty. -/
theorem list_empty_bot (dsp : Dispatcher) (S : List (Term × Term)) :
    Elixir.Module.Types.Descr.«list_empty?/2» dsp (.atom "bdd_bot") (.map S) = .ok (.atom "true") := by
  unfold Elixir.Module.Types.Descr.«list_empty?/2»
  exact bdd_empty_of _ _ _ S _ rfl fun _ => by unfold Elixir.Module.Types.Descr.«bdd_lines_empty?/6»; rfl

/-! Reading the tuple specification. -/

theorem any_bdd_spec : ∀ (n : Nat) (b lower : Term), sizeOf b ≤ n → «any_bdd?/2» b lower = .ok Term.true →
    Bdd (fun t => Term.compare (Term.fuel lower t) lower t = .lt) b := by
  intro n
  induction n with
  | zero => intro b _ size; cases b <;> simp at size <;> omega
  | succ n ih =>
    intro b lower size h
    unfold «any_bdd?/2» at h
    split at h
    · exact Bdd.top
    · exact Bdd.bot
    · rename_i key _ _
      simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
      cases key <;> simp [Erlang.erlang.«is_integer/1»] at h
      exact Bdd.leaf_iff.mpr (Lynx.Term.compare_lt_of_gt (by simpa [Erlang.erlang.«>/2»] using h))
    · rename_i hash key x y c u d
      simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
      obtain ⟨⟨⟨⟨⟨ih₁, ik⟩, gt⟩, hc⟩, hu⟩, hd⟩ := h
      cases hash <;> simp [Erlang.erlang.«is_integer/1»] at ih₁
      cases key <;> simp [Erlang.erlang.«is_integer/1»] at ik
      rename_i h' k
      have lt : Term.compare (Term.fuel lower (.tuple #[.integer k, x, y])) lower (.tuple #[.integer k, x, y]) = .lt :=
        Lynx.Term.compare_lt_of_gt (by simpa [Erlang.erlang.«>/2»] using gt)
      obtain ⟨sc, su, sd⟩ := sizeOf_children (.integer h') (.tuple #[.integer k, x, y]) c u d
      have lift : ∀ t, Term.compare (Term.fuel (.tuple #[.integer k, x, y]) t) (.tuple #[.integer k, x, y]) t = .lt →
          Above (fun t => Term.compare (Term.fuel lower t) lower t = .lt) (.tuple #[.integer k, x, y]) t :=
        fun t ht => ⟨Lynx.Term.compare_lt_trans lt ht, ht⟩
      exact Bdd.node_iff.mpr ⟨⟨k, x, y, rfl⟩, lt,
        (ih c _ (by simp at size; omega) hc).mono lift, (ih u _ (by simp at size; omega) hu).mono lift,
        (ih d _ (by simp at size; omega) hd).mono lift⟩
    · simp [Term.true] at h

theorem canon_tuple {xs : Array Term} (c : Canonical (.tuple xs)) : ∀ x ∈ xs, Canonical x := by
  cases c; assumption

theorem canon_cons {a b : Term} (c : Canonical (.cons a b)) : Canonical a ∧ Canonical b := by
  cases c; exact ⟨‹_›, ‹_›⟩

theorem canon_map {X : List (Term × Term)} (c : Canonical (.map X)) : ∀ p ∈ X, Canonical p.1 ∧ Canonical p.2 := by
  cases c with
  | map _ _ hk hv => exact fun p hp => ⟨hk p.1 p.2 hp, hv p.1 p.2 hp⟩

/-- Elements of canonical lists are canonical. -/
theorem canon_list : ∀ {l : List Term}, Canonical (Term.list l) → ∀ a ∈ l, Canonical a
  | [], _ => by simp
  | x :: xs, c => by
    intro a ma
    rcases List.mem_cons.mp ma with rfl | m
    · exact (canon_cons c).1
    · exact canon_list (canon_cons c).2 a m

/-- Canonical element types that `nested?/2` accepts at a depth. Law inputs are canonical, and so is every term
they hold. -/
abbrev NestedOk (E : Term → Prop) (depth : Term) : Prop :=
  ∀ e, Canonical e → «nested?/2» e depth = .ok Term.true → E e

theorem elements_spec (hE : NestedOk E depth) :
    ∀ {xs : Term}, Canonical xs → «elements?/2» xs depth = .ok Term.true → AllElem E xs
  | .nil, _, _ => ⟨[], rfl, by simp⟩
  | .cons x xs, c, h => by
    unfold «elements?/2» at h
    simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
    obtain ⟨l, rfl, hl⟩ := elements_spec hE (canon_cons c).2 h.2
    exact ⟨x :: l, rfl, fun e me => by
      rcases List.mem_cons.mp me with rfl | me
      · exact hE _ (canon_cons c).1 h.1
      · exact hl e me⟩
  | .atom _, _, h | .integer _, _, h | .float _, _, h | .reference _, _, h | .function _ _ _ _ _, _, h | .pid _, _, h
  | .tuple _, _, h | .map _, _, h | .bitstring _ _ _, _, h => by unfold «elements?/2» at h; simp [Term.true] at h

theorem tuple_literal_spec (hE : NestedOk E depth) {lit lower : Term} (cl : Canonical lit)
    (h : «tuple_literal?/3» lit lower depth = .ok Term.true) :
    IsLeaf lit ∧ Term.compare (Term.fuel lower lit) lower lit = .lt ∧ TupleOk E lit := by
  unfold «tuple_literal?/3» at h
  simp only at h
  split at h
  · rename_i key tag elements
    simp only [Lynx.Except.guard, Lynx.Except.tryWith] at h
    split at h
    · next member =>
      have tags : tag = .atom "open" ∨ tag = .atom "closed" := by
        by_cases o : tag = .atom "open"
        · exact Or.inl o
        · by_cases c : tag = .atom "closed"
          · exact Or.inr c
          · simp [isMember, o, c] at member
      cases key <;> simp [Erlang.erlang.«is_integer/1», Lynx.Except.andAlso, Term.true] at h
      rename_i k
      by_cases gt : (Term.compare (Term.fuel (.tuple #[.integer k, tag, elements]) lower) (.tuple #[.integer k, tag, elements]) lower).isGT = Bool.true
      · have lt : Term.compare (Term.fuel lower (.tuple #[.integer k, tag, elements])) lower (.tuple #[.integer k, tag, elements]) = .lt :=
          Lynx.Term.compare_lt_of_gt (by simpa [Ordering.isGT_iff_eq_gt] using gt)
        rcases tags with rfl | rfl
        · by_cases en : elements = .nil
          · subst en
            simp [Erlang.erlang.«>/2», gt, Erlang.erlang.«==/2», Erlang.erlang.«/=/2»] at h
          · simp [Erlang.erlang.«>/2», gt, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», en] at h
            obtain ⟨l, rfl, hl⟩ := elements_spec hE (canon_tuple cl _ (by simp)) h
            refine ⟨⟨k, _, _, rfl⟩, lt, ⟨k, "open", l, rfl, Or.inl rfl, hl⟩, ?_⟩
            rintro ⟨_, e⟩
            simp at e
            exact en e.2
        · simp [Erlang.erlang.«>/2», gt, Erlang.erlang.«==/2»] at h
          obtain ⟨l, rfl, hl⟩ := elements_spec hE (canon_tuple cl _ (by simp)) h
          refine ⟨⟨k, _, _, rfl⟩, lt, ⟨k, "closed", l, rfl, Or.inr rfl, hl⟩, ?_⟩
          rintro ⟨_, e⟩
          simp at e
      · simp [Erlang.erlang.«>/2», gt] at h
    · simp [Term.true] at h
  · simp [Term.true] at h

theorem ordered_tuple_spec (hE : NestedOk E depth) : ∀ (n : Nat) (b lower : Term), sizeOf b ≤ n → Canonical b →
    «ordered_tuple_bdd?/3» b lower depth = .ok Term.true → Bdd (fun t => Term.compare (Term.fuel lower t) lower t = .lt ∧ TupleOk E t) b := by
  intro n
  induction n with
  | zero => intro b _ size _; cases b <;> simp at size <;> omega
  | succ n ih =>
    intro b lower size cb h
    unfold «ordered_tuple_bdd?/3» at h
    split at h
    · exact Bdd.top
    · exact Bdd.bot
    · obtain ⟨⟨k, x, y, e⟩, lt, okl⟩ := tuple_literal_spec hE cb h
      simp at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact Bdd.leaf_iff.mpr ⟨lt, okl⟩
    · rename_i hash lit c u d
      simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
      obtain ⟨⟨⟨⟨int, hl⟩, hc⟩, hu⟩, hd⟩ := h
      obtain ⟨⟨k, x, y, rfl⟩, lt, okl⟩ := tuple_literal_spec hE (canon_tuple cb _ (by simp)) hl
      cases hash <;> simp [Erlang.erlang.«is_integer/1», Term.true] at int
      rename_i h'
      obtain ⟨sc, su, sd⟩ := sizeOf_children (.integer h') (.tuple #[.integer k, x, y]) c u d
      have lift : ∀ t, (Term.compare (Term.fuel (.tuple #[.integer k, x, y]) t) (.tuple #[.integer k, x, y]) t = .lt ∧ TupleOk E t) →
          Above (fun t => Term.compare (Term.fuel lower t) lower t = .lt ∧ TupleOk E t) (.tuple #[.integer k, x, y]) t :=
        fun t ht => ⟨⟨Lynx.Term.compare_lt_trans lt ht.1, ht.2⟩, ht.1⟩
      exact Bdd.node_iff.mpr ⟨⟨k, x, y, rfl⟩, ⟨lt, okl⟩,
        (ih c _ (by simp at size; omega) (canon_tuple cb _ (by simp)) hc).mono lift, (ih u _ (by simp at size; omega) (canon_tuple cb _ (by simp)) hu).mono lift,
        (ih d _ (by simp at size; omega) (canon_tuple cb _ (by simp)) hd).mono lift⟩
    · simp [Term.true] at h

theorem tuple_bdd_spec (hE : NestedOk E depth) {w : Term} (cw : Canonical w) (h : «tuple_bdd?/2» w depth = .ok Term.true) :
    TupleField E w := by
  unfold «tuple_bdd?/2» at h
  split at h
  · rename_i key
    cases key <;> simp [Erlang.erlang.«is_integer/1», Term.true] at h
    exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ((ordered_tuple_spec hE _ w _ (Nat.le_refl _) cw h).mono fun _ h => h.2)

/-! The empty tuple and its negation. -/

def EmptyTuple (K : Nat) (r : Term) : Prop :=
  ∀ m S, K + 1 ≤ m → Elixir.Module.Types.Descr.«tuple_empty?/2» (D m) r (.map S) = .ok (.atom "true")

theorem tuple_empty_of {K : Nat} {r : Term} (run : ∀ m S, K + 1 ≤ m →
    Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "tuple") (.tuple #[.atom "open", .nil]) .nil r
      (.atom "bdd_top") (.map S) = .ok (.atom "true")) : EmptyTuple K r := by
  intro n S hn
  unfold Elixir.Module.Types.Descr.«tuple_empty?/2»
  exact bdd_empty_of _ _ _ S _ rfl fun S' => run n S' hn

theorem tuple_empty_unsat (ops : ElemOk E K) {ok : Term → Prop} {r : Term} (wr : Bdd ok r)
    (lits : ∀ t, ok t → TupleLit E t) (unsat : Unsat r) : EmptyTuple K r :=
  tuple_empty_of fun m S hm => tuple_bdd_empty_unsat ops hm wr lits unsat _ _ _ ⟨"open", [], rfl, Or.inl rfl, by simp⟩

theorem inter_top_leaf (k x y : Term) :
    Elixir.Module.Types.Descr.«bdd_intersection/2» (.atom "bdd_top") (.tuple #[k, x, y]) = .ok (.tuple #[k, x, y]) := by
  unfold Elixir.Module.Types.Descr.«bdd_intersection/2»
  simp [Erlang.erlang.«=:=/2»]

theorem inter_bot_leaf (k x y : Term) :
    Elixir.Module.Types.Descr.«bdd_intersection/2» (.atom "bdd_bot") (.tuple #[k, x, y]) = .ok (.atom "bdd_bot") := by
  unfold Elixir.Module.Types.Descr.«bdd_intersection/2»
  simp [Erlang.erlang.«=:=/2»]

theorem inter_leaf_top (k x y : Term) :
    Elixir.Module.Types.Descr.«bdd_intersection/2» (.tuple #[k, x, y]) (.atom "bdd_top") = .ok (.tuple #[k, x, y]) := by
  unfold Elixir.Module.Types.Descr.«bdd_intersection/2»
  simp [Erlang.erlang.«=:=/2»]

theorem inter_leaf_bot (k x y : Term) :
    Elixir.Module.Types.Descr.«bdd_intersection/2» (.tuple #[k, x, y]) (.atom "bdd_bot") = .ok (.atom "bdd_bot") := by
  unfold Elixir.Module.Types.Descr.«bdd_intersection/2»
  simp [Erlang.erlang.«=:=/2»]

/-- Two distinct leaves intersect into a node of the smaller one. -/
theorem leaf_intersection {a b : Term} (la : IsLeaf a) (lb : IsLeaf b) (same : ¬compareExact (fuel b a) b a = .eq)
    (order : Term.compare (Term.fuel a b) a b ≠ .eq) :
    ∃ h : Int, Elixir.Module.Types.Descr.«bdd_intersection/2» a b = .ok (.tuple #[.integer h, a, b, .atom "bdd_bot", .atom "bdd_bot"]) ∨
      Elixir.Module.Types.Descr.«bdd_intersection/2» a b = .ok (.tuple #[.integer h, b, a, .atom "bdd_bot", .atom "bdd_bot"]) := by
  have wa : Bdd (fun _ => True) a := by obtain ⟨_, _, _, rfl⟩ := la; exact Bdd.leaf_iff.mpr trivial
  have wb : Bdd (fun _ => True) b := by obtain ⟨_, _, _, rfl⟩ := lb; exact Bdd.leaf_iff.mpr trivial
  have ha : head a = some a := by obtain ⟨_, _, _, rfl⟩ := la; simp [head]
  have hb : head b = some b := by obtain ⟨_, _, _, rfl⟩ := lb; simp [head]
  rcases cmp : Term.compare (Term.fuel a b) a b
  · obtain ⟨h₀, c, u, d, run, split⟩ := compare_lt wa ha hb cmp
    rcases split with ⟨_, e⟩ | ⟨-, -, rfl, rfl, rfl⟩
    · obtain ⟨_, _, _, rfl⟩ := la; simp at e
    obtain ⟨h₁, node⟩ := node_new a b (.atom "bdd_bot") (.atom "bdd_bot") la wb
      (Bdd.bot (ok := fun _ => True)) (Bdd.bot (ok := fun _ => True))
    refine ⟨h₁, Or.inl ?_⟩
    obtain ⟨_, _, _, rfl⟩ := la
    obtain ⟨_, _, _, rfl⟩ := lb
    unfold Elixir.Module.Types.Descr.«bdd_intersection/2»
    simp [Erlang.erlang.«=:=/2», same, run, inter_top_leaf, inter_bot_leaf, node]
  · exact absurd cmp order
  · obtain ⟨h₀, c, u, d, run, split⟩ := compare_gt wb ha hb cmp
    rcases split with ⟨_, e⟩ | ⟨-, -, rfl, rfl, rfl⟩
    · obtain ⟨_, _, _, rfl⟩ := lb; simp at e
    obtain ⟨h₁, node⟩ := node_new b a (.atom "bdd_bot") (.atom "bdd_bot") lb wa
      (Bdd.bot (ok := fun _ => True)) (Bdd.bot (ok := fun _ => True))
    refine ⟨h₁, Or.inr ?_⟩
    obtain ⟨_, _, _, rfl⟩ := la
    obtain ⟨_, _, _, rfl⟩ := lb
    unfold Elixir.Module.Types.Descr.«bdd_intersection/2»
    simp [Erlang.erlang.«=:=/2», same, run, inter_leaf_top, inter_leaf_bot, node]

theorem empty_tuple_cancel (K : Nat) (k key : Int) :
    ∃ r, Elixir.Module.Types.Descr.«bdd_intersection/2» (.tuple #[.integer k, .atom "closed", .nil])
      (.tuple #[.integer key, .atom "open", Term.list [.atom "term"]]) = .ok r ∧ EmptyTuple K r := by
  have same : ¬compareExact (fuel (.tuple #[.integer key, .atom "open", Term.list [.atom "term"]]) (.tuple #[.integer k, .atom "closed", .nil])) (.tuple #[.integer key, .atom "open", Term.list [.atom "term"]])
      (.tuple #[.integer k, .atom "closed", .nil]) = .eq := by
    intro e
    obtain ⟨_, _, _, e', -, t, -⟩ := tuple3_exact e
    simp at e'
    obtain ⟨rfl, rfl, rfl⟩ := e'
    simp at t
  have order : Term.compare (Term.fuel (.tuple #[.integer k, .atom "closed", .nil]) (.tuple #[.integer key, .atom "open", Term.list [.atom "term"]])) (.tuple #[.integer k, .atom "closed", .nil])
      (.tuple #[.integer key, .atom "open", Term.list [.atom "term"]]) ≠ .eq := by
    rw [compare_tuple]
    simp [List.compareLex_cons_cons]
  obtain ⟨h, run | run⟩ := leaf_intersection ⟨k, _, _, rfl⟩ ⟨key, _, _, rfl⟩ same order
  · refine ⟨_, run, tuple_empty_of fun n S _ => ?_⟩
    simp [Elixir.Module.Types.Descr.«bdd_lines_empty?/6», Elixir.Module.Types.Descr.«bdd_line_intersection/4»,
      Elixir.Module.Types.Descr.«tuple_line_intersection/3»,
      Erlang.erlang.«length/1», Elixir.Module.Types.Descr.«tuple_sizes_strategy/4»,
      Erlang.erlang.«==/2», Lynx.Except.andAlso, Elixir.Module.Types.Descr.«zip_intersection/4»,
      Erlang.lists.«reverse/2»]
  · refine ⟨_, run, tuple_empty_of fun n S _ => ?_⟩
    simp [Elixir.Module.Types.Descr.«bdd_lines_empty?/6», Elixir.Module.Types.Descr.«bdd_line_intersection/4»,
      Elixir.Module.Types.Descr.«tuple_line_intersection/3»,
      Erlang.erlang.«length/1», Elixir.Module.Types.Descr.«tuple_sizes_strategy/4»,
      Erlang.erlang.«==/2», Lynx.Except.andAlso, Elixir.Module.Types.Descr.«zip_intersection/4»,
      Erlang.lists.«reverse/2»]

/-- What survives of a tuple type and its negation is empty. -/
def TupleCancel (K : Nat) (x nb : Term) : Prop :=
  ∃ r, Elixir.Module.Types.Descr.«tuple_intersection/2» x nb = .ok r ∧
    (kept (.atom "tuple", r) = Bool.true → EmptyTuple K r)

theorem TupleOk.lit {t : Term} (h : TupleOk E t) : TupleLit E t := h.1

theorem tuple_cancel (ops : ElemOk E K) (x : Term) (field : TupleField E x) :
    ∃ nb, Elixir.Module.Types.Descr.«tuple_difference/2» (.tuple #[.integer 61102469, .atom "open", .nil]) x = .ok nb ∧
      (kept (.atom "tuple", nb) = Bool.true → TupleCancel K x nb) := by
  rcases field with ⟨k, rfl⟩ | wx
  · exact ⟨.atom "bdd_bot", by simp [Elixir.Module.Types.Descr.«tuple_difference/2»], fun k => by simp [kept] at k⟩
  have notTop := not_top_of_ok wx fun t h => h.2
  rcases wx.shape with rfl | rfl | ⟨k, tg, l, rfl⟩ | ⟨h, lit, c, u, d, rfl⟩
  · refine ⟨.atom "bdd_bot", ?_, fun k => by simp [kept] at k⟩
    unfold Elixir.Module.Types.Descr.«tuple_difference/2»
    simp [diff_leaf_top]
  · refine ⟨.tuple #[.integer 61102469, .atom "open", .nil], ?_, fun _ => ⟨.atom "bdd_bot", ?_, fun k => by simp [kept] at k⟩⟩
    · unfold Elixir.Module.Types.Descr.«tuple_difference/2»
      simp [diff_leaf_bot]
    · unfold Elixir.Module.Types.Descr.«tuple_intersection/2»
      rfl
  · obtain ⟨⟨k', tag, ls, e, tags, elems⟩, notTopX⟩ := Bdd.leaf_iff.mp wx
    simp at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    by_cases special : tag = "closed" ∧ ls = []
    · obtain ⟨rfl, rfl⟩ := special
      obtain ⟨hash, hrun, -⟩ := Erlang.erlang.phash2_range (.cons (.atom "open") (Term.list [.atom "term"]))
      refine ⟨.tuple #[.integer ((1 <<< 27) + hash), .atom "open", Term.list [.atom "term"]], ?_, fun _ => ?_⟩
      · unfold Elixir.Module.Types.Descr.«tuple_difference/2»
        simp [Erlang.erlang.«==/2», Elixir.Module.Types.Descr.«bdd_leaf_new/2», hrun,
          Elixir.Module.Types.Descr.«bdd_leaf_key/2», Erlang.erlang.«is_list/1»,
          Erlang.erlang.«length/1», Erlang.erlang.«bsl/2»]
        rfl
      · obtain ⟨r, run, empty⟩ := empty_tuple_cancel K k ((1 <<< 27) + hash)
        refine ⟨r, ?_, fun _ => empty⟩
        rw [tuple_intersection_bdd notTop (by intro k e; simp at e)]
        exact run
    · have notSpecial : ∀ k₁, Term.tuple #[.integer k, .atom tag, Term.list ls] ≠
          .tuple #[k₁, .atom "closed", .nil] := by
        intro k₁ e
        simp at e
        apply special
        refine ⟨e.2.1, ?_⟩
        cases ls <;> simp_all [Term.list]
      obtain ⟨nb, run, keep, sem⟩ := neg_ok wx
      have wnb := keep _ wx
      refine ⟨nb, ?_, fun _ => ?_⟩
      · unfold Elixir.Module.Types.Descr.«tuple_difference/2»
        split
        · next _ _ e =>
          exfalso
          simp at e
          obtain ⟨-, rfl, hl⟩ := e
          exact notTopX ⟨_, by rw [hl]⟩
        · next _ _ e => exact (notSpecial _ e).elim
        · rename_i heq; simp only [Term.tuple.injEq] at heq; subst heq; exact run
        · next h₁ => exact (h₁ _ _ rfl rfl).elim
      · have wl : Bdd (TupleLit E) (.tuple #[.integer k, .atom tag, Term.list ls]) := wx.mono fun _ h => h.1
        obtain ⟨r, rr, kr, sr⟩ := inter_ok wl (wnb.mono fun _ h => h.1)
        refine ⟨r, ?_, fun _ => tuple_empty_unsat ops (kr _ wl (wnb.mono fun _ h => h.1)) (fun _ h => h)
          fun ρ resp => ?_⟩
        · rw [tuple_intersection_bdd notTop (not_top_of_ok wnb fun t h => h.2)]
          exact rr
        · rw [sr ρ resp, sem ρ resp]
          cases eval ρ (.tuple #[.integer k, .atom tag, Term.list ls]) <;> rfl
  · obtain ⟨nb, run, keep, sem⟩ := neg_ok wx
    have wnb := keep _ wx
    refine ⟨nb, ?_, fun _ => ?_⟩
    · unfold Elixir.Module.Types.Descr.«tuple_difference/2»
      simp [run]
    · have wl : Bdd (TupleLit E) (.tuple #[.integer h, lit, c, u, d]) := wx.mono fun _ h => h.1
      obtain ⟨r, rr, kr, sr⟩ := inter_ok wl (wnb.mono fun _ h => h.1)
      refine ⟨r, ?_, fun _ => tuple_empty_unsat ops (kr _ wl (wnb.mono fun _ h => h.1)) (fun _ h => h)
        fun ρ resp => ?_⟩
      · rw [tuple_intersection_bdd notTop (not_top_of_ok wnb fun t h => h.2)]
        exact rr
      · rw [sr ρ resp, sem ρ resp]
        cases eval ρ (.tuple #[.integer h, lit, c, u, d]) <;> rfl

end Elixir.STTDescrProofsTest

-- Map types are the top map literal or ordered BDDs of other map literals,
-- open or closed maps whose fields hold types of bitmaps and atoms. Lines of
-- maps intersect these fields, whose emptiness is immediate, and what remains
-- of a map type and its negation has no line.
namespace Elixir.STTDescrProofsTest
open Lynx Lynx.Term
open BddProofs

open BddProofs

def isNone : Term → Bool
  | .map [] => Bool.true
  | _ => Bool.false

/-- The emptiness of flat element types is decided without recursion. -/
theorem flat_empty {t : Term} (ht : ElemTerm t) (S : List (Term × Term)) (d : Dispatcher) :
    Elixir.Module.Types.Descr.«empty_seen?/2» d t (.map S) = .ok (boolAtom (isNone t)) := by
  rcases ht with rfl | ⟨X, rfl, valid⟩
  · rw [Elixir.Module.Types.Descr.«empty_seen?/2».eq_def]
    rfl
  have absent : ∀ name, name ≠ "bitmap" → name ≠ "atom" → mapLookup X (.atom name) = Option.none := by
    intro name nb na
    cases h : mapLookup X (.atom name) with
    | none => rfl
    | some w =>
      rcases valid.keys (.atom name) (by rw [h]; rfl) with e | e
      · cases e; exact absurd rfl nb
      · cases e; exact absurd rfl na
  have anyKey : ∀ name, (X.any fun e => decide (compareExact (fuel (.atom name) e.1) (.atom name) e.1 = .eq)) =
      (mapLookup X (.atom name)).isSome := by
    intro name
    rw [Bool.eq_iff_iff, mapLookup_isSome]
    simp
  rw [Elixir.Module.Types.Descr.«empty_seen?/2».eq_def]
  simp [getMapKeys_single, absent "dynamic" (by decide) (by decide), Erlang.erlang.«==/2»,
    Erlang.erlang.«is_map_key/2», anyKey, absent "tuple" (by decide) (by decide), absent "map" (by decide) (by decide),
    absent "list" (by decide) (by decide), absent "fun" (by decide) (by decide), Term.true, Term.false]
  by_cases empty : X = []
  · simp [empty, boolAtom, isNone]
  have nn : isNone (.map X) = Bool.false := by cases X <;> simp_all [isNone]
  rw [nn]
  obtain ⟨e, rest, hX⟩ := List.exists_cons_of_ne_nil empty
  have key : (mapLookup X e.1).isSome := (mapLookup_isSome _ _).mpr ⟨e, by simp [hX], compareExact_self _⟩
  simp only [empty, ite_false]
  cases ha : mapLookup X (.atom "atom") <;> cases hb : mapLookup X (.atom "bitmap") <;>
    simp [Erlang.erlang.«not/1», Lynx.Except.andAlso, boolAtom]
  rcases valid.keys _ key with k | k <;> rw [k] at key <;> simp_all

/-! Map literals. -/

theorem fieldValue_mono {E E' : Term → Prop} (h : ∀ e, E e → E' e) {v : Term} (hv : FieldValue E v) :
    FieldValue E' v :=
  let ⟨t, o, e, ht⟩ := hv; ⟨t, o, e, h _ ht⟩

theorem optOf_bool (t : Term) (o : Bool) : optOf (.tuple #[t, boolAtom o]) = o := by
  cases o <;> simp [optOf, boolAtom]

theorem MapTag.of_string {tag : String} (g : tag = "open" ∨ tag = "closed") : MapTag E (.atom tag) := by
  rcases g with rfl | rfl
  · exact MapTag.atom_open
  · exact MapTag.atom_closed

def MapCancel (K : Nat) (x nb : Term) : Prop :=
  ∃ r, Elixir.Module.Types.Descr.«map_intersection/2» x nb = .ok r ∧
    (kept (.atom "map", r) = Bool.true → EmptyMap K r)

theorem map_cancel (ops : ElemOk E K) (x : Term) (field : MapField E x) :
    ∃ nb, Elixir.Module.Types.Descr.«map_difference/2» (.tuple #[.integer 61102469, .atom "open", .nil]) x = .ok nb ∧
      (kept (.atom "map", nb) = Bool.true → MapCancel K x nb) := by
  rcases field with ⟨k, rfl⟩ | wx
  · exact ⟨.atom "bdd_bot", by simp [Elixir.Module.Types.Descr.«map_difference/2»], fun k => by simp [kept] at k⟩
  have notTop := not_top_of_ok wx fun t h => h.2
  rcases wx.shape with rfl | rfl | ⟨k, tg, l, rfl⟩ | ⟨h, lit, c, u, d, rfl⟩
  · refine ⟨.atom "bdd_bot", ?_, fun k => by simp [kept] at k⟩
    unfold Elixir.Module.Types.Descr.«map_difference/2»
    simp [diff_leaf_top]
  · refine ⟨.tuple #[.integer 61102469, .atom "open", .nil], ?_, fun _ => ⟨.atom "bdd_bot", ?_, fun k => by simp [kept] at k⟩⟩
    · unfold Elixir.Module.Types.Descr.«map_difference/2»
      simp [diff_leaf_bot]
    · unfold Elixir.Module.Types.Descr.«map_intersection/2»
      rfl
  · obtain ⟨nb, run, keep, sem⟩ := neg_ok wx
    have wnb := keep _ wx
    refine ⟨nb, ?_, fun _ => ?_⟩
    · unfold Elixir.Module.Types.Descr.«map_difference/2»
      split
      · next _ _ e => exact (notTop _ e).elim
      · rename_i heq; simp only [Term.tuple.injEq] at heq; subst heq; exact run
      · next h₁ => exact (h₁ _ _ rfl rfl).elim
    · have wl : Bdd (MapLit E) (.tuple #[.integer k, tg, l]) := wx.mono fun _ h => h.1
      obtain ⟨r, rr, kr, sr⟩ := inter_ok wl (wnb.mono fun _ h => h.1)
      refine ⟨r, ?_, fun _ => map_empty_unsat ops (kr _ wl (wnb.mono fun _ h => h.1)) (fun _ h => h)
        fun ρ resp => ?_⟩
      · rw [map_intersection_bdd notTop (not_top_of_ok wnb fun t h => h.2)]
        exact rr
      · rw [sr ρ resp, sem ρ resp]
        cases eval ρ (.tuple #[.integer k, tg, l]) <;> rfl
  · obtain ⟨nb, run, keep, sem⟩ := neg_ok wx
    have wnb := keep _ wx
    refine ⟨nb, ?_, fun _ => ?_⟩
    · unfold Elixir.Module.Types.Descr.«map_difference/2»
      simp [run]
    · have wl : Bdd (MapLit E) (.tuple #[.integer h, lit, c, u, d]) := wx.mono fun _ h => h.1
      obtain ⟨r, rr, kr, sr⟩ := inter_ok wl (wnb.mono fun _ h => h.1)
      refine ⟨r, ?_, fun _ => map_empty_unsat ops (kr _ wl (wnb.mono fun _ h => h.1)) (fun _ h => h)
        fun ρ resp => ?_⟩
      · rw [map_intersection_bdd notTop (not_top_of_ok wnb fun t h => h.2)]
        exact rr
      · rw [sr ρ resp, sem ρ resp]
        cases eval ρ (.tuple #[.integer h, lit, c, u, d]) <;> rfl

/-! Reading the map specification. -/

theorem map_fields_spec (hE : NestedOk E depth) (fs : Term) (cf : Canonical fs) (h : «map_fields?/2» fs depth = .ok Term.true) :
    ∃ l : List (Term × Term), fs = fieldsTerm l ∧ ∀ e ∈ l, FieldValue E e.2 := by
  unfold «map_fields?/2» at h
  split at h
  · rename_i k t o rest
    simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
    obtain ⟨⟨hb, ht⟩, hr⟩ := h
    obtain ⟨l, rfl, hl⟩ := map_fields_spec hE rest (canon_cons cf).2 hr
    have ob : ∃ b, o = boolAtom b := by
      cases o <;> simp [Erlang.erlang.«is_boolean/1»] at hb
      rename_i name
      by_cases t : name = "true"
      · exact ⟨Bool.true, by simp [boolAtom, t]⟩
      · by_cases f : name = "false"
        · exact ⟨Bool.false, by simp [boolAtom, f]⟩
        · simp [t, f] at hb
    obtain ⟨b, rfl⟩ := ob
    refine ⟨(k, .tuple #[t, boolAtom b]) :: l, rfl, fun e me => ?_⟩
    rcases List.mem_cons.mp me with rfl | me
    · exact ⟨t, b, rfl, hE _ (canon_tuple (canon_tuple (canon_cons cf).1 (.tuple #[t, boolAtom b]) (by simp))
        t (by simp)) ht⟩
    · exact hl e me
  · exact ⟨[], rfl, by simp⟩
  · simp [Term.true] at h
termination_by sizeOf fs
decreasing_by all_goals (simp_wf; subst_vars; simp; omega)

theorem map_domains_spec (hE : NestedOk E depth) (ds : Term) (cd : Canonical ds) (h : «map_domains?/2» ds depth = .ok Term.true) :
    ∃ dl : List (Term × Term), ds = fieldsTerm dl ∧ ∀ e ∈ dl, E e.2 := by
  unfold «map_domains?/2» at h
  split at h
  · rename_i k t rest
    simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
    obtain ⟨ht, hr⟩ := h
    obtain ⟨dl, rfl, hdl⟩ := map_domains_spec hE rest (canon_cons cd).2 hr
    refine ⟨(k, t) :: dl, rfl, fun e me => ?_⟩
    rcases List.mem_cons.mp me with rfl | me
    · exact hE _ (canon_tuple (canon_cons cd).1 _ (by simp)) ht
    · exact hdl e me
  · exact ⟨[], rfl, by simp⟩
  · simp [Term.true] at h
termination_by sizeOf ds
decreasing_by all_goals (simp_wf; subst_vars; simp; omega)

theorem map_tag_spec (hE : NestedOk E depth) (tag : Term) (ct : Canonical tag) (h : «map_tag?/2» tag depth = .ok Term.true) :
    MapTag E tag := by
  by_cases o : tag = .atom "open"
  · exact Or.inl o
  by_cases c : tag = .atom "closed"
  · exact Or.inr (Or.inl c)
  unfold «map_tag?/2» at h
  simp [isMember, o, c] at h
  obtain ⟨dl, rfl, hdl⟩ := map_domains_spec hE _ ct h
  exact Or.inr (Or.inr ⟨dl, rfl, hdl⟩)

theorem map_literal_spec (hE : NestedOk E depth) {lit lower : Term} (cl : Canonical lit)
    (h : «map_literal?/3» lit lower depth = .ok Term.true) :
    IsLeaf lit ∧ Term.compare (Term.fuel lower lit) lower lit = .lt ∧ MapOk E lit := by
  unfold «map_literal?/3» at h
  split at h
  · rename_i key tag fields
    simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
    obtain ⟨⟨⟨⟨hk, hlt⟩, htag⟩, hopen⟩, hfields⟩ := h
    cases key <;> simp [Erlang.erlang.«is_integer/1»] at hk
    rename_i k
    have lt : Term.compare (Term.fuel lower (.tuple #[.integer k, tag, fields])) lower (.tuple #[.integer k, tag, fields]) = .lt :=
      Lynx.Term.compare_lt_of_gt (by simpa [Erlang.erlang.«>/2», Ordering.isGT_iff_eq_gt, boolAtom] using hlt)
    have g := map_tag_spec hE tag (canon_tuple cl _ (by simp)) htag
    obtain ⟨l, rfl, hl⟩ := map_fields_spec hE _ (canon_tuple cl _ (by simp)) hfields
    refine ⟨⟨k, _, _, rfl⟩, lt, ⟨k, tag, l, rfl, g, hl⟩, ?_⟩
    rintro ⟨_, e⟩
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
    obtain ⟨-, rfl, hnil⟩ := e
    simp [Erlang.erlang.«==/2», Erlang.erlang.«/=/2», hnil] at hopen
  · simp [Term.true] at h

theorem ordered_map_spec (hE : NestedOk E depth) : ∀ (n : Nat) (b lower : Term), sizeOf b ≤ n → Canonical b →
    «ordered_map_bdd?/3» b lower depth = .ok Term.true → Bdd (fun t => Term.compare (Term.fuel lower t) lower t = .lt ∧ MapOk E t) b := by
  intro n
  induction n with
  | zero => intro b _ size _; cases b <;> simp at size <;> omega
  | succ n ih =>
    intro b lower size cb h
    unfold «ordered_map_bdd?/3» at h
    split at h
    · exact Bdd.top
    · exact Bdd.bot
    · obtain ⟨⟨k, x, y, e⟩, lt, okl⟩ := map_literal_spec hE cb h
      simp at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact Bdd.leaf_iff.mpr ⟨lt, okl⟩
    · rename_i hash lit c u d
      simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
      obtain ⟨⟨⟨⟨int, hl⟩, hc⟩, hu⟩, hd⟩ := h
      obtain ⟨⟨k, x, y, rfl⟩, lt, okl⟩ := map_literal_spec hE (canon_tuple cb _ (by simp)) hl
      cases hash <;> simp [Erlang.erlang.«is_integer/1», Term.true] at int
      rename_i h'
      obtain ⟨sc, su, sd⟩ := sizeOf_children (.integer h') (.tuple #[.integer k, x, y]) c u d
      have lift : ∀ t, (Term.compare (Term.fuel (.tuple #[.integer k, x, y]) t) (.tuple #[.integer k, x, y]) t = .lt ∧ MapOk E t) →
          Above (fun t => Term.compare (Term.fuel lower t) lower t = .lt ∧ MapOk E t) (.tuple #[.integer k, x, y]) t :=
        fun t ht => ⟨⟨Lynx.Term.compare_lt_trans lt ht.1, ht.2⟩, ht.1⟩
      exact Bdd.node_iff.mpr ⟨⟨k, x, y, rfl⟩, ⟨lt, okl⟩,
        (ih c _ (by simp at size; omega) (canon_tuple cb _ (by simp)) hc).mono lift, (ih u _ (by simp at size; omega) (canon_tuple cb _ (by simp)) hu).mono lift,
        (ih d _ (by simp at size; omega) (canon_tuple cb _ (by simp)) hd).mono lift⟩
    · simp [Term.true] at h

theorem map_bdd_spec (hE : NestedOk E depth) {w : Term} (cw : Canonical w) (h : «map_bdd?/2» w depth = .ok Term.true) :
    MapField E w := by
  unfold «map_bdd?/2» at h
  split at h
  · rename_i key
    cases key <;> simp [Erlang.erlang.«is_integer/1», Term.true] at h
    exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ((ordered_map_spec hE _ w _ (Nat.le_refl _) cw h).mono fun _ h => h.2)

end Elixir.STTDescrProofsTest

-- List types are the top list literal or ordered BDDs of other list literals,
-- so negations hold the same literals and the list intersection shortcuts
-- never apply. What remains of a list type and its negation has no line.
namespace Elixir.STTDescrProofsTest
open Lynx Lynx.Term
open BddProofs
open BddProofs

open BddProofs

theorem bind_true {e : Except Exception Term} {f : Term → Except Exception Term}
    (h : (e >>= f) = .ok (.atom "true")) : ∃ v, e = .ok v ∧ f v = .ok (.atom "true") := by
  cases e with
  | error x => simp [bind, Except.bind] at h
  | ok v => exact ⟨v, rfl, by simpa [bind, Except.bind] using h⟩

theorem list_literal_spec (hE : NestedOk E depth) {lit lower : Term} (cl : Canonical lit)
    (h : «list_literal?/3» lit lower depth = .ok Term.true) :
    IsLeaf lit ∧ Term.compare (Term.fuel lower lit) lower lit = .lt ∧ ListLit E lit := by
  unfold «list_literal?/3» at h
  split at h
  · rename_i key list last
    obtain ⟨v, hA, hrest⟩ := bind_true h
    obtain ⟨hm, hlast⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp hrest
    have hv : v = .atom "true" := by
      split at hm
      · simp at hm
      · rfl
      · simp at hm
    subst hv
    simp only at hm
    obtain ⟨⟨hint, hgt⟩, hnt⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp hA |>.imp_left
      (Lynx.Except.andAlso_eq_true _ _ _).mp
    cases key <;> simp [Erlang.erlang.«is_integer/1»] at hint
    rename_i k
    simp [Erlang.erlang.«>/2»] at hgt
    refine ⟨⟨k, list, last, rfl⟩, Lynx.Term.compare_lt_of_gt hgt, ?_, k, list, last, rfl, hE _ (canon_tuple cl _ (by simp)) hm, hE _ (canon_tuple cl _ (by simp)) hlast⟩
    rintro ⟨_, e⟩
    simp at e
    obtain ⟨-, rfl, rfl⟩ := e
    simp [Erlang.erlang.«==/2», Erlang.erlang.«/=/2»] at hnt
  · simp [Term.true] at h

theorem ordered_spec (hE : NestedOk E depth) : ∀ (n : Nat) (b lower : Term), sizeOf b ≤ n → Canonical b →
    «ordered_bdd?/3» b lower depth = .ok Term.true → Bdd (fun t => Term.compare (Term.fuel lower t) lower t = .lt ∧ ListLit E t) b := by
  intro n
  induction n with
  | zero => intro b _ size _; cases b <;> simp at size <;> omega
  | succ n ih =>
    intro b lower size cb h
    unfold «ordered_bdd?/3» at h
    split at h
    · exact Bdd.top
    · exact Bdd.bot
    · obtain ⟨⟨k, x, y, e⟩, lt, okl⟩ := list_literal_spec hE cb h
      simp at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact Bdd.leaf_iff.mpr ⟨lt, okl⟩
    · rename_i hash lit c u d
      simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
      obtain ⟨⟨⟨⟨int, hl⟩, hc⟩, hu⟩, hd⟩ := h
      obtain ⟨⟨k, x, y, rfl⟩, lt, okl⟩ := list_literal_spec hE (canon_tuple cb _ (by simp)) hl
      cases hash <;> simp [Erlang.erlang.«is_integer/1», Term.true] at int
      rename_i h'
      obtain ⟨sc, su, sd⟩ := sizeOf_children (.integer h') (.tuple #[.integer k, x, y]) c u d
      have lift : ∀ t, (Term.compare (Term.fuel (.tuple #[.integer k, x, y]) t) (.tuple #[.integer k, x, y]) t = .lt ∧ ListLit E t) →
          Above (fun t => Term.compare (Term.fuel lower t) lower t = .lt ∧ ListLit E t) (.tuple #[.integer k, x, y]) t :=
        fun t ht => ⟨⟨Lynx.Term.compare_lt_trans lt ht.1, ht.2⟩, ht.1⟩
      exact Bdd.node_iff.mpr ⟨⟨k, x, y, rfl⟩, ⟨lt, okl⟩,
        (ih c _ (by simp at size; omega) (canon_tuple cb _ (by simp)) hc).mono lift, (ih u _ (by simp at size; omega) (canon_tuple cb _ (by simp)) hu).mono lift,
        (ih d _ (by simp at size; omega) (canon_tuple cb _ (by simp)) hd).mono lift⟩
    · simp [Term.true] at h

/-- List types are the top list literal or ordered BDDs of other list literals. -/
abbrev ListField (w : Term) : Prop :=
  (∃ k : Int, w = .tuple #[.integer k, .atom "term", .atom "term"]) ∨ Bdd ListOk w

theorem LField.list {w : Term} (h : LField E w) : ListField w := by
  rcases h with top | b
  · exact Or.inl top
  · exact Or.inr (b.mono fun _ h => h.1)

theorem list_bdd_spec (hE : NestedOk E depth) {w : Term} (cw : Canonical w) (h : «list_bdd?/2» w depth = .ok Term.true) :
    LField E w := by
  unfold «list_bdd?/2» at h
  split at h
  · rename_i key
    cases key <;> simp [Erlang.erlang.«is_integer/1», Term.true] at h
    exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ((ordered_spec hE _ w _ (Nat.le_refl _) cw h).mono fun _ h => h.2)

theorem arity_bdds_spec (es : List (Term × Term))
    (valid : «arity_bdds?/1» (Term.list (es.map fun e => .tuple #[e.1, e.2])) = .ok Term.true) :
    ∀ p ∈ es, Bdd (fun _ => True) p.2 := by
  induction es with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons, Term.list, «arity_bdds?/1», Term.true, Lynx.Except.andAlso_eq_true] at valid
    intro p member
    rcases List.mem_cons.mp member with rfl | member
    · exact (any_bdd_spec _ _ _ (Nat.le_refl _) valid.1).mono fun _ _ => trivial
    · exact ih valid.2 p member

theorem arity_bdds_map (R : List (Term × Term))
    (valid : «arity_bdds?/1» (Term.list ((mapEntries R).map fun e => .tuple #[e.1, e.2])) = .ok Term.true) :
    ∀ q v, mapLookup R q = some v → Bdd (fun _ => True) v := by
  intro q v lookup
  obtain ⟨p, mp, -, rfl⟩ := lookup_found _ q v (by rw [mapLookup_mapEntries]; exact lookup)
  exact arity_bdds_spec _ valid p mp

theorem fun_literal_spec (hE : NestedOk E depth) {lit lower : Term} {n : Int} (cl : Canonical lit)
    (h : «fun_literal?/4» lit (.integer n) lower depth = .ok Term.true) :
    IsLeaf lit ∧ Term.compare (Term.fuel lower lit) lower lit = .lt ∧ FunLit E n lit := by
  unfold «fun_literal?/4» at h
  split at h
  · rename_i key args ret
    obtain ⟨h₁, hret⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp h
    obtain ⟨h₂, hlen⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp h₁
    obtain ⟨h₃, hargs⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp h₂
    obtain ⟨hint, hgt⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp h₃
    cases key <;> simp [Erlang.erlang.«is_integer/1», Term.true] at hint
    rename_i k
    obtain ⟨l, rfl, hl⟩ := elements_spec hE (canon_tuple cl _ (by simp)) hargs
    simp [Erlang.erlang.«>/2»] at hgt
    simp [Erlang.erlang.«==/2», Term.true] at hlen
    exact ⟨⟨k, _, _, rfl⟩, Lynx.Term.compare_lt_of_gt hgt, k, l, ret, rfl, hlen, hl, hE _ (canon_tuple cl _ (by simp)) hret⟩
  · simp [Term.true] at h

theorem ordered_fun_spec (hE : NestedOk E depth) (n : Int) : ∀ (s : Nat) (b lower : Term), sizeOf b ≤ s → Canonical b →
    «fun_bdd?/4» b (.integer n) lower depth = .ok Term.true →
      Bdd (fun t => Term.compare (Term.fuel lower t) lower t = .lt ∧ FunLit E n t) b := by
  intro s
  induction s with
  | zero => intro b _ size _; cases b <;> simp at size <;> omega
  | succ s ih =>
    intro b lower size cb h
    unfold «fun_bdd?/4» at h
    split at h
    · exact Bdd.top
    · exact Bdd.bot
    · obtain ⟨⟨k, x, y, e⟩, lt, okl⟩ := fun_literal_spec hE cb h
      simp at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact Bdd.leaf_iff.mpr ⟨lt, okl⟩
    · rename_i hash lit c u d
      simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
      obtain ⟨⟨⟨⟨int, hl⟩, hc⟩, hu⟩, hd⟩ := h
      obtain ⟨⟨k, x, y, rfl⟩, lt, okl⟩ := fun_literal_spec hE (canon_tuple cb _ (by simp)) hl
      cases hash <;> simp [Erlang.erlang.«is_integer/1», Term.true] at int
      rename_i h'
      obtain ⟨sc, su, sd⟩ := sizeOf_children (.integer h') (.tuple #[.integer k, x, y]) c u d
      have lift : ∀ t, (Term.compare (Term.fuel (.tuple #[.integer k, x, y]) t) (.tuple #[.integer k, x, y]) t = .lt ∧ FunLit E n t) →
          Above (fun t => Term.compare (Term.fuel lower t) lower t = .lt ∧ FunLit E n t) (.tuple #[.integer k, x, y]) t :=
        fun t ht => ⟨⟨Lynx.Term.compare_lt_trans lt ht.1, ht.2⟩, ht.1⟩
      exact Bdd.node_iff.mpr ⟨⟨k, x, y, rfl⟩, ⟨lt, okl⟩,
        (ih c _ (by simp at size; omega) (canon_tuple cb _ (by simp)) hc).mono lift, (ih u _ (by simp at size; omega) (canon_tuple cb _ (by simp)) hu).mono lift,
        (ih d _ (by simp at size; omega) (canon_tuple cb _ (by simp)) hd).mono lift⟩
    · simp [Term.true] at h

theorem fun_arities_spec (hE : NestedOk E depth) (es : List (Term × Term)) (ces : ∀ p ∈ es, Canonical p.2)
    (valid : «fun_arities?/2» (Term.list (es.map fun e => .tuple #[e.1, e.2])) depth = .ok Term.true) :
    ∀ p ∈ es, Bdd (FunArity E p.1) p.2 := by
  induction es with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons, Term.list] at valid
    unfold «fun_arities?/2» at valid
    simp only [Term.true, Lynx.Except.andAlso_eq_true] at valid
    obtain ⟨⟨int, bdd⟩, tail⟩ := valid
    intro p member
    rcases List.mem_cons.mp member with rfl | member
    · obtain ⟨q, v⟩ := p
      cases q <;> simp [Erlang.erlang.«is_integer/1»] at int
      rename_i n
      exact (ordered_fun_spec hE n _ v _ (Nat.le_refl _) (ces _ List.mem_cons_self) bdd).mono
        fun t h => ⟨n, rfl, h.2⟩
    · exact ih (fun q mq => ces q (List.mem_cons_of_mem _ mq)) tail p member

theorem fun_arities_map (hE : NestedOk E depth) (R : List (Term × Term)) (cR : Canonical (.map R))
    (valid : «fun_arities?/2» (Term.list ((mapEntries R).map fun e => .tuple #[e.1, e.2])) depth = .ok Term.true) :
    ∀ q v, mapLookup R q = some v → Bdd (FunArity E q) v := by
  intro q v lookup
  obtain ⟨p, mp, qp, rfl⟩ := lookup_found _ q v (by rw [mapLookup_mapEntries]; exact lookup)
  exact (fun_arities_spec hE _ (fun q mq => (canon_map cR q (mem_of_mem_mapEntries mq)).2) valid p mp).mono fun t ⟨n, e, lit⟩ => ⟨n, by rw [e] at qp; exact (compareExact_eq_integer _ _).mp qp, lit⟩

theorem FField.funField {w : Term} (h : FField E w) : FunField w ∧ ArityBdds w := by
  obtain ⟨pos, R, rfl, bdds⟩ := h
  refine ⟨⟨pos, R, rfl⟩, fun t R' e q v lookup => ?_⟩
  simp at e
  obtain ⟨-, rfl⟩ := e
  exact (bdds q v lookup).mono fun _ _ => trivial

theorem Negatable.static {X : List (Term × Term)} (valid : Negatable E X) :
    mapLookup X (.atom "dynamic") = Option.none := by
  cases h : mapLookup X (.atom "dynamic") with
  | none => rfl
  | some w =>
    rcases valid.keys _ (by rw [h]; rfl) with bad | bad | bad | bad | bad | bad <;> simp only [Term.atom.injEq] at bad <;>
      exact absurd bad (by decide)

/-- What `nested?/2` checks of the fields of a nested type, whose tuple elements and map fields are `E`. -/
structure NestMap (E : Term → Prop) (X : List (Term × Term)) : Prop where
  keys : ∀ q, (mapLookup X q).isSome → q = .atom "bitmap" ∨ q = .atom "atom" ∨ q = .atom "fun" ∨
    q = .atom "list" ∨ q = .atom "tuple" ∨ q = .atom "map"
  bitmap : ∀ w, mapLookup X (.atom "bitmap") = some w → ∃ b : Nat, w = .integer b ∧ 1 ≤ b ∧ b ≤ 255
  atom : ∀ w, mapLookup X (.atom "atom") = some w → AtomField w
  atomUnion : ∀ S, mapLookup X (.atom "atom") = some (.tuple #[.atom "union", .map S]) → S ≠ []
  funs : ∀ w, mapLookup X (.atom "fun") = some w → FField E w
  lists : ∀ w, mapLookup X (.atom "list") = some w → LField E w
  tuples : ∀ w, mapLookup X (.atom "tuple") = some w → TupleField E w
  maps : ∀ w, mapLookup X (.atom "map") = some w → MapField E w

def NestOf (E : Term → Prop) (t : Term) : Prop := t = .atom "term" ∨ ∃ X, t = .map X ∧ NestMap E X

theorem canonical_envT : Canonical envT := by
  have hnil : Canonical nilT :=
    .map _ (by simp) (by simpa using Canonical.atom _) (by
      simpa using Canonical.tuple _ (by
        simpa using ⟨Canonical.atom _, Canonical.map _ (by simp) (by simpa using Canonical.atom _)
          (by simpa using Canonical.nil)⟩))
  have var : Canonical varT := .tuple _ (by simpa using ⟨Canonical.atom _, Canonical.atom _⟩)
  have eq : Canonical eqT := .tuple _ (by
    simpa using ⟨Canonical.atom _, hnil, Canonical.tuple _ (by
      simpa [Term.list] using ⟨Canonical.atom _, Canonical.cons _ _ (.atom _) (.cons _ _ var .nil)⟩)⟩)
  exact .map _ (by simp) (by simpa using Canonical.atom _) (by simpa using eq)

/-- The key of a node. -/
def nodeKey : Term → Int
  | .tuple ⟨[.integer k, _, _]⟩ => k
  | _ => 0

/-- Accepted nodes hash as `t` does in expansion literals. -/
theorem IsT.hash {t e : Term} (h : IsT t e) :
    Erlang.erlang.«phash2/1» (Term.list [.atom "term", e]) = Erlang.erlang.«phash2/1» (Term.list [.atom "term", t]) :=
  Erlang.erlang.phash2_congr (by simp [Term.list, compareExact_cons, h.1])

theorem IsT.node {t e : Term} (h : IsT t e) : NodeAt (nodeKey t) e := by
  obtain ⟨k, rfl⟩ := h.2.1
  have same := h.1
  rw [compareExact_step] at same
  cases t <;> simp [Compare.compareStep] at same
  rename_i ts
  obtain ⟨l⟩ := ts
  match l, same with
  | [a, b, c], same =>
    simp [List.compareLex_cons_cons, Ordering.then_eq_eq] at same
    obtain ⟨ha, -⟩ := same
    subst ha
    simp [NodeAt, nodeKey]
  | [], same => simp [List.compareLex] at same
  | [_], same => simp [List.compareLex] at same
  | [_, _], same => simp [List.compareLex] at same
  | _ :: _ :: _ :: _ :: _, same => simp [List.compareLex] at same

/-- The node the laws accept for `t`. -/
def nodeOf (t : Term) : Term := .tuple #[.integer (nodeKey t), varT, envT]

theorem IsT.eq {t e : Term} (h : IsT t e) : e = nodeOf t := h.node

/-- Accepted nodes are the same node. -/
theorem isT_eq {t e e' : Term} (h₁ : IsT t e) (h₂ : IsT t e') : e = e' := by
  have n₁ := h₁.node
  have n₂ := h₂.node
  simp only [NodeAt] at n₁ n₂
  rw [n₁, n₂]

/-- Optimized laws hold no recursive node. -/
theorem not_isT_nil {e : Term} : ¬IsT (.atom "nil") e := fun ⟨same, h, _⟩ => by
  obtain ⟨k, rfl⟩ := h
  simp at same

/-- Nested types of a depth: flat element types at depth 0, and the recursive node `t` at every depth. -/
def Nest (t : Term) : Nat → Term → Prop
  | 0 => fun e => ElemTerm e ∨ IsT t e
  | d + 1 => fun e => NestOf (Nest t d) e ∨ IsT t e

theorem NestMap.negatable {X : List (Term × Term)} (v : NestMap E X) : Negatable E X := by
  exact ⟨v.keys, v.bitmap, v.atom, v.atomUnion, fun w h => (v.funs w h).funField.1,
    fun w h => (v.funs w h).funField.2, v.lists, v.tuples, v.maps⟩

/-- Each field `nested_field?/2` accepts. -/
theorem nested_field_spec (hE : NestedOk E depth) (k w : Term) (cw : Canonical w)
    (h : «nested_field?/2» (.tuple #[k, w]) depth = .ok Term.true) :
    (k = .atom "bitmap" ∧ ∃ b : Nat, w = .integer b ∧ 1 ≤ b ∧ b ≤ 255) ∨
      (k = .atom "atom" ∧ AtomField w ∧ ∀ S, w = .tuple #[.atom "union", .map S] → S ≠ []) ∨
      (k = .atom "fun" ∧ FField E w) ∨ (k = .atom "list" ∧ LField E w) ∨ (k = .atom "tuple" ∧ TupleField E w) ∨
      (k = .atom "map" ∧ MapField E w) := by
  unfold «nested_field?/2» at h
  simp only at h
  split at h
  · rename_i tag arities shape
    simp at shape
    obtain ⟨rfl, rfl⟩ := shape
    simp only [Lynx.Except.guard, Lynx.Except.tryWith] at h
    split at h
    · rename_i member
      refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))
      cases arities <;> simp [Erlang.erlang.«is_map/1», Lynx.Except.andAlso] at h
      rename_i R
      have bdds := fun_arities_map hE R (canon_tuple cw _ (by simp)) (by simpa [Erlang.maps.«to_list/1»] using h)
      by_cases u : tag = .atom "union"
      · exact ⟨Bool.true, R, by simp [u], bdds⟩
      · by_cases n : tag = .atom "negation"
        · exact ⟨Bool.false, R, by simp [n], bdds⟩
        · simp [isMember, u, n] at member
    · exfalso
      split at h
      · simp_all
      · simp_all
      · simp_all
      · rcases valid_fields [(.atom "fun", .tuple #[tag, arities])] (by simpa [Term.list] using h) _
          List.mem_cons_self with h | h <;> simp at h
  split at h
  · rename_i bdd shape
    simp at shape
    obtain ⟨rfl, rfl⟩ := shape
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, list_bdd_spec hE cw h⟩)))
  · rename_i bdd shape
    simp at shape
    obtain ⟨rfl, rfl⟩ := shape
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, tuple_bdd_spec hE cw h⟩))))
  · rename_i bdd shape
    simp at shape
    obtain ⟨rfl, rfl⟩ := shape
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, map_bdd_spec hE cw h⟩))))
  · rcases valid_fields [(k, w)] (by simpa [Term.list] using h) (k, w) (by simp) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem nested_fields_spec (hE : NestedOk E depth) (es : List (Term × Term)) (ces : ∀ p ∈ es, Canonical p.2)
    (valid : «nested_fields?/2» (Term.list (es.map fun e => .tuple #[e.1, e.2])) depth = .ok Term.true) :
    ∀ p ∈ es, (p.1 = .atom "bitmap" ∧ ∃ b : Nat, p.2 = .integer b ∧ 1 ≤ b ∧ b ≤ 255) ∨
      (p.1 = .atom "atom" ∧ AtomField p.2 ∧ ∀ S, p.2 = .tuple #[.atom "union", .map S] → S ≠ []) ∨
      (p.1 = .atom "fun" ∧ FField E p.2) ∨ (p.1 = .atom "list" ∧ LField E p.2) ∨
      (p.1 = .atom "tuple" ∧ TupleField E p.2) ∨ (p.1 = .atom "map" ∧ MapField E p.2) := by
  induction es with
  | nil => simp
  | cons e rest ih =>
    obtain ⟨k, w⟩ := e
    unfold «nested_fields?/2» at valid
    simp only [List.map_cons, Term.list, Term.true, Lynx.Except.andAlso_eq_true] at valid
    intro p member
    rcases List.mem_cons.mp member with rfl | member
    · exact nested_field_spec hE k w (ces _ List.mem_cons_self) valid.1
    · exact ih (fun q mq => ces q (List.mem_cons_of_mem _ mq)) valid.2 p member

theorem nest_map (hE : NestedOk E depth) (X : List (Term × Term)) (cX : Canonical (.map X))
    (valid : «nested_fields?/2» (Term.list ((mapEntries X).map fun e => .tuple #[e.1, e.2])) depth =
      .ok Term.true) : NestMap E X := by
  have each := nested_fields_spec hE (mapEntries X) (fun q mq => (canon_map cX q (mem_of_mem_mapEntries mq)).2) valid
  have entry (q w : Term) (lookup : mapLookup X q = some w) :
      ∃ p ∈ mapEntries X, compareExact (fuel q p.1) q p.1 = .eq ∧ p.2 = w :=
    lookup_found _ q w (by rw [mapLookup_mapEntries]; exact lookup)
  have key : ∀ {q : Term} {name : String}, compareExact (fuel q (.atom name)) q (.atom name) = .eq → q = .atom name :=
    fun e => (compareExact_eq_atom _ _).mp e
  refine ⟨fun q some => ?_, fun w lookup => ?_, fun w lookup => ?_, fun S lookup => ?atomU,
    fun w lookup => ?_, fun w lookup => ?_, fun w lookup => ?_, fun w lookup => ?_⟩
  case atomU =>
    obtain ⟨p, mp, qp, e⟩ := entry _ _ lookup
    rcases each p mp with ⟨k, f⟩ | ⟨k, f⟩ | ⟨k, f⟩ | ⟨k, f⟩ | ⟨k, f⟩ | ⟨k, f⟩ <;> rw [k] at qp <;>
      first | exact f.2 S e | (simp at qp)
  · obtain ⟨w, lookup⟩ := Option.isSome_iff_exists.mp some
    obtain ⟨p, mp, qp, -⟩ := entry q w lookup
    rcases each p mp with ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩ <;> rw [k] at qp <;> simp [key qp]
  all_goals
    obtain ⟨p, mp, qp, rfl⟩ := entry _ w lookup
    rcases each p mp with ⟨k, f⟩ | ⟨k, f⟩ | ⟨k, f⟩ | ⟨k, f⟩ | ⟨k, f⟩ | ⟨k, f⟩ <;> rw [k] at qp <;>
      first | exact f | exact f.1 | exact f.2 | (simp at qp)

/-- Each field `negatable_fields?/2` accepts. -/
theorem negatable_fields_spec (hE : NestedOk E depth) (es : List (Term × Term)) (ces : ∀ p ∈ es, Canonical p.2)
    (valid : «negatable_fields?/2» (Term.list (es.map fun e => .tuple #[e.1, e.2])) depth = .ok Term.true) :
    ∀ p ∈ es, (p.1 = .atom "bitmap" ∧ ∃ b : Nat, p.2 = .integer b ∧ 1 ≤ b ∧ b ≤ 255) ∨
      (p.1 = .atom "atom" ∧ AtomField p.2 ∧ ∀ S, p.2 = .tuple #[.atom "union", .map S] → S ≠ []) ∨
      (p.1 = .atom "fun" ∧ FunField p.2 ∧ ArityBdds p.2) ∨
      (p.1 = .atom "list" ∧ LField E p.2) ∨ (p.1 = .atom "tuple" ∧ TupleField E p.2) ∨
      (p.1 = .atom "map" ∧ MapField E p.2) := by
  induction es with
  | nil => simp
  | cons e rest ih =>
    obtain ⟨k, w⟩ := e
    simp only [List.map_cons, Term.list, «negatable_fields?/2», Term.true, Lynx.Except.andAlso_eq_true] at valid
    have head : (k = .atom "bitmap" ∧ ∃ b : Nat, w = .integer b ∧ 1 ≤ b ∧ b ≤ 255) ∨
        (k = .atom "atom" ∧ AtomField w ∧ ∀ S, w = .tuple #[.atom "union", .map S] → S ≠ []) ∨
        (k = .atom "fun" ∧ FunField w ∧ ArityBdds w) ∨
        (k = .atom "list" ∧ LField E w) ∨ (k = .atom "tuple" ∧ TupleField E w) ∨ (k = .atom "map" ∧ MapField E w) := by
      have field := valid.1
      have fallback : «nested_field?/2» (.tuple #[k, w]) depth = .ok Term.true →
          (k = .atom "bitmap" ∧ ∃ b : Nat, w = .integer b ∧ 1 ≤ b ∧ b ≤ 255) ∨
            (k = .atom "atom" ∧ AtomField w ∧ ∀ S, w = .tuple #[.atom "union", .map S] → S ≠ []) ∨
            (k = .atom "fun" ∧ FunField w ∧ ArityBdds w) ∨ (k = .atom "list" ∧ LField E w) ∨
            (k = .atom "tuple" ∧ TupleField E w) ∨ (k = .atom "map" ∧ MapField E w) := fun h => by
        rcases nested_field_spec hE k w (ces _ List.mem_cons_self) h with h | h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.funField⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      unfold «negatable_field?/2» at field
      simp only at field
      split at field
      · rename_i tag arities shape
        simp at shape
        obtain ⟨rfl, rfl⟩ := shape
        simp only [Lynx.Except.guard, Lynx.Except.tryWith] at field
        split at field
        · rename_i member
          refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))
          cases arities <;> simp [Erlang.erlang.«is_map/1», Lynx.Except.andAlso] at field
          rename_i R
          have bdds : ArityBdds (.tuple #[tag, .map R]) := by
            intro t R' e
            simp at e
            obtain ⟨-, rfl⟩ := e
            exact arity_bdds_map R (by simpa [Erlang.maps.«to_list/1»] using field)
          by_cases u : tag = .atom "union"
          · exact ⟨⟨Bool.true, R, by simp [u]⟩, bdds⟩
          · by_cases n : tag = .atom "negation"
            · exact ⟨⟨Bool.false, R, by simp [n]⟩, bdds⟩
            · simp [isMember, u, n] at member
        · exact fallback (by simpa using field)
      · exact fallback field
    intro p member
    rcases List.mem_cons.mp member with rfl | member
    · exact head
    · exact ih (fun q mq => ces q (List.mem_cons_of_mem _ mq)) valid.2 p member

/-- The negation of a list type. -/
theorem list_negation {P : Term → Prop} (hP : ∀ t, P t → ListOk t) (k : Int) (x : Term)
    (field : (∃ k : Int, x = .tuple #[.integer k, .atom "term", .atom "term"]) ∨ Bdd P x) :
    (Elixir.Module.Types.Descr.«list_difference/2» (.tuple #[.integer k, .atom "term", .atom "term"]) x =
      .ok (.atom "bdd_bot")) ∨
    (Bdd P x ∧ ∃ y, Elixir.Module.Types.Descr.«list_difference/2»
        (.tuple #[.integer k, .atom "term", .atom "term"]) x = .ok y ∧
      Bdd P y ∧ ∀ ρ, Resp ρ → eval ρ y = !eval ρ x) := by
  rcases field with ⟨k', rfl⟩ | wx
  · left; simp [Elixir.Module.Types.Descr.«list_difference/2»]
  · right
    obtain ⟨y, run, keep, sem⟩ := neg_ok wx
    refine ⟨wx, y, ?_, keep _ wx, sem⟩
    have nt := not_top_leaf (wx.mono hP)
    unfold Elixir.Module.Types.Descr.«list_difference/2»
    split
    · exact (nt _ rfl).elim
    · exact run
    · next h₁ h₂ => first | exact (h₁ _ rfl).elim | exact (h₁ _ _ rfl).elim | exact absurd rfl (h₁ _) | simp_all

/-- The intersection of list types of other literals. -/
theorem list_intersection_bdd {x y : Term} (wx : Bdd ListOk x) (wy : Bdd ListOk y) :
    Elixir.Module.Types.Descr.«list_intersection/2» x y = Elixir.Module.Types.Descr.«bdd_intersection/2» x y := by
  unfold Elixir.Module.Types.Descr.«list_intersection/2»
  split
  · exact (not_top_leaf wx _ rfl).elim
  · exact (not_top_leaf wy _ rfl).elim
  · rfl

/-- What remains of a list or tuple type and its negation. -/
def Gone (E : Term → Prop) (K : Nat) (q w : Term) : Prop :=
  (q = .atom "list" ∧ Bdd (ListLit E) w ∧ Unsat w) ∨ (q = .atom "tuple" ∧ EmptyTuple K w) ∨
    (q = .atom "map" ∧ EmptyMap K w)

theorem Gone.congr {E : Term → Prop} {K : Nat} {q k w : Term} (e : compareExact (fuel q k) q k = .eq) (gone : Gone E K k w) : Gone E K q w := by
  rcases gone with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Or.inl ⟨(compareExact_eq_atom _ _).mp e, h⟩
  · exact Or.inr (Or.inl ⟨(compareExact_eq_atom _ _).mp e, h⟩)
  · exact Or.inr (Or.inr ⟨(compareExact_eq_atom _ _).mp e, h⟩)

/-- Types holding only what remains of list and tuple types and their negations are empty. -/
theorem empty_gone (ops : ElemOk E K) {m : Nat} (hm : K + 2 ≤ m) (I : List (Term × Term))
    (only : ∀ q w, mapLookup I q = some w → Gone E K q w) :
    Elixir.Module.Types.Descr.«empty?/1» (D m) (.map I) = .ok Term.true := by
  have absent : ∀ name, name ≠ "list" → name ≠ "tuple" → name ≠ "map" →
      mapLookup I (.atom name) = Option.none := by
    intro name nl nt nm
    cases h : mapLookup I (.atom name) with
    | none => rfl
    | some w => rcases only _ w h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> simp at e <;> simp_all
  have none : ∀ name, name ≠ "list" → name ≠ "tuple" → name ≠ "map" →
      I.any (fun e => decide (compareExact (fuel (.atom name) e.1) (.atom name) e.1 = .eq)) = Bool.false := by
    intro name nl nt nm
    have := absent name nl nt nm
    rw [Bool.eq_false_iff]
    intro hany
    obtain ⟨e, me, he⟩ := List.any_eq_true.mp hany
    have := (mapLookup_isSome I (.atom name)).mpr ⟨e, me, by simpa using he⟩
    simp_all
  have anyKey : ∀ name, (I.any fun e => decide (compareExact (fuel (.atom name) e.1) (.atom name) e.1 = .eq)) =
      (mapLookup I (.atom name)).isSome := by
    intro name
    rw [Bool.eq_iff_iff, mapLookup_isSome]
    simp
  simp only [Elixir.Module.Types.Descr.«empty?/1»]
  rw [Elixir.Module.Types.Descr.«empty_seen?/2».eq_def]
  simp [getMapKeys_single, absent "dynamic" (by decide) (by decide) (by decide), Erlang.erlang.«==/2»,
    Erlang.erlang.«is_map_key/2», none "atom" (by decide) (by decide) (by decide),
    none "bitmap" (by decide) (by decide) (by decide), none "fun" (by decide) (by decide) (by decide),
    Term.true, Term.false]
  by_cases empty : I = []
  · simp [empty]
  simp only [empty, ite_false, equalExact_eq_decide, anyKey]
  simp [Erlang.erlang.«not/1»]
  have tupleOk : ∀ r, mapLookup I (.atom "tuple") = some r →
      Elixir.Module.Types.Descr.«tuple_empty?/2» (D m) r (.map []) = .ok (.atom "true") := fun r h => by
    rcases only _ r h with ⟨e, -⟩ | ⟨-, gone⟩ | ⟨e, -⟩
    · simp at e
    · exact gone m [] (by omega)
    · simp at e
  have mapOk : ∀ r, mapLookup I (.atom "map") = some r →
      Elixir.Module.Types.Descr.«map_empty?/2» (D m) r (.map []) = .ok (.atom "true") := fun r h => by
    rcases only _ r h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, gone⟩
    · simp at e
    · simp at e
    · exact gone m [] hm
  have listOk : ∀ r, mapLookup I (.atom "list") = some r →
      Elixir.Module.Types.Descr.«list_empty?/2» (D m) r (.map []) = .ok (.atom "true") := fun r h => by
    rcases only _ r h with ⟨-, wr, unsat⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact list_empty_unsat ops (by omega) wr (fun t ht => ht.2) unsat []
    · simp at e
    · simp at e
  cases ht : mapLookup I (.atom "tuple") <;> cases hm : mapLookup I (.atom "map") <;>
    cases hl : mapLookup I (.atom "list") <;>
    first
      | (simp [tupleOk _ ht, mapOk _ hm, listOk _ hl]; done)
      | (simp [tupleOk _ ht, mapOk _ hm]; done)
      | (simp [tupleOk _ ht, listOk _ hl]; done)
      | (simp [mapOk _ hm, listOk _ hl]; done)
      | (simp [tupleOk _ ht]; done)
      | (simp [mapOk _ hm]; done)
      | (simp [listOk _ hl]; done)
      | (simp; done)

end Elixir.STTDescrProofsTest

-- Negations are differences from the top type, which no type intersects.
namespace Elixir.STTDescrProofsTest
open Lynx Lynx.Term
open BddProofs
open BddProofs
open BddProofs

/-- Symmetrical intersections whose common fields intersect to what remains of a type and its negation. -/
theorem symmetrical_gone (depth : Nat) (name : String) (captures : Array Term) (L R : List (Term × Term))
    (g : Term → Term → Term → Term)
    (common : ∀ q x y, mapLookup L q = some x → mapLookup R q = some y →
      Lynx.Dispatcher.pure (Dispatcher.ofTable Erlang.program.fun_table (depth + 1))
        (.function false "Elixir.Module.Types.Descr" name 3 captures) #[q, x, y] = .ok (g q x y) ∧
      (kept (q, g q x y) = Bool.true → Gone E K q (g q x y))) :
    ∃ I, Elixir.Module.Types.Descr.«symmetrical_intersection/3» (Dispatcher.ofTable Erlang.program.fun_table (depth + 1))
      (.map L) (.map R) (.function false "Elixir.Module.Types.Descr" name 3 captures) = .ok (.map I) ∧
      ∀ q w, mapLookup I q = some w → Gone E K q w := by
  obtain ⟨I, runI, lookI⟩ := Erlang.maps.intersect_with_lookup
    (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) false "Elixir.Module.Types.Descr"
    name captures L R g (fun e member y hy => (common e.1 e.2 y (mapLookup_of_mem_mapEntries member) hy).1)
  obtain ⟨out, runO, lookO⟩ := Erlang.maps.filter_lookup
    (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) false "Elixir.Module.Types.Descr"
    "-symmetrical_intersection/3-fun-0-" #[] I kept (by
      intro e _
      rw [Erlang.program.«Elixir.Module.Types.Descr:-symmetrical_intersection/3-fun-0-/2».pure,
        keep_field])
  refine ⟨out, ?_, fun q w hw => ?_⟩
  · unfold Elixir.Module.Types.Descr.«symmetrical_intersection/3»
    simp [runI, runO]
  rw [lookO q] at hw
  cases hit : (mapEntries I).find? (fun e => decide (compareExact (fuel q e.1) q e.1 = .eq)) with
  | none => simp [hit] at hw
  | some e =>
    rw [hit] at hw
    have qe : compareExact (fuel q e.1) q e.1 = .eq := by simpa using List.find?_some hit
    have inI : mapLookup I e.1 = some e.2 :=
      mapLookup_of_mem_mapEntries (List.mem_of_find?_eq_some hit)
    rw [lookI e.1] at inI
    cases hL : (mapEntries L).find? (fun f => decide (compareExact (fuel e.1 f.1) e.1 f.1 = .eq)) with
    | none => simp [hL] at inI
    | some f =>
      rw [hL] at inI
      obtain ⟨y, hy, value⟩ := Option.map_eq_some_iff.mp inI
      have hx := mapLookup_of_mem_mapEntries (List.mem_of_find?_eq_some hL)
      have ef : compareExact (fuel e.1 f.1) e.1 f.1 = .eq := by simpa using List.find?_some hL
      have keep : kept e = kept (f.1, g f.1 f.2 y) := by rw [value]; rfl
      by_cases k : kept e = Bool.true
      · simp [k] at hw
        subst hw
        have gone := (common f.1 f.2 y hx hy).2 (by rw [← keep]; exact k)
        rw [value] at gone
        exact gone.congr (Lynx.Term.compareExact_eq_trans qe ef)
      · simp [k] at hw

/-- Intersections keep at most an unsatisfiable list BDD when every common bitmap is
disjoint, every common atom field holds no atom, function types cancel out, and list
types are negations of each other. -/
theorem intersection_disjoint (depth : Nat) (L R : List (Term × Term)) (validL : Negatable E L)
    (staticR : mapLookup R (.atom "dynamic") = Option.none)
    (bitmaps : ∀ (b₁ : Nat) w, mapLookup L (.atom "bitmap") = some (.integer b₁) →
      mapLookup R (.atom "bitmap") = some w → ∃ b₂ : Nat, w = .integer b₂ ∧ b₁ &&& b₂ = 0)
    (atoms : ∀ x y, mapLookup L (.atom "atom") = some x → mapLookup R (.atom "atom") = some y →
      ∃ (p₁ : Bool) (S₁ : List (Term × Term)) (p₂ : Bool) (S₂ : List (Term × Term)),
        x = .tuple #[.atom (if p₁ then "union" else "negation"), .map S₁] ∧
        y = .tuple #[.atom (if p₂ then "union" else "negation"), .map S₂] ∧
        Lynx.Sets.elements? (.map S₁) = some S₁ ∧ Lynx.Sets.elements? (.map S₂) = some S₂ ∧
        (p₁ || p₂) = Bool.true ∧
        ∀ q, ((p₁ == (mapLookup S₁ q).isSome) && (p₂ == (mapLookup S₂ q).isSome)) = Bool.false)
    (funs : ∀ x y, mapLookup L (.atom "fun") = some x → mapLookup R (.atom "fun") = some y →
      Elixir.Module.Types.Descr.«fun_intersection/2» (Dispatcher.ofTable Erlang.program.fun_table depth) x y =
        .ok (.integer 0))
    (lists : ∀ x y, mapLookup L (.atom "list") = some x → mapLookup R (.atom "list") = some y →
      Bdd (ListLit E) x ∧ Bdd (ListLit E) y ∧ ∀ ρ, Resp ρ → eval ρ y = !eval ρ x)
    (tuples : ∀ x y, mapLookup L (.atom "tuple") = some x → mapLookup R (.atom "tuple") = some y →
      TupleCancel K x y)
    (maps : ∀ x y, mapLookup L (.atom "map") = some x → mapLookup R (.atom "map") = some y →
      MapCancel K x y) :
    ∃ I, Elixir.Module.Types.Descr.«bare_intersection/2»
      (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) (.map L) (.map R) = .ok (.map I) ∧
      ∀ q w, mapLookup I q = some w → Gone E K q w := by
  let g : Term → Term → Term → Term := fun k₀ v₁ v₂ =>
    match Elixir.Module.Types.Descr.«bare_intersection/3» (Dispatcher.ofTable Erlang.program.fun_table depth)
      k₀ v₁ v₂ with
    | .ok w => w
    | .error _ => .nil
  -- Each common field intersects to a value the filter drops.
  have common : ∀ q x y, mapLookup L q = some x → mapLookup R q = some y →
      Elixir.Module.Types.Descr.«bare_intersection/3» (Dispatcher.ofTable Erlang.program.fun_table depth)
        q x y = .ok (g q x y) ∧
        (kept (q, g q x y) = Bool.true → Gone E K q (g q x y)) := by
    intro q x y hx hy
    rcases validL.keys q (by simp [hx]) with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨b₁, rfl, -⟩ := validL.bitmap x hx
      obtain ⟨b₂, rfl, disjoint⟩ := bitmaps b₁ y hx hy
      simp [g, Elixir.Module.Types.Descr.«bare_intersection/3», Erlang.erlang.«band/2», kept, disjoint]
    · obtain ⟨p₁, S₁, p₂, S₂, rfl, rfl, set₁, set₂, union, none⟩ := atoms x y hx hy
      rcases atom_intersection p₁ S₁ p₂ S₂ set₁ set₂ with ⟨p, E, hE, -, tag, nonempty, mE⟩ | ⟨hE, -⟩
      · exfalso
        have positive : p = Bool.true := by rw [tag, union]
        apply nonempty positive
        apply nil_of_lookup_none
        intro q
        have := mE q
        rw [none q, positive] at this
        cases h : mapLookup E q with
        | none => rfl
        | some _ => simp [h] at this
      · simp [g, Elixir.Module.Types.Descr.«bare_intersection/3», hE, kept]
    · simp [g, Elixir.Module.Types.Descr.«bare_intersection/3», funs x y hx hy, kept]
    · obtain ⟨wx, wy, sem⟩ := lists x y hx hy
      obtain ⟨r, run, keep, semr⟩ := inter_ok wx wy
      have lx := list_intersection_bdd (wx.mono fun _ h => h.1) (wy.mono fun _ h => h.1)
      have value : g (.atom "list") x y = r := by
        simp [g, Elixir.Module.Types.Descr.«bare_intersection/3», lx, run]
      refine ⟨by simp [Elixir.Module.Types.Descr.«bare_intersection/3», lx, run, value],
        fun _ => Or.inl ⟨rfl, value ▸ keep _ wx wy, fun ρ resp => ?_⟩⟩
      rw [value, semr ρ resp, sem ρ resp]
      cases eval ρ x <;> rfl
    · obtain ⟨r, run, empty⟩ := tuples x y hx hy
      have value : g (.atom "tuple") x y = r := by
        simp [g, Elixir.Module.Types.Descr.«bare_intersection/3», run]
      refine ⟨by simp [Elixir.Module.Types.Descr.«bare_intersection/3», run, value], fun k => ?_⟩
      rw [value] at k ⊢
      exact Or.inr (Or.inl ⟨rfl, empty k⟩)
    · obtain ⟨r, run, empty⟩ := maps x y hx hy
      have value : g (.atom "map") x y = r := by
        simp [g, Elixir.Module.Types.Descr.«bare_intersection/3», run]
      refine ⟨by simp [Elixir.Module.Types.Descr.«bare_intersection/3», run, value], fun k => ?_⟩
      rw [value] at k ⊢
      exact Or.inr (Or.inr ⟨rfl, empty k⟩)
  obtain ⟨I, run, only⟩ := symmetrical_gone depth "bare_intersection" #[] L R g fun q x y hx hy =>
    ⟨by rw [Erlang.program.«Elixir.Module.Types.Descr:bare_intersection/3».pure]; exact (common q x y hx hy).1,
      (common q x y hx hy).2⟩
  refine ⟨I, ?_, only⟩
  have absent : mapLookup R (.atom "dynamic") = Option.none := staticR
  unfold Elixir.Module.Types.Descr.«bare_intersection/2»
  simp [getMapKeys_single, validL.static, absent, run]

theorem negation_fields (ops : ElemOk E K) (depth : Nat) (X : List (Term × Term)) (valid : Negatable E X)
    (nonempty : X ≠ []) :
    ∃ N, Elixir.Module.Types.Descr.«bare_negation/1»
        (Dispatcher.ofTable Erlang.program.fun_table (depth + 2)) (.map X) = .ok (.map N) ∧
      mapLookup N (.atom "dynamic") = Option.none ∧
      (∀ (b₁ : Nat) w, mapLookup X (.atom "bitmap") = some (.integer b₁) →
        mapLookup N (.atom "bitmap") = some w → ∃ b₂ : Nat, w = .integer b₂ ∧ b₁ &&& b₂ = 0) ∧
      (∀ x y, mapLookup X (.atom "atom") = some x → mapLookup N (.atom "atom") = some y →
        ∃ (p₁ : Bool) (S₁ : List (Term × Term)) (p₂ : Bool) (S₂ : List (Term × Term)),
          x = .tuple #[.atom (if p₁ then "union" else "negation"), .map S₁] ∧
          y = .tuple #[.atom (if p₂ then "union" else "negation"), .map S₂] ∧
          Lynx.Sets.elements? (.map S₁) = some S₁ ∧ Lynx.Sets.elements? (.map S₂) = some S₂ ∧
          (p₁ || p₂) = Bool.true ∧
          ∀ q, ((p₁ == (mapLookup S₁ q).isSome) && (p₂ == (mapLookup S₂ q).isSome)) = Bool.false) ∧
      (∀ x y, mapLookup X (.atom "fun") = some x → mapLookup N (.atom "fun") = some y → ∀ m,
        Elixir.Module.Types.Descr.«fun_intersection/2» (Dispatcher.ofTable Erlang.program.fun_table m) x y =
          .ok (.integer 0)) ∧
      (∀ x y, mapLookup X (.atom "list") = some x → mapLookup N (.atom "list") = some y →
        Bdd (ListLit E) x ∧ Bdd (ListLit E) y ∧ ∀ ρ, Resp ρ → eval ρ y = !eval ρ x) ∧
      (∀ x y, mapLookup X (.atom "tuple") = some x → mapLookup N (.atom "tuple") = some y →
        TupleCancel K x y) ∧
      (∀ x y, mapLookup X (.atom "map") = some x → mapLookup N (.atom "map") = some y →
        MapCancel K x y) ∧
      (∀ T, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) → ∀ name t,
        mapLookup T (.atom name) = some t →
        (mapLookup X (.atom name) = Option.none → mapLookup N (.atom name) = some t) ∧
        ∀ x w, mapLookup X (.atom name) = some x →
          Elixir.Module.Types.Descr.«bare_difference/3» (Dispatcher.ofTable Erlang.program.fun_table depth)
            (.atom name) t x = .ok w →
          mapLookup N (.atom name) = if kept (.atom name, w) then some w else Option.none) := by
  obtain ⟨T, term, termBitmap, termAtom, termFun, termDynamic⟩ := unfolded_term_fields
  have termTuple : mapLookup T (.atom "tuple") = some (.tuple #[.integer 61102469, .atom "open", .nil]) := by
    have := term
    simp only [Elixir.Module.Types.Descr.«unfolded_term/0»] at this
    cases this
    simp [mapLookup]
  have termMap : mapLookup T (.atom "map") = some (.tuple #[.integer 61102469, .atom "open", .nil]) := by
    have := term
    simp only [Elixir.Module.Types.Descr.«unfolded_term/0»] at this
    cases this
    simp [mapLookup]
  have termList : mapLookup T (.atom "list") =
      some (.tuple #[.integer 46675407, .atom "term", .atom "term"]) := by
    have := term
    simp only [Elixir.Module.Types.Descr.«unfolded_term/0»] at this
    cases this
    simp [mapLookup]
  let g : Term → Term → Term → Term := fun k₀ v₁ v₂ =>
    match Elixir.Module.Types.Descr.«bare_difference/3» (Dispatcher.ofTable Erlang.program.fun_table depth)
      k₀ v₁ v₂ with
    | .ok w => w
    | .error _ => .nil
  have noAtoms : Lynx.Sets.elements? (.map []) = some [] := by simp [Lynx.Sets.elements?]
  obtain ⟨N, fold, lookN, -⟩ := difference_fold depth (.function false "Elixir.Module.Types.Descr" "bare_difference" 3 #[])
    g (mapEntries X) T (mapEntries_distinct X) (by
    intro e member v₁ found
    have hy := mapLookup_of_mem_mapEntries member
    rw [Erlang.program.«Elixir.Module.Types.Descr:bare_difference/3».pure]
    rcases valid.keys e.1 (by simp [hy]) with key | key | key | key | key | key <;> rw [key] at found hy ⊢
    · rw [termBitmap] at found
      cases found
      obtain ⟨b, value, -⟩ := valid.bitmap e.2 hy
      simp [g, Elixir.Module.Types.Descr.«bare_difference/3», Erlang.erlang.«band/2», value]
    · rw [termAtom] at found
      cases found
      obtain ⟨p, S, value, set⟩ := valid.atom e.2 hy
      rw [value]
      rcases atom_difference false [] p S noAtoms set with ⟨_, _, hE, -⟩ | ⟨hE, -⟩ <;>
        simp only [Bool.false_eq_true, ite_false] at hE <;>
        simp only [g, Elixir.Module.Types.Descr.«bare_difference/3», hE]
    · rw [termFun] at found
      cases found
      obtain ⟨y, run, -⟩ := fun_negation depth e.2 (valid.funs e.2 hy)
      simp [g, Elixir.Module.Types.Descr.«bare_difference/3», run]
    · rw [termList] at found
      cases found
      rcases list_negation (fun _ h => h.1) 46675407 e.2 (valid.lists e.2 hy) with run | ⟨-, y, run, -⟩ <;>
        simp [g, Elixir.Module.Types.Descr.«bare_difference/3», run]
    · rw [termTuple] at found
      cases found
      obtain ⟨y, run, -⟩ := tuple_cancel ops e.2 (valid.tuples e.2 hy)
      simp [g, Elixir.Module.Types.Descr.«bare_difference/3», run]
    · rw [termMap] at found
      cases found
      obtain ⟨y, run, -⟩ := map_cancel ops e.2 (valid.maps e.2 hy)
      simp [g, Elixir.Module.Types.Descr.«bare_difference/3», run])
  have run : Elixir.Module.Types.Descr.«bare_negation/1»
      (Dispatcher.ofTable Erlang.program.fun_table (depth + 2)) (.map X) = .ok (.map N) := by
    simp only [Elixir.Module.Types.Descr.«bare_negation/1»]
    unfold Elixir.Module.Types.Descr.«bare_difference/2»
    simp [Erlang.erlang.«==/2», unfold_map, static_map valid.static, nonempty]
    unfold Elixir.Module.Types.Descr.«dynamic_difference/3»
    simp [Erlang.erlang.«==/2», nonempty, term, Erlang.maps.«fold/3»]
    simpa using fold
  refine ⟨N, run, ?_, fun b₁ w hX hN => ?_, fun x y hX hN => ?_, fun x y hX hN m => ?_, fun x y hX hN => ?_,
    fun x y hX hN => ?_, fun x y hX hN => ?_, fun T' term' name t hT => ?_⟩
  · rw [lookN, find_atom, valid.static]
    exact termDynamic
  · rw [lookN, find_atom, hX] at hN
    have le : 255 &&& b₁ ≤ 255 := Nat.and_le_left
    have value : g (.atom "bitmap") (.integer 255) (.integer b₁) = .integer ↑(255 - (255 &&& b₁)) := by
      simp [g, Elixir.Module.Types.Descr.«bare_difference/3», Erlang.erlang.«band/2»]
      omega
    simp only [Option.map_some, termBitmap, Option.bind_some, value] at hN
    refine ⟨255 - (255 &&& b₁), ?_, Nat.eq_of_testBit_eq fun i => ?_⟩
    · split at hN <;> simp_all
    · simp only [Nat.testBit_and, testBit_sub_and, Nat.zero_testBit]
      cases b₁.testBit i <;> simp
  · obtain ⟨pR, SR, rfl, setR⟩ := valid.atom x hX
    rw [lookN, find_atom, hX] at hN
    simp only [Option.map_some, termAtom, Option.bind_some] at hN
    rcases atom_difference false [] pR SR noAtoms setR with ⟨p, E, hE, setE, tag, -, mE⟩ | ⟨hE, -⟩ <;>
      simp only [Bool.false_eq_true, ite_false] at hE
    · have value : g (.atom "atom") (.tuple #[.atom "negation", .map []])
          (.tuple #[.atom (if pR then "union" else "negation"), .map SR]) =
          .tuple #[.atom (if p then "union" else "negation"), .map E] := by
        simp only [g, Elixir.Module.Types.Descr.«bare_difference/3», hE]
      have keep : kept (.atom "atom", .tuple #[.atom (if p then "union" else "negation"), .map E]) =
          Bool.true := by
        simp [kept]
      simp only [value, keep, ite_true, Option.some.injEq] at hN
      refine ⟨pR, SR, p, E, rfl, hN.symm, setR, setE, by rw [tag]; cases pR <;> rfl, fun q => ?_⟩
      rw [mE q]
      cases (mapLookup SR q).isSome <;> cases pR <;> simp [mapLookup]
    · have value : g (.atom "atom") (.tuple #[.atom "negation", .map []])
          (.tuple #[.atom (if pR then "union" else "negation"), .map SR]) = .integer 0 := by
        simp only [g, Elixir.Module.Types.Descr.«bare_difference/3», hE]
      have drop : kept (.atom "atom", .integer 0) = Bool.false := by simp [kept]
      simp [value, drop] at hN
  · rw [lookN, find_atom, hX] at hN
    simp only [Option.map_some, termFun, Option.bind_some] at hN
    obtain ⟨w, negation, either⟩ := fun_negation depth x (valid.funs x hX)
    have value : g (.atom "fun") (.tuple #[.atom "negation", .map []]) x = w := by
      simp [g, Elixir.Module.Types.Descr.«bare_difference/3», negation]
    rw [value] at hN
    rcases either with rfl | all
    · simp [kept] at hN
    · split at hN
      · cases hN; exact all m
      · cases hN
  · rw [lookN, find_atom, hX] at hN
    simp only [Option.map_some, termList, Option.bind_some] at hN
    rcases list_negation (fun _ h => h.1) 46675407 x (valid.lists x hX) with run | ⟨wx, w, run, wy, sem⟩
    · have value : g (.atom "list") (.tuple #[.integer 46675407, .atom "term", .atom "term"]) x =
          .atom "bdd_bot" := by
        simp [g, Elixir.Module.Types.Descr.«bare_difference/3», run]
      simp [value, kept] at hN
    · have value : g (.atom "list") (.tuple #[.integer 46675407, .atom "term", .atom "term"]) x = w := by
        simp [g, Elixir.Module.Types.Descr.«bare_difference/3», run]
      rw [value] at hN
      split at hN
      · cases hN; exact ⟨wx, wy, sem⟩
      · cases hN
  · rw [lookN, find_atom, hX] at hN
    simp only [Option.map_some, termTuple, Option.bind_some] at hN
    obtain ⟨w, run, cancel⟩ := tuple_cancel ops x (valid.tuples x hX)
    have value : g (.atom "tuple") (.tuple #[.integer 61102469, .atom "open", .nil]) x = w := by
      simp [g, Elixir.Module.Types.Descr.«bare_difference/3», run]
    rw [value] at hN
    split at hN
    · rename_i k; cases hN; exact cancel k
    · cases hN
  · rw [lookN, find_atom, hX] at hN
    simp only [Option.map_some, termMap, Option.bind_some] at hN
    obtain ⟨w, run, cancel⟩ := map_cancel ops x (valid.maps x hX)
    have value : g (.atom "map") (.tuple #[.integer 61102469, .atom "open", .nil]) x = w := by
      simp [g, Elixir.Module.Types.Descr.«bare_difference/3», run]
    rw [value] at hN
    split at hN
    · rename_i k; cases hN; exact cancel k
    · cases hN
  · rw [term] at term'
    cases term'
    refine ⟨fun hX => ?_, fun x w hX run => ?_⟩
    · rw [lookN, find_atom, hX]
      exact hT
    · rw [lookN, find_atom, hX]
      have value : g (.atom name) t x = w := by simp [g, run]
      simp only [Option.map_some, hT, Option.bind_some, value]

end Elixir.STTDescrProofsTest

-- The optimized operations compute the same negations of bitmaps, atoms, functions,
-- lists, and tuples, while open maps of one field negate to open maps of one field.
-- Their intersections fall back to BDD intersections, since the negation of a BDD
-- node is never a leaf, or intersect literals whose fields do not meet.
namespace Elixir.STTDescrProofsTest
open Lynx Lynx.Term
open BddProofs
open BddProofs
open BddProofs

open BddProofs

theorem Valid.absent {V : List (Term × Term)} (valid : Valid V) (name : String) (nb : name ≠ "bitmap")
    (na : name ≠ "atom") : mapLookup V (.atom name) = Option.none := by
  cases h : mapLookup V (.atom name) with
  | none => rfl
  | some w =>
    rcases valid.keys (.atom name) (by rw [h]; rfl) with e | e
    · cases e; exact absurd rfl nb
    · cases e; exact absurd rfl na

theorem Valid.negatable {V : List (Term × Term)} (valid : Valid V) : Negatable E V := by
  refine ⟨fun q h => ?_, valid.bitmap, valid.atom, valid.atomUnion, fun w h => ?_, fun w h => ?_, fun w h => ?_,
    fun w h => ?_, fun w h => ?_⟩
  · rcases valid.keys q h with rfl | rfl <;> simp
  · simp [valid.absent "fun" (by decide) (by decide)] at h
  · simp [valid.absent "fun" (by decide) (by decide)] at h
  · simp [valid.absent "list" (by decide) (by decide)] at h
  · simp [valid.absent "tuple" (by decide) (by decide)] at h
  · simp [valid.absent "map" (by decide) (by decide)] at h

theorem difference_term_term (d : Dispatcher) (x S : Term) :
    Elixir.Module.Types.Descr.«opt_difference/3» d x (.atom "term") S = .ok (.map []) := by
  unfold Elixir.Module.Types.Descr.«opt_difference/3»
  rfl

theorem difference_term_none (d : Dispatcher) (S : Term) :
    Elixir.Module.Types.Descr.«opt_difference/3» d (.atom "term") (.map []) S = .ok (.atom "term") := by
  unfold Elixir.Module.Types.Descr.«opt_difference/3»
  simp [Erlang.erlang.«==/2»]

end Elixir.STTDescrProofsTest

-- The top type is a subtype of a type united with its negation: each field of the top
-- type, minus what the type and its negation unite into at that field, is empty.
-- Propositional BDD unions are tautologies, while `{}` and its negation `{term, ...}`
-- are checked as concrete tuple lines.
namespace Elixir.STTDescrProofsTest
open Lynx Lynx.Term BddProofs

/-- A field of the left type whose difference with the right type is empty. -/
def Covered (d : Dispatcher) (U : List (Term × Term)) (q t : Term) : Prop :=
  ∃ u w, mapLookup U q = some u ∧ Elixir.Module.Types.Descr.«bare_difference/3» d q t u = .ok w ∧
    (w = .integer 0 ∨ w = .atom "bdd_bot" ∨
      Elixir.Module.Types.Descr.«empty_key?/3» d q w (.map []) = .ok (.atom "true"))

theorem iterator_covered (d : Dispatcher) (U : List (Term × Term)) :
    ∀ es : List (Term × Term), (∀ e ∈ es, Covered d U e.1 e.2) →
      (do
        let it ← Erlang.maps.«next/1» (Term.list (es.map fun (e : Term × Term) => .tuple #[e.1, e.2]))
        Elixir.Module.Types.Descr.«iterator_empty_difference_subtype?/3» d it (.map U) (.map [])) =
        .ok (.atom "true") := by
  intro es
  induction es with
  | nil =>
    intro _
    simp [Term.list, Erlang.maps.«next/1»]
    unfold Elixir.Module.Types.Descr.«iterator_empty_difference_subtype?/3»
    rfl
  | cons e rest ih =>
    intro all
    obtain ⟨u, w, hu, run, empty⟩ := all e (by simp)
    have tail := ih (fun e' m => all e' (by simp [m]))
    simp only [List.map, Term.list] at tail ⊢
    simp only [Erlang.maps.«next/1», Lynx.Except.ok_bind]
    rw [Elixir.Module.Types.Descr.«iterator_empty_difference_subtype?/3».eq_def]
    simp [getMapKeys_single, hu, run]
    rcases empty with h | h | h
    · simpa [h] using tail
    · simpa [h] using tail
    · refine ⟨?_, tail⟩
      by_cases h₀ : w = .integer 0
      · simp [h₀]
      · by_cases h₁ : w = .atom "bdd_bot"
        · simp [h₁]
        · right
          simp [h₀, h₁, h]

/-- The top type is a subtype of static types covering each of its fields. -/
theorem subtype_term (d : Dispatcher) (T U : List (Term × Term))
    (term : Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T))
    (static : mapLookup U (.atom "dynamic") = Option.none)
    (covered : ∀ e ∈ mapEntries T, Covered d U e.1 e.2) :
    Elixir.Module.Types.Descr.«subtype?/2» d (.atom "term") (.map U) = .ok (.atom "true") := by
  have walk := iterator_covered d U (mapEntries T) covered
  have staticT : mapLookup T (.atom "dynamic") = Option.none := by
    have := term
    simp only [Elixir.Module.Types.Descr.«unfolded_term/0»] at this
    cases this
    simp [mapLookup]
  unfold Elixir.Module.Types.Descr.«subtype?/2» Elixir.Module.Types.Descr.«subtype?/3»
  simp [term, unfold_map, Erlang.erlang.«is_map_key/2», static, staticT, any_key, Lynx.Except.andAlso,
    Erlang.erlang.«/=/2»]
  try unfold Elixir.Module.Types.Descr.«subtype_static?/2»
  rw [Elixir.Module.Types.Descr.«subtype_static?/3».eq_def]
  by_cases same : compareExact (fuel (.map U) (.map T)) (.map U) (.map T) = .eq
  · simp [Erlang.erlang.«=:=/2», same]
  · simp [Erlang.erlang.«=:=/2», same]
    rw [Elixir.Module.Types.Descr.«empty_difference_subtype?/3».eq_def]
    simp [getMapKeys_single, staticT, Erlang.maps.«iterator/1»]
    exact walk

/-- The difference of a field of the top type with a field type is empty. -/
def CoveredVal (d : Dispatcher) (q t u : Term) : Prop :=
  ∃ w, Elixir.Module.Types.Descr.«bare_difference/3» d q t u = .ok w ∧
    (w = .integer 0 ∨ w = .atom "bdd_bot" ∨
      Elixir.Module.Types.Descr.«empty_key?/3» d q w (.map []) = .ok (.atom "true"))

/-- What a field type and its negation unite into covers the field of the top type. -/
def KeyOk (dn du dc : Dispatcher) (q t x : Term) : Prop :=
  ∃ w, Elixir.Module.Types.Descr.«bare_difference/3» dn q t x = .ok w ∧
    (kept (q, w) = Bool.false → CoveredVal dc q t x) ∧
    (kept (q, w) = Bool.true → ∃ u, Elixir.Module.Types.Descr.«bare_union/3» du q x w = .ok u ∧ CoveredVal dc q t u)

theorem bitmap_absent (dc : Dispatcher) : CoveredVal dc (.atom "bitmap") (.integer 255) (.integer 255) :=
  ⟨.integer 0, by simp [Elixir.Module.Types.Descr.«bare_difference/3»]; rfl, Or.inl rfl⟩

theorem bitmap_key (dn du dc : Dispatcher) (b : Nat) (le : b ≤ 255) :
    KeyOk dn du dc (.atom "bitmap") (.integer 255) (.integer b) := by
  have band : (255 : Nat) &&& b = b := by
    rw [Nat.and_comm]
    have := Nat.and_two_pow_sub_one_eq_mod b 8
    simp at this
    omega
  refine ⟨.integer ↑(255 - b), ?_, fun k => ?_, fun _ => ?_⟩
  · simp [Elixir.Module.Types.Descr.«bare_difference/3», Erlang.erlang.«band/2», band]
    omega
  · refine ⟨.integer ↑(255 - b), ?_, ?_⟩
    · simp [Elixir.Module.Types.Descr.«bare_difference/3», Erlang.erlang.«band/2», band]; omega
    · simp [kept] at k; left; simp [k]
  · refine ⟨.integer 255, ?_, .integer 0, ?_, Or.inl rfl⟩
    · have disjoint : b &&& (255 - b) = 0 := Nat.eq_of_testBit_eq fun i => by
        rw [← band]; simp only [Nat.testBit_and, testBit_sub_and, Nat.zero_testBit]
        cases b.testBit i <;> simp
      have := add_eq_or b (255 - b) disjoint
      simp [Elixir.Module.Types.Descr.«bare_union/3», Erlang.erlang.«bor/2»]
      omega
    · simp [Elixir.Module.Types.Descr.«bare_difference/3», Erlang.erlang.«band/2»]

/-- Sets without members are empty. -/
theorem set_none {left right : Term} {f : Term → Term → Except Exception Term} {E : List (Term × Term)}
    (run : f left right = .ok (.map E)) (none : ∀ q, (mapLookup E q).isSome = Bool.false) :
    f left right = .ok (.map []) := by
  rw [run, nil_of_lookup_none E fun q => by simpa using none q]

theorem atom_absent (dc : Dispatcher) :
    CoveredVal dc (.atom "atom") (.tuple #[.atom "negation", .map []]) (.tuple #[.atom "negation", .map []]) := by
  obtain ⟨E, hE, -, m⟩ := Erlang.sets.subtract_member _ _ _ _ no_atoms no_atoms
  have run := set_none hE fun q => by rw [m]; simp [mapLookup]
  refine ⟨.integer 0, ?_, Or.inl rfl⟩
  simp [Elixir.Module.Types.Descr.«bare_difference/3», Elixir.Module.Types.Descr.«atom_difference/2», run,
    Erlang.erlang.«==/2», Lynx.Except.andAlso, Erlang.sets.«size/1»]

theorem atom_key (dn du dc : Dispatcher) (p : Bool) (S : List (Term × Term))
    (set : Lynx.Sets.elements? (.map S) = some S) :
    KeyOk dn du dc (.atom "atom") (.tuple #[.atom "negation", .map []])
      (.tuple #[.atom (if p then "union" else "negation"), .map S]) := by
  cases p
  · obtain ⟨E, hE, setE, m⟩ := Erlang.sets.subtract_member _ _ _ _ set no_atoms
    rcases union_or_empty E with ⟨s, nonzero, size⟩ | ⟨size, empty⟩
    · refine ⟨.tuple #[.atom "union", .map E], ?_, fun k => by simp [kept] at k, fun _ => ?_⟩
      · simp [Elixir.Module.Types.Descr.«bare_difference/3», Elixir.Module.Types.Descr.«atom_difference/2», hE,
          Erlang.erlang.«==/2», Lynx.Except.andAlso, size, nonzero]
      · obtain ⟨F, hF, -, mF⟩ := Erlang.sets.subtract_member _ _ _ _ set setE
        have run := set_none hF fun q => by rw [mF, m]; simp [mapLookup]
        exact ⟨_, by simp [Elixir.Module.Types.Descr.«bare_union/3», Elixir.Module.Types.Descr.«atom_union/2», run],
          atom_absent dc⟩
    · refine ⟨.integer 0, ?_, fun _ => ?_, fun k => by simp [kept] at k⟩
      · simp [Elixir.Module.Types.Descr.«bare_difference/3», Elixir.Module.Types.Descr.«atom_difference/2», hE,
          Erlang.erlang.«==/2», Lynx.Except.andAlso, size]
      · obtain rfl : S = [] := nil_of_lookup_none S fun q => by
          have := m q
          rw [empty q] at this
          simpa [mapLookup] using this
        exact atom_absent dc
  · obtain ⟨E, hE, setE, m⟩ := Erlang.sets.union_member _ _ _ _ no_atoms set
    refine ⟨.tuple #[.atom "negation", .map E], ?_, fun k => by simp [kept] at k, fun _ => ?_⟩
    · simp [Elixir.Module.Types.Descr.«bare_difference/3», Elixir.Module.Types.Descr.«atom_difference/2», hE,
        Erlang.erlang.«==/2», Lynx.Except.andAlso]
    · obtain ⟨F, hF, -, mF⟩ := Erlang.sets.subtract_member _ _ _ _ setE set
      have run := set_none hF fun q => by rw [mF, m]; simp [mapLookup]
      exact ⟨_, by simp [Elixir.Module.Types.Descr.«bare_union/3», Elixir.Module.Types.Descr.«atom_union/2», run],
        atom_absent dc⟩

theorem fun_absent (n : Nat) :
    CoveredVal (Dispatcher.ofTable Erlang.program.fun_table n) (.atom "fun") (.tuple #[.atom "negation", .map []])
      (.tuple #[.atom "negation", .map []]) := by
  have keep : Elixir.Module.Types.Descr.«fun_repr_difference/2» (Dispatcher.ofTable Erlang.program.fun_table n)
      (.map []) (.map []) = .ok (.map []) := by
    simp [Elixir.Module.Types.Descr.«fun_repr_difference/2», Erlang.maps.«fold/3»]
  refine ⟨.integer 0, ?_, Or.inl rfl⟩
  simp [Elixir.Module.Types.Descr.«bare_difference/3», Elixir.Module.Types.Descr.«fun_difference/2», keep,
    Erlang.erlang.«==/2», Erlang.erlang.«map_size/1», Lynx.Except.andAlso]

theorem fun_key (n m k : Nat) (x : Term) (field : FunField x) :
    KeyOk (Dispatcher.ofTable Erlang.program.fun_table n) (Dispatcher.ofTable Erlang.program.fun_table m)
      (Dispatcher.ofTable Erlang.program.fun_table k) (.atom "fun") (.tuple #[.atom "negation", .map []]) x := by
  obtain ⟨pos, R, rfl⟩ := field
  cases pos with
  | true =>
    obtain ⟨out, merge, look⟩ := Erlang.maps.merge_with_lookup (Dispatcher.ofTable Erlang.program.fun_table n) false
      "Elixir.Module.Types.Descr" "-fun_repr_union/2-fun-0-" #[] [] R (fun _ _ _ => .nil)
      (by intro e _ v found; simp [mapLookup] at found)
    have same : ∀ q, mapLookup R q = mapLookup out q := by
      intro q
      rw [look q, ← mapLookup_mapEntries R]
      simp only [mapLookup, equalExact_eq_decide]
      cases (mapEntries R).find? (fun e => decide (compareExact (fuel q e.1) q e.1 = .eq)) <;> simp
    refine ⟨.tuple #[.atom "negation", .map out], ?_, fun k => by simp [kept] at k, fun _ => ?_⟩
    · simp [Elixir.Module.Types.Descr.«bare_difference/3», Elixir.Module.Types.Descr.«fun_difference/2»,
        Elixir.Module.Types.Descr.«fun_repr_union/2», Elixir.Module.Types.Descr.«symmetrical_merge/3», merge,
        Erlang.erlang.«==/2», Lynx.Except.andAlso]
    · exact ⟨_, by simp [Elixir.Module.Types.Descr.«bare_union/3», Elixir.Module.Types.Descr.«fun_union/2»,
        repr_cancel m out R same], fun_absent k⟩
  | false =>
    have keep : Elixir.Module.Types.Descr.«fun_repr_difference/2» (Dispatcher.ofTable Erlang.program.fun_table n)
        (.map R) (.map []) = .ok (.map R) := by
      simp [Elixir.Module.Types.Descr.«fun_repr_difference/2», Erlang.maps.«fold/3»]
    by_cases empty : ((R.map Prod.fst).eraseDupsBy (fun a b => decide (compareExact (fuel a b) a b = .eq))).length = 0
    · refine ⟨.integer 0, ?_, fun _ => ?_, fun k => by simp [kept] at k⟩
      · simp [Elixir.Module.Types.Descr.«bare_difference/3», Elixir.Module.Types.Descr.«fun_difference/2», keep,
          Erlang.erlang.«==/2», Erlang.erlang.«map_size/1», Lynx.Except.andAlso, empty]
      · obtain rfl : R = [] := by
          cases R with
          | nil => rfl
          | cons e rest =>
            simp [List.eraseDupsBy, List.eraseDupsBy.loop] at empty
            exact (loop_ne_nil _ _ _ [] empty).elim
        exact fun_absent k
    · refine ⟨.tuple #[.atom "union", .map R], ?_, fun k => by simp [kept] at k, fun _ => ?_⟩
      · simp [Elixir.Module.Types.Descr.«bare_difference/3», Elixir.Module.Types.Descr.«fun_difference/2», keep,
          Erlang.erlang.«==/2», Erlang.erlang.«map_size/1», Lynx.Except.andAlso, empty]
      · exact ⟨_, by simp [Elixir.Module.Types.Descr.«bare_union/3», Elixir.Module.Types.Descr.«fun_union/2»,
          repr_cancel m R R (fun _ => rfl)], fun_absent k⟩

theorem list_absent (dc : Dispatcher) (k : Int) :
    CoveredVal dc (.atom "list") (.tuple #[.integer k, .atom "term", .atom "term"])
      (.tuple #[.integer k, .atom "term", .atom "term"]) :=
  ⟨.atom "bdd_bot", by simp [Elixir.Module.Types.Descr.«bare_difference/3», Elixir.Module.Types.Descr.«list_difference/2»],
    Or.inr (Or.inl rfl)⟩

theorem list_key (ops : ElemOk E K) (dn du : Dispatcher) {m : Nat} (hm : K ≤ m) (k : Int) (x : Term)
    (field : LField E x) :
    KeyOk dn du (D m) (.atom "list") (.tuple #[.integer k, .atom "term", .atom "term"]) x := by
  rcases field with ⟨k', rfl⟩ | wl
  · refine ⟨.atom "bdd_bot", ?_, fun _ => ?_, fun k => by simp [kept] at k⟩
    · simp [Elixir.Module.Types.Descr.«bare_difference/3», Elixir.Module.Types.Descr.«list_difference/2»]
    · exact ⟨.atom "bdd_bot", by
        simp [Elixir.Module.Types.Descr.«bare_difference/3», Elixir.Module.Types.Descr.«list_difference/2»],
        Or.inr (Or.inl rfl)⟩
  have wx := wl.mono fun _ h => h.1
  obtain ⟨w, run, keep, sem⟩ := neg_ok wx
  have diff : Elixir.Module.Types.Descr.«bare_difference/3» dn (.atom "list")
      (.tuple #[.integer k, .atom "term", .atom "term"]) x = .ok w := by
    simp [Elixir.Module.Types.Descr.«bare_difference/3», list_difference_bdd k wx, run]
  have ww := keep _ wx
  refine ⟨w, diff, fun kw => ⟨w, by
      simp [Elixir.Module.Types.Descr.«bare_difference/3», list_difference_bdd k wx, run], ?_⟩, fun _ => ?_⟩
  · simp [kept] at kw
    by_cases e : w = .integer 0
    · exact Or.inl e
    · exact Or.inr (Or.inl (kw e))
  obtain ⟨u, runU, keepU, semU⟩ := union_ok wx ww
  have wu := keepU _ wx ww
  have unionRun : Elixir.Module.Types.Descr.«list_union/2» x w = Elixir.Module.Types.Descr.«bdd_union/2» x w := by
    have nx := not_top_leaf wx
    have nw := not_top_leaf ww
    unfold Elixir.Module.Types.Descr.«list_union/2»
    split
    · exact (nx _ rfl).elim
    · exact (nw _ rfl).elim
    · rfl
  obtain ⟨w', runW, keepW, semW⟩ := neg_ok wu
  refine ⟨u, by simp [Elixir.Module.Types.Descr.«bare_union/3», unionRun, runU], w', ?_, Or.inr (Or.inr ?_)⟩
  · simp [Elixir.Module.Types.Descr.«bare_difference/3», list_difference_bdd k wu, runW]
  · simp only [Elixir.Module.Types.Descr.«empty_key?/3»]
    exact list_empty_unsat ops hm (keepW _ (keepU _ wl (keep _ wl))) (fun t ht => ht.2) (fun ρ resp => by
      rw [semW ρ resp, semU ρ resp, sem ρ resp]; cases eval ρ x <;> rfl) []

theorem remove_atom_leaf (s : String) (k x y : Term) :
    Elixir.Module.Types.Descr.«bdd_remove/2» (.atom s) (.tuple #[k, x, y]) = .ok (.atom s) := by
  unfold Elixir.Module.Types.Descr.«bdd_remove/2»
  unfold Elixir.Module.Types.Descr.«bdd_remove_leaf/2»
  simp [Erlang.erlang.«=:=/2»]

theorem union_bot_leaf (k x y : Term) :
    Elixir.Module.Types.Descr.«bdd_union/2» (.atom "bdd_bot") (.tuple #[k, x, y]) = .ok (.tuple #[k, x, y]) := by
  unfold Elixir.Module.Types.Descr.«bdd_union/2»
  simp [Erlang.erlang.«=:=/2»]

theorem union_leaf_bot (k x y : Term) :
    Elixir.Module.Types.Descr.«bdd_union/2» (.tuple #[k, x, y]) (.atom "bdd_bot") = .ok (.tuple #[k, x, y]) := by
  unfold Elixir.Module.Types.Descr.«bdd_union/2»
  simp [Erlang.erlang.«=:=/2»]

theorem union_two_leaves {a b : Term} (la : IsLeaf a) (lb : IsLeaf b) (lt : Term.compare (Term.fuel a b) a b = .lt) :
    ∃ h : Int, Elixir.Module.Types.Descr.«bdd_union/2» a b =
      .ok (.tuple #[.integer h, a, .atom "bdd_top", b, .atom "bdd_bot"]) := by
  have wa : Bdd (fun _ => True) a := by obtain ⟨_, _, _, rfl⟩ := la; exact Bdd.leaf_iff.mpr trivial
  have wb : Bdd (fun _ => True) b := by obtain ⟨_, _, _, rfl⟩ := lb; exact Bdd.leaf_iff.mpr trivial
  have ha : head a = some a := by obtain ⟨_, _, _, rfl⟩ := la; simp [head]
  have hb : head b = some b := by obtain ⟨_, _, _, rfl⟩ := lb; simp [head]
  have same : ¬compareExact (fuel a b) a b = .eq := fun e => by
    rw [compare_eq_of_compareExact_eq _ _ e] at lt; cases lt
  have same' : ¬compareExact (fuel b a) b a = .eq := fun e => same (Lynx.Term.compareExact_eq_symm e)
  obtain ⟨h₀, c, u, d, run, split⟩ := compare_lt wa ha hb lt
  rcases split with ⟨_, e⟩ | ⟨-, -, rfl, rfl, rfl⟩
  · obtain ⟨_, _, _, rfl⟩ := la; simp at e
  obtain ⟨h₁, node⟩ := node_new a (.atom "bdd_top") b (.atom "bdd_bot") la (Bdd.top (ok := fun _ => True))
    wb (Bdd.bot (ok := fun _ => True))
  refine ⟨h₁, ?_⟩
  obtain ⟨_, _, _, rfl⟩ := la
  obtain ⟨_, _, _, rfl⟩ := lb
  conv => lhs; unfold Elixir.Module.Types.Descr.«bdd_union/2»
  simp [Erlang.erlang.«=:=/2», run, remove_atom_leaf, union_bot_leaf, node, same']

theorem union_two_leaves_gt {a b : Term} (la : IsLeaf a) (lb : IsLeaf b) (gt : Term.compare (Term.fuel a b) a b = .gt) :
    ∃ h : Int, Elixir.Module.Types.Descr.«bdd_union/2» a b =
      .ok (.tuple #[.integer h, b, .atom "bdd_top", a, .atom "bdd_bot"]) := by
  have wa : Bdd (fun _ => True) a := by obtain ⟨_, _, _, rfl⟩ := la; exact Bdd.leaf_iff.mpr trivial
  have wb : Bdd (fun _ => True) b := by obtain ⟨_, _, _, rfl⟩ := lb; exact Bdd.leaf_iff.mpr trivial
  have ha : head a = some a := by obtain ⟨_, _, _, rfl⟩ := la; simp [head]
  have hb : head b = some b := by obtain ⟨_, _, _, rfl⟩ := lb; simp [head]
  have same : ¬compareExact (fuel a b) a b = .eq := fun e => by
    rw [compare_eq_of_compareExact_eq _ _ e] at gt; cases gt
  have same' : ¬compareExact (fuel b a) b a = .eq := fun e => same (Lynx.Term.compareExact_eq_symm e)
  obtain ⟨h₀, c, u, d, run, split⟩ := compare_gt wb ha hb gt
  rcases split with ⟨_, e⟩ | ⟨-, -, rfl, rfl, rfl⟩
  · obtain ⟨_, _, _, rfl⟩ := lb; simp at e
  obtain ⟨h₁, node⟩ := node_new b (.atom "bdd_top") a (.atom "bdd_bot") lb (Bdd.top (ok := fun _ => True))
    wa (Bdd.bot (ok := fun _ => True))
  refine ⟨h₁, ?_⟩
  obtain ⟨_, _, _, rfl⟩ := la
  obtain ⟨_, _, _, rfl⟩ := lb
  conv => lhs; unfold Elixir.Module.Types.Descr.«bdd_union/2»
  simp [Erlang.erlang.«=:=/2», run, remove_atom_leaf, union_leaf_bot, node, same']

theorem inter_bot_any (b : Term) :
    Elixir.Module.Types.Descr.«bdd_intersection/2» (.atom "bdd_bot") b = .ok (.atom "bdd_bot") := by
  unfold Elixir.Module.Types.Descr.«bdd_intersection/2»
  by_cases e : compareExact (fuel b (.atom "bdd_bot")) b (.atom "bdd_bot") = .eq
  · simp [Erlang.erlang.«=:=/2», e]
  · simp [Erlang.erlang.«=:=/2», e]
    split <;> simp_all

theorem inter_top_any (b : Term) :
    Elixir.Module.Types.Descr.«bdd_intersection/2» (.atom "bdd_top") b = .ok b := by
  unfold Elixir.Module.Types.Descr.«bdd_intersection/2»
  by_cases e : compareExact (fuel b (.atom "bdd_top")) b (.atom "bdd_top") = .eq
  · have := (compareExact_eq_atom _ _).mp e; subst this; simp [Erlang.erlang.«=:=/2»]
  · simp [Erlang.erlang.«=:=/2», e]

/-- The negation of the union of two leaves negates each in turn. -/
theorem neg_union_leaves {a b : Term} (la : IsLeaf a) (lb : IsLeaf b) (lt : Term.compare (Term.fuel a b) a b = .lt) (h : Int) :
    ∃ h₁ h₂ : Int, Elixir.Module.Types.Descr.«bdd_negation/1» (.tuple #[.integer h, a, .atom "bdd_top", b, .atom "bdd_bot"]) =
      .ok (.tuple #[.integer h₁, a, .atom "bdd_bot", .atom "bdd_bot",
        .tuple #[.integer h₂, b, .atom "bdd_bot", .atom "bdd_bot", .atom "bdd_top"]]) := by
  obtain ⟨hA, nodeA⟩ := node_new a (.atom "bdd_bot") (.atom "bdd_bot") (.atom "bdd_top") la
    (Bdd.bot (ok := fun _ => True)) (Bdd.bot (ok := fun _ => True)) (Bdd.top (ok := fun _ => True))
  obtain ⟨hB, nodeB⟩ := node_new b (.atom "bdd_bot") (.atom "bdd_bot") (.atom "bdd_top") lb
    (Bdd.bot (ok := fun _ => True)) (Bdd.bot (ok := fun _ => True)) (Bdd.top (ok := fun _ => True))
  let nB : Term := .tuple #[.integer hB, b, .atom "bdd_bot", .atom "bdd_bot", .atom "bdd_top"]
  have wnB : Bdd (fun _ => True) nB := by
    obtain ⟨_, _, _, rfl⟩ := lb
    simp [nB, Bdd, IsLeaf]
  have wnA : Bdd (fun _ => True) (.tuple #[.integer hA, a, .atom "bdd_bot", .atom "bdd_bot", .atom "bdd_top"]) := by
    obtain ⟨_, _, _, rfl⟩ := la
    simp [Bdd, IsLeaf]
  obtain ⟨h₀, c, u, d, run, split⟩ := compare_lt (b := nB) wnA (by simp [head]) (by simp [nB, head]) lt
  rcases split with ⟨_, e⟩ | ⟨e, -⟩
  · simp at e
    obtain ⟨-, rfl, rfl, rfl⟩ := e
    obtain ⟨h₃, node3⟩ := node_new a (.atom "bdd_bot") (.atom "bdd_bot") nB la
      (Bdd.bot (ok := fun _ => True)) (Bdd.bot (ok := fun _ => True)) wnB
    refine ⟨h₃, hB, ?_⟩
    have notSame : ¬compareExact (fuel nB (.tuple #[.integer hA, a, .atom "bdd_bot", .atom "bdd_bot", .atom "bdd_top"])) nB (.tuple #[.integer hA, a, .atom "bdd_bot", .atom "bdd_bot", .atom "bdd_top"]) = .eq := by
      intro e
      obtain ⟨_, _, _, _, _, e', b₁, -⟩ := tuple5_exact e
      simp at e'
      obtain ⟨-, rfl, -⟩ := e'
      rw [compare_eq_of_compareExact_eq _ _ (Lynx.Term.compareExact_eq_symm b₁)] at lt
      cases lt
    have inter : Elixir.Module.Types.Descr.«bdd_intersection/2»
        (.tuple #[.integer hA, a, .atom "bdd_bot", .atom "bdd_bot", .atom "bdd_top"]) nB =
          .ok (.tuple #[.integer h₃, a, .atom "bdd_bot", .atom "bdd_bot", nB]) := by
      conv => lhs; unfold Elixir.Module.Types.Descr.«bdd_intersection/2»
      simp [nB, Erlang.erlang.«=:=/2», notSame, run, inter_bot_any, inter_top_any, node3]
    have negTop : Elixir.Module.Types.Descr.«bdd_negation/1» (.atom "bdd_top") = .ok (.atom "bdd_bot") := by
      unfold Elixir.Module.Types.Descr.«bdd_negation/1»; rfl
    have negBot : Elixir.Module.Types.Descr.«bdd_negation/1» (.atom "bdd_bot") = .ok (.atom "bdd_top") := by
      unfold Elixir.Module.Types.Descr.«bdd_negation/1»; rfl
    have negB : Elixir.Module.Types.Descr.«bdd_negation/1» b = .ok nB := by
      obtain ⟨_, _, _, rfl⟩ := lb
      unfold Elixir.Module.Types.Descr.«bdd_negation/1»
      simpa using nodeB
    conv => lhs; unfold Elixir.Module.Types.Descr.«bdd_negation/1»
    simp [negTop, negBot, nodeA, negB, inter, Erlang.erlang.«=:=/2», nB]
  · obtain ⟨_, _, _, rfl⟩ := la
    simp at e

theorem inter_term (d : Dispatcher) :
    Elixir.Module.Types.Descr.«bare_intersection/2» d (.atom "term") (.atom "term") = .ok (.atom "term") := by
  unfold Elixir.Module.Types.Descr.«bare_intersection/2»; rfl

theorem meets_term (d : Dispatcher) (S e : Term) (he : e = .nil ∨ e = Term.list [.atom "term"]) :
    Elixir.Module.Types.Descr.«tuple_elements_meets/4» d e (Term.list [.atom "term"]) .nil S =
      .ok (Term.list [.atom "term"]) := by
  have seenTerm : Elixir.Module.Types.Descr.«empty_seen?/2» d (.atom "term") S = .ok (.atom "false") := by
    unfold Elixir.Module.Types.Descr.«empty_seen?/2»; rfl
  rcases he with rfl | rfl <;>
  · rw [Elixir.Module.Types.Descr.«tuple_elements_meets/4».eq_def]
    simp [Term.list, inter_term, seenTerm, isMember]
    rw [Elixir.Module.Types.Descr.«tuple_elements_meets/4».eq_def]
    rfl

theorem meets_nil (d : Dispatcher) (e S : Term) :
    Elixir.Module.Types.Descr.«tuple_elements_meets/4» d e .nil .nil S = .ok .nil := by
  rw [Elixir.Module.Types.Descr.«tuple_elements_meets/4».eq_def]; rfl

theorem elements_term (d : Dispatcher) (acc tag negs S e : Term) (he : e = .nil ∨ e = Term.list [.atom "term"]) :
    Elixir.Module.Types.Descr.«tuple_elements_empty?/7» d acc tag e (Term.list [.atom "term"])
      (Term.list [.atom "term"]) negs S = .ok (.atom "true") := by
  have diff : Elixir.Module.Types.Descr.«bare_difference/2» d (.atom "term") (.atom "term") = .ok (.map []) := by
    unfold Elixir.Module.Types.Descr.«bare_difference/2»; rfl
  have seenNone : Elixir.Module.Types.Descr.«empty_seen?/2» d (.map []) S = .ok (.atom "true") := by
    unfold Elixir.Module.Types.Descr.«empty_seen?/2»
    simp [getMapKeys, Erlang.erlang.«==/2»]
  rcases he with rfl | rfl <;>
  · rw [Elixir.Module.Types.Descr.«tuple_elements_empty?/7».eq_def]
    simp [Term.list, diff, seenNone, isMember]
    rw [Elixir.Module.Types.Descr.«tuple_elements_empty?/7».eq_def]
    rfl

theorem elements_nil (d : Dispatcher) (acc tag e m negs S : Term) :
    Elixir.Module.Types.Descr.«tuple_elements_empty?/7» d acc tag e .nil m negs S = .ok (.atom "true") := by
  rw [Elixir.Module.Types.Descr.«tuple_elements_empty?/7».eq_def]; rfl

theorem cmp10 : Ord.compare (1 : Int) 0 = .gt := by decide
theorem cmp01 : Ord.compare (0 : Int) 1 = .lt := by decide
theorem cmp11 : Ord.compare (1 : Int) 1 = .eq := by decide

theorem dup_zero : Erlang.lists.«duplicate/2» (.integer 0) (.atom "term") = .ok .nil := by
  simp [Erlang.lists.«duplicate/2», Erlang.erlang.«>=/2», Erlang.erlang.«and/2»]
  rw [Erlang.lists.«duplicate/3».eq_def]
  simp

theorem dup_one : Erlang.lists.«duplicate/2» (.integer 1) (.atom "term") = .ok (Term.list [.atom "term"]) := by
  simp [Erlang.lists.«duplicate/2», Erlang.erlang.«>=/2», Erlang.erlang.«and/2», cmp10]
  rw [Erlang.lists.«duplicate/3».eq_def]
  simp
  rw [Erlang.lists.«duplicate/3».eq_def]
  simp [Term.list]

theorem fill_zero : Elixir.Module.Types.Descr.«tuple_fill/2» .nil (.integer 0) = .ok .nil := by
  simp [Elixir.Module.Types.Descr.«tuple_fill/2», Erlang.erlang.«length/1», Erlang.erlang.«</2»,
    dup_zero, Erlang.erlang.«++/2»]

theorem fill_one : Elixir.Module.Types.Descr.«tuple_fill/2» .nil (.integer 1) = .ok (Term.list [.atom "term"]) := by
  simp [Elixir.Module.Types.Descr.«tuple_fill/2», Erlang.erlang.«length/1», Erlang.erlang.«</2»,
    dup_one, Erlang.erlang.«++/2», cmp10]

theorem line_lt (d : Dispatcher) (k H : Int) (S : Term) :
    Elixir.Module.Types.Descr.«tuple_line_negs_empty?/4» d (.atom "open") .nil
      (.cons (.tuple #[.integer H, .atom "open", Term.list [.atom "term"]])
        (.cons (.tuple #[.integer k, .atom "closed", .nil]) .nil)) S = .ok (.atom "true") := by
  simp [Elixir.Module.Types.Descr.«tuple_line_negs_empty?/4», Erlang.erlang.«length/1», Lynx.Except.orElse,
    Lynx.Except.andAlso, Erlang.erlang.«==/2», Erlang.erlang.«</2», Erlang.erlang.«>/2»,
    meets_nil, meets_term d S _ (Or.inl rfl), elements_term d _ _ _ S _ (Or.inl rfl),
    Elixir.Module.Types.Descr.«tuple_empty_arity?/7»,
    Elixir.Module.Types.Descr.«tuple_empty_sizes?/5», fill_zero, cmp01,
    elements_nil]

theorem line_gt (d : Dispatcher) (k H : Int) (S : Term) :
    Elixir.Module.Types.Descr.«tuple_line_negs_empty?/4» d (.atom "open") .nil
      (.cons (.tuple #[.integer k, .atom "closed", .nil])
        (.cons (.tuple #[.integer H, .atom "open", Term.list [.atom "term"]]) .nil)) S = .ok (.atom "true") := by
  simp [Elixir.Module.Types.Descr.«tuple_line_negs_empty?/4», Erlang.erlang.«length/1», Lynx.Except.orElse,
    Lynx.Except.andAlso, Erlang.erlang.«==/2», Erlang.erlang.«</2», Erlang.erlang.«>/2», elements_nil,
    Elixir.Module.Types.Descr.«tuple_empty_arity?/7»,
    Elixir.Module.Types.Descr.«tuple_empty_sizes?/5», fill_one,
    meets_nil, meets_term d S _ (Or.inr rfl), elements_nil, elements_term d _ _ _ S _ (Or.inr rfl)]

theorem special_lt (d : Dispatcher) (h₁ h₂ k H : Int) :
    Elixir.Module.Types.Descr.«tuple_empty?/2» d
      (.tuple #[.integer h₁, .tuple #[.integer k, .atom "closed", .nil], .atom "bdd_bot", .atom "bdd_bot",
        .tuple #[.integer h₂, .tuple #[.integer H, .atom "open", Term.list [.atom "term"]], .atom "bdd_bot",
          .atom "bdd_bot", .atom "bdd_top"]]) (.map []) = .ok (.atom "true") := by
  unfold Elixir.Module.Types.Descr.«tuple_empty?/2» Elixir.Module.Types.Descr.«bdd_empty?/3»
      Elixir.Module.Types.Descr.«bdd_line_top/1»
  simp [Elixir.Module.Types.Descr.«empty_bdd_seen_key/2», Erlang.erlang.«is_map_key/2», Term.false,
    Erlang.maps.«put/3»]
  simp [Elixir.Module.Types.Descr.«bdd_lines_empty?/6», Elixir.Module.Types.Descr.«bdd_line_intersection/4»,
    Elixir.Module.Types.Descr.«bdd_line_empty?/4», Elixir.Module.Types.Descr.«tuple_line_intersection/3»,
    Erlang.erlang.«length/1», Elixir.Module.Types.Descr.«tuple_sizes_strategy/4»,
    Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Except.andAlso, Elixir.Module.Types.Descr.«zip_intersection/4»,
    Erlang.lists.«reverse/2», Elixir.Module.Types.Descr.«tuple_line_empty?/4»,
    Elixir.Module.Types.Descr.«tuple_line_elements_empty?/2», any_nil]
  rw [line_lt]; rfl

theorem special_gt (d : Dispatcher) (h₁ h₂ k H : Int) :
    Elixir.Module.Types.Descr.«tuple_empty?/2» d
      (.tuple #[.integer h₁, .tuple #[.integer H, .atom "open", Term.list [.atom "term"]], .atom "bdd_bot", .atom "bdd_bot",
        .tuple #[.integer h₂, .tuple #[.integer k, .atom "closed", .nil], .atom "bdd_bot",
          .atom "bdd_bot", .atom "bdd_top"]]) (.map []) = .ok (.atom "true") := by
  unfold Elixir.Module.Types.Descr.«tuple_empty?/2» Elixir.Module.Types.Descr.«bdd_empty?/3»
      Elixir.Module.Types.Descr.«bdd_line_top/1»
  simp [Elixir.Module.Types.Descr.«empty_bdd_seen_key/2», Erlang.erlang.«is_map_key/2», Term.false,
    Erlang.maps.«put/3»]
  simp [Elixir.Module.Types.Descr.«bdd_lines_empty?/6», Elixir.Module.Types.Descr.«bdd_line_intersection/4»,
    Elixir.Module.Types.Descr.«bdd_line_empty?/4», Elixir.Module.Types.Descr.«tuple_line_intersection/3»,
    Erlang.erlang.«length/1», Elixir.Module.Types.Descr.«tuple_sizes_strategy/4»,
    Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Except.andAlso, Elixir.Module.Types.Descr.«zip_intersection/4»,
    Erlang.lists.«reverse/2», Elixir.Module.Types.Descr.«tuple_line_empty?/4»,
    Elixir.Module.Types.Descr.«tuple_line_elements_empty?/2», any_nil]
  rw [line_gt]; rfl

/-- The difference of all tuples with a tautology of tuple literals is empty. -/
theorem tuple_taut (ops : ElemOk E K) {m : Nat} (hm : K + 1 ≤ m) {u : Term} (wu : Bdd (TupleOk E) u) (taut : ∀ ρ, Resp ρ → eval ρ u = Bool.true) :
    CoveredVal (D m) (.atom "tuple")
      (.tuple #[.integer 61102469, .atom "open", .nil]) u := by
  rcases wu.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h, lit, c, d, e, rfl⟩
  · refine ⟨.atom "bdd_bot", ?_, Or.inr (Or.inl rfl)⟩
    simp [Elixir.Module.Types.Descr.«bare_difference/3»]
    unfold Elixir.Module.Types.Descr.«tuple_difference/2»
    simp [diff_leaf_top]
  · have := taut _ (resp_const Bool.false); simp at this
  · have := taut _ (resp_const Bool.false); simp [eval] at this
  · obtain ⟨w, run, keep, sem⟩ := neg_ok wu
    refine ⟨w, ?_, Or.inr (Or.inr ?_)⟩
    · simp [Elixir.Module.Types.Descr.«bare_difference/3»]
      unfold Elixir.Module.Types.Descr.«tuple_difference/2»
      simp [run]
    · simp only [Elixir.Module.Types.Descr.«empty_key?/3»]
      exact tuple_empty_unsat ops (keep _ wu) (fun _ h => h.1) (fun ρ resp => by rw [sem ρ resp, taut ρ resp]; rfl) m [] hm

theorem tuple_absent (n : Nat) :
    CoveredVal (Dispatcher.ofTable Erlang.program.fun_table n) (.atom "tuple")
      (.tuple #[.integer 61102469, .atom "open", .nil]) (.tuple #[.integer 61102469, .atom "open", .nil]) :=
  ⟨.atom "bdd_bot", by simp [Elixir.Module.Types.Descr.«bare_difference/3», Elixir.Module.Types.Descr.«tuple_difference/2»],
    Or.inr (Or.inl rfl)⟩

/-- A tuple BDD that is neither bottom, top, nor `{}` has its negation as difference. -/
theorem tuple_key_neg (ops : ElemOk E K) (dn du : Dispatcher) {m : Nat} (hm : K + 1 ≤ m) (x : Term) (wx : Bdd (TupleOk E) x)
    (run : Elixir.Module.Types.Descr.«tuple_difference/2» (.tuple #[.integer 61102469, .atom "open", .nil]) x =
      Elixir.Module.Types.Descr.«bdd_negation/1» x) :
    KeyOk dn du (D m) (.atom "tuple")
      (.tuple #[.integer 61102469, .atom "open", .nil]) x := by
  have notTop := not_top_of_ok wx fun t h => h.2
  obtain ⟨w, neg, keep, sem⟩ := neg_ok wx
  have ww := keep _ wx
  have diff : ∀ d, Elixir.Module.Types.Descr.«bare_difference/3» d (.atom "tuple")
      (.tuple #[.integer 61102469, .atom "open", .nil]) x = .ok w := by
    intro d; simp [Elixir.Module.Types.Descr.«bare_difference/3», run, neg]
  refine ⟨w, diff _, fun kw => ⟨w, diff _, ?_⟩, fun _ => ?_⟩
  · rcases dropped kw with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  obtain ⟨u, runU, keepU, semU⟩ := union_ok wx ww
  have wu := keepU _ wx ww
  refine ⟨u, ?_, tuple_taut ops hm wu fun ρ resp => ?_⟩
  · simp [Elixir.Module.Types.Descr.«bare_union/3», tuple_union_bdd notTop (not_top_of_ok ww fun t h => h.2), runU]
  · rw [semU ρ resp, sem ρ resp]; cases eval ρ x <;> rfl

theorem tuple_key (ops : ElemOk E K) (dn du : Dispatcher) {m : Nat} (hm : K + 1 ≤ m) (x : Term) (field : TupleField E x) :
    KeyOk dn du (D m) (.atom "tuple")
      (.tuple #[.integer 61102469, .atom "open", .nil]) x := by
  rcases field with ⟨k, rfl⟩ | wx
  · have diff : ∀ d, Elixir.Module.Types.Descr.«bare_difference/3» d (.atom "tuple")
        (.tuple #[.integer 61102469, .atom "open", .nil]) (.tuple #[.integer k, .atom "open", .nil]) =
          .ok (.atom "bdd_bot") := by
      intro d; simp [Elixir.Module.Types.Descr.«bare_difference/3», Elixir.Module.Types.Descr.«tuple_difference/2»]
    exact ⟨_, diff _, fun _ => ⟨_, diff _, Or.inr (Or.inl rfl)⟩, fun k => by simp [kept] at k⟩
  have notTop := not_top_of_ok wx fun t h => h.2
  rcases wx.shape with rfl | rfl | ⟨k, tg, l, rfl⟩ | ⟨h, lit, c, u, d, rfl⟩
  · have diff : ∀ d, Elixir.Module.Types.Descr.«bare_difference/3» d (.atom "tuple")
        (.tuple #[.integer 61102469, .atom "open", .nil]) (.atom "bdd_top") = .ok (.atom "bdd_bot") := by
      intro d
      simp [Elixir.Module.Types.Descr.«bare_difference/3»]
      unfold Elixir.Module.Types.Descr.«tuple_difference/2»
      simp [diff_leaf_top]
    exact ⟨_, diff _, fun _ => ⟨_, diff _, Or.inr (Or.inl rfl)⟩, fun k => by simp [kept] at k⟩
  · refine ⟨.tuple #[.integer 61102469, .atom "open", .nil], ?_, fun k => by simp [kept] at k, fun _ => ?_⟩
    · simp [Elixir.Module.Types.Descr.«bare_difference/3»]
      unfold Elixir.Module.Types.Descr.«tuple_difference/2»
      simp [diff_leaf_bot]
    · exact ⟨_, by simp [Elixir.Module.Types.Descr.«bare_union/3», Elixir.Module.Types.Descr.«tuple_union/2»],
        tuple_absent _⟩
  · obtain ⟨⟨k', tag, ls, e, tags, elems⟩, notTopX⟩ := Bdd.leaf_iff.mp wx
    simp at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    by_cases special : tag = "closed" ∧ ls = []
    · obtain ⟨rfl, rfl⟩ := special
      obtain ⟨hash, hrun, -⟩ := Erlang.erlang.phash2_range (.cons (.atom "open") (Term.list [.atom "term"]))
      let W : Term := .tuple #[.integer ((1 <<< 27) + hash), .atom "open", Term.list [.atom "term"]]
      have diff : ∀ d, Elixir.Module.Types.Descr.«bare_difference/3» d (.atom "tuple")
          (.tuple #[.integer 61102469, .atom "open", .nil]) (.tuple #[.integer k, .atom "closed", Term.list []]) =
            .ok W := by
        intro d
        simp [Elixir.Module.Types.Descr.«bare_difference/3»]
        unfold Elixir.Module.Types.Descr.«tuple_difference/2»
        simp [Erlang.erlang.«==/2», Elixir.Module.Types.Descr.«bdd_leaf_new/2», hrun,
          Elixir.Module.Types.Descr.«bdd_leaf_key/2», Erlang.erlang.«is_list/1»,
          Erlang.erlang.«length/1», Erlang.erlang.«bsl/2», W]
        rfl
      refine ⟨W, diff _, fun k => by simp [kept, W] at k, fun _ => ?_⟩
      have lX : IsLeaf (.tuple #[.integer k, .atom "closed", Term.list []]) := ⟨_, _, _, rfl⟩
      have lW : IsLeaf W := ⟨_, _, _, rfl⟩
      have unionRun : ∀ u, Elixir.Module.Types.Descr.«bdd_union/2» (.tuple #[.integer k, .atom "closed", Term.list []]) W = .ok u →
          Elixir.Module.Types.Descr.«bare_union/3» du (.atom "tuple") (.tuple #[.integer k, .atom "closed", Term.list []]) W =
            .ok u := by
        intro u run
        simp [Elixir.Module.Types.Descr.«bare_union/3»]
        rw [tuple_union_bdd notTop (by intro k e; simp [W] at e)]
        exact run
      by_cases order : k ≤ (1 <<< 27) + hash
      · have lt : Term.compare (Term.fuel (.tuple #[.integer k, .atom "closed", Term.list []]) W) (.tuple #[.integer k, .atom "closed", Term.list []]) W = .lt := by
          have ca : Term.compare (Term.fuel (Term.atom "closed") (.atom "open")) (Term.atom "closed") (.atom "open") = .lt := by cbv
          simp [W, compare_tuple, List.compareLex_cons_cons, ca]
          have order' : k ≤ 134217728 + (hash : Int) := by simpa using order
          rcases Int.lt_or_eq_of_le order' with o | o
          · simp [Int.compare_eq_lt.mpr o]
          · rw [o]; simp
        obtain ⟨h, run⟩ := union_two_leaves lX lW lt
        obtain ⟨h₁, h₂, neg⟩ := neg_union_leaves lX lW lt h
        refine ⟨_, unionRun _ run, .tuple #[.integer h₁, (.tuple #[.integer k, .atom "closed", Term.list []]), .atom "bdd_bot", .atom "bdd_bot",
          .tuple #[.integer h₂, W, .atom "bdd_bot", .atom "bdd_bot", .atom "bdd_top"]], ?_, Or.inr (Or.inr ?_)⟩
        · simp [Elixir.Module.Types.Descr.«bare_difference/3»]
          unfold Elixir.Module.Types.Descr.«tuple_difference/2»
          simp [neg]
        · simp only [Elixir.Module.Types.Descr.«empty_key?/3»]
          exact special_lt _ _ _ _ _
      · have lt : Term.compare (Term.fuel W (.tuple #[.integer k, .atom "closed", Term.list []])) W (.tuple #[.integer k, .atom "closed", Term.list []]) = .lt := by
          have o : 134217728 + (hash : Int) < k := by simp at order; omega
          simp [W, compare_tuple, List.compareLex_cons_cons, Int.compare_eq_lt.mpr o]
        have gt : Term.compare (Term.fuel (.tuple #[.integer k, .atom "closed", Term.list []]) W) (.tuple #[.integer k, .atom "closed", Term.list []]) W = .gt := by
          rw [Lynx.Term.compare_gt_iff_lt]; exact lt
        obtain ⟨h, run⟩ := union_two_leaves_gt lX lW gt
        obtain ⟨h₁, h₂, neg⟩ := neg_union_leaves lW lX lt h
        refine ⟨_, unionRun _ run, .tuple #[.integer h₁, W, .atom "bdd_bot", .atom "bdd_bot",
          .tuple #[.integer h₂, (.tuple #[.integer k, .atom "closed", Term.list []]), .atom "bdd_bot", .atom "bdd_bot", .atom "bdd_top"]], ?_, Or.inr (Or.inr ?_)⟩
        · simp [Elixir.Module.Types.Descr.«bare_difference/3»]
          unfold Elixir.Module.Types.Descr.«tuple_difference/2»
          simp [neg]
        · simp only [Elixir.Module.Types.Descr.«empty_key?/3»]
          exact special_gt _ _ _ _ _
    · have notSpecial : ∀ k₁, Term.tuple #[.integer k, .atom tag, Term.list ls] ≠
          .tuple #[k₁, .atom "closed", .nil] := by
        intro k₁ e
        simp at e
        apply special
        refine ⟨e.2.1, ?_⟩
        cases ls <;> simp_all [Term.list]
      refine tuple_key_neg ops dn du hm _ wx ?_
      unfold Elixir.Module.Types.Descr.«tuple_difference/2»
      split
      · next _ _ e =>
        exfalso
        simp at e
        obtain ⟨-, rfl, hl⟩ := e
        exact notTopX ⟨_, by rw [hl]⟩
      · next _ _ e => exact (notSpecial _ e).elim
      · rename_i heq; simp only [Term.tuple.injEq] at heq; subst heq; rfl
      · next h₁ => exact (h₁ _ _ rfl rfl).elim
  · refine tuple_key_neg ops dn du hm _ wx ?_
    unfold Elixir.Module.Types.Descr.«tuple_difference/2»
    simp

theorem map_taut (ops : ElemOk E K) {m : Nat} (hm : K + 2 ≤ m) {u : Term} (wu : Bdd (MapOk E) u) (taut : ∀ ρ, Resp ρ → eval ρ u = Bool.true) :
    CoveredVal (D m) (.atom "map")
      (.tuple #[.integer 61102469, .atom "open", .nil]) u := by
  rcases wu.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h, lit, c, d, e, rfl⟩
  · refine ⟨.atom "bdd_bot", ?_, Or.inr (Or.inl rfl)⟩
    simp [Elixir.Module.Types.Descr.«bare_difference/3»]
    unfold Elixir.Module.Types.Descr.«map_difference/2»
    simp [diff_leaf_top]
  · have := taut _ (resp_const Bool.false); simp at this
  · have := taut _ (resp_const Bool.false); simp [eval] at this
  · obtain ⟨w, run, keep, sem⟩ := neg_ok wu
    refine ⟨w, ?_, Or.inr (Or.inr ?_)⟩
    · simp [Elixir.Module.Types.Descr.«bare_difference/3»]
      unfold Elixir.Module.Types.Descr.«map_difference/2»
      simp [run]
    · simp only [Elixir.Module.Types.Descr.«empty_key?/3»]
      exact map_empty_unsat ops (keep _ wu) (fun _ h => h.1) (fun ρ resp => by rw [sem ρ resp, taut ρ resp]; rfl) m [] hm

theorem map_absent (n : Nat) :
    CoveredVal (Dispatcher.ofTable Erlang.program.fun_table n) (.atom "map")
      (.tuple #[.integer 61102469, .atom "open", .nil]) (.tuple #[.integer 61102469, .atom "open", .nil]) :=
  ⟨.atom "bdd_bot", by simp [Elixir.Module.Types.Descr.«bare_difference/3», Elixir.Module.Types.Descr.«map_difference/2»],
    Or.inr (Or.inl rfl)⟩

theorem map_key (ops : ElemOk E K) (dn du : Dispatcher) {m : Nat} (hm : K + 2 ≤ m) (x : Term) (field : MapField E x) :
    KeyOk dn du (D m) (.atom "map")
      (.tuple #[.integer 61102469, .atom "open", .nil]) x := by
  rcases field with ⟨k, rfl⟩ | wx
  · have diff : ∀ d, Elixir.Module.Types.Descr.«bare_difference/3» d (.atom "map")
        (.tuple #[.integer 61102469, .atom "open", .nil]) (.tuple #[.integer k, .atom "open", .nil]) =
          .ok (.atom "bdd_bot") := by
      intro d; simp [Elixir.Module.Types.Descr.«bare_difference/3», Elixir.Module.Types.Descr.«map_difference/2»]
    exact ⟨_, diff _, fun _ => ⟨_, diff _, Or.inr (Or.inl rfl)⟩, fun k => by simp [kept] at k⟩
  have notTop := not_top_of_ok wx fun t h => h.2
  have neg : (∃ h lit c u d, x = .tuple #[.integer h, lit, c, u, d]) ∨ (∃ k x₁ y₁, x = .tuple #[.integer k, x₁, y₁]) →
      KeyOk dn du (D m) (.atom "map")
        (.tuple #[.integer 61102469, .atom "open", .nil]) x := by
    intro shape
    obtain ⟨w, neg, keep, sem⟩ := neg_ok wx
    have ww := keep _ wx
    have run : Elixir.Module.Types.Descr.«map_difference/2» (.tuple #[.integer 61102469, .atom "open", .nil]) x =
        .ok w := by
      unfold Elixir.Module.Types.Descr.«map_difference/2»
      rcases shape with ⟨h, lit, c, u, d, rfl⟩ | ⟨k, x₁, y₁, rfl⟩
      · simp [neg]
      · split
        · next _ _ e => exact (notTop _ e).elim
        · rename_i heq; simp only [Term.tuple.injEq] at heq; subst heq; exact neg
        · next h₁ => exact (h₁ _ _ rfl rfl).elim
    have diff : ∀ d, Elixir.Module.Types.Descr.«bare_difference/3» d (.atom "map")
        (.tuple #[.integer 61102469, .atom "open", .nil]) x = .ok w := by
      intro d; simp [Elixir.Module.Types.Descr.«bare_difference/3», run]
    refine ⟨w, diff _, fun kw => ⟨w, diff _, ?_⟩, fun _ => ?_⟩
    · rcases dropped kw with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    obtain ⟨u, runU, keepU, semU⟩ := union_ok wx ww
    have wu := keepU _ wx ww
    refine ⟨u, ?_, map_taut ops hm wu fun ρ resp => ?_⟩
    · simp [Elixir.Module.Types.Descr.«bare_union/3», map_union_bdd notTop (not_top_of_ok ww fun t h => h.2), runU]
    · rw [semU ρ resp, sem ρ resp]; cases eval ρ x <;> rfl
  rcases wx.shape with rfl | rfl | ⟨k, tg, l, rfl⟩ | ⟨h, lit, c, u, d, rfl⟩
  · have diff : ∀ d, Elixir.Module.Types.Descr.«bare_difference/3» d (.atom "map")
        (.tuple #[.integer 61102469, .atom "open", .nil]) (.atom "bdd_top") = .ok (.atom "bdd_bot") := by
      intro d
      simp [Elixir.Module.Types.Descr.«bare_difference/3»]
      unfold Elixir.Module.Types.Descr.«map_difference/2»
      simp [diff_leaf_top]
    exact ⟨_, diff _, fun _ => ⟨_, diff _, Or.inr (Or.inl rfl)⟩, fun k => by simp [kept] at k⟩
  · refine ⟨.tuple #[.integer 61102469, .atom "open", .nil], ?_, fun k => by simp [kept] at k, fun _ => ?_⟩
    · simp [Elixir.Module.Types.Descr.«bare_difference/3»]
      unfold Elixir.Module.Types.Descr.«map_difference/2»
      simp [diff_leaf_bot]
    · exact ⟨_, by simp [Elixir.Module.Types.Descr.«bare_union/3», Elixir.Module.Types.Descr.«map_union/2»],
        map_absent _⟩
  · exact neg (Or.inr ⟨_, _, _, rfl⟩)
  · exact neg (Or.inl ⟨_, _, _, _, _, rfl⟩)

/-- Unions of static types merge their fields, uniting those in both. -/
theorem union_lookup (depth : Nat) (L R : List (Term × Term))
    (staticL : mapLookup L (.atom "dynamic") = Option.none) (staticR : mapLookup R (.atom "dynamic") = Option.none)
    (calls : ∀ q x y, mapLookup L q = some x → mapLookup R q = some y →
      ∃ u, Elixir.Module.Types.Descr.«bare_union/3» (Dispatcher.ofTable Erlang.program.fun_table depth) q x y = .ok u) :
    ∃ U, Elixir.Module.Types.Descr.«bare_union/2» (Dispatcher.ofTable Erlang.program.fun_table (depth + 1))
        (.map L) (.map R) = .ok (.map U) ∧
      ∀ name, (mapLookup R (.atom name) = Option.none → mapLookup U (.atom name) = mapLookup L (.atom name)) ∧
        (∀ y, mapLookup R (.atom name) = some y → mapLookup L (.atom name) = Option.none →
          mapLookup U (.atom name) = some y) ∧
        (∀ x y u, mapLookup L (.atom name) = some x → mapLookup R (.atom name) = some y →
          Elixir.Module.Types.Descr.«bare_union/3» (Dispatcher.ofTable Erlang.program.fun_table depth) (.atom name) x y =
            .ok u → mapLookup U (.atom name) = some u) := by
  let g : Term → Term → Term → Term := fun k₀ v₁ v₂ =>
    match Elixir.Module.Types.Descr.«bare_union/3» (Dispatcher.ofTable Erlang.program.fun_table depth) k₀ v₁ v₂ with
    | .ok w => w
    | .error _ => .nil
  have value : ∀ q x y u, Elixir.Module.Types.Descr.«bare_union/3» (Dispatcher.ofTable Erlang.program.fun_table depth)
      q x y = .ok u → g q x y = u := by
    intro q x y u run; simp [g, run]
  obtain ⟨U, run, look⟩ : ∃ U, Elixir.Module.Types.Descr.«bare_union/2»
      (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) (.map L) (.map R) = .ok (.map U) ∧
      ∀ name, mapLookup U (.atom name) =
        match mapLookup R (.atom name) with
        | some y => some (match mapLookup L (.atom name) with | some x => g (.atom name) x y | none => y)
        | none => mapLookup L (.atom name) := by
    unfold Elixir.Module.Types.Descr.«bare_union/2»
    simp [getMapKeys_single, Erlang.erlang.«==/2», staticL, staticR]
    by_cases emptyL : L = []
    · subst emptyL
      refine ⟨R, by simp, fun name => ?_⟩
      cases mapLookup R (.atom name) <;> simp [mapLookup]
    by_cases emptyR : R = []
    · subst emptyR
      exact ⟨L, by simp [emptyL], fun name => by simp [mapLookup]⟩
    simp only [emptyL, emptyR]
    unfold Elixir.Module.Types.Descr.«symmetrical_merge/3»
    obtain ⟨out, run, look⟩ := Erlang.maps.merge_with_lookup
      (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) false "Elixir.Module.Types.Descr" "bare_union" #[] L R g (by
        intro e me x hx
        have hy := mapLookup_of_mem_mapEntries me
        obtain ⟨u, ru⟩ := calls e.1 x e.2 hx hy
        rw [Erlang.program.«Elixir.Module.Types.Descr:bare_union/3».pure, ru, value _ _ _ _ ru])
    refine ⟨out, by simpa using run, fun name => ?_⟩
    rw [look, find_atom]
    cases mapLookup R (.atom name) <;> rfl
  refine ⟨U, run, fun name => ⟨fun hR => ?_, fun y hR hL => ?_, fun x y u hL hR ru => ?_⟩⟩
  · rw [look, hR]
  · rw [look, hR, hL]
  · rw [look, hR, hL]; simp only [value _ _ _ _ ru]

/-- Each field of the top type is covered by what a field type and its negation unite into. -/
theorem key_ok (δ : Nat) (ops : ElemOk E K) (hK : K ≤ δ + 90) (X : List (Term × Term)) (valid : Negatable E X) {T : List (Term × Term)}
    (term : Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T)) {q t x : Term}
    (hT : mapLookup T q = some t) (hX : mapLookup X q = some x) :
    KeyOk (Dispatcher.ofTable Erlang.program.fun_table (δ + 98)) (Dispatcher.ofTable Erlang.program.fun_table (δ + 99))
      (Dispatcher.ofTable Erlang.program.fun_table (δ + 100)) q t x := by
  rcases term_keys term hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨b, rfl, -, le⟩ := valid.bitmap x hX
    exact bitmap_key _ _ _ b le
  · obtain ⟨p, S, rfl, set⟩ := valid.atom x hX
    exact atom_key _ _ _ p S set
  · exact fun_key (δ + 98) (δ + 99) (δ + 100) x (valid.funs x hX)
  · exact list_key ops _ _ (by omega) _ x (valid.lists x hX)
  · exact tuple_key ops _ _ (by omega) x (valid.tuples x hX)
  · exact map_key ops _ _ (by omega) x (valid.maps x hX)

/-- Fields of the top type are covered by themselves. -/
theorem key_absent (δ : Nat) {T : List (Term × Term)} (term : Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T))
    {q t : Term} (hT : mapLookup T q = some t) :
    CoveredVal (Dispatcher.ofTable Erlang.program.fun_table (δ + 100)) q t t := by
  rcases term_keys term hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact bitmap_absent _
  · exact atom_absent _
  · exact fun_absent _
  · exact list_absent _ _
  · exact tuple_absent _
  · exact map_absent _

theorem atom_key_of {T : List (Term × Term)} (term : Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T))
    {q t : Term} (hT : mapLookup T q = some t) : ∃ name, q = .atom name := by
  rcases term_keys term hT with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ⟨_, rfl⟩

/-- A type united with its negation covers the top type. -/
theorem union_negation_covers (δ : Nat) (ops : ElemOk E K) (hK : K ≤ δ + 90) (X : List (Term × Term)) (valid : Negatable E X)
    (nonempty : X ≠ []) :
    ∃ N U, Elixir.Module.Types.Descr.«bare_negation/1» (Dispatcher.ofTable Erlang.program.fun_table (δ + 100)) (.map X) =
        .ok (.map N) ∧
      Elixir.Module.Types.Descr.«bare_union/2» (Dispatcher.ofTable Erlang.program.fun_table (δ + 100)) (.map X) (.map N) =
        .ok (.map U) ∧ mapLookup U (.atom "dynamic") = Option.none ∧
      Elixir.Module.Types.Descr.«subtype?/2» (Dispatcher.ofTable Erlang.program.fun_table (δ + 100)) (.atom "term")
        (.map U) = .ok (.atom "true") := by
  obtain ⟨N, negation, staticN, -, -, -, -, -, -, lookups⟩ := negation_fields ops (δ + 98) X valid nonempty
  obtain ⟨T, term, -⟩ := unfolded_term_fields
  have inT : ∀ q x, mapLookup X q = some x → ∃ t, mapLookup T q = some t := by
    intro q x hX
    have := term
    simp only [Elixir.Module.Types.Descr.«unfolded_term/0»] at this
    cases this
    rcases valid.keys q (by simp [hX]) with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mapLookup]
  obtain ⟨U, union, lookU⟩ := union_lookup (δ + 99) X N valid.static staticN (by
    intro q x y hX hN
    obtain ⟨t, hT⟩ := inT q x hX
    obtain ⟨name, rfl⟩ := atom_key_of term hT
    obtain ⟨w, run, -, keep⟩ := key_ok δ ops hK X valid term hT hX
    have look := (lookups T term name t hT).2 x w hX run
    rw [hN] at look
    by_cases k : kept (.atom name, w) = Bool.true
    · simp only [k, ite_true, Option.some.injEq] at look
      obtain ⟨u, ru, -⟩ := keep k
      exact ⟨u, look ▸ ru⟩
    · simp [k] at look)
  have staticU : mapLookup U (.atom "dynamic") = Option.none := by
    rw [(lookU "dynamic").1 staticN]
    exact valid.static
  refine ⟨N, U, negation, union, staticU, subtype_term _ T U term staticU fun e member => ?_⟩
  have hT := mapLookup_of_mem_mapEntries member
  obtain ⟨name, key⟩ := atom_key_of term hT
  rw [key] at hT ⊢
  cases hX : mapLookup X (.atom name) with
  | none =>
    have hN := (lookups T term name e.2 hT).1 hX
    obtain ⟨w, run, empty⟩ := key_absent δ term hT
    exact ⟨e.2, w, (lookU name).2.1 _ hN hX, run, empty⟩
  | some x =>
    obtain ⟨w, run, drop, keep⟩ := key_ok δ ops hK X valid term hT hX
    have look := (lookups T term name e.2 hT).2 x w hX run
    by_cases k : kept (.atom name, w) = Bool.true
    · obtain ⟨u, ru, w', rw', empty⟩ := keep k
      simp only [k, ite_true] at look
      exact ⟨u, w', (lookU name).2.2 x w u hX look ru, rw', empty⟩
    · simp only [k, Bool.false_eq_true, ite_false] at look
      obtain ⟨w', rw', empty⟩ := drop (by simpa using k)
      exact ⟨x, w', by rw [(lookU name).1 look, hX], rw', empty⟩

end Elixir.STTDescrProofsTest
