module

public import Erlang.program
public import RecGroupMapFetch

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_get/2` on the static types of a group, over the leveled classes of the fold (as `RecGroupMapFetch` for
`map_fetch_key/2`): `map_get_keys/3` runs one `map_dnf_fetch_static/2` per selected atom and unites it into the
accumulator (`get_keysL`, `c + 1` levels per key for `c` bounding a fetch), `map_get_domain/3` one union per kind and
line (`get_domainsL`), and the atoms a negated set adds are the same at every call depth (`neg_keysU`), so
`getCost` bounds the levels before the call depth is chosen (`mstatic_getL`, `g_get`).

STILL MISSING for the `map_get_*` laws: the split of the key type (`map_split_keys_and_domains/1` of `atom/1` or
`key_type/2`) at every call depth (phase 1's `key_split` gives it per call depth, so `getCost` is not yet fixed in
advance), and, for `map_get_sound/least/error`, the semantics of `keys_hold/3` over the group classes. -/

/-! `map_get/2` over the leveled classes: the keys a negated set adds, the same at every call depth. -/

section
variable {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

theorem neg_foldU (N : List (Term × Term)) : ∀ (l : List (Term × Term)), FieldsV E l → ∀ es,
    ∃ new, (∀ m, Erlang.orddict.«fold/3» (D m)
        (.function false "Elixir.Module.Types.Descr" "-map_keys_from_negated_set/2-fun-0-" 3 #[.map N]) (.map es)
        (fieldsTerm l) = .ok (.map (mapPutAll es new))) ∧ NegNew N new ∧
      ∀ s ∈ keyStrs l, mapLookup N (.atom s) = none → (.atom s, .atom "true") ∈ new
  | [], _, es => ⟨[], fun m => by rw [Erlang.orddict.«fold/3».eq_def]; simp [fieldsTerm, Term.list,
      Erlang.erlang.«is_function/2»], by simp [NegNew], by simp [keyStrs]⟩
  | (k, v) :: t, sl, es => by
    obtain ⟨⟨b, rfl⟩, ty, o, rfl, -⟩ := sl.1 _ List.mem_cons_self
    have step : Elixir.Module.Types.Descr.«-map_keys_from_negated_set/2-fun-0-/4» (.map N) (.atom b)
        (.tuple #[ty, boolAtom o]) (.map es) =
          .ok (.map (if (mapLookup N (.atom b)).isSome then es else mapPut (.atom b) (.atom "true") es)) := by
      cases h : (mapLookup N (.atom b)).isSome <;>
        simp [Elixir.Module.Types.Descr.«-map_keys_from_negated_set/2-fun-0-/4», Erlang.sets.«is_element/2», h,
          Lynx.Term.isMember, Erlang.maps.«put/3», Term.true, Term.false]
    obtain ⟨new, run, hn, hk⟩ := neg_foldU N t (fieldsV_tail sl)
      (if (mapLookup N (.atom b)).isSome then es else mapPut (.atom b) (.atom "true") es)
    cases h : (mapLookup N (.atom b)).isSome
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at run
      refine ⟨(.atom b, .atom "true") :: new, fun m => ?_, fun e me => ?_, fun s ms ns => ?_⟩
      · rw [Erlang.orddict.«fold/3».eq_def]
        simp [fieldsTerm_cons, Erlang.program.«Elixir.Module.Types.Descr:-map_keys_from_negated_set/2-fun-0-/3».pure,
          step, h, run m, mapPutAll]
      · rcases List.mem_cons.mp me with rfl | me
        · exact ⟨b, rfl, by simpa using h⟩
        · exact hn e me
      · simp only [keyStrs, List.filterMap_cons, List.mem_cons] at ms
        rcases ms with rfl | ms
        · simp
        · exact List.mem_cons_of_mem _ (hk s ms ns)
    · simp only [h, ↓reduceIte] at run
      refine ⟨new, fun m => ?_, hn, fun s ms ns => ?_⟩
      · rw [Erlang.orddict.«fold/3».eq_def]
        simp [fieldsTerm_cons, Erlang.program.«Elixir.Module.Types.Descr:-map_keys_from_negated_set/2-fun-0-/3».pure,
          step, h, run m]
      · simp only [keyStrs, List.filterMap_cons, List.mem_cons] at ms
        rcases ms with rfl | ms
        · rw [ns] at h; cases h
        · exact hk s ms ns

theorem neg_leafU (N : List (Term × Term)) {t : Term} (ht : MapLitV E t) (es : List (Term × Term)) :
    ∃ new, (∀ m, Lynx.Dispatcher.pure (D (m + 1))
        (.function false "Elixir.Module.Types.Descr" "-map_keys_from_negated_set/2-fun-1-" 2 #[.map N]) #[t, .map es] =
          .ok (.map (mapPutAll es new))) ∧ NegNew N new ∧ NegNamed N new t := by
  obtain ⟨k, tag, l, rfl, -, sl⟩ := ht
  obtain ⟨new, run, hn, hk⟩ := neg_foldU N l sl es
  refine ⟨new, fun m => ?_, hn, fun k' tag' l' e s ms ns => ?_⟩
  · rw [Erlang.program.«Elixir.Module.Types.Descr:-map_keys_from_negated_set/2-fun-1-/2».pure]
    simpa [Elixir.Module.Types.Descr.«-map_keys_from_negated_set/2-fun-1-/3»] using run m
  · obtain ⟨-, -, e₃⟩ := tuple3_inj e
    rw [← fieldsTerm_inj e₃] at ms
    exact hk s ms ns

/-- `bdd_reduce/3` collects the field keys of a map BDD outside a negated set, the same at every call depth. -/
theorem neg_reduceU (N : List (Term × Term)) {b : Term} (wb : Bdd (MLit E) b) :
    ∀ es, ∃ new, (∀ m, Elixir.Module.Types.Descr.«bdd_reduce/3» (D (m + 1)) b (.map es)
        (.function false "Elixir.Module.Types.Descr" "-map_keys_from_negated_set/2-fun-1-" 2 #[.map N]) =
          .ok (.map (mapPutAll es new))) ∧ NegNew N new ∧ Bdd (fun t => MLit E t ∧ NegNamed N new t) b := by
  refine Bdd.induction (P := fun ok b => (∀ t, ok t → MLit E t) → ∀ es, ∃ new,
      (∀ m, Elixir.Module.Types.Descr.«bdd_reduce/3» (D (m + 1)) b (.map es)
        (.function false "Elixir.Module.Types.Descr" "-map_keys_from_negated_set/2-fun-1-" 2 #[.map N]) =
          .ok (.map (mapPutAll es new))) ∧ NegNew N new ∧ Bdd (fun t => ok t ∧ NegNamed N new t) b)
    ?_ ?_ ?_ ?_ (MLit E) b wb (fun _ h => h)
  · intro ok _ es
    exact ⟨[], fun m => by rw [Elixir.Module.Types.Descr.«bdd_reduce/3».eq_def]; simp, by simp [NegNew], by simp [Bdd]⟩
  · intro ok _ es
    exact ⟨[], fun m => by rw [Elixir.Module.Types.Descr.«bdd_reduce/3».eq_def]; simp, by simp [NegNew], by simp [Bdd]⟩
  · intro ok k x y okl lit es
    obtain ⟨new, run, hn, hk⟩ := neg_leafU N (lit _ okl).1 es
    exact ⟨new, fun m => by rw [Elixir.Module.Types.Descr.«bdd_reduce/3».eq_def]; simpa using run m, hn,
      Bdd.leaf_iff.mpr ⟨okl, hk⟩⟩
  · intro ok h lit c u d isLeaf okl _ _ _ ic iu id lits es
    have lits' : ∀ t, Above ok lit t → MLit E t := fun t ht => lits t ht.1
    obtain ⟨n₀, r₀, h₀, k₀⟩ := neg_leafU N (lits _ okl).1 es
    obtain ⟨n₁, r₁, h₁, k₁⟩ := ic lits' (mapPutAll es n₀)
    obtain ⟨n₂, r₂, h₂, k₂⟩ := iu lits' (mapPutAll (mapPutAll es n₀) n₁)
    obtain ⟨n₃, r₃, h₃, k₃⟩ := id lits' (mapPutAll (mapPutAll (mapPutAll es n₀) n₁) n₂)
    refine ⟨n₀ ++ n₁ ++ n₂ ++ n₃, fun m => ?_, negNew_append (negNew_append (negNew_append h₀ h₁) h₂) h₃, ?_⟩
    · have shift : mapPutAll es (n₀ ++ n₁ ++ n₂ ++ n₃) =
          mapPutAll (mapPutAll (mapPutAll (mapPutAll es n₀) n₁) n₂) n₃ := by
        simp only [mapPutAll, List.foldl_append]
      rw [Elixir.Module.Types.Descr.«bdd_reduce/3».eq_def, shift]
      simp [r₀ m, r₁ m, r₂ m, r₃ m]
    · have lift : ∀ (n' : List (Term × Term)), (∀ e ∈ n', e ∈ n₀ ++ n₁ ++ n₂ ++ n₃) →
          ∀ t, (Above ok lit t ∧ NegNamed N n' t) → Above (fun t => ok t ∧ NegNamed N (n₀ ++ n₁ ++ n₂ ++ n₃) t) lit t :=
        fun n' sub t ⟨⟨o, lt⟩, nt⟩ => ⟨⟨o, negNamed_mono sub nt⟩, lt⟩
      exact Bdd.node_iff.mpr ⟨isLeaf, ⟨okl, negNamed_mono (fun e me => by simp [me]) k₀⟩,
        k₁.mono (lift n₁ (fun e me => by simp [me])), k₂.mono (lift n₂ (fun e me => by simp [me])),
        k₃.mono (lift n₃ (fun e me => by simp [me]))⟩

/-- `map_keys_from_negated_set/2` on a map type, the same at every call depth. -/
theorem neg_keysU (ob : OptBase E V den K) (N : List (Term × Term)) {b : Term} (fb : MField E b) :
    ∃ R, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) (.map N) b = .ok (Term.list R)) ∧
      (∀ r ∈ R, ∃ s, r = .atom s ∧ mapLookup N (.atom s) = none) ∧
      ∀ s c, mapLookup N (.atom s) = none → mapLookup N (.atom c) = none → .atom s ∉ R → .atom c ∉ R →
        ∀ w, denMF E den b (swapW s c w) = denMF E den b w := by
  rcases fb with ⟨k, rfl⟩ | wb
  · refine ⟨[], fun m => ?_, by simp, fun s c _ _ _ _ w => by rw [denMF_top, denMF_top]⟩
    simp [Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», Elixir.Module.Types.Descr.«bdd_reduce/3»,
      Erlang.program.«Elixir.Module.Types.Descr:-map_keys_from_negated_set/2-fun-1-/2».pure,
      Elixir.Module.Types.Descr.«-map_keys_from_negated_set/2-fun-1-/3», Erlang.orddict.«fold/3»,
      Erlang.erlang.«is_function/2», Erlang.maps.«keys/1»]
  obtain ⟨new, run, hn, hk⟩ := neg_reduceU N wb []
  refine ⟨(mapEntries (mapPutAll [] new)).map Prod.fst, fun m => ?_, fun r mr => ?_, fun s c sN cN ns nc w => ?_⟩
  · simp [Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», run m, Erlang.maps.«keys/1»]
  · obtain ⟨e, me, rfl⟩ := List.mem_map.mp mr
    obtain ⟨s, es, hs⟩ := neg_entries_key hn me
    exact ⟨s, es, hs⟩
  · rw [denMF_bdd wb, denMF_bdd wb]
    refine eval_ext hk fun t ⟨lt, nt⟩ => ?_
    obtain ⟨k, tag, l, rfl, -, -⟩ := lt.1
    have fresh : ∀ a, mapLookup N (.atom a) = none → .atom a ∉ (mapEntries (mapPutAll [] new)).map Prod.fst →
        mapLookup l (.atom a) = none := fun a aN na =>
      lookup_fresh' fun ma => na (neg_entries_atom (nt k tag l rfl a ma aN))
    have lit : MapLitV E (.tuple #[.integer k, tag, fieldsTerm l]) := lt.1
    rw [Bool.eq_iff_iff, valM_iff ob.mopsE ob.mdopsE ob.semR lit, valM_iff ob.mopsE ob.mdopsE ob.semR lit, nsem_lit,
      nsem_lit, msem_swapW_iff (fresh s sN ns) (fresh c cN nc)]

/-- The atoms `map_keys_from_negated_set/2` adds for a split, the same at every call depth. -/
theorem neg_keys_splitU (ob : OptBase E V den K) {b : Term} (fb : MField E b) {rs : List Term} {neg : Term}
    {ds : List Term} (hs : SplitOk rs neg ds) :
    ∃ R, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) ∧
      (∀ r ∈ R, ∃ s, r = .atom s ∧ ∃ N, neg = .map N ∧ mapLookup N (.atom s) = none) ∧
      ∀ N, neg = .map N → ∀ s c, mapLookup N (.atom s) = none → mapLookup N (.atom c) = none → .atom s ∉ R →
        .atom c ∉ R → ∀ w, denMF E den b (swapW s c w) = denMF E den b w := by
  rcases hs.hneg with rfl | ⟨N, rfl⟩
  · exact ⟨[], fun m => by simp [Elixir.Module.Types.Descr.«map_keys_from_negated_set/2»], by simp,
      fun N e => by cases e⟩
  · obtain ⟨R, rR, hR, swR⟩ := neg_keysU ob N fb
    exact ⟨R, rR, fun r mr => let ⟨s, e, h⟩ := hR r mr; ⟨s, e, N, rfl, h⟩, fun N' e => by cases e; exact swR⟩

end

section
variable {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

/-- Values a tag allows at the keys of a kind are those of the type it gives them. -/
theorem tagSem_someO (ob : OptBase E V den K) {tag : Term} (g : TagV E tag) (kind : String) (x : V) :
    TagSem den tag kind (some x) ↔ den (tagType tag kind) x := by
  rcases g with rfl | rfl | ⟨dl, rfl, -⟩
  · simp [TagSem, tagType, ob.den_term]
  · simp [TagSem, tagType]
    exact fun h => ob.den_none x h
  · rw [tagSem_dom_iff (fun v h => ob.den_none v h), tagType_dom]
    cases mapLookup dl (.atom kind) <;> simp
    exact fun h' => ob.den_none x h'

/-- Values at an atom key outside a negated set and the keys a map type names are values its lines allow at atoms
outside their fields. -/
theorem unnamed_tagO (ob : OptBase E V den K) {b : Term} {N : List (Term × Term)} {R : List Term} (lines : List Term)
    (hl : ∀ L ∈ lines, MLine E L) (sl : ∀ w, denMF E den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w)
    (swap : ∀ s c, mapLookup N (.atom s) = none → mapLookup N (.atom c) = none → .atom s ∉ R → .atom c ∉ R →
      ∀ w, denMF E den b (swapW s c w) = denMF E den b w)
    {s : String} (sN : mapLookup N (.atom s) = none) (sR : .atom s ∉ R) {w : MW V} {x : V}
    (hw : denMF E den b w = Bool.true) (hx : w (.atom s) = some x) : ∃ L ∈ lines, LineTag den L "atom" x := by
  obtain ⟨c, hc⟩ := fresh_str (s :: keyStrs N ++ atomStrs R ++ lines.flatMap lineKeys)
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap, not_or] at hc
  obtain ⟨cs, ⟨cN, cR⟩, cL⟩ := hc
  have cN' : mapLookup N (.atom c) = none := lookup_fresh' cN
  have cR' : .atom c ∉ R := fun m => cR (mem_atomStrs m)
  have hw' : denMF E den b (swapW s c w) = Bool.true := by rw [swap s c sN cN' sR cR']; exact hw
  obtain ⟨L, mL, hL⟩ := (sl _).mp hw'
  obtain ⟨tag, l, negs, rfl, g, -, -⟩ := hl L mL
  have hm := (inMLine_iff.mp hL).1.atoms c
  have lc : mapLookup l (.atom c) = none := lookup_fresh' fun m => cL ⟨_, mL, by rw [lineKeys_eq]; exact m⟩
  unfold FSem at hm
  rw [lc] at hm
  have sw : swapW s c w (.atom c) = some x := by
    unfold swapW; simp [show MKey.atom c ≠ MKey.atom s from fun e => cs (MKey.atom.inj e), hx]
  rw [sw] at hm
  exact ⟨_, mL, tag, l, negs, rfl, (tagSem_someO ob g "atom" x).mp hm⟩

/-- Values a line allows at the keys of a kind occur at such a key in a map of the line, outside a negated set of
atoms for the atom kind. -/
theorem tag_witnessO (ob : OptBase E V den K) {L : Term} (hL : MLine E L) (ne : ∃ w, InMLine den L w) {kind : String}
    (hk : kind ∈ domainKinds) {x : V} (hx : LineTag den L kind x) (N : List (Term × Term)) :
    ∃ w, InMLine den L w ∧ ∃ κ, ((kind = "atom" ∧ ∃ c, κ = .atom c ∧ mapLookup N (.atom c) = none) ∨
      ∃ k i, kind = domKind k ∧ κ = .dom k i) ∧ w κ = some x := by
  obtain ⟨tag, l, negs, rfl, g, -, -⟩ := hL
  obtain ⟨tag', l', negs', e, hx⟩ := hx
  obtain ⟨rfl, -, -⟩ := tuple3_inj e
  obtain ⟨w₀, h₀⟩ := ne
  have hs := (tagSem_someO ob g kind x).mpr hx
  by_cases ka : kind = "atom"
  · subst ka
    let M := ((keyStrs l ++ keyStrs N).map String.length).foldr max 0
    have fr : ∀ c ∈ freshStrs M (negs.length + 1), c ∉ keyStrs l ++ keyStrs N := fun c mc m => by
      have := le_maxLen _ c m; have := freshStrs_len mc; omega
    obtain ⟨κ, mκ, w, hw, wκ⟩ := line_witness h₀ ((freshStrs M (negs.length + 1)).map MKey.atom)
      (List.Pairwise.map MKey.atom (fun _ _ ne e => ne (MKey.atom.inj e)) (freshStrs_nodup M _)) (by simp [freshStrs_length]) fun κ mκ => by
        obtain ⟨c, mc, rfl⟩ := List.mem_map.mp mκ
        have lc : mapLookup l (.atom c) = none := lookup_fresh' fun m => fr c mc (List.mem_append_left _ m)
        show FSem den tag l c (some x)
        unfold FSem; rw [lc]; exact hs
    obtain ⟨c, mc, rfl⟩ := List.mem_map.mp mκ
    exact ⟨w, hw, .atom c, Or.inl ⟨rfl, c, rfl, lookup_fresh' fun m => fr c mc (List.mem_append_right _ m)⟩, wκ⟩
  · obtain ⟨k, rfl⟩ := domKind_of hk ka
    obtain ⟨κ, mκ, w, hw, wκ⟩ := line_witness h₀ ((List.range (negs.length + 1)).map (MKey.dom k))
      (List.Pairwise.map (MKey.dom k) (fun _ _ ne e => ne (MKey.dom.inj e).2) List.nodup_range) (by simp) fun κ mκ => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp mκ
        exact hs
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp mκ
    exact ⟨w, hw, .dom k i, Or.inr ⟨k, i, rfl, rfl⟩, wκ⟩

/-- The values a split selects in the maps of the non-empty lines of a type: those at its atoms and at the atoms
`map_keys_from_negated_set/2` adds, and those the tags of the lines give its kinds. -/
theorem pieces_semO (ob : OptBase E V den K) {b : Term} (lines : List Term)
    (hl : ∀ L ∈ lines, MLine E L ∧ ∃ w, InMLine den L w)
    (sl : ∀ w, denMF E den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) {rs : List Term} {neg : Term}
    {ds : List Term} (hs : SplitOk rs neg ds) {R : List Term}
    (hR : ∀ r ∈ R, ∃ s, r = .atom s ∧ ∃ N, neg = .map N ∧ mapLookup N (.atom s) = none)
    (swR : ∀ N, neg = .map N → ∀ s c, mapLookup N (.atom s) = none → mapLookup N (.atom c) = none → .atom s ∉ R →
      .atom c ∉ R → ∀ w, denMF E den b (swapW s c w) = denMF E den b w) (x : V) :
    (((∃ s, .atom s ∈ rs ∧ ∃ L ∈ lines, LongM den L s (some x)) ∨
        ∃ s, .atom s ∈ R ∧ ∃ L ∈ lines, LongM den L s (some x)) ∨
      ∃ kind, .atom kind ∈ ds ∧ ∃ L ∈ lines, LineTag den L kind x) ↔
      ∃ w, denMF E den b w = Bool.true ∧ ∃ κ, SplitKey rs neg ds κ ∧ w κ = some x := by
  have hl' : ∀ L ∈ lines, MLine E L := fun L m => (hl L m).1
  constructor
  · rintro ((⟨s, ms, L, mL, w, hw, hx⟩ | ⟨s, ms, L, mL, w, hw, hx⟩) | ⟨kind, mk, L, mL, hx⟩)
    · exact ⟨w, (sl w).mpr ⟨L, mL, hw⟩, .atom s, Or.inl ms, hx⟩
    · obtain ⟨s', e, N, eN, hN⟩ := hR _ ms
      obtain rfl : s = s' := Term.atom.inj e
      exact ⟨w, (sl w).mpr ⟨L, mL, hw⟩, .atom s, Or.inr ⟨N, eN, hN⟩, hx⟩
    · obtain ⟨k₀, hk, ek⟩ := hs.hds _ mk
      cases ek
      obtain ⟨N, eN⟩ : ∃ N, (kind = "atom" → neg = .map N) := by
        by_cases ka : kind = "atom"
        · subst ka; obtain ⟨N, eN⟩ := hs.hatom.mp mk; exact ⟨N, fun _ => eN⟩
        · exact ⟨[], fun e => absurd e ka⟩
      obtain ⟨w, hw, κ, hκ, wκ⟩ := tag_witnessO ob (hl L mL).1 (hl L mL).2 hk hx N
      refine ⟨w, (sl w).mpr ⟨L, mL, hw⟩, κ, ?_, wκ⟩
      rcases hκ with ⟨ka, c, rfl, hc⟩ | ⟨k, i, rfl, rfl⟩
      · exact Or.inr ⟨N, eN ka, hc⟩
      · exact mk
  · rintro ⟨w, hw, κ, sk, hx⟩
    obtain ⟨L, mL, hL⟩ := (sl w).mp hw
    cases κ with
    | atom s =>
      rcases sk with ms | ⟨N, eN, hN⟩
      · exact Or.inl (Or.inl ⟨s, ms, L, mL, w, hL, hx⟩)
      · by_cases sR : .atom s ∈ R
        · exact Or.inl (Or.inr ⟨s, sR, L, mL, w, hL, hx⟩)
        · obtain ⟨L', mL', ht⟩ := unnamed_tagO ob lines hl' sl (swR N eN) hN sR hw hx
          exact Or.inr ⟨"atom", hs.hatom.mpr ⟨N, eN⟩, L', mL', ht⟩
    | dom k i =>
      obtain ⟨tag, l, negs, rfl, g, -, -⟩ := hl' L mL
      have := (inMLine_iff.mp hL).1.doms k i
      rw [hx] at this
      exact Or.inr ⟨domKind k, sk, _, mL, tag, l, negs, rfl, (tagSem_someO ob g _ x).mp this⟩


end

section
variable {B : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4))
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a)
  (ops : ∀ i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K [])
  (resp : ∀ {i j e e' v}, F i e → F j e' → compare (fuel e e') e e' = .eq → den e' v → den e v)
include ob mz mono inB ops resp

/-- `map_get_keys/3` unites the values at atom keys of the maps of non-empty lines, climbing `c + 1` levels per key
for `c` bounding the levels of a fetch. -/
theorem get_keysL {n : Nat} (hn : K + 4 ≤ n) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) {c : Nat} (hc : fcost lines ≤ c)
    (rs : List Term) (hr : ∀ r ∈ rs, ∃ s, r = .atom s) {acc : Term} {j : Nat} (ha : F j acc)
    (hj : j + rs.length * (c + 1) ≤ M) :
    ∃ T, Elixir.Module.Types.Descr.«map_get_keys/3» (D (n + 4)) (Term.list lines) (Term.list rs) acc = .ok T ∧
      F (j + rs.length * (c + 1)) T ∧
      ∀ x, den T x ↔ den acc x ∨ ∃ s, .atom s ∈ rs ∧ ∃ L ∈ lines, LongM den L s (some x) := by
  obtain ⟨T, ⟨hT, sT⟩, run⟩ := foldl_rel_atB (m := n + 4) "Elixir.Module.Types.Descr" "-map_get_keys/3-fun-0-"
    #[Term.list lines] (fun pre a => F (j + pre.length * (c + 1)) a ∧
      ∀ x, den a x ↔ den acc x ∨ ∃ s, .atom s ∈ pre ∧ ∃ L ∈ lines, LongM den L s (some x))
    rs (fun pre r a ⟨rst, ex⟩ ⟨ha', sa⟩ => by
      have mr : r ∈ rs := by rw [← ex]; simp
      have len : pre.length + 1 + rst.length = rs.length := by rw [← ex]; simp; omega
      have le1 : (pre.length + 1) * (c + 1) ≤ rs.length * (c + 1) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at le1
      obtain ⟨s, rfl⟩ := hr r mr
      obtain ⟨Fv, rF, hF, sF⟩ := mdnf_fetchL ob mz mono inB ops resp (n := n) hn s lines hl (by omega)
      obtain ⟨t, ht, ⟨o, rfl⟩, st⟩ := fieldValue_den (den := den) hF
      obtain ⟨c', hc', rc, sc⟩ := (ops (j + pre.length * (c + 1) + c) (by omega)).opt_union
        (lvl_le mono (by omega) ht) (lvl_le mono (by omega) ha') (m := n + 3) (by omega)
      refine ⟨c', ⟨?_, fun x => ?_⟩, ?_⟩
      · have e : j + (pre ++ [Term.atom s]).length * (c + 1) = j + pre.length * (c + 1) + c + 1 := by
          simp only [List.length_append, List.length_singleton, Nat.succ_mul]; omega
        rw [e]; exact hc'
      · rw [sc, sa, st, sF]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro (h | h | ⟨s', m', h⟩)
          · exact Or.inr ⟨s, Or.inr rfl, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨s', Or.inl m', h⟩
        · rintro (h | ⟨s', m' | e, h⟩)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨s', m', h⟩)
          · cases e; exact Or.inl h
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-map_get_keys/3-fun-0-/2».pure]
        simp [Elixir.Module.Types.Descr.«-map_get_keys/3-fun-0-/3», rF, Elixir.Module.Types.Descr.«opt_union/2», rc])
    acc ⟨by simpa using ha, fun x => by simp⟩
  exact ⟨T, by simpa [Elixir.Module.Types.Descr.«map_get_keys/3»] using run, hT, sT⟩

omit mz resp in
/-- `map_get_domain/3` folded over kinds unites the types the tags of lines give them, one level per kind and line. -/
theorem get_domainsL {n : Nat} (hn : K + 4 ≤ n) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L) (ds : List Term) (hd : ∀ d ∈ ds, ∃ s, d = .atom s) {acc : Term} {j : Nat}
    (ha : F j acc) (hj : j + ds.length * lines.length ≤ M) :
    ∃ T, Erlang.lists.«foldl/3» (D (n + 4))
        (.function false "Elixir.Module.Types.Descr" "-map_get_static_dnf/3-fun-0-" 2 #[Term.list lines]) acc (Term.list ds) =
          .ok T ∧ F (j + ds.length * lines.length) T ∧
      ∀ x, den T x ↔ den acc x ∨ ∃ s, .atom s ∈ ds ∧ ∃ L ∈ lines, LineTag den L s x := by
  obtain ⟨T, ⟨hT, sT⟩, run⟩ := foldl_rel_atB (m := n + 4) "Elixir.Module.Types.Descr" "-map_get_static_dnf/3-fun-0-"
    #[Term.list lines] (fun pre a => F (j + pre.length * lines.length) a ∧
      ∀ x, den a x ↔ den acc x ∨ ∃ s, .atom s ∈ pre ∧ ∃ L ∈ lines, LineTag den L s x)
    ds (fun pre r a ⟨rst, ex⟩ ⟨ha', sa⟩ => by
      have mr : r ∈ ds := by rw [← ex]; simp
      have len : pre.length + 1 + rst.length = ds.length := by rw [← ex]; simp; omega
      have le1 : (pre.length + 1) * lines.length ≤ ds.length * lines.length := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at le1
      obtain ⟨s, rfl⟩ := hd r mr
      obtain ⟨c, ⟨hc, sc⟩, rc⟩ := foldl_rel_atB (m := n + 3) "Elixir.Module.Types.Descr" "-map_get_domain/3-fun-0-"
        #[.atom s] (fun pre' a' => F (j + pre.length * lines.length + pre'.length) a' ∧
          ∀ x, den a' x ↔ den a x ∨ ∃ L ∈ pre', LineTag den L s x) lines
        (fun pre' L b ⟨rst', ex'⟩ ⟨hb, sb⟩ => by
          have mL : L ∈ lines := by rw [← ex']; simp
          have len' : pre'.length + 1 + rst'.length = lines.length := by rw [← ex']; simp; omega
          obtain ⟨tag, l, negs, rfl, g, -, -⟩ := hl _ mL
          have hty := tagType_value ob.mopsE g s
          obtain ⟨c, hc, rc, sc⟩ := (ops (j + pre.length * lines.length + pre'.length) (by omega)).opt_union
            (lvl_le mono (Nat.zero_le _) (inB hty)) hb (m := n + 2) (by omega)
          refine ⟨c, ⟨by simpa [Nat.add_assoc] using hc, fun x => ?_⟩, ?_⟩
          · rw [sc, sb]
            simp only [List.mem_append, List.mem_singleton]
            constructor
            · rintro (h | h | ⟨L', m', h⟩)
              · exact Or.inr ⟨_, Or.inr rfl, tag, l, negs, rfl, h⟩
              · exact Or.inl h
              · exact Or.inr ⟨L', Or.inl m', h⟩
            · rintro (h | ⟨L', m' | e, h⟩)
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr ⟨L', m', h⟩)
              · subst e
                obtain ⟨tag', l', negs', e', h'⟩ := h
                obtain ⟨rfl, -, -⟩ := tuple3_inj e'
                exact Or.inl h'
          · rw [Erlang.program.«Elixir.Module.Types.Descr:-map_get_domain/3-fun-0-/2».pure,
              tag_type_run g s, Elixir.Module.Types.Descr.«opt_union/2», rc])
        a ⟨by simpa using ha', fun x => by simp⟩
      refine ⟨c, ⟨?_, fun x => ?_⟩, ?_⟩
      · have e : j + (pre ++ [Term.atom s]).length * lines.length = j + pre.length * lines.length + lines.length := by
          simp only [List.length_append, List.length_singleton, Nat.succ_mul]; omega
        rw [e]; exact hc
      · rw [sc, sa]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro ((h | ⟨s', m', h⟩) | h)
          · exact Or.inl h
          · exact Or.inr ⟨s', Or.inl m', h⟩
          · exact Or.inr ⟨s, Or.inr rfl, h⟩
        · rintro (h | ⟨s', m' | e, h⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr ⟨s', m', h⟩)
          · cases e; exact Or.inr h
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-map_get_static_dnf/3-fun-0-/2».pure]
        simpa [Elixir.Module.Types.Descr.«-map_get_static_dnf/3-fun-0-/3», Elixir.Module.Types.Descr.«map_get_domain/3»]
          using rc)
    acc ⟨by simpa using ha, fun x => by simp⟩
  exact ⟨T, run, hT, sT⟩

/-- `map_get_static_dnf/3` on the non-empty lines of a map type and a split of static keys unites the values its maps
hold at the keys the split selects, climbing boundedly many levels. -/
theorem get_dnfL {n : Nat} (hn : K + 4 ≤ n) {b : Term} (fb : MField B b) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w)
    (sl : ∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) {rs : List Term} {neg : Term}
    {ds : List Term} (hs : SplitOk rs neg ds) {R : List Term}
    (rR : ∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R))
    (hR : ∀ r ∈ R, ∃ s, r = .atom s ∧ ∃ N, neg = .map N ∧ mapLookup N (.atom s) = none)
    (swR : ∀ N, neg = .map N → ∀ s c, mapLookup N (.atom s) = none → mapLookup N (.atom c) = none → .atom s ∉ R →
        .atom c ∉ R → ∀ w, denMF B den b (swapW s c w) = denMF B den b w)
    {c ℓ : Nat} (hc : fcost lines ≤ c) (hℓ : lines.length ≤ ℓ)
    (hM : (rs.length + R.length) * (c + 1) + ds.length * ℓ ≤ M) :
    ∃ T, Elixir.Module.Types.Descr.«map_get_static_dnf/3» (D (n + 4)) b (Term.list lines)
        (.tuple #[Term.list rs, .nil, neg, Term.list ds, .nil]) = .ok T ∧ F M T ∧
      ∀ x, den T x ↔ ∃ w, denMF B den b w = Bool.true ∧ ∃ κ, SplitKey rs neg ds κ ∧ w κ = some x := by
  have hl' : ∀ L ∈ lines, MLine B L := fun L m => (hl L m).1
  have dl : ds.length * lines.length ≤ ds.length * ℓ := Nat.mul_le_mul_left _ hℓ
  have hmul : (rs.length + R.length) * (c + 1) = rs.length * (c + 1) + R.length * (c + 1) := Nat.add_mul _ _ _
  obtain ⟨T₂, r₂, h₂, s₂⟩ := get_keysL ob mz mono inB ops resp hn lines hl hc rs hs.hrs (inB ob.none) (j := 0)
    (by omega)
  obtain ⟨T₃, r₃, h₃, s₃⟩ := get_keysL ob mz mono inB ops resp hn lines hl hc [] (by simp) h₂ (by simp; omega)
  obtain ⟨T₄, r₄, h₄, s₄⟩ := get_keysL ob mz mono inB ops resp hn lines hl hc R
    (fun r mr => let ⟨s, e, _⟩ := hR r mr; ⟨s, e⟩) h₃ (by simp; omega)
  obtain ⟨T₅, r₅, h₅, s₅⟩ := get_domainsL ob mono inB ops hn lines hl' ds
    (fun d md => let ⟨s, _, e⟩ := hs.hds d md; ⟨s, e⟩) h₄ (by simp; omega)
  refine ⟨T₅, ?_, lvl_le mono (by simp; omega) h₅, fun x => ?_⟩
  · have nil : Erlang.lists.«foldl/3» (D (n + 4))
        (.function false "Elixir.Module.Types.Descr" "-map_get_static_dnf/3-fun-1-" 2 #[Term.list lines]) T₅ .nil = .ok T₅ := by
      simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
    simp only [Term.list] at r₃
    simp [Elixir.Module.Types.Descr.«map_get_static_dnf/3», r₂, r₃, rR (n + 3), r₄, r₅, nil]
  rw [s₅, s₄, s₃, s₂, ← pieces_semO ob lines hl sl hs hR swR x]
  simp only [ob.den_none x, false_or, List.not_mem_nil, false_and, exists_false, or_false]

end

section
variable {B : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4))
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a)
  (ops : ∀ i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K [])
  (resp : ∀ {i j e e' v}, F i e → F j e' → compare (fuel e e') e e' = .eq → den e' v → den e v)
include ob mz mono inB ops resp

/-- `map_get_static/2` on a map field and a split of static keys: `:badmap` when it is empty, otherwise the union of
the values its maps hold at the keys the split selects. -/
theorem mstatic_getL (esem : ElemSemS B K V den (fun S => S = [])) (jops : ElemDisj B K)
    (jsem : ElemDisjSem B K V den (fun S => S = [])) {n : Nat} (hn : K + 4 ≤ n) {X : List (Term × Term)} {b : Term}
    (hb : mapLookup X (.atom "map") = some b) (fb : MField B b) {rs : List Term} {neg : Term} {ds : List Term}
    (hs : SplitOk rs neg ds) {R : List Term}
    (rR : ∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R))
    (hR : ∀ r ∈ R, ∃ s, r = .atom s ∧ ∃ N, neg = .map N ∧ mapLookup N (.atom s) = none)
    (swR : ∀ N, neg = .map N → ∀ s c, mapLookup N (.atom s) = none → mapLookup N (.atom c) = none → .atom s ∉ R →
        .atom c ∉ R → ∀ w, denMF B den b (swapW s c w) = denMF B den b w)
    (hM : (rs.length + R.length) * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 + 1) +
      ds.length * (sizeOf b + 1) ≤ M) :
    ∃ res, Elixir.Module.Types.Descr.«map_get_static/2» (D (n + 4)) (.map X) (splitT rs neg ds) = .ok res ∧
      ((res = .atom "badmap" ∧ ∀ w, denMF B den b w = Bool.false) ∨
        (∃ T, res = .tuple #[.atom "ok", T] ∧ F M T ∧ (∃ w, denMF B den b w = Bool.true) ∧
          ∀ x, den T x ↔ ∃ w, denMF B den b w = Bool.true ∧ ∃ κ, SplitKey rs neg ds κ ∧ w κ = some x)) := by
  by_cases three : ∃ k x y, b = .tuple #[k, x, y]
  · obtain ⟨k₀, x₀, y₀, e₀⟩ := three
    obtain ⟨k, tag, l, rfl, g, sl⟩ := mfield_three fb e₀
    have sem : ∀ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔ MSem den tag l w :=
      fun w => denMF_leaf ob sl g w
    obtain ⟨e, run⟩ := init_total ob.mopsE ob.mdopsE jops [] g.plain (fun e me => (sl.1 e me).2) (negs := []) (by simp)
    have run : Elixir.Module.Types.Descr.«map_line_empty?/4» (D (n + 4)) tag (fieldsTerm l) .nil (.map []) =
        .ok (boolAtom e) := run (n + 4) (by omega)
    cases e
    · -- Not empty: a map of the literal.
      have ne : ∃ w, MSem den tag l w := Classical.byContradiction fun none => by
        have := run.symm.trans (init_val ob.mopsE ob.mdopsE esem jops jsem (m := n + 4) (by omega) rfl g sl (negs := []) (by simp)
          fun w hw => absurd ⟨w, hw⟩ none)
        simp [boolAtom] at this
      obtain ⟨w₀, h₀⟩ := ne
      have line : ∀ w, InMLine den (.tuple #[tag, fieldsTerm l, Term.list []]) w ↔ MSem den tag l w := fun w => by
        rw [inMLine_iff]; simp
      obtain ⟨T, rT, hT, sT⟩ := get_dnfL ob mz mono inB ops resp hn fb [.tuple #[tag, fieldsTerm l, Term.list []]]
        (fun L mL => by
          simp only [List.mem_singleton] at mL
          subst mL
          exact ⟨⟨tag, l, [], rfl, g, sl, by simp⟩, w₀, (line w₀).mpr h₀⟩)
        (fun w => by simp [sem, line]) hs rR hR swR
        (by
          have h := lineCost_eq tag (fieldsTerm l) []
          simp only [fcost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          simp only [List.length_nil, Nat.pow_zero] at h
          omega) (by simp) hM
      refine ⟨_, ?_, Or.inr ⟨T, rfl, hT, ⟨w₀, (sem w₀).mpr h₀⟩, sT⟩⟩
      unfold Elixir.Module.Types.Descr.«map_get_static/2»
      simp only [Term.list] at rT
      simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
        Elixir.Module.Types.Descr.«map_line_empty?/3», run, Lynx.Term.isMember, boolAtom, rT, splitT]
    · refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun w => ?_⟩⟩
      · unfold Elixir.Module.Types.Descr.«map_get_static/2»
        simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
          Elixir.Module.Types.Descr.«map_line_empty?/3», run, Lynx.Term.isMember, boolAtom]
      · cases h : denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w
        · rfl
        · obtain ⟨N, mN, -⟩ := init_sound ob.mopsE ob.mdopsE esem.soundS jops (m := n + 4) (by omega) rfl g sl (negs := []) (by simp) run w
            ((sem w).mp h)
          simp at mN
  · have wb : Bdd (MLit B) b := by
      rcases fb with ⟨k, rfl⟩ | wb
      · exact absurd ⟨_, _, _, rfl⟩ three
      · exact wb
    obtain ⟨lines, rl, hl, sl⟩ := dnf_neg_map (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl (m := n + 4) (by omega) wb
    have inBd : ∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w := fun w => by
      rw [denMF_bdd wb]; exact sl w
    cases lines with
    | nil =>
      refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun w => ?_⟩⟩
      · unfold Elixir.Module.Types.Descr.«map_get_static/2»
        rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
        · simp [getMapKeys_single, hb, rl, Term.list]
        · simp [getMapKeys_single, hb, rl, Term.list]
        · exact absurd ⟨_, _, _, rfl⟩ three
        · simp [getMapKeys_single, hb, rl, Term.list]
      · cases h : denMF B den b w
        · rfl
        · simpa using (inBd w).mp h
    | cons L rest =>
      obtain ⟨cost, clen⟩ := dnf_neg_map_fcost (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl (m := n + 4) (by omega) wb rl
      obtain ⟨T, rT, hT, sT⟩ := get_dnfL ob mz mono inB ops resp hn fb (L :: rest) hl inBd hs rR hR swR
        (c := sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) (ℓ := sizeOf b + 1) (by omega) (by omega) hM
      obtain ⟨w₀, h₀⟩ := (hl L List.mem_cons_self).2
      refine ⟨_, ?_, Or.inr ⟨T, rfl, hT, ⟨w₀, (inBd w₀).mpr ⟨L, List.mem_cons_self, h₀⟩⟩, sT⟩⟩
      unfold Elixir.Module.Types.Descr.«map_get_static/2»
      rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
      · simp [getMapKeys_single, hb, rl, rT, Term.list, splitT]
      · simp [getMapKeys_single, hb, rl, rT, Term.list, splitT]
      · exact absurd ⟨_, _, _, rfl⟩ three
      · simp [getMapKeys_single, hb, rl, rT, Term.list, splitT]


end

/-! `map_get/2` on the static types of a group. -/

/-- The levels `map_get_static/2` climbs on a map field, for a split and the atoms a negated set adds. -/
noncomputable def getCost (rs ds R : List Term) (b : Term) : Nat :=
  (rs.length + R.length) * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 + 1) + ds.length * (sizeOf b + 1)

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [])
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
include pl sp sp' up tr mapC mono inF sub ops lift

/-- `map_get/2` on a static map type of a group, with keys that split into static keys: `:badmap` on types not only of
maps, `:error` when their maps hold no value at the selected keys, and otherwise the union of those values, in the top
level of the fold, once the levels cover the cost of the split. -/
theorem g_get {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) {rs : List Term} {neg : Term} {ds : List Term} (hs : SplitOk rs neg ds)
    (hM : ∀ b R, mapLookup X (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      getCost rs ds R b ≤ M)
    {key : Term} {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + 8 ≤ m)
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok (splitT rs neg ds)) :
    ∃ res, Elixir.Module.Types.Descr.«map_get/2» (D m) (.map X) key = .ok res ∧
      ((res = .atom "badmap" ∧ ¬MOnlyT Nd Tp X) ∨
        (res = .atom "error" ∧ MOnlyT Nd Tp X ∧ ∃ b, mapLookup X (.atom "map") = some b ∧
          ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true → ∀ κ, SplitKey rs neg ds κ → w κ = none) ∨
        ∃ T b, res = .tuple #[.atom "ok", T] ∧ F M T ∧ MOnlyT Nd Tp X ∧ mapLookup X (.atom "map") = some b ∧
          (∃ x, TDen Nd Ty T x) ∧
          ∀ x, TDen Nd Ty T x ↔ ∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧
            ∃ κ, SplitKey rs neg ds κ ∧ w κ = some x) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 8 := ⟨m - 8, by omega⟩
  obtain ⟨ob, -, ops', emp, resp⟩ := fetch_base pl sp sp' up tr mapC mono inF sub ops lift
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have inB : ∀ {a}, TDA Nd L N n a → F 0 a := fun h => inF (tda_mono (Nat.le_succ n) h)
  have hKB : Kp + 3 ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 := by omega
  have opsB := ob.mopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have dopsB := ob.mdopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have mz : MapEx (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + 4) := fun fx =>
    let ⟨b, r, e⟩ := mapEx_up sp' up tr subB ob.none hKB opsB dopsB mapC fx
    ⟨b, fun m hm => r m (by omega), e⟩
  have cI : ∀ {a b c : Term} {m : Nat}, TDA Nd L N n a → TDA Nd L N n b → K₀ ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c → TDA Nd L N n c := fun ha hb hm run => by
    obtain ⟨c', hc', run'⟩ := pl.gc.inter ha hb
    rw [run' _ hm] at run; cases run; exact hc'
  have cD : ∀ {a b c : Term} {m : Nat}, TDA Nd L N n a → TDA Nd L N n b → K₀ ≤ m →
      Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c → TDA Nd L N n c := fun ha hb hm run => by
    obtain ⟨c', hc', run'⟩ := pl.gc.diff ha hb
    rw [run' _ hm] at run; cases run; exact hc'
  have esem : ElemSemS (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K) GW (TDen Nd Ty) (· = []) :=
    (((pl.pk.ex.1.restrict fun h => tda_mono (Nat.le_succ n) h).congrDen
      fun he v => lift_down pl lift he v) (tda_term n) cI cD).mono (by omega)
  have jsem : ElemDisjSem (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K) GW (TDen Nd Ty) (· = []) :=
    ElemDisjSem.mono (ElemDisjSem.congrDen (ElemDisjSem.restrict pl.pk.ex.2.1 fun h => tda_mono (Nat.le_succ n) h)
      fun he v => lift_down pl lift he v) (by omega)
  have jops : ElemDisj (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K) := pl.gc.jops.mono (by omega)
  have sX : DescrT Nd L N n X := tda_succ_fields pl.pk.gc.shape hX
  rw [Elixir.Module.Types.Descr.«map_get/2».eq_def]
  simp only [hk, Lynx.Except.ok_bind, Erlang.maps.«take/2», sD]
  have bad : ∀ r, Lynx.Dispatcher.pure (D (k + 8))
      (.function false "Elixir.Module.Types.Descr" "-map_get/2-fun-0-" 1 #[]) #[r] =
        Elixir.Module.Types.Descr.«-map_get/2-fun-0-/1» r := fun r => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_get/2-fun-0-/1».pure]
  cases hb : mapLookup X (.atom "map") with
  | none =>
    refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun ⟨h₁, w, hw⟩ => ?_⟩⟩
    · simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Lynx.Except.andAlso,
        bad, Elixir.Module.Types.Descr.«-map_get/2-fun-0-/1»]
    · have hn := h₁ w hw
      rw [TDen, gdw_map_iff sp'.gc, hn, hb, dn_none] at hw
      cases hw
  | some b =>
    have fb : MField (TDA Nd L N n) b := fieldC_map (sX.fields "map" b hb)
    have hR : TDA Nd L N (n + 1) (.map (rmM X)) := tda_map (descrC_rmM sX) (hashD_rmM (tda_hashD hX))
    have rE := g_empty1T sp' (up (sub (inF hR))) (m := k + 8) (by omega)
    have sR : ∀ w, TDen Nd Tp (.map (rmM X)) w ↔
        TDen Nd Tp (.map X) w ∧ (gptW Tp Nd nodeExp w).1.1 ≠ "map" := fun w => by
      rw [TDen, TDen, gdw_map_iff sp'.gc, gdw_map_iff sp'.gc, lookup_rmM]
      by_cases h : (gptW Tp Nd nodeExp w).1.1 = "map"
      · simp [h, dn_none]
      · simp [h]
    have only : MOnlyT Nd Tp X ↔ (∀ w, ¬TDen Nd Tp (.map (rmM X)) w) ∧
        ∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true := by
      constructor
      · rintro ⟨h₁, w, hw⟩
        refine ⟨fun v hv => ((sR v).mp hv).2 (h₁ v ((sR v).mp hv).1), ?_⟩
        have hn := h₁ w hw
        obtain ⟨w', hw'⟩ := pt_up sp' up tr subB ob.none hKB opsB dopsB hn
        rw [TDen, gdw_map_iff sp'.gc, hn, hb, hw' b fb] at hw
        exact ⟨w', hw⟩
      · rintro ⟨h₁, w, hw⟩
        refine ⟨fun v hv => Classical.byContradiction fun ne => h₁ v ((sR v).mpr ⟨hv, ne⟩), ?_⟩
        obtain ⟨fs, hfs⟩ := fin_up sp' up tr subB ob.none hKB opsB dopsB w [b] (by simpa using fb)
        refine ⟨gwMp fs, ?_⟩
        have hn : (gptW Tp Nd nodeExp (gwMp fs)).1.1 = "map" := by rw [gptW_mp]
        rw [TDen, gdw_map_iff sp'.gc, hn, hb, hfs b (by simp)]
        exact hw
    have key : Elixir.Module.Types.Descr.«descr_key?/2» (.map X) (.atom "map") = .ok (.atom "true") := by
      simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Term.true]
    have mo : Elixir.Module.Types.Descr.«map_only?/1» (D (k + 8)) (.map X) =
        .ok (boolAtom (bp (∀ w, ¬TDen Nd Tp (.map (rmM X)) w))) := by
      simp only [Elixir.Module.Types.Descr.«map_only?/1», Erlang.maps.«remove/2», Lynx.Except.ok_bind,
        equalExact_eq_decide]
      exact rE
    obtain ⟨R, rR, hR', swR⟩ := neg_keys_splitU (den := TDen Nd Ty) ob fb hs
    by_cases restE : ∀ w, ¬TDen Nd Tp (.map (rmM X)) w
    · rw [bp_true.mpr restE] at mo
      obtain ⟨res, run, ⟨rfl, emptyB⟩ | ⟨T, rfl, hT, ⟨w₀, hw₀⟩, sT⟩⟩ := mstatic_getL ob mz mono inB
        (fun i hi => (ops' i hi).toU) resp esem jops jsem (n := k + 4) (by omega) hb fb hs rR hR' swR
        (hM b R hb rR)
      · refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun h => ?_⟩⟩
        · simp [key, mo, run, Lynx.Except.andAlso, bad, Elixir.Module.Types.Descr.«-map_get/2-fun-0-/1»]
        · obtain ⟨-, w, hw⟩ := only.mp h
          rw [emptyB w] at hw; cases hw
      have ok : MOnlyT Nd Tp X := only.mpr ⟨restE, w₀, hw₀⟩
      obtain ⟨eb, reb, seb⟩ := emp hT
      cases eb
      · refine ⟨_, ?_, Or.inr (Or.inr ⟨T, b, rfl, hT, ok, rfl, Classical.byContradiction fun h => ?_, sT⟩)⟩
        · simp [key, mo, run, Lynx.Except.andAlso, reb (k + 8) (by omega), Lynx.Term.isMember, boolAtom]
        · exact absurd (seb.mpr fun x hx => h ⟨x, hx⟩) (by simp)
      · refine ⟨.atom "error", ?_, Or.inr (Or.inl ⟨rfl, ok, b, rfl, fun w hw κ hκ => ?_⟩)⟩
        · simp [key, mo, run, Lynx.Except.andAlso, reb (k + 8) (by omega), Lynx.Term.isMember, boolAtom]
        · cases h : w κ with
          | none => rfl
          | some x => exact absurd ((sT x).mpr ⟨w, hw, κ, hκ, h⟩) (seb.mp rfl x)
    · rw [bp_false.mpr restE] at mo
      refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun h => restE (only.mp h).1⟩⟩
      simp [key, mo, Lynx.Except.andAlso, bad, Elixir.Module.Types.Descr.«-map_get/2-fun-0-/1», boolAtom]

end

end Elixir.STTDescrProofsTest.Nest
