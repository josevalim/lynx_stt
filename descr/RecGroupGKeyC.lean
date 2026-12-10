module

public import Erlang.program
public import RecGroupGKeyB

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The split of a gradual key type of a group as a list of static splits whose puts its runs of
`map_update_static_dnf/6` give (`GDnf`), selecting the keys of the split of its upper bound (`key_splitGK`). -/

section
variable {Nd L : List Term} {N d K : Nat} (pk : GPkg Nd L N (d + 1) K)
include pk

/-- `map_split_keys_and_domains/1` on a gradual key type of a group, the same at every call depth: required and
optional atoms, a negated set, and required and optional domains, which read as a static split of all of them, and
select the keys of the dynamic part. -/
theorem gsplitXGK {X : List (Term × Term)} {Dy : Term} (hD : mapLookup X (.atom "dynamic") = some Dy)
    (tS : TDA Nd L N (d + 1) (.map (rmDyn X))) (tD : TDA Nd L N (d + 1) Dy)
    (shD : Dy = .atom "term" ∨ ∃ B, Dy = .map B) (incl : GSub Nd L N (d + 1) (.map (rmDyn X)) Dy)
    (aS : ∀ tag S, mapLookup X (.atom "atom") = some (.tuple #[.atom tag, .map S]) →
      (tag = "union" ∨ tag = "negation") → ASet S)
    (aD : ∀ Y, Dy = .map Y → ∀ tag S, mapLookup Y (.atom "atom") = some (.tuple #[.atom tag, .map S]) →
      (tag = "union" ∨ tag = "negation") → ASet S) :
    ∃ Yd Rs Os neg Ds Ds', (Dy = .atom "term" ∧ Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map Yd) ∨
        Dy = .map Yd) ∧ TDA Nd L N (d + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      (∀ m, K ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) (.map X) =
        .ok (.tuple #[Term.list Rs, Term.list Os, neg, Term.list Ds, Term.list Ds'])) ∧
      (neg = .atom "nil" ∨ ∃ Nn, neg = .map Nn ∧ Os = [] ∧ ASet Nn ∧
        ∀ r ∈ Rs, ∃ a, r = .atom a ∧ mapLookup Nn (.atom a) ≠ none) ∧
      SplitOk (Rs ++ Os) neg (Ds ++ Ds') ∧ ∀ κ, SplitKey (Rs ++ Os) neg (Ds ++ Ds') κ ↔ KPuKG Nd L N (d + 1) Yd κ := by
  obtain ⟨Yd, dds, unf, tYd, sYd, semY, rdd, hdds, hdat, hdk, aY⟩ := dyn_infoKG pk tD shD aD
  have sS := (g_descr pk tS).static
  obtain ⟨rds, rrd, hrds, hrat, hrk⟩ := dom_kindsKG pk tS sS
  have lX : mapLookup (rmDyn X) (.atom "atom") = mapLookup X (.atom "atom") := lookup_rmDyn_name X (by decide)
  obtain ⟨odds, rod, sod, ind⟩ := diff_atoms dds rds fun x mx => let ⟨s, _, e⟩ := hdds x mx; ⟨s, e⟩
  have rem : Erlang.maps.«remove/2» (.atom "dynamic") (.map X) = .ok (.map (rmDyn X)) := by
    simp [Erlang.maps.«remove/2», rmDyn]
  -- Atoms and kinds of the static part are those of the dynamic part.
  have inclA : ∀ s, amemV (mapLookup X (.atom "atom")) (.atom s) = Bool.true →
      amemV (mapLookup Yd (.atom "atom")) (.atom s) = Bool.true := fun s h =>
    (gden_atmKG pk (Z := Yd) _).mp ((semY _).mp (incl _ ((gden_atmKG pk (Z := rmDyn X) _).mpr (by rw [lX]; exact h))))
  have inclK : ∀ k, Term.atom (domKind k) ∈ rds → Term.atom (domKind k) ∈ dds := fun k h => by
    obtain ⟨w, hw, pw⟩ := (hrk _ (domKind_ne_atom k)).mp h
    exact (hdk _ (domKind_ne_atom k)).mpr ⟨w, (semY w).mp (incl w hw), pw⟩
  have dsK : ∀ k i, Term.atom (domKind k) ∈ rds ++ odds ↔ KPuKG Nd L N (d + 1) Yd (.dom k i) := fun k i => by
    have : KPuKG Nd L N (d + 1) Yd (.dom k i) ↔ Term.atom (domKind k) ∈ dds := (hdk _ (domKind_ne_atom k)).symm
    rw [this, List.mem_append]
    constructor
    · rintro (h | h)
      · exact inclK k h
      · exact sod _ h
    · intro h
      by_cases r : Term.atom (domKind k) ∈ rds
      · exact Or.inl r
      · exact Or.inr (ind _ h r)
  have hds : ∀ d ∈ rds ++ odds, ∃ s ∈ domainKinds, d = .atom s := fun d md =>
    (List.mem_append.mp md).elim (hrds d) fun h => hdds d (sod d h)
  have datom : Term.atom "atom" ∈ rds ++ odds ↔ Term.atom "atom" ∈ rds ∨ Term.atom "atom" ∈ dds := by
    rw [List.mem_append]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (sod _ h)
    · rintro (h | h)
      · exact Or.inl h
      · by_cases r : Term.atom "atom" ∈ rds
        · exact Or.inl r
        · exact Or.inr (ind _ h r)
  -- Splits with the domains of the dynamic part.
  have single : ∀ rs neg, (∀ s, SplitKey rs neg (rds ++ odds) (.atom s) ↔
      amemV (mapLookup Yd (.atom "atom")) (.atom s) = Bool.true) →
      ∀ κ, SplitKey rs neg (rds ++ odds) κ ↔ KPuKG Nd L N (d + 1) Yd κ := by
    intro rs neg h κ
    cases κ with
    | atom s => exact h s
    | dom k i => exact dsK k i
  -- The shapes of the atoms.
  have shapeX : mapLookup X (.atom "atom") = none ∨ ∃ (pos : Bool) (S : List (Term × Term)), ASet S ∧
      mapLookup X (.atom "atom") = some (.tuple #[.atom (if pos then "union" else "negation"), .map S]) := by
    cases h : mapLookup X (.atom "atom") with
    | none => exact Or.inl rfl
    | some x =>
      obtain ⟨⟨pos, S, rfl, -⟩, -⟩ := fieldC_atom ((tda_succ_fields pk.gc.shape tS).fields _ _ (lX.trans h))
      exact Or.inr ⟨pos, S, aS _ S h (by cases pos <;> simp), rfl⟩
  have shapeY : mapLookup Yd (.atom "atom") = none ∨ ∃ (pos : Bool) (S : List (Term × Term)), ASet S ∧
      mapLookup Yd (.atom "atom") = some (.tuple #[.atom (if pos then "union" else "negation"), .map S]) := by
    cases h : mapLookup Yd (.atom "atom") with
    | none => exact Or.inl rfl
    | some x =>
      obtain ⟨⟨pos, S, rfl, -⟩, -⟩ := fieldC_atom ((tda_succ_fields pk.gc.shape tYd).fields _ _ h)
      exact Or.inr ⟨pos, S, aY _ S h (by cases pos <;> simp), rfl⟩
  have noRat : mapLookup X (.atom "atom") = none ∨ (∃ S, mapLookup X (.atom "atom") =
      some (.tuple #[.atom "union", .map S])) → Term.atom "atom" ∉ rds := by
    rintro (h | ⟨S, h⟩) m
    · obtain ⟨S', h'⟩ := hrat.mp m; rw [lX, h] at h'; simp at h'
    · obtain ⟨S', h'⟩ := hrat.mp m; rw [lX, h] at h'; simp at h'
  have noDat : mapLookup Yd (.atom "atom") = none ∨ (∃ S, mapLookup Yd (.atom "atom") =
      some (.tuple #[.atom "union", .map S])) → Term.atom "atom" ∉ dds := by
    rintro (h | ⟨S, h⟩) m
    · obtain ⟨S', h'⟩ := hdat.mp m; rw [h] at h'; simp at h'
    · obtain ⟨S', h'⟩ := hdat.mp m; rw [h] at h'; simp at h'
  -- Splits without a negated set, or with one, and their domains.
  have okNil : ∀ rs : List Term, (∀ r ∈ rs, ∃ s, r = .atom s) → Term.atom "atom" ∉ rds ++ odds →
      SplitOk rs (.atom "nil") (rds ++ odds) := fun rs hrs na =>
    ⟨hrs, Or.inl rfl, hds, ⟨fun h => absurd h na, fun ⟨N, e⟩ => nomatch e⟩⟩
  have okNeg : ∀ rs : List Term, (∀ r ∈ rs, ∃ s, r = .atom s) → ∀ N, Term.atom "atom" ∈ rds ++ odds →
      SplitOk rs (.map N) (rds ++ odds) := fun rs hrs N ha =>
    ⟨hrs, Or.inr ⟨N, rfl⟩, hds, ⟨fun _ => ⟨N, rfl⟩, fun _ => ha⟩⟩
  have atomsOf : ∀ A : List String, ∀ r ∈ A.map Term.atom, ∃ s, r = .atom s := fun A r mr => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp mr; exact ⟨s, rfl⟩
  have memA : ∀ (A : List String) (s : String), Term.atom s ∈ A.map Term.atom ↔ s ∈ A := fun A s => by simp
  refine ⟨Yd, ?_⟩
  rcases shapeX with hx | ⟨px, S, aSS, hx⟩ <;> rcases shapeY with hy | ⟨py, Dn, aDD, hy⟩
  · -- No atoms.
    have na : Term.atom "atom" ∉ rds ++ odds := fun m => (datom.mp m).elim (noRat (Or.inl hx)) (noDat (Or.inl hy))
    refine ⟨[], [], .atom "nil", rds, odds, unf, tYd, sYd, fun m hm => ?_, Or.inl rfl, okNil _ (by simp) na,
      single _ _ fun s => by simp [SplitKey, hy, amemV]⟩
    rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
    rcases unf with ⟨rfl, ut⟩ | rfl
    · simp [getMapKeys_single, hD, ut, hx, hy, rem, rrd m hm, rdd m hm, rod]
    · simp [getMapKeys_single, hD, hx, hy, rem, rrd m hm, rdd m hm, rod]
  · cases py <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy
    · -- Atoms outside a dynamic negated set.
      have ha : Term.atom "atom" ∈ rds ++ odds := datom.mpr (Or.inr (hdat.mpr ⟨Dn, hy⟩))
      refine ⟨[], [], .map Dn, rds, odds, unf, tYd, sYd, fun m hm => ?_, Or.inr ⟨Dn, rfl, rfl, aDD, by simp⟩, okNeg _ (by simp) Dn ha,
        single _ _ fun s => by simp [SplitKey, hy, amemV]⟩
      rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
      rcases unf with ⟨rfl, ut⟩ | rfl
      · simp [getMapKeys_single, hD, ut, hx, hy, rem, rrd m hm, rdd m hm, rod]
      · simp [getMapKeys_single, hD, hx, hy, rem, rrd m hm, rdd m hm, rod]
    · -- Dynamic atoms, optional.
      obtain ⟨Dl, rDl, mDl⟩ := aset_listKG aDD
      have na : Term.atom "atom" ∉ rds ++ odds := fun m =>
        (datom.mp m).elim (noRat (Or.inl hx)) (noDat (Or.inr ⟨Dn, hy⟩))
      refine ⟨[], Dl.map Term.atom, .atom "nil", rds, odds, unf, tYd, sYd, fun m hm => ?_,
        Or.inl rfl, okNil _ (by simpa using atomsOf Dl) na, single _ _ fun s => by simp [SplitKey, hy, amemV, mDl]⟩
      rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
      rcases unf with ⟨rfl, ut⟩ | rfl
      · simp [getMapKeys_single, hD, ut, hx, hy, rem, rrd m hm, rdd m hm, rod, rDl]
      · simp [getMapKeys_single, hD, hx, hy, rem, rrd m hm, rdd m hm, rod, rDl]
  · cases px <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx
    · -- A static negated set without dynamic atoms: impossible, as some atom outside it would be dynamic.
      exfalso
      obtain ⟨c, hc⟩ := fresh_str (keyStrs S)
      have := inclA c (by simp [hx, amemV, lookup_fresh' hc])
      simp [hy, amemV] at this
    · -- Static atoms without dynamic atoms: none, as they would be dynamic.
      obtain ⟨Sl, rSl, mSl⟩ := aset_listKG aSS
      have na : Term.atom "atom" ∉ rds ++ odds := fun m =>
        (datom.mp m).elim (noRat (Or.inr ⟨S, hx⟩)) (noDat (Or.inl hy))
      refine ⟨Sl.map Term.atom, [], .atom "nil", rds, odds, unf, tYd, sYd, fun m hm => ?_,
        Or.inl rfl, okNil _ (by simpa using atomsOf Sl) na, single _ _ fun s => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
        rcases unf with ⟨rfl, ut⟩ | rfl
        · simp [getMapKeys_single, hD, ut, hx, hy, rem, rrd m hm, rdd m hm, rod, rSl]
        · simp [getMapKeys_single, hD, hx, hy, rem, rrd m hm, rdd m hm, rod, rSl]
      · simp only [SplitKey, List.append_nil, memA, mSl, hy, amemV]
        constructor
        · rintro (h | ⟨N, e, -⟩)
          · have := inclA s (by simpa [hx, amemV] using h)
            simp [hy, amemV] at this
          · cases e
        · intro h; cases h
  · cases px <;> cases py <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx hy
    · -- Both negated: the atoms outside both sets.
      obtain ⟨R, rR, aR, mR⟩ := aset_inter aDD aSS
      have ha : Term.atom "atom" ∈ rds ++ odds := datom.mpr (Or.inr (hdat.mpr ⟨Dn, hy⟩))
      refine ⟨[], [], .map R, rds, odds, unf, tYd, sYd, fun m hm => ?_, Or.inr ⟨R, rfl, rfl, aR, by simp⟩, okNeg _ (by simp) R ha,
        single _ _ fun s => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
        rcases unf with ⟨rfl, ut⟩ | rfl
        · simp [getMapKeys_single, hD, ut, hx, hy, rem, rrd m hm, rdd m hm, rod, rR]
        · simp [getMapKeys_single, hD, hx, hy, rem, rrd m hm, rdd m hm, rod, rR]
      · have i := inclA s
        simp only [hx, hy, amemV, Bool.not_eq_true'] at i
        simp only [SplitKey, List.append_nil, List.not_mem_nil, false_or, hy, amemV, Bool.not_eq_true']
        constructor
        · rintro ⟨N, e, h⟩
          cases e
          have := mR (.atom s)
          rw [h] at this
          cases hd : (mapLookup Dn (.atom s)).isSome
          · rfl
          · cases hs : (mapLookup S (.atom s)).isSome
            · have := i (by simpa using hs); simp [hd] at this
            · simp [hd, hs] at this
        · intro h
          refine ⟨R, rfl, ?_⟩
          have := mR (.atom s)
          cases hR : mapLookup R (.atom s)
          · rfl
          · rw [hR] at this; simp [h] at this
    · -- A static negated set with dynamic atoms: impossible, as some atom outside both would be dynamic.
      exfalso
      obtain ⟨c, hc⟩ := fresh_str (keyStrs S ++ keyStrs Dn)
      have := inclA c (by simp [hx, amemV, lookup_fresh' (fun m => hc (List.mem_append_left _ m))])
      simp [hy, amemV, lookup_fresh' (fun m => hc (List.mem_append_right _ m))] at this
    · -- Static atoms and a dynamic negated set: the static atoms, and the atoms outside both.
      obtain ⟨Sl, rSl, mSl⟩ := aset_listKG aSS
      obtain ⟨R, rR, aR, mR⟩ := aset_union aDD aSS
      have ha : Term.atom "atom" ∈ rds ++ odds := datom.mpr (Or.inr (hdat.mpr ⟨Dn, hy⟩))
      refine ⟨Sl.map Term.atom, [], .map R, rds, odds, unf, tYd, sYd, fun m hm => ?_,
        Or.inr ⟨R, rfl, rfl, aR, fun r mr => by
          obtain ⟨a, ma, rfl⟩ := List.mem_map.mp mr
          refine ⟨a, rfl, ?_⟩
          have := mR (.atom a)
          rw [(mSl a).mp ma, Bool.or_true] at this
          exact Option.isSome_iff_ne_none.mp this⟩,
        okNeg _ (by simpa using atomsOf Sl) R ha, single _ _ fun s => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
        rcases unf with ⟨rfl, ut⟩ | rfl
        · simp [getMapKeys_single, hD, ut, hx, hy, rem, rrd m hm, rdd m hm, rod, rSl, rR]
        · simp [getMapKeys_single, hD, hx, hy, rem, rrd m hm, rdd m hm, rod, rSl, rR]
      · have i := inclA s
        simp only [hx, hy, amemV, Bool.not_eq_true'] at i
        simp only [SplitKey, List.append_nil, memA, mSl, hy, amemV, Bool.not_eq_true']
        constructor
        · rintro (h | ⟨N, e, h⟩)
          · exact i h
          · cases e
            have := mR (.atom s)
            rw [h] at this
            cases hd : (mapLookup Dn (.atom s)).isSome
            · rfl
            · simp [hd] at this
        · intro h
          by_cases hs : (mapLookup S (.atom s)).isSome = Bool.true
          · exact Or.inl hs
          · refine Or.inr ⟨R, rfl, ?_⟩
            have := mR (.atom s)
            simp only [h, Bool.false_or] at this
            simp only [Bool.not_eq_true] at hs
            rw [hs] at this
            cases hR : mapLookup R (.atom s)
            · rfl
            · rw [hR] at this; cases this
    · -- Static and dynamic atoms: the static ones, and the dynamic ones they miss.
      obtain ⟨Sl, rSl, mSl⟩ := aset_listKG aSS
      obtain ⟨R, rR, aR, mR⟩ := aset_sub aDD aSS
      obtain ⟨Rl, rRl, mRl⟩ := aset_listKG aR
      have na : Term.atom "atom" ∉ rds ++ odds := fun m =>
        (datom.mp m).elim (noRat (Or.inr ⟨S, hx⟩)) (noDat (Or.inr ⟨Dn, hy⟩))
      have hrs : ∀ r ∈ Sl.map Term.atom ++ Rl.map Term.atom, ∃ s, r = .atom s := fun r mr =>
        (List.mem_append.mp mr).elim (atomsOf Sl r) (atomsOf Rl r)
      refine ⟨Sl.map Term.atom, Rl.map Term.atom, .atom "nil", rds, odds, unf, tYd, sYd, fun m hm => ?_,
        Or.inl rfl, okNil _ hrs na, single _ _ fun s => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
        rcases unf with ⟨rfl, ut⟩ | rfl
        · simp [getMapKeys_single, hD, ut, hx, hy, rem, rrd m hm, rdd m hm, rod, rSl, rR, rRl]
        · simp [getMapKeys_single, hD, hx, hy, rem, rrd m hm, rdd m hm, rod, rSl, rR, rRl]
      · have i := inclA s
        simp only [hx, hy, amemV] at i
        simp only [SplitKey, List.mem_append, memA, mSl, mRl, mR, hy, amemV]
        constructor
        · rintro ((h | h) | ⟨N, e, -⟩)
          · exact i h
          · exact (Bool.and_eq_true_iff.mp h).1
          · cases e
        · intro h
          by_cases hs : (mapLookup S (.atom s)).isSome = Bool.true
          · exact Or.inl (Or.inl hs)
          · exact Or.inl (Or.inr (by simp [h, hs]))


/-- A split of five lists from a gradual key type, as static splits whose puts its runs give. -/
theorem five_ssGK {Rs Os : List Term} {neg : Term} {Ds Ds' : List Term}
    (ex : neg = .atom "nil" ∨ ∃ Nn, neg = .map Nn ∧ Os = [] ∧ ASet Nn ∧
      ∀ r ∈ Rs, ∃ a, r = .atom a ∧ mapLookup Nn (.atom a) ≠ none)
    (ok : SplitOk (Rs ++ Os) neg (Ds ++ Ds')) :
    ∃ (Ss : List (List Term × Term × List Term)) (r : Nat),
      GDnf (.tuple #[Term.list Rs, Term.list Os, neg, Term.list Ds, Term.list Ds']) neg r (PutAny Ss) ∧
      (∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧
      (∀ sp ∈ Ss, SplitOk sp.1 sp.2.1 sp.2.2 ∧ ∀ N, sp.2.1 = .map N → sp.1 = []) ∧
      ∀ κ, (∃ sp ∈ Ss, SplitKey sp.1 sp.2.1 sp.2.2 κ) ↔ SplitKey (Rs ++ Os) neg (Ds ++ Ds') κ := by
  rcases ex with rfl | ⟨Nn, rfl, rfl, aN, hRs⟩
  · refine ⟨[(Rs ++ Os, .atom "nil", Ds ++ Ds')], (Rs ++ Os).length, gdnf_nil ok, ⟨fun N e => (nomatch e), ?_,
      fun κ => by simp⟩⟩
    intro sp msp
    simp only [List.mem_singleton] at msp
    subst msp
    exact ⟨ok, fun N e => nomatch e⟩
  · obtain ⟨A, rfl⟩ : ∃ A : List String, Rs = A.map Term.atom := by
      clear ok
      induction Rs with
      | nil => exact ⟨[], rfl⟩
      | cons x Rs ih =>
        obtain ⟨a, rfl, -⟩ := hRs x List.mem_cons_self
        obtain ⟨B, rfl⟩ := ih fun r mr => hRs r (List.mem_cons_of_mem _ mr)
        exact ⟨a :: B, rfl⟩
    have hA : ∀ a ∈ A, mapLookup Nn (.atom a) ≠ none := fun a ma => by
      obtain ⟨b, e, h⟩ := hRs _ (List.mem_map_of_mem ma)
      cases e; exact h
    have hat : Term.atom "atom" ∈ Ds ++ Ds' := ok.hatom.mpr ⟨Nn, rfl⟩
    have g := gdnf_req (A := A) (N := Nn) (ds := Ds) (ods := Ds') ok.hds hat hA
    have nilL : Term.list ([] : List Term) = .nil := rfl
    refine ⟨[(A.map Term.atom, .atom "nil", []), ([], .map Nn, Ds ++ Ds')], A.length, by rw [nilL]; exact g,
      fun N e => by cases e; exact aset_hNa aN, ?_, ?_⟩
    · intro sp msp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at msp
      rcases msp with rfl | rfl
      · refine ⟨⟨fun r mr => ?_, Or.inl rfl, by simp, ⟨by simp, fun ⟨N, e⟩ => nomatch e⟩⟩, fun N e => nomatch e⟩
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp mr; exact ⟨a, rfl⟩
      · exact ⟨⟨by simp, Or.inr ⟨Nn, rfl⟩, ok.hds, ok.hatom⟩, fun _ _ => rfl⟩
    · intro κ
      cases κ with
      | atom s => simp [SplitKey]
      | dom k i => simp [SplitKey]

/-- `map_split_keys_and_domains/1` on a gradual key type of a group whose atom sets hold atoms, the same at every
call depth: static splits whose puts its runs give, selecting the keys of the split of its upper bound. -/
theorem key_splitGK {key : Term} (gk : GG Nd L N (d + 1) key)
    (hA : ∀ Z, (key = .map Z ∨ ∃ X, key = .map X ∧ mapLookup X (.atom "dynamic") = some (.map Z)) →
      ∀ tag S, mapLookup Z (.atom "atom") = some (.tuple #[.atom tag, .map S]) → (tag = "union" ∨ tag = "negation") →
        ASet S) :
    ∃ (s neg : Term) (Ss : List (List Term × Term × List Term)) (r : Nat) (rs' : List Term) (neg' : Term)
      (ds' : List Term), (∀ m, K ≤ m →
        Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) key = .ok s ∧
        Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) (upper key) =
          .ok (splitT rs' neg' ds')) ∧
      GDnf s neg r (PutAny Ss) ∧ (∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧
      (∀ sp ∈ Ss, SplitOk sp.1 sp.2.1 sp.2.2 ∧ ∀ N, sp.2.1 = .map N → sp.1 = []) ∧
      SplitOk rs' neg' ds' ∧ (∀ N, neg' = .map N → rs' = []) ∧
      (∀ N, neg' = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧
      ∀ κ, (∃ sp ∈ Ss, SplitKey sp.1 sp.2.1 sp.2.2 κ) ↔ SplitKey rs' neg' ds' κ := by
  -- A static key type: its split, which is its upper bound's.
  have stat : ∀ {a : Term} {rs : List Term} {neg : Term} {ds : List Term}, upper a = a →
      (∀ m, K ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) a = .ok (splitT rs neg ds)) →
      SplitOk rs neg ds → (∀ N, neg = .map N → rs = []) → (∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) →
      ∃ (s neg₀ : Term) (Ss : List (List Term × Term × List Term)) (r : Nat) (rs' : List Term) (neg' : Term)
        (ds' : List Term), (∀ m, K ≤ m →
          Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) a = .ok s ∧
          Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) (upper a) =
            .ok (splitT rs' neg' ds')) ∧
        GDnf s neg₀ r (PutAny Ss) ∧ (∀ N, neg₀ = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧
        (∀ sp ∈ Ss, SplitOk sp.1 sp.2.1 sp.2.2 ∧ ∀ N, sp.2.1 = .map N → sp.1 = []) ∧
        SplitOk rs' neg' ds' ∧ (∀ N, neg' = .map N → rs' = []) ∧
        (∀ N, neg' = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧
        ∀ κ, (∃ sp ∈ Ss, SplitKey sp.1 sp.2.1 sp.2.2 κ) ↔ SplitKey rs' neg' ds' κ := by
    intro a rs neg ds ua run ok nr na
    refine ⟨_, neg, [(rs, neg, ds)], rs.length, rs, neg, ds, fun m hm => ⟨run m hm, by rw [ua]; exact run m hm⟩,
      gdnf_iff (gdnf_split ok nr) fun den M v w => (putAny_single (sp := (rs, neg, ds)) den M v w).symm, na,
      fun sp msp => by simp only [List.mem_singleton] at msp; subst msp; exact ⟨ok, nr⟩, ok, nr, na,
      fun κ => by simp⟩
  have naOf : ∀ {Z : List (Term × Term)}, (∀ tag S, mapLookup Z (.atom "atom") = some (.tuple #[.atom tag, .map S]) →
      (tag = "union" ∨ tag = "negation") → ASet S) → ∀ {neg : Term},
      (∀ N, neg = .map N → mapLookup Z (.atom "atom") = some (.tuple #[.atom "negation", .map N])) →
      ∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s := fun hZ neg nn N e =>
    aset_hNa (hZ "negation" N (nn N e) (Or.inr rfl))
  rcases gk with ⟨tk, rfl | ⟨A, rfl, sA⟩⟩ | ⟨X, Dy, rfl, hD, tS, tD, incl, -, shD⟩
  · obtain ⟨T, rs, neg, ds, term, run, ok, nr, nn, -⟩ := split_termKG pk
    obtain ⟨-, -, -, tA, -, -⟩ := unfolded_term_fields
    refine stat rfl run ok nr fun N e => ?_
    have := nn N e
    obtain ⟨T', term', -, tA', -, -⟩ := unfolded_term_fields
    rw [term] at term'; cases term'
    rw [tA'] at this
    simp only [Option.some.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.map.injEq] at this
    obtain ⟨-, rfl, -⟩ := this
    intro e me; simp at me
  · obtain ⟨rs, neg, ds, run, ok, nr, nn, -⟩ := split_mapKG pk tk sA
      (fun S h q hq => aset_atom (hA A (Or.inl rfl) "union" S h (Or.inl rfl)) hq)
    exact stat (upper_static sA) run ok nr (naOf (hA A (Or.inl rfl)) nn)
  · obtain ⟨Yd, Rs, Os, neg, Ds, Ds', unf, tYd, sYd, run, ex, ok, sk⟩ := gsplitXGK pk hD tS tD shD incl
      (fun tag S h ht => hA X (Or.inl rfl) tag S h ht)
      (fun Y e tag S h ht => hA Y (Or.inr ⟨X, rfl, by rw [hD, e]⟩) tag S h ht)
    obtain ⟨Ss, r, g, na, oks, skS⟩ := five_ssGK pk ex ok
    rw [upper_dyn hD]
    rcases unf with ⟨rfl, ut⟩ | rfl
    · obtain ⟨T, rs, neg', ds, ut', run', ok', nr', nn', sk'⟩ := split_termKG pk
      rw [ut] at ut'
      cases ut'
      refine ⟨_, neg, Ss, r, rs, neg', ds, fun m hm => ⟨run m hm, run' m hm⟩, g, na, oks, ok', nr', ?_,
        fun κ => (skS κ).trans ((sk κ).trans (sk' κ).symm)⟩
      intro N e
      have := nn' N e
      obtain ⟨T', term', -, tA', -, -⟩ := unfolded_term_fields
      rw [ut] at term'; cases term'
      rw [tA'] at this
      simp only [Option.some.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.map.injEq] at this
      obtain ⟨-, rfl, -⟩ := this
      intro e me; simp at me
    · obtain ⟨rs, neg', ds, run', ok', nr', nn', sk'⟩ := split_mapKG pk tYd sYd
        (fun S h q hq => aset_atom (hA Yd (Or.inr ⟨X, rfl, hD⟩) "union" S h (Or.inl rfl)) hq)
      exact ⟨_, neg, Ss, r, rs, neg', ds, fun m hm => ⟨run m hm, run' m hm⟩, g, na, oks, ok', nr',
        naOf (hA Yd (Or.inr ⟨X, rfl, hD⟩)) nn', fun κ => (skS κ).trans ((sk κ).trans (sk' κ).symm)⟩

end

end Elixir.STTDescrProofsTest.Nest
