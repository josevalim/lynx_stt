module

public import Erlang.program
public import RecGroupLattice
public import KeySortedLists

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Map constructors over the types with arrows of a recursive group: the types of a depth are the element types of
the map literals one depth up (an `OptBase` with the semantics of the deeper types), the maps `closed_map/1` and
`open_map/1` build from pairs of such types are types of the group one depth up when hashed, and they hold the maps
of values the pairs describe. -/

/-- What the map laws need of a group at a depth: the package one depth up and the semantic class of the depth. -/
structure GPkgL (Nd L : List Term) (N d K : Nat) : Prop where
  pk : GPkg Nd L N (d + 1) K
  gc : GClass (FunA (TDA Nd L N d)) Nd (TDA Nd L N d) nodeExp K

/-- The nodes `recursive_node?/1` accepts have groups that, under a deep invariant covering the terms `extra`, have
the packages of the map laws at every depth. -/
theorem recursive_group_pkgL {e : Term} (ce : Canonical e) (h : «recursive_node?/1» e = .ok Term.true)
    (extra : List Term) :
    ∃ (Nd L : List Term) (N : Nat), e ∈ Nd ∧ (∀ t ∈ extra, HashD N (· ∈ L) t) ∧ ∀ d, ∃ K, GPkgL Nd L N d K := by
  obtain ⟨k, n, S, A, rfl, env, hn, dis⟩ := recursive_node_spec ce h
  obtain ⟨L₀, N, g₀, hx⟩ := group_ok_ext (k := k) env hn extra
  obtain ⟨g, dc⟩ := group_dom g₀
  have no := nodesOk_of env hn dis g
  refine ⟨groupNodes k S A n, L₀ ++ domLits L₀, N, root_mem,
    fun t mt => closed_mono (fun x m => List.mem_append_left _ m) (Nat.le_refl _) (hx t mt), fun d => ?_⟩
  obtain ⟨K, ex⟩ := claim_all g no dc (d + 1) (Nat.le_refl _)
  obtain ⟨K', gcs⟩ := gclassA_uniform g no (d + 1)
  refine ⟨K + K', ⟨(gcs (d + 1) (Nat.le_refl _)).monoK (by omega), (ex [] (invA_nil (d + 1))).mono (by omega),
    fun T t => ?_, g.hN, g.leaf⟩, (gcs d (by omega)).monoK (by omega)⟩
  exact tda_mono (Nat.zero_le _) (tda_zero (td_tyT g no 0 T t))

section
variable {Nd L : List Term} {N Dp K : Nat} (pk : GPkg Nd L N Dp K)
include pk

/-- Types with arrows of a group are static. -/
theorem g_static_of {a : Term} (ha : TDA Nd L N Dp a) : Static a := by
  rcases pk.gc.cases ha with rfl | mn | ⟨M, rfl, sM⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (pk.gc.shape a mn))
  · exact Or.inr (Or.inl ⟨M, rfl, sM.static⟩)

/-- The types with arrows of a depth up to that of a package are element types of the optimized operations, with the
semantics of the package. -/
theorem g_optBase {j Kj : Nat} (le : j ≤ Dp) (gcj : GClass (FunA (TDA Nd L N j)) Nd (TDA Nd L N j) nodeExp Kj) :
    OptBase (TDA Nd L N j) GW (gdw (TDA Nd L N Dp) Nd nodeExp) (K + Kj + 3) where
  term := tda_term j
  den_term := fun w => (tyBase pk.gc).den_term w
  static := fun ha => g_static_of pk (tda_mono le ha)
  inhabited := ⟨⟨GVal.atm .nil, wf_atm _⟩⟩
  resp := fun he he' c d => gdw_resp pk.gc (tda_mono le he) (tda_mono le he') c _ d
  union := fun {a b} ha hb => by
    obtain ⟨c, hc, rc⟩ := gcj.union ha hb
    obtain ⟨c', -, rc', sc⟩ := eld_union pk.gc (tda_mono le ha) (tda_mono le hb)
    have := (rc (K + Kj + 3) (by omega)).symm.trans (rc' (K + Kj + 3) (by omega))
    cases this
    exact ⟨c, hc, fun m hm => rc m (by omega), sc⟩
  inter := fun {a b} ha hb => by
    obtain ⟨c, hc, rc⟩ := gcj.inter ha hb
    obtain ⟨c', -, rc', sc⟩ := eld_inter pk.gc (tda_mono le ha) (tda_mono le hb)
    have := (rc (K + Kj + 3) (by omega)).symm.trans (rc' (K + Kj + 3) (by omega))
    cases this
    exact ⟨c, hc, fun m hm => rc m (by omega), sc⟩
  diff := fun {a b} ha hb => by
    obtain ⟨c, hc, rc⟩ := gcj.diff ha hb
    obtain ⟨c', -, rc', sc⟩ := eld_diff pk.gc (tda_mono le ha) (tda_mono le hb)
    have := (rc (K + Kj + 3) (by omega)).symm.trans (rc' (K + Kj + 3) (by omega))
    cases this
    exact ⟨c, hc, fun m hm => rc m (by omega), sc⟩
  empty := fun {a} S ha => by
    obtain ⟨b, run⟩ := pk.gc.ops.empty (tda_mono le ha) S
    refine ⟨b, fun m hm => run m (by omega), fun hS => ?_⟩
    subst hS
    exact pk.ex.1.empty (tda_mono le ha) rfl (Nat.le_refl _) (run K (Nat.le_refl _))
  sub := fun {a b} ha hb =>
    ⟨_, fun m hm => g_sub2 pk (tda_mono le ha) (tda_mono le hb) (by omega), fun h => bp_true.mp h⟩
  disj := fun {a b} ha hb =>
    ⟨_, fun m hm => g_disj2 pk (tda_mono le ha) (tda_mono le hb) (by omega), fun h => bp_true.mp h⟩
  esub := fun S ha hb => let ⟨s, run⟩ := pk.gc.ops.sub (tda_mono le ha) (tda_mono le hb) S
    ⟨s, fun m hm => run m (by omega)⟩
  gsub := fun S ha hb => let ⟨s, run⟩ := pk.gc.ops.gsub (tda_mono le ha) (tda_mono le hb) S
    ⟨s, fun m hm => run m (by omega)⟩
  none := gcj.ops.none
  pos := by omega

end

/-! Points of maps. -/

section
variable {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {FV : Term → (Term → Bool) → Prop}

/-- Maps of values in the map field of a type. -/
def MTg (E : Term → Prop) (den : Term → V → Prop) (X : List (Term × Term)) (w : MW V) : Prop :=
  ∃ b, mapLookup X (.atom "map") = some b ∧ denMF E den b w = Bool.true

/-- Points of maps are maps of values. -/
theorem ptd_map (v : PtD E den tl FV) (h : v.1.1 = "map") :
    ∃ w, ∀ X : List (Term × Term), (denD (.map X) v ↔ MTg E den X w) := by
  obtain ⟨⟨name, p⟩, mem, ok⟩ := v
  simp only at h
  subst h
  obtain ⟨w, hw⟩ := ok.2.2.2.2.1 rfl
  refine ⟨w, fun X => ?_⟩
  rw [denD_map]
  simp only
  cases hb : mapLookup X (.atom "map") with
  | none => simp [MTg, hb, dn_none]
  | some b => simp [MTg, hb, dn_mapW (E := E) (den := den) hw]

end

/-! Map types of a group whose values are the maps of values satisfying a condition. -/

/-- The point of a well-formed value is the map of some values. -/
def MapOfG (Nd L : List Term) (N Dp : Nat) (w : GW) (mw : MW GW) : Prop :=
  ∀ Y : List (Term × Term), denD (.map Y) (gptW (TDA Nd L N Dp) Nd nodeExp w) ↔
    MTg (TDA Nd L N Dp) (gdw (TDA Nd L N Dp) Nd nodeExp) Y mw

/-- Map types of a group whose values are maps of values satisfying `Q`. -/
def MapsOfG (Nd L : List Term) (N Dp : Nat) (H : Term) (Q : MW GW → Prop) : Prop :=
  TDA Nd L N Dp H ∧ (∀ w, GDen Nd L N Dp H w → (gptW (TDA Nd L N Dp) Nd nodeExp w).1.1 = "map") ∧
    ∀ w mw, MapOfG Nd L N Dp w mw → (GDen Nd L N Dp H w ↔ Q mw)

section
variable {Nd L : List Term} {N Dp K : Nat}

theorem mapsOfG_congr {H : Term} {Q Q' : MW GW → Prop} (h : MapsOfG Nd L N Dp H Q) (e : ∀ w, Q w ↔ Q' w) :
    MapsOfG Nd L N Dp H Q' := ⟨h.1, h.2.1, fun p w hw => (h.2.2 p w hw).trans (e w)⟩

variable (pk : GPkg Nd L N Dp K)
include pk

/-- A map type of a single map field holds the maps of values of the field. -/
theorem mapsOfG_one {b : Term} (hb : TDA Nd L N Dp (.map [(.atom "map", b)])) :
    MapsOfG Nd L N Dp (.map [(.atom "map", b)]) (fun w => MTg (TDA Nd L N Dp) (gdw (TDA Nd L N Dp) Nd nodeExp)
      [(.atom "map", b)] w) := by
  refine ⟨hb, fun w hw => ?_, fun w mw hw => ?_⟩
  · rw [GDen, gdw_denD _ _ _ (map_notin pk.gc _), denD_map] at hw
    by_cases h : (gptW (TDA Nd L N Dp) Nd nodeExp w).1.1 = "map"
    · exact h
    · simp [mapLookup, h, dn_none] at hw
  · rw [GDen, gdw_denD _ _ _ (map_notin pk.gc _)]
    exact hw _

theorem sub_of_mapsG {A B : Term} {QA QB : MW GW → Prop} (hA : MapsOfG Nd L N Dp A QA) (hB : MapsOfG Nd L N Dp B QB)
    (h : ∀ w, QA w → QB w) : GSub Nd L N Dp A B := fun w hw => by
  obtain ⟨mw, hm⟩ := ptd_map _ (hA.2.1 w hw)
  exact (hB.2.2 w mw hm).mpr (h mw ((hA.2.2 w mw hm).mp hw))

/-- Inclusion of map types of a group holding maps of values satisfying conditions that imply each other. -/
theorem sub_trueG {A B : Term} {QA QB : MW GW → Prop} (hA : MapsOfG Nd L N Dp A QA) (hB : MapsOfG Nd L N Dp B QB)
    (h : ∀ w, QA w → QB w) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«subtype?/2» (D m) A B = .ok (.atom "true") := by
  rw [g_sub2 pk hA.1 hB.1 hm, bp_true.mpr (sub_of_mapsG pk hA hB h)]; rfl

end

/-! The maps of map literals of a group. -/

section
variable {Nd L : List Term} {N d K : Nat}

/-- Hashed maps of a single map literal of the types of a depth are types one depth up. -/
theorem tda_mleaf {k : Int} {tag : Term} {l : List (Term × Term)} (g : TagV (TDA Nd L N d) tag)
    (sl : FieldsV (TDA Nd L N d) l) (key : KeyOk (.tuple #[.integer k, tag, fieldsTerm l]))
    (hh : HashD N (· ∈ L) (.map [(.atom "map", .tuple #[.integer k, tag, fieldsTerm l])])) :
    TDA Nd L N (d + 1) (.map [(.atom "map", .tuple #[.integer k, tag, fieldsTerm l])]) := by
  refine tda_map ⟨fun q h => ?_, fun name w h => ?_⟩ hh
  · simp only [mapLookup, List.find?_cons, List.find?_nil, equalExact_eq_decide] at h
    by_cases e : compareExact (fuel q (.atom "map")) q (.atom "map") = .eq
    · exact ⟨"map", by simp [names], (compareExact_eq_atom _ _).mp e⟩
    · simp [e] at h
  · simp only [mapLookup, List.find?_cons, List.find?_nil, compareExact_eq_atom, Term.atom.injEq,
      equalExact_eq_decide] at h
    by_cases e : name = "map"
    · subst e
      simp at h
      subst h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, mleaf_field g sl key⟩))))
    · simp [e] at h

/-- Map types of a single map literal hold the maps of values of the literal. -/
theorem gmaps_leaf (pk : GPkg Nd L N (d + 1) K) {Ko : Nat}
    (ob : OptBase (TDA Nd L N (d + 1)) GW (gdw (TDA Nd L N (d + 1)) Nd nodeExp) Ko) {k : Int} {tag : Term}
    {l : List (Term × Term)} (g : TagV (TDA Nd L N d) tag) (sl : FieldsV (TDA Nd L N d) l)
    (hC : TDA Nd L N (d + 1) (.map [(.atom "map", .tuple #[.integer k, tag, fieldsTerm l])])) :
    MapsOfG Nd L N (d + 1) (.map [(.atom "map", .tuple #[.integer k, tag, fieldsTerm l])])
      (MSem (gdw (TDA Nd L N (d + 1)) Nd nodeExp) tag l) := by
  refine mapsOfG_congr (mapsOfG_one pk hC) fun w => ?_
  simp only [MTg, mapLookup, List.find?_cons, compareExact_eq_atom, decide_true, Option.map_some, Option.some.injEq,
    exists_eq_left', equalExact_eq_decide]
  exact denMF_leaf ob (sl.mono fun _ h => tda_mono (Nat.le_succ d) h) (g.mono fun _ h => tda_mono (Nat.le_succ d) h) w

end

section
variable {Nd L : List Term} {N d K : Nat} (pl : GPkgL Nd L N d K)
include pl

/-- The element types of the map literals of a package. -/
theorem GPkgL.obE : OptBase (TDA Nd L N d) GW (gdw (TDA Nd L N (d + 1)) Nd nodeExp) (K + K + 3) :=
  g_optBase pl.pk (Nat.le_succ d) pl.gc

/-- The map types of a package, as element types. -/
theorem GPkgL.obM : OptBase (TDA Nd L N (d + 1)) GW (gdw (TDA Nd L N (d + 1)) Nd nodeExp) (K + K + 3) :=
  g_optBase pl.pk (Nat.le_refl _) pl.pk.gc

/-- `map_descr/2` of pairs of types of a group is a map type of the group one depth up when hashed, holding the maps
of the constructor. -/
theorem g_descr_maps (tag : String) (ht : tag = "open" ∨ tag = "closed") {fs : List Term}
    (h : ∀ p ∈ fs, CPair (TDA Nd L N d) p) {C : Term} {K₀ : Nat}
    (run₀ : ∀ m, K₀ ≤ m → Elixir.Module.Types.Descr.«map_descr/2» (D (m + 1)) (.atom tag) (Term.list fs) = .ok C)
    (hh : HashD N (· ∈ L) C) :
    (∀ m, K + K + 3 ≤ m → Elixir.Module.Types.Descr.«map_descr/2» (D (m + 1)) (.atom tag) (Term.list fs) = .ok C) ∧
      MapsOfG Nd L N (d + 1) C (CSem (gdw (TDA Nd L N (d + 1)) Nd nodeExp) tag fs) := by
  obtain ⟨k, TAG, l, run, g, sl, key, look, tags⟩ := descr_leaf pl.obE tag ht fs h
  have e := (run₀ (K₀ + (K + K + 3)) (by omega)).symm.trans (run (K₀ + (K + K + 3)) (by omega))
  cases e
  have hC := tda_mleaf g sl key hh
  exact ⟨run, mapsOfG_congr (gmaps_leaf pl.pk pl.obM g sl hC) (msem_csem look tags)⟩

end

/-! Pairs of map constructors with a recursive node. -/

theorem hashD_cons {N : Nat} {Lf : Term → Prop} {a b : Term} (h : HashD N Lf (.cons a b)) : HashD N Lf a ∧ HashD N Lf b := by
  cases h with
  | cons _ _ h₁ h₂ => exact ⟨h₁, h₂⟩

theorem hashD_pair {N : Nat} {Lf : Term → Prop} {a b : Term} (h : HashD N Lf (.tuple #[a, b])) :
    HashD N Lf a ∧ HashD N Lf b :=
  ⟨(hashD_tuple.mp h).1 a (by simp), (hashD_tuple.mp h).1 b (by simp)⟩

/-- Hashed pairs that `map_pairs?/2` accepts with a recursive node are pairs of types with arrows of its group. -/
theorem map_pairs_tda {t : Term} (ct : Canonical t) {Nd L : List Term} {N : Nat} (mt : t ∈ Nd) (n : Nat) :
    ∀ (P : Term), Canonical P → HashD N (· ∈ L) P →
      Elixir.STTDescrProofsTest.«map_pairs?/2» P (.tuple #[.integer n, t]) = .ok (.atom "true") →
      ∃ fs, P = Term.list fs ∧ ∀ p ∈ fs, CPair (TDA Nd L N (n + 1)) p
  | .cons a rest, c, hh, h => by
    obtain ⟨pa, hr⟩ := pair_step h
    obtain ⟨ha, hrest⟩ := hashD_cons hh
    obtain ⟨fs, rfl, hfs⟩ := map_pairs_tda ct mt n rest (canon_cons c).2 hrest hr
    refine ⟨a :: fs, rfl, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · have ca := (canon_cons c).1
      rcases pa with ⟨s, v, b, rfl, hv⟩ | ⟨ks, v, rfl, hks, hv⟩
      · have cv : Canonical v := canon_tuple (canon_tuple ca (.tuple #[v, boolAtom b]) (by simp)) v (by simp)
        have hvh := (hashD_pair (hashD_pair ha).2).1
        exact Or.inl ⟨s, v, b, rfl, (arrows_static_tda ct mt n hv cv hvh).1⟩
      · have cv : Canonical v := canon_tuple ca v (by simp)
        exact Or.inr ⟨ks, v, rfl, hks, (arrows_static_tda ct mt n hv cv (hashD_pair ha).2).1⟩
    · exact hfs p hp
  | .nil, _, _, _ => ⟨[], rfl, by simp⟩
  | .integer _, _, _, h | .float _, _, _, h | .atom _, _, _, h | .reference _, _, _, h
  | .function _ _ _ _ _, _, _, h | .pid _, _, _, h | .tuple _, _, _, h | .map _, _, _, h
  | .bitstring _ _ _, _, _, h => by
    rw [Elixir.STTDescrProofsTest.«map_pairs?/2».eq_def] at h
    cases nil_of_eq h

/-! Map constructors with a recursive node. -/

/-- A closed map of pairs of types of a group is a subtype of the open map of the same pairs. -/
theorem g_ctor_closed_open {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {P : Term} (cP : Canonical P)
    (hp : Elixir.STTDescrProofsTest.«map_pairs?/2» P (.tuple #[.integer n, node]) = .ok (.atom "true")) :
    ∃ K, ∀ m, K ≤ m → ∀ depth,
      Elixir.STTDescrProofsTest.«map_constructor_closed_open:ensures/3» (D (m + 1)) P depth node = .ok (.atom "true") := by
  -- the maps the constructors build, under an invariant covering the pairs
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, pk₀⟩ := recursive_group_pkgL cn rn [P]
  obtain ⟨K₀, pl₀⟩ := pk₀ (n + 1)
  obtain ⟨fs, rfl, hfs₀⟩ := map_pairs_tda cn mt₀ n _ cP (hx₀ _ (by simp)) hp
  obtain ⟨kC, TC, lC, rC₀, -⟩ := descr_leaf pl₀.obE "closed" (Or.inr rfl) fs hfs₀
  obtain ⟨kO, TO, lO, rO₀, -⟩ := descr_leaf pl₀.obE "open" (Or.inl rfl) fs hfs₀
  -- an invariant covering the maps too
  obtain ⟨Nd, L, N, mt, hx, pkk⟩ := recursive_group_pkgL cn rn [Term.list fs,
    .map [(.atom "map", .tuple #[.integer kC, TC, fieldsTerm lC])],
    .map [(.atom "map", .tuple #[.integer kO, TO, fieldsTerm lO])]]
  obtain ⟨K, pl⟩ := pkk (n + 1)
  obtain ⟨fs', e, hfs⟩ := map_pairs_tda cn mt n _ cP (hx _ (by simp)) hp
  obtain rfl := list_inj e
  obtain ⟨rC, hC⟩ := g_descr_maps pl "closed" (Or.inr rfl) hfs rC₀ (hx _ (by simp))
  obtain ⟨rO, hO⟩ := g_descr_maps pl "open" (Or.inl rfl) hfs rO₀ (hx _ (by simp))
  refine ⟨K + K + 3, fun m hm depth => ?_⟩
  simp [Elixir.STTDescrProofsTest.«map_constructor_closed_open:ensures/3», Elixir.Module.Types.Descr.«closed_map/1»,
    Elixir.Module.Types.Descr.«open_map/1», rC m hm, rO m hm,
    sub_trueG pl.pk hC hO (fun w q => csem_open q) (m := m + 1) (by omega)]


/-! Single-key open maps, at every call depth. -/

/-- `open_map/1` of one required key is the open literal of that field. -/
theorem open_map_runU (a : String) {v : Term} (hv : Static v) : ∃ k : Int,
    (∀ m, Elixir.Module.Types.Descr.«open_map/1» (D (m + 1)) (Term.list [.tuple #[.atom a, .tuple #[v, .atom "false"]]]) =
      .ok (.map [(.atom "map", .tuple #[.integer k, .atom "open", fieldsTerm [(.atom a, .tuple #[v, .atom "false"])]])])) ∧
    KeyOk (.tuple #[.integer k, .atom "open", fieldsTerm [(.atom a, .tuple #[v, .atom "false"])]]) := by
  obtain ⟨k, leaf, key⟩ := leaf_new_key "open" (Or.inl rfl) [.tuple #[.atom a, .tuple #[v, .atom "false"]]]
  refine ⟨k, fun m => ?_, key⟩
  simp only [Elixir.Module.Types.Descr.«open_map/1», Elixir.Module.Types.Descr.«map_descr/2»,
    Elixir.Module.Types.Descr.«map_descr_pairs/1»]
  simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», Erlang.lists.«foldl_1/3»,
    Erlang.program.«Elixir.Module.Types.Descr:-map_descr_pairs/1-fun-0-/2».pure,
    Elixir.Module.Types.Descr.«-map_descr_pairs/1-fun-0-/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_boolean/1»,
    Elixir.Module.Types.Descr.«map_descr_pair/4», split_static hv, Lynx.Except.orElse, Lynx.Except.andAlso,
    Erlang.erlang.«==/2», ukeysort_one, Elixir.Module.Types.Descr.«map_descr_static/3», Elixir.Module.Types.Descr.«map_new/2»]
  simp only [Term.list] at leaf
  simp [fieldsTerm, Term.list, leaf]

/-- `open_map/1` of one optional key is the open literal of that field. -/
theorem open_map_optU (a : String) {v : Term} (hv : Static v) : ∃ k : Int,
    (∀ m, Elixir.Module.Types.Descr.«open_map/1» (D (m + 1)) (Term.list [.tuple #[.atom a, .tuple #[v, .atom "true"]]]) =
      .ok (.map [(.atom "map", .tuple #[.integer k, .atom "open", fieldsTerm [(.atom a, .tuple #[v, .atom "true"])]])])) ∧
    KeyOk (.tuple #[.integer k, .atom "open", fieldsTerm [(.atom a, .tuple #[v, .atom "true"])]]) := by
  obtain ⟨k, leaf, key⟩ := leaf_new_key "open" (Or.inl rfl) [.tuple #[.atom a, .tuple #[v, .atom "true"]]]
  refine ⟨k, fun m => ?_, key⟩
  simp only [Elixir.Module.Types.Descr.«open_map/1», Elixir.Module.Types.Descr.«map_descr/2»,
    Elixir.Module.Types.Descr.«map_descr_pairs/1»]
  simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», Erlang.lists.«foldl_1/3»,
    Erlang.program.«Elixir.Module.Types.Descr:-map_descr_pairs/1-fun-0-/2».pure,
    Elixir.Module.Types.Descr.«-map_descr_pairs/1-fun-0-/2», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_boolean/1»,
    Elixir.Module.Types.Descr.«map_descr_pair/4», split_static hv, Lynx.Except.orElse, Lynx.Except.andAlso,
    ukeysort_one, Elixir.Module.Types.Descr.«map_descr_static/3», Elixir.Module.Types.Descr.«map_new/2»]
  simp only [Term.list] at leaf
  simp [fieldsTerm, Term.list, leaf]

/-- `open_map/1` of one key with a field, at every call depth. -/
theorem open_map_fieldU (a : String) {v : Term} (hv : Static v) (b : Bool) : ∃ k : Int,
    (∀ m, Elixir.Module.Types.Descr.«open_map/1» (D (m + 1)) (Term.list [.tuple #[.atom a, .tuple #[v, boolAtom b]]]) =
      .ok (.map [(.atom "map", .tuple #[.integer k, .atom "open", fieldsTerm [(.atom a, .tuple #[v, boolAtom b])]])])) ∧
    KeyOk (.tuple #[.integer k, .atom "open", fieldsTerm [(.atom a, .tuple #[v, boolAtom b])]]) := by
  cases b
  · exact open_map_runU a hv
  · exact open_map_optU a hv

section
variable {E : Term → Prop}

theorem domsV_domLG (hterm : E (.atom "term")) (d : String) {v : Term} (he : E v) : DomsV E (domL d v) := by
  refine ⟨fun e me => ?_, ?_⟩
  · obtain ⟨s, ms, rfl⟩ := List.mem_map.mp me
    refine ⟨⟨s, rfl, ms⟩, ?_⟩
    by_cases h : s = d
    · simp [h, he]
    · simp [h, hterm]
  · simp only [domL, domainKinds, List.map_cons, List.map_nil]
    simp (config := { decide := true }) [atoms_cmp, Ord.compare]

/-- `open_map/1` of one domain kind is the open literal of its domains, at every call depth. -/
theorem open_map_domU (hterm : E (.atom "term")) {d : String} (hd : d ∈ domainKinds) {v : Term} (hv : Static v)
    (he : E v) : ∃ k : Int,
    (∀ m, Elixir.Module.Types.Descr.«open_map/1» (D (m + 1)) (Term.list [.tuple #[Term.list [.atom d], v]]) =
      .ok (.map [(.atom "map", .tuple #[.integer k, fieldsTerm (domL d v), .nil])])) ∧
    KeyOk (.tuple #[.integer k, fieldsTerm (domL d v), .nil]) := by
  obtain ⟨k, leaf, key⟩ := leaf_new_keyM (E := E) (Or.inr (Or.inr ⟨_, rfl, domsV_domLG hterm d he⟩)) []
  refine ⟨k, fun m => ?_, by simpa [Term.list] using key⟩
  have pa := put_all_dom hd v (m + 1)
  simp only [domKeysT, domainKinds, List.map_cons, List.map_nil] at pa
  simp only [Elixir.Module.Types.Descr.«open_map/1», Elixir.Module.Types.Descr.«map_descr/2»,
    Elixir.Module.Types.Descr.«map_descr_pairs/1»]
  simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», Erlang.lists.«foldl_1/3»,
    Erlang.program.«Elixir.Module.Types.Descr:-map_descr_pairs/1-fun-0-/2».pure, pairs_domain _ d hv,
    Elixir.Module.Types.Descr.«map_descr_domain/3», split_static hv, Elixir.Module.Types.Descr.«map_put_domain/3»,
    Erlang.erlang.«is_list/1», ukeysort_nil, Lynx.Except.orElse,
    Elixir.Module.Types.Descr.«map_descr_static/3», Elixir.Module.Types.Descr.«map_new/2»]
  rw [usort_one]
  simp only [Lynx.Except.ok_bind]
  rw [map_put_domain_one]
  simp only [Term.list] at pa leaf ⊢
  simp [pa, leaf]

variable {V : Type} {den : Term → V → Prop}

/-- The maps of an open literal of one atom key. -/
theorem msem_open_one (s : String) (f : Term) (w : MW V) :
    MSem den (.atom "open") [(.atom s, f)] w ↔ FieldSem den f (w (.atom s)) := by
  constructor
  · intro h
    have := h.atoms s
    unfold FSem at this
    simpa [lookup_cons_atom] using this
  · intro h
    refine ⟨fun s' => ?_, fun k i => by simp [tagSem_atom]⟩
    unfold FSem
    rw [lookup_cons_atom]
    by_cases e : s = s'
    · subst e; simpa using h
    · simp [e, mapLookup, tagSem_atom]

/-- The maps of an open literal of one domain kind. -/
theorem msem_dom (hnone : ∀ v, ¬den (.map []) v) (hterm : ∀ v, den (.atom "term") v) {d : String} {v : Term}
    (w : MW V) :
    MSem den (fieldsTerm (domL d v)) [] w ↔
      (d = "atom" → ∀ s, OkAt den v (w (.atom s))) ∧ ∀ k' i, domKind k' = d → OkAt den v (w (.dom k' i)) := by
  have ts : ∀ kind ∈ domainKinds, ∀ o, TagSem den (fieldsTerm (domL d v)) kind o ↔ (kind = d → OkAt den v o) := by
    intro kind mk o
    rw [tagSem_dom_iff hnone, lookup_domL mk]
    by_cases e : kind = d
    · simp [e, OkAt]
    · simp only [e, ite_false, OkAt]
      cases o <;> simp [hterm]
  constructor
  · intro h
    refine ⟨fun e s => ?_, fun k' i e => ?_⟩
    · have := h.atoms s
      unfold FSem at this
      simp only [mapLookup, List.find?_nil, Option.map_none, equalExact_eq_decide] at this
      exact (ts "atom" (by simp [domainKinds]) _).mp this e.symm
    · exact (ts _ (domKind_mem k') _).mp (h.doms k' i) e
  · rintro ⟨ha, hd'⟩
    refine ⟨fun s => ?_, fun k' i => (ts _ (domKind_mem k') _).mpr (hd' k' i)⟩
    unfold FSem
    simp only [mapLookup, List.find?_nil, Option.map_none, equalExact_eq_decide]
    exact (ts "atom" (by simp [domainKinds]) _).mpr fun e => ha e.symm s

end

section
variable {Nd L : List Term} {N d K : Nat} (pl : GPkgL Nd L N d K)
include pl

/-- An open map of one atom key with a field of a type of a group, hashed, holds the maps of values whose key holds
what the field allows. -/
theorem g_single_atom (s : String) {T : Term} (hT : TDA Nd L N d T) (b : Bool) {k : Int}
    (key : KeyOk (.tuple #[.integer k, .atom "open", fieldsTerm [(.atom s, .tuple #[T, boolAtom b])]]))
    (hh : HashD N (· ∈ L) (.map [(.atom "map", .tuple #[.integer k, .atom "open",
      fieldsTerm [(.atom s, .tuple #[T, boolAtom b])]])])) :
    MapsOfG Nd L N (d + 1) (.map [(.atom "map", .tuple #[.integer k, .atom "open",
      fieldsTerm [(.atom s, .tuple #[T, boolAtom b])]])])
      (fun w => FieldSem (gdw (TDA Nd L N (d + 1)) Nd nodeExp) (.tuple #[T, boolAtom b]) (w (.atom s))) := by
  have sl : FieldsV (TDA Nd L N d) [(.atom s, .tuple #[T, boolAtom b])] :=
    ⟨fun x mx => by simp at mx; subst mx; exact ⟨⟨s, rfl⟩, ⟨T, b, rfl, hT⟩⟩, by simp⟩
  have hC := tda_mleaf (Or.inl rfl) sl key hh
  exact mapsOfG_congr (gmaps_leaf pl.pk pl.obM (Or.inl rfl) sl hC) (msem_open_one s _)

/-- An open map of one domain kind with a type of a group, hashed, holds the maps of values whose keys of the kind
hold values of the type. -/
theorem g_single_kind {dk : String} {U : Term} (hU : TDA Nd L N d U) {k : Int}
    (key : KeyOk (.tuple #[.integer k, fieldsTerm (domL dk U), .nil]))
    (hh : HashD N (· ∈ L) (.map [(.atom "map", .tuple #[.integer k, fieldsTerm (domL dk U), .nil])])) :
    MapsOfG Nd L N (d + 1) (.map [(.atom "map", .tuple #[.integer k, fieldsTerm (domL dk U), .nil])])
      (fun w => (dk = "atom" → ∀ s, OkAt (gdw (TDA Nd L N (d + 1)) Nd nodeExp) U (w (.atom s))) ∧
        ∀ k' i, domKind k' = dk → OkAt (gdw (TDA Nd L N (d + 1)) Nd nodeExp) U (w (.dom k' i))) := by
  have g : TagV (TDA Nd L N d) (fieldsTerm (domL dk U)) := Or.inr (Or.inr ⟨_, rfl, domsV_domLG (tda_term d) dk hU⟩)
  have sl : FieldsV (TDA Nd L N d) [] := ⟨by simp, by simp⟩
  have hC := tda_mleaf (l := []) g sl key hh
  exact mapsOfG_congr (gmaps_leaf pl.pk pl.obM g sl hC)
    (msem_dom pl.obE.den_none pl.obE.den_term)

end

/-- A constructed map of pairs of types of a group holds, at an atom key, what its field there allows. -/
theorem g_ctor_atom {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tag : String} (ht : tag = "open" ∨ tag = "closed") {P : Term} (cP : Canonical P)
    (hp : Elixir.STTDescrProofsTest.«map_pairs?/2» P (.tuple #[.integer n, node]) = .ok (.atom "true")) (s : String) :
    ∃ K, ∀ m, K ≤ m → ∀ depth, Elixir.STTDescrProofsTest.«map_constructor_atom:ensures/5» (D (m + 1)) (.atom tag) P
      (.atom s) depth node = .ok (.atom "true") := by
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, pk₀⟩ := recursive_group_pkgL cn rn [P]
  obtain ⟨K₀, pl₀⟩ := pk₀ (n + 1)
  obtain ⟨fs, rfl, hfs₀⟩ := map_pairs_tda cn mt₀ n _ cP (hx₀ _ (by simp)) hp
  obtain ⟨kC, TC, lC, rC₀, -⟩ := descr_leaf pl₀.obE tag ht fs hfs₀
  obtain ⟨T, b, rA₀, eT₀, -⟩ := atom_field_run pl₀.obE tag ht s fs hfs₀
  obtain ⟨kH, rH, keyH⟩ := open_map_fieldU s (pl₀.obE.static eT₀) b
  obtain ⟨Nd, L, N, mt, hx, pkk⟩ := recursive_group_pkgL cn rn [Term.list fs,
    .map [(.atom "map", .tuple #[.integer kC, TC, fieldsTerm lC])],
    .map [(.atom "map", .tuple #[.integer kH, .atom "open", fieldsTerm [(.atom s, .tuple #[T, boolAtom b])]])]]
  obtain ⟨K, pl⟩ := pkk (n + 1)
  obtain ⟨fs', e, hfs⟩ := map_pairs_tda cn mt n _ cP (hx _ (by simp)) hp
  obtain rfl := list_inj e
  obtain ⟨rC, hC⟩ := g_descr_maps pl tag ht hfs rC₀ (hx _ (by simp))
  obtain ⟨T', b', rA, eT, iA⟩ := atom_field_run pl.obE tag ht s fs hfs
  have e' := (rA₀ (K₀ + K₀ + 3 + (K + K + 3)) (by omega)).symm.trans (rA (K₀ + K₀ + 3 + (K + K + 3)) (by omega))
  have e₀ : T' = T ∧ boolAtom b' = boolAtom b := by
    have := (Except.ok.inj e').symm
    simp only [Term.tuple.injEq, List.cons.injEq, Array.mk.injEq] at this
    exact ⟨this.1, this.2.1⟩
  have hb : b' = b := by cases b <;> cases b' <;> simp_all [boolAtom]
  obtain ⟨hT, -⟩ := e₀
  subst T' b'
  have hH := g_single_atom pl s eT b keyH (hx _ (by simp))
  refine ⟨K + K + 3, fun m hm depth => ?_⟩
  simp [Elixir.STTDescrProofsTest.«map_constructor_atom:ensures/5», construct_run tag ht, rC m hm,
    rA (m + 1) (by omega), rH m, sub_trueG pl.pk hC hH (fun w q => (iA _).mpr (q.1 s)) (m := m + 1) (by omega)]

/-- A constructed map of pairs of types of a group holds, at the keys of a kind, the values its domain there allows. -/
theorem g_ctor_kind {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tag : String} (ht : tag = "open" ∨ tag = "closed") {P : Term} (cP : Canonical P)
    (hp : Elixir.STTDescrProofsTest.«map_pairs?/2» P (.tuple #[.integer n, node]) = .ok (.atom "true"))
    {kind : String} (hk : kind ∈ domainKinds) (na : kind ≠ "atom") :
    ∃ K, ∀ m, K ≤ m → ∀ depth, Elixir.STTDescrProofsTest.«map_constructor_kind:ensures/5» (D (m + 1)) (.atom tag) P
      (.atom kind) depth node = .ok (.atom "true") := by
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, pk₀⟩ := recursive_group_pkgL cn rn [P]
  obtain ⟨K₀, pl₀⟩ := pk₀ (n + 1)
  obtain ⟨fs, rfl, hfs₀⟩ := map_pairs_tda cn mt₀ n _ cP (hx₀ _ (by simp)) hp
  obtain ⟨kC, TC, lC, rC₀, -⟩ := descr_leaf pl₀.obE tag ht fs hfs₀
  obtain ⟨U, rU₀, eU₀, -⟩ := domain_value_run pl₀.obE tag ht kind fs hfs₀
  obtain ⟨kH, rH, keyH⟩ := open_map_domU (tda_term (n + 1)) hk (pl₀.obE.static eU₀) eU₀
  obtain ⟨Nd, L, N, mt, hx, pkk⟩ := recursive_group_pkgL cn rn [Term.list fs,
    .map [(.atom "map", .tuple #[.integer kC, TC, fieldsTerm lC])],
    .map [(.atom "map", .tuple #[.integer kH, fieldsTerm (domL kind U), .nil])]]
  obtain ⟨K, pl⟩ := pkk (n + 1)
  obtain ⟨fs', e, hfs⟩ := map_pairs_tda cn mt n _ cP (hx _ (by simp)) hp
  obtain rfl := list_inj e
  obtain ⟨rC, hC⟩ := g_descr_maps pl tag ht hfs rC₀ (hx _ (by simp))
  obtain ⟨U', rU, eU, dU⟩ := domain_value_run pl.obE tag ht kind fs hfs
  obtain rfl := Except.ok.inj ((rU₀ (K₀ + K₀ + 3 + (K + K + 3)) (by omega)).symm.trans
    (rU (K₀ + K₀ + 3 + (K + K + 3)) (by omega)))
  have hH := g_single_kind pl eU keyH (hx _ (by simp))
  refine ⟨K + K + 3, fun m hm depth => ?_⟩
  simp [Elixir.STTDescrProofsTest.«map_constructor_kind:ensures/5», construct_run tag ht, rC m hm,
    rU (m + 1) (by omega), rH m,
    sub_trueG pl.pk hC hH (fun w q => ⟨fun e => absurd e na, fun k i e => by
      subst e; exact (ckind_iff dU _).mp (q.2 k i)⟩) (m := m + 1) (by omega)]

/-! Map values realizing maps of values. -/

/-- The well-formed values of a map value, as a map of well-formed values. -/
noncomputable def mwOf (fs : List (MKey × GVal)) : MW GW := fun k => (gmw fs k).map toW

theorem wf_mp_cons {fs : List (MKey × GVal)} (hv : GVal.WF (.mp fs)) (q : MKey) (x : GW) :
    GVal.WF (.mp ((q, x.1) :: fs)) := by
  intro u h
  cases h with
  | refl => trivial
  | step r c =>
    obtain ⟨k, mk⟩ := c
    rcases List.mem_cons.mp mk with e | mk
    · simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact x.2 u r
    · exact hv u (.step r ⟨k, mk⟩)

theorem wf_mp_filter {fs : List (MKey × GVal)} (hv : GVal.WF (.mp fs)) (p : MKey × GVal → Bool) :
    GVal.WF (.mp (fs.filter p)) := by
  intro u h
  cases h with
  | refl => trivial
  | step r c =>
    obtain ⟨k, mk⟩ := c
    exact hv u (.step r ⟨k, (List.mem_filter.mp mk).1⟩)

theorem mwOf_cons (fs : List (MKey × GVal)) (q : MKey) (x : GW) :
    mwOf ((q, x.1) :: fs) = fun k => if k = q then some x else mwOf fs k := by
  funext k
  simp only [mwOf, gmw, List.find?_cons]
  by_cases e : k = q
  · subst e
    simp only [decide_true, Option.map_some, ite_true]
    exact congrArg some (Subtype.ext (toW_val x.2))
  · have : ¬q = k := fun h => e h.symm
    simp [this, e]

theorem find?_filter_ne (q : MKey) (k : MKey) (ne : k ≠ q) : ∀ fs : List (MKey × GVal),
    (fs.filter fun e => !decide (e.1 = q)).find? (fun e => decide (e.1 = k)) = fs.find? (fun e => decide (e.1 = k))
  | [] => rfl
  | e :: fs => by
    by_cases h : e.1 = q
    · have : ¬e.1 = k := fun h' => ne (h'.symm.trans h)
      have hq : ¬q = k := fun h' => this (h.trans h')
      simp [List.filter_cons, h, List.find?_cons, this, hq, find?_filter_ne q k ne fs]
    · simp [List.filter_cons, h, List.find?_cons, find?_filter_ne q k ne fs]

theorem find?_filter_eq (q : MKey) : ∀ fs : List (MKey × GVal),
    (fs.filter fun e => !decide (e.1 = q)).find? (fun e => decide (e.1 = q)) = none
  | [] => rfl
  | e :: fs => by
    by_cases h : e.1 = q
    · simp [List.filter_cons, h, find?_filter_eq q fs]
    · simp [List.filter_cons, h, List.find?_cons, find?_filter_eq q fs]

theorem mwOf_filter (fs : List (MKey × GVal)) (q : MKey) :
    mwOf (fs.filter fun e => !decide (e.1 = q)) = fun k => if k = q then none else mwOf fs k := by
  funext k
  simp only [mwOf, gmw]
  by_cases e : k = q
  · subst e; simp [find?_filter_eq]
  · simp [e, find?_filter_ne q k e]

section
variable {Nd L : List Term} {N Dp : Nat}

/-- Map values are maps of their values. -/
theorem mapOfG_mp {fs : List (MKey × GVal)} (hv : GVal.WF (.mp fs)) :
    MapOfG Nd L N Dp ⟨.mp fs, hv⟩ (mwOf fs) := fun Y => by
  rw [denD_map]
  show dn "map" (mapLookup Y (.atom "map"))
    (0, .nil, valM (TDA Nd L N Dp) (fun a x => gden (TDA Nd L N Dp) Nd nodeExp x a) (gmw fs)) = Bool.true ↔ _
  cases hb : mapLookup Y (.atom "map") with
  | none => simp [MTg, hb, dn_none]
  | some b =>
    rw [dn_mapW (E := TDA Nd L N Dp) (den := gdw (TDA Nd L N Dp) Nd nodeExp) (valM_toW _ _ _ hv)]
    simp only [MTg, hb, Option.some.injEq, exists_eq_left']
    rfl

/-- Values of map types holding maps only are map values. -/
theorem mapsOfG_mp {H : Term} {Q : MW GW → Prop} (hH : MapsOfG Nd L N Dp H Q) {w : GW} (hw : GDen Nd L N Dp H w) :
    ∃ fs hv, w = ⟨.mp fs, hv⟩ ∧ Q (mwOf fs) := by
  obtain ⟨v, wv⟩ := w
  have name := hH.2.1 _ hw
  cases v with
  | mp fs => exact ⟨fs, wv, rfl, (hH.2.2 _ _ (mapOfG_mp wv)).mp hw⟩
  | _ => simp [gptW, gpoint] at name

/-- Map types holding maps only hold the maps of values their condition allows. -/
theorem mapsOfG_mem {H : Term} {Q : MW GW → Prop} (hH : MapsOfG Nd L N Dp H Q) {fs : List (MKey × GVal)}
    (hv : GVal.WF (.mp fs)) (q : Q (mwOf fs)) : GDen Nd L N Dp H ⟨.mp fs, hv⟩ :=
  (hH.2.2 _ _ (mapOfG_mp hv)).mpr q

end

/-! The least fields of constructed maps. -/

section
variable {Nd L : List Term} {N d K : Nat} (pl : GPkgL Nd L N d K)
include pl

theorem g_nonempty {C : Term} {Q : MW GW → Prop} (hC : MapsOfG Nd L N (d + 1) C Q) {M : Nat} (hM : K ≤ M)
    (r : (Elixir.Module.Types.Descr.«empty?/1» (D M) C >>= fun y => Erlang.erlang.«not/1» y) = .ok (.atom "true")) :
    ∃ fs, ∃ hv : GVal.WF (.mp fs), Q (mwOf fs) := by
  rw [g_empty1 pl.pk hC.1 hM, Lynx.Except.ok_bind] at r
  have : ∃ w, GDen Nd L N (d + 1) C w := Classical.byContradiction fun h => by
    rw [bp_true.mpr fun w hw => h ⟨w, hw⟩] at r
    simp [boolAtom, Erlang.erlang.«not/1»] at r
  obtain ⟨w, hw⟩ := this
  obtain ⟨fs, hv, -, q⟩ := mapsOfG_mp hC hw
  exact ⟨fs, hv, q⟩

theorem g_sub_of_true {A B : Term} {QA QB : MW GW → Prop} (hA : MapsOfG Nd L N (d + 1) A QA)
    (hB : MapsOfG Nd L N (d + 1) B QB) {M : Nat} (hM : K ≤ M)
    (r : Elixir.Module.Types.Descr.«subtype?/2» (D M) A B = .ok (.atom "true")) {fs : List (MKey × GVal)}
    (hv : GVal.WF (.mp fs)) (q : QA (mwOf fs)) : QB (mwOf fs) := by
  rw [g_sub2 pl.pk hA.1 hB.1 hM] at r
  have incl := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj r))
  obtain ⟨fs', hv', e, q'⟩ := mapsOfG_mp hB (incl _ (mapsOfG_mem hA hv q))
  cases e
  exact q'

end

/-- The field at an atom key of a constructed map of pairs of types of a group holds only values of a type, and is
optional only if that type is, when the map is non-empty and holds only maps whose key holds a value of that type. -/
theorem g_ctor_atom_least {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tag : String} (ht : tag = "open" ∨ tag = "closed") {P : Term} (cP : Canonical P)
    (hp : Elixir.STTDescrProofsTest.«map_pairs?/2» P (.tuple #[.integer n, node]) = .ok (.atom "true")) (s : String)
    {v : Term} (cv : Canonical v) (hv : «arrows_static?/2» v (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (o : Bool) :
    ∃ K, ∀ m, K ≤ m →
      (Elixir.STTDescrProofsTest.«construct/2» (D (m + 1)) (.atom tag) P >>= fun x =>
        Elixir.Module.Types.Descr.«empty?/1» (D (m + 1)) x >>= fun y => Erlang.erlang.«not/1» y) = .ok (.atom "true") →
      (Elixir.STTDescrProofsTest.«construct/2» (D (m + 1)) (.atom tag) P >>= fun x =>
        Elixir.Module.Types.Descr.«open_map/1» (D (m + 1)) (Term.list [.tuple #[.atom s, .tuple #[v, boolAtom o]]]) >>=
          fun y => Elixir.Module.Types.Descr.«subtype?/2» (D (m + 1)) x y) = .ok (.atom "true") →
      ∀ depth, Elixir.STTDescrProofsTest.«map_constructor_atom_least:ensures/7» (D (m + 1)) (.atom tag) P (.atom s)
        v (boolAtom o) depth node = .ok (.atom "true") := by
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, pk₀⟩ := recursive_group_pkgL cn rn [P, v]
  obtain ⟨K₀, pl₀⟩ := pk₀ (n + 1)
  obtain ⟨fs, rfl, hfs₀⟩ := map_pairs_tda cn mt₀ n _ cP (hx₀ _ (by simp)) hp
  obtain ⟨kC, TC, lC, rC₀, -⟩ := descr_leaf pl₀.obE tag ht fs hfs₀
  have ev₀ := (arrows_static_tda cn mt₀ n hv cv (hx₀ v (by simp))).1
  obtain ⟨kH, rH, keyH⟩ := open_map_fieldU s (pl₀.obE.static ev₀) o
  obtain ⟨Nd, L, N, mt, hx, pkk⟩ := recursive_group_pkgL cn rn [Term.list fs, v,
    .map [(.atom "map", .tuple #[.integer kC, TC, fieldsTerm lC])],
    .map [(.atom "map", .tuple #[.integer kH, .atom "open", fieldsTerm [(.atom s, .tuple #[v, boolAtom o])]])]]
  obtain ⟨K, pl⟩ := pkk (n + 1)
  obtain ⟨fs', e, hfs⟩ := map_pairs_tda cn mt n _ cP (hx _ (by simp)) hp
  obtain rfl := list_inj e
  have ev : TDA Nd L N (n + 1) v := (arrows_static_tda cn mt n hv cv (hx v (by simp))).1
  obtain ⟨rC, hC⟩ := g_descr_maps pl tag ht hfs rC₀ (hx _ (by simp))
  obtain ⟨T, b, rA, eT, iA⟩ := atom_field_run pl.obE tag ht s fs hfs
  have hH := g_single_atom pl s ev o keyH (hx _ (by simp))
  refine ⟨K + K + 3, fun m hm r1 r2 depth => ?_⟩
  rw [construct_run tag ht, rC m hm, Lynx.Except.ok_bind] at r1 r2
  rw [rH m, Lynx.Except.ok_bind] at r2
  obtain ⟨fs₀, wf₀, hw⟩ := g_nonempty pl hC (by omega) r1
  have inc := fun {fs : List (MKey × GVal)} (hv : GVal.WF (.mp fs)) q => g_sub_of_true pl hC hH (by omega) r2 hv q
  -- every value of the field is a value of the type
  have sem : ∀ x, gdw (TDA Nd L N (n + 2)) Nd nodeExp T x → gdw (TDA Nd L N (n + 2)) Nd nodeExp v x := by
    intro x hx'
    have q : CSem (gdw (TDA Nd L N (n + 2)) Nd nodeExp) tag fs (mwOf ((MKey.atom s, x.1) :: fs₀)) := by
      rw [mwOf_cons]
      exact csem_set hw s ((iA (some x)).mp ((fieldSem_mk).mpr (Or.inr ⟨x, rfl, hx'⟩)))
    have hs := inc (wf_mp_cons wf₀ _ x) q
    rw [mwOf_cons, fieldSem_mk] at hs
    simp at hs
    exact hs
  -- an optional field allows no value, which only an optional field of the type allows
  have opt : o = Bool.true ∨ b = Bool.false := by
    cases b
    · exact Or.inr rfl
    · have q : CSem (gdw (TDA Nd L N (n + 2)) Nd nodeExp) tag fs
          (mwOf (fs₀.filter fun e => !decide (e.1 = MKey.atom s))) := by
        rw [mwOf_filter]
        exact csem_set hw s ((iA none).mp ((fieldSem_mk).mpr (Or.inl ⟨rfl, rfl⟩)))
      have hs := inc (wf_mp_filter wf₀ _) q
      rw [mwOf_filter, fieldSem_mk] at hs
      simp at hs
      exact Or.inl hs
  have sub : Elixir.Module.Types.Descr.«subtype?/2» (D (m + 1)) T v = .ok (.atom "true") := by
    rw [g_sub2 pl.pk (tda_mono (Nat.le_succ _) eT) (tda_mono (Nat.le_succ _) ev) (by omega),
      bp_true.mpr (show GSub Nd L N (n + 1 + 1) _ v from sem)]; rfl
  simp only [Elixir.STTDescrProofsTest.«map_constructor_atom_least:ensures/7», rA (m + 1) (by omega),
    Lynx.Except.ok_bind]
  rcases opt with rfl | rfl
  · cases b <;> simp [Erlang.erlang.«element/2», sub, boolAtom, Lynx.Except.orElse]
  · cases o <;> simp [Erlang.erlang.«element/2», sub, boolAtom, Lynx.Except.orElse, Erlang.erlang.«not/1»]

/-- The domain of a kind of a constructed map of pairs of types of a group holds only values of a type when the map is
non-empty and holds only maps whose keys of the kind hold values of that type. -/
theorem g_ctor_kind_least {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tag : String} (ht : tag = "open" ∨ tag = "closed") {P : Term} (cP : Canonical P)
    (hp : Elixir.STTDescrProofsTest.«map_pairs?/2» P (.tuple #[.integer n, node]) = .ok (.atom "true"))
    {kind : String} (hk : kind ∈ domainKinds) (na : kind ≠ "atom")
    {v : Term} (cv : Canonical v) (hv : «arrows_static?/2» v (.tuple #[.integer n, node]) = .ok (.atom "true")) :
    ∃ K, ∀ m, K ≤ m →
      (Elixir.STTDescrProofsTest.«construct/2» (D (m + 1)) (.atom tag) P >>= fun x =>
        Elixir.Module.Types.Descr.«empty?/1» (D (m + 1)) x >>= fun y => Erlang.erlang.«not/1» y) = .ok (.atom "true") →
      (Elixir.STTDescrProofsTest.«construct/2» (D (m + 1)) (.atom tag) P >>= fun x =>
        Elixir.Module.Types.Descr.«open_map/1» (D (m + 1)) (Term.list [.tuple #[Term.list [.atom kind], v]]) >>=
          fun y => Elixir.Module.Types.Descr.«subtype?/2» (D (m + 1)) x y) = .ok (.atom "true") →
      ∀ depth, Elixir.STTDescrProofsTest.«map_constructor_kind_least:ensures/6» (D (m + 1)) (.atom tag) P
        (.atom kind) v depth node = .ok (.atom "true") := by
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, pk₀⟩ := recursive_group_pkgL cn rn [P, v]
  obtain ⟨K₀, pl₀⟩ := pk₀ (n + 1)
  obtain ⟨fs, rfl, hfs₀⟩ := map_pairs_tda cn mt₀ n _ cP (hx₀ _ (by simp)) hp
  obtain ⟨kC, TC, lC, rC₀, -⟩ := descr_leaf pl₀.obE tag ht fs hfs₀
  have ev₀ := (arrows_static_tda cn mt₀ n hv cv (hx₀ v (by simp))).1
  obtain ⟨kH, rH, keyH⟩ := open_map_domU (tda_term (n + 1)) hk (pl₀.obE.static ev₀) ev₀
  obtain ⟨Nd, L, N, mt, hx, pkk⟩ := recursive_group_pkgL cn rn [Term.list fs, v,
    .map [(.atom "map", .tuple #[.integer kC, TC, fieldsTerm lC])],
    .map [(.atom "map", .tuple #[.integer kH, fieldsTerm (domL kind v), .nil])]]
  obtain ⟨K, pl⟩ := pkk (n + 1)
  obtain ⟨fs', e, hfs⟩ := map_pairs_tda cn mt n _ cP (hx _ (by simp)) hp
  obtain rfl := list_inj e
  have ev : TDA Nd L N (n + 1) v := (arrows_static_tda cn mt n hv cv (hx v (by simp))).1
  obtain ⟨rC, hC⟩ := g_descr_maps pl tag ht hfs rC₀ (hx _ (by simp))
  obtain ⟨U, rU, eU, dU⟩ := domain_value_run pl.obE tag ht kind fs hfs
  have hH := g_single_kind pl ev keyH (hx _ (by simp))
  refine ⟨K + K + 3, fun m hm r1 r2 depth => ?_⟩
  rw [construct_run tag ht, rC m hm, Lynx.Except.ok_bind] at r1 r2
  rw [rH m, Lynx.Except.ok_bind] at r2
  obtain ⟨fs₀, wf₀, hw⟩ := g_nonempty pl hC (by omega) r1
  have inc := fun {fs : List (MKey × GVal)} (hv : GVal.WF (.mp fs)) q => g_sub_of_true pl hC hH (by omega) r2 hv q
  obtain ⟨k, hkd⟩ := exists_domKind hk na
  subst hkd
  have sem : ∀ x, gdw (TDA Nd L N (n + 2)) Nd nodeExp U x → gdw (TDA Nd L N (n + 2)) Nd nodeExp v x := by
    intro x hx'
    have q : CSem (gdw (TDA Nd L N (n + 2)) Nd nodeExp) tag fs (mwOf ((MKey.dom k 0, x.1) :: fs₀)) := by
      rw [mwOf_cons]
      exact csem_setD hw k ((ckind_iff dU _).mpr (Or.inr ⟨x, rfl, hx'⟩))
    have hs := (inc (wf_mp_cons wf₀ _ x) q).2 k 0 rfl
    rw [mwOf_cons] at hs
    simp [OkAt] at hs
    exact hs
  have sub : Elixir.Module.Types.Descr.«subtype?/2» (D (m + 1)) U v = .ok (.atom "true") := by
    rw [g_sub2 pl.pk (tda_mono (Nat.le_succ _) eU) (tda_mono (Nat.le_succ _) ev) (by omega),
      bp_true.mpr (show GSub Nd L N (n + 1 + 1) _ v from sem)]; rfl
  simp [Elixir.STTDescrProofsTest.«map_constructor_kind_least:ensures/6», rU (m + 1) (by omega), sub]

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Tuple operations over the types with arrows of a recursive group: the tuple field of a type of a depth holds tuples
of values of the types one depth down, so the generic semantics of the tuple operations over an `OptBase` apply with
the semantics of the group, and the types they build are types of the group once a second hash invariant covers
them. -/

/-! Maps without their tuple field. -/

theorem descrC_rmT {Fn TF LF MF : Term → Prop} {X : List (Term × Term)} (sX : DescrC Fn TF LF MF X) :
    DescrC Fn TF LF MF (rmT X) where
  keys q h := by
    have : (mapLookup X q).isSome := by
      simp only [rmT, mapLookup_remove] at h
      split at h
      · simp at h
      · exact h
    exact sX.keys q this
  fields name x h := by
    rw [lookup_rmT] at h
    split at h
    · cases h
    · exact sX.fields name x h

theorem hashD_rmT {N : Nat} {Lf : Term → Prop} {X : List (Term × Term)} (h : HashD N Lf (.map X)) :
    HashD N Lf (.map (rmT X)) := by
  cases h with
  | map _ h₁ h₂ h₃ =>
    exact .map _ (fun e me => h₁ e (List.mem_filter.mp me).1) (fun e me => h₂ e (List.mem_filter.mp me).1)
      (fun e me => h₃ e (List.mem_filter.mp me).1)

theorem hashD_single_tuple {N : Nat} {Lf : Term → Prop} {X : List (Term × Term)} (h : HashD N Lf (.map X)) {b : Term}
    (hb : mapLookup X (.atom "tuple") = some b) : HashD N Lf (.map [(.atom "tuple", b)]) :=
  .map _ (fun e me => by simp at me; subst me; exact .atom _)
    (fun e me => by simp at me; subst me; exact hashD_of_lookup h hb)
    (fun e me i hi => by simp at me; subst me; cases hi)

/-- `empty_seen?/2` of a map of a tuple field only checks the tuple field. -/
theorem tuple_empty_of_single {d : Dispatcher} {x S : Term} {β : Bool}
    (h : Elixir.Module.Types.Descr.«empty_seen?/2» d (.map [(.atom "tuple", x)]) S = .ok (boolAtom β)) :
    Elixir.Module.Types.Descr.«tuple_empty?/2» d x S = .ok (boolAtom β) := by
  have ne := map_ne_none (B := [(.atom "tuple", x)]) (by simp)
  rw [Elixir.Module.Types.Descr.«empty_seen?/2».eq_def] at h
  simp [getMapKeys_single, mapLookup, ne, equalExact_eq_decide, Lynx.Except.andAlso, Erlang.erlang.«not/1»,
    Erlang.erlang.«==/2», Erlang.erlang.«is_map_key/2»] at h
  cases ht : Elixir.Module.Types.Descr.«tuple_empty?/2» d x S with
  | error e => simp [ht] at h
  | ok v =>
    simp only [ht, Lynx.Except.ok_bind] at h
    split at h <;> cases β <;> simp_all [boolAtom]

/-- A guard runs its body or its fallback. -/
theorem guard_cases {α : Type} (g : Except Exception Term) (body next : Unit → Except Exception α) :
    Lynx.Except.guard g body next = body () ∨ Lynx.Except.guard g body next = next () ∨
      Lynx.Except.guard g body next = .error .exhausted := by
  rw [Lynx.Except.guard_eq]
  cases g with
  | error e =>
    cases e <;> simp [Lynx.Except.tryWith]
  | ok v =>
    simp only [Lynx.Except.tryWith]
    split
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

/-- `tuple_insert_at_checked/3` on a static map with a tuple field gives a map only through
`tuple_insert_static/3`, when the map holds only tuples. -/
theorem checked_static {d : Dispatcher} {X : List (Term × Term)} (sD : mapLookup X (.atom "dynamic") = none)
    (hk : Elixir.Module.Types.Descr.«descr_key?/2» (.map X) (.atom "tuple") = .ok (.atom "true")) {c : Bool}
    (hc : Elixir.Module.Types.Descr.«non_empty_tuple_only?/1» d (.map X) = .ok (boolAtom c)) {i x : Term}
    {Y : List (Term × Term)}
    (run : Elixir.Module.Types.Descr.«tuple_insert_at_checked/3» d (.map X) i x = .ok (.map Y)) :
    c = Bool.true ∧ Elixir.Module.Types.Descr.«tuple_insert_static/3» d (.map X) i x = .ok (.map Y) := by
  unfold Elixir.Module.Types.Descr.«tuple_insert_at_checked/3» at run
  simp only [Erlang.maps.«take/2», sD, Lynx.Except.ok_bind, hk, hc] at run
  cases h7 : Lynx.Except.orElse (Erlang.erlang.«==/2» i (.integer 0))
      (Elixir.Module.Types.Descr.«tuple_of_size_at_least_static?/2» d (.map X) i) with
  | error e => cases c <;> simp [h7, Lynx.Except.andAlso, boolAtom] at run
  | ok s =>
    cases c
    · simp [h7, Lynx.Except.andAlso, boolAtom, Lynx.Except.guard, Erlang.erlang.«/=/2», pure, Except.pure] at run
    · simp only [h7, Lynx.Except.andAlso, boolAtom, Lynx.Except.ok_bind, pure, Except.pure, ite_true] at run
      refine ⟨rfl, ?_⟩
      rcases guard_cases _ _ _ with e | e | e <;> rw [e] at run
      · exact run
      · simp [Erlang.erlang.«/=/2», Lynx.Except.tryWith] at run
      · cases run

/-! The tuples of the types of a group. -/

theorem map_val_inj : ∀ u u' : List GW, u.map Subtype.val = u'.map Subtype.val → u = u'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [Subtype.ext h.1, map_val_inj as bs h.2]

theorem gwTup_inj {u u' : List GW} (e : gwTup u = gwTup u') : u = u' := by
  have := congrArg Subtype.val e
  simp only [gwTup, GVal.tup.injEq] at this
  exact map_val_inj u u' this

section
variable {Nd L : List Term} {N n K : Nat} (pk : GPkg Nd L N (n + 1) K)
include pk

/-- A tuple of values belongs to a map type when its tuple field, over the types one depth down, holds it. -/
theorem gden_tup {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "tuple") = some b)
    (fb : TField (TDA Nd L N n) b) (u : List GW) :
    GDen Nd L N (n + 1) (.map X) (gwTup u) ↔
      denTF (TDA Nd L N n) (gdw (TDA Nd L N (n + 1)) Nd nodeExp) b u = Bool.true := by
  have sub : ∀ {a}, TDA Nd L N n a → TDA Nd L N (n + 1) a := fun h => tda_mono (Nat.le_succ n) h
  rw [GDen, gdw_map_iff pk.gc, gptW_tup]
  simp only [hb, dn_tuple, denTF]
  rcases fb with ⟨k, rfl⟩ | wb
  · rw [denO_top, denO_top]
  · rw [denO_bdd tlit_not (wb.mono fun t ht => TLit.mono (fun _ h => sub h) ht), denO_bdd tlit_not wb,
      eval_ext wb fun t ht => (valT_subC pk.gc sub u ht.1.1).symm]

/-- A value belongs to a map without its tuple field when it belongs to the map and is not a tuple. -/
theorem gden_rmT (X : List (Term × Term)) (w : GW) :
    GDen Nd L N (n + 1) (.map (rmT X)) w ↔
      GDen Nd L N (n + 1) (.map X) w ∧ (gptW (TDA Nd L N (n + 1)) Nd nodeExp w).1.1 ≠ "tuple" := by
  rw [GDen, GDen, gdw_map_iff pk.gc, gdw_map_iff pk.gc, lookup_rmT]
  by_cases h : (gptW (TDA Nd L N (n + 1)) Nd nodeExp w).1.1 = "tuple"
  · simp [h, dn_none]
  · simp [h]

/-- A value belongs to a map with a new tuple field when it belongs to the map and is not a tuple, or it is a tuple of
the new field. -/
theorem gden_put {X : List (Term × Term)} {b' : Term} (fb : TField (TDA Nd L N n) b') (w : GW) :
    GDen Nd L N (n + 1) (.map (mapPut (.atom "tuple") b' X)) w ↔
      (GDen Nd L N (n + 1) (.map X) w ∧ (gptW (TDA Nd L N (n + 1)) Nd nodeExp w).1.1 ≠ "tuple") ∨
        ∃ u, w = gwTup u ∧ denTF (TDA Nd L N n) (gdw (TDA Nd L N (n + 1)) Nd nodeExp) b' u = Bool.true := by
  by_cases h : (gptW (TDA Nd L N (n + 1)) Nd nodeExp w).1.1 = "tuple"
  · obtain ⟨u, rfl⟩ := gw_tuple h
    rw [gden_tup pk (by rw [lookup_put]; simp) fb u]
    constructor
    · intro hu; exact Or.inr ⟨u, rfl, hu⟩
    · rintro (⟨-, ne⟩ | ⟨u', e, hu⟩)
      · exact absurd h ne
      · obtain rfl := gwTup_inj e
        exact hu
  · rw [GDen, GDen, gdw_map_iff pk.gc, gdw_map_iff pk.gc, lookup_put]
    simp only [h, ite_false, ne_eq, not_false_eq_true, and_true]
    constructor
    · exact Or.inl
    · rintro (h' | ⟨u, rfl, -⟩)
      · exact h'
      · exact absurd (by rw [gptW_tup]) h

end

section
variable {Nd L : List Term} {N n K : Nat} (pl : GPkgL Nd L N n K)
include pl

/-- `tuple_insert_at_checked/3` on a static map type of a group, when it gives a map: the input holds only tuples, the
map comes from `tuple_insert_static/3`, and it puts a tuple field holding the tuples of the input with a value of the
element inserted. -/
theorem g_insert_tuple {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) {x : Term} (hx : TDA Nd L N n x) (i : Nat) {m : Nat}
    (hm : K + K + 6 ≤ m) {Y : List (Term × Term)}
    (run : Elixir.Module.Types.Descr.«tuple_insert_at_checked/3» (D m) (.map X) (.integer i) x = .ok (.map Y)) :
    (mapLookup X (.atom "tuple")).isSome ∧ (∀ w, GDen Nd L N (n + 1) (.map X) w → ∃ u, w = gwTup u) ∧
      Elixir.Module.Types.Descr.«tuple_insert_static/3» (D m) (.map X) (.integer i) x = .ok (.map Y) ∧
      ∃ b', Y = mapPut (.atom "tuple") b' X ∧ TField (TDA Nd L N n) b' ∧
        ∀ u, denTF (TDA Nd L N n) (gdw (TDA Nd L N (n + 1)) Nd nodeExp) b' u = Bool.true ↔
          Ins (fun v => GDen Nd L N (n + 1) (.map X) (gwTup v)) i (GDen Nd L N (n + 1) x) u := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have pk := pl.pk
  have sX : DescrT Nd L N n X := tda_succ_fields pk.gc.shape hX
  have hh := tda_hashD hX
  cases hb : mapLookup X (.atom "tuple") with
  | none =>
    exfalso
    unfold Elixir.Module.Types.Descr.«tuple_insert_at_checked/3» at run
    simp only [Erlang.maps.«take/2», sD, Lynx.Except.ok_bind] at run
    simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Lynx.Except.andAlso,
      Lynx.Except.guard] at run
    split at run
    · simp [Erlang.erlang.«/=/2»] at run
    · cases h : Elixir.Module.Types.Descr.«tuple_of_size_at_least_static?/2» (D (k + 3)) (.map X) (.integer i) <;>
        simp [h, Erlang.erlang.«/=/2»] at run
  | some b =>
    have fb : TField (TDA Nd L N n) b := fieldC_tuple (sX.fields "tuple" b hb)
    have tR : TDA Nd L N (n + 1) (.map (rmT X)) := tda_map (descrC_rmT sX) (hashD_rmT hh)
    have tT : TDA Nd L N (n + 1) (.map [(.atom "tuple", b)]) :=
      tda_map (descrC_put descrC_nil fb) (hashD_single_tuple hh hb)
    have rE := g_empty1 pk tR (m := k + 3) (by omega)
    have reb := g_empty1 pk tT (m := k + 3) (by omega)
    rw [empty_map_seen] at reb
    replace reb := tuple_empty_of_single reb
    have nonEmpty : Elixir.Module.Types.Descr.«non_empty_tuple_only?/1» (D (k + 3)) (.map X) =
        .ok (boolAtom (bp (∀ w, ¬GDen Nd L N (n + 1) (.map (rmT X)) w) &&
          !bp (∀ w, ¬GDen Nd L N (n + 1) (.map [(.atom "tuple", b)]) w))) := by
      simp only [Elixir.Module.Types.Descr.«non_empty_tuple_only?/1», Erlang.maps.«take/2», hb, equalExact_eq_decide]
      rw [show (List.filter (fun entry => !decide (compareExact (fuel (.atom "tuple") entry.fst) (.atom "tuple")
        entry.fst = .eq)) X) = rmT X from rfl]
      simp only [Lynx.Except.ok_bind, rE, reb]
      cases bp (∀ w, ¬GDen Nd L N (n + 1) (.map (rmT X)) w) <;>
        cases bp (∀ w, ¬GDen Nd L N (n + 1) (.map [(.atom "tuple", b)]) w) <;>
        simp [Lynx.Except.andAlso, Erlang.erlang.«not/1», boolAtom]
    have key : Elixir.Module.Types.Descr.«descr_key?/2» (.map X) (.atom "tuple") = .ok (.atom "true") := by
      simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Term.true]
    obtain ⟨c, srun⟩ := checked_static sD key nonEmpty run
    have only : ∀ w, ¬GDen Nd L N (n + 1) (.map (rmT X)) w := by
      simp only [Bool.and_eq_true, bp_true] at c
      exact c.1
    obtain ⟨b', e, tb', sb'⟩ := insert_static (den := gdw (TDA Nd L N (n + 1)) Nd nodeExp) pl.obE (n := k) (by omega)
      hb fb hx i srun
    simp only [Term.map.injEq] at e
    subst e
    have onlyX : ∀ w, GDen Nd L N (n + 1) (.map X) w → ∃ u, w = gwTup u := fun w hw => by
      by_cases h : (gptW (TDA Nd L N (n + 1)) Nd nodeExp w).1.1 = "tuple"
      · exact gw_tuple h
      · exact absurd ((gden_rmT pk X w).mpr ⟨hw, h⟩) (only w)
    refine ⟨rfl, onlyX, srun, b', rfl, tb', fun u => ?_⟩
    rw [sb']
    exact ins_congr fun v => (gden_tup pk hb fb v).symm

end

/-! Inserting into tuple types with a recursive node. -/

/-- Inserting values of a type into the tuples of a type of a group, at an index, is monotone in both types: the
inserted maps are covered by a second hash invariant, once the first one fixes them at every call depth. -/
theorem g_tuple_insert_subtype {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {left right small large : Term} (cl : Canonical left) (cr : Canonical right) (cs : Canonical small)
    (cg : Canonical large)
    (hl : «arrows_static?/2» left (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hr : «arrows_static?/2» right (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hs : «arrows_static?/2» small (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hg : «arrows_static?/2» large (.tuple #[.integer n, node]) = .ok (.atom "true")) (z : Int) :
    ∃ K, ∀ m, K ≤ m →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) left right = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) small large = .ok (.atom "true") →
      (∃ YL, Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) left (.integer z) small = .ok (.map YL)) →
      (∃ YR, Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) right (.integer z) large = .ok (.map YR)) →
      ∃ YL YR, Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) left (.integer z) small = .ok (.map YL) ∧
        Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) right (.integer z) large = .ok (.map YR) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) (.map YL) (.map YR) = .ok (.atom "true") := by
  -- The inserted maps, fixed at every call depth by a first hash invariant.
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, pk₀⟩ := recursive_group_pkgL cn rn [left, right, small, large]
  obtain ⟨K₀, pl₀⟩ := pk₀ (n + 1)
  have tl₀ := arrows_static_tda cn mt₀ (n + 1) hl cl (hx₀ _ (by simp))
  have tr₀ := arrows_static_tda cn mt₀ (n + 1) hr cr (hx₀ _ (by simp))
  have ts₀ := arrows_static_tda cn mt₀ n hs cs (hx₀ _ (by simp))
  have tg₀ := arrows_static_tda cn mt₀ n hg cg (hx₀ _ (by simp))
  rcases tl₀.2 with rfl | ⟨XL, rfl, sDL⟩
  · refine ⟨0, fun m _ _ _ ⟨YL, h⟩ _ => ?_⟩
    rw [insert_at_term] at h; cases h
  rcases tr₀.2 with rfl | ⟨XR, rfl, sDR⟩
  · refine ⟨0, fun m _ _ _ _ ⟨YR, h⟩ => ?_⟩
    rw [insert_at_term] at h; cases h
  by_cases neg : z < 0
  · refine ⟨0, fun m _ _ _ ⟨YL, h⟩ _ => ?_⟩
    rw [insert_at_neg _ _ _ neg] at h; cases h
  obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := ⟨z.toNat, by omega⟩
  have ins₀ : ∀ {X : List (Term × Term)} {x : Term}, TDA Nd₀ L₀ N₀ (n + 1 + 1) (.map X) →
      mapLookup X (.atom "dynamic") = none → TDA Nd₀ L₀ N₀ (n + 1) x →
      (x = .atom "term" ∨ ∃ Z, x = .map Z ∧ mapLookup Z (.atom "dynamic") = none) →
      (∃ res, ∀ m, K₀ + K₀ + 6 ≤ m → Elixir.Module.Types.Descr.«tuple_insert_static/3» (D m) (.map X) (.integer i) x =
        .ok res) ∨
      ∀ m, K₀ + K₀ + 6 ≤ m → ∀ Y, Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) (.map X) (.integer i) x ≠
        .ok (.map Y) := by
    intro X x hX sD hx sx
    cases hb : mapLookup X (.atom "tuple") with
    | none =>
      refine Or.inr fun m hm Y h => ?_
      rw [insert_at_static _ _ _ sx] at h
      have := (g_insert_tuple pl₀ hX sD hx i hm h).1
      rw [hb] at this; cases this
    | some b =>
      have fb : TField (TDA Nd₀ L₀ N₀ (n + 1)) b :=
        fieldC_tuple ((tda_succ_fields pl₀.pk.gc.shape hX).fields "tuple" b hb)
      obtain ⟨res, run⟩ := insert_static_okU (den := gdw (TDA Nd₀ L₀ N₀ (n + 1 + 1)) Nd₀ nodeExp) pl₀.obE hb fb hx i
      refine Or.inl ⟨res, fun m hm => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      exact run k (by omega)
  rcases ins₀ tl₀.1 sDL ts₀.1 ts₀.2 with ⟨resL, rresL⟩ | noL
  rotate_left
  · exact ⟨K₀ + K₀ + 6, fun m hm _ _ ⟨YL, h⟩ _ => absurd h (noL m hm YL)⟩
  rcases ins₀ tr₀.1 sDR tg₀.1 tg₀.2 with ⟨resR, rresR⟩ | noR
  rotate_left
  · exact ⟨K₀ + K₀ + 6, fun m hm _ _ _ ⟨YR, h⟩ => absurd h (noR m hm YR)⟩
  -- A second hash invariant covering the inserted maps.
  obtain ⟨Nd, L, N, mt, hx, pkk⟩ := recursive_group_pkgL cn rn [.map XL, .map XR, small, large, resL, resR]
  obtain ⟨K, pl⟩ := pkk (n + 1)
  have tl := (arrows_static_tda cn mt (n + 1) hl cl (hx _ (by simp))).1
  have tr := (arrows_static_tda cn mt (n + 1) hr cr (hx _ (by simp))).1
  have ts := (arrows_static_tda cn mt n hs cs (hx _ (by simp))).1
  have tg := (arrows_static_tda cn mt n hg cg (hx _ (by simp))).1
  have pk := pl.pk
  have hK := pk.gc.hK
  refine ⟨K₀ + K₀ + 6 + (K + K + 6), fun m hm hsub hsubv ⟨YL, runL⟩ ⟨YR, runR⟩ => ⟨YL, YR, runL, runR, ?_⟩⟩
  rw [insert_at_static _ _ _ ts₀.2] at runL
  rw [insert_at_static _ _ _ tg₀.2] at runR
  obtain ⟨-, onlyL, srunL, bL, eL, tbL, sbL⟩ := g_insert_tuple pl tl sDL ts i (by omega) runL
  obtain ⟨-, -, srunR, bR, eR, tbR, sbR⟩ := g_insert_tuple pl tr sDR tg i (by omega) runR
  have eqL : resL = .map YL := Except.ok.inj ((rresL m (by omega)).symm.trans srunL)
  have eqR : resR = .map YR := Except.ok.inj ((rresR m (by omega)).symm.trans srunR)
  have tYL : TDA Nd L N (n + 1 + 1) (.map YL) := by
    rw [eL]
    refine tda_map (descrC_put (tda_succ_fields pk.gc.shape tl) tbL) ?_
    rw [← eL, ← eqL]; exact hx _ (by simp)
  have tYR : TDA Nd L N (n + 1 + 1) (.map YR) := by
    rw [eR]
    refine tda_map (descrC_put (tda_succ_fields pk.gc.shape tr) tbR) ?_
    rw [← eR, ← eqR]; exact hx _ (by simp)
  -- The inputs are included in each other.
  rw [g_sub2 pk tl tr (by omega), Except.ok.injEq] at hsub
  have subT := bp_true.mp (boolAtom_inj (q := Bool.true) hsub)
  rw [g_sub2 pk (tda_mono (Nat.le_succ _) ts) (tda_mono (Nat.le_succ _) tg) (by omega), Except.ok.injEq] at hsubv
  have subV := bp_true.mp (boolAtom_inj (q := Bool.true) hsubv)
  have sub : GSub Nd L N (n + 1 + 1) (.map YL) (.map YR) := fun w hw => by
    rw [eL, gden_put pk tbL] at hw
    rw [eR, gden_put pk tbR]
    rcases hw with ⟨hX, ne⟩ | ⟨u, rfl, hu⟩
    · obtain ⟨u, rfl⟩ := onlyL _ hX
      exact absurd (by rw [gptW_tup]) ne
    · refine Or.inr ⟨u, rfl, (sbR u).mpr ?_⟩
      obtain ⟨w₁, y, w₂, e, len, hy, hv⟩ := (sbL u).mp hu
      exact ⟨w₁, y, w₂, e, len, subV y hy, subT _ hv⟩
  rw [g_sub2 pk tYL tYR (by omega), bp_true.mpr sub]
  rfl

end Elixir.STTDescrProofsTest.Nest
