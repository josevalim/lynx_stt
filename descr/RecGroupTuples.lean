module

public import Erlang.program
public import RecGroupMaps

@[expose] public section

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
