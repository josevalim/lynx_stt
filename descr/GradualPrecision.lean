module

public import Erlang.program
public import MapUpdateKr

@[expose] public section

-- The gradual guarantee: operations on less precise types give less precise results.
namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The gradual guarantee: operations on less precise types give less precise results. -/

section
variable {t : Term} {n : Nat}

/-- `precise?/2` holds when the lower bound of the second is in the first's, and the upper bound of the first in the
second's. -/
theorem precise_true {m : Nat} (hm : (level t n).K + 23 ≤ m) {a b : Term} (ga : GC (level t n) a)
    (gb : GC (level t n) b) (lo : SubN t n (lower b) (lower a)) (up : SubN t n (upper a) (upper b)) :
    «precise?/2» (D m) a b = .ok (.atom "true") := by
  unfold «precise?/2»
  simp only [lower_bound_run ga.shape, lower_bound_run gb.shape, upper_bound_run ga.ub, upper_bound_run gb.ub,
    Lynx.Except.ok_bind, next_sub gb.low_tc ga.low_tc hm, next_sub ga.up_tc gb.up_tc hm, bp_true.mpr lo,
    bp_true.mpr up]
  rfl

/-- A result is at least as precise as another when its points include the other's, and its upper bound's points are
in the other's. -/
theorem precise_of {m : Nat} (hm : (level t n).K + 23 ≤ m) {c c₂ : Term} (gc : GC (level t n) c)
    (gc₂ : GC (level t n) c₂) (lo : ∀ v : PN t n, denD c₂ v → denD c v)
    (up : ∀ v : PN t n, denD (upper c) v → denD (upper c₂) v) : «precise?/2» (D m) c c₂ = .ok (.atom "true") :=
  precise_true hm gc gc₂ (fun v h => (denD_lower c v).mpr (lo v ((denD_lower c₂ v).mp h))) up

variable {m : Nat} (hm : (level t n).K + 23 ≤ m) {a b a₂ b₂ : Term} (ga : GD t n a) (gb : GD t n b)
  (ga₂ : GD t n a₂) (gb₂ : GD t n b₂) (pa : «precise?/2» (D m) a a₂ = .ok (.atom "true"))
  (pb : «precise?/2» (D m) b b₂ = .ok (.atom "true"))
include hm ga gb ga₂ gb₂ pa pb

omit gb gb₂ pb in

end

section
variable {t : Term} {d : Nat}



/-- `precise?/2` holds when the lower bound of the second is in the first's, and the upper bound of the first in the
second's, from their bounds. -/
theorem precise_of_bounds {n m : Nat} (hm : (level t n).K + 23 ≤ m) {a b la ua lb ub : Term}
    (lA : Elixir.Module.Types.Descr.«lower_bound/1» (D m) a = .ok la)
    (uA : Elixir.Module.Types.Descr.«upper_bound/1» (D m) a = .ok ua)
    (lB : Elixir.Module.Types.Descr.«lower_bound/1» (D m) b = .ok lb)
    (uB : Elixir.Module.Types.Descr.«upper_bound/1» (D m) b = .ok ub)
    (dla : DE (level t n).E la) (dua : DE (level t n).E ua) (dlb : DE (level t n).E lb) (dub : DE (level t n).E ub)
    (lo : SubN t n lb la) (up : SubN t n ua ub) : «precise?/2» (D m) a b = .ok (.atom "true") := by
  unfold «precise?/2»
  simp only [lA, uA, lB, uB, Lynx.Except.ok_bind, next_sub dlb dla hm, next_sub dua dub hm, bp_true.mpr lo,
    bp_true.mpr up]
  rfl

end






section
variable {t : Term} {n : Nat}

theorem sdel {Z : List (Term × Term)} (hZ : DE (level t n).E (.map Z)) {rk Ds : List String} {neg : Term}
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N, neg = .map N → rk = [])
    (hNa : ∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) {md : String} (hmd : Mode md) (st : Bool)
    {m : Nat} (hm : (level t n).K + 26 ≤ m) :
    ∃ res, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map Z)
        (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") (boolAtom st) =
        .ok res ∧
      (((res = .atom "badmap" ∨ res = .tuple #[.map [], .map [], .nil, .atom "false"]) ∧ ∀ w, ¬MT t n Z w) ∨
        (∃ w, MT t n Z w) ∧ ∃ (T : Term) (Y : List (Term × Term)) (er : List Term) (f : Bool), res = .tuple #[T, .map Y, Term.list er, boolAtom f] ∧ (level t n).E T ∧
          (∀ x, (level t n).den T x ↔ ∃ w, MT t n Z w ∧
            ∃ κ, SplitKey (rk.map Term.atom) neg (Ds.map Term.atom) κ ∧ w κ = some x) ∧
          DE (level t n).E (.map Y) ∧ (∀ q : PN t n, denD (.map Y) q → q.1.1 = "map") ∧
          (∃ Dm : List String, (∀ d, d ∈ Dm ↔ d ∈ Ds ∧ (md ≠ "reject" ∨ KindHeld (MT t n Z) d)) ∧
            ∀ w, MT t n Y w ↔ UpdSemD (level t n).den (MT t n Z) rk neg Dm md w) ∧
          (f = Bool.true ↔ FoundS (MT t n Z) rk neg Ds md st)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 6 := ⟨m - 6, by omega⟩
  have sZ := de_map hZ
  cases hb : mapLookup Z (.atom "map") with
  | none =>
    refine ⟨_, ?_, Or.inl ⟨Or.inr rfl, fun w h => by simp [MT, hb] at h⟩⟩
    unfold Elixir.Module.Types.Descr.«map_update_static/5»
    simp [getMapKeys_single, hb]
  | some b =>
    have fb : MField (level t n).E b := fieldC_map (sZ.fields "map" b hb)
    have mt : ∀ w, MT t n Z w ↔ denMF (level t n).E (level t n).den b w = Bool.true := fun w => by simp [MT, hb]
    have conv : (fun u => denMF (level t n).E (level t n).den b u = Bool.true) = MT t n Z :=
      funext fun u => propext (mt u).symm
    obtain ⟨r1, run1, h1⟩ := del_update_static (st := st) (level t n).lef (level t n).mz (n := k) (by omega) hmd ok nr hNa hb fb
    obtain ⟨r0, run0, h0⟩ := del_update_static (st := Bool.true) (level t n).lef (level t n).mz (n := k) (by omega) hmd ok nr hNa hb fb
    have run0' : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 6)) (.map Z)
        (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (.tuple #[.tuple #[.atom "constant", .tuple #[.map [], .atom "true"]], .atom md])
        (.atom "true") (.atom "true") = .ok r0 := run0
    rcases h1 with ⟨rfl, emp⟩ | ⟨T, Y, er, f, rfl, ⟨w₀, hw₀⟩, Dm, mDm, hY⟩
    · exact ⟨_, run1, Or.inl ⟨Or.inl rfl, fun w h => by rw [mt, emp w] at h; cases h⟩⟩
    -- The old values, from the static run.
    obtain ⟨R0, rR0, -, -⟩ := neg_keys_split (den := (level t n).den) (level t n).lef.optBase fb ok
    rcases val_old_static (level t n).lef.optBase (level t n).mz (level t n).lef.optBase (F := fun _ => (level t n).E) (fun h => h) (fun h => h)
        (fun h => h) (fun h => h) (fun S _ _ => ((level t n).lef.opt S).toU) (fun _ _ => rfl)
        (fun he he' c d => (level t n).lef.resp he he' c d)
        (M := sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 + Ds.length + rk.length + R0.length)
        (level t n).lef.msemZS (level t n).lef.jopsU (level t n).lef.jsemZ (n := k) (by omega) md hmd ok nr hb fb
        (fun R hR => by obtain rfl := list_inj (Except.ok.inj ((hR 0).symm.trans (rR0 0))); exact Nat.le_refl _) r0 run0' with rfl | ⟨T0, Y0, er0, f0, rfl, -, hT0, sT0⟩
    · rcases h0 with ⟨-, emp0⟩ | ⟨_, _, _, _, e, -⟩
      · rw [emp0 w₀] at hw₀; cases hw₀
      · cases e
    have eT : T = T0 := by
      rcases static_rel (k + 5) _ _ _ _ _ _ run1 run0 with e | ⟨v, bd, e₁, f₁, e₂, f₂, h₁, h₂⟩
      · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e ⊢; exact e.1
      · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at h₁ h₂; rw [h₁.1, h₂.1]
    subst eT
    -- The found flag.
    rcases static_found (level t n).lef (level t n).mz (n := k) (by omega) (.tuple #[.map [], .atom "true"]) hmd st
        (fun lines hl bd a => hk_del (level t n).lef.optBase (level t n).mz (level t n).lef.optBase (F := fun _ => (level t n).E) (fun h => h) (fun h => h)
        (fun h => h) (fun h => h) (fun S _ _ => ((level t n).lef.opt S).toU) (fun _ _ => rfl)
        (fun he he' c d => (level t n).lef.resp he he' c d)
          (M := 2 * fcost lines) (n := k + 2) (by omega) hmd lines hl (Nat.le_refl _) bd a) ok nr hb fb _ run1 with
      e | ⟨T', Y', er', f', e, -, hf⟩
    · cases e
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
    obtain ⟨-, rfl, rfl, rfl⟩ := e
    rw [conv] at hY mDm hf
    rcases hY with ⟨rfl, emp⟩ | ⟨r, rfl, fr, sr⟩
    · refine ⟨_, run1, Or.inr ⟨⟨w₀, (mt w₀).mpr hw₀⟩, T, [], er', f', rfl, hT0, fun x => by rw [sT0]; simp only [mt],
        Or.inr ⟨_, rfl, descrC_nil⟩, fun q hq => ?_, ⟨Dm, mDm, fun w => ?_⟩, hf⟩⟩
      · rw [denD_map] at hq
        simp [mapLookup, dn_none] at hq
      · simp only [MT, mapLookup, List.find?_nil, Option.map_none, reduceCtorEq, false_and, exists_false, false_iff, equalExact_eq_decide]
        exact emp w
    · refine ⟨_, run1, Or.inr ⟨⟨w₀, (mt w₀).mpr hw₀⟩, T, _, er', f', rfl, hT0, fun x => by rw [sT0]; simp only [mt],
        Or.inr ⟨_, rfl, descrC_map fr⟩, fun q hq => ?_, ⟨Dm, mDm, fun w => ?_⟩, hf⟩⟩
      · rw [denD_map] at hq
        by_cases e : q.1.1 = "map"
        · exact e
        · simp [mapLookup, e, dn_none] at hq
      · rw [← sr]; simp [MT, mapLookup]

end
section
variable {t : Term} {d : Nat}

/-- `opt_union/2` of an element and a type with only a dynamic part: the element, with the dynamic part in the upper
bound. -/
theorem el_dyn_union {c₁ : Term} (hc₁ : DE (level t d).E c₁) {e : Term} (he : (level t (d + 1)).E e) {m : Nat}
    (hm : (level t d).K + 14 ≤ m) :
    ∃ R, Elixir.Module.Types.Descr.«opt_union/2» (D m) e (.map [(.atom "dynamic", c₁)]) = .ok R ∧
      GC (level t d) R ∧ (∀ v : PN t d, denD R v ↔ (level t (d + 1)).den e v) ∧
      ∀ v : PN t d, denD (upper R) v ↔ (level t (d + 1)).den e v ∨ denD c₁ v := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have gA : GC (level t d) (.map [(.atom "dynamic", c₁)]) := by
    refine Or.inr ⟨_, c₁, rfl, by simp [mapLookup], hc₁, ?_, fun v hv => ?_⟩
    · rw [show rmDyn [(Term.atom "dynamic", c₁)] = [] by simp [rmDyn]]; exact descrC_nil
    · rw [← denD_rmDyn, show rmDyn [(Term.atom "dynamic", c₁)] = [] by simp [rmDyn]] at hv
      simp [denD_map, mapLookup, dn_none] at hv
  have noA : ∀ v : PN t d, ¬denD (.map [(.atom "dynamic", c₁)]) v := fun v hv => by
    rw [← denD_rmDyn, show rmDyn [(Term.atom "dynamic", c₁)] = [] by simp [rmDyn]] at hv
    simp [denD_map, mapLookup, dn_none] at hv
  have upA : upper (.map [(.atom "dynamic", c₁)]) = c₁ := by simp [upper, mapLookup]
  obtain ⟨c, hc, sem, h⟩ := el_canon he
  rcases h with ⟨de, rfl⟩ | ⟨hn, rfl⟩
  · obtain ⟨R, gR, run, s₁, s₂⟩ := gc_opt_union (GC.tc de) gA [] (m := k + 2) hm
    refine ⟨R, run, gR, fun v => ?_, fun v => ?_⟩
    · rw [s₁, sem]; exact ⟨fun h => h.resolve_right (noA v), Or.inl⟩
    · rw [s₂, upA, sem, upper_tc de]
  · obtain ⟨r₁, r₂, r₃, rfl⟩ := node_tuple hn
    have ex := (level t d).unf_run hn (k + 1)
    obtain ⟨Y, eY, sY⟩ := (level t d).unf_shape hn
    rw [eY] at ex sem hc
    have hY : GC (level t d) (.map Y) := GC.tc hc
    obtain ⟨R, gR, run, lo, up, -⟩ := merge_aligned (opt_union_op (n := k + 1) (by omega) [])
      (opt_union_dyn_op (n := k) (by omega) []) (fun x y => opt_union_dyn _ x y _) hY gA
    refine ⟨R, ?_, gR, fun v => ?_, fun v => ?_⟩
    · rw [← run]
      unfold Elixir.Module.Types.Descr.«opt_union/2» Elixir.Module.Types.Descr.«opt_union/3»
      have hA : mapLookup [(Term.atom "dynamic", c₁)] (.atom "dynamic") = some c₁ := by simp [mapLookup]
      have gN : getMapKeys [Term.atom "dynamic"] (.tuple #[r₁, r₂, r₃]) = [] := by simp [getMapKeys]
      have cm : Term.compare (Term.fuel (.tuple #[r₁, r₂, r₃]) (.map [])) (.tuple #[r₁, r₂, r₃])
          (.map []) ≠ .eq := by
        rw [Term.compare_step]; simp [Compare.compareStep]
      simp [getMapKeys_single, Erlang.erlang.«==/2», sY, hA, ex, unfold_map, Erlang.maps.«put/3», alignT, cm,
        mapPut_of_lookup_none sY]
    · rw [lo, sem]; exact ⟨fun h => h.resolve_right (noA v), Or.inl⟩
    · rw [up, upA, sem, upper_tc hc]

end

section
variable {t : Term} {d : Nat}

/-- The maps of deleting a key from the maps of a type. -/
def DelS (t : Term) (n : Nat) (M : MW (level t n).V → Prop) (rk : List String) (neg : Term) (Ds : List String)
    (md : String) (w : MW (level t n).V) : Prop :=
  ∃ Dm : List String, (∀ d, d ∈ Dm ↔ d ∈ Ds ∧ (md ≠ "reject" ∨ KindHeld M d)) ∧
    UpdSemD (level t n).den M rk neg Dm md w

/-- The values the maps of a type hold at the keys of a split. -/
def OldS {V : Type} (M : MW V → Prop) (rk : List String) (neg : Term) (Ds : List String) (x : V) : Prop :=
  ∃ w, M w ∧ ∃ κ, SplitKey (rk.map Term.atom) neg (Ds.map Term.atom) κ ∧ w κ = some x

theorem mt_dynL' {a : Term} (ha : TC (level t d) a) (u : MW (level t d).V) :
    MT t d (dynL a) u ↔ denD a (mpt (t := t) (n := d) u) := by
  rcases ha with rfl | ⟨Y, rfl, -⟩
  · exact ⟨fun _ => denD_term _, fun _ => mt_top u⟩
  · exact (denD_mpt u).symm

/-- Deleting a key from a gradual map type of the next level, asking for the old values: it gives a type exactly when the
static part holds only maps and the dynamic part some map, and the update of the dynamic part finds a key; then the
deletions from the static maps, with those from the dynamic maps in the upper bound, and the same for the old values. -/
theorem gdel {X : List (Term × Term)} (gX : GC (level t (d + 1)) (.map X)) {Dy : Term}
    (hD : mapLookup X (.atom "dynamic") = some Dy) {rk Ds : List String} {neg : Term}
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N, neg = .map N → rk = [])
    (hNa : ∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) {md : String} (hmd : Mode md) {m : Nat}
    (hm : (level t (d + 1)).K + 30 ≤ m) :
    ∃ r, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
        (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") = .ok r ∧
      ((∃ T R er, r = .tuple #[T, R, er]) ↔ (∀ q : PN t (d + 1), denD (.map (rmDyn X)) q → q.1.1 = "map") ∧
        (∃ w, MT t (d + 1) (dynL Dy) w) ∧ FoundS (MT t (d + 1) (dynL Dy)) rk neg Ds md Bool.false) ∧
      ∀ T R er, r = .tuple #[T, R, er] → GC (level t (d + 1)) R ∧
        (∀ q : PN t (d + 1), denD (upper R) q → q.1.1 = "map") ∧
        (∀ w, denD R (mpt (t := t) (n := d + 1) w) ↔ (∃ u, MT t (d + 1) (rmDyn X) u) ∧
          DelS t (d + 1) (MT t (d + 1) (rmDyn X)) rk neg Ds md w) ∧
        (∀ w, denD (upper R) (mpt (t := t) (n := d + 1) w) ↔ ((∃ u, MT t (d + 1) (rmDyn X) u) ∧
          DelS t (d + 1) (MT t (d + 1) (rmDyn X)) rk neg Ds md w) ∨
          DelS t (d + 1) (MT t (d + 1) (dynL Dy)) rk neg Ds md w) ∧
        ∃ lt ut, Elixir.Module.Types.Descr.«lower_bound/1» (D m) T = .ok lt ∧
          Elixir.Module.Types.Descr.«upper_bound/1» (D m) T = .ok ut ∧ DE (level t d).E lt ∧ DE (level t d).E ut ∧
          (∀ x : PN t d, denD lt x ↔ OldS (MT t (d + 1) (rmDyn X)) rk neg Ds x) ∧
          ∀ x : PN t d, denD ut x ↔ OldS (MT t (d + 1) (rmDyn X)) rk neg Ds x ∨
            OldS (MT t (d + 1) (dynL Dy)) rk neg Ds x := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 8 := ⟨m - 8, by omega⟩
  have hK := level_K t d
  have hK' := level_K t (d + 1)
  rcases gX with tX | ⟨X', Dy', e, hD', tD, dS, incl⟩
  · rcases tX with h | ⟨X', e, sX'⟩
    · cases h
    · simp only [Term.map.injEq] at e; subst e; rw [sX'.static] at hD; cases hD
  simp only [Term.map.injEq] at e; subst e
  rw [hD] at hD'; cases hD'
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
  simp only [Erlang.maps.«take/2», hD, equalExact_eq_decide]
  have eS : (X.filter fun entry => !decide (compareExact ((Term.atom "dynamic").fuel entry.fst) (Term.atom "dynamic") entry.fst = .eq)) = rmDyn X := rfl
  rw [eS]
  simp only [Lynx.Except.ok_bind]
  have bad : ∀ r, Lynx.Dispatcher.pure (D (k + 8))
      (.function false "Elixir.Module.Types.Descr" "-map_update_unchecked/4-fun-1-" 1 #[]) #[r] =
        Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-1-/1» r := fun r => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-1-/1».pure]
  have dSt : DE (level t (d + 1)).E (.map (rmDyn X)) := Or.inr ⟨_, rfl, dS⟩
  obtain ⟨dR, sRm⟩ := rest_map dSt
  have mo : Elixir.Module.Types.Descr.«map_only?/1» (D (k + 8)) (.map (rmDyn X)) =
      .ok (boolAtom (bp (∀ q : PN t (d + 1), ¬denD (.map (rmM (rmDyn X))) q))) := by
    simp only [Elixir.Module.Types.Descr.«map_only?/1», Erlang.maps.«remove/2», Lynx.Except.ok_bind, equalExact_eq_decide]
    exact next_empty dR (by omega)
  have dDy : DE (level t (d + 1)).E (.map (dynL Dy)) := by
    rcases tD with rfl | ⟨Y, rfl, sY⟩
    · exact mapTop_de
    · exact Or.inr ⟨Y, rfl, sY⟩
  have stD : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 8)) Dy
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") st =
      Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 8)) (.map (dynL Dy))
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") st := by
    intro st
    rcases tD with rfl | ⟨Y, rfl, -⟩
    · conv => lhs; rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def]
      simp [Lynx.Term.getMapKeys, dynL, topM]
    · rfl
  have keyD : Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "map") =
      .ok (boolAtom (mapLookup (dynL Dy) (.atom "map")).isSome) := by
    rcases tD with rfl | ⟨Y, rfl, -⟩
    · simp [Elixir.Module.Types.Descr.«descr_key?/2», dynL, topM, mapLookup, boolAtom, pure, Except.pure]
    · cases h : mapLookup Y (.atom "map") <;>
        simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, dynL, h, boolAtom]
  rw [stD]
  have onlyIff : (∀ q : PN t (d + 1), ¬denD (.map (rmM (rmDyn X))) q) ↔
      ∀ q : PN t (d + 1), denD (.map (rmDyn X)) q → q.1.1 = "map" :=
    ⟨fun h q hq => Classical.byContradiction fun nq => h q ((sRm q).mpr ⟨hq, nq⟩),
      fun h q hq => ((sRm q).mp hq).2 (h q ((sRm q).mp hq).1)⟩
  rcases Classical.em (¬∀ q : PN t (d + 1), ¬denD (.map (rmM (rmDyn X))) q) with hmo | hmo
  · rw [bp_false.mpr hmo] at mo
    refine ⟨.atom "badmap", ?_, ⟨fun ⟨_, _, _, h⟩ => (by cases h), fun ⟨h, _⟩ => absurd (onlyIff.mpr h) hmo⟩,
      fun _ _ _ h => by cases h⟩
    cases hk : (mapLookup (dynL Dy) (.atom "map")).isSome <;>
      simp [keyD, hk, mo, Lynx.Except.andAlso, boolAtom, bad, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-1-/1»]
  rw [bp_true.mpr (Classical.not_not.mp hmo)] at mo
  have onlyS := onlyIff.mp (Classical.not_not.mp hmo)
  rcases Classical.em ((mapLookup (dynL Dy) (.atom "map")).isSome = Bool.false) with hbm | hbm
  · refine ⟨.atom "badmap", ?_, ⟨fun ⟨_, _, _, h⟩ => (by cases h), fun ⟨_, ⟨w, b, hb, _⟩, _⟩ => (by simp [hb] at hbm)⟩,
      fun _ _ _ h => by cases h⟩
    simp [keyD, hbm, Lynx.Except.andAlso, boolAtom, bad, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-1-/1»]
  have kt : Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "map") = .ok (.atom "true") := by
    simp only [Bool.not_eq_false] at hbm
    simp [keyD, hbm, boolAtom]
  -- The static part, as the gradual update sees it.
  obtain ⟨rS, rrS, hS⟩ := sdel (t := t) (n := d + 1) dSt ok nr hNa hmd Bool.true (m := k + 8) (by omega)
  simp only [boolAtom, ↓reduceIte] at rrS
  obtain ⟨sv, Sd, se, eS', hsv, ssv, dSd, oSd, sSd⟩ : ∃ (sv : Term) (Sd : List (Term × Term)) (se : List Term),
      ((rS = .atom "badmap" ∧ sv = .map [] ∧ Sd = [] ∧ se = []) ∨
        ∃ fs, rS = .tuple #[sv, .map Sd, Term.list se, fs]) ∧
      (level t (d + 1)).E sv ∧ (∀ x, (level t (d + 1)).den sv x ↔ OldS (MT t (d + 1) (rmDyn X)) rk neg Ds x) ∧
      DE (level t (d + 1)).E (.map Sd) ∧ (∀ q : PN t (d + 1), denD (.map Sd) q → q.1.1 = "map") ∧
      ∀ w, denD (.map Sd) (mpt (t := t) (n := d + 1) w) ↔ (∃ u, MT t (d + 1) (rmDyn X) u) ∧
        DelS t (d + 1) (MT t (d + 1) (rmDyn X)) rk neg Ds md w := by
    have ef := (level t (d + 1)).lef
    have emp : ∀ (hno : ∀ w, ¬MT t (d + 1) (rmDyn X) w), (level t (d + 1)).E (.map []) ∧
        (∀ x, (level t (d + 1)).den (.map []) x ↔ OldS (MT t (d + 1) (rmDyn X)) rk neg Ds x) ∧
        DE (level t (d + 1)).E (.map []) ∧ (∀ q : PN t (d + 1), denD (.map []) q → q.1.1 = "map") ∧
        ∀ w, denD (.map []) (mpt (t := t) (n := d + 1) w) ↔ (∃ u, MT t (d + 1) (rmDyn X) u) ∧
          DelS t (d + 1) (MT t (d + 1) (rmDyn X)) rk neg Ds md w := fun hno =>
      ⟨ef.none, fun x => ⟨fun h => absurd h (ef.den_none x), fun ⟨w, hw, _⟩ => absurd hw (hno w)⟩,
        Or.inr ⟨_, rfl, descrC_nil⟩, fun q h => by simp [denD_map, mapLookup, dn_none] at h,
        fun w => ⟨fun h => by simp [denD_map, mapLookup, dn_none] at h, fun ⟨⟨u, hu⟩, _⟩ => absurd hu (hno u)⟩⟩
    rcases hS with ⟨hrS | hrS, hno⟩ | ⟨exS, TS, YS, erS, fS, rfl, hTS, sTS, dYS, oYS, ⟨DmS, mDmS, sYS⟩, -⟩
    · exact ⟨.map [], [], [], Or.inl ⟨hrS, rfl, rfl, rfl⟩, emp hno⟩
    · exact ⟨.map [], [], [], Or.inr ⟨_, by rw [hrS]⟩, emp hno⟩
    · refine ⟨TS, YS, erS, Or.inr ⟨_, rfl⟩, hTS, fun x => (sTS x).trans Iff.rfl, dYS, oYS, fun w => ?_⟩
      rw [denD_mpt, sYS]
      exact ⟨fun h => ⟨exS, DmS, mDmS, h⟩, fun ⟨_, Dm, mDm, h⟩ =>
        del_mono (level t (d + 1)).lef.den_none (fun u h => h) hmd ok ok nr (fun κ h => h) mDm mDmS h⟩
  -- The static block of the gradual branch.
  -- The dynamic part.
  obtain ⟨rd, rrd, hd⟩ := sdel (t := t) (n := d + 1) dDy ok nr hNa hmd Bool.false (m := k + 8) (by omega)
  simp only [boolAtom, Bool.false_eq_true, ↓reduceIte] at rrd
  simp only [kt, mo, boolAtom, ↓reduceIte, Lynx.Except.andAlso, rrd, Lynx.Except.ok_bind]
  rcases hd with ⟨hrd | hrd, noD⟩ | ⟨exD, Td, Yd, erd, fd, rfl, hTd, sTd, dYd, oYd, ⟨Dmd, mDmd, sYd⟩, hfd⟩
  · subst hrd
    exact ⟨.atom "badmap", by simp [bad, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-1-/1»],
      ⟨fun ⟨_, _, _, h⟩ => (by cases h), fun ⟨_, ⟨w, hw⟩, _⟩ => absurd hw (noD w)⟩, fun _ _ _ h => by cases h⟩
  · subst hrd
    refine ⟨.tuple #[.atom "error", Term.list se], ?_,
      ⟨fun ⟨_, _, _, h⟩ => (by cases h), fun ⟨_, ⟨w, hw⟩, _⟩ => absurd hw (noD w)⟩, fun _ _ _ h => by cases h⟩
    rcases eS' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨fs, rfl⟩ <;>
      simp [rrS, Lynx.Term.isMember, app_nil_r, app_nil0, Term.list]
  have dmS : ∀ {M : MW (level t (d + 1)).V → Prop} {Dm : List String},
      (∀ d', d' ∈ Dm ↔ d' ∈ Ds ∧ (md ≠ "reject" ∨ KindHeld M d')) →
      ∀ w, DelS t (d + 1) M rk neg Ds md w ↔ UpdSemD (level t (d + 1)).den M rk neg Dm md w := fun mDm w =>
    ⟨fun ⟨Dm', mDm', h⟩ => del_mono (level t (d + 1)).lef.den_none (fun u h => h) hmd ok ok nr (fun κ h => h) mDm' mDm h,
      fun h => ⟨_, mDm, h⟩⟩
  cases fd
  · have nf : ¬FoundS (MT t (d + 1) (dynL Dy)) rk neg Ds md Bool.false := fun h => by
      have := hfd.mpr h; cases this
    refine ⟨.tuple #[.atom "error", Term.list (se ++ erd)], ?_,
      ⟨fun ⟨_, _, _, h⟩ => (by cases h), fun ⟨_, _, h⟩ => absurd h nf⟩, fun _ _ _ h => by cases h⟩
    rcases eS' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨fs, rfl⟩ <;>
      simp [rrS, Lynx.Term.isMember, append_list, app_nil_l, boolAtom]
  have fd' : FoundS (MT t (d + 1) (dynL Dy)) rk neg Ds md Bool.false := hfd.mp rfl
  -- The union of the static deletions and the dynamic ones.
  have fin : ∃ c, Elixir.Module.Types.Descr.«opt_union/2» (D (k + 8)) (.map Sd) (.map [(.atom "dynamic", .map Yd)]) =
        .ok c ∧ GC (level t (d + 1)) c ∧ (∀ q : PN t (d + 1), denD (upper c) q → q.1.1 = "map") ∧
      (∀ q : PN t (d + 1), denD c q ↔ denD (.map Sd) q) ∧
      ∀ q : PN t (d + 1), denD (upper c) q ↔ denD (.map Sd) q ∨ denD (.map Yd) q := by
    have noP : ∀ q : PN t (d + 1), ¬denD (.map [(.atom "dynamic", .map Yd)]) q := fun q h => by
      have := (denD_rmDyn [(.atom "dynamic", .map Yd)] q).mpr h
      rw [rmDyn_cons_dyn] at this
      simp [rmDyn, denD_map, mapLookup, dn_none] at this
    have gY : GC (level t (d + 1)) (.map [(.atom "dynamic", .map Yd)]) :=
      Or.inr ⟨_, .map Yd, rfl, by simp [mapLookup], dYd, by rw [rmDyn_cons_dyn]; exact descrC_nil,
        fun q h => absurd h (noP q)⟩
    obtain ⟨c, gc, rc, sc₁, sc₂⟩ := gc_opt_union (GC.tc dSd) gY [] (m := k + 8) (by omega)
    have uS : upper (.map Sd) = .map Sd := upper_tc dSd
    have uY : upper (.map [(.atom "dynamic", .map Yd)]) = .map Yd := upper_dyn (by simp [mapLookup])
    refine ⟨c, by simpa [Elixir.Module.Types.Descr.«opt_union/2»] using rc, gc, fun q h => ?_, fun q => ?_,
      fun q => ?_⟩
    · rw [sc₂, uS, uY] at h
      rcases h with h | h
      · exact oSd q h
      · exact oYd q h
    · rw [sc₁]; simp [noP q]
    · rw [sc₂, uS, uY]
  obtain ⟨c, rc, gc, oc, sc₁, sc₂⟩ := fin
  -- The union of the static old values and the dynamic ones.
  obtain ⟨c₁, hc₁, sc₁', cases₁⟩ := el_canon hTd
  obtain ⟨RT, rRT, gRT, lRT, uRT⟩ := el_dyn_union hc₁ hsv (m := k + 8) (by omega)
  refine ⟨.tuple #[RT, c, Term.list (se ++ erd)], ?_, ⟨fun _ => ⟨onlyS, exD, fd'⟩, fun _ => ⟨_, _, _, rfl⟩⟩,
    fun T R er e => ?_⟩
  · have sYd : mapLookup Yd (.atom "dynamic") = none := (de_map dYd).static
    have fY : (Yd.find? fun entry => decide (compareExact ((Term.atom "dynamic").fuel entry.fst) (Term.atom "dynamic")
        entry.fst = Ordering.eq)) = none := by
      simpa [mapLookup] using sYd
    rcases cases₁ with ⟨de, rfl⟩ | ⟨hn, rfl⟩
    · rcases de with rfl | ⟨Z, rfl, sZ⟩
      · rcases eS' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨fs, rfl⟩ <;>
          simp [rrS, boolAtom, Lynx.Term.isMember, getMapKeys, fY, rRT, rc, append_list, app_nil_l]
      · rcases eS' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨fs, rfl⟩ <;>
          simp [rrS, boolAtom, Lynx.Term.isMember, getMapKeys_single, sZ.static, sYd, rRT, rc, append_list, app_nil_l]
    · obtain ⟨q₁, q₂, q₃, rfl⟩ := node_tuple hn
      have ex := (level t d).unf_run hn (k + 7)
      obtain ⟨Y, eY, sY⟩ := (level t d).unf_shape hn
      rw [eY] at ex rRT
      have dY : Elixir.Module.Types.Descr.«dynamic/1» (D (k + 8)) (.map Y) =
          .ok (.map [(.atom "dynamic", .map Y)]) := by
        unfold Elixir.Module.Types.Descr.«dynamic/1»; simp [getMapKeys_single, sY]
      have gt : getMapKeys [Term.atom "dynamic"] (.tuple #[q₁, q₂, q₃]) = [] := by simp [getMapKeys]
      rcases eS' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨fs, rfl⟩ <;>
        simp [rrS, boolAtom, Lynx.Term.isMember, gt, ex, unfold_map, dY, getMapKeys_single, sYd, rRT, rc, append_list,
          app_nil_l]
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  refine ⟨gc, oc, fun w => (sc₁ _).trans (sSd w), fun w => ?_, lower RT, upper RT, lower_bound_run gRT.shape,
    upper_bound_run gRT.ub, gRT.low_tc, gRT.up_tc, fun x => (denD_lower RT x).trans ((lRT x).trans (ssv x)),
    fun x => (uRT x).trans (or_congr (ssv x) ((sc₁' x).symm.trans (sTd x)))⟩
  rw [sc₂, sSd, denD_mpt, sYd, dmS mDmd]

end

section
variable {t : Term} {d : Nat}

/-- `map_update/5` deleting a static key type from a gradual map type of the next level, asking for the old values: it
gives a type exactly when the lower bound holds only maps and the upper bound some, and the update of the upper bound
finds a key (as a static update when the type is static); then the deletions from the maps of the lower bound, with
those of the upper bound in its upper bound, and the same for the old values. -/
theorem gdel_sem {X : List (Term × Term)} (gX : GC (level t (d + 1)) (.map X)) {key : Term} {rk Ds : List String}
    {neg : Term} {m : Nat}
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key =
      .ok (splitT (rk.map Term.atom) neg (Ds.map Term.atom)))
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N, neg = .map N → rk = [])
    (hNa : ∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) {md : String} (hmd : Mode md)
    (hm : (level t (d + 1)).K + 30 ≤ m) :
    ∃ r, Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key (.atom "delete") (.atom md) (.atom "true") =
        .ok r ∧
      ((∃ T R er, r = .tuple #[T, R, er]) ↔ (∀ q : PN t (d + 1), denD (lower (.map X)) q → q.1.1 = "map") ∧
        (∃ w, MT t (d + 1) (dynL (upper (.map X))) w) ∧
        FoundS (MT t (d + 1) (dynL (upper (.map X)))) rk neg Ds md (mapLookup X (.atom "dynamic")).isNone) ∧
      ∀ T R er, r = .tuple #[T, R, er] → GC (level t (d + 1)) R ∧
        (∀ q : PN t (d + 1), denD (upper R) q → q.1.1 = "map") ∧
        (∀ w, denD R (mpt (t := t) (n := d + 1) w) ↔ (∃ u, MT t (d + 1) (rmDyn X) u) ∧
          DelS t (d + 1) (MT t (d + 1) (rmDyn X)) rk neg Ds md w) ∧
        (∀ w, denD (upper R) (mpt (t := t) (n := d + 1) w) ↔ ((∃ u, MT t (d + 1) (rmDyn X) u) ∧
          DelS t (d + 1) (MT t (d + 1) (rmDyn X)) rk neg Ds md w) ∨
          DelS t (d + 1) (MT t (d + 1) (dynL (upper (.map X)))) rk neg Ds md w) ∧
        ∃ lt ut, Elixir.Module.Types.Descr.«lower_bound/1» (D m) T = .ok lt ∧
          Elixir.Module.Types.Descr.«upper_bound/1» (D m) T = .ok ut ∧ DE (level t d).E lt ∧ DE (level t d).E ut ∧
          (∀ x : PN t d, denD lt x ↔ OldS (MT t (d + 1) (rmDyn X)) rk neg Ds x) ∧
          ∀ x : PN t d, denD ut x ↔ OldS (MT t (d + 1) (rmDyn X)) rk neg Ds x ∨
            OldS (MT t (d + 1) (dynL (upper (.map X)))) rk neg Ds x := by
  rw [upd5_del (.map X) hk hmd]
  cases hD : mapLookup X (.atom "dynamic") with
  | some Dy =>
    have lX : lower (.map X) = .map (rmDyn X) := by simp [lower]
    rw [lX, upper_dyn hD]
    simpa using gdel gX hD ok nr hNa hmd hm
  | none =>
    have hX := GC.static gX hD
    have sX := de_map hX
    have eX : rmDyn X = X := rmDyn_static hD
    have lX : lower (.map X) = .map X := by simp [lower, eX]
    have uX : upper (.map X) = .map X := by simp [upper, hD]
    rw [lX, uX, eX]
    simp only [dynL, Option.isNone_none]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 8 := ⟨m - 8, by omega⟩
    rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
    simp only [Erlang.maps.«take/2», sX.static, Lynx.Except.ok_bind]
    have bad : ∀ r, Lynx.Dispatcher.pure (D (k + 8))
        (.function false "Elixir.Module.Types.Descr" "-map_update_unchecked/4-fun-0-" 1 #[]) #[r] =
          Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1» r := fun r => by
      rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-0-/1».pure]
    have dmS : ∀ {M : MW (level t (d + 1)).V → Prop} {Dm : List String},
        (∀ d', d' ∈ Dm ↔ d' ∈ Ds ∧ (md ≠ "reject" ∨ KindHeld M d')) →
        ∀ w, DelS t (d + 1) M rk neg Ds md w ↔ UpdSemD (level t (d + 1)).den M rk neg Dm md w := fun mDm w =>
      ⟨fun ⟨Dm', mDm', h⟩ => del_mono (level t (d + 1)).lef.den_none (fun u h => h) hmd ok ok nr (fun κ h => h) mDm' mDm h,
        fun h => ⟨_, mDm, h⟩⟩
    cases hb : mapLookup X (.atom "map") with
    | none =>
      refine ⟨.atom "badmap", ?_, ⟨fun ⟨_, _, _, h⟩ => (by cases h), fun ⟨_, ⟨w, b, e, _⟩, _⟩ => by rw [hb] at e; cases e⟩,
        fun _ _ _ h => by cases h⟩
      simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Lynx.Except.andAlso,
        bad, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»]
    | some b =>
      obtain ⟨dR, sR⟩ := rest_map hX
      have key : Elixir.Module.Types.Descr.«descr_key?/2» (.map X) (.atom "map") = .ok (.atom "true") := by
        simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Term.true]
      have mo : Elixir.Module.Types.Descr.«map_only?/1» (D (k + 8)) (.map X) =
          .ok (boolAtom (bp (∀ v : PN t (d + 1), ¬denD (.map (rmM X)) v))) := by
        simp only [Elixir.Module.Types.Descr.«map_only?/1», Erlang.maps.«remove/2», Lynx.Except.ok_bind, equalExact_eq_decide]
        exact next_empty dR (by omega)
      have onlyIff : (∀ q : PN t (d + 1), ¬denD (.map (rmM X)) q) ↔
          ∀ q : PN t (d + 1), denD (.map X) q → q.1.1 = "map" :=
        ⟨fun h q hq => Classical.byContradiction fun nq => h q ((sR q).mpr ⟨hq, nq⟩),
          fun h q hq => ((sR q).mp hq).2 (h q ((sR q).mp hq).1)⟩
      by_cases restE : ∀ v : PN t (d + 1), ¬denD (.map (rmM X)) v
      rotate_left
      · rw [bp_false.mpr restE] at mo
        refine ⟨.atom "badmap", ?_, ⟨fun ⟨_, _, _, h⟩ => (by cases h), fun ⟨h, _⟩ => absurd (onlyIff.mpr h) restE⟩,
          fun _ _ _ h => by cases h⟩
        simp [key, mo, Lynx.Except.andAlso, bad, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1», boolAtom]
      rw [bp_true.mpr restE] at mo
      obtain ⟨rS, rrS, hS⟩ := sdel (t := t) (n := d + 1) hX ok nr hNa hmd Bool.true (m := k + 8) (by omega)
      simp only [boolAtom, ↓reduceIte] at rrS
      rcases hS with ⟨hrS | hrS, noS⟩ | ⟨exS, T, Y, er, f, rfl, hT, sT, dY, oY, ⟨Dm, mDm, sY⟩, hf⟩
      · subst hrS
        refine ⟨.atom "badmap", ?_, ⟨fun ⟨_, _, _, h⟩ => (by cases h), fun ⟨_, ⟨w, hw⟩, _⟩ => absurd hw (noS w)⟩,
          fun _ _ _ h => by cases h⟩
        simp [key, mo, rrS, Lynx.Except.andAlso, bad, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»]
      · subst hrS
        refine ⟨.tuple #[.atom "error", .nil], ?_,
          ⟨fun ⟨_, _, _, h⟩ => (by cases h), fun ⟨_, ⟨w, hw⟩, _⟩ => absurd hw (noS w)⟩, fun _ _ _ h => by cases h⟩
        simp [key, mo, rrS, Lynx.Except.andAlso, Lynx.Term.isMember]
      cases f
      · have nf : ¬FoundS (MT t (d + 1) X) rk neg Ds md Bool.true := fun h => by
          have := hf.mpr h; cases this
        refine ⟨.tuple #[.atom "error", Term.list er], ?_,
          ⟨fun ⟨_, _, _, h⟩ => (by cases h), fun ⟨_, _, h⟩ => absurd h nf⟩, fun _ _ _ h => by cases h⟩
        simp [key, mo, rrS, Lynx.Except.andAlso, Lynx.Term.isMember, boolAtom]
      refine ⟨.tuple #[T, .map Y, Term.list er], ?_,
        ⟨fun _ => ⟨(onlyIff.mp restE), exS, hf.mp rfl⟩, fun _ => ⟨_, _, _, rfl⟩⟩, fun T' R er' e => ?_⟩
      · simp [key, mo, rrS, Lynx.Except.andAlso, Lynx.Term.isMember, boolAtom]
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨c, hc, sc, ub, lb, -, -⟩ := el_ops hT (k + 7)
      have uY : upper (.map Y) = .map Y := upper_tc dY
      have sem : ∀ w, denD (.map Y) (mpt (t := t) (n := d + 1) w) ↔ (∃ u, MT t (d + 1) X u) ∧
          DelS t (d + 1) (MT t (d + 1) X) rk neg Ds md w := fun w => by
        rw [denD_mpt, sY, dmS mDm]; exact ⟨fun h => ⟨exS, h⟩, fun h => h.2⟩
      refine ⟨GC.tc dY, fun q h => oY q (by rwa [uY] at h), sem, fun w => ?_, c, c, lb, ub, hc, hc,
        fun x => (sc x).symm.trans (sT x), fun x => ((sc x).symm.trans (sT x)).trans (or_self_iff).symm⟩
      rw [uY, sem]
      exact ⟨Or.inl, fun h => h.elim id fun h => ⟨exS, h⟩⟩

end

section
variable {t : Term} {d : Nat}

theorem delS_mono {M₁ M₂ : MW (level t (d + 1)).V → Prop} (hM : ∀ u, M₁ u → M₂ u) {rk Ds : List String} {neg : Term}
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N, neg = .map N → rk = []) {md : String}
    (hmd : Mode md) {w : MW (level t (d + 1)).V} (h : DelS t (d + 1) M₁ rk neg Ds md w) :
    DelS t (d + 1) M₂ rk neg Ds md w := by
  classical
  obtain ⟨Dm₁, mDm₁, h⟩ := h
  have mDm₂ : ∀ d', d' ∈ Ds.filter (fun d' => decide (md ≠ "reject" ∨ KindHeld M₂ d')) ↔
      d' ∈ Ds ∧ (md ≠ "reject" ∨ KindHeld M₂ d') := fun d' => by simp
  exact ⟨_, mDm₂, del_mono (level t (d + 1)).lef.den_none hM hmd ok ok nr (fun κ h => h) mDm₁ mDm₂ h⟩

theorem oldS_mono {V : Type} {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {rk Ds : List String} {neg : Term}
    {x : V} (h : OldS M₁ rk neg Ds x) : OldS M₂ rk neg Ds x :=
  let ⟨w, hw, κ, hκ, e⟩ := h; ⟨w, hM w hw, κ, hκ, e⟩

theorem foundS_weak {V : Type} {M : MW V → Prop} {rk Ds : List String} {neg : Term} {md : String} {st : Bool}
    (h : FoundS M rk neg Ds md st) : FoundS M rk neg Ds md Bool.false := by
  rcases h with h | h | ⟨a, b, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨a, b, h.imp id fun ⟨a', ma, h1, _⟩ => ⟨a', ma, h1, fun e => by cases e⟩⟩)

theorem foundS_mono {V : Type} {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {rk Ds : List String} {neg : Term}
    {md : String} (h : FoundS M₁ rk neg Ds md Bool.false) : FoundS M₂ rk neg Ds md Bool.false := by
  rcases h with h | ⟨a, b, x, w, hw, h⟩ | ⟨a, b, h | ⟨a', ma, ⟨w, x, hw, e⟩, -⟩⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨a, b, x, w, hM w hw, h⟩)
  · obtain ⟨s, ms, w, hw, hk⟩ := h
    exact Or.inr (Or.inr ⟨a, b, Or.inl ⟨s, ms, w, hM w hw, hk⟩⟩)
  · exact Or.inr (Or.inr ⟨a, b, Or.inr ⟨a', ma, ⟨w, x, hM w hw, e⟩, fun e => by cases e⟩⟩)

theorem foundS_congr {V : Type} {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u ↔ M₂ u) {rk Ds : List String} {neg : Term}
    {md : String} {st : Bool} (h : FoundS M₁ rk neg Ds md st) : FoundS M₂ rk neg Ds md st := by
  have e : M₁ = M₂ := funext fun u => propext (hM u)
  exact e ▸ h

/-- Inclusions of map types follow from their maps. -/
theorem via_mpt {a b : Term} (ha : a = .atom "term" ∨ ∃ Y, a = .map Y) (hb : b = .atom "term" ∨ ∃ Y, b = .map Y)
    (only : ∀ q : PN t (d + 1), denD a q → q.1.1 = "map")
    (h : ∀ w, denD a (mpt (t := t) (n := d + 1) w) → denD b (mpt (t := t) (n := d + 1) w)) :
    ∀ v : PN t (d + 1), denD a v → denD b v := by
  intro v hv
  obtain ⟨w, hw⟩ := pt_map v (only v hv)
  rcases ha with rfl | ⟨Y, rfl⟩
  · have := only bitPt (denD_term _); simp [bitPt] at this
  have hb' := h w ((denD_mpt w).mpr ((hw Y).mp hv))
  rcases hb with rfl | ⟨Y', rfl⟩
  · exact denD_term _
  · exact (hw Y').mpr ((denD_mpt w).mp hb')

/-- Deleting from less precise maps is less precise, as is the old type. -/
theorem del_prec {X : List (Term × Term)} {a₂ : Term} (gX : GC (level t (d + 1)) (.map X))
    (g₂ : GC (level t (d + 1)) a₂) {key : Term} {rk Ds : List String} {neg : Term} {m : Nat}
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key =
      .ok (splitT (rk.map Term.atom) neg (Ds.map Term.atom)))
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N, neg = .map N → rk = [])
    (hNa : ∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) {md : String} (hmd : Mode md)
    (hm : (level t (d + 1)).K + 30 ≤ m)
    (lo : ∀ v : PN t (d + 1), denD a₂ v → denD (.map X) v)
    (up : ∀ v : PN t (d + 1), denD (upper (.map X)) v → denD (upper a₂) v)
    (kd : mapLookup X (.atom "dynamic") ≠ none → ∃ X₂, a₂ = .map X₂ ∧ mapLookup X₂ (.atom "dynamic") ≠ none)
    {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key (.atom "delete") (.atom md) (.atom "true") =
      .ok (.tuple #[T, R, er])) :
    ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update/5» (D m) a₂ key (.atom "delete") (.atom md) (.atom "true") =
        .ok (.tuple #[T₂, R₂, er₂]) ∧ «precise?/2» (D m) T T₂ = .ok (.atom "true") ∧
      «precise?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨r, run', iffA, semA⟩ := gdel_sem gX hk ok nr hNa hmd hm
  rw [run] at run'; cases run'
  obtain ⟨onlyA, neA, fA⟩ := iffA.mp ⟨_, _, _, rfl⟩
  have lo' : ∀ v : PN t (d + 1), denD (lower a₂) v → denD (lower (.map X)) v := fun v h =>
    (denD_lower _ _).mpr (lo v ((denD_lower _ _).mp h))
  obtain ⟨X₂, rfl⟩ : ∃ X₂, a₂ = .map X₂ := by
    rcases g₂.shape with rfl | ⟨X₂, rfl⟩
    · have := onlyA bitPt (lo' bitPt (by simp [lower, denD_term]))
      simp [bitPt] at this
    · exact ⟨X₂, rfl⟩
  -- The maps of the bounds.
  have muA : ∀ w, MT t (d + 1) (dynL (upper (.map X))) w → MT t (d + 1) (dynL (upper (.map X₂))) w := fun w h =>
    (mt_dynL' g₂.up_tc w).mpr (up _ ((mt_dynL' gX.up_tc w).mp h))
  have msB : ∀ w, MT t (d + 1) (rmDyn X₂) w → MT t (d + 1) (rmDyn X) w := fun w h =>
    (denD_mpt w).mp ((denD_rmDyn X _).mpr (lo _ ((denD_rmDyn X₂ _).mp ((denD_mpt w).mpr h))))
  have msA : ∀ w, MT t (d + 1) (rmDyn X) w → MT t (d + 1) (dynL (upper (.map X))) w := fun w h =>
    (mt_dynL' gX.up_tc w).mpr (GC.inv gX _ ((denD_rmDyn X _).mp ((denD_mpt w).mpr h)))
  -- The less precise type succeeds.
  have fB : FoundS (MT t (d + 1) (dynL (upper (.map X₂)))) rk neg Ds md (mapLookup X₂ (.atom "dynamic")).isNone := by
    cases hD₂ : mapLookup X₂ (.atom "dynamic") with
    | some _ => exact foundS_mono muA (foundS_weak fA)
    | none =>
      have hA : mapLookup X (.atom "dynamic") = none := Classical.byContradiction fun h => by
        obtain ⟨X₂', e, h'⟩ := kd h
        simp only [Term.map.injEq] at e; subst e; exact h' hD₂
      rw [hA] at fA
      refine foundS_congr (fun u => ⟨muA u, fun h => ?_⟩) fA
      have uX₂ : upper (.map X₂) = .map X₂ := by simp [upper, hD₂]
      have uX : upper (.map X) = .map X := by simp [upper, hA]
      rw [uX₂] at h; rw [uX]
      simp only [dynL] at h ⊢
      have := msB u (by rwa [rmDyn_static hD₂])
      rwa [rmDyn_static hA] at this
  obtain ⟨r₂, run₂, iffB, semB⟩ := gdel_sem g₂ hk ok nr hNa hmd hm
  obtain ⟨T₂, R₂, er₂, rfl⟩ := iffB.mpr ⟨fun q h => onlyA q (lo' q h),
    let ⟨w, hw⟩ := neA; ⟨w, muA w hw⟩, fB⟩
  obtain ⟨gR, oR, lR, uR, lt, ut, lA, uA, dlA, duA, slA, suA⟩ := semA T R er rfl
  obtain ⟨gR₂, oR₂, lR₂, uR₂, lt₂, ut₂, lB, uB, dlB, duB, slB, suB⟩ := semB T₂ R₂ er₂ rfl
  have hm' : (level t d).K + 23 ≤ m := by rw [level_K] at hm ⊢; omega
  refine ⟨T₂, R₂, er₂, run₂, precise_of_bounds (n := d) hm' lA uA lB uB dlA duA dlB duB
    (fun x h => (slA x).mpr (oldS_mono msB ((slB x).mp h)))
    (fun x h => (suB x).mpr (((suA x).mp h).elim (fun h => Or.inr (oldS_mono (fun u h => muA u (msA u h)) h))
      (fun h => Or.inr (oldS_mono muA h)))), precise_of (n := d + 1) (by omega) gR gR₂ ?_ ?_⟩
  · refine via_mpt gR₂.shape gR.shape (fun q h => oR₂ q (GC.inv gR₂ q h)) fun w h => ?_
    obtain ⟨⟨u, hu⟩, h⟩ := (lR₂ w).mp h
    exact (lR w).mpr ⟨⟨u, msB u hu⟩, delS_mono msB ok nr hmd h⟩
  · refine via_mpt (Or.imp id (fun ⟨Y, e, _⟩ => ⟨Y, e⟩) gR.up_tc) (Or.imp id (fun ⟨Y, e, _⟩ => ⟨Y, e⟩) gR₂.up_tc)
      oR fun w h => ?_
    refine (uR₂ w).mpr (Or.inr ?_)
    rcases (uR w).mp h with ⟨-, h⟩ | h
    · exact delS_mono (fun u h => muA u (msA u h)) ok nr hmd h
    · exact delS_mono muA ok nr hmd h

end










section
variable {t : Term} {n : Nat}


theorem mt_dynL {a : Term} (ha : TC (level t n) a) (u : MW (level t n).V) :
    MT t n (dynL a) u ↔ denD a (mpt (t := t) (n := n) u) := by
  rcases ha with rfl | ⟨Y, rfl, -⟩
  · exact ⟨fun _ => denD_term _, fun _ => mt_top u⟩
  · exact (denD_mpt u).symm



end








/-- The split of a key type of the laws as `map_split_keys_and_domains/1` returns it. -/
def gsT (rk Os : List String) (neg : Term) (Ds Do : List String) : Term :=
  .tuple #[Term.list (rk.map Term.atom), Term.list (Os.map Term.atom), neg, Term.list (Ds.map Term.atom),
    Term.list (Do.map Term.atom)]

/-- Splits of gradual key types: atoms it requires and those it may hold, the negated set, and the required and
optional kinds, with atoms either named or outside the negated set, which holds the required ones. -/
structure GSplit (rk Os : List String) (neg : Term) (Ds Do : List String) : Prop where
  ok : SplitOk [] neg ((Ds ++ Do).map Term.atom)
  os : ∀ N, neg = .map N → Os = []
  na : ∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s
  rk : ∀ N, neg = .map N → ∀ a ∈ rk, mapLookup N (.atom a) ≠ none

/-- The keys of a split. -/
def GKey (rk Os : List String) (neg : Term) (Ds Do : List String) (κ : MKey) : Prop :=
  (∃ a, (a ∈ rk ∨ a ∈ Os) ∧ κ = .atom a) ∨ SplitKey [] neg ((Ds ++ Do).map Term.atom) κ

theorem atoms_strs : ∀ {rs : List Term}, (∀ r ∈ rs, ∃ s, r = .atom s) → ∃ A : List String, rs = A.map Term.atom
  | [], _ => ⟨[], rfl⟩
  | r :: rs, h => by
    obtain ⟨s, rfl⟩ := h r List.mem_cons_self
    obtain ⟨A, rfl⟩ := atoms_strs fun x m => h x (List.mem_cons_of_mem _ m)
    exact ⟨s :: A, rfl⟩

theorem gform_strs {s : Term} {KP : MKey → Prop} (hs : GForm s KP) :
    ∃ rk Os neg Ds Do, s = gsT rk Os neg Ds Do ∧ GSplit rk Os neg Ds Do ∧ ∀ κ, GKey rk Os neg Ds Do κ ↔ KP κ := by
  rcases hs with ⟨Rs, Os, Ds, Ds', rfl, ok, sk⟩ | ⟨N, Ds, Ds', rfl, ok, na, sk⟩ | ⟨A, N, Ds, Ds', rfl, ok, na, hA, sk⟩
  · obtain ⟨rk, rfl⟩ := atoms_strs fun r m => ok.hrs r (List.mem_append_left _ m)
    obtain ⟨os, rfl⟩ := atoms_strs fun r m => ok.hrs r (List.mem_append_right _ m)
    obtain ⟨D₁, rfl⟩ := atoms_strs fun r m => let ⟨s, _, e⟩ := ok.hds r (List.mem_append_left _ m); ⟨s, e⟩
    obtain ⟨D₂, rfl⟩ := atoms_strs fun r m => let ⟨s, _, e⟩ := ok.hds r (List.mem_append_right _ m); ⟨s, e⟩
    refine ⟨rk, os, _, D₁, D₂, rfl, ⟨⟨by simp, ok.hneg, fun d m => ok.hds d (by simpa using m),
      by simpa using ok.hatom⟩, fun N e => (by cases e), fun N e => (by cases e), fun N e => (by cases e)⟩,
      fun κ => (Iff.trans ?_ (sk κ))⟩
    cases κ with
    | atom a => simp [GKey, SplitKey]
    | dom k i => simp [GKey, SplitKey]
  · obtain ⟨D₁, rfl⟩ := atoms_strs fun r m => let ⟨s, _, e⟩ := ok.hds r (List.mem_append_left _ m); ⟨s, e⟩
    obtain ⟨D₂, rfl⟩ := atoms_strs fun r m => let ⟨s, _, e⟩ := ok.hds r (List.mem_append_right _ m); ⟨s, e⟩
    refine ⟨[], [], _, D₁, D₂, rfl, ⟨by simpa using ok, fun _ _ => rfl, fun N' e => (by cases e; exact na),
      fun _ _ a m => (by simp at m)⟩, fun κ => (Iff.trans ?_ (sk κ))⟩
    cases κ with
    | atom a => simp [GKey, SplitKey]
    | dom k i => simp [GKey, SplitKey]
  · obtain ⟨D₁, rfl⟩ := atoms_strs fun r m => let ⟨s, _, e⟩ := ok.hds r (List.mem_append_left _ m); ⟨s, e⟩
    obtain ⟨D₂, rfl⟩ := atoms_strs fun r m => let ⟨s, _, e⟩ := ok.hds r (List.mem_append_right _ m); ⟨s, e⟩
    refine ⟨A, [], _, D₁, D₂, rfl, ⟨by simpa using ok, fun _ _ => rfl, fun N' e => (by cases e; exact na),
      fun N' e => (by cases e; exact hA)⟩, fun κ => (Iff.trans ?_ (sk κ))⟩
    cases κ with
    | atom a => simp [GKey, SplitKey]
    | dom k i => simp [GKey, SplitKey]

/-- Whether an update finds a key, from the maps of a type: when forcing, whether the split has a key; otherwise,
whether some map holds a value at a key outside the named atoms, or at a named atom when the split has all atoms
outside a set, or at a named atom every map holds on static types. -/
def FoundG {V : Type} (M : MW V → Prop) (rk Os : List String) (neg : Term) (Ds Do : List String) (md : String)
    (st : Bool) : Prop :=
  (md = "force" ∧ (Ds ++ Do ≠ [] ∨ rk ≠ [] ∨ Os ≠ [])) ∨
  (md ≠ "force" ∧ ((∃ x w, M w ∧ ∃ κ, SplitKey [] neg ((Ds ++ Do).map Term.atom) κ ∧ w κ = some x) ∨
    ("atom" ∈ Ds ++ Do ∧ ∃ a, (a ∈ rk ∨ a ∈ Os) ∧ ∃ w x, M w ∧ w (.atom a) = some x) ∨
    ∃ a, (a ∈ rk ∨ a ∈ Os) ∧ (∃ w x, M w ∧ w (.atom a) = some x) ∧
      (st = Bool.true → ∀ w, M w → w (.atom a) ≠ none)))




section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}


set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in

end





section
variable {t : Term} {n : Nat}

/-- The maps of `:keep` and `:reject` at a static split, with required atoms `A` inside a negated set: the updates at
the split, at the kinds of `Ds` held unless rejecting, and at each atom of `A`. -/
def KRS {V : Type} (den : Term → V → Prop) (M : MW V → Prop) (rs : List String) (neg : Term) (Ds A : List String)
    (v : Term) (keep : Bool) (w : MW V) : Prop :=
  ∃ Dm : List String, (∀ d, d ∈ Dm ↔ d ∈ Ds ∧ (keep = Bool.true ∨ KindHeld M d)) ∧
    (UpdSemKR den M rs neg Dm v keep w ∨ ∃ a ∈ A, KeepSemM den M v keep a w)

end







section
variable {V : Type} {den : Term → V → Prop}

theorem krs_mono {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {v₁ v₂ : Term}
    (hv : ∀ x, den v₁ x → den v₂ x) (vne : ∃ x, den v₁ x) {keep : Bool}
    {rs₁ rs₂ Ds₁ Ds₂ A₁ A₂ : List String} {neg₁ neg₂ : Term}
    (ok₁ : SplitOk (rs₁.map Term.atom) neg₁ (Ds₁.map Term.atom)) (ok₂ : SplitOk (rs₂.map Term.atom) neg₂ (Ds₂.map Term.atom))
    (nr₂ : ∀ N, neg₂ = .map N → rs₂ = [])
    (hK : ∀ κ, SplitKey (rs₁.map Term.atom) neg₁ (Ds₁.map Term.atom) κ →
      SplitKey (rs₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    (hA : ∀ a ∈ A₁, a ∈ A₂ ∨ SplitKey (rs₂.map Term.atom) neg₂ (Ds₂.map Term.atom) (.atom a)) {w : MW V}
    (h : KRS den M₁ rs₁ neg₁ Ds₁ A₁ v₁ keep w) : KRS den M₂ rs₂ neg₂ Ds₂ A₂ v₂ keep w := by
  classical
  obtain ⟨Dm₁, mDm₁, h⟩ := h
  have mDm₂ : ∀ d, d ∈ Ds₂.filter (fun d => decide (keep = Bool.true ∨ KindHeld M₂ d)) ↔
      d ∈ Ds₂ ∧ (keep = Bool.true ∨ KindHeld M₂ d) := fun d => by simp
  refine ⟨_, mDm₂, ?_⟩
  rcases h with h | ⟨a, ma, h⟩
  · exact Or.inl (upd_mono hM hv vne ok₁ ok₂ nr₂ hK mDm₁ mDm₂ h)
  · rcases hA a ma with m | k
    · exact Or.inr ⟨a, m, keepSemM_mono hM hv h⟩
    · left
      have ok₀ : SplitOk ([a].map Term.atom) (.atom "nil") (([] : List String).map Term.atom) :=
        ⟨by simp, Or.inl rfl, by simp, by simp⟩
      refine upd_mono (Dm₁ := []) hM hv vne ok₀ ok₂ nr₂ (fun κ hκ => ?_) (fun d => by simp) mDm₂
        (Or.inl ⟨rfl, Or.inl ⟨a, by simp, h⟩⟩)
      cases κ with
      | atom c =>
        rcases hκ with hκ | ⟨N, e, -⟩
        · simp at hκ; subst hκ; exact k
        · cases e
      | dom k' i => simp [SplitKey] at hκ

theorem foundG_weak {M : MW V → Prop} {rk Os : List String} {neg : Term} {Ds Do : List String} {md : String}
    {st : Bool} (h : FoundG M rk Os neg Ds Do md st) : FoundG M rk Os neg Ds Do md Bool.false := by
  rcases h with h | ⟨nf, h | h | ⟨a, ma, hv, -⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨nf, Or.inl h⟩
  · exact Or.inr ⟨nf, Or.inr (Or.inl h)⟩
  · exact Or.inr ⟨nf, Or.inr (Or.inr ⟨a, ma, hv, fun e => by cases e⟩)⟩

theorem foundG_mono {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u → M₂ u) {rk Os : List String} {neg : Term}
    {Ds Do : List String} {md : String} (h : FoundG M₁ rk Os neg Ds Do md Bool.false) :
    FoundG M₂ rk Os neg Ds Do md Bool.false := by
  rcases h with h | ⟨nf, ⟨x, w, hw, h⟩ | ⟨at', a, ma, w, x, hw, e⟩ | ⟨a, ma, ⟨w, x, hw, e⟩, -⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨nf, Or.inl ⟨x, w, hM w hw, h⟩⟩
  · exact Or.inr ⟨nf, Or.inr (Or.inl ⟨at', a, ma, w, x, hM w hw, e⟩)⟩
  · exact Or.inr ⟨nf, Or.inr (Or.inr ⟨a, ma, ⟨w, x, hM w hw, e⟩, fun e => by cases e⟩)⟩

theorem foundG_congr {M₁ M₂ : MW V → Prop} (hM : ∀ u, M₁ u ↔ M₂ u) {rk Os : List String} {neg : Term}
    {Ds Do : List String} {md : String} {st : Bool} (h : FoundG M₁ rk Os neg Ds Do md st) :
    FoundG M₂ rk Os neg Ds Do md st := by
  have e : M₁ = M₂ := funext fun u => propext (hM u)
  exact e ▸ h

end




section
variable {t : Term} {n : Nat}

/-- The maps of a delete at a static split, with required atoms `A` inside a negated set: the deletions at the split,
at the kinds of `Ds` held unless rejecting, and at each atom of `A`. -/
def DRS {V : Type} (den : Term → V → Prop) (M : MW V → Prop) (rs : List String) (neg : Term) (Ds A : List String) (md : String) (w : MW V) :
    Prop :=
  ∃ Dm : List String, (∀ d, d ∈ Dm ↔ d ∈ Ds ∧ (md ≠ "reject" ∨ KindHeld M d)) ∧
    (UpdSemD den M rs neg Dm md w ∨ ∃ a ∈ A, DelAt M md a w)


end











section
variable {V : Type}

/-- Keys of a split with a negated set are among those of another split only if it has one too. -/
theorem neg_of_keys {rk₁ Os₁ Ds₁ Do₁ rk₂ Os₂ Ds₂ Do₂ : List String} {N₁ : List (Term × Term)} {neg₂ : Term}
    (g₂ : GSplit rk₂ Os₂ neg₂ Ds₂ Do₂)
    (hK : ∀ κ, GKey rk₁ Os₁ (.map N₁) Ds₁ Do₁ κ → GKey rk₂ Os₂ neg₂ Ds₂ Do₂ κ) : ∃ N₂, neg₂ = .map N₂ := by
  rcases g₂.ok.hneg with rfl | h
  · obtain ⟨c, hc⟩ := fresh_str (keyStrs N₁ ++ rk₂ ++ Os₂)
    have h₁ : GKey rk₁ Os₁ (.map N₁) Ds₁ Do₁ (.atom c) :=
      Or.inr (Or.inr ⟨N₁, rfl, lookup_fresh' fun m => hc (by simp [m])⟩)
    rcases hK _ h₁ with ⟨a, ma, e⟩ | h | ⟨N, e, -⟩
    · cases e; exact absurd (by rcases ma with m | m <;> simp [m]) hc
    · simp at h
    · cases e
  · exact h

theorem foundG_key {M : MW V → Prop} {rk₁ Os₁ Ds₁ Do₁ rk₂ Os₂ Ds₂ Do₂ : List String} {neg₁ neg₂ : Term}
    (g₁ : GSplit rk₁ Os₁ neg₁ Ds₁ Do₁) (g₂ : GSplit rk₂ Os₂ neg₂ Ds₂ Do₂)
    (hK : ∀ κ, GKey rk₁ Os₁ neg₁ Ds₁ Do₁ κ → GKey rk₂ Os₂ neg₂ Ds₂ Do₂ κ) (os₂ : Os₂ = [])
    (nr₂ : ∀ N, neg₂ = .map N → rk₂ = []) {md : String} {st : Bool} (h : FoundG M rk₁ Os₁ neg₁ Ds₁ Do₁ md st) :
    FoundG M rk₂ Os₂ neg₂ Ds₂ Do₂ md st := by
  subst os₂
  -- The atom kind of a split means a negated set, and the atoms outside of it.
  have atomNeg : ∀ {rk Os neg Ds Do}, GSplit rk Os neg Ds Do → "atom" ∈ Ds ++ Do → ∃ N, neg = .map N := fun g m =>
    g.ok.hatom.mp (List.mem_map_of_mem m)
  have negAtom : ∀ {rk Os N Ds Do}, GSplit rk Os (.map N) Ds Do → "atom" ∈ Ds ++ Do := fun g => by
    obtain ⟨s, ms, e⟩ := List.mem_map.mp (g.ok.hatom.mpr ⟨_, rfl⟩); cases e; exact ms
  -- A key of the first split that is a key of the second as split keys or required atoms.
  have toB : ∀ κ, GKey rk₁ Os₁ neg₁ Ds₁ Do₁ κ →
      SplitKey [] neg₂ ((Ds₂ ++ Do₂).map Term.atom) κ ∨ ∃ a ∈ rk₂, κ = .atom a ∧ neg₂ = .atom "nil" := by
    intro κ hκ
    rcases hK κ hκ with ⟨a, ma | ma, rfl⟩ | h
    · rcases g₂.ok.hneg with e | ⟨N, e⟩
      · exact Or.inr ⟨a, ma, rfl, e⟩
      · rw [nr₂ N e] at ma; simp at ma
    · simp at ma
    · exact Or.inl h
  rcases h with ⟨hf, h⟩ | ⟨nf, ⟨x, w, hw, κ, hκ, e⟩ | ⟨hat, a, ma, w, x, hw, e⟩ | ⟨a, ma, hv, hst⟩⟩
  · refine Or.inl ⟨hf, ?_⟩
    -- Some key of the first split.
    obtain ⟨κ, hκ⟩ : ∃ κ, GKey rk₁ Os₁ neg₁ Ds₁ Do₁ κ := by
      rcases h with h | h | h
      · obtain ⟨d, md⟩ := List.exists_mem_of_ne_nil _ h
        by_cases da : d = "atom"
        · subst da
          obtain ⟨N, rfl⟩ := atomNeg g₁ md
          obtain ⟨c, hc⟩ := fresh_str (keyStrs N)
          exact ⟨.atom c, Or.inr (Or.inr ⟨N, rfl, lookup_fresh' hc⟩)⟩
        · have hd : d ∈ domainKinds := by
            obtain ⟨s', ms', e⟩ := g₁.ok.hds _ (List.mem_map_of_mem md); cases e; exact ms'
          obtain ⟨k, rfl⟩ := domKind_of hd da
          exact ⟨.dom k 0, Or.inr (List.mem_map_of_mem md)⟩
      · obtain ⟨a, ma⟩ := List.exists_mem_of_ne_nil _ h
        exact ⟨_, Or.inl ⟨a, Or.inl ma, rfl⟩⟩
      · obtain ⟨a, ma⟩ := List.exists_mem_of_ne_nil _ h
        exact ⟨_, Or.inl ⟨a, Or.inr ma, rfl⟩⟩
    rcases toB κ hκ with h | ⟨a, ma, -, -⟩
    · cases κ with
      | atom c =>
        rcases h with h | ⟨N, e, -⟩
        · simp at h
        · subst e; exact Or.inl (List.ne_nil_of_mem (negAtom g₂))
      | dom k i => exact Or.inl fun e => by simp [SplitKey, e] at h
    · exact Or.inr (Or.inl (List.ne_nil_of_mem ma))
  · refine Or.inr ⟨nf, ?_⟩
    rcases toB κ (Or.inr hκ) with h | ⟨a, ma, rfl, en⟩
    · exact Or.inl ⟨x, w, hw, κ, h, e⟩
    · exfalso
      rcases hκ with hκ | ⟨N, rfl, -⟩
      · simp at hκ
      · obtain ⟨N₂, e₂⟩ := neg_of_keys g₂ hK
        rw [en] at e₂; cases e₂
  · refine Or.inr ⟨nf, Or.inl ⟨x, w, hw, .atom a, ?_, e⟩⟩
    obtain ⟨N, rfl⟩ := atomNeg g₁ hat
    obtain ⟨N₂, rfl⟩ := neg_of_keys g₂ hK
    rcases toB _ (Or.inl ⟨a, ma, rfl⟩) with h | ⟨a', ma', -, e⟩
    · exact h
    · cases e
  · refine Or.inr ⟨nf, ?_⟩
    rcases toB _ (Or.inl ⟨a, ma, rfl⟩) with h | ⟨a', ma', e, -⟩
    · obtain ⟨w, x, hw, e⟩ := hv
      exact Or.inl ⟨x, w, hw, .atom a, h, e⟩
    · cases e
      exact Or.inr (Or.inr ⟨a, Or.inl ma', hv, hst⟩)


theorem drs_mono {den : Term → V → Prop} (nn : ∀ x, ¬den (.map []) x) {M₁ M₂ : MW V → Prop}
    (hM : ∀ u, M₁ u → M₂ u) {md : String} (hmd : Mode md) {rs₁ rs₂ Ds₁ Ds₂ A₁ A₂ : List String} {neg₁ neg₂ : Term}
    (ok₁ : SplitOk (rs₁.map Term.atom) neg₁ (Ds₁.map Term.atom)) (ok₂ : SplitOk (rs₂.map Term.atom) neg₂ (Ds₂.map Term.atom))
    (nr₂ : ∀ N, neg₂ = .map N → rs₂ = [])
    (hK : ∀ κ, SplitKey (rs₁.map Term.atom) neg₁ (Ds₁.map Term.atom) κ →
      SplitKey (rs₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    (hA : ∀ a ∈ A₁, a ∈ A₂ ∨ SplitKey (rs₂.map Term.atom) neg₂ (Ds₂.map Term.atom) (.atom a)) {w : MW V}
    (h : DRS den M₁ rs₁ neg₁ Ds₁ A₁ md w) : DRS den M₂ rs₂ neg₂ Ds₂ A₂ md w := by
  classical
  obtain ⟨Dm₁, mDm₁, h⟩ := h
  have mDm₂ : ∀ d, d ∈ Ds₂.filter (fun d => decide (md ≠ "reject" ∨ KindHeld M₂ d)) ↔
      d ∈ Ds₂ ∧ (md ≠ "reject" ∨ KindHeld M₂ d) := fun d => by simp
  refine ⟨_, mDm₂, ?_⟩
  rcases h with h | ⟨a, ma, h⟩
  · exact Or.inl (del_mono nn hM hmd ok₁ ok₂ nr₂ hK mDm₁ mDm₂ h)
  · rcases hA a ma with m | k
    · exact Or.inr ⟨a, m, delAt_mono hM h⟩
    · left
      have ok₀ : SplitOk ([a].map Term.atom) (.atom "nil") (([] : List String).map Term.atom) :=
        ⟨by simp, Or.inl rfl, by simp, by simp⟩
      refine del_mono (Dm₁ := []) nn hM hmd ok₀ ok₂ nr₂ (fun κ hκ => ?_) (fun d => by simp) mDm₂
        (Or.inl ⟨rfl, Or.inl ⟨a, by simp, h⟩⟩)
      cases κ with
      | atom c =>
        rcases hκ with hκ | ⟨N, e, -⟩
        · simp at hκ; subst hκ; exact k
        · cases e
      | dom k' i => simp [SplitKey] at hκ

end






section

/-- The gradual form of a static split: its atoms, no optional ones, and none required with a negated set. -/
theorem splitT_strs {rs : List Term} {neg : Term} {ds : List Term} (ok : SplitOk rs neg ds)
    (nr : ∀ N, neg = .map N → rs = []) (na : ∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s)
    {KP : MKey → Prop} (kp : ∀ κ, SplitKey rs neg ds κ ↔ KP κ) :
    ∃ (rk : List String) (Ds : List String), splitT rs neg ds = gsT rk [] neg Ds [] ∧ GSplit rk [] neg Ds [] ∧
      (∀ κ, GKey rk [] neg Ds [] κ ↔ KP κ) ∧ (∀ N, neg = .map N → rk = []) ∧ rs = rk.map Term.atom ∧
      ds = Ds.map Term.atom := by
  obtain ⟨rk, rfl⟩ := atoms_strs ok.hrs
  obtain ⟨Ds, rfl⟩ := atoms_strs fun r m => let ⟨s, _, e⟩ := ok.hds r m; ⟨s, e⟩
  have nr' : ∀ N, neg = .map N → rk = [] := fun N e => by have := nr N e; cases rk <;> simp_all
  refine ⟨rk, Ds, by simp [splitT, gsT, Term.list], ⟨⟨by simp, ok.hneg, by simpa using ok.hds, by simpa using ok.hatom⟩,
    fun _ _ => rfl, na, fun N e a m => ?_⟩,
    fun κ => ?_, nr', rfl, rfl⟩
  · rw [nr' N e] at m; simp at m
  · rw [← kp κ]
    cases κ with
    | atom a => simp [GKey, SplitKey]
    | dom k i => simp [GKey, SplitKey]

end









end Elixir.STTDescrProofsTest.Nest
