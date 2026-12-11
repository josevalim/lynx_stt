module

public import Erlang.program
public import RecGroupDPutG
public import RecGroupMapGetLaws
public import RecGroupMapPut
public import MapUpdateDelete

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update/5` deleting a key on the static map types of a group: when the update succeeds, its old values are the
values `map_get/2` selects (`val_old_static` of `MapUpdateDelete`). -/

/-- The levels of the old values of a deletion, for a split and the atoms a negated set adds. -/
noncomputable def delCostDG (rs ds R : List Term) (b : Term) : Nat :=
  sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 + ds.length + rs.length + R.length

/-- The levels of the old values of a deletion on a map type and a fixed split are bounded. -/
theorem del_boundDG (X : List (Term × Term)) (rs ds : List Term) (neg : Term) :
    ∃ M, ∀ b R, mapLookup X (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      delCostDG rs ds R b ≤ M := by
  cases mapLookup X (.atom "map") with
  | none => exact ⟨0, fun b R h => by cases h⟩
  | some b =>
    by_cases ex : ∃ R, ∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b =
        .ok (Term.list R)
    · obtain ⟨R₀, hR₀⟩ := ex
      refine ⟨delCostDG rs ds R₀ b, fun b' R h hR => ?_⟩
      obtain rfl := Option.some.inj h
      obtain rfl := list_inj (Except.ok.inj ((hR 0).symm.trans (hR₀ 0)))
      exact Nat.le_refl _
    · exact ⟨0, fun b' R h hR => absurd ⟨R, by obtain rfl := Option.some.inj h; exact hR⟩ ex⟩

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl Kb M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  (obT : OptBase Ty GW (gdw Ty Nd nodeExp) Kb)
include pl sp sp' up tr mapC mono inF sub ops lift obT

/-- `map_update/5` deleting a key at a static key type split into `rs`, `neg` and `ds`, asking for the old values, on a
static map type of a group: when it succeeds, `:badmap`, an error, or the values `map_get/2` selects as old values,
in the top level of the fold, once the levels cover the cost of the split. -/
theorem g_delOldDG {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) {key : Term} {rs : List Term} {neg : Term} {ds : List Term}
    (ok : SplitOk rs neg ds) (nr : ∀ N', neg = .map N' → rs = []) (md : String)
    (hmd : md = "force" ∨ md = "keep" ∨ md = "reject")
    (hM : ∀ b R, mapLookup X (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      delCostDG rs ds R b ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m)
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok (splitT rs neg ds)) {r : Term}
    (run : Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key (.atom "delete") (.atom md) (.atom "true") =
      .ok r) :
    r = .atom "badmap" ∨ (∃ er, r = .tuple #[.atom "error", er]) ∨
      ∃ T Y er b, r = .tuple #[T, Y, er] ∧ MOnlyT Nd Tp X ∧ mapLookup X (.atom "map") = some b ∧ F M T ∧
        ∀ x, TDen Nd Ty T x ↔ ∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧
          ∃ κ, SplitKey rs neg ds κ ∧ w κ = some x := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 8 := ⟨m - 8, by omega⟩
  obtain ⟨ob, -, -, -, resp⟩ := fetch_base pl sp sp' up tr mapC inF sub (fun i hi => ops [] i hi) lift
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have inB : ∀ {a}, TDA Nd L N n a → F 0 a := fun h => inF (tda_mono (Nat.le_succ n) h)
  have hKB : Kp + 3 ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 := by omega
  have opsB := ob.mopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have dopsB := ob.mdopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have mz : MapEx (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb + 4) := fun fx =>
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
  have esem : ElemSemS (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) GW (TDen Nd Ty) (· = []) :=
    (((pl.pk.ex.1.restrict fun h => tda_mono (Nat.le_succ n) h).congrDen
      fun he v => lift_down lift he v) (tda_term n) cI cD).mono (by omega)
  have jsem : ElemDisjSem (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) GW (TDen Nd Ty) (· = []) :=
    ElemDisjSem.mono (ElemDisjSem.congrDen (ElemDisjSem.restrict pl.pk.ex.2.1 fun h => tda_mono (Nat.le_succ n) h)
      fun he v => lift_down lift he v) (by omega)
  have jops : ElemDisj (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := pl.gc.jops.mono (by omega)
  have ob' : OptBase (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := ob.mono (by omega)
  have obT' : OptBase Ty GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := obT.mono (by omega)
  have ops' : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => ⟨fun ha hb => let ⟨c, hc, run, sem⟩ := (ops S i hi).opt_unionU ha hb
      ⟨c, hc, fun m hm => run m (by omega), sem⟩⟩
  have cv : ∀ {x}, MField (TDA Nd L N n) x → ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) x w = denMF Ty (TDen Nd Ty) x w :=
    fun fx w => denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N n) K₀).mono (by omega)) fx w
  have sX : DescrT Nd L N n X := tda_succ_fields pl.pk.gc.shape hX
  obtain ⟨rk, rfl⟩ := atoms_of ok.hrs
  obtain ⟨ds', rfl⟩ := atoms_of fun d md => let ⟨s, _, e⟩ := ok.hds d md; ⟨s, e⟩
  have nr' : ∀ N', neg = .map N' → rk = [] := fun N' e => by have := nr N' e; cases rk <;> simp_all
  have upd : Elixir.Module.Types.Descr.«map_update/5» (D (k + 8)) (.map X) key (.atom "delete") (.atom md)
      (.atom "true") = Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (k + 8)) (.map X)
        (splitT (rk.map Term.atom) neg (ds'.map Term.atom))
        (.tuple #[.tuple #[.atom "constant", .tuple #[.map [], .atom "true"]], .atom md]) (.atom "true") := by
    unfold Elixir.Module.Types.Descr.«map_update/5»
    rcases hmd with rfl | rfl | rfl <;> simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», hk]
  rw [upd] at run
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def] at run
  simp only [Erlang.maps.«take/2», sD] at run
  have bad : ∀ r, Lynx.Dispatcher.pure (D (k + 8))
      (.function false "Elixir.Module.Types.Descr" "-map_update_unchecked/4-fun-0-" 1 #[]) #[r] =
        Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1» r := fun r => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-0-/1».pure]
  cases hb : mapLookup X (.atom "map") with
  | none =>
    left
    simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Lynx.Except.andAlso,
      bad, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»] at run
    exact run.symm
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
    by_cases restE : ∀ w, ¬TDen Nd Tp (.map (rmM X)) w
    · rw [bp_true.mpr restE] at mo
      cases hs : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 8)) (.map X)
          (splitT (rk.map Term.atom) neg (ds'.map Term.atom))
          (.tuple #[.tuple #[.atom "constant", .tuple #[.map [], .atom "true"]], .atom md]) (.atom "true")
          (.atom "true") with
      | error e => simp [key, mo, hs, Lynx.Except.andAlso] at run
      | ok res =>
        rcases val_old_static ob' mz obT' mono inB subB sub ops' cv resp esem jops jsem (n := k + 2) (by omega) md hmd
          ok nr' hb fb (fun R hR => by have := hM b R hb hR; simp only [delCostDG, List.length_map] at this; omega) res hs
          with rfl | ⟨T, Y, er, f, rfl, ⟨w₀, hw₀⟩, hT, sT⟩
        · left
          simp [key, mo, hs, Lynx.Except.andAlso, bad, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»] at run
          exact run.symm
        · simp [key, mo, hs, Lynx.Except.andAlso] at run
          split at run
          · right; left; simp at run; exact ⟨er, run.symm⟩
          · right; right
            simp at run
            exact ⟨T, Y, er, b, run.symm, only.mpr ⟨restE, w₀, hw₀⟩, rfl, hT, sT⟩
    · rw [bp_false.mpr restE] at mo
      left
      simp [key, mo, Lynx.Except.andAlso, boolAtom, bad, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»] at run
      exact run.symm

end

/-- Deleting a key of a static key type from a static map type of a group, asking for the old values: when the update
gives old values, they equal the values `map_get/2` gives at the key type. -/
theorem g_deleteOldDG {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map key : Term} (cm : Canonical map) (ck : Canonical key)
    (hmp : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hk : «arrows_static?/2» key (.tuple #[.integer n, node]) = .ok (.atom "true")) (md : String)
    (hmd : md = "force" ∨ md = "keep" ∨ md = "reject") :
    ∃ B, ∀ m, B ≤ m → ∀ T Y e, Elixir.Module.Types.Descr.«map_update/5» (D m) map key (.atom "delete") (.atom md)
        (.atom "true") = .ok (.tuple #[T, Y, e]) →
      ∃ G T', Elixir.Module.Types.Descr.«map_get/2» (D m) map key = .ok G ∧ «got/1» G = .ok T' ∧
        Elixir.Module.Types.Descr.«equal?/2» (D m) T T' = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_put_setup cn rn [map, key]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt (n + 1) hmp cm (hx _ (by simp))
  obtain ⟨tK, stK⟩ := arrows_static_tda cn mt n hk ck (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  obtain ⟨rs, neg, ds, rk, ok, nr, -, -⟩ := g_key_splitD pl.pk (tda_mono (Nat.le_succ _) tK) stK
    (fun Y e => by subst e; exact static_atom_set hk)
  rcases st with rfl | ⟨X, rfl, sD⟩
  · refine ⟨K₀ + 1, fun m hm T Y e run => ?_⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rcases hmd with rfl | rfl | rfl <;>
      simp [Elixir.Module.Types.Descr.«map_update/5», Lynx.Term.isMember, Erlang.erlang.«is_boolean/1»,
        Erlang.erlang.«=:=/2», rk m' (by omega), Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
  obtain ⟨M₂, hM₂⟩ := get_bound X rs ds neg
  obtain ⟨M₃, hM₃⟩ := del_boundDG X rs ds neg
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift, obT⟩ :=
    lev (n + 1 + 1) (M₂ + M₃)
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 + K₀ + 1, fun m hm T Y e run => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hk' := rk m' (by omega)
  rcases g_delOldDG pl sp sp' up tr mapC mono inF sub ops lift obT (M := M₂ + M₃) tT sD ok nr md hmd
    (fun b R hb hR => by have := hM₃ b R hb hR; omega) (m := m' + 1) (by omega) hk' run with
    e₁ | ⟨er, e₁⟩ | ⟨T₁, Y₁, er₁, b, e₁, only, hb, hT, sT⟩
  · cases e₁
  · simp at e₁
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e₁
  obtain ⟨rfl, rfl, rfl⟩ := e₁
  obtain ⟨G, runG, ⟨rfl, nG⟩ | ⟨rfl, -, b', hb', noKey⟩ | ⟨T', b', rfl, hT', -, hb', -, sT'⟩⟩ :=
    g_get pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift tT sD ok
      (fun b R hb hR => by have := hM₂ b R hb hR; omega) (m := m' + 1) (by omega) hk'
  · exact absurd only nG
  · rw [hb] at hb'
    cases hb'
    refine ⟨_, .map [], runG, by simp [«got/1», Elixir.Module.Types.Descr.«none/0»], ?_⟩
    refine gT_eq_true sp (sub hT) (sub (fN 0)) (m := m' + 1) (by omega) fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨w, hw, κ, hκ, wκ⟩ := (sT x).mp hx
      rw [noKey w hw κ hκ] at wκ
      cases wκ
    · exact absurd hx (obT.den_none x)
  · rw [hb] at hb'
    cases hb'
    refine ⟨_, T', runG, by simp [«got/1», pure, Except.pure], ?_⟩
    exact gT_eq_true sp (sub hT) (sub hT') (m := m' + 1) (by omega) fun x => by rw [sT, sT']

end Elixir.STTDescrProofsTest.Nest
