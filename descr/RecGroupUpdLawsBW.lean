module

public import Erlang.program
public import RecGroupUpdDnfBW

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update/5` for `:keep` and `:reject` of a static value at any static key type of a static map type of a
recursive group (`g_update_krBW`, the port of `kr_update`): its maps are those `UpdSemKR` gives; with the maps of
`map_put/3` for `:force`, they are monotone (`upd_mono`, `put_mono`), giving the laws `map_update_within` and
`map_update_subtype` for every group. -/

/-- The levels of the keep and reject updates of a map type at a fixed split are bounded. -/
theorem kr_boundBW (X : List (Term × Term)) (rk Ds : List String) (neg : Term) :
    ∃ M, ∀ b R, mapLookup X (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk.length Ds.length R.length ≤ M := by
  cases mapLookup X (.atom "map") with
  | none => exact ⟨0, fun b R h => by cases h⟩
  | some b =>
    by_cases ex : ∃ R, ∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b =
        .ok (Term.list R)
    · obtain ⟨R₀, hR₀⟩ := ex
      refine ⟨updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk.length Ds.length R₀.length,
        fun b' R h hR => ?_⟩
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
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
include pl sp sp' up tr mapC mono inF sub ops lift obT fT fN

/-- `map_update/5` for `:keep` and `:reject` of a non-empty static value at a static key type, on a static map type
of a group: `:badmap`, an error, or the maps `UpdSemKR` gives over the maps of the map field. -/
theorem g_update_krBW {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) {key v : Term} {rk Ds : List String} {neg : Term}
    (hv : TDA Nd L N n v) (vne : ∃ x, TDen Nd Ty v x)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) (keep : Bool)
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N', neg = .map N' → rk = [])
    (hNa : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hMo : ∀ b R, mapLookup X (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk.length Ds.length R.length ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m)
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key =
      .ok (splitT (rk.map Term.atom) neg (Ds.map Term.atom))) {r : Term}
    (run : Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key v (modeT keep) (.atom "true") = .ok r) :
    r = .atom "badmap" ∨ (∃ er, r = .tuple #[.atom "error", er]) ∨
      ∃ T Y er b, r = .tuple #[T, Y, er] ∧ MOnlyT Nd Tp X ∧ mapLookup X (.atom "map") = some b ∧
        MField (TDA Nd L N n) b ∧ ∃ Dm : List String, (∀ d, d ∈ Dm ↔ d ∈ Ds ∧ (keep = Bool.true ∨
          KindHeld (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) d)) ∧
        MapsY Ty (TDen Nd Ty) Y (UpdSemKR (TDen Nd Ty) (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) rk neg Dm v
          keep) := by
  obtain ⟨ob, -, -, -, -⟩ := fetch_base pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift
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
      fun he v => lift_down pl lift he v) (tda_term n) cI cD).mono (by omega)
  have jsem : ElemDisjSem (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) GW (TDen Nd Ty) (· = []) :=
    ElemDisjSem.mono (ElemDisjSem.congrDen (ElemDisjSem.restrict pl.pk.ex.2.1 fun h => tda_mono (Nat.le_succ n) h)
      fun he v => lift_down pl lift he v) (by omega)
  have jops : ElemDisj (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := pl.gc.jops.mono (by omega)
  have ob' : OptBase (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := ob.mono (by omega)
  have obT' : OptBase Ty GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := obT.mono (by omega)
  have cv : ∀ {x}, MField (TDA Nd L N n) x → ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) x w = denMF Ty (TDen Nd Ty) x w :=
    fun fx w => denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N n) K₀).mono (by omega)) fx w
  have opsA : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => (ops S i hi).restrict id id id (by omega)
  have upd : Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key v (modeT keep) (.atom "true") =
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
        (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (keepOp v keep) (.atom "true") := by
    unfold Elixir.Module.Types.Descr.«map_update/5»
    rcases sv with rfl | ⟨Z, rfl, sZ⟩
    · cases keep <;> simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», hk,
        Lynx.Term.getMapKeys, modeT, keepOp]
    · cases keep <;> simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», hk,
        getMapKeys_single, sZ, modeT, keepOp]
  rw [upd] at run
  have subcB : ∀ {a b}, TDA Nd L N n a → TDA Nd L N n b → (∀ v, TDen Nd Ty a v → TDen Nd Ty b v) →
      ∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kb ≤ m →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true") := by
    intro a b ha hb incl m hm
    rw [sub2_eq, g_sub3T sp (subB ha) (subB hb) (by omega), bp_true.mpr (show TSub Nd Ty a b from incl)]
    rfl
  have sv' : v = .atom "term" ∨ ∃ Z, v = .map Z := sv.imp id fun ⟨Z, e, _⟩ => ⟨Z, e⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
  have sX : DescrT Nd L N n X := tda_succ_fields pl.pk.gc.shape hX
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def] at run
  simp only [Erlang.maps.«take/2», sD] at run
  cases hb : mapLookup X (.atom "map") with
  | none =>
    left
    simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Lynx.Except.andAlso,
      Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-0-/1».pure,
      Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»] at run
    exact run.symm
  | some b =>
    have fb : MField (TDA Nd L N n) b := fieldC_map (sX.fields "map" b hb)
    have hR : TDA Nd L N (n + 1) (.map (rmM X)) := tda_map (descrC_rmM sX) (hashD_rmM (tda_hashD hX))
    have rE := g_empty1T sp' (up (sub (inF hR))) (m := k + 10) (by omega)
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
    have mo : Elixir.Module.Types.Descr.«map_only?/1» (D (k + 10)) (.map X) =
        .ok (boolAtom (bp (∀ w, ¬TDen Nd Tp (.map (rmM X)) w))) := by
      simp only [Elixir.Module.Types.Descr.«map_only?/1», Erlang.maps.«remove/2», Lynx.Except.ok_bind,
        equalExact_eq_decide]
      exact rE
    by_cases restE : ∀ w, ¬TDen Nd Tp (.map (rmM X)) w
    · rw [bp_true.mpr restE] at mo
      cases hs : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 10)) (.map X)
          (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (keepOp v keep) (.atom "true") (.atom "true") with
      | error e => simp [key, mo, hs, Lynx.Except.andAlso] at run
      | ok res =>
        obtain ⟨R₀, rR₀, -, -⟩ := neg_keys_splitU (den := TDen Nd Ty) ob fb ok
        obtain ⟨res', rs', hres⟩ := upd_staticGBW ob' esem jops jsem (Q := fun Mx Y => ∃ Dm : List String,
            (∀ d, d ∈ Dm ↔ d ∈ Ds ∧ (keep = Bool.true ∨ KindHeld Mx d)) ∧
            MapsY Ty (TDen Nd Ty) Y (UpdSemKR (TDen Nd Ty) Mx rk neg Dm v keep)) (s := splitT (rk.map Term.atom) neg
            (Ds.map Term.atom)) (op := keepOp v keep) (f₁ := .atom "true") (f₂ := .atom "true") hNa (n := k + 4)
            (by omega) hb fb (fun lines hl hne hc inB' hneg => upd_dnf_krBW ob' mz obT' mono sub fT fN opsA inB cv subcB
              (n := k + 4) (by omega) hv sv' vne keep b fb lines hl hne (fun w => by rw [← cv fb w]; exact inB' w) ok nr
              hneg (fun kk h0 hR => by
                refine Nat.le_trans (updLvlBW_le (fun Ln mL => (hl Ln mL).1) hc _ _ _) (Nat.le_trans ?_ (hMo b R₀ hb rR₀))
                have : kk = R₀.length := by
                  rcases ok.hneg with e | ⟨N', e⟩
                  · subst e; rw [h0 rfl]
                    have := rR₀ 0
                    simp [Elixir.Module.Types.Descr.«map_keys_from_negated_set/2»] at this
                    cases R₀ with
                    | nil => rfl
                    | cons _ _ => simp [Term.list] at this
                  · subst e; exact hR N' rfl R₀ (rR₀ (k + 9))
                subst this
                unfold updBoundBW; omega))
        rw [hs] at rs'
        obtain rfl := Except.ok.inj rs'
        have cvF : (fun u => denMF (TDA Nd L N n) (TDen Nd Ty) b u = Bool.true) =
            (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) := funext fun u => by rw [cv fb u]
        rw [cvF] at hres
        rcases hres with ⟨rfl, -⟩ | ⟨T, Y, er, f, rfl, ⟨w₀, hw₀⟩, hQ⟩
        · left
          simp [key, mo, hs, Lynx.Except.andAlso,
            Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-0-/1».pure,
            Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»] at run
          exact run.symm
        · simp [key, mo, hs, Lynx.Except.andAlso] at run
          split at run
          · right; left; simp at run; exact ⟨er, run.symm⟩
          · right; right
            simp at run
            exact ⟨T, Y, er, b, run.symm, only.mpr ⟨restE, w₀, by rw [cv fb]; exact hw₀⟩, rfl, fb, hQ⟩
    · rw [bp_false.mpr restE] at mo
      left
      simp [key, mo, Lynx.Except.andAlso, boolAtom,
        Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-0-/1».pure,
        Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»] at run
      exact run.symm


/-- The maps of two successful `map_update/5` of static values at static key types on static map types of a group,
for `:force`, `:keep` or `:reject`: fewer maps, smaller keys and a smaller non-empty value give fewer maps. -/
theorem g_upd_inclBW {XL XR : List (Term × Term)} (hXL : TDA Nd L N (n + 1) (.map XL))
    (sDL : mapLookup XL (.atom "dynamic") = none) (hXR : TDA Nd L N (n + 1) (.map XR))
    (sDR : mapLookup XR (.atom "dynamic") = none) {k₁ k₂ v₁ v₂ : Term} {rk₁ Ds₁ rk₂ Ds₂ : List String}
    {neg₁ neg₂ : Term} (hv₁ : TDA Nd L N n v₁) (hv₂ : TDA Nd L N n v₂)
    (sv₁ : v₁ = .atom "term" ∨ ∃ Z, v₁ = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (sv₂ : v₂ = .atom "term" ∨ ∃ Z, v₂ = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (ok₁ : SplitOk (rk₁.map Term.atom) neg₁ (Ds₁.map Term.atom)) (nr₁ : ∀ N', neg₁ = .map N' → rk₁ = [])
    (na₁ : ∀ N', neg₁ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (ok₂ : SplitOk (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) (nr₂ : ∀ N', neg₂ = .map N' → rk₂ = [])
    (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hMb₁ : ∀ b, mapLookup XL (.atom "map") = some b →
      dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk₁.length ≤ M)
    (hMo₁ : ∀ b R, mapLookup XL (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg₁ b = .ok (Term.list R)) →
      sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 + Ds₁.length + rk₁.length + R.length ≤ M)
    (hMk₁ : ∀ b R, mapLookup XL (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg₁ b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk₁.length Ds₁.length R.length ≤ M)
    (hMb₂ : ∀ b, mapLookup XR (.atom "map") = some b →
      dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk₂.length ≤ M)
    (hMo₂ : ∀ b R, mapLookup XR (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg₂ b = .ok (Term.list R)) →
      sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 + Ds₂.length + rk₂.length + R.length ≤ M)
    (hMk₂ : ∀ b R, mapLookup XR (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg₂ b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk₂.length Ds₂.length R.length ≤ M)
    (maps : TSub Nd Tp (.map XL) (.map XR))
    (keys : ∀ κ, SplitKey (rk₁.map Term.atom) neg₁ (Ds₁.map Term.atom) κ →
      SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    (vals : ∀ x, TDen Nd Ty v₁ x → TDen Nd Ty v₂ x) (vne : ∃ x, TDen Nd Ty v₁ x) {mode : Term}
    (hmode : mode = .atom "force" ∨ mode = .atom "keep" ∨ mode = .atom "reject")
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m)
    (hk₁ : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) k₁ =
      .ok (splitT (rk₁.map Term.atom) neg₁ (Ds₁.map Term.atom)))
    (hk₂ : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) k₂ =
      .ok (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom))) {T₁ Y₁ e₁ T₂ Y₂ e₂ : Term}
    (run₁ : Elixir.Module.Types.Descr.«map_update/5» (D m) (.map XL) k₁ v₁ mode (.atom "true") =
      .ok (.tuple #[T₁, Y₁, e₁]))
    (run₂ : Elixir.Module.Types.Descr.«map_update/5» (D m) (.map XR) k₂ v₂ mode (.atom "true") =
      .ok (.tuple #[T₂, Y₂, e₂])) :
    Tp Y₁ ∧ Tp Y₂ ∧ TSub Nd Tp Y₁ Y₂ := by
  have vne₂ : ∃ x, TDen Nd Ty v₂ x := let ⟨x, hx⟩ := vne; ⟨x, vals x hx⟩
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have fty : ∀ {b}, MField (TDA Nd L N n) b → MField Ty b := fun fb =>
    OField.mono (ok := MLit (TDA Nd L N n)) (fun _ h => MLit.mono (E := TDA Nd L N n) (E' := Ty) (fun _ h => subB h) h) fb
  -- The maps of each update, over the maps of its map field.
  rcases hmode with rfl | rfl | rfl
  · have side : ∀ {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
        (sD : mapLookup X (.atom "dynamic") = none) {k v : Term} {rk Ds : List String} {neg : Term}
        (hv : TDA Nd L N n v) (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
        (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N', neg = .map N' → rk = [])
        (na : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
        (hMb : ∀ b, mapLookup X (.atom "map") = some b →
          dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk.length ≤ M)
        (hMo : ∀ b R, mapLookup X (.atom "map") = some b →
          (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
          sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 + Ds.length + rk.length + R.length ≤ M)
        (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) k =
          .ok (splitT (rk.map Term.atom) neg (Ds.map Term.atom))) {T Y e : Term}
        (run : Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) k v (.atom "force") (.atom "true") =
          .ok (.tuple #[T, Y, e])),
        ∃ b, mapLookup X (.atom "map") = some b ∧ MField (TDA Nd L N n) b ∧ DPut Ty (TDen Nd Ty)
          (PutSem (TDen Nd Ty) (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) (rk.map Term.atom) neg
            (Ds.map Term.atom) v) Y := by
      intro X hX sD k v rk Ds neg hv sv ok nr na hMb hMo hk T Y e run
      obtain ⟨r₁, r₂, -, upd₂, ⟨-, rfl, -⟩ | ⟨-, ⟨er, rfl⟩, -⟩ | ⟨Y', T', er, b, -, rfl, -, hb, fb, -, -, -, pY⟩⟩ :=
        g_update_put_oldUG pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hX sD hv sv ok nr na hMb hMo hm hk
      · rw [run] at upd₂; cases upd₂
      · rw [run] at upd₂; simp at upd₂
      · rw [run] at upd₂
        obtain ⟨-, rfl, -⟩ := tuple3_inj (Except.ok.inj upd₂)
        exact ⟨b, hb, fb, pY⟩
    obtain ⟨bL, hbL, fbL, pL⟩ := side hXL sDL hv₁ sv₁ ok₁ nr₁ na₁ hMb₁ hMo₁ hk₁ run₁
    obtain ⟨bR, hbR, fbR, pR⟩ := side hXR sDR hv₂ sv₂ ok₂ nr₂ na₂ hMb₂ hMo₂ hk₂ run₂
    refine ⟨dput_tp sp up mapC pL, dput_tp sp up mapC pR, fun w hw => ?_⟩
    obtain ⟨hn, w', hw', hp⟩ := dput_den sp sp' up tr pL w hw
    exact dput_mem sp' pR hn hw' (put_mono (fun u hu => mfield_sub_of sp sp' up tr hbL hbR (fty fbL) (fty fbR) maps u hu)
      vals ok₁ ok₂ (fun N' e => by rw [nr₂ N' e]; rfl) keys hp)
  all_goals
    first
    | rw [show Term.atom "keep" = modeT Bool.true from rfl] at run₁ run₂
    | rw [show Term.atom "reject" = modeT Bool.false from rfl] at run₁ run₂
    rcases g_update_krBW pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hXL sDL hv₁ vne sv₁ _ ok₁ nr₁ na₁ hMk₁ hm
        hk₁ run₁ with e | ⟨er, e⟩ | ⟨T, YL, er, bL, e, -, hbL, fbL, Dm₁, mDm₁, pL⟩
    · cases e
    · simp at e
    obtain ⟨-, rfl, -⟩ := tuple3_inj e
    rcases g_update_krBW pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hXR sDR hv₂ vne₂ sv₂ _ ok₂ nr₂ na₂ hMk₂ hm
        hk₂ run₂ with e | ⟨er, e⟩ | ⟨T, YR, er, bR, e, -, hbR, fbR, Dm₂, mDm₂, pR⟩
    · cases e
    · simp at e
    obtain ⟨-, rfl, -⟩ := tuple3_inj e
    have pL' : DPut Ty (TDen Nd Ty) _ Y₁ := pL
    have pR' : DPut Ty (TDen Nd Ty) _ Y₂ := pR
    refine ⟨dput_tp sp up mapC pL', dput_tp sp up mapC pR', fun w hw => ?_⟩
    obtain ⟨hn, w', hw', hp⟩ := dput_den sp sp' up tr pL' w hw
    exact dput_mem sp' pR' hn hw' (upd_mono (fun u hu => mfield_sub_of sp sp' up tr hbL hbR (fty fbL) (fty fbR) maps u hu)
      vals vne ok₁ ok₂ nr₂ keys mDm₁ mDm₂ hp)

end

/-- Two successful `map_update/5` of static values at static key types, for `:force`, `:keep` or `:reject`, on static
types with arrows of a group: a smaller map type, smaller keys and a smaller non-empty value give a subtype. -/
theorem g_update_subtypeBW {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {left right sk lk small large : Term} (cl : Canonical left) (cr : Canonical right)
    (csk : Canonical sk) (clk : Canonical lk) (cs : Canonical small) (cg : Canonical large)
    (hl : «arrows_static?/2» left (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hr : «arrows_static?/2» right (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hsk : «arrows_static?/2» sk (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hlk : «arrows_static?/2» lk (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hs : «arrows_static?/2» small (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hg : «arrows_static?/2» large (.tuple #[.integer n, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∀ mode, (mode = .atom "force" ∨ mode = .atom "keep" ∨ mode = .atom "reject") →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) left right = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) sk lk = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) small large = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«empty?/1» (D m) small = .ok (.atom "false") → ∀ T₁ Y₁ e₁ T₂ Y₂ e₂,
      Elixir.Module.Types.Descr.«map_update/5» (D m) left sk small mode (.atom "true") = .ok (.tuple #[T₁, Y₁, e₁]) →
      Elixir.Module.Types.Descr.«map_update/5» (D m) right lk large mode (.atom "true") = .ok (.tuple #[T₂, Y₂, e₂]) →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) Y₁ Y₂ = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_put_setup cn rn [left, right, sk, lk, small, large]
  obtain ⟨tL, stL⟩ := arrows_static_tda cn mt (n + 1) hl cl (hx _ (by simp))
  obtain ⟨tR, stR⟩ := arrows_static_tda cn mt (n + 1) hr cr (hx _ (by simp))
  obtain ⟨tSK, stSK⟩ := arrows_static_tda cn mt n hsk csk (hx _ (by simp))
  obtain ⟨tLK, stLK⟩ := arrows_static_tda cn mt n hlk clk (hx _ (by simp))
  obtain ⟨tS, svS⟩ := arrows_static_tda cn mt n hs cs (hx _ (by simp))
  obtain ⟨tG, svG⟩ := arrows_static_tda cn mt n hg cg (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  obtain ⟨rs₁, neg₁, ds₁, rk₁, ok₁, nr₁, na₁, sk₁⟩ := g_key_splitD pl.pk (tda_mono (Nat.le_succ _) tSK) stSK
    (fun Y e => by subst e; exact static_atom_set hsk)
  obtain ⟨rs₂, neg₂, ds₂, rk₂, ok₂, nr₂, na₂, sk₂⟩ := g_key_splitD pl.pk (tda_mono (Nat.le_succ _) tLK) stLK
    (fun Y e => by subst e; exact static_atom_set hlk)
  obtain ⟨A₁, rfl⟩ := atoms_of ok₁.hrs
  obtain ⟨Ds₁, rfl⟩ := atoms_of fun d md => let ⟨s, _, e⟩ := ok₁.hds d md; ⟨s, e⟩
  obtain ⟨A₂, rfl⟩ := atoms_of ok₂.hrs
  obtain ⟨Ds₂, rfl⟩ := atoms_of fun d md => let ⟨s, _, e⟩ := ok₂.hds d md; ⟨s, e⟩
  have nr₁' : ∀ N', neg₁ = .map N' → A₁ = [] := fun N' e => by have := nr₁ N' e; cases A₁ <;> simp_all
  have nr₂' : ∀ N', neg₂ = .map N' → A₂ = [] := fun N' e => by have := nr₂ N' e; cases A₂ <;> simp_all
  -- Updates of `term()` give no tuple.
  have noTerm : ∀ {k v mode : Term} {rk Ds : List String} {neg : Term},
      (∀ m, K₀ ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) k =
        .ok (splitT (rk.map Term.atom) neg (Ds.map Term.atom))) →
      (v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) →
      (mode = .atom "force" ∨ mode = .atom "keep" ∨ mode = .atom "reject") → ∀ m, K₀ + 1 ≤ m → ∀ T Y e,
      Elixir.Module.Types.Descr.«map_update/5» (D m) (.atom "term") k v mode (.atom "true") ≠
        .ok (.tuple #[T, Y, e]) := by
    intro k v mode rk Ds neg rk' sv hmode m hm T Y e run
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hk := rk' m' (by omega)
    rcases sv with rfl | ⟨Z, rfl, sZ⟩
    · rcases hmode with rfl | rfl | rfl <;>
        simp [Elixir.Module.Types.Descr.«map_update/5», Lynx.Term.isMember, Erlang.erlang.«is_boolean/1»,
          Erlang.erlang.«=:=/2», hk, Lynx.Term.getMapKeys, Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
    · rcases hmode with rfl | rfl | rfl <;>
        simp [Elixir.Module.Types.Descr.«map_update/5», Lynx.Term.isMember, Erlang.erlang.«is_boolean/1»,
          Erlang.erlang.«=:=/2», hk, getMapKeys_single, sZ, Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
  rcases stL with rfl | ⟨XL, rfl, sDL⟩
  · exact ⟨K₀ + 1, fun m hm mode hmode _ _ _ _ T₁ Y₁ e₁ _ _ _ run₁ _ =>
      absurd run₁ (noTerm rk₁ svS hmode m hm T₁ Y₁ e₁)⟩
  rcases stR with rfl | ⟨XR, rfl, sDR⟩
  · exact ⟨K₀ + 1, fun m hm mode hmode _ _ _ _ _ _ _ T₂ Y₂ e₂ _ run₂ =>
      absurd run₂ (noTerm rk₂ svG hmode m hm T₂ Y₂ e₂)⟩
  obtain ⟨M₁, hM₁⟩ := dput_bound XL A₁.length
  obtain ⟨M₂, hM₂⟩ := old_boundUG XL A₁ Ds₁ neg₁
  obtain ⟨M₃, hM₃⟩ := kr_boundBW XL A₁ Ds₁ neg₁
  obtain ⟨M₄, hM₄⟩ := dput_bound XR A₂.length
  obtain ⟨M₅, hM₅⟩ := old_boundUG XR A₂ Ds₂ neg₂
  obtain ⟨M₆, hM₆⟩ := kr_boundBW XR A₂ Ds₂ neg₂
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift, obT⟩ :=
    lev (n + 1 + 1) (M₁ + M₂ + M₃ + M₄ + M₅ + M₆)
  have tyS : Ty small := sub (inF (tda_mono (Nat.le_succ _) tS))
  have tyG : Ty large := sub (inF (tda_mono (Nat.le_succ _) tG))
  have tySK : Ty sk := sub (inF (tda_mono (Nat.le_succ _) tSK))
  have tyLK : Ty lk := sub (inF (tda_mono (Nat.le_succ _) tLK))
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 + K₀ + 1, fun m hm mode hmode hLR hKK hSG hne T₁ Y₁ e₁ T₂ Y₂ e₂ run₁ run₂ => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have tyL : Ty (.map XL) := sub (inF tL)
  have tyR : Ty (.map XR) := sub (inF tR)
  rw [sub2_eq, g_sub3T sp' (up tyL) (up tyR) (by omega)] at hLR
  have subM := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hLR))
  rw [sub2_eq, g_sub3T sp tyS tyG (by omega)] at hSG
  have subV := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hSG))
  rw [sub2_eq, g_sub3T sp tySK tyLK (by omega)] at hKK
  have subK := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hKK))
  have keys : ∀ κ, SplitKey (A₁.map Term.atom) neg₁ (Ds₁.map Term.atom) κ →
      SplitKey (A₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ := fun κ h =>
    (sk₂ κ).mpr (gkeyD_mono (fun w hw => (lift (tda_mono (Nat.le_succ _) tLK) w).mpr
      (subK w ((lift (tda_mono (Nat.le_succ _) tSK) w).mp hw))) ((sk₁ κ).mp h))
  have vne : ∃ x, TDen Nd Ty small x := by
    rw [g_empty1T sp tyS (m := m' + 1) (by omega)] at hne
    by_cases h : ∀ w, ¬TDen Nd Ty small w
    · rw [bp_true.mpr h] at hne; simp [boolAtom] at hne
    · exact Classical.byContradiction fun e => h fun w hw => e ⟨w, hw⟩
  obtain ⟨pL, pR, incl⟩ := g_upd_inclBW pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tL sDL tR sDR tS tG svS svG
    ok₁ nr₁' na₁ ok₂ nr₂' na₂
    (fun b hb => by have := hM₁ b hb; omega) (fun b R hb hR => by have := hM₂ b R hb hR; omega)
    (fun b R hb hR => by have := hM₃ b R hb hR; omega)
    (fun b hb => by have := hM₄ b hb; omega) (fun b R hb hR => by have := hM₅ b R hb hR; omega)
    (fun b R hb hR => by have := hM₆ b R hb hR; omega)
    subM keys subV vne hmode (m := m' + 1) (by omega) (rk₁ m' (by omega)) (rk₂ m' (by omega)) run₁ run₂
  rw [sub2_eq, g_sub3T sp' pL pR (by omega), bp_true.mpr incl]
  rfl

/-- Updating at an atom of a key type gives a subtype of updating at the key type, for `:force`, `:keep` or `:reject`
and a non-empty value, on static types with arrows of a group. -/
theorem g_update_withinBW {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map key value : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (hmp : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hk : «arrows_static?/2» key (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (s : String) :
    ∃ B, ∀ m, B ≤ m → ∀ mode, (mode = .atom "force" ∨ mode = .atom "keep" ∨ mode = .atom "reject") →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) (atomT s) key = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") → ∀ T₁ Y₁ e₁ T₂ Y₂ e₂,
      Elixir.Module.Types.Descr.«map_update/5» (D m) map (atomT s) value mode (.atom "true") =
        .ok (.tuple #[T₁, Y₁, e₁]) →
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key value mode (.atom "true") = .ok (.tuple #[T₂, Y₂, e₂]) →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) Y₁ Y₂ = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_put_setup cn rn [map, key, value]
  obtain ⟨tM, stM⟩ := arrows_static_tda cn mt (n + 1) hmp cm (hx _ (by simp))
  obtain ⟨tK, stK⟩ := arrows_static_tda cn mt n hk ck (hx _ (by simp))
  obtain ⟨tV, svV⟩ := arrows_static_tda cn mt n hv cv (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  obtain ⟨rs, neg, ds, rk, ok, nr, na, sk⟩ := g_key_splitD pl.pk (tda_mono (Nat.le_succ _) tK) stK
    (fun Y e => by subst e; exact static_atom_set hk)
  obtain ⟨A₂, rfl⟩ := atoms_of ok.hrs
  obtain ⟨Ds₂, rfl⟩ := atoms_of fun d md => let ⟨s, _, e⟩ := ok.hds d md; ⟨s, e⟩
  have nr' : ∀ N', neg = .map N' → A₂ = [] := fun N' e => by have := nr N' e; cases A₂ <;> simp_all
  have ok₁ : SplitOk ([s].map Term.atom) (.atom "nil") (([] : List String).map Term.atom) :=
    ⟨by simp, Or.inl rfl, by simp, by simp⟩
  have rk₁ : ∀ m, Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) (atomT s) =
      .ok (splitT ([s].map Term.atom) (.atom "nil") (([] : List String).map Term.atom)) := fun m => by
    rw [split_one]; rfl
  -- Updates of `term()` give no tuple.
  have noTerm : ∀ {k mode : Term} {rk' Ds : List String} {neg' : Term},
      (∀ m, Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) k =
        .ok (splitT (rk'.map Term.atom) neg' (Ds.map Term.atom))) →
      (mode = .atom "force" ∨ mode = .atom "keep" ∨ mode = .atom "reject") → ∀ m T Y e,
      Elixir.Module.Types.Descr.«map_update/5» (D (m + 1)) (.atom "term") k value mode (.atom "true") ≠
        .ok (.tuple #[T, Y, e]) := by
    intro k mode rk' Ds neg' hk' hmode m T Y e run
    have hk := hk' m
    rcases svV with rfl | ⟨Z, rfl, sZ⟩
    · rcases hmode with rfl | rfl | rfl <;>
        simp [Elixir.Module.Types.Descr.«map_update/5», Lynx.Term.isMember, Erlang.erlang.«is_boolean/1»,
          Erlang.erlang.«=:=/2», hk, Lynx.Term.getMapKeys, Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
    · rcases hmode with rfl | rfl | rfl <;>
        simp [Elixir.Module.Types.Descr.«map_update/5», Lynx.Term.isMember, Erlang.erlang.«is_boolean/1»,
          Erlang.erlang.«=:=/2», hk, getMapKeys_single, sZ, Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
  rcases stM with rfl | ⟨X, rfl, sD⟩
  · refine ⟨1, fun m hm mode hmode _ _ T₁ Y₁ e₁ _ _ _ run₁ _ => ?_⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact absurd run₁ (noTerm rk₁ hmode m' T₁ Y₁ e₁)
  obtain ⟨M₁, hM₁⟩ := dput_bound X [s].length
  obtain ⟨M₂, hM₂⟩ := old_boundUG X [s] [] (.atom "nil")
  obtain ⟨M₃, hM₃⟩ := kr_boundBW X [s] [] (.atom "nil")
  obtain ⟨M₄, hM₄⟩ := dput_bound X A₂.length
  obtain ⟨M₅, hM₅⟩ := old_boundUG X A₂ Ds₂ neg
  obtain ⟨M₆, hM₆⟩ := kr_boundBW X A₂ Ds₂ neg
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift, obT⟩ :=
    lev (n + 1 + 1) (M₁ + M₂ + M₃ + M₄ + M₅ + M₆)
  have tyV : Ty value := sub (inF (tda_mono (Nat.le_succ _) tV))
  -- The atom type, a type of the group holding the atom.
  have hA : HashD N (· ∈ L) (atomT s) := by
    unfold atomT
    refine .map _ (fun e me => ?_) (fun e me => ?_) (fun e me i hi => ?_)
    · simp at me; subst me; exact .atom _
    · simp at me; subst me
      refine .tuple _ (fun x mx => ?_) (fun h a b c d e => by simp at e) (fun k x y e => by simp at e)
      simp at mx
      rcases mx with rfl | rfl
      · exact .atom _
      · exact .map _ (fun e me => by simp at me; subst me; exact .atom _)
          (fun e me => by simp at me; subst me; exact .nil) (fun e me i hi => by simp at me; subst me; cases hi)
    · simp at me; subst me; cases hi
  have tA : TDA Nd L N (n + 1 + 1) (atomT s) :=
    single_tdaT (j := n + 1) (Or.inr (Or.inl ⟨rfl, ⟨Bool.true, _, rfl, by simp [Lynx.Sets.elements?]⟩, .atom s,
      by simp [amemV, mapLookup]⟩)) (by unfold atomT at hA; cases hA with | map _ h₁ h₂ _ => exact h₂ (.atom "atom", .tuple #[.atom "union", .map [(.atom s, .nil)]]) (by simp))
  have tyA : Ty (atomT s) := sub (inF tA)
  have tyK : Ty key := sub (inF (tda_mono (Nat.le_succ _) tK))
  have inA : TDen Nd Ty (atomT s) ⟨.atm (.atom s), wf_atm _⟩ :=
    (lift tA _).mp ((gden_atmKG pl.pk (.atom s)).mpr (by simp [amemV, mapLookup]))
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 + K₀ + 1, fun m hm mode hmode hsub hne T₁ Y₁ e₁ T₂ Y₂ e₂ run₁ run₂ => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [sub2_eq, g_sub3T sp tyA tyK (by omega)] at hsub
  have subA := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hsub))
  have keyA : SplitKey (A₂.map Term.atom) neg (Ds₂.map Term.atom) (.atom s) :=
    (sk _).mpr ((lift (tda_mono (Nat.le_succ _) tK) _).mpr (subA _ inA))
  have keys : ∀ κ, SplitKey ([s].map Term.atom) (.atom "nil") (([] : List String).map Term.atom) κ →
      SplitKey (A₂.map Term.atom) neg (Ds₂.map Term.atom) κ := by
    intro κ h
    cases κ with
    | atom s' =>
      rcases h with h | ⟨N', e, -⟩
      · simp at h; subst h; exact keyA
      · cases e
    | dom k i => simp [SplitKey] at h
  have vne : ∃ x, TDen Nd Ty value x := by
    rw [g_empty1T sp tyV (m := m' + 1) (by omega)] at hne
    by_cases h : ∀ w, ¬TDen Nd Ty value w
    · rw [bp_true.mpr h] at hne; simp [boolAtom] at hne
    · exact Classical.byContradiction fun e => h fun w hw => e ⟨w, hw⟩
  obtain ⟨pL, pR, incl⟩ := g_upd_inclBW pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tM sD tM sD tV tV svV svV
    ok₁ (fun N' e => by cases e) (fun N' e => by cases e) ok nr' na
    (fun b hb => by have := hM₁ b hb; omega) (fun b R hb hR => by have := hM₂ b R hb hR; omega)
    (fun b R hb hR => by have := hM₃ b R hb hR; omega)
    (fun b hb => by have := hM₄ b hb; omega) (fun b R hb hR => by have := hM₅ b R hb hR; omega)
    (fun b R hb hR => by have := hM₆ b R hb hR; omega)
    (fun w h => h) keys (fun x h => h) vne hmode (m := m' + 1) (by omega) (rk₁ m') (rk m' (by omega)) run₁ run₂
  rw [sub2_eq, g_sub3T sp' pL pR (by omega), bp_true.mpr incl]
  rfl

end Elixir.STTDescrProofsTest.Nest
