module

public import Erlang.program
public import RecGroupGUpdForceUL

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_gradual_upper` for every recursive group and every mode (`g_update_gradual_upperUL`): `:force` reads
the puts of the second deep invariant of `map_put_gradual_upper` (`g_update_gradual_upper_forceUL`), `:keep` and
`:reject` are `g_update_gradual_upper_krUK`. -/

/-- The forced updates returning the old values at two splits into a static map type: the upper bound of the first is a
subtype of the second. -/
theorem g_supd_upper2_rtUL {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {B : List (Term × Term)} {v : Term} (cB : Canonical (.map B))
    (hB : «arrows_static?/2» (.map B) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (cv : Canonical v) (hv : «arrows_static?/2» v (.tuple #[.integer d, node]) = .ok (.atom "true"))
    {s₁ neg₁ : Term} {r₁ : Nat} {P₁ : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (g₁ : GDnf s₁ neg₁ r₁ P₁) (na₁ : ∀ N', neg₁ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    {s₂ neg₂ : Term} {r₂ : Nat} {P₂ : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (g₂ : GDnf s₂ neg₂ r₂ P₂) (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hPm₁ : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
      P₁ den M₁ v w → P₁ den M₂ v w)
    (hPm₂ : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
      P₂ den M₁ v w → P₂ den M₂ v w)
    (hmono : ∀ {V : Type} (den : Term → V → Prop) M v w, P₁ den M v w → P₂ den M v w)
    (f₁ : FiveUL s₁) (f₂ : FiveUL s₂) :
    ∃ Bd, ∀ m, Bd ≤ m → ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₁ (forceOp v) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧ ∀ {T' R' er' : Term},
        Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₂ (forceOp v) (.atom "true") =
          .ok (.tuple #[T', R', er']) →
        Elixir.Module.Types.Descr.«subtype?/2» (D m) u R' = .ok (.atom "true") := by
  have e0 : rmDyn [(Term.atom "dynamic", Term.map B)] = [] := by simp [rmDyn]
  obtain ⟨B₀, rS₁, rd₁, rS₂, rd₂, -, runD₁, -, runD₂, Nd, L, N, J, Sd₁, fs₁, Sd₂, fs₂, hJ, mt, -, po⟩ :=
    g_gput_setup2GK (X := [(.atom "dynamic", .map B)]) cn rn d (by rw [e0]; exact canon_nilGP) cB cv (Or.inl e0) hB
      (Or.inl e0) hv g₁ na₁ g₂ na₂ hPm₁ hPm₂ hmono []
  obtain ⟨KJ, plJ⟩ := po.one.pkL J
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, -, -, -, -, mono, fT, fN, inF, sub, cg, ops, lift, -⟩ := po.one.lev (J + 1) 1
  have sB : mapLookup B (.atom "dynamic") = none := by
    rcases po.one.shD with e | ⟨B', e, h⟩
    · cases e
    · cases e; exact h
  refine ⟨B₀ + KJ + Kl + K + 2, fun m hm {T R er} run => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  obtain ⟨Yd₁, fd₁, e₁, rfl, tY₁, sY₁⟩ := g_supd_rtUL sB f₁ po.one.dd (runD₁ (k + 2) (by omega)) run
  refine ⟨.map Yd₁, ub_staticGP (Or.inr ⟨Yd₁, rfl, sY₁⟩) _, fun {T' R' er'} run₂ => ?_⟩
  obtain ⟨Yd₂, fd₂, e₂, rfl, tY₂, -⟩ := g_supd_rtUL sB f₂ po.two.dd (runD₂ (k + 2) (by omega)) run₂
  exact subT_trueGK plJ sp mono fT fN inF sub cg ops lift (sub (inF tY₁)) (sub (inF tY₂)) (by omega) fun w hw =>
    (lift tY₂ w).mp (po.inD Yd₁ fd₁ Yd₂ fd₂ e₁ e₂ w ((lift tY₁ w).mpr hw))

/-- The gradual forced update returning the old values at a first split and the static one at a second split on the
dynamic part, at the call depths of a second deep invariant covering the puts and extra static map types, whose
`map_only?/1` runs. -/
theorem g_gupd_upper2_run_rtUL {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {X : List (Term × Term)} {Dy v : Term} (hD : mapLookup X (.atom "dynamic") = some Dy)
    (cS : Canonical (.map (rmDyn X))) (cDy : Canonical Dy) (cv : Canonical v)
    (hS : rmDyn X = [] ∨
      «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hDy : «arrows_static?/2» Dy (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hI : rmDyn X = [] ∨ ∃ B, ∀ m, B ≤ m → (Elixir.Module.Types.Descr.«bare_difference/2» (D m) (.map (rmDyn X)) Dy).bind
      (Elixir.Module.Types.Descr.«empty?/1» (D m)) = .ok (.atom "true"))
    (hv : «arrows_static?/2» v (.tuple #[.integer d, node]) = .ok (.atom "true"))
    {s₁ neg₁ : Term} {r₁ : Nat} {P₁ : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (g₁ : GDnf s₁ neg₁ r₁ P₁) (na₁ : ∀ N', neg₁ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    {s₂ neg₂ : Term} {r₂ : Nat} {P₂ : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (g₂ : GDnf s₂ neg₂ r₂ P₂) (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hPm₁ : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
      P₁ den M₁ v w → P₁ den M₂ v w)
    (hPm₂ : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
      P₂ den M₁ v w → P₂ den M₂ v w)
    (hmono : ∀ {V : Type} (den : Term → V → Prop) M v w, P₁ den M v w → P₂ den M v w)
    (extra : List (List (Term × Term))) (cE : ∀ A ∈ extra, Canonical (.map A))
    (hE : ∀ A ∈ extra, «arrows_static?/2» (.map A) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true")) (f₁ : FiveUL s₁) (f₂ : FiveUL s₂) :
    ∃ B, ∀ m, B ≤ m → (∀ A ∈ extra, ∃ b : Bool, Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map A) =
        .ok (boolAtom b)) ∧
      ∀ {T R er : Term}, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s₁ (forceOp v)
        (.atom "true") = .ok (.tuple #[T, R, er]) →
      ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧ ∀ B, Dy = .map B → ∀ {T' R' er' : Term},
        Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₂ (forceOp v) (.atom "true") =
          .ok (.tuple #[T', R', er']) →
        Elixir.Module.Types.Descr.«subtype?/2» (D m) u R' = .ok (.atom "true") := by
  obtain ⟨B₀, rS₁, rd₁, rS₂, rd₂, runS₁, runD₁, -, runD₂, Nd, L, N, J, Sd₁, fs₁, Sd₂, fs₂, hJ, mt, hxE, po⟩ :=
    g_gput_setup2GK cn rn d cS cDy cv hS hDy hI hv g₁ na₁ g₂ na₂ hPm₁ hPm₂ hmono (extra.map Term.map)
  obtain ⟨KJ, plJ⟩ := po.one.pkL J
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, -, -, -, -, mono, fT, fN, inF, sub, cg, ops, lift, -⟩ := po.one.lev (J + 1) 1
  refine ⟨B₀ + KJ + Kl + K + 3, fun m hm => ⟨fun A mA => ?_, fun {T R er} run => ?_⟩⟩
  · have tA := (arrows_static_tda cn mt (d + 1) (hE A mA) (cE A mA) (hxE _ (List.mem_map_of_mem mA))).1
    exact map_onlyGP plJ (tda_mono (by omega) tA) (m := m) (by omega)
  · exact g_gupd_upper2_rtUL plJ sp mono fT fN inF sub cg ops lift hD po.one.tD po.one.shD po.one.eS po.one.tSd
      po.one.sSd po.one.dd po.two.dd po.inD f₁ f₂ (m := m) (by omega) (runS₁ m (by omega)) (runD₁ m (by omega))
      (runD₂ m (by omega)) run

/-- `map_update_gradual_upper` for `:force`, for every recursive group. -/
theorem g_update_gradual_upper_forceUL {node : Term} (cn : Canonical node)
    (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key value : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (hGv : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) value (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∀ {T R er T' R' er' : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key value (.atom "force") (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      Elixir.Module.Types.Descr.«map_update/5» (D m) (upper map) (upper key) (upper value) (.atom "force")
        (.atom "true") = .ok (.tuple #[T', R', er']) →
      ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) u R' = .ok (.atom "true") := by
  obtain ⟨Bk, s, neg, Ss, r, rs', neg', ds', runK, g, na, g', na', hPm, hPm', hmono⟩ := gkey_pairGK cn rn d ck hGk
  obtain ⟨Bk', s', rs₀, neg₀, ds₀, runK', hs', -⟩ := gkey_gformUK cn rn d ck hGk
  have f₁ : FiveUL s := by
    have e : s = s' := Except.ok.inj ((runK (Bk + Bk') (by omega)).1.symm.trans (runK' (Bk + Bk') (by omega)).1)
    rw [e]; exact five_gformUL hs'
  have f₂ := five_splitTUL rs' neg' ds'
  obtain ⟨BG, hG'⟩ := hG
  obtain ⟨BV, hGv'⟩ := hGv
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, -⟩ := recursive_group_pkgL cn rn [map, value, key]
  have noTerm : ∀ {k v : Term} {s' : Term} {m : Nat},
      Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) k = .ok s' →
      (v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) → ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) (.atom "term") k v (.atom "force") (.atom "true") ≠
        .ok (.tuple #[T, R, er]) := by
    intro k v s' m hk sv T R er run
    rw [upd5_val _ hk (Or.inl rfl) sv] at run
    simp [Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
  rcases gradual_casesGP cn mt₀ cv (hx₀ _ (by simp)) hGv' with ⟨hvs, sv⟩ | ⟨Zv, Dv, rfl, hZ, -, cDv, -, hDv, -⟩
  · have uv : upper value = value := by
      rcases sv with rfl | ⟨Z, rfl, sZ⟩
      · rfl
      · exact upper_static sZ
    rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, hI⟩
    · rcases sm with rfl | ⟨X, rfl, sX⟩
      · exact ⟨Bk, fun m hm {T R er T' R' er'} run _ => absurd run (noTerm (runK m hm).1 sv)⟩
      obtain ⟨Bd, h⟩ := g_supd_upper2_rtUL cn rn d cm hs cv hvs g na g' na' hPm hPm' hmono f₁ f₂
      refine ⟨Bk + Bd, fun m hm {T R er T' R' er'} run runU => ?_⟩
      rw [upd5_val _ (runK m (by omega)).1 (Or.inl rfl) sv] at run
      rw [upper_static sX, uv, upd5_val _ (runK m (by omega)).2 (Or.inl rfl) sv] at runU
      obtain ⟨u, hu, hsub⟩ := h m (by omega) run
      exact ⟨u, hu, hsub runU⟩
    · have shD := (arrows_static_tda cn mt₀ (d + 1) hDy cDy (hashD_of_lookup (hx₀ _ (by simp)) hD)).2
      rcases shD with rfl | ⟨U, rfl, sU⟩
      · exact ⟨Bk, fun m hm T R er T' R' er' _ runU => by
          rw [upper_dyn hD, uv] at runU
          exact (noTerm (runK m hm).2 sv runU).elim⟩
      obtain ⟨B, h⟩ := g_gupd_upper2_run_rtUL cn rn d hD cS cDy cv (Or.inr hS) hDy (Or.inr ⟨BG, hI⟩) hvs g na g' na'
        hPm hPm' hmono [] (by simp) (by simp) f₁ f₂
      refine ⟨Bk + B, fun m hm {T R er T' R' er'} run runU => ?_⟩
      rw [upd5_val _ (runK m (by omega)).1 (Or.inl rfl) sv] at run
      rw [upper_dyn hD, uv, upd5_val _ (runK m (by omega)).2 (Or.inl rfl) sv] at runU
      obtain ⟨u, hu, hsub⟩ := (h m (by omega)).2 run
      exact ⟨u, hu, hsub U rfl runU⟩
  -- A gradual value: its dynamic part updates the type holding the map type's upper bound as dynamic part.
  have svD := (arrows_static_tda cn mt₀ d hDv cDv (hashD_of_lookup (hx₀ _ (by simp)) hZ)).2
  have uv : upper (.map Zv) = Dv := upper_dyn hZ
  have main : ∀ {X : List (Term × Term)}, Canonical (.map (rmDyn X)) →
      «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      Canonical (upper (.map X)) →
      «arrows_static?/2» (upper (.map X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      (upper (.map X) = .atom "term" ∨ ∃ B, upper (.map X) = .map B ∧ mapLookup B (.atom "dynamic") = none) →
      ∃ B, ∀ m, B ≤ m → ∀ {T R er T' R' er' : Term},
        Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key (.map Zv) (.atom "force") (.atom "true") =
          .ok (.tuple #[T, R, er]) →
        Elixir.Module.Types.Descr.«map_update/5» (D m) (upper (.map X)) (upper key) Dv (.atom "force")
          (.atom "true") = .ok (.tuple #[T', R', er']) →
        ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
          Elixir.Module.Types.Descr.«subtype?/2» (D m) u R' = .ok (.atom "true") := by
    intro X cS hS cY hY shY
    have hD' : mapLookup (dynG X) (.atom "dynamic") = some (upper (.map X)) := by simp [dynG, mapLookup, upper]
    have e0 : rmDyn (dynG X) = [] := by simp [dynG, rmDyn]
    have cS' : Canonical (.map (rmDyn (dynG X))) := by rw [e0]; exact canon_nilGP
    obtain ⟨B, h⟩ := g_gupd_upper2_run_rtUL cn rn d hD' cS' cY cDv (Or.inl e0) hY (Or.inl e0) hDv g na g' na'
      hPm hPm' hmono [rmDyn X] (by simpa using cS) (by simpa using hS) f₁ f₂
    refine ⟨Bk + B, fun m hm {T R er T' R' er'} run runU => ?_⟩
    obtain ⟨mos, h'⟩ := h m (by omega)
    obtain ⟨b, mo⟩ := mos (rmDyn X) (by simp)
    cases b
    · rw [upd5_gval_bad X (runK m (by omega)).1 (Or.inl rfl) hZ mo] at run; cases run
    rw [upd5_gval X (runK m (by omega)).1 (Or.inl rfl) hZ mo] at run
    obtain ⟨u, hu, hsub⟩ := h' run
    rcases shY with e | ⟨U, e, -⟩
    · rw [e] at runU; exact (noTerm (runK m (by omega)).2 svD runU).elim
    · rw [e, upd5_val _ (runK m (by omega)).2 (Or.inl rfl) svD] at runU
      exact ⟨u, hu, hsub U e runU⟩
  obtain ⟨B, h⟩ : ∃ B, ∀ m, B ≤ m → ∀ {T R er T' R' er' : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key (.map Zv) (.atom "force") (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      Elixir.Module.Types.Descr.«map_update/5» (D m) (upper map) (upper key) Dv (.atom "force")
        (.atom "true") = .ok (.tuple #[T', R', er']) →
      ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) u R' = .ok (.atom "true") := by
    rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, -⟩
    · rcases sm with rfl | ⟨X, rfl, sX⟩
      · exact ⟨Bk, fun m hm T R er T' R' er' _ runU => (noTerm (runK m hm).2 svD runU).elim⟩
      have uX : upper (.map X) = .map X := upper_static sX
      have rX : rmDyn X = X := rmDyn_static sX
      exact main (by rw [rX]; exact cm) (by rw [rX]; exact hs) (by rw [uX]; exact cm) (by rw [uX]; exact hs)
        (by rw [uX]; exact Or.inr ⟨X, rfl, sX⟩)
    · have uX : upper (.map X) = Dy := upper_dyn hD
      have shD := (arrows_static_tda cn mt₀ (d + 1) hDy cDy (hashD_of_lookup (hx₀ _ (by simp)) hD)).2
      exact main cS hS (by rw [uX]; exact cDy) (by rw [uX]; exact hDy) (by rw [uX]; exact shD)
  exact ⟨B, fun m hm {T R er T' R' er'} run runU => h m hm run (by rw [uv] at runU; exact runU)⟩

/-- `map_update_gradual_upper` for every recursive group and every mode. -/
theorem g_update_gradual_upperUL {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key value : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (hGv : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) value (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∀ md, Mode md → Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") →
      ∀ {T R er T' R' er' : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key value (.atom md) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      Elixir.Module.Types.Descr.«map_update/5» (D m) (upper map) (upper key) (upper value) (.atom md)
        (.atom "true") = .ok (.tuple #[T', R', er']) →
      ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) u R' = .ok (.atom "true") := by
  obtain ⟨B₁, h₁⟩ := g_update_gradual_upper_forceUL cn rn d cm ck cv hG hGk hGv
  obtain ⟨B₂, h₂⟩ := g_update_gradual_upper_krUK cn rn d cm ck cv hG hGk hGv
  refine ⟨B₁ + B₂, fun m hm md hmd hne T R er T' R' er' run runU => ?_⟩
  rcases hmd with rfl | rfl | rfl
  · exact h₁ m (by omega) run runU
  · exact h₂ m (by omega) Bool.true hne run runU
  · exact h₂ m (by omega) Bool.false hne run runU

end Elixir.STTDescrProofsTest.Nest
