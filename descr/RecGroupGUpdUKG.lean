module

public import Erlang.program
public import RecGroupGUpdUKF

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_gradual_upper` for `:keep` and `:reject` (`g_update_gradual_upper_krUK`) and
`map_delete_gradual_upper` (`g_delete_gradual_upperUK`) for every recursive group: the upper bound of updating at a
gradual key type is a subtype of the update at the upper bounds. -/

/-- The upper bound of a type of the laws. -/
theorem ub_lawUK {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) {a : Term}
    {n : Nat} (ca : Canonical a)
    (hB : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) a (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (dd : Dispatcher) : Elixir.Module.Types.Descr.«upper_bound/1» dd a = .ok (upper a) := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨Nd, L, N, mt, hx, -⟩ := recursive_group_pkgL cn rn [a]
  exact ub_upperGK cn mt ca (hx _ (by simp)) hB dd

theorem modeT_casesUK (keep : Bool) :
    modeT keep = .atom "force" ∨ modeT keep = .atom "keep" ∨ modeT keep = .atom "reject" := by
  cases keep <;> simp [modeT]

/-- The parts of the type holding the upper bound of a map type as dynamic part. -/
theorem parts_dynGUK {X U : List (Term × Term)} (hU : upper (.map X) = .map U) : PartsUK (dynG X) U :=
  Or.inr ⟨by simpa [dynG, mapLookup, upper] using hU, Or.inl (by simp [dynG, rmDyn])⟩

/-- `map_update_gradual_upper` for `:keep` and `:reject`, for every recursive group. -/
theorem g_update_gradual_upper_krUK {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key value : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (hGv : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) value (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∀ keep, Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") →
      ∀ {T R er T' R' er' : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key value (modeT keep) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      Elixir.Module.Types.Descr.«map_update/5» (D m) (upper map) (upper key) (upper value) (modeT keep)
        (.atom "true") = .ok (.tuple #[T', R', er']) →
      ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) u R' = .ok (.atom "true") := by
  obtain ⟨Bk, s, rs', neg', ds', runK, hs, ok', nr', na'⟩ := gkey_gformUK cn rn d ck hGk
  obtain ⟨rk₂, rfl⟩ := atoms_of ok'.hrs
  obtain ⟨Ds₂, rfl, -⟩ := ds_of ok'.hds
  have nr₂ : ∀ N', neg' = .map N' → rk₂ = [] := fun N' e => by have := nr' N' e; cases rk₂ <;> simp_all
  have fk : ∀ keep, FormsUK s rk₂ Ds₂ neg' (modeS keep) := fun keep => forms_ofUK hs _ (mode_modeS keep)
  obtain ⟨BG, hG'⟩ := hG
  obtain ⟨BV, hGv'⟩ := hGv
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, -⟩ := recursive_group_pkgL cn rn [map, value, key]
  -- Updating a map type with parts held by `U`.
  have fin : ∀ {X U : List (Term × Term)} {v : Term}, PartsUK X U → Canonical (.map (rmDyn X)) →
      Canonical (.map U) → (rmDyn X = [] ∨
        «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")) →
      «arrows_static?/2» (.map U) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      Canonical v → «arrows_static?/2» v (.tuple #[.integer d, node]) = .ok (.atom "true") →
      ∃ B, ∀ m, B ≤ m → ∀ keep, Elixir.Module.Types.Descr.«empty?/1» (D m) v = .ok (.atom "false") →
        ∀ {T R er T' R' er' : Term},
        Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (keepOp v keep) (.atom "true") =
          .ok (.tuple #[T, R, er]) →
        Elixir.Module.Types.Descr.«map_update/5» (D m) (.map U) (upper key) v (modeT keep) (.atom "true") =
          .ok (.tuple #[T', R', er']) →
        ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
          Elixir.Module.Types.Descr.«subtype?/2» (D m) u R' = .ok (.atom "true") := by
    intro X U v hP cS cU hS hU cv' hv
    obtain ⟨B, h⟩ := g_gupd_kr_midUK cn rn d hP cS cU hS hU cv' hv ok' nr₂ na' fk
    exact ⟨Bk + B, fun m hm keep hne T R er T' R' er' run runU =>
      h m (by omega) (runK m (by omega)).2 keep hne run runU⟩
  -- Updating `term()` gives no tuple.
  have noTerm : ∀ {k v : Term} {s' : Term} {m : Nat},
      Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) k = .ok s' →
      (v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) → ∀ keep {T R er : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) (.atom "term") k v (modeT keep) (.atom "true") ≠
        .ok (.tuple #[T, R, er]) := by
    intro k v s' m hk sv keep T R er run
    rw [upd5_val _ hk (modeT_casesUK keep) sv] at run
    simp [Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
  rcases gradual_casesGP cn mt₀ cv (hx₀ _ (by simp)) hGv' with ⟨hvs, sv⟩ | ⟨Zv, Dv, rfl, hZ, -, cDv, -, hDv, -⟩
  · -- A static value.
    have uv : upper value = value := by
      rcases sv with rfl | ⟨Z, rfl, sZ⟩
      · rfl
      · exact upper_static sZ
    rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, hI⟩
    · rcases sm with rfl | ⟨X, rfl, sX⟩
      · exact ⟨Bk, fun m hm keep _ T R er T' R' er' run _ =>
          absurd run (noTerm (runK m hm).1 sv keep)⟩
      obtain ⟨B, h⟩ := fin (Or.inl ⟨sX, rfl⟩) (by rw [rmDyn_static sX]; exact cm) cm
        (Or.inr (by rw [rmDyn_static sX]; exact hs)) hs cv hvs
      refine ⟨Bk + B, fun m hm keep hne T R er T' R' er' run runU => ?_⟩
      rw [upd5_val _ (runK m (by omega)).1 (modeT_casesUK keep) sv] at run
      rw [upper_static sX, uv] at runU
      exact h m (by omega) keep hne (by rw [keepOp_cOp]; exact run) runU
    · have shD := (arrows_static_tda cn mt₀ (d + 1) hDy cDy (hashD_of_lookup (hx₀ _ (by simp)) hD)).2
      rcases shD with rfl | ⟨U, rfl, sU⟩
      · exact ⟨Bk, fun m hm keep _ T R er T' R' er' _ runU => by
          rw [upper_dyn hD, uv] at runU
          exact (noTerm (runK m hm).2 sv keep runU).elim⟩
      obtain ⟨B, h⟩ := fin (Or.inr ⟨hD, Or.inr ⟨BG, hI⟩⟩) cS cDy (Or.inr hS) hDy cv hvs
      refine ⟨Bk + B, fun m hm keep hne T R er T' R' er' run runU => ?_⟩
      rw [upd5_val _ (runK m (by omega)).1 (modeT_casesUK keep) sv] at run
      rw [upper_dyn hD, uv] at runU
      exact h m (by omega) keep hne (by rw [keepOp_cOp]; exact run) runU
  · -- A gradual value: its dynamic part updates the type holding the map type's upper bound as dynamic part.
    have sDv := (arrows_static_tda cn mt₀ d hDv cDv (hashD_of_lookup (hx₀ _ (by simp)) hZ)).2
    have uv : upper (.map Zv) = Dv := upper_dyn hZ
    have gmap : ∀ {X U : List (Term × Term)}, upper (.map X) = .map U → Canonical (.map U) →
        «arrows_static?/2» (.map U) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
        Canonical (.map (rmDyn X)) →
        «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
        ∃ B, ∀ m, B ≤ m → ∀ keep, Elixir.Module.Types.Descr.«empty?/1» (D m) (.map Zv) = .ok (.atom "false") →
          ∀ {T R er T' R' er' : Term},
          Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key (.map Zv) (modeT keep) (.atom "true") =
            .ok (.tuple #[T, R, er]) →
          Elixir.Module.Types.Descr.«map_update/5» (D m) (.map U) (upper key) Dv (modeT keep) (.atom "true") =
            .ok (.tuple #[T', R', er']) →
          ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
            Elixir.Module.Types.Descr.«subtype?/2» (D m) u R' = .ok (.atom "true") := by
      intro X U hU cU hUs cS hS
      obtain ⟨Nd₁, L₁, N₁, mt₁, hx₁, pkL₁⟩ := recursive_group_pkgL cn rn [.map (rmDyn X)]
      have tS := (arrows_static_tda cn mt₁ (d + 1) hS cS (hx₁ _ (by simp))).1
      obtain ⟨KJ, plJ⟩ := pkL₁ (d + 1)
      have e0 : rmDyn (dynG X) = [] := by simp [dynG, rmDyn]
      obtain ⟨B, h⟩ := fin (parts_dynGUK hU) (by rw [e0]; exact canon_nilGP) cU (Or.inl e0) hUs cDv hDv
      refine ⟨Bk + B + KJ, fun m hm keep hne T R er T' R' er' run runU => ?_⟩
      obtain ⟨b, mo⟩ := map_onlyGP plJ tS (m := m) (by omega)
      cases b
      · rw [upd5_gval_bad X (runK m (by omega)).1 (modeT_casesUK keep) hZ mo] at run; cases run
      rw [upd5_gval X (runK m (by omega)).1 (modeT_casesUK keep) hZ mo] at run
      rw [empty_gval hZ sDv m] at hne
      exact h m (by omega) keep hne (by rw [keepOp_cOp]; exact run) runU
    rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, -⟩
    · rcases sm with rfl | ⟨X, rfl, sX⟩
      · exact ⟨Bk, fun m hm keep _ T R er T' R' er' _ runU => by
          rw [uv] at runU
          exact (noTerm (runK m hm).2 sDv keep runU).elim⟩
      obtain ⟨B, h⟩ := gmap (upper_static sX) cm hs (by rw [rmDyn_static sX]; exact cm) (by rw [rmDyn_static sX]; exact hs)
      exact ⟨B, fun m hm keep hne T R er T' R' er' run runU => h m hm keep hne run
        (by rw [upper_static sX, uv] at runU; exact runU)⟩
    · have shD := (arrows_static_tda cn mt₀ (d + 1) hDy cDy (hashD_of_lookup (hx₀ _ (by simp)) hD)).2
      rcases shD with rfl | ⟨U, rfl, sU⟩
      · exact ⟨Bk, fun m hm keep _ T R er T' R' er' _ runU => by
          rw [upper_dyn hD, uv] at runU
          exact (noTerm (runK m hm).2 sDv keep runU).elim⟩
      obtain ⟨B, h⟩ := gmap (upper_dyn hD) cDy hDy cS hS
      exact ⟨B, fun m hm keep hne T R er T' R' er' run runU => h m hm keep hne run
        (by rw [upper_dyn hD, uv] at runU; exact runU)⟩

/-- `map_delete_gradual_upper` for every recursive group. -/
theorem g_delete_gradual_upperUK {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key : Term} (cm : Canonical map) (ck : Canonical key)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∀ md, Mode md → ∀ {T R er T' R' er' : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key (.atom "delete") (.atom md) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      Elixir.Module.Types.Descr.«map_update/5» (D m) (upper map) (upper key) (.atom "delete") (.atom md)
        (.atom "true") = .ok (.tuple #[T', R', er']) →
      ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) u R' = .ok (.atom "true") := by
  obtain ⟨Bk, s, rs', neg', ds', runK, hs, ok', nr', na'⟩ := gkey_gformUK cn rn d ck hGk
  obtain ⟨rk₂, rfl⟩ := atoms_of ok'.hrs
  obtain ⟨Ds₂, rfl, -⟩ := ds_of ok'.hds
  have nr₂ : ∀ N', neg' = .map N' → rk₂ = [] := fun N' e => by have := nr' N' e; cases rk₂ <;> simp_all
  have fk : ∀ md, Mode md → FormsUK s rk₂ Ds₂ neg' md := fun md hmd => forms_ofUK hs md hmd
  obtain ⟨BG, hG'⟩ := hG
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, -⟩ := recursive_group_pkgL cn rn [map, key]
  have fin : ∀ {X U : List (Term × Term)}, PartsUK X U → Canonical (.map (rmDyn X)) →
      Canonical (.map U) → (rmDyn X = [] ∨
        «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")) →
      «arrows_static?/2» (.map U) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      ∃ B, ∀ m, B ≤ m → ∀ md, Mode md → ∀ {T R er T' R' er' : Term},
        Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key (.atom "delete") (.atom md) (.atom "true") =
          .ok (.tuple #[T, R, er]) →
        Elixir.Module.Types.Descr.«map_update/5» (D m) (.map U) (upper key) (.atom "delete") (.atom md)
          (.atom "true") = .ok (.tuple #[T', R', er']) →
        ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
          Elixir.Module.Types.Descr.«subtype?/2» (D m) u R' = .ok (.atom "true") := by
    intro X U hP cS cU hS hU
    obtain ⟨B, h⟩ := g_gupd_del_midUK cn rn d hP cS cU hS hU ok' nr₂ na' fk
    refine ⟨Bk + B, fun m hm md hmd T R er T' R' er' run runU => ?_⟩
    rw [upd5_del _ (runK m (by omega)).1 hmd] at run
    exact h m (by omega) (runK m (by omega)).2 md hmd run runU
  have noTerm : ∀ {k s' : Term} {m : Nat},
      Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) k = .ok s' → ∀ md, Mode md → ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) (.atom "term") k (.atom "delete") (.atom md) (.atom "true") ≠
        .ok (.tuple #[T, R, er]) := by
    intro k s' m hk md hmd T R er run
    rw [upd5_del _ hk hmd] at run
    simp [Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
  rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, hI⟩
  · rcases sm with rfl | ⟨X, rfl, sX⟩
    · exact ⟨Bk, fun m hm md hmd T R er T' R' er' run _ => absurd run (noTerm (runK m hm).1 md hmd)⟩
    obtain ⟨B, h⟩ := fin (Or.inl ⟨sX, rfl⟩) (by rw [rmDyn_static sX]; exact cm) cm
      (Or.inr (by rw [rmDyn_static sX]; exact hs)) hs
    exact ⟨B, fun m hm md hmd T R er T' R' er' run runU => h m hm md hmd run
      (by rw [upper_static sX] at runU; exact runU)⟩
  · have shD := (arrows_static_tda cn mt₀ (d + 1) hDy cDy (hashD_of_lookup (hx₀ _ (by simp)) hD)).2
    rcases shD with rfl | ⟨U, rfl, sU⟩
    · exact ⟨Bk, fun m hm md hmd T R er T' R' er' _ runU => by
        rw [upper_dyn hD] at runU
        exact (noTerm (runK m hm).2 md hmd runU).elim⟩
    obtain ⟨B, h⟩ := fin (Or.inr ⟨hD, Or.inr ⟨BG, hI⟩⟩) cS cDy (Or.inr hS) hDy
    exact ⟨B, fun m hm md hmd T R er T' R' er' run runU => h m hm md hmd run
      (by rw [upper_dyn hD] at runU; exact runU)⟩

end Elixir.STTDescrProofsTest.Nest
