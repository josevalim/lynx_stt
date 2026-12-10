module

public import Erlang.program
public import RecGroupGPutF

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_put_upper_static_key` for every recursive group (`g_put_upper_static_keyGP`). -/

theorem canon_nilGP : Canonical (.map []) := .map [] List.Pairwise.nil (by simp) (by simp)

theorem eq_reflGP (d : Dispatcher) (u : Term) :
    Elixir.Module.Types.Descr.«equal?/2» d u u = .ok (.atom "true") := by
  simp [Elixir.Module.Types.Descr.«equal?/2», Lynx.Except.orElse, Erlang.erlang.«==/2», Term.true]

/-- The static put at the upper bounds: on the top type `:badmap`, otherwise the update on the static map type. -/
theorem upper_put_caseGP {m : Nat} {Dy key v : Term} {rs : List Term} {neg : Term} {ds : List Term} {u : Term}
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok (splitT rs neg ds))
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (shD : Dy = .atom "term" ∨ ∃ B, Dy = .map B ∧ mapLookup B (.atom "dynamic") = none)
    (stat : ∀ B, Dy = .map B → ∃ r, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B)
      (splitT rs neg ds) (forceOp v) (.atom "false") = .ok r ∧ (r = .atom "badmap" ∨ ∃ Y,
        putRes r = .ok (.tuple #[.atom "ok", Y]) ∧ Elixir.Module.Types.Descr.«equal?/2» (D m) u Y = .ok (.atom "true"))) :
    ∃ r, Elixir.Module.Types.Descr.«map_put/3» (D m) Dy key v = .ok r ∧
      (r = .atom "badmap" ∨ ∃ Y, r = .tuple #[.atom "ok", Y] ∧
        Elixir.Module.Types.Descr.«equal?/2» (D m) u Y = .ok (.atom "true")) := by
  rcases shD with rfl | ⟨B, rfl, -⟩
  · exact ⟨_, by simp [Elixir.Module.Types.Descr.«map_put/3»], Or.inl rfl⟩
  obtain ⟨r, rr, h⟩ := stat B rfl
  have ps := put_static_value (X := B) hk sv
  rw [rr] at ps
  rcases h with rfl | ⟨Y, hY, eq⟩
  · exact ⟨_, by rw [ps]; simp [putRes], Or.inl rfl⟩
  · exact ⟨_, by rw [ps]; exact hY, Or.inr ⟨Y, rfl, eq⟩⟩

/-- Putting a gradual value: the put of its dynamic part into the type holding the map type's upper bound as dynamic
part, whose upper bound is the put at the upper bounds. -/
theorem g_put_upper_gvalGP {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {X Zv : List (Term × Term)} {Dv key : Term} (hZ : mapLookup Zv (.atom "dynamic") = some Dv)
    (cDv : Canonical Dv) (hDv : «arrows_static?/2» Dv (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (svD : Dv = .atom "term" ∨ ∃ Z, Dv = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (cS : Canonical (.map (rmDyn X)))
    (hS : «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (cY : Canonical (upper (.map X)))
    (hY : «arrows_static?/2» (upper (.map X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (shY : upper (.map X) = .atom "term" ∨ ∃ B, upper (.map X) = .map B ∧ mapLookup B (.atom "dynamic") = none)
    (ck : Canonical key) (hk : «arrows_static?/2» key (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∃ res, Elixir.Module.Types.Descr.«map_put/3» (D m) (.map X) key (.map Zv) = .ok res ∧
      (res = .atom "badmap" ∨ ∃ R, res = .tuple #[.atom "ok", R] ∧ UpperOkGP m (.map X) key (.map Zv) R) := by
  have hD' : mapLookup (dynG X) (.atom "dynamic") = some (upper (.map X)) := by simp [dynG, mapLookup, upper]
  have e0 : rmDyn (dynG X) = [] := by simp [dynG, rmDyn]
  have cS' : Canonical (.map (rmDyn (dynG X))) := by rw [e0]; exact canon_nilGP
  obtain ⟨B, rs, neg, ds, rk, run⟩ := g_gput_upper_runGP cn rn d hD' cS' cY ck cDv (Or.inl e0) hY (Or.inl e0) hk hDv
    [rmDyn X] (by simpa using cS) (by simpa using hS)
  have ubX : ∀ dd, Elixir.Module.Types.Descr.«upper_bound/1» dd (.map X) = .ok (upper (.map X)) := fun dd =>
    upper_bound_run (Or.inr ⟨X, rfl, fun Dy h => by
      have e : upper (.map X) = Dy := upper_dyn h
      rw [e] at shY
      rcases shY with rfl | ⟨B, rfl, -⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨B, rfl⟩⟩)
  refine ⟨B, fun m hm => ?_⟩
  obtain ⟨mos, res, rres, hres⟩ := run m hm
  obtain ⟨b, mo⟩ := mos (rmDyn X) (by simp)
  cases b
  · exact ⟨_, put_gradual_value_bad (rk m hm) hZ mo, Or.inl rfl⟩
  have pv := put_gradual_value (rk m hm) hZ mo
  rw [rres] at pv
  rcases hres with rfl | ⟨R, u, hR, hu, stat⟩
  · exact ⟨_, by rw [pv]; simp [putRes], Or.inl rfl⟩
  obtain ⟨r, rr, hr⟩ := upper_put_caseGP (rk m hm) svD shY stat
  exact ⟨_, by rw [pv]; exact hR, Or.inr ⟨R, rfl, u, _, Dv, r, hu, ubX _, ub_dynGP hZ svD _, rr, hr⟩⟩

/-- On gradual map types of a group, the upper bound of putting at a static key type is the put at the upper
bounds. -/
theorem g_put_upper_static_keyGP {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key value : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hk : «arrows_static?/2» key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (hGv : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) value (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∃ res, Elixir.Module.Types.Descr.«map_put/3» (D m) map key value = .ok res ∧
      (res = .atom "badmap" ∨ ∃ R, res = .tuple #[.atom "ok", R] ∧ UpperOkGP m map key value R) := by
  obtain ⟨BG, hG'⟩ := hG
  obtain ⟨BV, hGv'⟩ := hGv
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, -⟩ := recursive_group_pkgL cn rn [map, value]
  rcases gradual_casesGP cn mt₀ cv (hx₀ _ (by simp)) hGv' with ⟨hvs, sv⟩ |
    ⟨Zv, Dv, rfl, hZ, -, cDv, -, hDv, -⟩
  · rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, hI⟩
    · -- A static map type and a static value: the put is static.
      rcases sm with rfl | ⟨X, rfl, sX⟩
      · exact ⟨0, fun m _ => ⟨_, by simp [Elixir.Module.Types.Descr.«map_put/3»], Or.inl rfl⟩⟩
      obtain ⟨B₀, rs, neg, ds, -, -, -, none | ⟨Nd, L, N, J, X', Y, e, rr, po⟩⟩ :=
        g_dput_setupPK cn rn d cm ck cv hs hk hvs
      · exact ⟨B₀, fun m hm => ⟨_, none m hm, Or.inl rfl⟩⟩
      cases e
      exact ⟨B₀, fun m hm => ⟨_, rr m hm, Or.inr ⟨_, rfl, .map Y, .map X, value, _,
        ub_staticGP (Or.inr ⟨Y, rfl, po.sDY⟩) _, ub_staticGP (Or.inr ⟨X, rfl, sX⟩) _, ub_staticGP sv _, rr m hm,
        Or.inr ⟨_, rfl, eq_reflGP _ _⟩⟩⟩⟩
    · -- A gradual map type and a static value.
      have shD := (arrows_static_tda cn mt₀ (d + 1) hDy cDy (hashD_of_lookup (hx₀ _ (by simp)) hD)).2
      obtain ⟨B, rs, neg, ds, rk, run⟩ := g_gput_upper_runGP cn rn d hD cS cDy ck cv (Or.inr hS) hDy
        (Or.inr ⟨BG, hI⟩) hk hvs [] (by simp) (by simp)
      refine ⟨B, fun m hm => ?_⟩
      obtain ⟨-, res, rres, hres⟩ := run m hm
      have pv := put_static_value (X := X) (rk m hm) sv
      rw [rres] at pv
      rcases hres with rfl | ⟨R, u, hR, hu, stat⟩
      · exact ⟨_, by rw [pv]; simp [putRes], Or.inl rfl⟩
      obtain ⟨r, rr, hr⟩ := upper_put_caseGP (rk m hm) sv shD stat
      exact ⟨_, by rw [pv]; exact hR, Or.inr ⟨R, rfl, u, Dy, value, r, hu, ub_dynGP hD shD _, ub_staticGP sv _, rr, hr⟩⟩
  -- A gradual value.
  have svD := (arrows_static_tda cn mt₀ d hDv cDv (hashD_of_lookup (hx₀ _ (by simp)) hZ)).2
  rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, -⟩
  · rcases sm with rfl | ⟨X, rfl, sX⟩
    · exact ⟨0, fun m _ => ⟨_, by simp [Elixir.Module.Types.Descr.«map_put/3»], Or.inl rfl⟩⟩
    have uX : upper (.map X) = .map X := upper_static sX
    have rX : rmDyn X = X := rmDyn_static sX
    exact g_put_upper_gvalGP cn rn d hZ cDv hDv svD (by rw [rX]; exact cm) (by rw [rX]; exact hs)
      (by rw [uX]; exact cm) (by rw [uX]; exact hs) (by rw [uX]; exact Or.inr ⟨X, rfl, sX⟩) ck hk
  · have uX : upper (.map X) = Dy := upper_dyn hD
    have shD := (arrows_static_tda cn mt₀ (d + 1) hDy cDy (hashD_of_lookup (hx₀ _ (by simp)) hD)).2
    exact g_put_upper_gvalGP cn rn d hZ cDv hDv svD cS hS (by rw [uX]; exact cDy) (by rw [uX]; exact hDy)
      (by rw [uX]; exact shD) ck hk

end Elixir.STTDescrProofsTest.Nest
