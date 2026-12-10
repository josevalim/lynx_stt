module

public import Erlang.program
public import RecGroupGKeyH

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_put_gradual_upper` for every recursive group: the upper bound of a put at a gradual key type is a subtype of
the put at the upper bounds (`g_put_gradual_upperGK`). -/

/-- The static put at the upper bounds: on the top type `:badmap`, otherwise the update on the static map type. -/
theorem upper_put_case2GK {m : Nat} {Dy key v : Term} {rs : List Term} {neg : Term} {ds : List Term} {u : Term}
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok (splitT rs neg ds))
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (shD : Dy = .atom "term" ∨ ∃ B, Dy = .map B ∧ mapLookup B (.atom "dynamic") = none)
    (stat : ∀ B, Dy = .map B → ∃ r, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B)
      (splitT rs neg ds) (forceOp v) (.atom "false") = .ok r ∧ (r = .atom "badmap" ∨ ∃ Y,
        putRes r = .ok (.tuple #[.atom "ok", Y]) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) u Y = .ok (.atom "true"))) :
    ∃ r, Elixir.Module.Types.Descr.«map_put/3» (D m) Dy key v = .ok r ∧
      (r = .atom "badmap" ∨ ∃ Y, r = .tuple #[.atom "ok", Y] ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) u Y = .ok (.atom "true")) := by
  rcases shD with rfl | ⟨B, rfl, -⟩
  · exact ⟨_, by simp [Elixir.Module.Types.Descr.«map_put/3»], Or.inl rfl⟩
  obtain ⟨r, rr, h⟩ := stat B rfl
  have ps := put_static_value (X := B) hk sv
  rw [rr] at ps
  rcases h with rfl | ⟨Y, hY, eq⟩
  · exact ⟨_, by rw [ps]; simp [putRes], Or.inl rfl⟩
  · exact ⟨_, by rw [ps]; exact hY, Or.inr ⟨Y, rfl, eq⟩⟩

/-- The upper bound of a type of the laws, gradual from a bound on. -/
theorem ub_upperGK {node : Term} (cn : Canonical node) {Nd L : List Term} {N : Nat} (mt : node ∈ Nd) {a : Term}
    {n : Nat} (ca : Canonical a) (ha : HashD N (· ∈ L) a) {B : Nat}
    (hB : ∀ m, B ≤ m → «arrows_gradual?/2» (D m) a (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (dd : Dispatcher) : Elixir.Module.Types.Descr.«upper_bound/1» dd a = .ok (upper a) := by
  rcases gradual_casesGP cn mt ca ha hB with ⟨-, sa⟩ | ⟨X, Dy, rfl, hD, -, cDy, -, hDy, -⟩
  · rw [ub_staticGP sa dd]
    rcases sa with rfl | ⟨A, rfl, sA⟩
    · rfl
    · rw [upper_static sA]
  · have sD := (arrows_static_tda cn mt n hDy cDy (hashD_of_lookup ha hD)).2
    rw [ub_dynGP hD sD dd, upper_dyn hD]

/-- The upper bound of a put, and a supertype at the upper bounds. -/
def UpperOk2GK (m : Nat) (map key value R : Term) : Prop :=
  ∃ u um uk uv r, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
    Elixir.Module.Types.Descr.«upper_bound/1» (D m) map = .ok um ∧
    Elixir.Module.Types.Descr.«upper_bound/1» (D m) key = .ok uk ∧
    Elixir.Module.Types.Descr.«upper_bound/1» (D m) value = .ok uv ∧
    Elixir.Module.Types.Descr.«map_put/3» (D m) um uk uv = .ok r ∧
    (r = .atom "badmap" ∨ ∃ Y, r = .tuple #[.atom "ok", Y] ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) u Y = .ok (.atom "true"))

/-- On gradual types of a group, the upper bound of a put is a subtype of the put at the upper bounds. -/
theorem g_put_gradual_upperGK {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key value : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (hGv : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) value (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∃ res, Elixir.Module.Types.Descr.«map_put/3» (D m) map key value = .ok res ∧
      (res = .atom "badmap" ∨ ∃ R, res = .tuple #[.atom "ok", R] ∧ UpperOk2GK m map key value R) := by
  obtain ⟨Bk, s, neg, Ss, r, rs', neg', ds', runK, g, na, g', na', hPm, hPm', hmono⟩ := gkey_pairGK cn rn d ck hGk
  obtain ⟨BG, hG'⟩ := hG
  obtain ⟨BV, hGv'⟩ := hGv
  obtain ⟨BK, hGk'⟩ := hGk
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, -⟩ := recursive_group_pkgL cn rn [map, value, key]
  have ubK : ∀ dd, Elixir.Module.Types.Descr.«upper_bound/1» dd key = .ok (upper key) :=
    ub_upperGK cn mt₀ ck (hx₀ _ (by simp)) hGk'
  rcases gradual_casesGP cn mt₀ cv (hx₀ _ (by simp)) hGv' with ⟨hvs, sv⟩ |
    ⟨Zv, Dv, rfl, hZ, -, cDv, -, hDv, -⟩
  · rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, hI⟩
    · -- A static map type and a static value: both puts are static.
      rcases sm with rfl | ⟨X, rfl, sX⟩
      · exact ⟨0, fun m _ => ⟨_, by simp [Elixir.Module.Types.Descr.«map_put/3»], Or.inl rfl⟩⟩
      obtain ⟨Bd, run⟩ := g_supd_upper2GK cn rn d cm hs cv hvs g na g' na' hPm hPm' hmono
      refine ⟨Bk + Bd, fun m hm => ?_⟩
      obtain ⟨hk₁, hk₂⟩ := runK m (by omega)
      have pv := put_static_value_g (X := X) hk₁ sv
      obtain ⟨r₁, rr₁, h₁⟩ := run m (by omega)
      rw [rr₁] at pv
      rcases h₁ with rfl | ⟨Y₁, u, hY₁, hu, r₂, rr₂, h₂⟩
      · exact ⟨_, by rw [pv]; simp [putRes], Or.inl rfl⟩
      have pv₂ := put_static_value (X := X) hk₂ sv
      rw [rr₂] at pv₂
      rcases h₂ with rfl | ⟨Y₂, hY₂, sub⟩
      · exact ⟨_, by rw [pv]; exact hY₁, Or.inr ⟨Y₁, rfl, u, .map X, upper key, value, .atom "badmap", hu,
          ub_staticGP (Or.inr ⟨X, rfl, sX⟩) _, ubK _, ub_staticGP sv _, by rw [pv₂]; simp [putRes], Or.inl rfl⟩⟩
      · exact ⟨_, by rw [pv]; exact hY₁, Or.inr ⟨Y₁, rfl, u, .map X, upper key, value, _, hu,
          ub_staticGP (Or.inr ⟨X, rfl, sX⟩) _, ubK _, ub_staticGP sv _, by rw [pv₂]; exact hY₂,
          Or.inr ⟨Y₂, rfl, sub⟩⟩⟩
    · -- A gradual map type and a static value.
      have shD := (arrows_static_tda cn mt₀ (d + 1) hDy cDy (hashD_of_lookup (hx₀ _ (by simp)) hD)).2
      obtain ⟨B, run⟩ := g_gput_upper2_runGK cn rn d hD cS cDy cv (Or.inr hS) hDy (Or.inr ⟨BG, hI⟩) hvs g na g' na'
        hPm hPm' hmono [] (by simp) (by simp)
      refine ⟨Bk + B, fun m hm => ?_⟩
      obtain ⟨hk₁, hk₂⟩ := runK m (by omega)
      obtain ⟨-, res, rres, hres⟩ := run m (by omega)
      have pv := put_static_value_g (X := X) hk₁ sv
      rw [rres] at pv
      rcases hres with rfl | ⟨R, u, hR, hu, stat⟩
      · exact ⟨_, by rw [pv]; simp [putRes], Or.inl rfl⟩
      obtain ⟨r, rr, hr⟩ := upper_put_case2GK hk₂ sv shD stat
      exact ⟨_, by rw [pv]; exact hR, Or.inr ⟨R, rfl, u, Dy, upper key, value, r, hu, ub_dynGP hD shD _, ubK _,
        ub_staticGP sv _, rr, hr⟩⟩
  -- A gradual value: its dynamic part is put into the type holding the map type's upper bound as dynamic part.
  have svD := (arrows_static_tda cn mt₀ d hDv cDv (hashD_of_lookup (hx₀ _ (by simp)) hZ)).2
  have main : ∀ {X : List (Term × Term)}, Canonical (.map (rmDyn X)) →
      «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      Canonical (upper (.map X)) →
      «arrows_static?/2» (upper (.map X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      (upper (.map X) = .atom "term" ∨ ∃ B, upper (.map X) = .map B ∧ mapLookup B (.atom "dynamic") = none) →
      ∃ B, ∀ m, B ≤ m → ∃ res, Elixir.Module.Types.Descr.«map_put/3» (D m) (.map X) key (.map Zv) = .ok res ∧
        (res = .atom "badmap" ∨ ∃ R, res = .tuple #[.atom "ok", R] ∧ UpperOk2GK m (.map X) key (.map Zv) R) := by
    intro X cS hS cY hY shY
    have hD' : mapLookup (dynG X) (.atom "dynamic") = some (upper (.map X)) := by simp [dynG, mapLookup, upper]
    have e0 : rmDyn (dynG X) = [] := by simp [dynG, rmDyn]
    have cS' : Canonical (.map (rmDyn (dynG X))) := by rw [e0]; exact canon_nilGP
    obtain ⟨B, run⟩ := g_gput_upper2_runGK cn rn d hD' cS' cY cDv (Or.inl e0) hY (Or.inl e0) hDv g na g' na'
      hPm hPm' hmono [rmDyn X] (by simpa using cS) (by simpa using hS)
    have ubX : ∀ dd, Elixir.Module.Types.Descr.«upper_bound/1» dd (.map X) = .ok (upper (.map X)) := fun dd =>
      upper_bound_run (Or.inr ⟨X, rfl, fun Dy h => by
        have e : upper (.map X) = Dy := upper_dyn h
        rw [e] at shY
        rcases shY with rfl | ⟨B, rfl, -⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨B, rfl⟩⟩)
    refine ⟨Bk + B, fun m hm => ?_⟩
    obtain ⟨hk₁, hk₂⟩ := runK m (by omega)
    obtain ⟨mos, res, rres, hres⟩ := run m (by omega)
    obtain ⟨b, mo⟩ := mos (rmDyn X) (by simp)
    cases b
    · exact ⟨_, put_gradual_value_bad hk₁ hZ mo, Or.inl rfl⟩
    have pv := put_gradual_value_g hk₁ hZ mo
    rw [rres] at pv
    rcases hres with rfl | ⟨R, u, hR, hu, stat⟩
    · exact ⟨_, by rw [pv]; simp [putRes], Or.inl rfl⟩
    obtain ⟨r, rr, hr⟩ := upper_put_case2GK hk₂ svD shY stat
    exact ⟨_, by rw [pv]; exact hR, Or.inr ⟨R, rfl, u, _, upper key, Dv, r, hu, ubX _, ubK _, ub_dynGP hZ svD _, rr,
      hr⟩⟩
  rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, -⟩
  · rcases sm with rfl | ⟨X, rfl, sX⟩
    · exact ⟨0, fun m _ => ⟨_, by simp [Elixir.Module.Types.Descr.«map_put/3»], Or.inl rfl⟩⟩
    have uX : upper (.map X) = .map X := upper_static sX
    have rX : rmDyn X = X := rmDyn_static sX
    exact main (by rw [rX]; exact cm) (by rw [rX]; exact hs) (by rw [uX]; exact cm) (by rw [uX]; exact hs)
      (by rw [uX]; exact Or.inr ⟨X, rfl, sX⟩)
  · have uX : upper (.map X) = Dy := upper_dyn hD
    have shD := (arrows_static_tda cn mt₀ (d + 1) hDy cDy (hashD_of_lookup (hx₀ _ (by simp)) hD)).2
    exact main cS hS (by rw [uX]; exact cDy) (by rw [uX]; exact hDy) (by rw [uX]; exact shD)

end Elixir.STTDescrProofsTest.Nest
