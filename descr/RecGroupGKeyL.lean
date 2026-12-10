module

public import Erlang.program
public import RecGroupGKeyK

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_put_upper_key` for every recursive group (`g_put_upper_keyGK`): putting at a gradual key type is a subtype of
putting at its upper bound, which does not give `:badmap` when the first does not. -/

/-- Puts at two splits of keys into a gradual map type, at the call depths of a second deep invariant covering the
updates and extra static map types, whose `map_only?/1` runs. -/
theorem g_gput_sub2_runGK {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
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
      .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → (∀ A ∈ extra, ∃ b : Bool, Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map A) =
        .ok (boolAtom b)) ∧
      ∃ res₁ res₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s₁ (forceOp v)
          (.atom "false") = .ok res₁ ∧
        Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s₂ (forceOp v) (.atom "false") =
          .ok res₂ ∧
        (res₁ = .atom "badmap" ∨ ∃ R₁ R₂, putRes res₁ = .ok (.tuple #[.atom "ok", R₁]) ∧
          putRes res₂ = .ok (.tuple #[.atom "ok", R₂]) ∧
          Elixir.Module.Types.Descr.«subtype?/2» (D m) R₁ R₂ = .ok (.atom "true")) := by
  obtain ⟨B₀, rS₁, rd₁, rS₂, rd₂, runS₁, runD₁, runS₂, runD₂, Nd, L, N, J, Sd₁, fs₁, Sd₂, fs₂, hJ, mt, hxE, po⟩ :=
    g_gput_setup2GK cn rn d cS cDy cv hS hDy hI hv g₁ na₁ g₂ na₂ hPm₁ hPm₂ hmono (extra.map Term.map)
  obtain ⟨KJ, plJ⟩ := po.one.pkL J
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, -, -, -, -, mono, fT, fN, inF, sub, cg, ops, lift, -⟩ := po.one.lev (J + 1) 1
  refine ⟨B₀ + KJ + Kl + K + 2, fun m hm => ⟨fun A mA => ?_, ?_⟩⟩
  · have tA := (arrows_static_tda cn mt (d + 1) (hE A mA) (cE A mA) (hxE _ (List.mem_map_of_mem mA))).1
    exact map_onlyGP plJ (tda_mono (by omega) tA) (m := m) (by omega)
  · exact g_gupd_sub2GK plJ sp mono fT fN inF sub cg ops lift hD po.one.tS po.one.shD po.one.eS po.one.tSd po.one.sSd
      po.one.dd po.two.eS po.two.tSd po.two.sSd po.two.dd po.inS po.inD po.badD (m := m) (by omega)
      (runS₁ m (by omega)) (runD₁ m (by omega)) (runS₂ m (by omega)) (runD₂ m (by omega))

/-- Static puts at two splits of keys into a static map type. -/
theorem g_supd_sub2_runGK {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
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
    (hmono : ∀ {V : Type} (den : Term → V → Prop) M v w, P₁ den M v w → P₂ den M v w) :
    ∃ Bd, ∀ m, Bd ≤ m → ∃ r₁ r₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₁ (forceOp v)
        (.atom "false") = .ok r₁ ∧
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₂ (forceOp v) (.atom "false") = .ok r₂ ∧
      (r₁ = .atom "badmap" ∨ ∃ R₁ R₂, putRes r₁ = .ok (.tuple #[.atom "ok", R₁]) ∧
        putRes r₂ = .ok (.tuple #[.atom "ok", R₂]) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) R₁ R₂ = .ok (.atom "true")) := by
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
  have weak : ∀ {rd Sd : Term}, (rd = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG (.map B) b) ∨ ∃ Yd fd,
      rd = .tuple #[.map [], .map Yd, .nil, fd] ∧ TDA Nd L N (J + 1) (.map Yd) ∧
      mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧
      ∀ w, GDen Nd L N (J + 1) Sd w → GDen Nd L N (J + 1) (.map Yd) w) →
      (rd = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG (.map B) b) ∨ ∃ Yd fd, rd = .tuple #[.map [], .map Yd, .nil, fd] ∧
      TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧ True) :=
    fun h => h.imp id (Or.imp id fun ⟨Yd, fd, e, t, sY, em, _⟩ => ⟨Yd, fd, e, t, sY, em, trivial⟩)
  refine ⟨B₀ + KJ + Kl + K + 2, fun m hm => ?_⟩
  exact g_supd_sub2GK plJ sp mono fT fN inF sub cg ops lift po.one.tD sB (m := m) (by omega) (weak po.one.dd)
    (weak po.two.dd) po.inD po.badD (runD₁ m (by omega)) (runD₂ m (by omega))

/-- On gradual types of a group, putting at a key type is a subtype of putting at its upper bound. -/
theorem g_put_upper_keyGK {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key value : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (hGv : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) value (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∀ R, Elixir.Module.Types.Descr.«map_put/3» (D m) map key value = .ok (.tuple #[.atom "ok", R]) →
      Elixir.Module.Types.Descr.«upper_bound/1» (D m) key = .ok (upper key) ∧
      ∃ R₂, Elixir.Module.Types.Descr.«map_put/3» (D m) map (upper key) value = .ok (.tuple #[.atom "ok", R₂]) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨Bk, s, neg, Ss, r, rs', neg', ds', runK, g, na, g', na', hPm, hPm', hmono⟩ := gkey_pairGK cn rn d ck hGk
  obtain ⟨BG, hG'⟩ := hG
  obtain ⟨BV, hGv'⟩ := hGv
  obtain ⟨BK, hGk'⟩ := hGk
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, -⟩ := recursive_group_pkgL cn rn [map, value, key]
  have ubK : ∀ dd, Elixir.Module.Types.Descr.«upper_bound/1» dd key = .ok (upper key) :=
    ub_upperGK cn mt₀ ck (hx₀ _ (by simp)) hGk'
  -- Both puts from the updates at both splits.
  have fin : ∀ {mp : Term} {m : Nat} {R : Term} {res₁ res₂ : Term},
      Elixir.Module.Types.Descr.«map_put/3» (D m) mp key value = putRes res₁ →
      Elixir.Module.Types.Descr.«map_put/3» (D m) mp (upper key) value = putRes res₂ →
      (res₁ = .atom "badmap" ∨ ∃ R₁ R₂, putRes res₁ = .ok (.tuple #[.atom "ok", R₁]) ∧
        putRes res₂ = .ok (.tuple #[.atom "ok", R₂]) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) R₁ R₂ = .ok (.atom "true")) →
      Elixir.Module.Types.Descr.«map_put/3» (D m) mp key value = .ok (.tuple #[.atom "ok", R]) →
      Elixir.Module.Types.Descr.«upper_bound/1» (D m) key = .ok (upper key) ∧
      ∃ R₂, Elixir.Module.Types.Descr.«map_put/3» (D m) mp (upper key) value = .ok (.tuple #[.atom "ok", R₂]) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) R R₂ = .ok (.atom "true") := by
    intro mp m R res₁ res₂ f₁ f₂ h run
    refine ⟨ubK _, ?_⟩
    rw [f₁] at run
    rw [f₂]
    rcases h with rfl | ⟨R₁, R₂, h₁, h₂, sub⟩
    · simp [putRes] at run
    · rw [h₁] at run
      cases run
      exact ⟨R₂, h₂, sub⟩
  rcases gradual_casesGP cn mt₀ cv (hx₀ _ (by simp)) hGv' with ⟨hvs, sv⟩ |
    ⟨Zv, Dv, rfl, hZ, -, cDv, -, hDv, -⟩
  · rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, hI⟩
    · rcases sm with rfl | ⟨X, rfl, sX⟩
      · exact ⟨0, fun m _ R run => by simp [Elixir.Module.Types.Descr.«map_put/3»] at run⟩
      obtain ⟨Bd, run⟩ := g_supd_sub2_runGK cn rn d cm hs cv hvs g na g' na' hPm hPm' hmono
      refine ⟨Bk + Bd, fun m hm R => ?_⟩
      obtain ⟨hk₁, hk₂⟩ := runK m (by omega)
      obtain ⟨r₁, r₂, rr₁, rr₂, h⟩ := run m (by omega)
      exact fin (by rw [put_static_value_g (X := X) hk₁ sv, rr₁]; rfl) (by rw [put_static_value_g (X := X) hk₂ sv, rr₂]; rfl) h
    · obtain ⟨B, run⟩ := g_gput_sub2_runGK cn rn d hD cS cDy cv (Or.inr hS) hDy (Or.inr ⟨BG, hI⟩) hvs g na g' na'
        hPm hPm' hmono [] (by simp) (by simp)
      refine ⟨Bk + B, fun m hm R => ?_⟩
      obtain ⟨hk₁, hk₂⟩ := runK m (by omega)
      obtain ⟨-, r₁, r₂, rr₁, rr₂, h⟩ := run m (by omega)
      exact fin (by rw [put_static_value_g (X := X) hk₁ sv, rr₁]; rfl) (by rw [put_static_value_g (X := X) hk₂ sv, rr₂]; rfl) h
  -- A gradual value: its dynamic part is put into the type holding the map type's upper bound as dynamic part.
  have main : ∀ {X : List (Term × Term)}, Canonical (.map (rmDyn X)) →
      «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      Canonical (upper (.map X)) →
      «arrows_static?/2» (upper (.map X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      ∃ B, ∀ m, B ≤ m → ∀ R, Elixir.Module.Types.Descr.«map_put/3» (D m) (.map X) key (.map Zv) =
        .ok (.tuple #[.atom "ok", R]) →
        Elixir.Module.Types.Descr.«upper_bound/1» (D m) key = .ok (upper key) ∧
        ∃ R₂, Elixir.Module.Types.Descr.«map_put/3» (D m) (.map X) (upper key) (.map Zv) =
          .ok (.tuple #[.atom "ok", R₂]) ∧ Elixir.Module.Types.Descr.«subtype?/2» (D m) R R₂ = .ok (.atom "true") := by
    intro X cS hS cY hY
    have hD' : mapLookup (dynG X) (.atom "dynamic") = some (upper (.map X)) := by simp [dynG, mapLookup, upper]
    have e0 : rmDyn (dynG X) = [] := by simp [dynG, rmDyn]
    have cS' : Canonical (.map (rmDyn (dynG X))) := by rw [e0]; exact canon_nilGP
    obtain ⟨B, run⟩ := g_gput_sub2_runGK cn rn d hD' cS' cY cDv (Or.inl e0) hY (Or.inl e0) hDv g na g' na'
      hPm hPm' hmono [rmDyn X] (by simpa using cS) (by simpa using hS)
    refine ⟨Bk + B, fun m hm R hput => ?_⟩
    obtain ⟨hk₁, hk₂⟩ := runK m (by omega)
    obtain ⟨mos, r₁, r₂, rr₁, rr₂, h⟩ := run m (by omega)
    obtain ⟨b, mo⟩ := mos (rmDyn X) (by simp)
    cases b
    · rw [put_gradual_value_bad hk₁ hZ mo] at hput; cases hput
    exact fin (by rw [put_gradual_value_g hk₁ hZ mo, rr₁]; rfl) (by rw [put_gradual_value_g hk₂ hZ mo, rr₂]; rfl) h hput
  rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, -⟩
  · rcases sm with rfl | ⟨X, rfl, sX⟩
    · exact ⟨0, fun m _ R run => by simp [Elixir.Module.Types.Descr.«map_put/3»] at run⟩
    have uX : upper (.map X) = .map X := upper_static sX
    have rX : rmDyn X = X := rmDyn_static sX
    exact main (by rw [rX]; exact cm) (by rw [rX]; exact hs) (by rw [uX]; exact cm) (by rw [uX]; exact hs)
  · have uX : upper (.map X) = Dy := upper_dyn hD
    exact main cS hS (by rw [uX]; exact cDy) (by rw [uX]; exact hDy)

end Elixir.STTDescrProofsTest.Nest
