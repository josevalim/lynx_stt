module

public import Erlang.program
public import RecGroupDelExPRG

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_delete_precise` for every recursive group (`g_delete_precisePR`): deleting a gradual key type of the laws from
a less precise map type that keeps the dynamic part runs, and its old values and maps are less precise. -/

/-- The `DRS` parameters of a static split of the shapes. -/
theorem drs_paramsPR {A Df : List String} {nf : Term} (hsf : SFormUK A nf Df) :
    ∃ rs A' : List String, (nf = .atom "nil" ∧ rs = A ∧ A' = []) ∨ (∃ N, nf = .map N ∧ rs = [] ∧ A' = A) := by
  rcases hsf with ⟨rfl, -⟩ | ⟨N, rfl, -⟩
  · exact ⟨A, [], Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨[], A, Or.inr ⟨N, rfl, rfl, rfl⟩⟩

/-- `map_delete_precise` for every recursive group, for one mode. -/
theorem g_delete_precise_mdPR {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key map2 : Term} (cm : Canonical map) (ck : Canonical key) (cm₂ : Canonical map2)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (hG₂ : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map2 (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (pr : ∃ B, ∀ m, B ≤ m → «precise?/2» (D m) map map2 = .ok (.atom "true"))
    (kd : ∀ X, map = .map X → mapLookup X (.atom "dynamic") ≠ none →
      ∃ X₂, map2 = .map X₂ ∧ mapLookup X₂ (.atom "dynamic") ≠ none)
    {md : String} (hmd : Mode md) :
    ∃ B, ∀ m, B ≤ m → ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key (.atom "delete") (.atom md) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update/5» (D m) map2 key (.atom "delete") (.atom md)
          (.atom "true") = .ok (.tuple #[T₂, R₂, er₂]) ∧
        «precise?/2» (D m) T T₂ = .ok (.atom "true") ∧ «precise?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨Bk, s, rs', neg', ds', runK, hs, ok', nr', na'⟩ := gkey_gformUK cn rn d ck hGk
  obtain ⟨rk₂, rfl⟩ := atoms_of ok'.hrs
  obtain ⟨Ds₂, rfl, -⟩ := ds_of ok'.hds
  obtain ⟨A, Df, nf, hsf, -, HR⟩ := forms_ofUK hs md hmd
  obtain ⟨rk, Os, ng, Ds, Do, rfl, gs, -⟩ := gform_strs hs
  obtain ⟨rs, A', hp⟩ := drs_paramsPR hsf
  have HR' : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf (gsT rk Os ng Ds Do)
        (cOp (.map []) Bool.true md) (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) nf (Df.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂ := fun m bdd dnf st₁ st₂ r₁ r₂ h₁ h₂ => HR m bdd dnf _ st₁ st₂ h₁ h₂
  obtain ⟨sLo, sUp⟩ := prec_suballPA cn rn cm cm₂ hG hG₂ pr
  obtain ⟨BG, hG'⟩ := hG
  obtain ⟨BG₂, hG₂'⟩ := hG₂
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, -⟩ := recursive_group_pkgL cn rn [map, map2]
  -- A run on the top type is `:badmap`.
  have noTerm : ∀ m, Bk ≤ m → ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) (.atom "term") key (.atom "delete") (.atom md) (.atom "true") ≠
        .ok (.tuple #[T, R, er]) := fun m hm T R er run => by
    rw [upd5_del _ (runK m hm).1 hmd] at run
    simp [Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
  rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hsS, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, hI⟩
  · rcases sm with rfl | ⟨X, rfl, sX⟩
    · exact ⟨Bk, fun m hm T R er run => absurd run (noTerm m hm)⟩
    rcases gradual_casesGP cn mt₀ cm₂ (hx₀ _ (by simp)) hG₂' with ⟨hsS₂, sm₂⟩ |
      ⟨X₂, Dy₂, rfl, hD₂, cS₂, cDy₂, hS₂, hDy₂, hI₂⟩
    · rcases sm₂ with rfl | ⟨X₂, rfl, sX₂⟩
      · -- A less precise top type: the map type holds maps only, a contradiction.
        obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_put_setupUO cn rn [.map X]
        obtain ⟨tX, -⟩ := arrows_static_tda cn mt (d + 1) hsS cm (hx _ (by simp))
        obtain ⟨K₀, pl⟩ := pkL (d + 1)
        obtain ⟨J, hB⟩ := part_boundPR (.map X) rk Os ng Ds Do A Df nf
        obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, cg, ops, lift, obT⟩ :=
          lev (d + 1 + 1) (J + 1)
        refine ⟨Bk + K₀ + K₀ + 3 + Kp + Kl + K + Kb + 11, fun m hm T R er run => ?_⟩
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [upd5_del _ (runK _ (by omega)).1 hmd] at run
        obtain ⟨mo, -⟩ := g_del_sviewPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN cg
          (fun h u => unf h u) tX sX gs hsf hp hmd HR' (J := J) (by omega) hB (m := m') (by omega) run
        have sT : GSub Nd L N (d + 1 + 1) (.atom "term") (.map X) := by
          have h := sLo
          rw [show lower (.map X) = .map X from lower_static sX] at h
          exact h _ _ _ _ _ pl.pk (tda_term _) tX
        exact (map_only_termPA pl tX sT (m := m' + 1) (by omega) mo).elim
      · -- Static map types.
        obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_put_setupUO cn rn [.map X, .map X₂]
        obtain ⟨tX, -⟩ := arrows_static_tda cn mt (d + 1) hsS cm (hx _ (by simp))
        obtain ⟨tX₂, -⟩ := arrows_static_tda cn mt (d + 1) hsS₂ cm₂ (hx _ (by simp))
        obtain ⟨K₀, pl⟩ := pkL (d + 1)
        obtain ⟨J₁, hB₁⟩ := part_boundPR (.map X) rk Os ng Ds Do A Df nf
        obtain ⟨J₂, hB₂⟩ := part_boundPR (.map X₂) rk Os ng Ds Do A Df nf
        obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, cg, ops, lift, obT⟩ :=
          lev (d + 1 + 1) (J₁ + J₂ + 1)
        have s21 : GSub Nd L N (d + 1 + 1) (.map X₂) (.map X) := by
          have h := sLo
          rw [lower_static sX, lower_static sX₂] at h
          exact h _ _ _ _ _ pl.pk tX₂ tX
        have s12 : GSub Nd L N (d + 1 + 1) (.map X) (.map X₂) := by
          have h := sUp
          rw [upper_static sX, upper_static sX₂] at h
          exact h _ _ _ _ _ pl.pk tX tX₂
        refine ⟨Bk + K₀ + K₀ + 3 + Kp + Kl + K + Kb + 11, fun m hm T R er run => ?_⟩
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hk := runK _ (show Bk ≤ m' + 1 by omega)
        rw [upd5_del _ hk.1 hmd] at run
        obtain ⟨T₂, R₂, er₂, run₂, pT, pR⟩ := g_del_prec_ssPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN cg
          (fun h u => unf h u) tX sX tX₂ sX₂ s21 s12 gs hsf hp hmd HR' (J := J₁ + J₂) (by omega)
          (part_bound_monoPR (by omega) hB₁) (part_bound_monoPR (by omega) hB₂) (m := m') (by omega) run
        exact ⟨T₂, R₂, er₂, by rw [upd5_del _ hk.1 hmd]; exact run₂, pT, pR⟩
    · -- A static map type and a less precise gradual one.
      obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_put_setupUO cn rn [.map X, .map (rmDyn X₂), Dy₂]
      obtain ⟨tX, -⟩ := arrows_static_tda cn mt (d + 1) hsS cm (hx _ (by simp))
      obtain ⟨tS₂, -⟩ := arrows_static_tda cn mt (d + 1) hS₂ cS₂ (hx _ (by simp))
      obtain ⟨tD₂, shD₂⟩ := arrows_static_tda cn mt (d + 1) hDy₂ cDy₂ (hx _ (by simp))
      obtain ⟨K₀, pl⟩ := pkL (d + 1)
      obtain ⟨J₁, hB₁⟩ := part_boundPR (.map X) rk Os ng Ds Do A Df nf
      obtain ⟨J₂, hB₂⟩ := part_boundPR (.map (rmDyn X₂)) rk Os ng Ds Do A Df nf
      obtain ⟨J₃, hB₃⟩ := part_boundPR Dy₂ rk Os ng Ds Do A Df nf
      obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, cg, ops, lift, obT⟩ :=
        lev (d + 1 + 1) (J₁ + J₂ + J₃ + 1)
      have s21 : GSub Nd L N (d + 1 + 1) (.map (rmDyn X₂)) (.map X) := by
        have h := sLo
        rw [lower_static sX] at h
        exact h _ _ _ _ _ pl.pk tS₂ tX
      have s12 : GSub Nd L N (d + 1 + 1) (.map X) Dy₂ := by
        have h := sUp
        rw [upper_static sX, upper_dyn hD₂] at h
        exact h _ _ _ _ _ pl.pk tX tD₂
      refine ⟨Bk + K₀ + K₀ + 3 + Kp + Kl + K + Kb + 11, fun m hm T R er run => ?_⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hk := runK _ (show Bk ≤ m' + 1 by omega)
      rw [upd5_del _ hk.1 hmd] at run
      obtain ⟨T₂, R₂, er₂, run₂, pT, pR⟩ := g_del_prec_sgPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN cg
        (fun h u => unf h u) tX sX hD₂ tS₂ tD₂ shD₂ s21 s12 gs hsf hp hmd HR' (J := J₁ + J₂ + J₃) (by omega)
        (part_bound_monoPR (by omega) hB₁) (part_bound_monoPR (by omega) hB₂) (part_bound_monoPR (by omega) hB₃)
        (m := m') (by omega) run
      exact ⟨T₂, R₂, er₂, by rw [upd5_del _ hk.1 hmd]; exact run₂, pT, pR⟩
  · -- Gradual map types.
    obtain ⟨X₂, rfl, hD₂'⟩ := kd X rfl (by rw [hD]; simp)
    rcases gradual_casesGP cn mt₀ cm₂ (hx₀ _ (by simp)) hG₂' with ⟨-, sm₂⟩ |
      ⟨X₂', Dy₂, e₂, hD₂, cS₂, cDy₂, hS₂, hDy₂, -⟩
    · exfalso
      rcases sm₂ with e | ⟨B, e, sB⟩
      · cases e
      · cases e; exact hD₂' sB
    cases e₂
    obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ :=
      group_put_setupUO cn rn [.map (rmDyn X), Dy, .map (rmDyn X₂), Dy₂]
    obtain ⟨tS, -⟩ := arrows_static_tda cn mt (d + 1) hS cS (hx _ (by simp))
    obtain ⟨tD, shD⟩ := arrows_static_tda cn mt (d + 1) hDy cDy (hx _ (by simp))
    obtain ⟨tS₂, -⟩ := arrows_static_tda cn mt (d + 1) hS₂ cS₂ (hx _ (by simp))
    obtain ⟨tD₂, shD₂⟩ := arrows_static_tda cn mt (d + 1) hDy₂ cDy₂ (hx _ (by simp))
    obtain ⟨K₀, pl⟩ := pkL (d + 1)
    obtain ⟨J₁, hB₁⟩ := part_boundPR (.map (rmDyn X)) rk Os ng Ds Do A Df nf
    obtain ⟨J₂, hB₂⟩ := part_boundPR Dy rk Os ng Ds Do A Df nf
    obtain ⟨J₃, hB₃⟩ := part_boundPR (.map (rmDyn X₂)) rk Os ng Ds Do A Df nf
    obtain ⟨J₄, hB₄⟩ := part_boundPR Dy₂ rk Os ng Ds Do A Df nf
    obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, cg, ops, lift, obT⟩ :=
      lev (d + 1 + 1) (J₁ + J₂ + J₃ + J₄ + 1)
    have sSD : GSub Nd L N (d + 1 + 1) (.map (rmDyn X)) Dy :=
      suball_of_diffPA ⟨BG, hI⟩ _ _ _ _ _ pl.pk tS tD
    have s21 : GSub Nd L N (d + 1 + 1) (.map (rmDyn X₂)) (.map (rmDyn X)) := sLo _ _ _ _ _ pl.pk tS₂ tS
    have s12 : GSub Nd L N (d + 1 + 1) Dy Dy₂ := by
      have h := sUp
      rw [upper_dyn hD, upper_dyn hD₂] at h
      exact h _ _ _ _ _ pl.pk tD tD₂
    refine ⟨Bk + K₀ + K₀ + 3 + Kp + Kl + K + Kb + 11, fun m hm T R er run => ?_⟩
    have hk := runK _ (show Bk ≤ m by omega)
    rw [upd5_del _ hk.1 hmd] at run
    obtain ⟨T₂, R₂, er₂, run₂, pT, pR⟩ := g_del_prec_ggPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN cg
      (fun h u => unf h u) hD hD₂ tS tD shD tS₂ tD₂ shD₂ sSD s21 s12 gs hsf hp hmd HR' (J := J₁ + J₂ + J₃ + J₄)
      (by omega) (part_bound_monoPR (by omega) hB₁) (part_bound_monoPR (by omega) hB₂)
      (part_bound_monoPR (by omega) hB₃) (part_bound_monoPR (by omega) hB₄) (m := m) (by omega) run
    exact ⟨T₂, R₂, er₂, by rw [upd5_del _ hk.1 hmd]; exact run₂, pT, pR⟩

/-- `map_delete_precise` for every recursive group. -/
theorem g_delete_precisePR {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key map2 : Term} (cm : Canonical map) (ck : Canonical key) (cm₂ : Canonical map2)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (hG₂ : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map2 (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (pr : ∃ B, ∀ m, B ≤ m → «precise?/2» (D m) map map2 = .ok (.atom "true"))
    (kd : ∀ X, map = .map X → mapLookup X (.atom "dynamic") ≠ none →
      ∃ X₂, map2 = .map X₂ ∧ mapLookup X₂ (.atom "dynamic") ≠ none) :
    ∃ B, ∀ m, B ≤ m → ∀ md, Mode md → ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key (.atom "delete") (.atom md) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update/5» (D m) map2 key (.atom "delete") (.atom md)
          (.atom "true") = .ok (.tuple #[T₂, R₂, er₂]) ∧
        «precise?/2» (D m) T T₂ = .ok (.atom "true") ∧ «precise?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨B₁, h₁⟩ := g_delete_precise_mdPR cn rn d cm ck cm₂ hG hGk hG₂ pr kd (md := "force") (Or.inl rfl)
  obtain ⟨B₂, h₂⟩ := g_delete_precise_mdPR cn rn d cm ck cm₂ hG hGk hG₂ pr kd (md := "keep") (Or.inr (Or.inl rfl))
  obtain ⟨B₃, h₃⟩ := g_delete_precise_mdPR cn rn d cm ck cm₂ hG hGk hG₂ pr kd (md := "reject") (Or.inr (Or.inr rfl))
  refine ⟨B₁ + B₂ + B₃, fun m hm md hmd T R er run => ?_⟩
  rcases hmd with rfl | rfl | rfl
  · exact h₁ m (by omega) run
  · exact h₂ m (by omega) run
  · exact h₃ m (by omega) run

end Elixir.STTDescrProofsTest.Nest
