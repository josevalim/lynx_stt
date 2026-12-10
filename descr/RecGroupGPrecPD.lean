module

public import Erlang.program
public import RecGroupGPrecPC

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_put_precise` for every recursive group (`g_put_precisePA`): putting a less precise value at a key type into a
less precise map type gives a less precise type. Both sides run as jobs of one invariant (`g_jobs_setupPA`), whose
lower parts are included one way and upper parts the other way. -/

theorem lower_svPA {v : Term} (sv : ∀ Z, v = .map Z → mapLookup Z (.atom "dynamic") = none) : lower v = v := by
  cases v with
  | map Z => exact lower_static (sv Z rfl)
  | _ => rfl

/-- The split of a gradual key type of the laws, fixed from a bound on, as static splits whose puts its runs give. -/
theorem gkey_oksPA {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (d : Nat)
    {key : Term} (ck : Canonical key)
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    ∃ (Bk : Nat) (sk neg : Term) (Ss : List (List Term × Term × List Term)) (r : Nat),
      (∀ m, Bk ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok sk) ∧
      GDnf sk neg r (PutAny Ss) ∧ (∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧
      (∀ sp ∈ Ss, SplitOk sp.1 sp.2.1 sp.2.2 ∧ ∀ N, sp.2.1 = .map N → sp.1 = []) := by
  obtain ⟨BK, hK⟩ := hGk
  obtain ⟨Nd, L, N, mt, hx, pkL⟩ := recursive_group_pkgL cn rn [key]
  obtain ⟨Kk, plK⟩ := pkL d
  have hk₀ := hK (BK + Kk) (by omega)
  have gK := gg_of_gradual cn mt d plK.pk (m := BK + Kk) (by omega) hk₀ ck (hx _ (by simp))
  obtain ⟨sk, neg, Ss, r, rs', neg', ds', run, g, na, oks, -⟩ :=
    key_splitGK plK.pk gK (key_asetKG cn mt d hk₀ ck (hx _ (by simp)))
  refine ⟨Kk + 1, sk, neg, Ss, r, fun m hm => ?_, g, na, oks⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  exact (run m' (by omega)).1

/-- Precise gradual types of the laws: the lower bound of the second is included in that of the first, and the upper
bound of the first in that of the second. -/
theorem prec_suballPA {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    {a b : Term} {n : Nat} (ca : Canonical a) (cb : Canonical b)
    (ha : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) a (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hb : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) b (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (pr : ∃ B, ∀ m, B ≤ m → «precise?/2» (D m) a b = .ok (.atom "true")) :
    SubAllPA (lower b) (lower a) ∧ SubAllPA (upper a) (upper b) := by
  have sh : ∀ {x : Term}, Canonical x →
      (∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) x (.tuple #[.integer n, node]) = .ok (.atom "true")) →
      x = .atom "term" ∨ ∃ X, x = .map X := by
    intro x cx ⟨B, h⟩
    obtain ⟨Nd, L, N, mt, hx, -⟩ := recursive_group_pkgL cn rn [x]
    rcases gradual_casesGP cn mt cx (hx _ (by simp)) h with ⟨-, rfl | ⟨A, rfl, -⟩⟩ | ⟨X, Dy, rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨A, rfl⟩
    · exact Or.inr ⟨X, rfl⟩
  obtain ⟨B, pr⟩ := pr
  have both : ∀ m, B ≤ m → Elixir.Module.Types.Descr.«subtype?/2» (D m) (lower b) (lower a) = .ok (.atom "true") ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) (upper a) (upper b) = .ok (.atom "true") := by
    intro m hm
    have h := pr m hm
    unfold «precise?/2» at h
    simp only [lower_bound_run (sh cb hb), lower_bound_run (sh ca ha), ub_gradPA cn rn ca ha, ub_gradPA cn rn cb hb,
      Lynx.Except.ok_bind, Lynx.Except.andAlso_eq_true] at h
    exact h
  exact ⟨suball_of_subPA ⟨B, fun m hm => (both m hm).1⟩, suball_of_subPA ⟨B, fun m hm => (both m hm).2⟩⟩

/-- How `map_put/3` runs on a gradual map type and a gradual value of the laws, and the jobs of its parts. -/
theorem side_descPA {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (d : Nat)
    {mp v key : Term} (cm : Canonical mp) (cv : Canonical v)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) mp (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGv : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) v (.tuple #[.integer d, node]) = .ok (.atom "true"))
    {Bk : Nat} {sk : Term}
    (runK : ∀ m, Bk ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok sk) :
    mp = .atom "term" ∨ ∃ (Lx : List (Term × Term)) (LP UP vt : Term), PathDescPA Bk sk mp key v Lx LP UP vt ∧
      lower mp = .map Lx ∧ upper mp = UP ∧ upper v = vt ∧
      ((vt = v ∧ LP = .map Lx ∧ ∀ Z, v = .map Z → mapLookup Z (.atom "dynamic") = none) ∨
        (LP = .map [] ∧ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") ≠ none)) ∧
      (Canonical LP ∧ (LP = .map [] ∨
        «arrows_static?/2» LP (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true"))) ∧
      (Canonical UP ∧ «arrows_static?/2» UP (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")) ∧
      (Canonical vt ∧ «arrows_static?/2» vt (.tuple #[.integer d, node]) = .ok (.atom "true")) ∧
      SubAllPA LP UP ∧ Canonical (.map Lx) ∧ (Lx = [] ∨
        «arrows_static?/2» (.map Lx) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")) ∧
      (UP = .atom "term" ∨ ∃ B, UP = .map B ∧ mapLookup B (.atom "dynamic") = none) := by
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, -⟩ := recursive_group_pkgL cn rn [mp, v]
  obtain ⟨BG, hG'⟩ := hG
  obtain ⟨BV, hGv'⟩ := hGv
  -- A gradual value: its dynamic part is put into the type holding the map type's upper bound as dynamic part.
  have g2 : ∀ {X Zv : List (Term × Term)} {Dv : Term}, mp = .map X → v = .map Zv →
      mapLookup Zv (.atom "dynamic") = some Dv → Canonical Dv →
      «arrows_static?/2» Dv (.tuple #[.integer d, node]) = .ok (.atom "true") → Canonical (.map (rmDyn X)) →
      «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      Canonical (upper (.map X)) →
      «arrows_static?/2» (upper (.map X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      (upper (.map X) = .atom "term" ∨ ∃ B, upper (.map X) = .map B ∧ mapLookup B (.atom "dynamic") = none) →
      ∃ (Lx : List (Term × Term)) (LP UP vt : Term), PathDescPA Bk sk mp key v Lx LP UP vt ∧
        lower mp = .map Lx ∧ upper mp = UP ∧ upper v = vt ∧
        ((vt = v ∧ LP = .map Lx ∧ ∀ Z, v = .map Z → mapLookup Z (.atom "dynamic") = none) ∨
          (LP = .map [] ∧ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") ≠ none)) ∧
        (Canonical LP ∧ (LP = .map [] ∨
          «arrows_static?/2» LP (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true"))) ∧
        (Canonical UP ∧ «arrows_static?/2» UP (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")) ∧
        (Canonical vt ∧ «arrows_static?/2» vt (.tuple #[.integer d, node]) = .ok (.atom "true")) ∧
        SubAllPA LP UP ∧ Canonical (.map Lx) ∧ (Lx = [] ∨
          «arrows_static?/2» (.map Lx) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")) ∧
        (UP = .atom "term" ∨ ∃ B, UP = .map B ∧ mapLookup B (.atom "dynamic") = none) := by
    intro X Zv Dv emp ev hZ cDv hDv cS hS cU hU shU
    subst emp ev
    have hD' : mapLookup (dynG X) (.atom "dynamic") = some (upper (.map X)) := by simp [dynG, mapLookup, upper]
    refine ⟨rmDyn X, .map [], upper (.map X), Dv, Or.inr (Or.inr ⟨X, rfl, rfl, hD', fun m hm =>
      ⟨fun mo => put_gradual_value_bad (runK m hm) hZ mo, fun mo => put_gradual_value_g (runK m hm) hZ mo⟩⟩),
      rfl, rfl, upper_dyn hZ, Or.inr ⟨rfl, Zv, rfl, by rw [hZ]; simp⟩, ⟨canon_nilGP, Or.inl rfl⟩, ⟨cU, hU⟩,
      ⟨cDv, hDv⟩, suball_nonePA _, cS, Or.inr hS, shU⟩
  rcases gradual_casesGP cn mt₀ cv (hx₀ _ (by simp)) hGv' with ⟨hvs, sv⟩ |
    ⟨Zv, Dv, ev, hZ, -, cDv, -, hDv, -⟩
  · have st : ∀ Z, v = .map Z → mapLookup Z (.atom "dynamic") = none := fun Z e => by
      subst e
      rcases sv with h | ⟨Z', h, s⟩
      · cases h
      · cases h; exact s
    rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, em, hD, cS, cDy, hS, hDy, hI⟩
    · rcases sm with rfl | ⟨B, rfl, sB⟩
      · exact Or.inl rfl
      -- A static map type and a static value: a static put.
      exact Or.inr ⟨B, .map B, .map B, v, Or.inl ⟨B, sB, rfl, rfl, rfl, fun m hm =>
        put_static_value_g (runK m hm) sv⟩, lower_static sB, upper_static sB, upper_svPA sv,
        Or.inl ⟨rfl, rfl, st⟩, ⟨cm, Or.inr hs⟩, ⟨cm, hs⟩, ⟨cv, hvs⟩, suball_reflPA _, cm, Or.inr hs,
        Or.inr ⟨B, rfl, sB⟩⟩
    · -- A gradual map type and a static value: a gradual put.
      subst em
      have shD := (arrows_static_tda cn mt₀ (d + 1) hDy cDy (hashD_of_lookup (hx₀ _ (by simp)) hD)).2
      exact Or.inr ⟨rmDyn X, .map (rmDyn X), Dy, v, Or.inr (Or.inl ⟨X, hD, rfl, rfl, fun m hm =>
        put_static_value_g (runK m hm) sv⟩), rfl, upper_dyn hD, upper_svPA sv, Or.inl ⟨rfl, rfl, st⟩,
        ⟨cS, Or.inr hS⟩, ⟨cDy, hDy⟩, ⟨cv, hvs⟩, suball_of_diffPA ⟨BG, hI⟩, cS, Or.inr hS, shD⟩
  · rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, em, hD, cS, cDy, hS, hDy, -⟩
    · rcases sm with rfl | ⟨B, rfl, sB⟩
      · exact Or.inl rfl
      have rB : rmDyn B = B := rmDyn_static sB
      have uB : upper (.map B) = .map B := upper_static sB
      exact Or.inr (g2 rfl ev hZ cDv hDv (by rw [rB]; exact cm) (by rw [rB]; exact hs) (by rw [uB]; exact cm)
        (by rw [uB]; exact hs) (by rw [uB]; exact Or.inr ⟨B, rfl, sB⟩))
    · have uX : upper (.map X) = Dy := upper_dyn hD
      have shD := (arrows_static_tda cn mt₀ (d + 1) hDy cDy (hashD_of_lookup (hx₀ _ (by rw [em]; simp)) hD)).2
      exact Or.inr (g2 em ev hZ cDv hDv cS hS (by rw [uX]; exact cDy) (by rw [uX]; exact hDy) (by rw [uX]; exact shD))

/-- On gradual types of a group, putting a less precise value into a less precise map type, keeping the dynamic part
of the value, gives a less precise type. -/
theorem g_put_precisePA {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key value map2 value2 : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (cm₂ : Canonical map2) (cv₂ : Canonical value2)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (hGv : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) value (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (hG₂ : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map2 (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGv₂ : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) value2 (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (pr : ∃ B, ∀ m, B ≤ m → «precise?/2» (D m) map map2 = .ok (.atom "true"))
    (prv : ∃ B, ∀ m, B ≤ m → «precise?/2» (D m) value value2 = .ok (.atom "true"))
    (kd : ∀ Z, value = .map Z → mapLookup Z (.atom "dynamic") ≠ none →
      ∃ Z₂, value2 = .map Z₂ ∧ mapLookup Z₂ (.atom "dynamic") ≠ none) :
    ∃ B, ∀ m, B ≤ m → ∀ R, Elixir.Module.Types.Descr.«map_put/3» (D m) map key value = .ok (.tuple #[.atom "ok", R]) →
      ∃ R₂, Elixir.Module.Types.Descr.«map_put/3» (D m) map2 key value2 = .ok (.tuple #[.atom "ok", R₂]) ∧
        «precise?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨Bk, sk, neg, Ss, r, runK, g, na, oks⟩ := gkey_oksPA cn rn d ck hGk
  have hPm : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v₁ v₂ w, (∀ u, M₁ u → M₂ u) →
      (∀ x, den v₁ x → den v₂ x) → PutAny Ss den M₁ v₁ w → PutAny Ss den M₂ v₂ w :=
    fun den M₁ M₂ v₁ v₂ w hM hv ⟨sp, msp, h⟩ => ⟨sp, msp, put_mono hM hv (oks sp msp).1 (oks sp msp).1
      (oks sp msp).2 (fun _ h => h) h⟩
  obtain ⟨sLo, sUp⟩ := prec_suballPA cn rn cm cm₂ hG hG₂ pr
  obtain ⟨sLoV, sUpV⟩ := prec_suballPA cn rn cv cv₂ hGv hGv₂ prv
  rcases side_descPA cn rn d cm cv hG hGv runK with rfl |
    ⟨Lx₁, LP₁, UP₁, vt₁, pd₁, lo₁, up₁, uv₁, cs₁, jL₁, jU₁, jv₁, sLU₁, cLx₁, aLx₁, shU₁⟩
  · exact ⟨0, fun m _ R h => by simp [Elixir.Module.Types.Descr.«map_put/3»] at h⟩
  rcases side_descPA cn rn d cm₂ cv₂ hG₂ hGv₂ runK with e₂ |
    ⟨Lx₂, LP₂, UP₂, vt₂, pd₂, lo₂, up₂, uv₂, cs₂, jL₂, jU₂, jv₂, sLU₂, cLx₂, aLx₂, shU₂⟩
  · -- The less precise map type is not the top type: its lower bound holds maps only.
    subst e₂
    obtain ⟨B₀, res, runs, Nd, L, N, J, hJ, mt, hxE, pkL, lev, jobsG, -, X1⟩ :=
      g_jobs_setupPA cn rn d [(LP₁, vt₁), (UP₁, vt₁)] (by
        intro jb mj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mj
        rcases mj with rfl | rfl
        · exact ⟨jL₁.1, jL₁.2, jv₁⟩
        · exact ⟨jU₁.1, Or.inr jU₁.2, jv₁⟩) g na hPm [.map Lx₁]
    obtain ⟨KJ, plJ⟩ := pkL J
    obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, -, -, -, -, mono, fT, fN, inF, sub, cg, ops, lift, -⟩ := lev (J + 1) 1
    have t₁ : TDA Nd L N (J + 1) (.map Lx₁) := by
      rcases aLx₁ with e | a
      · rw [e]; exact tda_map descrC_nil hashD_none
      · exact tda_mono (by omega) (arrows_static_tda cn mt (d + 1) a cLx₁ (hxE _ (by simp))).1
    have mL : (LP₁, vt₁) ∈ [(LP₁, vt₁), (UP₁, vt₁)] := by simp
    have mU : (UP₁, vt₁) ∈ [(LP₁, vt₁), (UP₁, vt₁)] := by simp
    refine ⟨Bk + B₀ + KJ + Kl + K + 2, fun m hm R hR => ?_⟩
    have s₁ := g_sidePA plJ sp mono fT fN inF sub cg ops lift pd₁ t₁ shU₁ (jobsG _ mL).2 (jobsG _ mU).2
      (X1 _ mL _ mU sLU₁ (Or.inr (suball_reflPA _))) (m := m) (by omega) (by omega) (runs _ mL m (by omega))
      (runs _ mU m (by omega))
    rcases s₁ with ⟨e, -⟩ | ⟨mo₁, -⟩
    · rw [e] at hR; cases hR
    exfalso
    have sT : GSub Nd L N (J + 1) (.atom "term") (.map Lx₁) := by
      have h := sLo
      rw [lo₁] at h
      exact h _ _ _ _ _ plJ.pk (tda_term _) t₁
    exact map_only_termPA plJ t₁ sT (m := m) (by omega) mo₁
  -- Both sides run as jobs of one invariant.
  obtain ⟨B₀, res, runs, Nd, L, N, J, hJ, mt, hxE, pkL, lev, jobsG, X2, X1⟩ :=
    g_jobs_setupPA cn rn d [(LP₁, vt₁), (UP₁, vt₁), (LP₂, vt₂), (UP₂, vt₂)] (by
      intro jb mj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mj
      rcases mj with rfl | rfl | rfl | rfl
      · exact ⟨jL₁.1, jL₁.2, jv₁⟩
      · exact ⟨jU₁.1, Or.inr jU₁.2, jv₁⟩
      · exact ⟨jL₂.1, jL₂.2, jv₂⟩
      · exact ⟨jU₂.1, Or.inr jU₂.2, jv₂⟩) g na hPm [.map Lx₁, .map Lx₂]
  obtain ⟨KJ, plJ⟩ := pkL J
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, -, -, -, -, mono, fT, fN, inF, sub, cg, ops, lift, -⟩ := lev (J + 1) 1
  have tLx : ∀ {Lx : List (Term × Term)}, Canonical (.map Lx) → (Lx = [] ∨
      «arrows_static?/2» (.map Lx) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")) →
      Term.map Lx ∈ [Term.map Lx₁, Term.map Lx₂] → TDA Nd L N (J + 1) (.map Lx) := by
    intro Lx c a mem
    rcases a with e | a
    · rw [e]; exact tda_map descrC_nil hashD_none
    · exact tda_mono (by omega) (arrows_static_tda cn mt (d + 1) a c (hxE _ mem)).1
  have t₁ := tLx cLx₁ aLx₁ (by simp)
  have t₂ := tLx cLx₂ aLx₂ (by simp)
  have mL₁ : (LP₁, vt₁) ∈ [(LP₁, vt₁), (UP₁, vt₁), (LP₂, vt₂), (UP₂, vt₂)] := by simp
  have mU₁ : (UP₁, vt₁) ∈ [(LP₁, vt₁), (UP₁, vt₁), (LP₂, vt₂), (UP₂, vt₂)] := by simp
  have mL₂ : (LP₂, vt₂) ∈ [(LP₁, vt₁), (UP₁, vt₁), (LP₂, vt₂), (UP₂, vt₂)] := by simp
  have mU₂ : (UP₂, vt₂) ∈ [(LP₁, vt₁), (UP₁, vt₁), (LP₂, vt₂), (UP₂, vt₂)] := by simp
  -- The jobs of the lower parts are included one way, those of the upper parts the other way.
  have sUP : SubAllPA UP₁ UP₂ := by rw [← up₁, ← up₂]; exact sUp
  have sVt : SubAllPA vt₁ vt₂ := by rw [← uv₁, ← uv₂]; exact sUpV
  have lo : ∀ w, JobYPA Nd L N J (res (LP₂, vt₂)) w → JobYPA Nd L N J (res (LP₁, vt₁)) w := by
    rintro w ⟨Y, f, e, hw⟩
    rcases cs₂ with ⟨rfl, rfl, st₂⟩ | ⟨rfl, -⟩
    · rcases cs₁ with ⟨rfl, rfl, st₁⟩ | ⟨-, Z, ev, hZ⟩
      · refine X1 _ mL₂ _ mL₁ (by rw [← lo₁, ← lo₂]; exact sLo) (Or.inr ?_) Y f e w hw
        have h := sLoV
        rw [lower_svPA st₁, lower_svPA st₂] at h
        exact h
      · obtain ⟨Z₂, e₂, h₂⟩ := kd Z ev hZ
        exact absurd (st₂ Z₂ e₂) h₂
    · refine X1 _ mL₂ _ mL₁ (suball_nonePA _) (Or.inl fun b h => ?_) Y f e w hw
      rcases h with ⟨e, -⟩ | ⟨B, e, hb⟩
      · cases e
      · cases e; simp [mapLookup] at hb
  have up : ∀ w, JobYPA Nd L N J (res (UP₁, vt₁)) w → JobYPA Nd L N J (res (UP₂, vt₂)) w := by
    rintro w ⟨Y, f, e, hw⟩
    exact X1 _ mU₁ _ mU₂ sUP (Or.inr sVt) Y f e w hw
  have sL : GSub Nd L N (J + 1) (.map Lx₂) (.map Lx₁) := by
    have h := sLo
    rw [lo₁, lo₂] at h
    exact h _ _ _ _ _ plJ.pk t₂ t₁
  refine ⟨Bk + B₀ + KJ + Kl + K + 2, fun m hm R hR => ?_⟩
  have s₁ := g_sidePA plJ sp mono fT fN inF sub cg ops lift pd₁ t₁ shU₁ (jobsG _ mL₁).2 (jobsG _ mU₁).2
    (X1 _ mL₁ _ mU₁ sLU₁ (Or.inr (suball_reflPA _))) (m := m) (by omega) (by omega) (runs _ mL₁ m (by omega))
    (runs _ mU₁ m (by omega))
  have s₂ := g_sidePA plJ sp mono fT fN inF sub cg ops lift pd₂ t₂ shU₂ (jobsG _ mL₂).2 (jobsG _ mU₂).2
    (X1 _ mL₂ _ mU₂ sLU₂ (Or.inr (suball_reflPA _))) (m := m) (by omega) (by omega) (runs _ mL₂ m (by omega))
    (runs _ mU₂ m (by omega))
  exact g_combinePA sp (m := m) (by omega) s₁ s₂ (map_only_monoPA plJ t₁ t₂ sL (by omega)) (X2 _ mU₁ _ mU₂ sUP) lo up
    hR

end Elixir.STTDescrProofsTest.Nest
