module

public import Erlang.program
public import RecGroupGOldUOG

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_delete_upper_key` for every recursive group (`g_delete_upper_keyUO`): deleting at the upper bound of a
gradual key type runs, and its old values and maps hold those of deleting at the key type. -/

/-- `group_put_setup` with lookup-congruent levels and unfolding of nodes. -/
theorem group_put_setupUO {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (ins : List Term) :
    ∃ (Nd L : List Term) (N : Nat), node ∈ Nd ∧ (∀ a ∈ ins, HashD N (· ∈ L) a) ∧
      (∀ d, ∃ K, GPkgL Nd L N d K) ∧
      (∀ {j a} {A : List (Term × Term)}, TDA Nd L N j a → (∀ m, 3 ≤ m → Unf (D m) a A) → TDA Nd L N j (.map A)) ∧
      ∀ d M, ∃ (K Kp Kl Kb : Nat) (Fn Ty Tp : Term → Prop) (F : Nat → Term → Prop),
        SPkg Fn Nd Ty nodeExp K ∧ SPkg Fn Nd Tp nodeExp Kp ∧ (∀ {x}, Ty x → Tp x) ∧
        (∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w) ∧ (∀ {x}, MapC Fn Ty x → Tp x) ∧
        (∀ {i a}, F i a → F (i + 1) a) ∧ (∀ i, F i (.atom "term")) ∧ (∀ i, F i (.map [])) ∧
        (∀ {a}, TDA Nd L N d a → F 0 a) ∧ (∀ {i a}, F i a → Ty a) ∧
        (∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A)) ∧
        (∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S) ∧
        (∀ {x}, TDA Nd L N d x → ∀ w, GDen Nd L N d x w ↔ TDen Nd Ty x w) ∧
        OptBase Ty GW (gdw Ty Nd nodeExp) Kb := by
  obtain ⟨k, v, S, A, rfl, env, hn, dis⟩ := recursive_node_spec cn rn
  obtain ⟨L, N, G, hx⟩ := grp_covers (k := k) env hn dis ins
  refine ⟨_, L, N, root_mem, hx, gpkgL_of G, fun ha uA => unfA G.g G.no ha uA, fun d M => ?_⟩
  obtain ⟨C, K, Kl, F, sp, mono, fT, fN, inF, sub, cg, ops⟩ := env_levelsFAC env hn dis G.g G.no d M
  have acov := acov_env (k := k) env hn dis
  have fo := fnOk_FA G.g G.no acov d
  obtain ⟨Kp, sp'⟩ := spkg_FA G.g G.no acov d (C + 1)
  have e : d + 1 + (C + 1) = d + 1 + C + 1 := by omega
  rw [e] at sp'
  have up : ∀ {x}, TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C) x →
      TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C + 1) x :=
    fun h => td_monoNA (Nat.le_succ _) h
  have ob := fo.base sp.gc (fun h => h) (fun h => td_monoNA (by omega) h) sp.tyT
  refine ⟨K, Kp, Kl, _, _, _, _, F, sp, sp', up, fun hx w => gdw_transferFA sp.gc sp'.gc up hx w,
    fun h => Or.inr h, mono, fT, fN, inF, sub, cg, fun S' i hi => ?_, fun hx w => (tda_liftFA G.g G.no sp.gc hx).2 w,
    ob⟩
  obtain ⟨od, oi, ou⟩ := ops S' i hi
  exact OptAt.mk3 ou oi od

/-- The atoms outside a negated set a map field holds are bounded. -/
theorem keys_lenUO (b neg : Term) : ∃ C, ∀ R : List Term,
    (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
    R.length ≤ C := by
  by_cases ex : ∃ R, ∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b =
      .ok (Term.list R)
  · obtain ⟨R₀, hR₀⟩ := ex
    refine ⟨R₀.length, fun R hR => ?_⟩
    obtain rfl := list_inj (Except.ok.inj ((hR 0).symm.trans (hR₀ 0)))
    exact Nat.le_refl _
  · exact ⟨0, fun R hR => absurd ⟨R, hR⟩ ex⟩

/-- The levels of a part are bounded. -/
theorem part_boundUO (Z : Term) (rk Os : List String) (ng : Term) (Ds Do A Df : List String) (nf : Term)
    (rk₂ Ds₂ : List String) (neg₂ : Term) : ∃ J, PartBoundUO Z rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂ J := by
  cases hb : mapLookup (fieldsGU Z) (.atom "map") with
  | none => exact ⟨0, fun b R h => by rw [hb] at h; cases h⟩
  | some b =>
    obtain ⟨C₁, h₁⟩ := keys_lenUO b nf
    obtain ⟨C₂, h₂⟩ := keys_lenUO b neg₂
    obtain ⟨C₃, h₃⟩ := keys_lenUO b ng
    refine ⟨updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) A.length Df.length C₁ +
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk₂.length Ds₂.length C₂ +
      (2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds.length + Do.length + rk.length + C₃ + Os.length) +
      (2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds₂.length + rk₂.length + C₂), fun b' R h => ?_⟩
    rw [hb] at h
    obtain rfl := Option.some.inj h
    refine ⟨fun hR => ?_, fun hR => ?_, fun hR => ?_, fun hR => ?_⟩
    · have := h₁ R hR; unfold updBoundBW at *; omega
    · have := h₂ R hR; unfold updBoundBW at *; omega
    · have := h₃ R hR; omega
    · have := h₂ R hR; simp only [List.length_nil]; omega

theorem part_bound_monoUO {Z : Term} {rk Os : List String} {ng : Term} {Ds Do A Df : List String} {nf : Term}
    {rk₂ Ds₂ : List String} {neg₂ : Term} {J J' : Nat} (le : J ≤ J')
    (h : PartBoundUO Z rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂ J) : PartBoundUO Z rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂ J' :=
  fun b R hb => let ⟨a, c, e, f⟩ := h b R hb
    ⟨fun x => Nat.le_trans (a x) le, fun x => Nat.le_trans (c x) le, fun x => Nat.le_trans (e x) le,
      fun x => Nat.le_trans (f x) le⟩

/-- `map_delete_upper_key` for every recursive group, for one mode. -/
theorem g_delete_upper_key_mdUO {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key : Term} (cm : Canonical map) (ck : Canonical key)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    {md : String} (hmd : Mode md) :
    ∃ B, ∀ m, B ≤ m → ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key (.atom "delete") (.atom md) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update/5» (D m) map (upper key) (.atom "delete") (.atom md)
          (.atom "true") = .ok (.tuple #[T₂, R₂, er₂]) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) T T₂ = .ok (.atom "true") ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨Bk, s, rs', neg', ds', runK, hs, ok', nr', na'⟩ := gkey_gformUK cn rn d ck hGk
  obtain ⟨rk₂, rfl⟩ := atoms_of ok'.hrs
  obtain ⟨Ds₂, rfl, -⟩ := ds_of ok'.hds
  have nr₂ : ∀ N', neg' = .map N' → rk₂ = [] := fun N' e => by have := nr' N' e; cases rk₂ <;> simp_all
  obtain ⟨A, Df, nf, hsf, hKP, HR⟩ := forms_ofUK hs md hmd
  obtain ⟨rk, Os, ng, Ds, Do, rfl, gs, hkey⟩ := gform_strs hs
  have HR' : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf (gsT rk Os ng Ds Do)
        (cOp (.map []) Bool.true md) (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) nf (Df.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂ := fun m bdd dnf st₁ st₂ r₁ r₂ h₁ h₂ => HR m bdd dnf _ st₁ st₂ h₁ h₂
  obtain ⟨BG, hG'⟩ := hG
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, -⟩ := recursive_group_pkgL cn rn [map]
  rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hsS, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, -⟩
  · rcases sm with rfl | ⟨X, rfl, sX⟩
    · refine ⟨Bk, fun m hm T R er run => ?_⟩
      rw [upd5_del _ (runK m hm).1 hmd] at run
      simp [Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
    obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_put_setupUO cn rn [.map X]
    obtain ⟨tX, -⟩ := arrows_static_tda cn mt (d + 1) hsS cm (hx _ (by simp))
    obtain ⟨K₀, pl⟩ := pkL (d + 1)
    obtain ⟨J, hB⟩ := part_boundUO (.map X) rk Os ng Ds Do A Df nf rk₂ Ds₂ neg'
    obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift, obT⟩ :=
      lev (d + 1 + 1) (J + 1)
    refine ⟨Bk + K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10, fun m hm T R er run => ?_⟩
    have hk := runK m (by omega)
    rw [upd5_del _ hk.1 hmd] at run
    obtain ⟨T₂, R₂, er₂, run₂, sT, sR⟩ := g_del_static_coreUO pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tX
      sX gs ok' nr₂ na' hkey hsf hKP hmd HR' (J := J) (by omega) hB (by omega) run
    exact ⟨T₂, R₂, er₂, by rw [upd5_del _ hk.2 hmd]; exact run₂, sT, sR⟩
  · obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_put_setupUO cn rn [.map (rmDyn X), Dy]
    obtain ⟨tS, -⟩ := arrows_static_tda cn mt (d + 1) hS cS (hx _ (by simp))
    obtain ⟨tD, shD⟩ := arrows_static_tda cn mt (d + 1) hDy cDy (hx _ (by simp))
    obtain ⟨K₀, pl⟩ := pkL (d + 1)
    obtain ⟨J₁, hB₁⟩ := part_boundUO (.map (rmDyn X)) rk Os ng Ds Do A Df nf rk₂ Ds₂ neg'
    obtain ⟨J₂, hB₂⟩ := part_boundUO Dy rk Os ng Ds Do A Df nf rk₂ Ds₂ neg'
    obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, cg, ops, lift, obT⟩ :=
      lev (d + 1 + 1) (J₁ + J₂ + 1)
    refine ⟨Bk + K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10, fun m hm T R er run => ?_⟩
    have hk := runK m (by omega)
    rw [upd5_del _ hk.1 hmd] at run
    obtain ⟨T₂, R₂, er₂, run₂, sT, sR⟩ := g_del_grad_coreUO pl sp sp' up tr mapC mono inF sub ops lift obT fT fN cg
      (fun h u => unf h u) hD tS tD shD gs ok' nr₂ na' hkey hsf hKP hmd HR' (J := J₁ + J₂) (by omega)
      (part_bound_monoUO (by omega) hB₁) (part_bound_monoUO (by omega) hB₂) (by omega) run
    exact ⟨T₂, R₂, er₂, by rw [upd5_del _ hk.2 hmd]; exact run₂, sT, sR⟩

/-- `map_delete_upper_key` for every recursive group. -/
theorem g_delete_upper_keyUO {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key : Term} (cm : Canonical map) (ck : Canonical key)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∀ md, Mode md → ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key (.atom "delete") (.atom md) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update/5» (D m) map (upper key) (.atom "delete") (.atom md)
          (.atom "true") = .ok (.tuple #[T₂, R₂, er₂]) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) T T₂ = .ok (.atom "true") ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨B₁, h₁⟩ := g_delete_upper_key_mdUO cn rn d cm ck hG hGk (md := "force") (Or.inl rfl)
  obtain ⟨B₂, h₂⟩ := g_delete_upper_key_mdUO cn rn d cm ck hG hGk (md := "keep") (Or.inr (Or.inl rfl))
  obtain ⟨B₃, h₃⟩ := g_delete_upper_key_mdUO cn rn d cm ck hG hGk (md := "reject") (Or.inr (Or.inr rfl))
  refine ⟨B₁ + B₂ + B₃, fun m hm md hmd T R er run => ?_⟩
  rcases hmd with rfl | rfl | rfl
  · exact h₁ m (by omega) run
  · exact h₂ m (by omega) run
  · exact h₃ m (by omega) run

end Elixir.STTDescrProofsTest.Nest
