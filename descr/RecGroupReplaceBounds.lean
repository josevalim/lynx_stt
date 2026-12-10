module

public import Erlang.program
public import RecGroupReplaceLaws

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The gradual laws of `tuple_replace_at/3` on the bounds, for any recursive node. -/

/-- On a gradual type of tuples of a group, replacing with a gradual value: the upper bound of the replacement is the
replacement in the upper bound with the upper bound of the value. -/
theorem g_replace_upper {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple value : Term} (ct : Canonical tuple) (cv : Canonical value) (i : Nat) :
    ∃ B, ∀ m, B ≤ m →
      «arrows_gradual?/2» (D m) tuple (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      «arrows_gradual?/2» (D m) value (.tuple #[.integer n, node]) = .ok (.atom "true") →
      ∀ R, Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) tuple (.integer i) value = .ok (.map R) →
      ∀ u uv R₂, Elixir.Module.Types.Descr.«upper_bound/1» (D m) tuple = .ok u →
        Elixir.Module.Types.Descr.«upper_bound/1» (D m) value = .ok uv →
        Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) u (.integer i) uv = .ok (.map R₂) →
        ∃ uR, Elixir.Module.Types.Descr.«upper_bound/1» (D m) (.map R) = .ok uR ∧
          Elixir.Module.Types.Descr.«equal?/2» (D m) uR (.map R₂) = .ok (.atom "true") := by
  obtain ⟨k, rk, key⟩ := tszG_run (i + 1)
  have rk' : Elixir.Module.Types.Descr.«tuple_of_size_at_least/1» (.integer ((i : Int) + 1)) =
      .ok (tszG k (i + 1)) := by simpa using rk
  obtain ⟨k', rki, keyi⟩ := tszG_run i
  -- The intermediate results, named before the invariant.
  let X₀ : List (Term × Term) := mapsOf tuple
  let U₀ : List (Term × Term) := mapsOf (upper tuple)
  let Rd₀ : List (Term × Term) := mapsOf (delU X₀ i)
  let RU₀ : List (Term × Term) := mapsOf (delU U₀ i)
  obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_del_setupXC cn rn
    ([tuple, value, insSU i (.map RU₀) (upper value)] ++
      (delNames X₀ i k ++ (delNames U₀ i k ++ insNames Rd₀ value i k')))
  have hA : ∀ a ∈ [tuple, value, insSU i (.map RU₀) (upper value)], HashD N (· ∈ L) a := fun a ma =>
    hx a (List.mem_append_left _ ma)
  have hB : ∀ a ∈ delNames X₀ i k, HashD N (· ∈ L) a := fun a ma =>
    hx a (List.mem_append_right _ (List.mem_append_left _ ma))
  have hC : ∀ a ∈ delNames U₀ i k, HashD N (· ∈ L) a := fun a ma =>
    hx a (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ma)))
  have hI : ∀ a ∈ insNames Rd₀ value i k', HashD N (· ∈ L) a := fun a ma =>
    hx a (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ma)))
  rcases gg_or cn mt pkL (n + 1) ct (hA _ (by simp)) with ⟨B, nb⟩ | gT
  · exact ⟨B, fun m hm h => absurd h (nb m hm)⟩
  rcases gg_or cn mt pkL n cv (hA _ (by simp)) with ⟨B, nb⟩ | gV
  · exact ⟨B, fun m hm _ h => absurd h (nb m hm)⟩
  rcases gT.shape with rfl | ⟨X, rfl⟩
  · refine ⟨0, fun m _ _ _ R h => ?_⟩
    simp [Elixir.Module.Types.Descr.«tuple_replace_at/3», Elixir.Module.Types.Descr.«tuple_delete_at/2»,
      Erlang.erlang.«is_map/1», Erlang.erlang.«==/2», Lynx.Except.orElse, Erlang.erlang.«is_integer/1»,
      Lynx.Except.andAlso] at h
  obtain ⟨K₀, pl₀⟩ := pkL (n + 1)
  obtain ⟨K₁, pl₁⟩ := pkL n
  rcases GG.up_shape gT with hu | ⟨U, hu⟩
  · refine ⟨0, fun m _ _ _ R _ u uv R₂ ru _ run₂ => ?_⟩
    rw [upper_bound_run gT.ub, hu] at ru; cases ru
    simp [Elixir.Module.Types.Descr.«tuple_replace_at/3», Elixir.Module.Types.Descr.«tuple_delete_at/2»,
      Erlang.erlang.«is_map/1», Erlang.erlang.«==/2», Lynx.Except.orElse, Erlang.erlang.«is_integer/1»,
      Lynx.Except.andAlso] at run₂
  have tU : TDA Nd L N (n + 1 + 1) (.map U) := by rw [← hu]; exact gT.up
  have sU : mapLookup U (.atom "dynamic") = none := (g_descr pl₀.pk tU).static
  have gU : GG Nd L N (n + 1 + 1) (.map U) := Or.inl ⟨tU, Or.inr ⟨U, rfl, sU⟩⟩
  have eU₀ : U₀ = U := by simp only [U₀, hu, mapsOf]
  -- The deletions from the tuples and from their upper bound.
  obtain ⟨Bd, Bj, -, del⟩ := g_del_any pkL unf lev gT i rk' key hB
  obtain ⟨BdU, BjU, -, delUp⟩ := g_del_any pkL unf lev gU i rk' key (by rw [← eU₀]; exact hC)
  -- The upper bound of the value.
  have tUV : TDA Nd L N (n + 1) (upper value) := gV.up
  have sUV : upper value = .atom "term" ∨ ∃ Z, upper value = .map Z ∧ mapLookup Z (.atom "dynamic") = none := by
    rcases GG.up_shape gV with h | ⟨Z, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨Z, h, (g_descr pl₁.pk (by rw [← h]; exact tUV)).static⟩
  -- Without a map from either deletion, no replacement gives a map.
  by_cases ex : ∃ m₀ Rd, Bd ≤ m₀ ∧
    Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m₀) (.map X) (.integer i) = .ok (.map Rd)
  rotate_left
  · refine ⟨Bd, fun m hm _ _ R run => ?_⟩
    obtain ⟨Rd, hd, -⟩ := rep_splitG run
    exact absurd ⟨m, Rd, hm, hd⟩ ex
  by_cases exU : ∃ m₀ RU, BdU ≤ m₀ ∧
    Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m₀) (.map U) (.integer i) = .ok (.map RU)
  rotate_left
  · refine ⟨BdU, fun m hm _ _ R _ u uv R₂ ru _ run₂ => ?_⟩
    rw [upper_bound_run gT.ub, hu] at ru; cases ru
    obtain ⟨RU, hd, -⟩ := rep_splitG run₂
    exact absurd ⟨m, RU, hm, hd⟩ exU
  obtain ⟨m₀, Rd, hm₀, run₀⟩ := ex
  obtain ⟨m₁, RU, hm₁, run₁⟩ := exU
  obtain ⟨eRd, -, runsD, semD⟩ := del Rd ⟨m₀, hm₀, run₀⟩
  obtain ⟨eRU, sRU, runsU, semU⟩ := delUp RU ⟨m₁, hm₁, run₁⟩
  have sRU := sRU sU
  -- The depth of the insertions.
  obtain ⟨gRd, -, uRd⟩ := semD (Bj + BjU + n + 1 + 1) (by omega)
  obtain ⟨gRU, -, uRU⟩ := semU (Bj + BjU + n + 1 + 1) (by omega)
  have tRU : TDA Nd L N (Bj + BjU + n + 1 + 1) (.map RU) := GG.static gRU sRU
  obtain ⟨K₂, pl₂⟩ := pkL (Bj + BjU + n + 1)
  have tUV' : TDA Nd L N (Bj + BjU + n + 1) (upper value) := tda_mono (by omega) tUV
  -- The insertion into the deletion from the upper bound: one static map from a bound on.
  obtain ⟨s, rs, ⟨Z, rfl, -⟩, ts⟩ := g_ins_static pl₂ tRU sRU tUV' i
  have eRU₀ : RU₀ = RU := by simp only [RU₀, eU₀, eRU, mapsOf]
  obtain ⟨tZ, semZ⟩ := ts (by
    rw [← show insSU i (.map RU) (upper value) = .map Z from unifv_eq ⟨_, rs⟩, ← eRU₀]
    exact hA _ (by simp))
  have onlyRU : ∀ w, GDen Nd L N (Bj + BjU + n + 1 + 1) (.map RU) w → ∃ u, w = gwTup u := fun w hw => by
    rw [← upper_static sRU] at hw
    obtain ⟨u, rfl, -⟩ := (uRU w).mp hw
    exact ⟨u, rfl⟩
  have sR₂ : ∀ w, GDen Nd L N (Bj + BjU + n + 1 + 1) (.map Z) w ↔ ∃ u, w = gwTup u ∧
      Ins (fun v => GDen Nd L N (Bj + BjU + n + 1 + 1) (upper (.map Rd)) (gwTup v)) i
        (GDen Nd L N (Bj + BjU + n + 1 + 1) (upper value)) u := by
    intro w
    rw [semZ onlyRU w]
    refine exists_congr fun u => and_congr_right fun _ => ins_iff (fun v => ?_) (fun _ => Iff.rfl)
    rw [← upper_static sRU, uRU, uRd, hu, upper_static sU]
  -- The insertion into the deletion from the tuples.
  have eRd₀ : Rd₀ = Rd := by simp only [Rd₀, X₀, mapsOf, eRd]
  obtain ⟨Bc, core⟩ := g_ins_upper_core pkL unf lev gRd (gg_monoR pkL (by omega) gV) i rki keyi
    (by rw [← eRd₀]; exact hI) tZ sR₂
  refine ⟨Bd + BdU + Bc + K₂ + K₂ + 6, fun m hm _ _ R run u uv R₂ ru ruv run₂ => ?_⟩
  rw [upper_bound_run gT.ub, hu] at ru; cases ru
  rw [upper_bound_run gV.ub] at ruv; cases ruv
  obtain ⟨Rd', hd, hi⟩ := rep_splitG run
  rw [runsD m (by omega)] at hd; cases hd
  obtain ⟨RU', hdU, hiU⟩ := rep_splitG run₂
  rw [runsU m (by omega)] at hdU; cases hdU
  rw [insert_at_static _ _ _ sUV] at hiU
  obtain ⟨-, -, srun, -⟩ := g_insert_tuple pl₂ tRU sRU tUV' i (by omega) hiU
  cases Except.ok.inj ((rs m (by omega)).symm.trans srun)
  exact core m (by omega) R hi

/-- On a gradual type of tuples of a group, replacing with a static value: the lower bound of the replacement is the
replacement in the lower bound. -/
theorem g_replace_lower {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple value : Term} (ct : Canonical tuple) (cv : Canonical value)
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (i : Nat) :
    ∃ B, ∀ m, B ≤ m →
      «arrows_gradual?/2» (D m) tuple (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      ∀ R, Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) tuple (.integer i) value = .ok (.map R) →
      ∀ l R₂, Elixir.Module.Types.Descr.«lower_bound/1» (D m) tuple = .ok l →
        Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) l (.integer i) value = .ok (.map R₂) →
        ∃ lR, Elixir.Module.Types.Descr.«lower_bound/1» (D m) (.map R) = .ok lR ∧
          Elixir.Module.Types.Descr.«equal?/2» (D m) lR (.map R₂) = .ok (.atom "true") := by
  obtain ⟨k, rk, key⟩ := tszG_run (i + 1)
  have rk' : Elixir.Module.Types.Descr.«tuple_of_size_at_least/1» (.integer ((i : Int) + 1)) =
      .ok (tszG k (i + 1)) := by simpa using rk
  obtain ⟨k', rki, keyi⟩ := tszG_run i
  -- The intermediate results, named before the invariant.
  let X₀ : List (Term × Term) := mapsOf tuple
  let S₀ : List (Term × Term) := rmDyn X₀
  let Rd₀ : List (Term × Term) := mapsOf (delU X₀ i)
  let RS₀ : List (Term × Term) := mapsOf (delU S₀ i)
  obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_del_setupXC cn rn
    ([tuple, value, insSU i (.map RS₀) value] ++
      (delNames X₀ i k ++ (delNames S₀ i k ++ insNames Rd₀ value i k')))
  have hA : ∀ a ∈ [tuple, value, insSU i (.map RS₀) value], HashD N (· ∈ L) a := fun a ma =>
    hx a (List.mem_append_left _ ma)
  have hB : ∀ a ∈ delNames X₀ i k, HashD N (· ∈ L) a := fun a ma =>
    hx a (List.mem_append_right _ (List.mem_append_left _ ma))
  have hC : ∀ a ∈ delNames S₀ i k, HashD N (· ∈ L) a := fun a ma =>
    hx a (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ma)))
  have hI : ∀ a ∈ insNames Rd₀ value i k', HashD N (· ∈ L) a := fun a ma =>
    hx a (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ma)))
  obtain ⟨tV, sV⟩ := arrows_static_tda cn mt n hv cv (hA _ (by simp))
  rcases gg_or cn mt pkL (n + 1) ct (hA _ (by simp)) with ⟨B, nb⟩ | gT
  · exact ⟨B, fun m hm h => absurd h (nb m hm)⟩
  rcases gT.shape with rfl | ⟨X, rfl⟩
  · refine ⟨0, fun m _ _ R h => ?_⟩
    simp [Elixir.Module.Types.Descr.«tuple_replace_at/3», Elixir.Module.Types.Descr.«tuple_delete_at/2»,
      Erlang.erlang.«is_map/1», Erlang.erlang.«==/2», Lynx.Except.orElse, Erlang.erlang.«is_integer/1»,
      Lynx.Except.andAlso] at h
  obtain ⟨K₀, pl₀⟩ := pkL (n + 1)
  obtain ⟨tS, -⟩ := gg_parts pl₀ gT
  have sS : mapLookup (rmDyn X) (.atom "dynamic") = none := (g_descr pl₀.pk tS).static
  have gS : GG Nd L N (n + 1 + 1) (.map (rmDyn X)) := Or.inl ⟨tS, Or.inr ⟨_, rfl, sS⟩⟩
  -- The deletions from the tuples and from their lower bound.
  obtain ⟨Bd, Bj, -, del⟩ := g_del_any pkL unf lev gT i rk' key hB
  obtain ⟨BdS, BjS, -, delLo⟩ := g_del_any pkL unf lev gS i rk' key hC
  -- Without a map from either deletion, no replacement gives a map.
  by_cases ex : ∃ m₀ Rd, Bd ≤ m₀ ∧
    Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m₀) (.map X) (.integer i) = .ok (.map Rd)
  rotate_left
  · refine ⟨Bd, fun m hm _ R run => ?_⟩
    obtain ⟨Rd, hd, -⟩ := rep_splitG run
    exact absurd ⟨m, Rd, hm, hd⟩ ex
  by_cases exS : ∃ m₀ RS, BdS ≤ m₀ ∧
    Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m₀) (.map (rmDyn X)) (.integer i) = .ok (.map RS)
  rotate_left
  · refine ⟨BdS, fun m hm _ R _ l R₂ rl run₂ => ?_⟩
    rw [lower_bound_run (Or.inr ⟨X, rfl⟩)] at rl; cases rl
    obtain ⟨RS, hd, -⟩ := rep_splitG (X := rmDyn X) run₂
    exact absurd ⟨m, RS, hm, hd⟩ exS
  obtain ⟨m₀, Rd, hm₀, run₀⟩ := ex
  obtain ⟨m₁, RS, hm₁, run₁⟩ := exS
  obtain ⟨eRd, -, runsD, semD⟩ := del Rd ⟨m₀, hm₀, run₀⟩
  obtain ⟨eRS, sRS, runsS, semS⟩ := delLo RS ⟨m₁, hm₁, run₁⟩
  have sRS := sRS sS
  -- The depth of the insertions.
  obtain ⟨gRd, lRd, -⟩ := semD (Bj + BjS + n + 1 + 1) (by omega)
  obtain ⟨gRS, lRS, -⟩ := semS (Bj + BjS + n + 1 + 1) (by omega)
  have tRS : TDA Nd L N (Bj + BjS + n + 1 + 1) (.map RS) := GG.static gRS sRS
  obtain ⟨K₂, pl₂⟩ := pkL (Bj + BjS + n + 1)
  have tV' : TDA Nd L N (Bj + BjS + n + 1) value := tda_mono (by omega) tV
  -- The insertion into the deletion from the lower bound: one static map from a bound on.
  obtain ⟨s, rs, ⟨Z, rfl, -⟩, ts⟩ := g_ins_static pl₂ tRS sRS tV' i
  have eRS₀ : RS₀ = RS := by simp only [RS₀, S₀, X₀, mapsOf, eRS]
  obtain ⟨tZ, semZ⟩ := ts (by
    rw [← show insSU i (.map RS) value = .map Z from unifv_eq ⟨_, rs⟩, ← eRS₀]
    exact hA _ (by simp))
  have onlyRS : ∀ w, GDen Nd L N (Bj + BjS + n + 1 + 1) (.map RS) w → ∃ u, w = gwTup u := fun w hw => by
    rw [← lower_static sRS] at hw
    obtain ⟨u, rfl, -⟩ := (lRS w).mp hw
    exact ⟨u, rfl⟩
  have sR₂ : ∀ w, GDen Nd L N (Bj + BjS + n + 1 + 1) (.map Z) w ↔ ∃ u, w = gwTup u ∧
      Ins (fun v => GDen Nd L N (Bj + BjS + n + 1 + 1) (lower (.map Rd)) (gwTup v)) i
        (GDen Nd L N (Bj + BjS + n + 1 + 1) value) u := by
    intro w
    rw [semZ onlyRS w]
    refine exists_congr fun u => and_congr_right fun _ => ins_iff (fun v => ?_) (fun _ => Iff.rfl)
    rw [← lower_static sRS, lRS, lRd, lower_static sS]
    rfl
  -- The insertion into the deletion from the tuples.
  have eRd₀ : Rd₀ = Rd := by simp only [Rd₀, X₀, mapsOf, eRd]
  obtain ⟨Bc, core⟩ := g_ins_lower_core pkL unf lev gRd tV' sV i rki keyi (by rw [← eRd₀]; exact hI) tZ sR₂
  refine ⟨Bd + BdS + Bc + K₂ + K₂ + 6, fun m hm _ R run l R₂ rl run₂ => ?_⟩
  rw [lower_bound_run (Or.inr ⟨X, rfl⟩)] at rl; cases rl
  obtain ⟨Rd', hd, hi⟩ := rep_splitG run
  rw [runsD m (by omega)] at hd; cases hd
  obtain ⟨RS', hdS, hiS⟩ := rep_splitG (X := rmDyn X) run₂
  rw [runsS m (by omega)] at hdS; cases hdS
  rw [insert_at_static _ _ _ sV] at hiS
  obtain ⟨-, -, srun, -⟩ := g_insert_tuple pl₂ tRS sRS tV' i (by omega) hiS
  cases Except.ok.inj ((rs m (by omega)).symm.trans srun)
  exact core m (by omega) R hi

end Elixir.STTDescrProofsTest.Nest
