module

public import Erlang.program
public import RecGroupReplaceLaws

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `tuple_delete_at/2` keeps the order of precision on the gradual types of a group, for any recursive node: it gives a
map exactly when the lower bound holds only tuples longer than the index and the upper bound one (`DelOk`), which less
precise types keep, and the bounds of the results are the deletions from the bounds. -/

/-- A value of the top type that is not a tuple. -/
theorem term_not_tup {Nd L : List Term} {N d : Nat} (h : ∀ w, GDen Nd L N d (.atom "term") w → ∃ u, w = gwTup u)
    {K : Nat} (pk : GPkg Nd L N d K) : False := by
  obtain ⟨u, e⟩ := h ⟨.atm .nil, wf_atm _⟩ ((tyBase pk.gc).den_term _)
  have := congrArg Subtype.val e
  simp [gwTup] at this

/-- Deleting from less precise gradual tuples of a group gives a map, and less precise results. -/
theorem g_delete_precise {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple tuple₂ : Term} (ct : Canonical tuple) (ct₂ : Canonical tuple₂) (i : Nat) :
    ∃ B, ∀ m, B ≤ m →
      «arrows_gradual?/2» (D m) tuple (.tuple #[.integer n, node]) = .ok (.atom "true") →
      «arrows_gradual?/2» (D m) tuple₂ (.tuple #[.integer n, node]) = .ok (.atom "true") →
      «precise?/2» (D m) tuple tuple₂ = .ok (.atom "true") →
      ∀ R, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) tuple (.integer i) = .ok (.map R) →
      ∃ R₂, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) tuple₂ (.integer i) = .ok (.map R₂) ∧
        «precise?/2» (D m) (.map R) (.map R₂) = .ok (.atom "true") := by
  obtain ⟨k, rk, key⟩ := tszG_run (i + 1)
  have rk' : Elixir.Module.Types.Descr.«tuple_of_size_at_least/1» (.integer ((i : Int) + 1)) =
      .ok (tszG k (i + 1)) := by simpa using rk
  let X₀ : List (Term × Term) := mapsOf tuple
  let X₂₀ : List (Term × Term) := mapsOf tuple₂
  obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_del_setupXC cn rn
    ([tuple, tuple₂] ++ (delNames X₀ i k ++ delNames X₂₀ i k))
  have hA : ∀ a ∈ [tuple, tuple₂], HashD N (· ∈ L) a := fun a ma => hx a (List.mem_append_left _ ma)
  have hB : ∀ a ∈ delNames X₀ i k, HashD N (· ∈ L) a := fun a ma =>
    hx a (List.mem_append_right _ (List.mem_append_left _ ma))
  have hB₂ : ∀ a ∈ delNames X₂₀ i k, HashD N (· ∈ L) a := fun a ma =>
    hx a (List.mem_append_right _ (List.mem_append_right _ ma))
  rcases gg_or cn mt pkL n ct (hA _ (by simp)) with ⟨B, nb⟩ | gT
  · exact ⟨B, fun m hm h => absurd h (nb m hm)⟩
  rcases gg_or cn mt pkL n ct₂ (hA _ (by simp)) with ⟨B, nb⟩ | gT₂
  · exact ⟨B, fun m hm _ h => absurd h (nb m hm)⟩
  obtain ⟨K₀, pl₀⟩ := pkL n
  rcases gT.shape with rfl | ⟨X, rfl⟩
  · refine ⟨0, fun m _ _ _ _ R h => ?_⟩
    rw [Elixir.Module.Types.Descr.«tuple_delete_at/2».eq_def] at h
    simp at h
  obtain ⟨Bd, Bj, iff₁, del₁⟩ := g_del_any pkL unf lev gT i rk' key hB
  rcases gT₂.shape with rfl | ⟨X₂, rfl⟩
  · -- The top type is less precise only than types whose lower bound is the top type: no map.
    refine ⟨Bd + K₀, fun m hm _ _ pr R run => ?_⟩
    obtain ⟨lo, -⟩ := gg_precise_ok pl₀.pk gT gT₂ (by omega) pr
    have ok := (iff₁ m (by omega)).mp ⟨R, run⟩
    exact (term_not_tup (fun w hw => let ⟨u, e, _⟩ := ok.1 w (lo w hw); ⟨u, e⟩) pl₀.pk).elim
  obtain ⟨Bd₂, Bj₂, iff₂, del₂⟩ := g_del_any pkL unf lev gT₂ i rk' key hB₂
  obtain ⟨K₁, pl₁⟩ := pkL (Bj + Bj₂ + n)
  refine ⟨Bd + Bd₂ + K₀ + K₁, fun m hm _ _ pr R run => ?_⟩
  obtain ⟨lo, up⟩ := gg_precise_ok pl₀.pk gT gT₂ (by omega) pr
  have ok₁ : DelOk Nd L N (n + 1) X i := (iff₁ m (by omega)).mp ⟨R, run⟩
  have ok₂ : DelOk Nd L N (n + 1) X₂ i :=
    ⟨fun w hw => ok₁.1 w (lo w hw), let ⟨u, hu, l⟩ := ok₁.2; ⟨u, up _ hu, l⟩⟩
  obtain ⟨R₂, run₂⟩ := (iff₂ m (by omega)).mpr ok₂
  obtain ⟨-, -, -, sem₁⟩ := del₁ R ⟨m, by omega, run⟩
  obtain ⟨-, -, -, sem₂⟩ := del₂ R₂ ⟨m, by omega, run₂⟩
  obtain ⟨g₁, l₁, u₁⟩ := sem₁ (Bj + Bj₂ + n + 1) (by omega)
  obtain ⟨g₂, l₂, u₂⟩ := sem₂ (Bj + Bj₂ + n + 1) (by omega)
  refine ⟨R₂, run₂, gg_precise_true pl₁.pk g₁ g₂ (by omega) (fun w hw => ?_) (fun w hw => ?_)⟩
  · rw [l₂] at hw
    rw [l₁]
    obtain ⟨u, rfl, v₁, y, v₂, e, len, h⟩ := hw
    exact ⟨u, rfl, v₁, y, v₂, e, len, lo _ h⟩
  · rw [u₁] at hw
    rw [u₂]
    obtain ⟨u, rfl, v₁, y, v₂, e, len, h⟩ := hw
    exact ⟨u, rfl, v₁, y, v₂, e, len, up _ h⟩

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-- When `tuple_insert_at_checked/3` at `i` gives a map on a gradual type of a group: the values of its lower bound
are tuples of at least `i` elements, and its upper bound holds one. -/
def InsOk (Nd L : List Term) (N d : Nat) (X : List (Term × Term)) (i : Nat) : Prop :=
  (∀ w, GDen Nd L N d (lower (.map X)) w → ∃ u, w = gwTup u ∧ i ≤ u.length) ∧
    ∃ u, GDen Nd L N d (upper (.map X)) (gwTup u) ∧ i ≤ u.length

/-- `tuple_insert_at_checked/3` on a static map, with its checks computed. -/
theorem checked_static_red {d : Dispatcher} {X : List (Term × Term)} (sD : mapLookup X (.atom "dynamic") = none)
    (hk : Elixir.Module.Types.Descr.«descr_key?/2» (.map X) (.atom "tuple") = .ok (.atom "true")) {c : Bool}
    (hc : Elixir.Module.Types.Descr.«non_empty_tuple_only?/1» d (.map X) = .ok (boolAtom c)) {i : Nat} {sz : Bool}
    (hs : Lynx.Except.orElse (Erlang.erlang.«==/2» (.integer i) (.integer 0))
      (Elixir.Module.Types.Descr.«tuple_of_size_at_least_static?/2» d (.map X) (.integer i)) = .ok (boolAtom sz))
    (x : Term) :
    Elixir.Module.Types.Descr.«tuple_insert_at_checked/3» d (.map X) (.integer i) x =
      if c = Bool.true ∧ sz = Bool.true then Elixir.Module.Types.Descr.«tuple_insert_static/3» d (.map X) (.integer i) x
      else if c = Bool.true then .ok (.atom "badindex") else .ok (.atom "badtuple") := by
  unfold Elixir.Module.Types.Descr.«tuple_insert_at_checked/3»
  simp only [Erlang.maps.«take/2», sD, Lynx.Except.ok_bind, hk, hc, hs]
  cases c <;> cases sz <;> simp [Lynx.Except.andAlso, boolAtom, Lynx.Except.guard, Erlang.erlang.«/=/2», pure,
    Except.pure, Lynx.Except.tryWith]

/-- From a bound on, `tuple_insert_at_checked/3` of a static value of a group into a gradual map type of a group gives a
map exactly when `InsOk` holds. -/
theorem g_ins_grad_iff {Nd L : List Term} {N : Nat} (pkL : ∀ d, ∃ K, GPkgL Nd L N d K)
    (unf : ∀ {j a} {A : List (Term × Term)}, TDA Nd L N j a → (∀ m, 3 ≤ m → Unf (D m) a A) →
      TDA Nd L N j (.map A))
    (lev : DLevC Nd L N) {n : Nat}
    {X : List (Term × Term)} (gX : GG Nd L N (n + 1) (.map X)) {Dy : Term}
    (hD : mapLookup X (.atom "dynamic") = some Dy) {x : Term} (hx : TDA Nd L N n x) (i : Nat) {k : Int}
    (rk : Elixir.Module.Types.Descr.«tuple_of_size_at_least/1» (.integer i) = .ok (tszG k i))
    (key : KeyOk (.tuple #[.integer k, .atom "open", Term.list (List.replicate i (.atom "term"))]))
    (hT : HashD N (· ∈ L) (tszG k i))
    (h₁ : ∀ c, (∃ B, ∀ m, B ≤ m →
      Elixir.Module.Types.Descr.«opt_intersection/2» (D m) Dy (tszG k i) = .ok c) → HashD N (· ∈ L) c)
    (h₂ : ∀ c s, (∃ B, ∀ m, B ≤ m →
      Elixir.Module.Types.Descr.«opt_intersection/2» (D m) Dy (tszG k i) = .ok c) →
      (∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«tuple_insert_static/3» (D m) c (.integer i) x = .ok s) →
      HashD N (· ∈ L) s)
    (h₃ : ∀ s, (∃ B, ∀ m, B ≤ m →
      Elixir.Module.Types.Descr.«tuple_insert_static/3» (D m) (.map (rmDyn X)) (.integer i) x = .ok s) →
      HashD N (· ∈ L) s) :
    ∃ B, ∀ m, B ≤ m → ((∃ R, Elixir.Module.Types.Descr.«tuple_insert_at_checked/3» (D m) (.map X) (.integer i) x =
      .ok (.map R)) ↔ InsOk Nd L N (n + 1) X i) := by
  obtain ⟨K₀, pl₀⟩ := pkL n
  have pk₀ := pl₀.pk
  obtain ⟨tS, tD⟩ := gg_parts pl₀ gX
  obtain ⟨tDy, shD⟩ := tD Dy hD
  have sS : mapLookup (rmDyn X) (.atom "dynamic") = none := (g_descr pk₀ tS).static
  have shD' : Dy = .atom "term" ∨ ∃ B, Dy = .map B ∧ mapLookup B (.atom "dynamic") = none := by
    rcases shD with rfl | ⟨B, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨B, rfl, (g_descr pk₀ tDy).static⟩
  obtain ⟨tT, sT⟩ := tszG_tda pk₀ key hT
  obtain ⟨K, Kp, Kl, Kg, Kz, Fn, Ty, Tp, Tz, F, G, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, cg, ops, lift,
    gmono, gTy, gob, gfu, tG, spZ, zU, mapZ, trZ, Bz, hBz⟩ := lev (n + 1) 1 0
  have gOf : ∀ {j a}, F j a → G 0 a := fun h => lvl_le gmono (Nat.zero_le 0) (gTy (sub h))
  -- The intersection of the dynamic part with the tuples long enough.
  obtain ⟨c₁, hc₁, rc₁, sc₁⟩ := (ops 0 (by omega)).opt_interU (inF tDy) (inF tT)
  have rc₁' : ∀ m, Kl ≤ m →
      Elixir.Module.Types.Descr.«opt_intersection/2» (D m) Dy (tszG k i) = .ok c₁ := fun m hm => by
    simpa [Elixir.Module.Types.Descr.«opt_intersection/2»] using rc₁ m hm
  obtain ⟨C, rfl⟩ := opt_inter_map_out (D Kl) shD' (Y := [(.atom "tuple", .tuple #[.integer k, .atom "open",
    Term.list (List.replicate i (.atom "term"))])]) (by simp [mapLookup]) (rc₁' Kl (Nat.le_refl _))
  obtain ⟨tC, sC⟩ := hBz (zU (gOf hc₁)) (h₁ _ ⟨Kl, rc₁'⟩) (Bz + n + 1) (by omega)
  have semC : ∀ w, GDen Nd L N (Bz + n + 1) (.map C) w ↔
      GDen Nd L N (n + 1) Dy w ∧ GDen Nd L N (n + 1) (tszG k i) w := fun w => by
    rw [← sC w, ← trZ (gOf hc₁) w, ← tG (sub hc₁) w, lift tDy, lift tT]
    exact sc₁ w
  have onlyC : ∀ w, GDen Nd L N (Bz + n + 1) (.map C) w → ∃ u, w = gwTup u := fun w hw => by
    obtain ⟨u, rfl, -⟩ := (sT w).mp ((semC w).mp hw).2
    exact ⟨u, rfl⟩
  have upx : ∀ y, GDen Nd L N (Bz + n + 1) x y ↔ GDen Nd L N (n + 1) x y := fun y =>
    (gden_up pkL (show n + 1 ≤ Bz + n + 1 by omega) (tda_mono (Nat.le_succ n) hx) y).symm
  -- The insertion into the intersection, at depth `Bz + n + 1`.
  obtain ⟨K₁, pl₁⟩ := pkL (Bz + n)
  obtain ⟨c₂, rc₂, ⟨C₂, rfl, sC₂⟩, tc₂⟩ := g_ins_static pl₁ tC (g_descr pl₁.pk tC).static
    (tda_mono (show n ≤ Bz + n by omega) hx) i
  obtain ⟨tC₂, semC₂⟩ := tc₂ (h₂ _ _ ⟨Kl, rc₁'⟩ ⟨_, rc₂⟩)
  -- The insertion into the static part.
  obtain ⟨sr, rsr, ⟨SR, rfl, sSR⟩, tsr⟩ := g_ins_static pl₀ tS sS hx i
  obtain ⟨tSR, semSR⟩ := tsr (h₃ _ ⟨_, rsr⟩)
  obtain ⟨inc, -⟩ : GSub Nd L N (n + 1) (.map (rmDyn X)) Dy ∧ True := by
    rcases gX with ⟨-, h | ⟨A, e, sA⟩⟩ | ⟨X', Dy', e, hD', -, -, inc, -, -⟩
    · cases h
    · cases e; rw [sA] at hD; cases hD
    · cases e; rw [hD] at hD'; cases hD'; exact ⟨inc, trivial⟩
  -- The union, at depth `Bz + n + 1`.
  obtain ⟨K₃, -, Kl₃, -, -, Fn₃, Ty₃, -, -, F₃, -, sp₃, -, -, -, -, mono₃, fT₃, fN₃, inF₃, sub₃, cg₃, ops₃,
    lift₃, -⟩ := lev (Bz + n + 1) 1 0
  have tSR' : TDA Nd L N (Bz + n + 1) (.map SR) := tda_mono (by omega) tSR
  have uni : ∀ m, Kl₃ + 3 ≤ m → ∃ U, Elixir.Module.Types.Descr.«opt_union/2» (D m)
      (.map [(.atom "dynamic", .map C₂)]) (.map SR) = .ok (.map U) := fun m hm => by
    obtain ⟨c, rc, -⟩ := g_dyn_unionGT pl₁.pk sp₃ mono₃ fT₃ fN₃ inF₃ sub₃ cg₃ ops₃ lift₃ (fun h u => unf h u) (M := 0)
      (inF₃ tC₂) (Or.inr ⟨C₂, rfl, sC₂⟩) (inF₃ tSR') (m := m) hm
    obtain ⟨U, rfl⟩ := opt_union_wrap_out rc
    exact ⟨U, rc⟩
  -- The checks of the gradual branch.
  have sS' : DescrT Nd L N n (rmDyn X) := tda_succ_fields pk₀.gc.shape tS
  have tR : TDA Nd L N (n + 1) (.map (rmT (rmDyn X))) := tda_map (descrC_rmT sS') (hashD_rmT (tda_hashD tS))
  obtain ⟨kd, rkd⟩ : ∃ kd : Bool, Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "tuple") =
      .ok (boolAtom kd) := by
    rcases shD with rfl | ⟨DX, rfl⟩
    · exact ⟨Bool.true, rfl⟩
    · refine ⟨(mapLookup DX (.atom "tuple")).isSome, ?_⟩
      cases h : (mapLookup DX (.atom "tuple")).isSome <;>
        simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, boolAtom, h]
  obtain ⟨szv, hsz⟩ : ∃ b, bp (∀ u, GDen Nd L N (n + 1) (.map (rmDyn X)) (gwTup u) → i ≤ u.length) = b := ⟨_, rfl⟩
  have rsz : ∀ m, K₀ + K₀ + 3 + Kp + Kl + K + 1 ≤ m →
      Lynx.Except.orElse (Erlang.erlang.«==/2» (.integer i) (.integer 0))
        (Elixir.Module.Types.Descr.«tuple_of_size_at_least_static?/2» (D m) (.map (rmDyn X)) (.integer i)) =
        .ok (boolAtom szv) := by
    intro m hm
    by_cases z : i = 0
    · subst z
      have : szv = Bool.true := by rw [← hsz]; exact bp_true.mpr fun u _ => Nat.zero_le _
      subst this
      simp [Lynx.Except.orElse, Erlang.erlang.«==/2», boolAtom]
    · have eq0 : Erlang.erlang.«==/2» (.integer (i : Int)) (.integer 0) = .ok (.atom "false") := by
        simp [Erlang.erlang.«==/2»]; omega
      obtain ⟨sz, rs, ssz⟩ := g_size1 pl₀ sp sp' up tr mapC mono inF sub ops lift tS i (by omega) (m := m) hm
      have e : sz = szv := by rw [← hsz]; exact Bool.eq_iff_iff.mpr (ssz.trans bp_true.symm)
      subst e
      rw [eq0]; simpa [Lynx.Except.orElse] using rs
  have wrap : getMapKeys [.atom "dynamic"] (.map C₂) = [] := by simp [getMapKeys_single, sC₂]
  obtain ⟨b₁, hb₁⟩ : ∃ b, bp (∀ w, ¬GDen Nd L N (n + 1) (.map (rmT (rmDyn X))) w) = b := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b, bp (∀ w, ¬GDen Nd L N (Bz + n + 1) (.map C) w) = b := ⟨_, rfl⟩
  obtain ⟨b₃, hb₃⟩ : ∃ b, bp (∀ w, ¬GDen Nd L N (n + 1) (.map (rmDyn X)) w) = b := ⟨_, rfl⟩
  refine ⟨K₀ + K₀ + 6 + (K₁ + K₁ + 6) + Kl + K + Kp + Kl₃ + 3, fun m hm => ?_⟩
  obtain ⟨U, rU⟩ := uni m (by omega)
  have key : (∃ R, Elixir.Module.Types.Descr.«tuple_insert_at_checked/3» (D m) (.map X) (.integer i) x =
      .ok (.map R)) ↔ (kd = Bool.true ∧ b₁ = Bool.true ∧ szv = Bool.true ∧ ¬(b₂ = Bool.true ∧ b₃ = Bool.true)) := by
    unfold Elixir.Module.Types.Descr.«tuple_insert_at_checked/3»
    simp only [Erlang.maps.«take/2», hD, Elixir.Module.Types.Descr.«tuple_only?/1», Erlang.maps.«remove/2»,
      equalExact_eq_decide]
    simp only [filter_dyn, filter_t, rkd, g_empty1 pk₀ tR (show K₀ ≤ m by omega), rsz m (by omega),
      rsr m (by omega), rk, Elixir.Module.Types.Descr.«opt_intersection/2», rc₁ m (by omega),
      g_empty1 pl₁.pk tC (show K₁ ≤ m by omega), g_empty1 pk₀ tS (show K₀ ≤ m by omega), rc₂ m (by omega), wrap,
      Lynx.Except.ok_bind, hb₁, hb₂, hb₃]
    cases kd <;> cases b₁ <;> cases szv <;> cases b₂ <;> cases b₃ <;>
      simp [boolAtom, Lynx.Except.andAlso, Erlang.erlang.«/=/2», Lynx.Term.isMember, rU]
  rw [key]
  have e₁ : b₁ = Bool.true ↔ ∀ w, ¬GDen Nd L N (n + 1) (.map (rmT (rmDyn X))) w := by rw [← hb₁]; exact bp_true
  have e₂ : b₂ = Bool.true ↔ ∀ w, ¬GDen Nd L N (Bz + n + 1) (.map C) w := by rw [← hb₂]; exact bp_true
  have e₃ : b₃ = Bool.true ↔ ∀ w, ¬GDen Nd L N (n + 1) (.map (rmDyn X)) w := by rw [← hb₃]; exact bp_true
  have es : szv = Bool.true ↔ ∀ u, GDen Nd L N (n + 1) (.map (rmDyn X)) (gwTup u) → i ≤ u.length := by
    rw [← hsz]; exact bp_true
  have tupS : (∀ w, ¬GDen Nd L N (n + 1) (.map (rmT (rmDyn X))) w) ↔
      ∀ w, GDen Nd L N (n + 1) (.map (rmDyn X)) w → ∃ u, w = gwTup u := by
    constructor
    · intro h w hw
      by_cases ht : (gptW (TDA Nd L N (n + 1)) Nd nodeExp w).1.1 = "tuple"
      · exact gw_tuple ht
      · exact absurd ((gden_rmT pk₀ (rmDyn X) w).mpr ⟨hw, ht⟩) (h w)
    · intro h w hw
      obtain ⟨hw', ht⟩ := (gden_rmT pk₀ (rmDyn X) w).mp hw
      obtain ⟨u, rfl⟩ := h w hw'
      exact ht (by rw [gptW_tup])
  have longT : ∀ u, GDen Nd L N (n + 1) Dy (gwTup u) → i ≤ u.length →
      GDen Nd L N (Bz + n + 1) (.map C) (gwTup u) := fun u h l =>
    (semC _).mpr ⟨h, (sT _).mpr ⟨u, rfl, l⟩⟩
  unfold InsOk
  rw [upper_dyn hD]
  constructor
  · rintro ⟨-, h₁', hs', h₂₃⟩
    refine ⟨fun w hw => ?_, ?_⟩
    · obtain ⟨u, rfl⟩ := (tupS.mp (e₁.mp h₁')) w hw
      exact ⟨u, rfl, es.mp hs' u hw⟩
    · by_cases c₂ : b₂ = Bool.true
      · have n₃ : ¬b₃ = Bool.true := fun h => h₂₃ ⟨c₂, h⟩
        obtain ⟨w, hw⟩ : ∃ w, GDen Nd L N (n + 1) (.map (rmDyn X)) w :=
          Classical.byContradiction fun hne => n₃ (e₃.mpr fun w hw => hne ⟨w, hw⟩)
        obtain ⟨u, rfl⟩ := (tupS.mp (e₁.mp h₁')) w hw
        exact ⟨u, inc _ hw, es.mp hs' u hw⟩
      · obtain ⟨w, hw⟩ : ∃ w, GDen Nd L N (Bz + n + 1) (.map C) w :=
          Classical.byContradiction fun hne => c₂ (e₂.mpr fun w hw => hne ⟨w, hw⟩)
        obtain ⟨hDy, hT'⟩ := (semC w).mp hw
        obtain ⟨u, rfl, l⟩ := (sT _).mp hT'
        exact ⟨u, hDy, l⟩
  · rintro ⟨hl, u, hu, l⟩
    refine ⟨?_, e₁.mpr (tupS.mpr fun w hw => let ⟨u, e, _⟩ := hl w hw; ⟨u, e⟩),
      es.mpr fun u hu => let ⟨u', e, l⟩ := hl _ hu; by rw [gwTup_inj e]; exact l,
      fun h => (e₂.mp h.1) _ (longT u hu l)⟩
    rcases shD with rfl | ⟨DX, rfl⟩
    · have e : Elixir.Module.Types.Descr.«descr_key?/2» (.atom "term") (.atom "tuple") =
          .ok (boolAtom Bool.true) := rfl
      rw [e] at rkd
      cases kd <;> simp [boolAtom] at rkd ⊢
    · have e : Elixir.Module.Types.Descr.«descr_key?/2» (.map DX) (.atom "tuple") =
          .ok (boolAtom (mapLookup DX (.atom "tuple")).isSome) := by
        cases h : (mapLookup DX (.atom "tuple")).isSome <;>
          simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, boolAtom, h]
      rw [e] at rkd
      cases h : mapLookup DX (.atom "tuple") with
      | none => exact absurd hu (gden_tup_none pl₀ h u)
      | some b =>
        rw [h] at rkd
        cases kd <;> simp [boolAtom] at rkd ⊢

/-- From a bound on, `tuple_insert_at_checked/3` of a value of a group into a static map type of a group gives a map
exactly when `InsOk` holds. -/
theorem g_ins_static_iff {Nd L : List Term} {N : Nat} (pkL : ∀ d, ∃ K, GPkgL Nd L N d K) (lev : DLevC Nd L N)
    {n : Nat} {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X)) (sD : mapLookup X (.atom "dynamic") = none)
    {x : Term} (hx : TDA Nd L N n x) (i : Nat) :
    ∃ B, ∀ m, B ≤ m → ((∃ R, Elixir.Module.Types.Descr.«tuple_insert_at_checked/3» (D m) (.map X) (.integer i) x =
      .ok (.map R)) ↔ InsOk Nd L N (n + 1) X i) := by
  obtain ⟨K₀, pl₀⟩ := pkL n
  obtain ⟨K, Kp, Kl, -, -, Fn, Ty, Tp, -, F, -, sp, sp', up, tr, mapC, mono, -, -, inF, sub, -, ops, lift, -⟩ :=
    lev (n + 1) 1 0
  obtain ⟨s, rs, ⟨Z, rfl, -⟩, -⟩ := g_ins_static pl₀ hX sD hx i
  refine ⟨K₀ + K₀ + 6 + Kp + Kl + K, fun m hm => ?_⟩
  unfold InsOk
  rw [lower_static sD, upper_static sD]
  cases hb : mapLookup X (.atom "tuple") with
  | none =>
    constructor
    · rintro ⟨R, run⟩
      have := (g_insert_tuple pl₀ hX sD hx i (by omega) run).1
      rw [hb] at this; cases this
    · rintro ⟨-, u, hu, -⟩
      exact absurd hu (gden_tup_none pl₀ hb u)
  | some b =>
    have key : Elixir.Module.Types.Descr.«descr_key?/2» (.map X) (.atom "tuple") = .ok (.atom "true") := by
      simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Term.true]
    obtain ⟨c, hc, ec⟩ := g_only_run pl₀ hX hb (m := m) (by omega)
    obtain ⟨szv, hsz⟩ : ∃ b, bp (∀ u, GDen Nd L N (n + 1) (.map X) (gwTup u) → i ≤ u.length) = b := ⟨_, rfl⟩
    have es : szv = Bool.true ↔ ∀ u, GDen Nd L N (n + 1) (.map X) (gwTup u) → i ≤ u.length := by
      rw [← hsz]; exact bp_true
    have rsz : Lynx.Except.orElse (Erlang.erlang.«==/2» (.integer i) (.integer 0))
        (Elixir.Module.Types.Descr.«tuple_of_size_at_least_static?/2» (D m) (.map X) (.integer i)) =
        .ok (boolAtom szv) := by
      by_cases z : i = 0
      · subst z
        have : szv = Bool.true := es.mpr fun u _ => Nat.zero_le _
        subst this
        simp [Lynx.Except.orElse, Erlang.erlang.«==/2», boolAtom]
      · have eq0 : Erlang.erlang.«==/2» (.integer (i : Int)) (.integer 0) = .ok (.atom "false") := by
          simp [Erlang.erlang.«==/2»]; omega
        obtain ⟨sz, rs', ssz⟩ := g_size1 pl₀ sp sp' up tr mapC mono inF sub ops lift hX i (by omega) (m := m)
          (by omega)
        have e : sz = szv := by rw [← hsz]; exact Bool.eq_iff_iff.mpr (ssz.trans bp_true.symm)
        subst e
        rw [eq0]; simpa [Lynx.Except.orElse] using rs'
    rw [checked_static_red sD key hc rsz x]
    have lhs : (∃ R, (if c = Bool.true ∧ szv = Bool.true then
        Elixir.Module.Types.Descr.«tuple_insert_static/3» (D m) (.map X) (.integer i) x
        else if c = Bool.true then Except.ok (Term.atom "badindex") else .ok (.atom "badtuple")) = .ok (.map R)) ↔
        (c = Bool.true ∧ szv = Bool.true) := by
      cases c <;> cases szv <;> simp [rs m (by omega)]
    rw [lhs, ec, es]
    constructor
    · rintro ⟨⟨only, u, hu⟩, long⟩
      refine ⟨fun w hw => ?_, u, hu, long u hu⟩
      obtain ⟨u', rfl⟩ := only w hw
      exact ⟨u', rfl, long u' hw⟩
    · rintro ⟨hl, u, hu, -⟩
      refine ⟨⟨fun w hw => let ⟨u, e, _⟩ := hl w hw; ⟨u, e⟩, u, hu⟩, fun u' hu' => ?_⟩
      obtain ⟨u'', e, l⟩ := hl _ hu'
      rw [gwTup_inj e]; exact l

/-- `g_ins_any`, with the lower bound of the result and when it is a map: from a bound on, at the levels of a fold of
any large enough depth, a map result is
a gradual type whose bounds are in the first level, and whose upper bound holds the tuples of the upper bound of the
input with a value inserted. -/
theorem g_ins_anyL {Nd L : List Term} {N : Nat} (pkL : ∀ d, ∃ K, GPkgL Nd L N d K)
    (unf₀ : ∀ {j a} {A : List (Term × Term)}, TDA Nd L N j a → (∀ m, 3 ≤ m → Unf (D m) a A) →
      TDA Nd L N j (.map A))
    (lev : DLevC Nd L N) {n : Nat}
    {X : List (Term × Term)} (gX : GG Nd L N (n + 1) (.map X)) {x : Term} (hx : TDA Nd L N n x) (i : Nat) {k : Int}
    (rk : Elixir.Module.Types.Descr.«tuple_of_size_at_least/1» (.integer i) = .ok (tszG k i))
    (key : KeyOk (.tuple #[.integer k, .atom "open", Term.list (List.replicate i (.atom "term"))]))
    (hT : HashD N (· ∈ L) (tszG k i))
    (h₀ : ∀ s, (∃ B, ∀ m, B ≤ m →
      Elixir.Module.Types.Descr.«tuple_insert_static/3» (D m) (.map X) (.integer i) x = .ok s) → HashD N (· ∈ L) s)
    (h₁ : ∀ Dy, mapLookup X (.atom "dynamic") = some Dy → ∀ c, (∃ B, ∀ m, B ≤ m →
      Elixir.Module.Types.Descr.«opt_intersection/2» (D m) Dy (tszG k i) = .ok c) → HashD N (· ∈ L) c)
    (h₂ : ∀ Dy, mapLookup X (.atom "dynamic") = some Dy → ∀ c s, (∃ B, ∀ m, B ≤ m →
      Elixir.Module.Types.Descr.«opt_intersection/2» (D m) Dy (tszG k i) = .ok c) →
      (∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«tuple_insert_static/3» (D m) c (.integer i) x = .ok s) →
      HashD N (· ∈ L) s)
    (h₃ : ∀ s, (∃ B, ∀ m, B ≤ m →
      Elixir.Module.Types.Descr.«tuple_insert_static/3» (D m) (.map (rmDyn X)) (.integer i) x = .ok s) →
      HashD N (· ∈ L) s) :
    ∃ B Jn, (∀ m, B ≤ m → ∀ r,
        Elixir.Module.Types.Descr.«tuple_insert_at_checked/3» (D m) (.map X) (.integer i) x = .ok r →
        r = .atom "badindex" ∨ r = .atom "badtuple" ∨ ∃ R, r = .map R) ∧
      (∀ m, B ≤ m → ((∃ R, Elixir.Module.Types.Descr.«tuple_insert_at_checked/3» (D m) (.map X) (.integer i) x =
        .ok (.map R)) ↔ InsOk Nd L N (n + 1) X i)) ∧ ∀ J, Jn ≤ J → ∀ {K₀ Kf Kl : Nat} {Fn Ty : Term → Prop} {F : Nat → Term → Prop},
      GPkg Nd L N (J + 1) K₀ → SPkg Fn Nd Ty nodeExp Kf → (∀ {i a}, F i a → F (i + 1) a) →
      (∀ i, F i (.atom "term")) → (∀ i, F i (.map [])) → (∀ {a}, TDA Nd L N (J + 1) a → F 0 a) →
      (∀ {i a}, F i a → Ty a) →
      (∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A)) →
      (∀ i, i < 1 → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl []) →
      (∀ {y}, TDA Nd L N (J + 1) y → ∀ w, GDen Nd L N (J + 1) y w ↔ TDen Nd Ty y w) →
      (∀ {a} {A : List (Term × Term)}, TDA Nd L N (J + 1) a → (∀ m, 3 ≤ m → Unf (D m) a A) →
        TDA Nd L N (J + 1) (.map A)) →
      ∀ m, B + Kl + 3 ≤ m → ∀ R,
        Elixir.Module.Types.Descr.«tuple_insert_at_checked/3» (D m) (.map X) (.integer i) x = .ok (.map R) →
        GGT Nd Ty (.map R) ∧ F 1 (lower (.map R)) ∧ F 1 (upper (.map R)) ∧
        (∀ w, TDen Nd Ty (lower (.map R)) w ↔ ∃ u, w = gwTup u ∧
          Ins (fun v => GDen Nd L N (n + 1) (lower (.map X)) (gwTup v)) i (GDen Nd L N (n + 1) x) u) ∧
        ∀ w, TDen Nd Ty (upper (.map R)) w ↔ ∃ u, w = gwTup u ∧
          Ins (fun v => GDen Nd L N (n + 1) (upper (.map X)) (gwTup v)) i (GDen Nd L N (n + 1) x) u := by
  obtain ⟨K₀, pl₀⟩ := pkL n
  obtain ⟨tS, tD⟩ := gg_parts pl₀ gX
  cases hD : mapLookup X (.atom "dynamic") with
  | none =>
    -- A static map gives a static map, the insertion into it.
    have tX : TDA Nd L N (n + 1) (.map X) := by rw [← rmDyn_static hD]; exact tS
    obtain ⟨s, rs, -, ts⟩ := g_ins_static pl₀ tX hD hx i
    obtain ⟨tsX, semX⟩ := ts (h₀ _ ⟨_, rs⟩)
    obtain ⟨Bi, iffS⟩ := g_ins_static_iff pkL lev tX hD hx i
    refine ⟨K₀ + K₀ + 6 + Bi, n + 1, fun m hm r run => ?_, fun m hm => ?_,
      fun J hJ {K₁ Kf Kl Fn Ty F} pk sp mono fT fN inF sub cg ops lift unf m hm R run => ?_⟩
    · rcases ins_checked_static_out hD run with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (ins_static_out h))
    · exact iffS m (by omega)
    obtain ⟨-, onlyX, srun, b', e, -, -⟩ := g_insert_tuple pl₀ tX hD hx i (by omega) run
    have eR : s = .map R := Except.ok.inj ((rs m (by omega)).symm.trans srun)
    subst eR
    have sR : mapLookup R (.atom "dynamic") = none := by rw [e, lookup_put]; simpa using hD
    have tR : TDA Nd L N (J + 1) (.map R) := tda_mono (by omega) tsX
    rw [upper_static sR, lower_static sR]
    refine ⟨Or.inl ⟨sub (inF tR), Or.inr ⟨R, rfl, sR⟩⟩, mono (inF tR), mono (inF tR), fun w => ?_, fun w => ?_⟩
    · rw [← lift tR, ← gden_up pkL (show n + 1 ≤ J + 1 by omega) tsX, semX onlyX, lower_static hD]
    · rw [← lift tR, ← gden_up pkL (show n + 1 ≤ J + 1 by omega) tsX, semX onlyX, upper_static hD]
  | some Dy =>
    obtain ⟨Bp, Jn, C₂, SR, sC₂, sSR, facts, runEq⟩ := g_ins_grad_pre pkL lev gX hD hx i rk key hT (h₁ Dy hD)
      (h₂ Dy hD) h₃
    obtain ⟨Bi, iffG⟩ := g_ins_grad_iff pkL unf₀ lev gX hD hx i rk key hT (h₁ Dy hD) (h₂ Dy hD) h₃
    obtain ⟨inc, -⟩ : GSub Nd L N (n + 1) (.map (rmDyn X)) Dy ∧ True := by
      rcases gX with ⟨-, h | ⟨A, e, sA⟩⟩ | ⟨X', Dy', e, hD', -, -, inc, -, -⟩
      · cases h
      · cases e; rw [sA] at hD; cases hD
      · cases e; rw [hD] at hD'; cases hD'; exact ⟨inc, trivial⟩
    refine ⟨Bp + Bi, Jn, fun m hm r run => ?_, fun m hm => iffG m (by omega),
      fun J hJ {K₁ Kf Kl Fn Ty F} pk sp mono fT fN inF sub cg ops lift unf m hm R run => ?_⟩
    · rcases runEq m (by omega) r run with h | h | ⟨-, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (opt_union_wrap_out h))
    obtain ⟨tC₂, tSR, semC₂, semSR⟩ := facts (J + 1) (by omega)
    obtain ⟨onlyS, ru⟩ : _ ∧ _ := by
      rcases runEq m (by omega) _ run with h | h | h
      · cases h
      · cases h
      · exact h
    obtain ⟨R', rR', gR', lR', uR', slR', suR'⟩ := g_dyn_unionGT pk sp mono fT fN inF sub cg ops lift unf (M := 0)
      (inF tC₂) (Or.inr ⟨C₂, rfl, sC₂⟩) (inF tSR) (m := m) (by omega)
    have eR := Except.ok.inj (rR'.symm.trans ru)
    subst eR
    refine ⟨gR', lR', uR', fun w => ?_, fun w => ?_⟩
    · rw [slR', ← lift tSR, semSR onlyS]; rfl
    rw [suR', ← lift tC₂, ← lift tSR, semC₂, semSR onlyS, upper_dyn hD]
    constructor
    · rintro (⟨u, rfl, h⟩ | ⟨u, rfl, h⟩)
      · exact ⟨u, rfl, h⟩
      · exact ⟨u, rfl, ins_mono (fun v h => inc _ h) h⟩
    · rintro ⟨u, rfl, h⟩
      exact Or.inl ⟨u, rfl, h⟩

/-- `tuple_insert_at/3` of a gradual map value into a map gives a map when the insertion of the dynamic part gives a map
and, unless the static part is empty, so does the insertion of the static part and the union. -/
theorem ins_at_grad_ok {d : Dispatcher} {X V : List (Term × Term)} {Vd : Term}
    (hV : mapLookup V (.atom "dynamic") = some Vd) {i : Nat} {R₁ : List (Term × Term)}
    (h₁ : Elixir.Module.Types.Descr.«tuple_insert_at_checked/3» d (.map X) (.integer i) Vd = .ok (.map R₁))
    {b : Bool} (he : Elixir.Module.Types.Descr.«empty?/1» d (.map (rmDyn V)) = .ok (boolAtom b))
    (h₂ : b = Bool.false → ∃ R₂ U, Elixir.Module.Types.Descr.«tuple_insert_at_checked/3» d (.map X) (.integer i)
      (.map (rmDyn V)) = .ok (.map R₂) ∧ Elixir.Module.Types.Descr.«opt_union/2» d
        (.map [(.atom "dynamic", upper (.map R₁))]) (.map R₂) = .ok (.map U)) :
    ∃ R, Elixir.Module.Types.Descr.«tuple_insert_at/3» d (.map X) (.integer i) (.map V) = .ok (.map R) := by
  rw [Elixir.Module.Types.Descr.«tuple_insert_at/3».eq_def]
  simp [Lynx.Except.andAlso, Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2», Int.isGE_compare,
    Erlang.maps.«take/2», hV, Erlang.maps.«remove/2»]
  rw [filter_dyn, h₁]
  cases hR : mapLookup R₁ (.atom "dynamic") with
  | none =>
    cases b
    · obtain ⟨R₂, U, r₂, ru⟩ := h₂ rfl
      rw [upper_static hR] at ru
      simp [Erlang.erlang.«is_map/1», Lynx.Except.orElse, Lynx.Except.tryWith, getMapKeys_single, hR, he,
        boolAtom, r₂, ru]
    · simp [Erlang.erlang.«is_map/1», Lynx.Except.orElse, Lynx.Except.tryWith, getMapKeys_single, hR, he,
        boolAtom]
  | some D₁ =>
    cases b
    · obtain ⟨R₂, U, r₂, ru⟩ := h₂ rfl
      rw [upper_dyn hR] at ru
      simp [Erlang.erlang.«is_map/1», Lynx.Except.orElse, Lynx.Except.tryWith, getMapKeys_single, hR, he,
        boolAtom, r₂, ru]
    · simp [Erlang.erlang.«is_map/1», Lynx.Except.orElse, Lynx.Except.tryWith, getMapKeys_single, hR, he,
        boolAtom]


/-- `tuple_insert_at/3` of a value of a group into a gradual type of a group, under a deep invariant covering the
intermediate results (`insNames`): from a bound on, it gives a map exactly when `InsOk` holds, and, at the levels of a
fold of any large enough depth, a gradual type whose bounds hold the tuples of the bounds of the input with a value of
the bounds of the value inserted. -/
theorem g_ins_at_any {Nd L : List Term} {N : Nat} (pkL : ∀ d, ∃ K, GPkgL Nd L N d K)
    (unf₀ : ∀ {j a} {A : List (Term × Term)}, TDA Nd L N j a → (∀ m, 3 ≤ m → Unf (D m) a A) →
      TDA Nd L N j (.map A))
    (lev : DLevC Nd L N) {n : Nat} {X : List (Term × Term)} (gT : GG Nd L N (n + 1 + 1) (.map X)) {value : Term}
    (gV : GG Nd L N (n + 1) value) (i : Nat) {k : Int}
    (rk : Elixir.Module.Types.Descr.«tuple_of_size_at_least/1» (.integer i) = .ok (tszG k i))
    (key : KeyOk (.tuple #[.integer k, .atom "open", Term.list (List.replicate i (.atom "term"))]))
    (hx : ∀ a ∈ insNames X value i k, HashD N (· ∈ L) a) :
    ∃ B Jn, (∀ m, B ≤ m → ∀ R, Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) (.map X) (.integer i) value =
        .ok (.map R) → InsOk Nd L N (n + 1 + 1) X i) ∧
      ∀ J, Jn ≤ J → ∀ {K₀ Kf Kl : Nat} {Fn Ty : Term → Prop} {F : Nat → Term → Prop},
      GPkg Nd L N (J + 1) K₀ → SPkg Fn Nd Ty nodeExp Kf → (∀ {i a}, F i a → F (i + 1) a) →
      (∀ i, F i (.atom "term")) → (∀ i, F i (.map [])) → (∀ {a}, TDA Nd L N (J + 1) a → F 0 a) →
      (∀ {i a}, F i a → Ty a) →
      (∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A)) →
      (∀ i, i < 2 → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl []) →
      (∀ {y}, TDA Nd L N (J + 1) y → ∀ w, GDen Nd L N (J + 1) y w ↔ TDen Nd Ty y w) →
      (∀ {a} {A : List (Term × Term)}, TDA Nd L N (J + 1) a → (∀ m, 3 ≤ m → Unf (D m) a A) →
        TDA Nd L N (J + 1) (.map A)) →
      ∀ m, B + Kl + 3 + Kf ≤ m →
        (InsOk Nd L N (n + 1 + 1) X i →
          ∃ R, Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) (.map X) (.integer i) value = .ok (.map R)) ∧
        ∀ R, Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) (.map X) (.integer i) value = .ok (.map R) →
          GGT Nd Ty (.map R) ∧
          (∀ w, TDen Nd Ty (lower (.map R)) w ↔ ∃ u, w = gwTup u ∧
            Ins (fun v => GDen Nd L N (n + 1 + 1) (lower (.map X)) (gwTup v)) i
              (GDen Nd L N (n + 1 + 1) (lower value)) u) ∧
          ∀ w, TDen Nd Ty (upper (.map R)) w ↔ ∃ u, w = gwTup u ∧
            Ins (fun v => GDen Nd L N (n + 1 + 1) (upper (.map X)) (gwTup v)) i
              (GDen Nd L N (n + 1 + 1) (upper value)) u := by
  let X₀ : List (Term × Term) := X
  let Dy₀ : Term := dynOf X₀
  let Y₀ : List (Term × Term) := mapsOf Dy₀
  let V₀ : List (Term × Term) := mapsOf value
  let Vd₀ : Term := dynOf V₀
  let Vs₀ : Term := .map (rmDyn V₀)
  let c₁ := interSU X₀ i k
  let insS : Term → Term → Term := insSU i
  have hx' : ∀ a ∈ [tszG k i, c₁] ++
      [c₁, .map (rmDyn X₀), .map X₀, .map Y₀].flatMap fun Y => [value, Vd₀, Vs₀].map fun x => insS Y x,
      HashD N (· ∈ L) a := hx
  have hins : ∀ Y ∈ [c₁, .map (rmDyn X₀), .map X₀, .map Y₀], ∀ x ∈ [value, Vd₀, Vs₀],
      HashD N (· ∈ L) (insS Y x) := fun Y mY x mx =>
    hx' _ (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨Y, mY, List.mem_map.mpr ⟨x, mx, rfl⟩⟩)))
  have hT : HashD N (· ∈ L) (tszG k i) := hx' _ (by simp)
  obtain ⟨K₁, pl₁⟩ := pkL n
  have eDy : ∀ Dy, mapLookup X (.atom "dynamic") = some Dy → Dy₀ = Dy := fun Dy hD => by
    simp [Dy₀, X₀, dynOf, hD]
  have gany := fun (x : Term) (mx : x ∈ [value, Vd₀, Vs₀]) (hxT : TDA Nd L N (n + 1) x) =>
    g_ins_anyL pkL unf₀ lev gT hxT i rk key hT
      (fun s hs => by
        rw [← show insSU i _ _ = s from unifv_eq hs]
        exact hins (.map X₀) (by simp only [List.mem_cons, true_or, or_true]) x mx)
      (fun Dy hD c hc => by
        have e : c₁ = c := by
          have e' : dynOf X₀ = Dy := eDy Dy hD
          simp only [c₁, interSU]; rw [e']; exact unifv_eq hc
        rw [← e]; exact hx' _ (by simp))
      (fun Dy hD c s hc hs => by
        have e : c₁ = c := by
          have e' : dynOf X₀ = Dy := eDy Dy hD
          simp only [c₁, interSU]; rw [e']; exact unifv_eq hc
        rw [← show insSU i c _ = s from unifv_eq hs, ← e]
        exact hins c₁ (by simp only [List.mem_cons, true_or]) x mx)
      (fun s hs => by
        rw [← show insSU i _ _ = s from unifv_eq hs]
        exact hins (.map (rmDyn X₀)) (by simp only [List.mem_cons, true_or, or_true]) x mx)
  rcases gV with ⟨tv, sv⟩ | ⟨V, Vd, rfl, hV, tVs, tVd, incV, -, shVd⟩
  · -- A static value: one insertion.
    have mv : value ∈ [value, Vd₀, Vs₀] := by simp only [List.mem_cons, true_or]
    obtain ⟨Bv, Jv, -, iffv, fv⟩ := gany value mv tv
    have lvv : lower value = value := by
      rcases sv with rfl | ⟨Z, rfl, sZ⟩
      · rfl
      · exact lower_static sZ
    have uvv : upper value = value := by
      rcases sv with rfl | ⟨Z, rfl, sZ⟩
      · rfl
      · exact upper_static sZ
    refine ⟨Bv, Jv, fun m hm R run => (iffv m hm).mp ⟨R, by rwa [insert_at_static _ _ _ sv] at run⟩,
      fun J hJ {K₀ Kf Kl Fn Ty F} pk sp mono fT fN inF sub cg ops lift unf m hm =>
        ⟨fun ok => by rw [insert_at_static _ _ _ sv]; exact (iffv m (by omega)).mpr ok, fun R run => ?_⟩⟩
    rw [insert_at_static _ _ _ sv] at run
    obtain ⟨gR, -, -, sl, su⟩ := fv J hJ pk sp mono fT fN inF sub cg (fun j hj => ops j (by omega)) lift unf m
      (by omega) R run
    exact ⟨gR, fun w => by rw [sl, lvv], fun w => by rw [su, uvv]⟩
  · -- A gradual value: the insertions of its dynamic and static parts, united.
    have eVd : Vd₀ = Vd := by simp [Vd₀, V₀, mapsOf, dynOf, hV]
    have mVd : Vd ∈ [Term.map V, Vd₀, Vs₀] := by rw [eVd]; simp only [List.mem_cons, true_or, or_true]
    have mVs : Term.map (rmDyn V) ∈ [Term.map V, Vd₀, Vs₀] := by
      simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inl rfl))
    obtain ⟨Bd, Jd, shd, iffd, fd⟩ := gany Vd mVd tVd
    obtain ⟨Bs, Js, shs, iffs, fs⟩ := gany (.map (rmDyn V)) mVs tVs
    have he := fun m (hm : K₁ ≤ m) => g_empty1 pl₁.pk tVs hm
    refine ⟨Bd + Bs + K₁, Jd + Js, fun m hm R run => ?_,
      fun J hJ {K₀ Kf Kl Fn Ty F} pk sp mono fT fN inF sub cg ops lift unf m hm => ?_⟩
    · obtain ⟨R₁, r₁, -⟩ := ins_at_grad_run hV (shd m (by omega)) (shs m (by omega)) (he m (by omega)) run
      exact (iffd m (by omega)).mp ⟨R₁, r₁⟩
    have uR₁G : ∀ R₁, Elixir.Module.Types.Descr.«tuple_insert_at_checked/3» (D m) (.map X) (.integer i) Vd =
        .ok (.map R₁) → GGT Nd Ty (.map R₁) ∧ F 1 (upper (.map R₁)) ∧
          (∀ w, TDen Nd Ty (upper (.map R₁)) w ↔ ∃ u, w = gwTup u ∧
            Ins (fun v => GDen Nd L N (n + 1 + 1) (upper (.map X)) (gwTup v)) i (GDen Nd L N (n + 1 + 1) Vd) u) ∧
          (upper (.map R₁) = .atom "term" ∨ ∃ Z, upper (.map R₁) = .map Z) := fun R₁ r₁ => by
      obtain ⟨gR₁, -, uR₁, -, sem₁⟩ := fd J (by omega) pk sp mono fT fN inF sub cg
        (fun j hj => ops j (by omega)) lift unf m (by omega) R₁ r₁
      refine ⟨gR₁, uR₁, sem₁, ?_⟩
      cases hR : mapLookup R₁ (.atom "dynamic") with
      | none => exact Or.inr ⟨R₁, upper_static hR⟩
      | some D₁ =>
        rw [upper_dyn hR]
        rcases GGT.ubGN gR₁ with h | ⟨Z, h, hd⟩
        · cases h
        · cases h; exact hd D₁ hR
    -- The union of the dynamic wrapper of the first insertion with the second one.
    have union : ∀ R₁ R₂, Elixir.Module.Types.Descr.«tuple_insert_at_checked/3» (D m) (.map X) (.integer i) Vd =
        .ok (.map R₁) → Elixir.Module.Types.Descr.«tuple_insert_at_checked/3» (D m) (.map X) (.integer i)
          (.map (rmDyn V)) = .ok (.map R₂) →
        ∃ c, Elixir.Module.Types.Descr.«opt_union/2» (D m) (.map [(.atom "dynamic", upper (.map R₁))]) (.map R₂) =
          .ok c ∧ GGT Nd Ty c ∧
          (∀ w, TDen Nd Ty (lower c) w ↔ ∃ u, w = gwTup u ∧
            Ins (fun v => GDen Nd L N (n + 1 + 1) (lower (.map X)) (gwTup v)) i
              (GDen Nd L N (n + 1 + 1) (.map (rmDyn V))) u) ∧
          ∀ w, TDen Nd Ty (upper c) w ↔ ∃ u, w = gwTup u ∧
            Ins (fun v => GDen Nd L N (n + 1 + 1) (upper (.map X)) (gwTup v)) i (GDen Nd L N (n + 1 + 1) Vd) u := by
      intro R₁ R₂ r₁ r₂
      obtain ⟨gR₁, uR₁, sem₁, shU₁⟩ := uR₁G R₁ r₁
      obtain ⟨gR₂, lR₂, uR₂, sl₂, su₂⟩ := fs J (by omega) pk sp mono fT fN inF sub cg
        (fun j hj => ops j (by omega)) lift unf m (by omega) R₂ r₂
      have lw : mapLookup [(Term.atom "dynamic", upper (.map R₁))] (.atom "dynamic") = some (upper (.map R₁)) := by
        simp [mapLookup]
      have e0 : rmDyn [(Term.atom "dynamic", upper (.map R₁))] = [] := by simp [rmDyn]
      have ga : GGT Nd Ty (.map [(.atom "dynamic", upper (.map R₁))]) := by
        refine Or.inr ⟨_, upper (.map R₁), rfl, lw, ?_, sub uR₁, fun w h => ?_, shU₁⟩
        · rw [e0]; exact sp.gc.ops.none
        · rw [e0] at h; exact absurd h (gdw_none sp.gc w)
      obtain ⟨c, rc, gc, -, lo, up⟩ := ggR_opt_union sp mono sub (ops 1 (by omega)) (cg 2) (fT 2) ga gR₂
        (by rw [show lower (.map [(Term.atom "dynamic", upper (.map R₁))]) = .map [] by simp [lower, e0]]; exact fN 1)
        (by rw [upper_dyn lw]; exact uR₁) lR₂ uR₂ (m := m) (by omega)
      refine ⟨c, by simpa [Elixir.Module.Types.Descr.«opt_union/2»] using rc, gc, fun w => ?_, fun w => ?_⟩
      · rw [lo, show lower (.map [(Term.atom "dynamic", upper (.map R₁))]) = .map [] by simp [lower, e0], sl₂]
        exact ⟨fun h => h.resolve_left (gdw_none sp.gc w), Or.inr⟩
      · rw [up, upper_dyn lw, sem₁, su₂]
        constructor
        · rintro (h | ⟨u, rfl, w₁, y, w₂, e, l, hy, hp⟩)
          · exact h
          · refine ⟨_, rfl, w₁, y, w₂, e, l, ?_, hp⟩
            rw [← gden_up pkL (Nat.le_succ _) tVd]
            exact incV y ((gden_up pkL (Nat.le_succ _) tVs y).mpr hy)
        · exact Or.inl
    refine ⟨fun ok => ?_, fun R run => ?_⟩
    · obtain ⟨R₁, r₁⟩ := (iffd m (by omega)).mpr ok
      refine ins_at_grad_ok hV r₁ (he m (by omega)) fun hb => ?_
      obtain ⟨R₂, r₂⟩ := (iffs m (by omega)).mpr ok
      obtain ⟨c, rc, -⟩ := union R₁ R₂ r₁ r₂
      obtain ⟨U, rfl⟩ := opt_union_wrap_out rc
      exact ⟨R₂, U, r₂, rc⟩
    obtain ⟨R₁, r₁, cs⟩ := ins_at_grad_run hV (shd m (by omega)) (shs m (by omega)) (he m (by omega)) run
    obtain ⟨gR₁, uR₁, sem₁, shU₁⟩ := uR₁G R₁ r₁
    have lw : mapLookup [(Term.atom "dynamic", upper (.map R₁))] (.atom "dynamic") = some (upper (.map R₁)) := by
      simp [mapLookup]
    rw [show lower (Term.map V) = .map (rmDyn V) from rfl, upper_dyn hV]
    rcases cs with ⟨e, rfl⟩ | ⟨-, R₂, r₂, ru⟩
    · -- The static part of the value is empty: the dynamic wrapper.
      have e0 : rmDyn [(Term.atom "dynamic", upper (.map R₁))] = [] := by simp [rmDyn]
      have none : ∀ y, ¬GDen Nd L N (n + 1 + 1) (.map (rmDyn V)) y := fun y hy =>
        bp_true.mp e y ((gden_up pkL (Nat.le_succ _) tVs y).mpr hy)
      refine ⟨Or.inr ⟨_, upper (.map R₁), rfl, lw, ?_, sub uR₁, fun w h => ?_, shU₁⟩, fun w => ?_, fun w => ?_⟩
      · rw [e0]; exact sp.gc.ops.none
      · rw [e0] at h; exact absurd h (gdw_none sp.gc w)
      · rw [show lower (.map [(Term.atom "dynamic", upper (.map R₁))]) = .map [] by simp [lower, e0]]
        refine ⟨fun h => absurd h (gdw_none sp.gc w), ?_⟩
        rintro ⟨u, -, w₁, y, w₂, -, -, hy, -⟩
        exact absurd hy (none y)
      · rw [upper_dyn lw]; exact sem₁ w
    · obtain ⟨c, rc, gc, lo, up⟩ := union R₁ R₂ r₁ r₂
      have ec : c = .map R := Except.ok.inj (rc.symm.trans ru)
      subst ec
      exact ⟨gc, lo, up⟩


/-- `precise?/2` holds on gradual types over a class whose bounds are ordered. -/
theorem ggT_precise_true {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat}
    (sp : SPkg Fn Nd Ty nodeExp K) {a b : Term} (ga : GGT Nd Ty a) (gb : GGT Nd Ty b) {m : Nat} (hm : K ≤ m)
    (lo : TSub Nd Ty (lower b) (lower a)) (up : TSub Nd Ty (upper a) (upper b)) :
    «precise?/2» (D m) a b = .ok (.atom "true") := by
  unfold «precise?/2»
  simp only [lower_bound_run ga.shape, lower_bound_run gb.shape, upper_bound_run (GGT.ubGN ga),
    upper_bound_run (GGT.ubGN gb), Lynx.Except.ok_bind, sub2_eq, g_sub3T sp (GGT.lo gb) (GGT.lo ga) hm,
    g_sub3T sp (GGT.up ga) (GGT.up gb) hm, bp_true.mpr lo, bp_true.mpr up]
  simp [boolAtom, Lynx.Except.andAlso]

/-- Inserting less precise values into less precise gradual tuples of a group, under a deep invariant covering both
insertions: the second insertion gives a map, less precise than the first. -/
theorem g_ins_precise_core {Nd L : List Term} {N : Nat} (pkL : ∀ d, ∃ K, GPkgL Nd L N d K)
    (unf : ∀ {j a} {A : List (Term × Term)}, TDA Nd L N j a → (∀ m, 3 ≤ m → Unf (D m) a A) →
      TDA Nd L N j (.map A))
    (lev : DLevC Nd L N) {n : Nat} {X X₂ : List (Term × Term)} (gT : GG Nd L N (n + 1 + 1) (.map X))
    (gT₂ : GG Nd L N (n + 1 + 1) (.map X₂)) {value value₂ : Term} (gV : GG Nd L N (n + 1) value)
    (gV₂ : GG Nd L N (n + 1) value₂) (lo : GSub Nd L N (n + 1 + 1) (lower (.map X₂)) (lower (.map X)))
    (up : GSub Nd L N (n + 1 + 1) (upper (.map X)) (upper (.map X₂)))
    (loV : GSub Nd L N (n + 1) (lower value₂) (lower value)) (upV : GSub Nd L N (n + 1) (upper value) (upper value₂))
    (i : Nat) {k : Int} (rk : Elixir.Module.Types.Descr.«tuple_of_size_at_least/1» (.integer i) = .ok (tszG k i))
    (key : KeyOk (.tuple #[.integer k, .atom "open", Term.list (List.replicate i (.atom "term"))]))
    (hx : ∀ a ∈ insNames X value i k, HashD N (· ∈ L) a) (hx₂ : ∀ a ∈ insNames X₂ value₂ i k, HashD N (· ∈ L) a) :
    ∃ B, ∀ m, B ≤ m → ∀ R, Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) (.map X) (.integer i) value =
        .ok (.map R) →
      ∃ R₂, Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) (.map X₂) (.integer i) value₂ = .ok (.map R₂) ∧
        «precise?/2» (D m) (.map R) (.map R₂) = .ok (.atom "true") := by
  obtain ⟨B₁, J₁, ok₁, f₁⟩ := g_ins_at_any pkL unf lev gT gV i rk key hx
  obtain ⟨B₂, J₂, -, f₂⟩ := g_ins_at_any pkL unf lev gT₂ gV₂ i rk key hx₂
  obtain ⟨K₀, pl⟩ := pkL (J₁ + J₂ + n + 1)
  obtain ⟨K, -, Kl, -, -, Fn, Ty, -, -, F, -, sp, -, -, -, -, mono, fT, fN, inF, sub, cg, ops, lift, -⟩ :=
    lev (J₁ + J₂ + n + 1 + 1) 2 0
  have tLV := gV.lo
  have tUV := gV.up
  have loV' : ∀ y, GDen Nd L N (n + 1 + 1) (lower value₂) y → GDen Nd L N (n + 1 + 1) (lower value) y :=
    fun y h => (gden_up pkL (Nat.le_succ _) tLV y).mp (loV y ((gden_up pkL (Nat.le_succ _) gV₂.lo y).mpr h))
  have upV' : ∀ y, GDen Nd L N (n + 1 + 1) (upper value) y → GDen Nd L N (n + 1 + 1) (upper value₂) y :=
    fun y h => (gden_up pkL (Nat.le_succ _) gV₂.up y).mp (upV y ((gden_up pkL (Nat.le_succ _) tUV y).mpr h))
  refine ⟨B₁ + B₂ + Kl + 3 + K, fun m hm R run => ?_⟩
  have i₁ := ok₁ m (by omega) R run
  have i₂ : InsOk Nd L N (n + 1 + 1) X₂ i :=
    ⟨fun w hw => i₁.1 w (lo w hw), let ⟨u, hu, l⟩ := i₁.2; ⟨u, up _ hu, l⟩⟩
  obtain ⟨ex₂, sem₂⟩ := f₂ (J₁ + J₂ + n + 1) (by omega) pl.pk sp mono fT fN inF sub cg (fun j hj => ops j hj) lift
    (fun h u => unf h u) m (by omega)
  obtain ⟨-, sem₁⟩ := f₁ (J₁ + J₂ + n + 1) (by omega) pl.pk sp mono fT fN inF sub cg (fun j hj => ops j hj) lift
    (fun h u => unf h u) m (by omega)
  obtain ⟨R₂, run₂⟩ := ex₂ i₂
  obtain ⟨g₁, l₁, u₁⟩ := sem₁ R run
  obtain ⟨g₂, l₂, u₂⟩ := sem₂ R₂ run₂
  refine ⟨R₂, run₂, ggT_precise_true sp g₁ g₂ (by omega) (fun w hw => ?_) (fun w hw => ?_)⟩
  · rw [l₂] at hw
    rw [l₁]
    obtain ⟨u, rfl, w₁, y, w₂, e, len, hy, hp⟩ := hw
    exact ⟨u, rfl, w₁, y, w₂, e, len, loV' y hy, lo _ hp⟩
  · rw [u₁] at hw
    rw [u₂]
    obtain ⟨u, rfl, w₁, y, w₂, e, len, hy, hp⟩ := hw
    exact ⟨u, rfl, w₁, y, w₂, e, len, upV' y hy, up _ hp⟩

/-- Inserting less precise values into less precise gradual tuples of a group gives a map, less precise. -/
theorem g_insert_precise {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple value tuple₂ value₂ : Term} (ct : Canonical tuple) (cv : Canonical value)
    (ct₂ : Canonical tuple₂) (cv₂ : Canonical value₂) (i : Nat) :
    ∃ B, ∀ m, B ≤ m →
      «arrows_gradual?/2» (D m) tuple (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      «arrows_gradual?/2» (D m) value (.tuple #[.integer n, node]) = .ok (.atom "true") →
      «arrows_gradual?/2» (D m) tuple₂ (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      «arrows_gradual?/2» (D m) value₂ (.tuple #[.integer n, node]) = .ok (.atom "true") →
      «precise?/2» (D m) tuple tuple₂ = .ok (.atom "true") → «precise?/2» (D m) value value₂ = .ok (.atom "true") →
      ∀ R, Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) tuple (.integer i) value = .ok (.map R) →
      ∃ R₂, Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) tuple₂ (.integer i) value₂ = .ok (.map R₂) ∧
        «precise?/2» (D m) (.map R) (.map R₂) = .ok (.atom "true") := by
  obtain ⟨k, rk, key⟩ := tszG_run i
  let X₀ : List (Term × Term) := mapsOf tuple
  let X₂₀ : List (Term × Term) := mapsOf tuple₂
  obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_del_setupXC cn rn
    ([tuple, value, tuple₂, value₂] ++ (insNames X₀ value i k ++ insNames X₂₀ value₂ i k))
  have hA : ∀ a ∈ [tuple, value, tuple₂, value₂], HashD N (· ∈ L) a := fun a ma => hx a (List.mem_append_left _ ma)
  have hI : ∀ a ∈ insNames X₀ value i k, HashD N (· ∈ L) a := fun a ma =>
    hx a (List.mem_append_right _ (List.mem_append_left _ ma))
  have hI₂ : ∀ a ∈ insNames X₂₀ value₂ i k, HashD N (· ∈ L) a := fun a ma =>
    hx a (List.mem_append_right _ (List.mem_append_right _ ma))
  rcases gg_or cn mt pkL (n + 1) ct (hA _ (by simp)) with ⟨B, nb⟩ | gT
  · exact ⟨B, fun m hm h => absurd h (nb m hm)⟩
  rcases gg_or cn mt pkL n cv (hA _ (by simp)) with ⟨B, nb⟩ | gV
  · exact ⟨B, fun m hm _ h => absurd h (nb m hm)⟩
  rcases gg_or cn mt pkL (n + 1) ct₂ (hA _ (by simp)) with ⟨B, nb⟩ | gT₂
  · exact ⟨B, fun m hm _ _ h => absurd h (nb m hm)⟩
  rcases gg_or cn mt pkL n cv₂ (hA _ (by simp)) with ⟨B, nb⟩ | gV₂
  · exact ⟨B, fun m hm _ _ _ h => absurd h (nb m hm)⟩
  obtain ⟨K₀, pl₀⟩ := pkL (n + 1)
  obtain ⟨K₁, pl₁⟩ := pkL n
  rcases gT.shape with rfl | ⟨X, rfl⟩
  · exact ⟨0, fun m _ _ _ _ _ _ _ R h => by rw [insert_at_term] at h; cases h⟩
  rcases gT₂.shape with rfl | ⟨X₂, rfl⟩
  · -- The top type is less precise only than types whose lower bound is the top type: no map.
    obtain ⟨B₁, -, ok₁, -⟩ := g_ins_at_any pkL unf lev gT gV i rk key hI
    refine ⟨B₁ + K₀, fun m hm _ _ _ _ pr _ R run => ?_⟩
    obtain ⟨lo, -⟩ := gg_precise_ok pl₀.pk gT gT₂ (by omega) pr
    have ok := ok₁ m (by omega) R run
    exact (term_not_tup (fun w hw => let ⟨u, e, _⟩ := ok.1 w (lo w hw); ⟨u, e⟩) pl₀.pk).elim
  -- The orders of precision, as inclusions of the bounds, hold from a bound on at every call depth, and their
  -- statements do not depend on it.
  by_cases ex : ∃ m₀, K₀ + K₁ ≤ m₀ ∧ «precise?/2» (D m₀) (.map X) (.map X₂) = .ok (.atom "true") ∧
    «precise?/2» (D m₀) value value₂ = .ok (.atom "true")
  rotate_left
  · exact ⟨K₀ + K₁, fun m hm _ _ _ _ pr prv => absurd ⟨m, hm, pr, prv⟩ ex⟩
  obtain ⟨m₀, hm₀, pr₀, prv₀⟩ := ex
  obtain ⟨lo, up⟩ := gg_precise_ok pl₀.pk gT gT₂ (by omega) pr₀
  obtain ⟨loV, upV⟩ := gg_precise_ok pl₁.pk gV gV₂ (by omega) prv₀
  obtain ⟨B, core⟩ := g_ins_precise_core pkL unf lev gT gT₂ gV gV₂ lo up loV upV i rk key hI hI₂
  exact ⟨B, fun m hm _ _ _ _ _ _ R run => core m hm R run⟩

/-- Replacing with less precise values in less precise gradual tuples of a group gives a map, less precise. -/
theorem g_replace_precise {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple value tuple₂ value₂ : Term} (ct : Canonical tuple) (cv : Canonical value)
    (ct₂ : Canonical tuple₂) (cv₂ : Canonical value₂) (i : Nat) :
    ∃ B, ∀ m, B ≤ m →
      «arrows_gradual?/2» (D m) tuple (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      «arrows_gradual?/2» (D m) value (.tuple #[.integer n, node]) = .ok (.atom "true") →
      «arrows_gradual?/2» (D m) tuple₂ (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      «arrows_gradual?/2» (D m) value₂ (.tuple #[.integer n, node]) = .ok (.atom "true") →
      «precise?/2» (D m) tuple tuple₂ = .ok (.atom "true") → «precise?/2» (D m) value value₂ = .ok (.atom "true") →
      ∀ R, Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) tuple (.integer i) value = .ok (.map R) →
      ∃ R₂, Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) tuple₂ (.integer i) value₂ = .ok (.map R₂) ∧
        «precise?/2» (D m) (.map R) (.map R₂) = .ok (.atom "true") := by
  obtain ⟨k, rk, key⟩ := tszG_run (i + 1)
  have rk' : Elixir.Module.Types.Descr.«tuple_of_size_at_least/1» (.integer ((i : Int) + 1)) =
      .ok (tszG k (i + 1)) := by simpa using rk
  obtain ⟨k', rki, keyi⟩ := tszG_run i
  let X₀ : List (Term × Term) := mapsOf tuple
  let X₂₀ : List (Term × Term) := mapsOf tuple₂
  let Rd₀ : List (Term × Term) := mapsOf (delU X₀ i)
  let Rd₂₀ : List (Term × Term) := mapsOf (delU X₂₀ i)
  obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_del_setupXC cn rn
    ([tuple, value, tuple₂, value₂] ++ (delNames X₀ i k ++ (delNames X₂₀ i k ++
      (insNames Rd₀ value i k' ++ insNames Rd₂₀ value₂ i k'))))
  have hA : ∀ a ∈ [tuple, value, tuple₂, value₂], HashD N (· ∈ L) a := fun a ma => hx a (List.mem_append_left _ ma)
  have hB : ∀ a ∈ delNames X₀ i k, HashD N (· ∈ L) a := fun a ma =>
    hx a (List.mem_append_right _ (List.mem_append_left _ ma))
  have hB₂ : ∀ a ∈ delNames X₂₀ i k, HashD N (· ∈ L) a := fun a ma =>
    hx a (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ma)))
  have hI : ∀ a ∈ insNames Rd₀ value i k', HashD N (· ∈ L) a := fun a ma =>
    hx a (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ma))))
  have hI₂ : ∀ a ∈ insNames Rd₂₀ value₂ i k', HashD N (· ∈ L) a := fun a ma =>
    hx a (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ma))))
  rcases gg_or cn mt pkL (n + 1) ct (hA _ (by simp)) with ⟨B, nb⟩ | gT
  · exact ⟨B, fun m hm h => absurd h (nb m hm)⟩
  rcases gg_or cn mt pkL n cv (hA _ (by simp)) with ⟨B, nb⟩ | gV
  · exact ⟨B, fun m hm _ h => absurd h (nb m hm)⟩
  rcases gg_or cn mt pkL (n + 1) ct₂ (hA _ (by simp)) with ⟨B, nb⟩ | gT₂
  · exact ⟨B, fun m hm _ _ h => absurd h (nb m hm)⟩
  rcases gg_or cn mt pkL n cv₂ (hA _ (by simp)) with ⟨B, nb⟩ | gV₂
  · exact ⟨B, fun m hm _ _ _ h => absurd h (nb m hm)⟩
  obtain ⟨K₀, pl₀⟩ := pkL (n + 1)
  obtain ⟨K₁, pl₁⟩ := pkL n
  rcases gT.shape with rfl | ⟨X, rfl⟩
  · refine ⟨0, fun m _ _ _ _ _ _ _ R h => ?_⟩
    simp [Elixir.Module.Types.Descr.«tuple_replace_at/3», Elixir.Module.Types.Descr.«tuple_delete_at/2»,
      Erlang.erlang.«is_map/1», Erlang.erlang.«==/2», Lynx.Except.orElse, Erlang.erlang.«is_integer/1»,
      Lynx.Except.andAlso] at h
  obtain ⟨Bd, Bj, iff₁, del₁⟩ := g_del_any pkL unf lev gT i rk' key hB
  rcases gT₂.shape with rfl | ⟨X₂, rfl⟩
  · -- The top type is less precise only than types whose lower bound is the top type: no deletion.
    refine ⟨Bd + K₀, fun m hm _ _ _ _ pr _ R run => ?_⟩
    obtain ⟨lo, -⟩ := gg_precise_ok pl₀.pk gT gT₂ (by omega) pr
    obtain ⟨Rd, hd, -⟩ := rep_splitG run
    have ok := (iff₁ m (by omega)).mp ⟨Rd, hd⟩
    exact (term_not_tup (fun w hw => let ⟨u, e, _⟩ := ok.1 w (lo w hw); ⟨u, e⟩) pl₀.pk).elim
  obtain ⟨Bd₂, Bj₂, iff₂, del₂⟩ := g_del_any pkL unf lev gT₂ i rk' key hB₂
  -- The orders of precision of the inputs.
  by_cases ex : ∃ m₀, K₀ + K₁ ≤ m₀ ∧ «precise?/2» (D m₀) (.map X) (.map X₂) = .ok (.atom "true") ∧
    «precise?/2» (D m₀) value value₂ = .ok (.atom "true")
  rotate_left
  · exact ⟨K₀ + K₁, fun m hm _ _ _ _ pr prv => absurd ⟨m, hm, pr, prv⟩ ex⟩
  obtain ⟨m₀, hm₀, pr₀, prv₀⟩ := ex
  obtain ⟨lo, up⟩ := gg_precise_ok pl₀.pk gT gT₂ (by omega) pr₀
  obtain ⟨loV, upV⟩ := gg_precise_ok pl₁.pk gV gV₂ (by omega) prv₀
  -- Without a map from the first deletion, no replacement gives a map; with one, the second deletion gives one.
  by_cases exd : ∃ m₁ Rd, Bd + Bd₂ ≤ m₁ ∧
    Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m₁) (.map X) (.integer i) = .ok (.map Rd)
  rotate_left
  · refine ⟨Bd + Bd₂, fun m hm _ _ _ _ _ _ R run => ?_⟩
    obtain ⟨Rd, hd, -⟩ := rep_splitG run
    exact absurd ⟨m, Rd, hm, hd⟩ exd
  obtain ⟨m₁, Rd, hm₁, run₁⟩ := exd
  have ok₁ : DelOk Nd L N (n + 1 + 1) X i := (iff₁ m₁ (by omega)).mp ⟨Rd, run₁⟩
  have ok₂ : DelOk Nd L N (n + 1 + 1) X₂ i :=
    ⟨fun w hw => ok₁.1 w (lo w hw), let ⟨u, hu, l⟩ := ok₁.2; ⟨u, up _ hu, l⟩⟩
  obtain ⟨Rd₂, run₂⟩ := (iff₂ m₁ (by omega)).mpr ok₂
  obtain ⟨eRd, -, runsD, semD⟩ := del₁ Rd ⟨m₁, by omega, run₁⟩
  obtain ⟨eRd₂, -, runsD₂, semD₂⟩ := del₂ Rd₂ ⟨m₁, by omega, run₂⟩
  -- The deletions, at a common depth.
  obtain ⟨g₁, l₁, u₁⟩ := semD (Bj + Bj₂ + n + 1 + 1) (by omega)
  obtain ⟨g₂, l₂, u₂⟩ := semD₂ (Bj + Bj₂ + n + 1 + 1) (by omega)
  have loD : GSub Nd L N (Bj + Bj₂ + n + 1 + 1) (lower (.map Rd₂)) (lower (.map Rd)) := fun w hw => by
    rw [l₂] at hw
    rw [l₁]
    obtain ⟨u, rfl, v₁, y, v₂, e, len, h⟩ := hw
    exact ⟨u, rfl, v₁, y, v₂, e, len, lo _ h⟩
  have upD : GSub Nd L N (Bj + Bj₂ + n + 1 + 1) (upper (.map Rd)) (upper (.map Rd₂)) := fun w hw => by
    rw [u₁] at hw
    rw [u₂]
    obtain ⟨u, rfl, v₁, y, v₂, e, len, h⟩ := hw
    exact ⟨u, rfl, v₁, y, v₂, e, len, up _ h⟩
  have tLV := gV.lo
  have tUV := gV.up
  have loV' : GSub Nd L N (Bj + Bj₂ + n + 1) (lower value₂) (lower value) := fun y h =>
    (gden_up pkL (by omega) tLV y).mp (loV y ((gden_up pkL (by omega) gV₂.lo y).mpr h))
  have upV' : GSub Nd L N (Bj + Bj₂ + n + 1) (upper value) (upper value₂) := fun y h =>
    (gden_up pkL (by omega) gV₂.up y).mp (upV y ((gden_up pkL (by omega) tUV y).mpr h))
  have eRd₀ : Rd₀ = Rd := by simp only [Rd₀, X₀, mapsOf, eRd]
  have eRd₂₀ : Rd₂₀ = Rd₂ := by simp only [Rd₂₀, X₂₀, mapsOf, eRd₂]
  obtain ⟨Bc, core⟩ := g_ins_precise_core pkL unf lev g₁ g₂ (gg_monoR pkL (by omega) gV)
    (gg_monoR pkL (by omega) gV₂) loD upD loV' upV' i rki keyi (by rw [← eRd₀]; exact hI) (by rw [← eRd₂₀]; exact hI₂)
  refine ⟨Bd + Bd₂ + Bc, fun m hm _ _ _ _ _ _ R run => ?_⟩
  obtain ⟨Rd', hd, hi⟩ := rep_splitG run
  rw [runsD m (by omega)] at hd; cases hd
  obtain ⟨R₂, ri₂, pr⟩ := core m (by omega) R hi
  refine ⟨R₂, ?_, pr⟩
  simpa [Elixir.Module.Types.Descr.«tuple_replace_at/3», Lynx.Except.andAlso, Erlang.erlang.«is_integer/1»,
    Erlang.erlang.«>=/2», Int.isGE_compare, runsD₂ m (by omega), Lynx.Except.orElse, Erlang.erlang.«is_map/1»]
    using ri₂

end Elixir.STTDescrProofsTest.Nest
