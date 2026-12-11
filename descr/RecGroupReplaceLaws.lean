module

public import Erlang.program
public import RecGroupUnionU

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `tuple_delete_at/2` on a gradual type of a group, with its result fixed at every call depth from a bound on (the
union of the parts is `g_dyn_unionGT`), so a deep invariant can name it; once hashed, the result is a gradual type of
the group of every large enough depth. -/

/-- When `tuple_delete_at/2` at `i` gives a map on a gradual type of a group: the values of its lower bound are tuples
longer than `i`, and its upper bound holds one. -/
def DelOk (Nd L : List Term) (N d : Nat) (X : List (Term × Term)) (i : Nat) : Prop :=
  (∀ w, GDen Nd L N d (lower (.map X)) w → ∃ u, w = gwTup u ∧ i < u.length) ∧
    ∃ u, GDen Nd L N d (upper (.map X)) (gwTup u) ∧ i < u.length

/-- `g_del_grad_core`, with the map result fixed from a bound on and, once hashed, a gradual type of the group; from a
bound on, it gives a map exactly when `DelOk` holds. -/
theorem g_del_gradU {Nd L : List Term} {N : Nat} (pkL : ∀ d, ∃ K, GPkgL Nd L N d K)
    (unf : ∀ {j a} {A : List (Term × Term)}, TDA Nd L N j a → (∀ m, 3 ≤ m → Unf (D m) a A) →
      TDA Nd L N j (.map A))
    (lev : DLevC Nd L N) {n : Nat} {X : List (Term × Term)} (gX : GG Nd L N (n + 1) (.map X)) {Dy : Term}
    (hD : mapLookup X (.atom "dynamic") = some Dy) (i : Nat) {k : Int}
    (rk : Elixir.Module.Types.Descr.«tuple_of_size_at_least/1» (.integer ((i : Int) + 1)) = .ok (tszG k (i + 1)))
    (key : KeyOk (.tuple #[.integer k, .atom "open", Term.list (List.replicate (i + 1) (.atom "term"))]))
    (hT : HashD N (· ∈ L) (tszG k (i + 1)))
    (h₁ : ∀ c, (∃ B, ∀ m, B ≤ m →
      Elixir.Module.Types.Descr.«opt_intersection/2» (D m) Dy (tszG k (i + 1)) = .ok c) → HashD N (· ∈ L) c)
    (h₂ : ∀ c s, (∃ B, ∀ m, B ≤ m →
      Elixir.Module.Types.Descr.«opt_intersection/2» (D m) Dy (tszG k (i + 1)) = .ok c) →
      (∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«tuple_delete_static/2» (D m) c (.integer i) = .ok s) →
      HashD N (· ∈ L) s)
    (h₃ : ∀ s, (∃ B, ∀ m, B ≤ m →
      Elixir.Module.Types.Descr.«tuple_delete_static/2» (D m) (.map (rmDyn X)) (.integer i) = .ok s) →
      HashD N (· ∈ L) s) :
    ∃ B Bj, (∀ m, B ≤ m → ((∃ R, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map X) (.integer i) =
        .ok (.map R)) ↔ DelOk Nd L N (n + 1) X i)) ∧ ∀ R, (∃ m, B ≤ m ∧
        Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map X) (.integer i) = .ok (.map R)) →
      (∀ m, B ≤ m → Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map X) (.integer i) = .ok (.map R)) ∧
      (HashD N (· ∈ L) (.map R) → ∀ j, Bj ≤ j → GG Nd L N j (.map R) ∧
        (∀ w, GDen Nd L N j (lower (.map R)) w ↔ ∃ u, w = gwTup u ∧ ∃ v₁ y v₂, u = v₁ ++ v₂ ∧ v₁.length = i ∧
          GDen Nd L N (n + 1) (.map (rmDyn X)) (gwTup (v₁ ++ y :: v₂))) ∧
        ∀ w, GDen Nd L N j (upper (.map R)) w ↔ ∃ u, w = gwTup u ∧ ∃ v₁ y v₂, u = v₁ ++ v₂ ∧ v₁.length = i ∧
          (GDen Nd L N (n + 1) Dy (gwTup (v₁ ++ y :: v₂)) ∨
            GDen Nd L N (n + 1) (.map (rmDyn X)) (gwTup (v₁ ++ y :: v₂)))) := by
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
  obtain ⟨inc, -⟩ : GSub Nd L N (n + 1) (.map (rmDyn X)) Dy ∧ True := by
    rcases gX with ⟨-, h | ⟨A, e, sA⟩⟩ | ⟨X', Dy', e, hD', -, -, inc, -, -⟩
    · cases h
    · cases e; rw [sA] at hD; cases hD
    · cases e; rw [hD] at hD'; cases hD'; exact ⟨inc, trivial⟩
  -- The levels of depth `n + 1`.
  obtain ⟨MS, US, hMS⟩ := del_bound pl₀ (rmDyn X)
  obtain ⟨K, Kp, Kl, Kg, Kz, Fn, Ty, Tp, Tz, F, G, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, cg, ops, lift,
    gmono, gTy, gob, gfu, tG, spZ, zU, mapZ, trZ, Bz, hBz⟩ := lev (n + 1) (MS + 1) US
  have gOf : ∀ {j a}, F j a → G US a := fun h => lvl_le gmono (Nat.zero_le US) (gTy (sub h))
  -- The intersection of the dynamic part with the tuples long enough.
  obtain ⟨c₁, hc₁, rc₁, sc₁⟩ := (ops 0 (by omega)).opt_interU (inF tDy) (inF tT)
  have rc₁' : ∀ m, Kl ≤ m →
      Elixir.Module.Types.Descr.«opt_intersection/2» (D m) Dy (tszG k (i + 1)) = .ok c₁ := fun m hm => by
    simpa [Elixir.Module.Types.Descr.«opt_intersection/2»] using rc₁ m hm
  obtain ⟨C, rfl⟩ := opt_inter_map_out (D Kl) shD' (Y := [(.atom "tuple", .tuple #[.integer k, .atom "open",
    Term.list (List.replicate (i + 1) (.atom "term"))])]) (by simp [mapLookup]) (rc₁' Kl (Nat.le_refl _))
  obtain ⟨tC, sC⟩ := hBz (zU (gOf hc₁)) (h₁ _ ⟨Kl, rc₁'⟩) (Bz + n + 1) (by omega)
  have semC : ∀ w, GDen Nd L N (Bz + n + 1) (.map C) w ↔
      GDen Nd L N (n + 1) Dy w ∧ GDen Nd L N (n + 1) (tszG k (i + 1)) w := fun w => by
    rw [← sC w, ← trZ (gOf hc₁) w, ← tG (sub hc₁) w, lift tDy, lift tT]
    exact sc₁ w
  have longC : ∀ u, GDen Nd L N (Bz + n + 1) (.map C) (gwTup u) → i < u.length := fun u hu => by
    obtain ⟨u', e, h⟩ := (sT _).mp ((semC _).mp hu).2
    rw [← gwTup_inj e] at h; omega
  -- The deletion from the intersection, at depth `Bz + n + 1`.
  obtain ⟨K₁, pl₁⟩ := pkL (Bz + n)
  obtain ⟨M₁, U₁, hM₁⟩ := del_bound pl₁ C
  obtain ⟨K', Kp', Kl', Kg', Kz', Fn', Ty', Tp', Tz', F', G', sp₁, sp₁', up₁, tr₁, mapC₁, mono₁, -, -, inF₁, sub₁,
    -, ops₁, lift₁, gmono₁, gTy₁, gob₁, gfu₁, tG₁, spZ₁, zU₁, mapZ₁, trZ₁, Bz₁, hBz₁⟩ := lev (Bz + n + 1) M₁ U₁
  obtain ⟨c₂, rc₂, zc₂, tup₂, ⟨C₂, rfl, sC₂⟩, sc₂⟩ := g_del_static pl₁ sp₁ sp₁' up₁ tr₁ mapC₁ mono₁ inF₁ sub₁ ops₁
    lift₁ gmono₁ gTy₁ gob₁ gfu₁ tG₁ spZ₁ zU₁ mapZ₁ trZ₁ tC i longC (fun b hb wb lines r => hM₁ b hb wb _ lines r)
  -- The final depth, where the union runs.
  obtain ⟨tC₂, sC₂'⟩ := hBz₁ zc₂ (h₂ _ _ ⟨Kl, rc₁'⟩ ⟨_, rc₂⟩) (Bz₁ + Bz + n + 1) (by omega)
  obtain ⟨K₂, pl₂⟩ := pkL (Bz₁ + Bz + n)
  obtain ⟨K'', -, Kl'', -, -, Fn₂, Ty₂, -, Tz₂, F₂, G₂, sp₂, -, -, -, -, mono₂, fT₂, fN₂, inF₂, sub₂, cg₂, ops₂,
    lift₂, -, gTy₂, -, -, tG₂, -, zU₂, -, trZ₂, Bz₂, hBz₂⟩ := lev (Bz₁ + Bz + n + 1) 1 0
  -- The values of the deletion from the intersection.
  have semC₂ : ∀ w, TDen Nd Ty₂ (.map C₂) w ↔ ∃ u, w = gwTup u ∧ ∃ v₁ y v₂, u = v₁ ++ v₂ ∧ v₁.length = i ∧
      GDen Nd L N (n + 1) Dy (gwTup (v₁ ++ y :: v₂)) := fun w => by
    rw [← lift₂ tC₂ w, ← sC₂' w]
    refine tup_iff tup₂ (fun u => (sc₂ u).trans ?_) w
    refine exists_congr fun v₁ => exists_congr fun y => exists_congr fun v₂ => and_congr_right fun _ =>
      and_congr_right fun l₁ => (semC _).trans ⟨fun h => h.1, fun h => ⟨h, (sT _).mpr ⟨_, rfl, ?_⟩⟩⟩
    simp; omega
  -- The checks of the gradual branch.
  have sS' : DescrT Nd L N n (rmDyn X) := tda_succ_fields pk₀.gc.shape tS
  have tR : TDA Nd L N (n + 1) (.map (rmT (rmDyn X))) := tda_map (descrC_rmT sS') (hashD_rmT (tda_hashD tS))
  obtain ⟨kd, rkd⟩ : ∃ kd : Bool, Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "tuple") = .ok (boolAtom kd) := by
    rcases shD with rfl | ⟨DX, rfl⟩
    · exact ⟨Bool.true, rfl⟩
    · refine ⟨(mapLookup DX (.atom "tuple")).isSome, ?_⟩
      cases h : (mapLookup DX (.atom "tuple")).isSome <;>
        simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, boolAtom, h]
  by_cases longS : ∀ u, GDen Nd L N (n + 1) (.map (rmDyn X)) (gwTup u) → i < u.length
  rotate_left
  · -- Some tuple of the static part is too short: no map.
    have nomap : ∀ m, K₀ + K₀ + 3 + Kp + Kl + K + 1 ≤ m → ∀ R,
        Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map X) (.integer i) ≠ .ok (.map R) := by
      intro m hm R run
      obtain ⟨sz, rsz, ssz⟩ := g_size1 pl₀ sp sp' up tr mapC inF sub ops lift tS (i + 1) (by omega) hm
      have sz_f : sz = Bool.false := by
        cases sz
        · rfl
        · exact absurd (fun u hu => ssz.mp rfl u hu) longS
      subst sz_f
      rw [Elixir.Module.Types.Descr.«tuple_delete_at/2».eq_def] at run
      simp [Lynx.Except.andAlso, Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2», Int.isGE_compare,
        Erlang.maps.«take/2», hD, Elixir.Module.Types.Descr.«tuple_only?/1», Erlang.maps.«remove/2»] at run
      simp only [filter_dyn, filter_tdyn, rkd, g_empty1 pk₀ tR (show K₀ ≤ m by omega)] at run
      have rsz' : Elixir.Module.Types.Descr.«tuple_of_size_at_least_static?/2» (D m) (.map (rmDyn X))
          (.integer ((i : Int) + 1)) = .ok (boolAtom Bool.false) := by simpa using rsz
      simp only [rsz'] at run
      generalize bp (∀ w, ¬GDen Nd L N (n + 1) (.map (rmT (rmDyn X))) w) = b at run
      cases kd <;> cases b <;> simp [boolAtom, Erlang.erlang.«/=/2»] at run
    refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + 1, 0, fun m hm => ⟨fun ⟨R, run⟩ => absurd run (nomap m hm R), fun ok => ?_⟩,
      fun R ⟨m, hm, run⟩ => absurd run (nomap m hm R)⟩
    exact absurd (fun u hu => by obtain ⟨u', e, l⟩ := ok.1 _ hu; rw [gwTup_inj e]; exact l) longS
  -- The deletion from the static part.
  obtain ⟨sr, rsr, zsr, tupr, ⟨SR, rfl, sSR⟩, ssr⟩ := g_del_static pl₀ sp sp' up tr mapC mono inF sub ops lift
    gmono gTy gob gfu tG spZ zU mapZ trZ tS i longS
    (fun b hb wb lines r => let ⟨a, c⟩ := hMS b hb wb _ lines r; ⟨by omega, c⟩)
  obtain ⟨tSR, sSR'⟩ := hBz zsr (h₃ _ ⟨_, rsr⟩) (Bz₁ + Bz + n + 1) (by omega)
  have semSR : ∀ w, TDen Nd Ty₂ (.map SR) w ↔ ∃ u, w = gwTup u ∧ ∃ v₁ y v₂, u = v₁ ++ v₂ ∧ v₁.length = i ∧
      GDen Nd L N (n + 1) (.map (rmDyn X)) (gwTup (v₁ ++ y :: v₂)) := fun w => by
    rw [← lift₂ tSR w, ← sSR' w]; exact tup_iff tupr ssr w
  obtain ⟨R', rR, gR, lR, uR, slR, suR⟩ := g_dyn_unionGT pl₂.pk sp₂ mono₂ fT₂ fN₂ inF₂ sub₂ cg₂ ops₂ lift₂ unf
    (M := 0) (inF₂ tC₂) (Or.inr ⟨C₂, rfl, sC₂⟩) (inF₂ tSR)
  have wrap : getMapKeys [.atom "dynamic"] (.map C₂) = [] := by simp [getMapKeys_single, sC₂]
  -- The run, from a bound on: the union or the same error at every call depth.
  obtain ⟨b₁, hb₁⟩ : ∃ b, bp (∀ w, ¬GDen Nd L N (n + 1) (.map (rmT (rmDyn X))) w) = b := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b, bp (∀ w, ¬GDen Nd L N (Bz + n + 1) (.map C) w) = b := ⟨_, rfl⟩
  obtain ⟨b₃, hb₃⟩ : ∃ b, bp (∀ w, ¬GDen Nd L N (n + 1) (.map (rmDyn X)) w) = b := ⟨_, rfl⟩
  have red : ∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kg + 5 + (K₁ + K₁ + 3 + Kp' + Kl' + K' + Kg' + 5) + Kl'' + 3 ≤ m →
      Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map X) (.integer i) =
        if kd = Bool.true ∧ b₁ = Bool.true then (if b₂ = Bool.true ∧ b₃ = Bool.true then .ok (.atom "badindex")
          else .ok R') else .ok (.atom "badtuple") := by
    intro m hm
    obtain ⟨sz, rsz, ssz⟩ := g_size1 pl₀ sp sp' up tr mapC inF sub ops lift tS (i + 1) (by omega) (m := m)
      (by omega)
    have sz_t : sz = Bool.true := ssz.mpr fun u hu => longS u hu
    subst sz_t
    have rsz' : Elixir.Module.Types.Descr.«tuple_of_size_at_least_static?/2» (D m) (.map (rmDyn X))
        (.integer ((i : Int) + 1)) = .ok (boolAtom Bool.true) := by simpa using rsz
    rw [Elixir.Module.Types.Descr.«tuple_delete_at/2».eq_def]
    simp [Lynx.Except.andAlso, Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2», Int.isGE_compare,
      Erlang.maps.«take/2», hD, Elixir.Module.Types.Descr.«tuple_only?/1», Erlang.maps.«remove/2»]
    simp only [filter_dyn, filter_tdyn, rkd, g_empty1 pk₀ tR (show K₀ ≤ m by omega), rsz', rsr m (by omega), rk,
      rc₁' m (by omega), g_empty1 pl₁.pk tC (show K₁ ≤ m by omega), g_empty1 pk₀ tS (show K₀ ≤ m by omega),
      rc₂ m (by omega), wrap, rR m (by omega), Lynx.Except.ok_bind, hb₁, hb₂, hb₃]
    cases kd <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> simp [boolAtom, Erlang.erlang.«/=/2»]
  -- From the bound on, a map exactly when the check holds.
  have iffOk : ∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kg + 5 + (K₁ + K₁ + 3 + Kp' + Kl' + K' + Kg' + 5) + Kl'' + 3 ≤ m →
      ((∃ R, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map X) (.integer i) = .ok (.map R)) ↔
        DelOk Nd L N (n + 1) X i) := by
    intro m hm
    obtain ⟨R'', hR''⟩ := opt_union_wrap_out (rR _ (Nat.le_refl _))
    have key : (∃ R, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map X) (.integer i) = .ok (.map R)) ↔
        (kd = Bool.true ∧ b₁ = Bool.true ∧ ¬(b₂ = Bool.true ∧ b₃ = Bool.true)) := by
      rw [red m hm, hR'']
      cases kd <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> simp
    rw [key]
    have e₁ : b₁ = Bool.true ↔ ∀ w, ¬GDen Nd L N (n + 1) (.map (rmT (rmDyn X))) w := by rw [← hb₁]; exact bp_true
    have e₂ : b₂ = Bool.true ↔ ∀ w, ¬GDen Nd L N (Bz + n + 1) (.map C) w := by rw [← hb₂]; exact bp_true
    have e₃ : b₃ = Bool.true ↔ ∀ w, ¬GDen Nd L N (n + 1) (.map (rmDyn X)) w := by rw [← hb₃]; exact bp_true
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
    have longT : ∀ u, GDen Nd L N (n + 1) Dy (gwTup u) → i < u.length →
        GDen Nd L N (Bz + n + 1) (.map C) (gwTup u) := fun u h l =>
      (semC _).mpr ⟨h, (sT _).mpr ⟨u, rfl, by omega⟩⟩
    unfold DelOk
    rw [upper_dyn hD]
    constructor
    · rintro ⟨-, h₁', h₂₃⟩
      refine ⟨fun w hw => ?_, ?_⟩
      · obtain ⟨u, rfl⟩ := (tupS.mp (e₁.mp h₁')) w hw
        exact ⟨u, rfl, longS u hw⟩
      · by_cases c₂ : b₂ = Bool.true
        · have n₃ : ¬b₃ = Bool.true := fun h => h₂₃ ⟨c₂, h⟩
          obtain ⟨w, hw⟩ : ∃ w, GDen Nd L N (n + 1) (.map (rmDyn X)) w :=
            Classical.byContradiction fun hne => n₃ (e₃.mpr fun w hw => hne ⟨w, hw⟩)
          obtain ⟨u, rfl⟩ := (tupS.mp (e₁.mp h₁')) w hw
          exact ⟨u, inc _ hw, longS u hw⟩
        · obtain ⟨w, hw⟩ : ∃ w, GDen Nd L N (Bz + n + 1) (.map C) w :=
            Classical.byContradiction fun hne => c₂ (e₂.mpr fun w hw => hne ⟨w, hw⟩)
          obtain ⟨hDy, hT'⟩ := (semC w).mp hw
          obtain ⟨u, rfl, l⟩ := (sT _).mp hT'
          exact ⟨u, hDy, by omega⟩
    · rintro ⟨hl, u, hu, l⟩
      refine ⟨?_, e₁.mpr (tupS.mpr fun w hw => let ⟨u, e, _⟩ := hl w hw; ⟨u, e⟩),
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
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kg + 5 + (K₁ + K₁ + 3 + Kp' + Kl' + K' + Kg' + 5) + Kl'' + 3, Bz₂,
    iffOk, fun R ⟨m₀, hm₀, run₀⟩ => ?_⟩
  have eR : R' = .map R := by
    rw [red m₀ hm₀] at run₀
    cases kd <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> simp at run₀ <;> exact run₀
  subst eR
  refine ⟨fun m hm => (red m hm).trans ((red m₀ hm₀).symm.trans run₀), fun hh j hj => ?_⟩
  -- The bounds, as types of the group of depth `j`.
  have toG : ∀ {x}, F₂ 1 x → HashD N (· ∈ L) x → TDA Nd L N j x ∧
      ∀ w, TDen Nd Ty₂ x w ↔ GDen Nd L N j x w := fun hx hhx => by
    have z := zU₂ (gTy₂ (sub₂ hx))
    obtain ⟨tx, sx⟩ := hBz₂ z hhx j hj
    exact ⟨tx, fun w => (tG₂ (sub₂ hx) w).trans ((trZ₂ (gTy₂ (sub₂ hx)) w).trans (sx w))⟩
  have hlo : HashD N (· ∈ L) (lower (.map R)) := hashD_rmDyn hh
  obtain ⟨tlo, slo⟩ := toG lR hlo
  have semLo : ∀ w, GDen Nd L N j (lower (.map R)) w ↔ ∃ u, w = gwTup u ∧ ∃ v₁ y v₂, u = v₁ ++ v₂ ∧
      v₁.length = i ∧ GDen Nd L N (n + 1) (.map (rmDyn X)) (gwTup (v₁ ++ y :: v₂)) := fun w =>
    (slo w).symm.trans ((slR w).trans (semSR w))
  have semUpT : ∀ w, TDen Nd Ty₂ (upper (.map R)) w ↔ ∃ u, w = gwTup u ∧ ∃ v₁ y v₂, u = v₁ ++ v₂ ∧
      v₁.length = i ∧ (GDen Nd L N (n + 1) Dy (gwTup (v₁ ++ y :: v₂)) ∨
        GDen Nd L N (n + 1) (.map (rmDyn X)) (gwTup (v₁ ++ y :: v₂))) := fun w => by
    rw [suR, semC₂, semSR]
    constructor
    · rintro (⟨u, rfl, v₁, y, v₂, rfl, l, h⟩ | ⟨u, rfl, v₁, y, v₂, rfl, l, h⟩)
      · exact ⟨_, rfl, v₁, y, v₂, rfl, l, Or.inl h⟩
      · exact ⟨_, rfl, v₁, y, v₂, rfl, l, Or.inr h⟩
    · rintro ⟨u, rfl, v₁, y, v₂, rfl, l, h | h⟩
      · exact Or.inl ⟨_, rfl, v₁, y, v₂, rfl, l, h⟩
      · exact Or.inr ⟨_, rfl, v₁, y, v₂, rfl, l, h⟩
  cases hRD : mapLookup R (.atom "dynamic") with
  | none =>
    have tR' : TDA Nd L N j (.map R) := by rw [← lower_static hRD]; exact tlo
    have e1 : upper (.map R) = lower (.map R) := by rw [upper_static hRD, lower_static hRD]
    refine ⟨Or.inl ⟨tR', Or.inr ⟨R, rfl, hRD⟩⟩, semLo, fun w => ?_⟩
    rw [e1, ← slo w, ← e1]
    exact semUpT w
  | some DR =>
    have hup : HashD N (· ∈ L) DR := hashD_of_lookup hh hRD
    have uR' := uR
    rw [upper_dyn hRD] at uR'
    obtain ⟨tup, sup⟩ := toG uR' hup
    refine ⟨Or.inr ⟨R, DR, rfl, hRD, tlo, tup, fun w h => ?_, hh, ?_⟩, semLo, fun w => ?_⟩
    · have := (sup w).mp (by rw [← upper_dyn hRD]; exact gR.inv w ((slo w).mpr h))
      exact this
    · have := GGT.up_shape gR
      rwa [upper_dyn hRD] at this
    · rw [upper_dyn hRD, ← sup w, ← upper_dyn hRD]
      exact semUpT w

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `tuple_insert_at/3` on a gradual type of a group given as a type (not a canonical input), under a deep invariant
covering the intermediate results of the insertion (`insNames`): the bounds of the result are compared with a type of
the group holding the tuples of the bound of the input with a value inserted. -/

/-- A successful `tuple_replace_at/3` deletes the element and inserts the value. -/
theorem rep_splitG {d : Dispatcher} {X : List (Term × Term)} {i : Nat} {v : Term} {R : List (Term × Term)}
    (run : Elixir.Module.Types.Descr.«tuple_replace_at/3» d (.map X) (.integer i) v = .ok (.map R)) :
    ∃ R₁, Elixir.Module.Types.Descr.«tuple_delete_at/2» d (.map X) (.integer i) = .ok (.map R₁) ∧
      Elixir.Module.Types.Descr.«tuple_insert_at/3» d (.map R₁) (.integer i) v = .ok (.map R) := by
  cases hd : Elixir.Module.Types.Descr.«tuple_delete_at/2» d (.map X) (.integer i) with
  | error e =>
    simp [Elixir.Module.Types.Descr.«tuple_replace_at/3», Lynx.Except.andAlso, Erlang.erlang.«is_integer/1»,
      Erlang.erlang.«>=/2», Int.isGE_compare, hd] at run
  | ok r₁ =>
    cases r₁ with
    | map R₁ =>
      refine ⟨R₁, rfl, ?_⟩
      simpa [Elixir.Module.Types.Descr.«tuple_replace_at/3», Lynx.Except.andAlso, Erlang.erlang.«is_integer/1»,
        Erlang.erlang.«>=/2», Int.isGE_compare, hd, Lynx.Except.orElse, Erlang.erlang.«is_map/1»] using run
    | atom s =>
      simp [Elixir.Module.Types.Descr.«tuple_replace_at/3», Lynx.Except.andAlso, Erlang.erlang.«is_integer/1»,
        Erlang.erlang.«>=/2», Int.isGE_compare, hd, Lynx.Except.orElse, Erlang.erlang.«is_map/1»,
        Erlang.erlang.«==/2», pure, Except.pure] at run
      by_cases e : s = "term"
      · subst e; simp [insert_at_term] at run
      · simp [e] at run
    | _ =>
      simp [Elixir.Module.Types.Descr.«tuple_replace_at/3», Lynx.Except.andAlso, Erlang.erlang.«is_integer/1»,
        Erlang.erlang.«>=/2», Int.isGE_compare, hd, Lynx.Except.orElse, Erlang.erlang.«is_map/1»,
        Erlang.erlang.«==/2», pure, Except.pure] at run

/-- The entries of a map, or none. -/
def mapsOf (t : Term) : List (Term × Term) := match t with | .map B => B | _ => []

/-- The dynamic part of a map, or the top type. -/
def dynOf (X : List (Term × Term)) : Term := (mapLookup X (.atom "dynamic")).getD (.atom "term")

/-- The insertions into `Y` of `x` at `i`, fixed from a bound on. -/
noncomputable def insSU (i : Nat) (Y x : Term) : Term :=
  unifv fun m => Elixir.Module.Types.Descr.«tuple_insert_static/3» (D m) Y (.integer i) x

/-- The intersection of the dynamic part of `X` with the tuples of at least `i` elements, fixed from a bound on. -/
noncomputable def interSU (X : List (Term × Term)) (i : Nat) (k : Int) : Term :=
  unifv fun m => Elixir.Module.Types.Descr.«opt_intersection/2» (D m) (dynOf X) (tszG k i)

/-- The intermediate results of inserting `value` at `i` into `.map X`, fixed from a bound on. -/
noncomputable def insNames (X : List (Term × Term)) (value : Term) (i : Nat) (k : Int) : List Term :=
  [tszG k i, interSU X i k] ++ [interSU X i k, .map (rmDyn X), .map X, .map (mapsOf (dynOf X))].flatMap fun Y =>
    [value, dynOf (mapsOf value), .map (rmDyn (mapsOf value))].map fun x => insSU i Y x

/-- On a gradual type of tuples of a group, inserting a gradual value: the upper bound of the insertion has the values
of a type of the group holding the tuples of the upper bound with a value of the upper bound of the value inserted. -/
theorem g_ins_upper_core {Nd L : List Term} {N : Nat} (pkL : ∀ d, ∃ K, GPkgL Nd L N d K)
    (unf : ∀ {j a} {A : List (Term × Term)}, TDA Nd L N j a → (∀ m, 3 ≤ m → Unf (D m) a A) →
      TDA Nd L N j (.map A))
    (lev : DLevC Nd L N) {n : Nat} {X : List (Term × Term)} (gT : GG Nd L N (n + 1 + 1) (.map X)) {value : Term}
    (gV : GG Nd L N (n + 1) value) (i : Nat) {k : Int}
    (rk : Elixir.Module.Types.Descr.«tuple_of_size_at_least/1» (.integer i) = .ok (tszG k i))
    (key : KeyOk (.tuple #[.integer k, .atom "open", Term.list (List.replicate i (.atom "term"))]))
    (hx : ∀ a ∈ insNames X value i k, HashD N (· ∈ L) a) {jR : Nat} {R₂ : List (Term × Term)}
    (tR₂ : TDA Nd L N jR (.map R₂))
    (sR₂ : ∀ w, GDen Nd L N jR (.map R₂) w ↔ ∃ u, w = gwTup u ∧
      Ins (fun v => GDen Nd L N (n + 1 + 1) (upper (.map X)) (gwTup v)) i (GDen Nd L N (n + 1 + 1) (upper value)) u) :
    ∃ B, ∀ m, B ≤ m → ∀ R, Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) (.map X) (.integer i) value =
        .ok (.map R) →
      ∃ uR, Elixir.Module.Types.Descr.«upper_bound/1» (D m) (.map R) = .ok uR ∧
        Elixir.Module.Types.Descr.«equal?/2» (D m) uR (.map R₂) = .ok (.atom "true") := by
  -- The intermediate results, named before the invariant.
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
    g_ins_any pkL lev gT hxT i rk key hT
      (fun s hs => by
        rw [← show insSU i _ _ = s from unifv_eq hs]; exact hins (.map X₀) (by simp only [List.mem_cons, true_or, or_true]) x mx)
      (fun Dy hD c hc => by
        have e : c₁ = c := by
          have e' : dynOf X₀ = Dy := eDy Dy hD
          simp only [c₁, interSU]; rw [e']; exact unifv_eq hc
        rw [← e]; exact hx' _ (by simp))
      (fun Dy hD c s hc hs => by
        have e : c₁ = c := by
          have e' : dynOf X₀ = Dy := eDy Dy hD
          simp only [c₁, interSU]; rw [e']; exact unifv_eq hc
        rw [← show insSU i c _ = s from unifv_eq hs, ← e]; exact hins c₁ (by simp only [List.mem_cons, true_or]) x mx)
      (fun s hs => by
        rw [← show insSU i _ _ = s from unifv_eq hs]; exact hins (.map (rmDyn X₀)) (by simp only [List.mem_cons, true_or, or_true]) x mx)
  rcases gV with ⟨tv, sv⟩ | ⟨V, Vd, rfl, hV, tVs, tVd, incV, -, shVd⟩
  · -- A static value: one insertion.
    have mv : value ∈ [value, Vd₀, Vs₀] := by simp only [List.mem_cons, true_or]
    obtain ⟨Bv, Jv, -, fv⟩ := gany value mv tv
    have uvv : upper value = value := by
      rcases sv with rfl | ⟨Z, rfl, sZ⟩
      · rfl
      · exact upper_static sZ
    obtain ⟨K₂, pl₂⟩ := pkL (Jv + n + jR + 1)
    obtain ⟨K, -, Kl, -, -, Fn, Ty, -, -, F, -, sp, -, -, -, -, mono, fT, fN, inF, sub, cg, ops, lift, -⟩ :=
      lev (Jv + n + jR + 1 + 1) 2 0
    refine ⟨Bv + Kl + 3 + K, fun m hm R run => ?_⟩
    rw [insert_at_static _ _ _ sv] at run
    obtain ⟨gR, -, uR, -, sem⟩ := fv (Jv + n + jR + 1) (by omega) pl₂.pk sp mono fT fN inF sub cg
      (fun j hj => ops j (by omega)) lift (fun h u => unf h u) m (by omega) R run
    have tR₂J : TDA Nd L N (Jv + n + jR + 1 + 1) (.map R₂) := tda_mono (by omega) tR₂
    refine ⟨_, upper_bound_run (GGT.ubGN gR), gT_eq_true sp (sub uR) (sub (inF tR₂J)) (by omega) fun w => ?_⟩
    rw [sem, ← lift tR₂J, ← gden_up pkL (show jR ≤ Jv + n + jR + 1 + 1 by omega) tR₂, sR₂, uvv]
  · -- A gradual value: the insertions of its dynamic and static parts, united.
    have eVd : Vd₀ = Vd := by simp [Vd₀, V₀, mapsOf, dynOf, hV]
    have mVd : Vd ∈ [Term.map V, Vd₀, Vs₀] := by rw [eVd]; simp only [List.mem_cons, true_or, or_true]
    have mVs : Term.map (rmDyn V) ∈ [Term.map V, Vd₀, Vs₀] := by
      simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inl rfl))
    obtain ⟨Bd, Jd, shd, fd⟩ := gany Vd mVd tVd
    obtain ⟨Bs, Js, shs, fs⟩ := gany (.map (rmDyn V)) mVs tVs
    obtain ⟨K₂, pl₂⟩ := pkL (Jd + Js + n + jR + 1)
    obtain ⟨K, -, Kl, -, -, Fn, Ty, -, -, F, -, sp, -, -, -, -, mono, fT, fN, inF, sub, cg, ops, lift, -⟩ :=
      lev (Jd + Js + n + jR + 1 + 1) 2 0
    refine ⟨Bd + Bs + Kl + 3 + K + K₁, fun m hm R run => ?_⟩
    have tR₂J : TDA Nd L N (Jd + Js + n + jR + 1 + 1) (.map R₂) := tda_mono (by omega) tR₂
    have semR₂ : ∀ w, TDen Nd Ty (.map R₂) w ↔ ∃ u, w = gwTup u ∧
        Ins (fun v => GDen Nd L N (n + 1 + 1) (upper (.map X)) (gwTup v)) i (GDen Nd L N (n + 1 + 1) Vd) u :=
      fun w => by
        rw [← lift tR₂J, ← gden_up pkL (show jR ≤ Jd + Js + n + jR + 1 + 1 by omega) tR₂, sR₂, upper_dyn hV]
    obtain ⟨R₁, r₁, cs⟩ := ins_at_grad_run hV (shd m (by omega)) (shs m (by omega))
      (g_empty1 pl₁.pk tVs (show K₁ ≤ m by omega)) run
    obtain ⟨gR₁, -, uR₁, -, sem₁⟩ := fd (Jd + Js + n + jR + 1) (by omega) pl₂.pk sp mono fT fN inF sub cg
      (fun j hj => ops j (by omega)) lift (fun h u => unf h u) m (by omega) R₁ r₁
    have shU₁ : upper (.map R₁) = .atom "term" ∨ ∃ Z, upper (.map R₁) = .map Z := by
      cases hR : mapLookup R₁ (.atom "dynamic") with
      | none => exact Or.inr ⟨R₁, upper_static hR⟩
      | some D₁ =>
        rw [upper_dyn hR]
        rcases GGT.ubGN gR₁ with h | ⟨Z, h, hd⟩
        · cases h
        · cases h; exact hd D₁ hR
    have lw : mapLookup [(Term.atom "dynamic", upper (.map R₁))] (.atom "dynamic") = some (upper (.map R₁)) := by
      simp [mapLookup]
    rcases cs with ⟨-, rfl⟩ | ⟨-, R₂', r₂, ru⟩
    · -- The static part of the value is empty: the dynamic wrapper.
      have ub : UB (.map [(.atom "dynamic", upper (.map R₁))]) :=
        Or.inr ⟨_, rfl, fun Dy h => by rw [lw] at h; cases h; exact shU₁⟩
      refine ⟨_, upper_bound_run ub, ?_⟩
      rw [upper_dyn lw]
      exact gT_eq_true sp (sub uR₁) (sub (inF tR₂J)) (by omega) fun w => by rw [sem₁, semR₂]
    · obtain ⟨gR₂', lR₂', uR₂', -, sem₂⟩ := fs (Jd + Js + n + jR + 1) (by omega) pl₂.pk sp mono fT fN inF sub cg
        (fun j hj => ops j (by omega)) lift (fun h u => unf h u) m (by omega) R₂' r₂
      have e0 : rmDyn [(Term.atom "dynamic", upper (.map R₁))] = [] := by simp [rmDyn]
      have ga : GGT Nd Ty (.map [(.atom "dynamic", upper (.map R₁))]) := by
        refine Or.inr ⟨_, upper (.map R₁), rfl, lw, ?_, sub uR₁, fun w h => ?_, shU₁⟩
        · rw [e0]; exact sp.gc.ops.none
        · rw [e0] at h; exact absurd h (gdw_none sp.gc w)
      obtain ⟨c, rc, gc, ⟨-, uc⟩, -, up⟩ := ggR_opt_union sp mono sub (ops 1 (by omega)).toU (cg 2) (fT 2) ga gR₂'
        (by rw [show lower (.map [(Term.atom "dynamic", upper (.map R₁))]) = .map [] by simp [lower, e0]]; exact fN 1)
        (by rw [upper_dyn lw]; exact uR₁) lR₂' uR₂' (m := m) (by omega)
      have ec : c = .map R :=
        Except.ok.inj (rc.symm.trans (by simpa [Elixir.Module.Types.Descr.«opt_union/2»] using ru))
      subst ec
      refine ⟨_, upper_bound_run (GGT.ubGN gc), gT_eq_true sp (sub uc) (sub (inF tR₂J)) (by omega) fun w => ?_⟩
      rw [up, upper_dyn lw, sem₁, sem₂, semR₂]
      constructor
      · rintro (h | ⟨u, rfl, w₁, y, w₂, e, l, hy, hp⟩)
        · exact h
        · refine ⟨_, rfl, w₁, y, w₂, e, l, ?_, hp⟩
          rw [← gden_up pkL (Nat.le_succ _) tVd]
          exact incV y ((gden_up pkL (Nat.le_succ _) tVs y).mpr hy)
      · exact Or.inl

/-- On a gradual type of tuples of a group, inserting a static value: the lower bound of the insertion has the values of
a type of the group holding the tuples of the lower bound with a value inserted. -/
theorem g_ins_lower_core {Nd L : List Term} {N : Nat} (pkL : ∀ d, ∃ K, GPkgL Nd L N d K)
    (unf : ∀ {j a} {A : List (Term × Term)}, TDA Nd L N j a → (∀ m, 3 ≤ m → Unf (D m) a A) →
      TDA Nd L N j (.map A))
    (lev : DLevC Nd L N) {n : Nat} {X : List (Term × Term)} (gT : GG Nd L N (n + 1 + 1) (.map X)) {value : Term}
    (tV : TDA Nd L N (n + 1) value)
    (sV : value = .atom "term" ∨ ∃ Z, value = .map Z ∧ mapLookup Z (.atom "dynamic") = none) (i : Nat) {k : Int}
    (rk : Elixir.Module.Types.Descr.«tuple_of_size_at_least/1» (.integer i) = .ok (tszG k i))
    (key : KeyOk (.tuple #[.integer k, .atom "open", Term.list (List.replicate i (.atom "term"))]))
    (hx : ∀ a ∈ insNames X value i k, HashD N (· ∈ L) a) {jR : Nat} {R₂ : List (Term × Term)}
    (tR₂ : TDA Nd L N jR (.map R₂))
    (sR₂ : ∀ w, GDen Nd L N jR (.map R₂) w ↔ ∃ u, w = gwTup u ∧
      Ins (fun v => GDen Nd L N (n + 1 + 1) (lower (.map X)) (gwTup v)) i (GDen Nd L N (n + 1 + 1) value) u) :
    ∃ B, ∀ m, B ≤ m → ∀ R, Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) (.map X) (.integer i) value =
        .ok (.map R) →
      ∃ lR, Elixir.Module.Types.Descr.«lower_bound/1» (D m) (.map R) = .ok lR ∧
        Elixir.Module.Types.Descr.«equal?/2» (D m) lR (.map R₂) = .ok (.atom "true") := by
  let c₁ := interSU X i k
  have hx' : ∀ a ∈ [tszG k i, c₁] ++
      [c₁, .map (rmDyn X), .map X, .map (mapsOf (dynOf X))].flatMap fun Y =>
        [value, dynOf (mapsOf value), .map (rmDyn (mapsOf value))].map fun x => insSU i Y x,
      HashD N (· ∈ L) a := hx
  have hins : ∀ Y ∈ [c₁, .map (rmDyn X), .map X, .map (mapsOf (dynOf X))], HashD N (· ∈ L) (insSU i Y value) :=
    fun Y mY => hx' _ (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨Y, mY, List.mem_map.mpr ⟨value,
      by simp only [List.mem_cons, true_or], rfl⟩⟩)))
  have hT : HashD N (· ∈ L) (tszG k i) := hx' _ (by simp)
  obtain ⟨K₀, pl₀⟩ := pkL (n + 1)
  obtain ⟨tS, tD⟩ := gg_parts pl₀ gT
  cases hD : mapLookup X (.atom "dynamic") with
  | none =>
    -- A static map: the static insertion.
    have tX : TDA Nd L N (n + 1 + 1) (.map X) := by rw [← rmDyn_static hD]; exact tS
    obtain ⟨s, rs, -, ts⟩ := g_ins_static pl₀ tX hD tV i
    obtain ⟨tsS, semS⟩ := ts (by
      rw [← show insSU i (.map X) value = s from unifv_eq ⟨_, rs⟩]
      exact hins _ (by simp only [List.mem_cons, true_or, or_true]))
    obtain ⟨K, -, Kl, -, -, Fn, Ty, -, -, F, -, sp, -, -, -, -, -, -, -, inF, sub, -, -, lift, -⟩ :=
      lev (n + jR + 1 + 1) 1 0
    refine ⟨K₀ + K₀ + 6 + K, fun m hm R run => ?_⟩
    rw [insert_at_static _ _ _ sV] at run
    obtain ⟨-, onlyX, srun, b', e, -, -⟩ := g_insert_tuple pl₀ tX hD tV i (by omega) run
    have eR : s = .map R := Except.ok.inj ((rs m (by omega)).symm.trans srun)
    subst eR
    have sR : mapLookup R (.atom "dynamic") = none := by rw [e, lookup_put]; simpa using hD
    have tRJ : TDA Nd L N (n + jR + 1 + 1) (.map R) := tda_mono (by omega) tsS
    have tR₂J : TDA Nd L N (n + jR + 1 + 1) (.map R₂) := tda_mono (by omega) tR₂
    refine ⟨.map R, by rw [lower_bound_run (Or.inr ⟨R, rfl⟩), lower_static sR],
      gT_eq_true sp (sub (inF tRJ)) (sub (inF tR₂J)) (by omega) fun w => ?_⟩
    rw [← lift tRJ, ← lift tR₂J, ← gden_up pkL (show n + 1 + 1 ≤ n + jR + 1 + 1 by omega) tsS,
      ← gden_up pkL (show jR ≤ n + jR + 1 + 1 by omega) tR₂, sR₂, semS onlyX, lower_static hD]
  | some Dy =>
    have eDy : dynOf X = Dy := by simp [dynOf, hD]
    obtain ⟨Bp, Jn, C₂, SR, sC₂, sSR, facts, runEq⟩ := g_ins_grad_pre pkL lev gT hD tV i rk key hT
      (fun c hc => by
        have e : c₁ = c := by simp only [c₁, interSU]; rw [eDy]; exact unifv_eq hc
        rw [← e]; exact hx' _ (by simp))
      (fun c s hc hs => by
        have e : c₁ = c := by simp only [c₁, interSU]; rw [eDy]; exact unifv_eq hc
        rw [← show insSU i c value = s from unifv_eq hs, ← e]
        exact hins c₁ (by simp only [List.mem_cons, true_or]))
      (fun s hs => by
        rw [← show insSU i (.map (rmDyn X)) value = s from unifv_eq hs]
        exact hins _ (by simp only [List.mem_cons, true_or, or_true]))
    -- The union runs at depth `Jn + n + jR + 2`.
    obtain ⟨tC₂, tSR, -, semSR⟩ := facts (Jn + n + jR + 1 + 1) (by omega)
    obtain ⟨K₂, pl₂⟩ := pkL (Jn + n + jR + 1)
    obtain ⟨K, -, Kl, -, -, Fn, Ty, -, -, F, -, sp, -, -, -, -, mono, fT, fN, inF, sub, cg, ops, lift, -⟩ :=
      lev (Jn + n + jR + 1 + 1) 1 0
    refine ⟨Bp + K + Kl + 3, fun m hm R run => ?_⟩
    rw [insert_at_static _ _ _ sV] at run
    obtain ⟨onlyS, ru⟩ : _ ∧ _ := by
      rcases runEq m (by omega) _ run with h | h | h
      · cases h
      · cases h
      · exact h
    obtain ⟨R', rR', gR', lR', -, slR', -⟩ := g_dyn_unionGT pl₂.pk sp mono fT fN inF sub cg ops lift unf (M := 0)
      (inF tC₂) (Or.inr ⟨C₂, rfl, sC₂⟩) (inF tSR)
    have rR' := rR' m (by omega)
    have eR := Except.ok.inj (rR'.symm.trans ru)
    subst eR
    have tR₂J : TDA Nd L N (Jn + n + jR + 1 + 1) (.map R₂) := tda_mono (by omega) tR₂
    refine ⟨_, lower_bound_run (Or.inr ⟨R, rfl⟩), gT_eq_true sp (sub lR') (sub (inF tR₂J)) (by omega) fun w => ?_⟩
    rw [slR', ← lift tSR, ← lift tR₂J, semSR onlyS, ← gden_up pkL (show jR ≤ Jn + n + jR + 1 + 1 by omega) tR₂,
      sR₂]
    rfl

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The gradual laws of `tuple_replace_at/3`, for any recursive node: the deletion gives one map at every call depth
from a bound on, named before the invariant (`delU`), which, once hashed, is a gradual type of the group whose bounds
hold the tuples of the bounds of the input without the element at the index; the insertion into it is then compared
with the insertion into the deletion from the bound of the input. -/

theorem gg_monoR {Nd L : List Term} {N : Nat} (pkL : ∀ d, ∃ K, GPkgL Nd L N d K) {d d' : Nat} (le : d ≤ d')
    {a : Term} (ga : GG Nd L N d a) : GG Nd L N d' a := by
  rcases ga with ⟨ha, sh⟩ | ⟨X, Dy, rfl, hD, hX, hDy, inv, hh, sh⟩
  · exact Or.inl ⟨tda_mono le ha, sh⟩
  · exact Or.inr ⟨X, Dy, rfl, hD, tda_mono le hX, tda_mono le hDy,
      fun w h => (gden_up pkL le hDy w).mp (inv w ((gden_up pkL le hX w).mpr h)), hh, sh⟩

/-- The deletion at `i` from `.map X`, fixed from a bound on. -/
noncomputable def delU (X : List (Term × Term)) (i : Nat) : Term :=
  unifv fun m => Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map X) (.integer i)

/-- The intersection of the dynamic part of `X` with the tuples of more than `i` elements, fixed from a bound on. -/
noncomputable def delInterU (X : List (Term × Term)) (i : Nat) (k : Int) : Term :=
  unifv fun m => Elixir.Module.Types.Descr.«opt_intersection/2» (D m) (dynOf X) (tszG k (i + 1))

/-- The intermediate results of deleting at `i` from `.map X`, fixed from a bound on. -/
noncomputable def delNames (X : List (Term × Term)) (i : Nat) (k : Int) : List Term :=
  [tszG k (i + 1), delInterU X i k,
    unifv (fun m => Elixir.Module.Types.Descr.«tuple_delete_static/2» (D m) (delInterU X i k) (.integer i)),
    unifv (fun m => Elixir.Module.Types.Descr.«tuple_delete_static/2» (D m) (.map (rmDyn X)) (.integer i)),
    delU X i]

/-- A static map type of a group holds only tuples, some, none of at most `i` elements, exactly when its values are
tuples longer than `i` and it holds one. -/
theorem tonly_delok {Nd L : List Term} {N d : Nat} {X : List (Term × Term)} {i : Nat} :
    (TOnlyG Nd L N d X ∧ ¬ShortG Nd L N d X i) ↔
      ((∀ w, GDen Nd L N d (.map X) w → ∃ u, w = gwTup u ∧ i < u.length) ∧
        ∃ u, GDen Nd L N d (.map X) (gwTup u) ∧ i < u.length) := by
  constructor
  · rintro ⟨⟨only, u, hu⟩, ns⟩
    have long : ∀ u, GDen Nd L N d (.map X) (gwTup u) → i < u.length := fun u hu =>
      Classical.byContradiction fun h => ns ⟨u, hu, by omega⟩
    refine ⟨fun w hw => ?_, u, hu, long u hu⟩
    obtain ⟨u', rfl⟩ := only w hw
    exact ⟨u', rfl, long u' hw⟩
  · rintro ⟨hl, u, hu, l⟩
    refine ⟨⟨fun w hw => let ⟨u, e, _⟩ := hl w hw; ⟨u, e⟩, u, hu⟩, fun ⟨u', hu', l'⟩ => ?_⟩
    obtain ⟨u'', e, l''⟩ := hl _ hu'
    rw [gwTup_inj e] at l'
    omega

/-- `tuple_delete_at/2` on a static map type of a group: one map at every call depth from a bound on, static, which,
once hashed, is a type of the group of every large enough depth; from the bound on, it gives a map exactly when the
type holds only tuples, some, none too short. -/
theorem g_del_statU {Nd L : List Term} {N : Nat} (pkL : ∀ d, ∃ K, GPkgL Nd L N d K) (lev : DLevC Nd L N) {n : Nat}
    {Y : List (Term × Term)} (hY : TDA Nd L N (n + 1) (.map Y)) (sY : mapLookup Y (.atom "dynamic") = none) (i : Nat)
    (hh : ∀ r, (∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map Y) (.integer i) = .ok r) →
      HashD N (· ∈ L) r) :
    ∃ B Bj, (∀ m, B ≤ m → ((∃ R, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map Y) (.integer i) =
        .ok (.map R)) ↔ TOnlyG Nd L N (n + 1) Y ∧ ¬ShortG Nd L N (n + 1) Y i)) ∧
      ∀ m, B ≤ m → ∀ R, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map Y) (.integer i) = .ok (.map R) →
      (∀ m', B ≤ m' → Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m') (.map Y) (.integer i) = .ok (.map R)) ∧
      mapLookup R (.atom "dynamic") = none ∧
      ∀ j, Bj ≤ j → TDA Nd L N j (.map R) ∧ ∀ w, GDen Nd L N j (.map R) w ↔ ∃ u, w = gwTup u ∧
        ∃ v₁ y v₂, u = v₁ ++ v₂ ∧ v₁.length = i ∧ GDen Nd L N (n + 1) (.map Y) (gwTup (v₁ ++ y :: v₂)) := by
  obtain ⟨K₀, pl⟩ := pkL n
  obtain ⟨M, U, hM⟩ := del_bound pl Y
  obtain ⟨K, Kp, Kl, Kg, Kz, Fn, Ty, Tp, Tz, F, G, sp, sp', up, tr, mapC, mono, -, -, inF, sub, -, ops, lift,
    gmono, gTy, gob, gfu, tG, spZ, zU, mapZ, trZ, Bz, hBz⟩ := lev (n + 1) M U
  obtain ⟨dres, rd, -⟩ := g_delete pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG hY sY i
    (fun b hb wb lines r => hM b hb wb _ lines r)
  have hd := hh _ ⟨_, rd⟩
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kg + 5, Bz, fun m hm => ?_, fun m hm R run => ?_⟩
  · obtain ⟨res, run', c⟩ := exU_at (g_delete pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG hY sY i
      (fun b hb wb lines r => hM b hb wb _ lines r)) (m := m) hm
    rw [run']
    rcases c with ⟨rfl, h⟩ | ⟨rfl, -, h⟩ | ⟨h₁, h₂, r, rfl, -⟩
    · exact ⟨(fun ⟨R, e⟩ => by cases e), fun h' => absurd h'.1 h⟩
    · exact ⟨(fun ⟨R, e⟩ => by cases e), fun h' => absurd h h'.2⟩
    · exact ⟨fun _ => ⟨h₁, h₂⟩, fun _ => ⟨_, rfl⟩⟩
  obtain ⟨res, run', ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, -, r, rfl, tr', sr⟩⟩ :=
    exU_at (g_delete pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG hY sY i
      (fun b hb wb lines r => hM b hb wb _ lines r)) (m := m) hm
  · rw [run] at run'; cases run'
  · rw [run] at run'; cases run'
  rw [run] at run'
  cases run'
  have e := Except.ok.inj ((rd m hm).symm.trans run)
  subst e
  refine ⟨rd, by simp [mapLookup], fun j hj => ?_⟩
  have zR : Tz (.map [(.atom "tuple", r)]) := mapZ ⟨_, rfl, descrC_put descrC_nil tr'⟩
  obtain ⟨tR, sR⟩ := hBz zR hd j hj
  refine ⟨tR, fun w => (sR w).symm.trans (tup_iff (fun w hw => tden_single_tuple spZ hw) (fun u => ?_) w)⟩
  rw [tden_field spZ zU trZ (E := G U) id tr' u, sr]

/-- `tuple_delete_at/2` on a gradual type of a group, under a deep invariant covering its intermediate results
(`delNames`): from a bound on, a map result is the same at every call depth, and is a gradual type of the group of
every large enough depth, whose bounds hold the tuples of the bounds of the input without the element at the index. -/
theorem g_del_any {Nd L : List Term} {N : Nat} (pkL : ∀ d, ∃ K, GPkgL Nd L N d K)
    (unf : ∀ {j a} {A : List (Term × Term)}, TDA Nd L N j a → (∀ m, 3 ≤ m → Unf (D m) a A) →
      TDA Nd L N j (.map A))
    (lev : DLevC Nd L N) {n : Nat} {X : List (Term × Term)} (gX : GG Nd L N (n + 1) (.map X)) (i : Nat) {k : Int}
    (rk : Elixir.Module.Types.Descr.«tuple_of_size_at_least/1» (.integer ((i : Int) + 1)) = .ok (tszG k (i + 1)))
    (key : KeyOk (.tuple #[.integer k, .atom "open", Term.list (List.replicate (i + 1) (.atom "term"))]))
    (hx : ∀ a ∈ delNames X i k, HashD N (· ∈ L) a) :
    ∃ B Bj, (∀ m, B ≤ m → ((∃ R, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map X) (.integer i) =
        .ok (.map R)) ↔ DelOk Nd L N (n + 1) X i)) ∧ ∀ Rd, (∃ m, B ≤ m ∧
        Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map X) (.integer i) = .ok (.map Rd)) →
      delU X i = .map Rd ∧ (mapLookup X (.atom "dynamic") = none → mapLookup Rd (.atom "dynamic") = none) ∧
      (∀ m, B ≤ m → Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map X) (.integer i) = .ok (.map Rd)) ∧
      ∀ j, Bj ≤ j → GG Nd L N j (.map Rd) ∧
        (∀ w, GDen Nd L N j (lower (.map Rd)) w ↔ ∃ u, w = gwTup u ∧ ∃ v₁ y v₂, u = v₁ ++ v₂ ∧ v₁.length = i ∧
          GDen Nd L N (n + 1) (lower (.map X)) (gwTup (v₁ ++ y :: v₂))) ∧
        ∀ w, GDen Nd L N j (upper (.map Rd)) w ↔ ∃ u, w = gwTup u ∧ ∃ v₁ y v₂, u = v₁ ++ v₂ ∧ v₁.length = i ∧
          GDen Nd L N (n + 1) (upper (.map X)) (gwTup (v₁ ++ y :: v₂)) := by
  have hT : HashD N (· ∈ L) (tszG k (i + 1)) := hx _ (by simp [delNames])
  have hdX : HashD N (· ∈ L) (delU X i) := hx _ (by simp [delNames])
  obtain ⟨K₀, pl₀⟩ := pkL n
  obtain ⟨tS, tD⟩ := gg_parts pl₀ gX
  cases hD : mapLookup X (.atom "dynamic") with
  | none =>
    have tX : TDA Nd L N (n + 1) (.map X) := by rw [← rmDyn_static hD]; exact tS
    obtain ⟨B, Bj, iffS, st⟩ := g_del_statU pkL lev tX hD i fun r hr => by rw [← unifv_eq hr]; exact hdX
    refine ⟨B, Bj, fun m hm => (iffS m hm).trans ?_, fun Rd ⟨m₀, hm₀, run₀⟩ => ?_⟩
    · unfold DelOk
      rw [lower_static hD, upper_static hD]
      exact tonly_delok
    obtain ⟨runs, sR, sem⟩ := st m₀ hm₀ Rd run₀
    refine ⟨unifv_eq ⟨B, runs⟩, fun _ => sR, runs, fun j hj => ?_⟩
    obtain ⟨tR, sR'⟩ := sem j hj
    refine ⟨Or.inl ⟨tR, Or.inr ⟨Rd, rfl, sR⟩⟩, ?_, ?_⟩
    · rw [lower_static sR, lower_static hD]; exact sR'
    · rw [upper_static sR, upper_static hD]; exact sR'
  | some Dy =>
    have eDy : dynOf X = Dy := by simp [dynOf, hD]
    obtain ⟨B, Bj, iffG, core⟩ := g_del_gradU pkL unf lev gX hD i rk key hT
      (fun c hc => by
        have e : delInterU X i k = c := by simp only [delInterU]; rw [eDy]; exact unifv_eq hc
        rw [← e]; exact hx _ (by simp [delNames]))
      (fun c s hc hs => by
        have e : delInterU X i k = c := by simp only [delInterU]; rw [eDy]; exact unifv_eq hc
        have e' : unifv (fun m => Elixir.Module.Types.Descr.«tuple_delete_static/2» (D m) (delInterU X i k)
            (.integer i)) = s := by rw [e]; exact unifv_eq hs
        rw [← e']; exact hx _ (by simp [delNames]))
      (fun s hs => by
        rw [← unifv_eq hs]; exact hx _ (by simp [delNames]))
    obtain ⟨inc, -⟩ : GSub Nd L N (n + 1) (.map (rmDyn X)) Dy ∧ True := by
      rcases gX with ⟨-, h | ⟨A, e, sA⟩⟩ | ⟨X', Dy', e, hD', -, -, inc, -, -⟩
      · cases h
      · cases e; rw [sA] at hD; cases hD
      · cases e; rw [hD] at hD'; cases hD'; exact ⟨inc, trivial⟩
    refine ⟨B, Bj, iffG, fun Rd ex => ?_⟩
    obtain ⟨runs, hsh⟩ := core Rd ex
    have eU : delU X i = .map Rd := unifv_eq ⟨B, runs⟩
    refine ⟨eU, (fun h => by cases h), runs, fun j hj => ?_⟩
    obtain ⟨gR, slo, sup⟩ := hsh (eU ▸ hdX) j hj
    refine ⟨gR, fun w => (slo w).trans Iff.rfl, fun w => (sup w).trans ?_⟩
    rw [upper_dyn hD]
    refine exists_congr fun u => and_congr_right fun _ => exists_congr fun v₁ => exists_congr fun y =>
      exists_congr fun v₂ => and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => h.elim id (inc _), Or.inl⟩

end Elixir.STTDescrProofsTest.Nest
