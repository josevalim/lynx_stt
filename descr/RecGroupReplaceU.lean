module

public import Erlang.program
public import RecGroupUnionU

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `tuple_delete_at/2` on a gradual type of a group, with its result fixed at every call depth from a bound on (the
union of the parts is `g_dyn_unionGTU`), so a deep invariant can name it; once hashed, the result is a gradual type of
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
      obtain ⟨sz, rsz, ssz⟩ := g_size1 pl₀ sp sp' up tr mapC mono inF sub ops lift tS (i + 1) (by omega) hm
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
  obtain ⟨R', rR, gR, lR, uR, slR, suR⟩ := g_dyn_unionGTU pl₂.pk sp₂ mono₂ fT₂ fN₂ inF₂ sub₂ cg₂ ops₂ lift₂ unf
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
    obtain ⟨sz, rsz, ssz⟩ := g_size1 pl₀ sp sp' up tr mapC mono inF sub ops lift tS (i + 1) (by omega) (m := m)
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
