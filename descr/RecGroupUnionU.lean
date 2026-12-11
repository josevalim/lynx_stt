module

public import Erlang.program
public import RecGroupGradDel

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `tuple_insert_at/3` of gradual values into gradual types of a group, for any recursive node. The dynamic part and
the static part of the value are each inserted with `tuple_insert_at_checked/3` (`g_ins_any`: a static map gives a
static map, a gradual map the union of `g_ins_grad_pre`), at a common level of a fold, and the dynamic wrapper of the
first is united with the second (`ggR_opt_union`, one level up). -/


/-! The shapes of the results of the insertions. -/

theorem ins_static_out {d : Dispatcher} {X : List (Term × Term)} {i x r : Term}
    (e : Elixir.Module.Types.Descr.«tuple_insert_static/3» d (.map X) i x = .ok r) : ∃ R, r = .map R := by
  unfold Elixir.Module.Types.Descr.«tuple_insert_static/3» at e
  dsimp only at e
  split at e
  · obtain ⟨b, -, e⟩ := bind_ok_inv e
    simp [Erlang.erlang.«is_map/1», Erlang.maps.«update/3»] at e
    split at e
    · cases e; exact ⟨_, rfl⟩
    · cases e
  · cases e; exact ⟨_, rfl⟩


/-- `tuple_insert_at_checked/3` on a static map gives an index error, a tuple error, or the static insertion. -/
theorem ins_checked_static_out {d : Dispatcher} {X : List (Term × Term)} (sD : mapLookup X (.atom "dynamic") = none)
    {i x r : Term} (e : Elixir.Module.Types.Descr.«tuple_insert_at_checked/3» d (.map X) i x = .ok r) :
    r = .atom "badindex" ∨ r = .atom "badtuple" ∨
      Elixir.Module.Types.Descr.«tuple_insert_static/3» d (.map X) i x = .ok r := by
  unfold Elixir.Module.Types.Descr.«tuple_insert_at_checked/3» at e
  simp only [Erlang.maps.«take/2», sD, Lynx.Except.ok_bind] at e
  obtain ⟨a₄, -, e⟩ := bind_ok_inv e
  obtain ⟨a₇, -, e⟩ := bind_ok_inv e
  obtain ⟨a₁₀, -, e⟩ := bind_ok_inv e
  rcases guard_cases _ _ _ with h | h | h <;> rw [h] at e
  · exact Or.inr (Or.inr e)
  · rcases guard_cases _ _ _ with h' | h' | h' <;> rw [h'] at e
    · cases e; exact Or.inl rfl
    · cases e; exact Or.inr (Or.inl rfl)
    · cases e
  · cases e


/-- `tuple_insert_at/3` of a gradual map value into a map, when it gives a map: the insertion of the dynamic part gives
a map, whose dynamic wrapper is the result when the static part is empty, and is otherwise united with the insertion of
the static part, also a map. -/
theorem ins_at_grad_run {d : Dispatcher} {X V : List (Term × Term)} {Vd : Term}
    (hV : mapLookup V (.atom "dynamic") = some Vd) {i : Nat}
    (sh₁ : ∀ r, Elixir.Module.Types.Descr.«tuple_insert_at_checked/3» d (.map X) (.integer i) Vd = .ok r →
      r = .atom "badindex" ∨ r = .atom "badtuple" ∨ ∃ R, r = .map R)
    (sh₂ : ∀ r, Elixir.Module.Types.Descr.«tuple_insert_at_checked/3» d (.map X) (.integer i) (.map (rmDyn V)) =
      .ok r → r = .atom "badindex" ∨ r = .atom "badtuple" ∨ ∃ R, r = .map R)
    {b : Bool} (he : Elixir.Module.Types.Descr.«empty?/1» d (.map (rmDyn V)) = .ok (boolAtom b)) {R : List (Term × Term)}
    (e : Elixir.Module.Types.Descr.«tuple_insert_at/3» d (.map X) (.integer i) (.map V) = .ok (.map R)) :
    ∃ R₁, Elixir.Module.Types.Descr.«tuple_insert_at_checked/3» d (.map X) (.integer i) Vd = .ok (.map R₁) ∧
      ((b = Bool.true ∧ R = [(.atom "dynamic", upper (.map R₁))]) ∨
        (b = Bool.false ∧ ∃ R₂, Elixir.Module.Types.Descr.«tuple_insert_at_checked/3» d (.map X) (.integer i)
          (.map (rmDyn V)) = .ok (.map R₂) ∧ Elixir.Module.Types.Descr.«opt_union/2» d
            (.map [(.atom "dynamic", upper (.map R₁))]) (.map R₂) = .ok (.map R))) := by
  rw [Elixir.Module.Types.Descr.«tuple_insert_at/3».eq_def] at e
  simp [Lynx.Except.andAlso, Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2», Int.isGE_compare,
    Erlang.maps.«take/2», hV] at e
  rw [filter_dyn] at e
  obtain ⟨r₁, h₁, e⟩ := bind_ok_inv e
  rcases sh₁ _ h₁ with rfl | rfl | ⟨R₁, rfl⟩
  · simp [Erlang.erlang.«is_map/1», Erlang.erlang.«==/2», Lynx.Except.orElse] at e
  · simp [Erlang.erlang.«is_map/1», Erlang.erlang.«==/2», Lynx.Except.orElse] at e
  refine ⟨R₁, h₁, ?_⟩
  have uR₁ : ∀ D₁, mapLookup R₁ (.atom "dynamic") = some D₁ → upper (.map R₁) = D₁ := fun D₁ h => upper_dyn h
  cases hR : mapLookup R₁ (.atom "dynamic") with
  | none =>
    rw [upper_static hR]
    cases b <;> simp [Erlang.erlang.«is_map/1», Lynx.Except.orElse, Lynx.Except.tryWith, getMapKeys_single, hR, he,
      boolAtom] at e ⊢
    · obtain ⟨r₂, h₂, e⟩ := bind_ok_inv e
      rcases sh₂ _ h₂ with rfl | rfl | ⟨R₂, rfl⟩
      · simp [Erlang.erlang.«==/2»] at e
      · simp [Erlang.erlang.«==/2»] at e
      · exact ⟨R₂, h₂, by simpa [Erlang.erlang.«is_map/1», Lynx.Except.orElse, Lynx.Except.tryWith] using e⟩
    · first | exact e.symm | exact e | done
  | some D₁ =>
    rw [upper_dyn hR]
    cases b <;> simp [Erlang.erlang.«is_map/1», Lynx.Except.orElse, Lynx.Except.tryWith, getMapKeys_single, hR, he,
      boolAtom] at e ⊢
    · obtain ⟨r₂, h₂, e⟩ := bind_ok_inv e
      rcases sh₂ _ h₂ with rfl | rfl | ⟨R₂, rfl⟩
      · simp [Erlang.erlang.«==/2»] at e
      · simp [Erlang.erlang.«==/2»] at e
      · exact ⟨R₂, h₂, by simpa [Erlang.erlang.«is_map/1», Lynx.Except.orElse, Lynx.Except.tryWith] using e⟩
    · first | exact e.symm | exact e | done

/-- `opt_union/2` of a map of a dynamic part only with a map gives a map. -/
theorem opt_union_wrap_out {d : Dispatcher} {c : Term} {Y : List (Term × Term)} {r : Term}
    (e : Elixir.Module.Types.Descr.«opt_union/2» d (.map [(.atom "dynamic", c)]) (.map Y) = .ok r) :
    ∃ R, r = .map R := by
  simp only [Elixir.Module.Types.Descr.«opt_union/2»] at e
  by_cases nY : Y = []
  · subst nY; rw [opt_union_nil_r] at e; cases e; exact ⟨_, rfl⟩
  rw [opt_union_run_grad d _ (by simp) nY (Or.inl (by simp [mapLookup]))] at e
  unfold Elixir.Module.Types.Descr.«symmetrical_merge/3» Erlang.maps.«merge_with/3» at e
  split at e
  · obtain ⟨_, -, e⟩ := bind_ok_inv e
    cases e; exact ⟨_, rfl⟩
  all_goals cases e

theorem ins_mono {V : Type} {P P' : List V → Prop} {i : Nat} {Q : V → Prop} {w : List V} (hP : ∀ u, P u → P' u)
    (h : Ins P i Q w) : Ins P' i Q w :=
  let ⟨w₁, y, w₂, e, l, hy, hp⟩ := h; ⟨w₁, y, w₂, e, l, hy, hP _ hp⟩

/-- `tuple_insert_at_checked/3` of a static value of a group into a map type of a group, under a deep invariant
covering the intermediate results: from a bound on, at the levels of a fold of any large enough depth, a map result is
a gradual type whose bounds are in the first level and hold the tuples of the same bounds of the input with a value
inserted. -/
theorem g_ins_any {Nd L : List Term} {N : Nat} (pkL : ∀ d, ∃ K, GPkgL Nd L N d K) (lev : DLevC Nd L N) {n : Nat}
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
        r = .atom "badindex" ∨ r = .atom "badtuple" ∨ ∃ R, r = .map R) ∧ ∀ J, Jn ≤ J → ∀ {K₀ Kf Kl : Nat} {Fn Ty : Term → Prop} {F : Nat → Term → Prop},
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
    refine ⟨K₀ + K₀ + 6, n + 1, fun m hm r run => ?_,
      fun J hJ {K₁ Kf Kl Fn Ty F} pk sp mono fT fN inF sub cg ops lift unf m hm R run => ?_⟩
    · rcases ins_checked_static_out hD run with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (ins_static_out h))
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
    obtain ⟨inc, -⟩ : GSub Nd L N (n + 1) (.map (rmDyn X)) Dy ∧ True := by
      rcases gX with ⟨-, h | ⟨A, e, sA⟩⟩ | ⟨X', Dy', e, hD', -, -, inc, -, -⟩
      · cases h
      · cases e; rw [sA] at hD; cases hD
      · cases e; rw [hD] at hD'; cases hD'; exact ⟨inc, trivial⟩
    refine ⟨Bp, Jn, fun m hm r run => ?_,
      fun J hJ {K₁ Kf Kl Fn Ty F} pk sp mono fT fN inF sub cg ops lift unf m hm R run => ?_⟩
    · rcases runEq m hm r run with h | h | ⟨-, h⟩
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

/-- `tuple_insert_at/3` of a static value into a static map type of a group, whose static insertion is hashed: a map
result is a type of the group holding the tuples with a value inserted. -/
theorem g_ins_rhs {Nd L : List Term} {N j K₀ : Nat} (pl : GPkgL Nd L N j K₀) {U : List (Term × Term)}
    (tU : TDA Nd L N (j + 1) (.map U)) (sU : mapLookup U (.atom "dynamic") = none) {x : Term} (tx : TDA Nd L N j x)
    (sx : x = .atom "term" ∨ ∃ Z, x = .map Z ∧ mapLookup Z (.atom "dynamic") = none) (i : Nat)
    (hh : ∀ s, (∃ B, ∀ m, B ≤ m →
      Elixir.Module.Types.Descr.«tuple_insert_static/3» (D m) (.map U) (.integer i) x = .ok s) → HashD N (· ∈ L) s) :
    ∀ m, K₀ + K₀ + 6 ≤ m → ∀ R₂,
      Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) (.map U) (.integer i) x = .ok (.map R₂) →
      TDA Nd L N (j + 1) (.map R₂) ∧ ∀ w, GDen Nd L N (j + 1) (.map R₂) w ↔ ∃ u, w = gwTup u ∧
        Ins (fun v => GDen Nd L N (j + 1) (.map U) (gwTup v)) i (GDen Nd L N (j + 1) x) u := by
  obtain ⟨s, rs, -, ts⟩ := g_ins_static pl tU sU tx i
  obtain ⟨tsU, semU⟩ := ts (hh _ ⟨_, rs⟩)
  intro m hm R₂ run
  rw [insert_at_static _ _ _ sx] at run
  obtain ⟨-, onlyU, srun, -⟩ := g_insert_tuple pl tU sU tx i hm run
  have e : s = .map R₂ := Except.ok.inj ((rs m hm).symm.trans srun)
  subst e
  exact ⟨tsU, semU onlyU⟩

/-- On a gradual type of tuples of a group, inserting a gradual value: the upper bound of the insertion is the insertion
of the upper bound of the value into the upper bound of the tuples. -/
theorem g_insert_upper {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple value : Term} (ct : Canonical tuple) (cv : Canonical value) (i : Nat) :
    ∃ B, ∀ m, B ≤ m →
      «arrows_gradual?/2» (D m) tuple (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      «arrows_gradual?/2» (D m) value (.tuple #[.integer n, node]) = .ok (.atom "true") →
      ∀ R, Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) tuple (.integer i) value = .ok (.map R) →
      ∀ u uv R₂, Elixir.Module.Types.Descr.«upper_bound/1» (D m) tuple = .ok u →
        Elixir.Module.Types.Descr.«upper_bound/1» (D m) value = .ok uv →
        Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) u (.integer i) uv = .ok (.map R₂) →
        ∃ uR, Elixir.Module.Types.Descr.«upper_bound/1» (D m) (.map R) = .ok uR ∧
          Elixir.Module.Types.Descr.«equal?/2» (D m) uR (.map R₂) = .ok (.atom "true") := by
  obtain ⟨k, rk, key⟩ := tszG_run i
  -- The intermediate results, named before the invariant.
  let X₀ : List (Term × Term) := match tuple with | .map X => X | _ => []
  let Dy₀ : Term := (mapLookup X₀ (.atom "dynamic")).getD (.atom "term")
  let Y₀ : List (Term × Term) := match Dy₀ with | .map B => B | _ => []
  let V₀ : List (Term × Term) := match value with | .map V => V | _ => []
  let Vd₀ : Term := (mapLookup V₀ (.atom "dynamic")).getD (.atom "term")
  let Vs₀ : Term := .map (rmDyn V₀)
  let c₁ := unifv fun m => Elixir.Module.Types.Descr.«opt_intersection/2» (D m) Dy₀ (tszG k i)
  let insS : Term → Term → Term := fun Y x =>
    unifv fun m => Elixir.Module.Types.Descr.«tuple_insert_static/3» (D m) Y (.integer i) x
  obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_del_setupXC cn rn ([tuple, value, tszG k i, c₁] ++
    [c₁, .map (rmDyn X₀), .map X₀, .map Y₀].flatMap fun Y => [value, Vd₀, Vs₀].map fun x => insS Y x)
  have hins : ∀ Y ∈ [c₁, .map (rmDyn X₀), .map X₀, .map Y₀], ∀ x ∈ [value, Vd₀, Vs₀],
      HashD N (· ∈ L) (insS Y x) := fun Y mY x mx =>
    hx _ (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨Y, mY, List.mem_map.mpr ⟨x, mx, rfl⟩⟩)))
  have hT : HashD N (· ∈ L) (tszG k i) := hx _ (by simp)
  rcases gg_or cn mt pkL (n + 1) ct (hx _ (by simp)) with ⟨B, nb⟩ | gT
  · exact ⟨B, fun m hm h => absurd h (nb m hm)⟩
  rcases gg_or cn mt pkL n cv (hx _ (by simp)) with ⟨B, nb⟩ | gV
  · exact ⟨B, fun m hm _ h => absurd h (nb m hm)⟩
  rcases gT.shape with rfl | ⟨X, rfl⟩
  · exact ⟨0, fun m _ _ _ R h => by rw [insert_at_term] at h; cases h⟩
  have eX₀ : X₀ = X := rfl
  obtain ⟨K₀, pl₀⟩ := pkL (n + 1)
  obtain ⟨K₁, pl₁⟩ := pkL n
  -- The upper bound of the tuples: the top type (no insertion) or a static map the insertions are hashed for.
  have tUp := gT.up
  have shU : upper (.map X) = .atom "term" ∨ ∃ U, upper (.map X) = .map U ∧
      mapLookup U (.atom "dynamic") = none ∧ (Term.map U = .map X₀ ∨ Term.map U = .map Y₀) := by
    have gT' := gT
    rcases gT' with ⟨-, h | ⟨A, e, sA⟩⟩ | ⟨X', Dy, e, hD, -, -, -, -, sh⟩
    · cases h
    · cases e; exact Or.inr ⟨X, upper_static sA, sA, Or.inl rfl⟩
    · cases e
      rw [upper_dyn hD]
      rcases sh with rfl | ⟨B', rfl⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨B', rfl, (g_descr pl₀.pk (by rw [upper_dyn hD] at tUp; exact tUp)).static, Or.inr ?_⟩
        simp [Y₀, Dy₀, X₀, hD]
  rcases shU with hu | ⟨U, hu, sU, mU⟩
  · exact ⟨0, fun m _ _ _ R _ u uv R₂ ru _ run₂ => by
      rw [upper_bound_run gT.ub, hu] at ru; cases ru; rw [insert_at_term] at run₂; cases run₂⟩
  have tU : TDA Nd L N (n + 1 + 1) (.map U) := by rw [← hu]; exact tUp
  have eDy : ∀ Dy, mapLookup X (.atom "dynamic") = some Dy → Dy₀ = Dy := fun Dy hD => by simp [Dy₀, X₀, hD]
  have gany := fun (x : Term) (mx : x ∈ [value, Vd₀, Vs₀]) (hxT : TDA Nd L N (n + 1) x) =>
    g_ins_any pkL lev gT hxT i rk key hT
      (fun s hs => by
        rw [← unifv_eq hs]; exact hins (.map X₀) (by simp only [List.mem_cons, true_or, or_true]) x mx)
      (fun Dy hD c hc => by
        have e : c₁ = c := by simp only [c₁, eDy Dy hD]; exact unifv_eq hc
        rw [← e]; exact hx _ (by simp))
      (fun Dy hD c s hc hs => by
        have e : c₁ = c := by simp only [c₁, eDy Dy hD]; exact unifv_eq hc
        rw [← unifv_eq hs, ← e]; exact hins c₁ (by simp only [List.mem_cons, true_or]) x mx)
      (fun s hs => by
        rw [← unifv_eq hs]; exact hins (.map (rmDyn X₀)) (by simp only [List.mem_cons, true_or, or_true]) x mx)
  have hU : ∀ x ∈ [value, Vd₀, Vs₀], ∀ s, (∃ B, ∀ m, B ≤ m →
      Elixir.Module.Types.Descr.«tuple_insert_static/3» (D m) (.map U) (.integer i) x = .ok s) →
      HashD N (· ∈ L) s := fun x mx s hs => by
    rw [← unifv_eq hs]
    rcases mU with e | e <;> rw [e] <;> exact hins _ (by simp only [List.mem_cons, true_or, or_true]) x mx
  rcases gV with ⟨tv, sv⟩ | ⟨V, Vd, rfl, hV, tVs, tVd, incV, -, shVd⟩
  · -- A static value: one insertion.
    have mv : value ∈ [value, Vd₀, Vs₀] := by simp only [List.mem_cons, true_or]
    obtain ⟨Bv, Jv, -, fv⟩ := gany value mv tv
    have rhs := g_ins_rhs pl₀ tU sU tv sv i (hU value mv)
    have uvv : upper value = value := by
      rcases sv with rfl | ⟨Z, rfl, sZ⟩
      · rfl
      · exact upper_static sZ
    have ubv : UB value := by
      rcases sv with rfl | ⟨Z, rfl, sZ⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨Z, rfl, fun Dy h => by rw [sZ] at h; cases h⟩
    obtain ⟨K₂, pl₂⟩ := pkL (Jv + n + 1)
    obtain ⟨K, -, Kl, -, -, Fn, Ty, -, -, F, -, sp, -, -, -, -, mono, fT, fN, inF, sub, cg, ops, lift, -⟩ :=
      lev (Jv + n + 1 + 1) 2 0
    refine ⟨Bv + Kl + 3 + K₀ + K₀ + 6 + K, fun m hm _ _ R run u uv R₂ ru ruv run₂ => ?_⟩
    rw [upper_bound_run gT.ub, hu] at ru; cases ru
    rw [upper_bound_run ubv, uvv] at ruv; cases ruv
    obtain ⟨tR₂, sR₂⟩ := rhs m (by omega) R₂ run₂
    rw [insert_at_static _ _ _ sv] at run
    obtain ⟨gR, -, uR, -, sem⟩ := fv (Jv + n + 1) (by omega) pl₂.pk sp mono fT fN inF sub cg
      (fun j hj => ops j (by omega)) lift (fun h u => unf h u) m (by omega) R run
    have tR₂J : TDA Nd L N (Jv + n + 1 + 1) (.map R₂) := tda_mono (by omega) tR₂
    refine ⟨_, upper_bound_run (GGT.ubGN gR), gT_eq_true sp (sub uR) (sub (inF tR₂J)) (by omega) fun w => ?_⟩
    rw [sem, ← lift tR₂J, ← gden_up pkL (show n + 1 + 1 ≤ Jv + n + 1 + 1 by omega) tR₂, sR₂, hu]
  · -- A gradual value: the insertions of its dynamic and static parts, united.
    have eVd : Vd₀ = Vd := by simp [Vd₀, V₀, hV]
    have sVd : Vd = .atom "term" ∨ ∃ Z, Vd = .map Z ∧ mapLookup Z (.atom "dynamic") = none := by
      rcases shVd with rfl | ⟨Z, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨Z, rfl, (g_descr pl₁.pk tVd).static⟩
    have mVd : Vd ∈ [Term.map V, Vd₀, Vs₀] := by rw [eVd]; simp only [List.mem_cons, true_or, or_true]
    have mVs : Term.map (rmDyn V) ∈ [Term.map V, Vd₀, Vs₀] := by
      simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inl rfl))
    obtain ⟨Bd, Jd, shd, fd⟩ := gany Vd mVd tVd
    obtain ⟨Bs, Js, shs, fs⟩ := gany (.map (rmDyn V)) mVs tVs
    have rhs := g_ins_rhs pl₀ tU sU tVd sVd i (hU Vd mVd)
    obtain ⟨K₂, pl₂⟩ := pkL (Jd + Js + n + 1)
    obtain ⟨K, -, Kl, -, -, Fn, Ty, -, -, F, -, sp, -, -, -, -, mono, fT, fN, inF, sub, cg, ops, lift, -⟩ :=
      lev (Jd + Js + n + 1 + 1) 2 0
    refine ⟨Bd + Bs + Kl + 3 + K₀ + K₀ + 6 + K + K₁, fun m hm _ _ R run u uv R₂ ru ruv run₂ => ?_⟩
    rw [upper_bound_run gT.ub, hu] at ru; cases ru
    rw [upper_bound_run (Or.inr ⟨V, rfl, fun Dy' h => by rw [hV] at h; cases h; exact shVd⟩), upper_dyn hV] at ruv
    cases ruv
    obtain ⟨tR₂, sR₂⟩ := rhs m (by omega) R₂ run₂
    have tR₂J : TDA Nd L N (Jd + Js + n + 1 + 1) (.map R₂) := tda_mono (by omega) tR₂
    have semR₂ : ∀ w, TDen Nd Ty (.map R₂) w ↔ ∃ u, w = gwTup u ∧
        Ins (fun v => GDen Nd L N (n + 1 + 1) (.map U) (gwTup v)) i (GDen Nd L N (n + 1 + 1) Vd) u := fun w => by
      rw [← lift tR₂J, ← gden_up pkL (show n + 1 + 1 ≤ Jd + Js + n + 1 + 1 by omega) tR₂, sR₂]
    obtain ⟨R₁, r₁, cs⟩ := ins_at_grad_run hV (shd m (by omega)) (shs m (by omega))
      (g_empty1 pl₁.pk tVs (show K₁ ≤ m by omega)) run
    obtain ⟨gR₁, -, uR₁, -, sem₁⟩ := fd (Jd + Js + n + 1) (by omega) pl₂.pk sp mono fT fN inF sub cg
      (fun j hj => ops j (by omega)) lift (fun h u => unf h u) m (by omega) R₁ r₁
    rw [hu] at sem₁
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
    · obtain ⟨gR₂', lR₂', uR₂', -, sem₂⟩ := fs (Jd + Js + n + 1) (by omega) pl₂.pk sp mono fT fN inF sub cg
        (fun j hj => ops j (by omega)) lift (fun h u => unf h u) m (by omega) R₂' r₂
      rw [hu] at sem₂
      have e0 : rmDyn [(Term.atom "dynamic", upper (.map R₁))] = [] := by simp [rmDyn]
      have ga : GGT Nd Ty (.map [(.atom "dynamic", upper (.map R₁))]) := by
        refine Or.inr ⟨_, upper (.map R₁), rfl, lw, ?_, sub uR₁, fun w h => ?_, shU₁⟩
        · rw [e0]; exact sp.gc.ops.none
        · rw [e0] at h; exact absurd h (gdw_none sp.gc w)
      obtain ⟨c, rc, gc, ⟨-, uc⟩, -, up⟩ := ggR_opt_union sp mono sub (ops 1 (by omega)).toU (cg 2) (fT 2) ga gR₂'
        (by rw [show lower (.map [(Term.atom "dynamic", upper (.map R₁))]) = .map [] by simp [lower, e0]]; exact fN 1)
        (by rw [upper_dyn lw]; exact uR₁) lR₂' uR₂' (m := m) (by omega)
      have ec : c = .map R := Except.ok.inj (rc.symm.trans (by simpa [Elixir.Module.Types.Descr.«opt_union/2»] using ru))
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

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Optimized unions of gradual types over a class give one type at every call depth from a bound on: the calls on the
static keys are those of the union of the static parts, and the call on the dynamic key those of the union of the
upper bounds, each fixed from a bound on (`opt_unionU`), so the merges agree (`merge_detGO`). -/

/-- Optimized unions of maps with a dynamic part give the same map at two call depths whose calls on the shared keys of
the aligned maps agree. -/
theorem opt_union_grad_congrU {X Y : List (Term × Term)} (nX : X ≠ []) (nY : Y ≠ [])
    (g : (mapLookup X (.atom "dynamic")).isSome ∨ (mapLookup Y (.atom "dynamic")).isSome) {k k' : Nat}
    (h : ∀ q x y, mapLookup (alignT X) q = some x → mapLookup (alignT Y) q = some y →
      Elixir.Module.Types.Descr.«opt_union/4» (D k) q x y (.map []) =
        Elixir.Module.Types.Descr.«opt_union/4» (D k') q x y (.map [])) :
    Elixir.Module.Types.Descr.«opt_union/3» (D (k + 1)) (.map X) (.map Y) (.map []) =
      Elixir.Module.Types.Descr.«opt_union/3» (D (k' + 1)) (.map X) (.map Y) (.map []) := by
  rw [opt_union_run_grad _ _ nX nY g, opt_union_run_grad _ _ nX nY g]
  refine merge_detGO ⟨_, _, _, _, rfl⟩ ⟨_, _, _, _, rfl⟩ fun e me v hv => ?_
  rw [show (Term.function false "Elixir.Module.Types.Descr" "-opt_union/3-anonymous-0-" 3 #[.map []]) =
    ouFGO (.map []) from rfl, ouF_callGO, ouF_callGO]
  exact h e.1 v e.2 hv (mapLookup_of_mem_mapEntries me)

/-- Unions of the dynamic parts of two maps give the same map at two call depths whose calls on the shared keys
agree. -/
theorem dyn_union_congrU {X Y : List (Term × Term)} {k k' : Nat}
    (h : ∀ q x y, mapLookup X q = some x → mapLookup Y q = some y →
      Elixir.Module.Types.Descr.«opt_union/4» (D k) q x y (.map []) =
        Elixir.Module.Types.Descr.«opt_union/4» (D k') q x y (.map [])) :
    Elixir.Module.Types.Descr.«dynamic_union/3» (D (k + 1)) (.map X) (.map Y) (ouDGO (.map [])) =
      Elixir.Module.Types.Descr.«dynamic_union/3» (D (k' + 1)) (.map X) (.map Y) (ouDGO (.map [])) := by
  rw [dyn_union_maps, dyn_union_maps]
  refine merge_detGO ⟨_, _, _, _, rfl⟩ ⟨_, _, _, _, rfl⟩ fun e me v hv => ?_
  rw [ouD_callGO, ouD_callGO]
  exact h e.1 v e.2 hv (mapLookup_of_mem_mapEntries me)

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
  {E R : Term → Prop} {Ke : Nat} (eR : ∀ {a}, E a → R a) (rT : ∀ {a}, R a → Ty a)
  (oa : OptAt E E R GW (gdw Ty Nd nodeExp) Ke [])
  (rcong : ∀ {A B : List (Term × Term)}, R (.map B) → (∀ q, mapLookup A q = mapLookup B q) → R (.map A))
  (rt : R (.atom "term"))
include sp eR rT oa

/-- The calls of `opt_union/4` on the shared keys of static maps of `E` give one value from a bound on: the value the
union of the maps holds there. -/
theorem static_callsU {A B : List (Term × Term)} (hA : E (.map A)) (hB : E (.map B))
    (sA : mapLookup A (.atom "dynamic") = none) (sB : mapLookup B (.atom "dynamic") = none)
    {q x y : Term} (hx : mapLookup A q = some x) (hy : mapLookup B q = some y) :
    ∃ u, ∀ k, Ke ≤ k + 1 → Elixir.Module.Types.Descr.«opt_union/4» (D k) q x y (.map []) = .ok u := by
  have nA : A ≠ [] := by rintro rfl; simp [mapLookup] at hx
  have nB : B ≠ [] := by rintro rfl; simp [mapLookup] at hy
  obtain ⟨c, -, run, -⟩ := oa.opt_unionU hA hB
  have at_k : ∀ k, Ke ≤ k + 1 → ∃ u, Elixir.Module.Types.Descr.«opt_union/4» (D k) q x y (.map []) = .ok u ∧
      ∃ U, c = .map U ∧ mapLookup U q = some u := by
    intro k hk
    obtain ⟨Us, -, -, -, calls⟩ := static_unionT sp eR rT oa.toU hA hB sA sB hk
    obtain ⟨u, ru⟩ := calls q x y hx hy
    obtain ⟨U, rU, lU⟩ := merge_gen (D (k + 1)) "Elixir.Module.Types.Descr" "-opt_union/3-anonymous-0-" #[.map []]
      (fun q x y => Elixir.Module.Types.Descr.«opt_union/4» (D k) q x y (.map [])) (fun q x y => ouF_callGO k _ q x y)
      A B (keysT sp (rT <| eR hB)) calls
    have r := run (k + 1) hk
    rw [opt_union_static_runGO _ _ nA nB sA sB] at r
    exact ⟨u, ru, U, Except.ok.inj (r.symm.trans rU), (lU q).2.2 x y u hx hy ru⟩
  obtain ⟨u₀, -, U₀, e₀, l₀⟩ := at_k Ke (by omega)
  refine ⟨u₀, fun k hk => ?_⟩
  obtain ⟨u, r, U, e, l⟩ := at_k k hk
  rw [e₀] at e; cases e
  rw [l₀] at l; cases l
  exact r

/-- Optimized unions of gradual types over a class give the same result at every call depth from `Ke + 2` on. -/
theorem ggR_opt_union_same {a b : Term} (ga : GGT Nd Ty a) (gb : GGT Nd Ty b) (ela : E (lower a))
    (eua : E (upper a)) (elb : E (lower b)) (eub : E (upper b)) {m : Nat} (hm : Ke + 2 ≤ m) :
    Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map []) =
      Elixir.Module.Types.Descr.«opt_union/3» (D (Ke + 2)) a b (.map []) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rcases ga.shape with rfl | ⟨X, rfl⟩
  · rw [opt_union_term_left, opt_union_term_left]
  rcases gb.shape with rfl | ⟨Y, rfl⟩
  · rw [opt_union_term_r, opt_union_term_r]
  by_cases nX : X = []
  · subst nX; rw [opt_union_nil_l, opt_union_nil_l]
  by_cases nY : Y = []
  · subst nY; rw [opt_union_nil_r, opt_union_nil_r]
  by_cases st : mapLookup X (.atom "dynamic") = none ∧ mapLookup Y (.atom "dynamic") = none
  · have eX : E (.map X) := by rw [← lower_static st.1]; exact ela
    have eY : E (.map Y) := by rw [← lower_static st.2]; exact elb
    obtain ⟨c, -, run, -⟩ := oa.opt_unionU eX eY
    rw [run _ (by omega), run _ (by omega)]
  have g : (mapLookup X (.atom "dynamic")).isSome ∨ (mapLookup Y (.atom "dynamic")).isSome := by
    cases hX : mapLookup X (.atom "dynamic") <;> cases hY : mapLookup Y (.atom "dynamic") <;> simp_all
  have hlX : E (.map (rmDyn X)) := ela
  have hlY : E (.map (rmDyn Y)) := elb
  rw [show Ke + 2 = (Ke + 1) + 1 from rfl]
  refine opt_union_grad_congrU nX nY g fun q x y hx hy => ?_
  by_cases e : compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") = .eq
  · obtain rfl := (compareExact_eq_atom q _).mp e
    rw [align_dyn] at hx hy; cases hx; cases hy
    rw [opt_union_dyn, opt_union_dyn]
    rcases GGT.up_shape ga with hu | ⟨X', hu⟩
    · rw [hu, dyn_union_term_l, dyn_union_term_l]
    rcases GGT.up_shape gb with hv | ⟨Y', hv⟩
    · rw [hu, hv, dyn_union_term_r, dyn_union_term_r]
    rw [hu] at eua ⊢
    rw [hv] at eub ⊢
    have sX := g_staticT sp (rT <| eR eua) X' rfl
    have sY := g_staticT sp (rT <| eR eub) Y' rfl
    obtain ⟨k₁, rfl⟩ : ∃ k₁, k = k₁ + 1 := ⟨k - 1, by omega⟩
    rw [show Ke + 1 = Ke + 1 from rfl]
    obtain ⟨j, hj⟩ : ∃ j, Ke + 1 = j + 1 := ⟨Ke, rfl⟩
    rw [hj]
    refine dyn_union_congrU fun q x y hx hy => ?_
    obtain ⟨u, hu⟩ := static_callsU sp eR rT oa eua eub sX sY hx hy
    rw [hu k₁ (by omega), hu j (by omega)]
  · rw [align_lookup X e] at hx
    rw [align_lookup Y e] at hy
    obtain ⟨u, hu⟩ := static_callsU sp eR rT oa hlX hlY (rmDyn_staticGO X) (rmDyn_staticGO Y) hx hy
    rw [hu k (by omega), hu (Ke + 1) (by omega)]

include rcong rt in
/-- Optimized unions of gradual types over a class unite both bounds, one result at every call depth from `Ke + 2`
on. -/
theorem ggR_opt_unionU {a b : Term} (ga : GGT Nd Ty a) (gb : GGT Nd Ty b) (ela : E (lower a)) (eua : E (upper a))
    (elb : E (lower b)) (eub : E (upper b)) :
    ∃ c, (∀ m, Ke + 2 ≤ m → Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map []) = .ok c) ∧ GGT Nd Ty c ∧
      (R (lower c) ∧ R (upper c)) ∧
      (∀ w, TDen Nd Ty (lower c) w ↔ TDen Nd Ty (lower a) w ∨ TDen Nd Ty (lower b) w) ∧
      (∀ w, TDen Nd Ty (upper c) w ↔ TDen Nd Ty (upper a) w ∨ TDen Nd Ty (upper b) w) := by
  obtain ⟨c, rc, gc, rr, lo, up⟩ := ggR_opt_union sp eR rT oa.toU rcong rt ga gb ela eua elb eub (m := Ke + 2)
    (Nat.le_refl _)
  exact ⟨c, fun m hm => (ggR_opt_union_same sp eR rT oa ga gb ela eua elb eub hm).trans rc, gc, rr, lo, up⟩

end

/-! `opt_union/2` of a type with only a dynamic part and a static type of the top level of a fold, uniform. -/

section
variable {Nd L : List Term} {N n K₀ : Nat} (pk : GPkg Nd L N (n + 1) K₀)
  {Fn Ty : Term → Prop} {K Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (cg : ∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A))
  (ops : ∀ i, i < M + 1 → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [])
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  (unf : ∀ {a} {A : List (Term × Term)}, TDA Nd L N (n + 1) a → (∀ m, 3 ≤ m → Unf (D m) a A) →
    TDA Nd L N (n + 1) (.map A))
include pk sp mono fT fN inF sub cg ops lift unf

/-- `g_dyn_unionGT`, one result at every call depth from a bound on. -/
theorem g_dyn_unionGTU {c₁ r₂ : Term} (hc₁ : F M c₁)
    (shc₁ : c₁ = .atom "term" ∨ ∃ C, c₁ = .map C ∧ mapLookup C (.atom "dynamic") = none) (hr₂ : F M r₂) :
    ∃ c, (∀ m, Kl + 3 ≤ m →
        Elixir.Module.Types.Descr.«opt_union/2» (D m) (.map [(.atom "dynamic", c₁)]) r₂ = .ok c) ∧ GGT Nd Ty c ∧
      F (M + 1) (lower c) ∧ F (M + 1) (upper c) ∧ (∀ y, TDen Nd Ty (lower c) y ↔ TDen Nd Ty r₂ y) ∧
      ∀ y, TDen Nd Ty (upper c) y ↔ TDen Nd Ty c₁ y ∨ TDen Nd Ty r₂ y := by
  have ga : GGT Nd Ty (.map [(.atom "dynamic", c₁)]) := by
    refine Or.inr ⟨_, c₁, rfl, by simp [mapLookup], ?_, sub hc₁, fun w h => ?_,
      shc₁.imp id fun ⟨C, e, _⟩ => ⟨C, e⟩⟩
    · rw [show rmDyn [(Term.atom "dynamic", c₁)] = [] by simp [rmDyn]]; exact sp.gc.ops.none
    · rw [show rmDyn [(Term.atom "dynamic", c₁)] = [] by simp [rmDyn]] at h; exact absurd h (gdw_none sp.gc w)
  have loA : lower (.map [(.atom "dynamic", c₁)]) = .map [] := by simp [lower, rmDyn]
  have upA : upper (.map [(.atom "dynamic", c₁)]) = c₁ := by simp [upper, mapLookup]
  obtain ⟨b₂, gb, lb, ub, elb, eub, eq⟩ : ∃ b₂, GGT Nd Ty b₂ ∧ (∀ y, TDen Nd Ty (lower b₂) y ↔ TDen Nd Ty r₂ y) ∧
      (∀ y, TDen Nd Ty (upper b₂) y ↔ TDen Nd Ty r₂ y) ∧ F M (lower b₂) ∧ F M (upper b₂) ∧ ∀ m, 3 ≤ m →
      Elixir.Module.Types.Descr.«opt_union/2» (D m) (.map [(.atom "dynamic", c₁)]) r₂ =
        Elixir.Module.Types.Descr.«opt_union/2» (D m) (.map [(.atom "dynamic", c₁)]) b₂ := by
    obtain ⟨c, hc, sc, shc, cases⟩ := g_dyn_canonGT pk sp mono inF sub lift unf hr₂
    rcases cases with rfl | ⟨x, y, z, A, rfl, rfl, sA, uA⟩
    · rcases shc with rfl | ⟨C, rfl, sC⟩
      · exact ⟨_, ggT_term sp, fun _ => Iff.rfl, fun _ => Iff.rfl, hc, hc, fun _ _ => rfl⟩
      · exact ⟨_, Or.inl ⟨sub hc, Or.inr ⟨C, rfl, sC⟩⟩, by rw [lower_static sC]; exact fun _ => Iff.rfl,
          by rw [upper_static sC]; exact fun _ => Iff.rfl, by rw [lower_static sC]; exact hc,
          by rw [upper_static sC]; exact hc, fun _ _ => rfl⟩
    · have eA : lower (.map (alignT A)) = .map A ∧ upper (.map (alignT A)) = .map A := by
        refine ⟨by simp only [lower, rmDyn_alignT, rmDyn_static sA], ?_⟩
        rw [upper_dyn (align_dyn A), upper_static sA]
      refine ⟨.map (alignT A), Or.inr ⟨_, .map A, rfl, by rw [align_dyn A, upper_static sA], ?_, sub hc,
        fun w h => ?_, Or.inr ⟨A, rfl⟩⟩, by rw [eA.1]; exact sc, by rw [eA.2]; exact sc,
        by rw [eA.1]; exact hc, by rw [eA.2]; exact hc, fun m hm => ?_⟩
      · rw [rmDyn_alignT, rmDyn_static sA]; exact sub hc
      · rwa [rmDyn_alignT, rmDyn_static sA] at h
      · simp only [Elixir.Module.Types.Descr.«opt_union/2»]
        exact opt_union_dyn_node (D m) (c := c₁) (by simp [mapLookup]) sA ⟨_, _, _, rfl⟩ (uA m hm) _
  obtain ⟨c, rc, gc, ⟨lc, uc⟩, lo, up⟩ := ggR_opt_unionU sp mono sub (ops M (by omega)) (cg (M + 1)) (fT (M + 1))
    ga gb (by rw [loA]; exact fN M) (by rw [upA]; exact hc₁) elb eub
  refine ⟨c, fun m hm => by rw [eq m (by omega)]; simpa [Elixir.Module.Types.Descr.«opt_union/2»] using rc m (by omega),
    gc, lc, uc, fun y => ?_, fun y => ?_⟩
  · rw [lo y, loA, lb y]
    exact ⟨fun h => h.resolve_left (gdw_none sp.gc y), Or.inr⟩
  · rw [up y, upA, ub y]

end

end Elixir.STTDescrProofsTest.Nest
