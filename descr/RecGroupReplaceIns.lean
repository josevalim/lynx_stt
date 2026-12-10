module

public import Erlang.program
public import RecGroupReplaceU

@[expose] public section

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
    obtain ⟨gR, -, uR, sem⟩ := fv (Jv + n + jR + 1) (by omega) pl₂.pk sp mono fT fN inF sub cg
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
    obtain ⟨gR₁, -, uR₁, sem₁⟩ := fd (Jd + Js + n + jR + 1) (by omega) pl₂.pk sp mono fT fN inF sub cg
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
    · obtain ⟨gR₂', lR₂', uR₂', sem₂⟩ := fs (Jd + Js + n + jR + 1) (by omega) pl₂.pk sp mono fT fN inF sub cg
        (fun j hj => ops j (by omega)) lift (fun h u => unf h u) m (by omega) R₂' r₂
      have e0 : rmDyn [(Term.atom "dynamic", upper (.map R₁))] = [] := by simp [rmDyn]
      have ga : GGT Nd Ty (.map [(.atom "dynamic", upper (.map R₁))]) := by
        refine Or.inr ⟨_, upper (.map R₁), rfl, lw, ?_, sub uR₁, fun w h => ?_, shU₁⟩
        · rw [e0]; exact sp.gc.ops.none
        · rw [e0] at h; exact absurd h (gdw_none sp.gc w)
      obtain ⟨c, rc, gc, ⟨-, uc⟩, -, up⟩ := ggR_opt_union sp mono sub (ops 1 (by omega)) (cg 2) (fT 2) ga gR₂'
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
      (inF tC₂) (Or.inr ⟨C₂, rfl, sC₂⟩) (inF tSR) (m := m) (by omega)
    have eR := Except.ok.inj (rR'.symm.trans ru)
    subst eR
    have tR₂J : TDA Nd L N (Jn + n + jR + 1 + 1) (.map R₂) := tda_mono (by omega) tR₂
    refine ⟨_, lower_bound_run (Or.inr ⟨R, rfl⟩), gT_eq_true sp (sub lR') (sub (inF tR₂J)) (by omega) fun w => ?_⟩
    rw [slR', ← lift tSR, ← lift tR₂J, semSR onlyS, ← gden_up pkL (show jR ≤ Jn + n + jR + 1 + 1 by omega) tR₂,
      sR₂]
    rfl

end Elixir.STTDescrProofsTest.Nest
