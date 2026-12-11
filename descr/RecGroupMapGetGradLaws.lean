module

public import Erlang.program
public import RecGroupKeyGrad
public import RecGroupGradTuple
public import RecGroupMapGetLaws

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_get/2` on the gradual map types of a group, at the split of a gradual key type.

`map_get_static/2` on the top type or a static map type of the group gives the values its maps hold at the keys of a
static split, in the top level of the fold (`g_get_staticKG`). On a gradual map type, the dynamic part's values become
a type with only a dynamic part, united by `opt_union/2` with the static part's values one level up of the fold, as
for `tuple_fetch/2` (`g_get_gradKG`). The laws `map_get_precise` and `map_get_upper_key` follow for every recursive
group (`g_get_preciseKG`, `g_get_upper_keyKG`). -/

/-- The map field `map_get_static/2` reads from the top type or a static map type: the top literal, or its map
field. -/
def MFieldOfKG (Y b : Term) : Prop :=
  (Y = .atom "term" ∧ b = .tuple #[.integer 61102469, .atom "open", .nil]) ∨
    ∃ B, Y = .map B ∧ mapLookup B (.atom "map") = some b

/-- The maps of values of the top type or a static map type of a group, over a class. -/
def MapsKG (Nd L : List Term) (N n : Nat) (Ty : Term → Prop) (Y : Term) (w : MW GW) : Prop :=
  ∃ b, MFieldOfKG Y b ∧ denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true

/-- The values those maps hold at selected keys. -/
def ValsKG (Nd L : List Term) (N n : Nat) (Ty : Term → Prop) (Y : Term) (KP : MKey → Prop) (x : GW) : Prop :=
  ∃ w, MapsKG Nd L N n Ty Y w ∧ ∃ κ, KP κ ∧ w κ = some x

theorem mfieldOf_uniqKG {Y b b' : Term} (h : MFieldOfKG Y b) (h' : MFieldOfKG Y b') : b = b' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨B, rfl, hb⟩ <;> rcases h' with ⟨e, rfl⟩ | ⟨B', e, hb'⟩
  · rfl
  · cases e
  · cases e
  · cases e; exact Option.some.inj (hb.symm.trans hb')

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (fN : ∀ i, F i (.map []))
  (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [])
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
include pl sp sp' up tr mapC mono fN inF sub ops lift

/-- `map_get_static/2` on the top type or a static map type of a group, at a static split: `:badmap` when its map
field holds no map, otherwise the values its maps hold at the selected keys, in the top level of the fold once the
levels cover the cost of the split. -/
theorem g_get_staticKG {Y : Term} (hY : TDA Nd L N (n + 1) Y)
    (sY : Y = .atom "term" ∨ ∃ B, Y = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {rs : List Term} {neg : Term} {ds : List Term} (hs : SplitOk rs neg ds)
    (hM : ∀ b R, MFieldOfKG Y b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      getCost rs ds R b ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + 8 ≤ m) :
    ∃ res, Elixir.Module.Types.Descr.«map_get_static/2» (D m) Y (splitT rs neg ds) = .ok res ∧
      ((res = .atom "badmap" ∧ (∃ b, MFieldOfKG Y b) ∧ ∀ w, ¬MapsKG Nd L N n Ty Y w) ∨
        ∃ T, res = .tuple #[.atom "ok", T] ∧ F M T ∧ ((∃ b, MFieldOfKG Y b) → ∃ w, MapsKG Nd L N n Ty Y w) ∧
          ∀ x, TDen Nd Ty T x ↔ ValsKG Nd L N n Ty Y (SplitKey rs neg ds) x) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 8 := ⟨m - 8, by omega⟩
  obtain ⟨ob, -, ops', emp, resp⟩ := fetch_base pl sp sp' up tr mapC inF sub ops lift
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have inB : ∀ {a}, TDA Nd L N n a → F 0 a := fun h => inF (tda_mono (Nat.le_succ n) h)
  have hKB : Kp + 3 ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 := by omega
  have opsB := ob.mopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have dopsB := ob.mdopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have mz : MapEx (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + 4) := fun fx =>
    let ⟨b, r, e⟩ := mapEx_up sp' up tr subB ob.none hKB opsB dopsB mapC fx
    ⟨b, fun m hm => r m (by omega), e⟩
  have cI : ∀ {a b c : Term} {m : Nat}, TDA Nd L N n a → TDA Nd L N n b → K₀ ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c → TDA Nd L N n c := fun ha hb hm run => by
    obtain ⟨c', hc', run'⟩ := pl.gc.inter ha hb
    rw [run' _ hm] at run; cases run; exact hc'
  have cD : ∀ {a b c : Term} {m : Nat}, TDA Nd L N n a → TDA Nd L N n b → K₀ ≤ m →
      Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c → TDA Nd L N n c := fun ha hb hm run => by
    obtain ⟨c', hc', run'⟩ := pl.gc.diff ha hb
    rw [run' _ hm] at run; cases run; exact hc'
  have esem : ElemSemS (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K) GW (TDen Nd Ty) (· = []) :=
    (((pl.pk.ex.1.restrict fun h => tda_mono (Nat.le_succ n) h).congrDen
      fun he v => lift_down lift he v) (tda_term n) cI cD).mono (by omega)
  have jsem : ElemDisjSem (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K) GW (TDen Nd Ty) (· = []) :=
    ElemDisjSem.mono (ElemDisjSem.congrDen (ElemDisjSem.restrict pl.pk.ex.2.1 fun h => tda_mono (Nat.le_succ n) h)
      fun he v => lift_down lift he v) (by omega)
  have jops : ElemDisj (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K) := pl.gc.jops.mono (by omega)
  -- A map type with a map field.
  have main : ∀ (X : List (Term × Term)) (b : Term), mapLookup X (.atom "map") = some b → MField (TDA Nd L N n) b →
      (∀ R, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
        getCost rs ds R b ≤ M) →
      ∃ res, Elixir.Module.Types.Descr.«map_get_static/2» (D (k + 8)) (.map X) (splitT rs neg ds) = .ok res ∧
        ((res = .atom "badmap" ∧ ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.false) ∨
          ∃ T, res = .tuple #[.atom "ok", T] ∧ F M T ∧ (∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true) ∧
            ∀ x, TDen Nd Ty T x ↔
            ∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧ ∃ κ, SplitKey rs neg ds κ ∧ w κ = some x) := by
    intro X b hb fb hMb
    obtain ⟨R, rR, hR', swR⟩ := neg_keys_split (den := TDen Nd Ty) ob fb hs
    obtain ⟨res, run, ⟨rfl, emptyB⟩ | ⟨T, rfl, hT, ne, sT⟩⟩ := mstatic_getL ob mz mono inB
      (fun i hi => (ops' i hi).toU) resp esem jops jsem (n := k + 4) (by omega) hb fb hs rR hR' swR (hMb R rR)
    · exact ⟨_, run, Or.inl ⟨rfl, emptyB⟩⟩
    · exact ⟨_, run, Or.inr ⟨T, rfl, hT, ne, sT⟩⟩
  -- Its results, as results on the type.
  have conv : ∀ (Y : Term) (X : List (Term × Term)) (b : Term), MFieldOfKG Y b →
      (∃ res, Elixir.Module.Types.Descr.«map_get_static/2» (D (k + 8)) (.map X) (splitT rs neg ds) = .ok res ∧
        ((res = .atom "badmap" ∧ ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.false) ∨
          ∃ T, res = .tuple #[.atom "ok", T] ∧ F M T ∧ (∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true) ∧
            ∀ x, TDen Nd Ty T x ↔
            ∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧ ∃ κ, SplitKey rs neg ds κ ∧ w κ = some x)) →
      Elixir.Module.Types.Descr.«map_get_static/2» (D (k + 8)) Y (splitT rs neg ds) =
        Elixir.Module.Types.Descr.«map_get_static/2» (D (k + 8)) (.map X) (splitT rs neg ds) →
      ∃ res, Elixir.Module.Types.Descr.«map_get_static/2» (D (k + 8)) Y (splitT rs neg ds) = .ok res ∧
        ((res = .atom "badmap" ∧ (∃ b, MFieldOfKG Y b) ∧ ∀ w, ¬MapsKG Nd L N n Ty Y w) ∨
          ∃ T, res = .tuple #[.atom "ok", T] ∧ F M T ∧ ((∃ b, MFieldOfKG Y b) → ∃ w, MapsKG Nd L N n Ty Y w) ∧
            ∀ x, TDen Nd Ty T x ↔ ValsKG Nd L N n Ty Y (SplitKey rs neg ds) x) := by
    intro Y X b hYb ⟨res, run, h⟩ e
    refine ⟨res, e.trans run, ?_⟩
    rcases h with ⟨rfl, emptyB⟩ | ⟨T, rfl, hT, ⟨w₀, h₀⟩, sT⟩
    · refine Or.inl ⟨rfl, ⟨b, hYb⟩, fun w ⟨b', hb', hw⟩ => ?_⟩
      rw [mfieldOf_uniqKG hb' hYb, emptyB w] at hw
      cases hw
    · refine Or.inr ⟨T, rfl, hT, fun _ => ⟨w₀, b, hYb, h₀⟩, fun x => (sT x).trans ⟨fun ⟨w, hw, κ, hκ, e⟩ => ⟨w, ⟨b, hYb, hw⟩, κ, hκ, e⟩,
        fun ⟨w, ⟨b', hb', hw⟩, κ, hκ, e⟩ => ⟨w, by rw [mfieldOf_uniqKG hb' hYb] at hw; exact hw, κ, hκ, e⟩⟩⟩
  rcases sY with rfl | ⟨B, rfl, sB⟩
  · have hYb : MFieldOfKG (.atom "term") (.tuple #[.integer 61102469, .atom "open", .nil]) := Or.inl ⟨rfl, rfl⟩
    refine conv _ [(.atom "map", .tuple #[.integer 61102469, .atom "open", .nil])] _ hYb (main _ _ (by simp [mapLookup]) (Or.inl ⟨_, rfl⟩) fun R rR => hM _ R hYb rR) ?_
    rw [Elixir.Module.Types.Descr.«map_get_static/2».eq_def]
    simp only [getMapKeys]
  · cases hb : mapLookup B (.atom "map") with
    | none =>
      refine ⟨.tuple #[.atom "ok", .map []], ?_, Or.inr ⟨_, rfl, fN M, fun ⟨b, hYb⟩ => ?_, fun x => ⟨fun h => absurd h (gdw_none sp.gc x),
        fun ⟨w, ⟨b, hYb, _⟩, _⟩ => ?_⟩⟩⟩
      · unfold Elixir.Module.Types.Descr.«map_get_static/2»
        simp [getMapKeys_single, hb]
      · rcases hYb with ⟨e, -⟩ | ⟨B', e, hb'⟩
        · cases e
        · cases e; rw [hb] at hb'; cases hb'
      · rcases hYb with ⟨e, -⟩ | ⟨B', e, hb'⟩
        · cases e
        · cases e; rw [hb] at hb'; cases hb'
    | some b =>
      have sB' : DescrT Nd L N n B := tda_succ_fields pl.pk.gc.shape hY
      have fb : MField (TDA Nd L N n) b := fieldC_map (sB'.fields "map" b hb)
      have hYb : MFieldOfKG (.map B) b := Or.inr ⟨B, rfl, hb⟩
      exact conv _ _ _ hYb (main B b hb fb fun R rR => hM _ R hYb rR) rfl

end

/-- Gradual map types of a group whose lower bound holds only maps, and whose upper bound some map. -/
def OkKG (Nd L : List Term) (N n : Nat) (Ty : Term → Prop) (X : List (Term × Term)) : Prop :=
  (∀ w, GDen Nd L N (n + 1) (.map (rmDyn X)) w → gvNameKG w.1 = "map") ∧
    ∃ w, MapsKG Nd L N n Ty (upper (.map X)) w

/-- A type `map_get/2` gives on a gradual map type: its bounds hold the values of the static maps, and those of the
dynamic maps in the upper bound; a static type of the class for static maps, a gradual one otherwise. -/
def GetResKG (Nd L : List Term) (N n : Nat) (Ty : Term → Prop) (m : Nat) (X : List (Term × Term))
    (KP : MKey → Prop) (T : Term) : Prop :=
  ∃ lt ut, Elixir.Module.Types.Descr.«lower_bound/1» (D m) T = .ok lt ∧
    Elixir.Module.Types.Descr.«upper_bound/1» (D m) T = .ok ut ∧ Ty lt ∧ Ty ut ∧
    (∀ y, TDen Nd Ty lt y ↔ ValsKG Nd L N n Ty (.map (rmDyn X)) KP y) ∧
    (∀ y, TDen Nd Ty ut y ↔ ValsKG Nd L N n Ty (.map (rmDyn X)) KP y ∨ ValsKG Nd L N n Ty (upper (.map X)) KP y) ∧
    ((mapLookup X (.atom "dynamic") = none ∧ Ty T ∧ ∀ y, TDen Nd Ty T y ↔ ValsKG Nd L N n Ty (.map X) KP y) ∨
      (mapLookup X (.atom "dynamic") ≠ none ∧ GGT Nd Ty T ∧ lt = lower T ∧ ut = upper T))

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (cg : ∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A))
  (ops : ∀ i, i < M + 1 → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [])
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  (unf : ∀ {a} {A : List (Term × Term)}, TDA Nd L N (n + 1) a → (∀ m, 3 ≤ m → Unf (D m) a A) →
    TDA Nd L N (n + 1) (.map A))
include pl sp sp' up tr mapC mono fT fN inF sub cg ops lift unf

/-- `map_get/2` on a gradual map type of a group, at a key type whose split `map_get_static/2` reads as a static
split: `:badmap` unless its lower bound holds only maps and its upper bound some map, `:error` when those hold no value
at the selected keys, and otherwise a type whose bounds hold the values of the static maps, and those of the dynamic
maps in the upper bound. -/
theorem g_get_gradKG {X : List (Term × Term)} (gX : GG Nd L N (n + 1) (.map X))
    {rs : List Term} {neg : Term} {ds : List Term} (hs : SplitOk rs neg ds)
    (hM : ∀ Y, (Y = .map (rmDyn X) ∨ mapLookup X (.atom "dynamic") = some Y) → ∀ b R, MFieldOfKG Y b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      getCost rs ds R b ≤ M)
    {key s : Term} {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + 8 ≤ m)
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok s)
    (hflat : ∀ Y, (Y = .atom "term" ∨ ∃ Z, Y = .map Z) →
      Elixir.Module.Types.Descr.«map_get_static/2» (D m) Y s =
        Elixir.Module.Types.Descr.«map_get_static/2» (D m) Y (splitT rs neg ds)) :
    ∃ r, Elixir.Module.Types.Descr.«map_get/2» (D m) (.map X) key = .ok r ∧
      (r = .atom "badmap" ∨ r = .atom "error" ∨ ∃ T, r = .tuple #[.atom "ok", T]) ∧
      (r = .atom "badmap" ↔ ¬OkKG Nd L N n Ty X) ∧
      (r = .atom "error" ↔ OkKG Nd L N n Ty X ∧ ∀ x, ¬ValsKG Nd L N n Ty (upper (.map X)) (SplitKey rs neg ds) x) ∧
      ∀ T, r = .tuple #[.atom "ok", T] → GetResKG Nd L N n Ty m X (SplitKey rs neg ds) T := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 8 := ⟨m - 8, by omega⟩
  have pk := pl.pk
  have opsM : ∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [] := fun i hi => ops i (by omega)
  obtain ⟨-, -, -, emp, -⟩ := fetch_base pl sp sp' up tr mapC inF sub opsM lift
  obtain ⟨tS, tD⟩ := gg_parts pl gX
  have tyA : ∀ {x}, TDA Nd L N (n + 1) x → Ty x := fun h => sub (inF h)
  have sS : DescrT Nd L N n (rmDyn X) := tda_succ_fields pk.gc.shape tS
  have tR : TDA Nd L N (n + 1) (.map (rmM (rmDyn X))) := tda_map (descrC_rmM sS) (hashD_rmM (tda_hashD tS))
  have mo : Elixir.Module.Types.Descr.«map_only?/1» (D (k + 8)) (.map (rmDyn X)) =
      .ok (boolAtom (bp (∀ w, ¬TDen Nd Tp (.map (rmM (rmDyn X))) w))) := by
    simp only [Elixir.Module.Types.Descr.«map_only?/1», Erlang.maps.«remove/2», Lynx.Except.ok_bind,
      equalExact_eq_decide]
    exact g_empty1T sp' (up (tyA tR)) (by omega)
  have onlyIff : (∀ w, ¬TDen Nd Tp (.map (rmM (rmDyn X))) w) ↔
      ∀ w, GDen Nd L N (n + 1) (.map (rmDyn X)) w → gvNameKG w.1 = "map" := by
    have sR : ∀ w, TDen Nd Tp (.map (rmM (rmDyn X))) w ↔
        GDen Nd L N (n + 1) (.map (rmDyn X)) w ∧ gvNameKG w.1 ≠ "map" := fun w => by
      rw [lift tS, tr (tyA tS), ← gptW_nameKG (E := Tp) (Nd := Nd) (exp := nodeExp)]
      rw [TDen, TDen, gdw_map_iff sp'.gc, gdw_map_iff sp'.gc, lookup_rmM]
      by_cases h : (gptW Tp Nd nodeExp w).1.1 = "map"
      · simp [h, dn_none]
      · simp [h]
    constructor
    · intro h w hw
      exact Classical.byContradiction fun ne => h w ((sR w).mpr ⟨hw, ne⟩)
    · intro h w hw
      exact ((sR w).mp hw).2 (h w ((sR w).mp hw).1)
  have bad : ∀ r, Lynx.Dispatcher.pure (D (k + 8))
      (.function false "Elixir.Module.Types.Descr" "-map_get/2-fun-0-" 1 #[]) #[r] =
        Elixir.Module.Types.Descr.«-map_get/2-fun-0-/1» r := fun r => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_get/2-fun-0-/1».pure]
  have bad1 : ∀ r, Lynx.Dispatcher.pure (D (k + 8))
      (.function false "Elixir.Module.Types.Descr" "-map_get/2-fun-1-" 1 #[]) #[r] =
        Elixir.Module.Types.Descr.«-map_get/2-fun-1-/1» r := fun r => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_get/2-fun-1-/1».pure]
  -- The static part, read at the static split.
  obtain ⟨gS, rgS, hgS⟩ := g_get_staticKG pl sp sp' up tr mapC mono fN inF sub opsM lift tS
    (Or.inr ⟨_, rfl, rmDyn_staticGO X⟩) hs (hM _ (Or.inl rfl)) (m := k + 8) hm
  have rgS' := (hflat _ (Or.inr ⟨_, rfl⟩)).trans rgS
  rw [Elixir.Module.Types.Descr.«map_get/2».eq_def]
  simp only [hk, Lynx.Except.ok_bind, Erlang.maps.«take/2», equalExact_eq_decide]
  cases hD : mapLookup X (.atom "dynamic") with
  | none =>
    have eX : rmDyn X = X := rmDyn_static hD
    have uX : upper (.map X) = .map X := upper_static hD
    rw [eX] at rgS' hgS onlyIff mo
    simp only [OkKG, GetResKG, uX, eX, hD]
    cases hb : mapLookup X (.atom "map") with
    | none =>
      have noM : ∀ w, ¬MapsKG Nd L N n Ty (.map X) w := fun w ⟨b, hYb, _⟩ => by
        rcases hYb with ⟨e, -⟩ | ⟨B, e, hb'⟩
        · cases e
        · cases e; rw [hb] at hb'; cases hb'
      refine ⟨.atom "badmap", ?_, Or.inl rfl, ⟨fun _ ⟨_, w, hw⟩ => noM w hw, fun _ => rfl⟩,
        ⟨fun h => by simp at h, fun ⟨⟨_, w, hw⟩, _⟩ => absurd hw (noM w)⟩, fun _ h => by cases h⟩
      simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Lynx.Except.andAlso,
        bad, Elixir.Module.Types.Descr.«-map_get/2-fun-0-/1»]
    | some b =>
      have key : Elixir.Module.Types.Descr.«descr_key?/2» (.map X) (.atom "map") = .ok (.atom "true") := by
        simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Term.true]
      by_cases restE : ∀ w, ¬TDen Nd Tp (.map (rmM X)) w
      rotate_left
      · rw [bp_false.mpr restE] at mo
        refine ⟨.atom "badmap", ?_, Or.inl rfl, ⟨fun _ ⟨h, _⟩ => restE (onlyIff.mpr h), fun _ => rfl⟩,
          ⟨fun h => by simp at h, fun ⟨⟨h, _⟩, _⟩ => absurd (onlyIff.mpr h) restE⟩, fun _ h => by cases h⟩
        simp [key, mo, Lynx.Except.andAlso, bad, Elixir.Module.Types.Descr.«-map_get/2-fun-0-/1», boolAtom]
      rw [bp_true.mpr restE] at mo
      have onlyS := onlyIff.mp restE
      rcases hgS with ⟨rfl, -, noM⟩ | ⟨T, rfl, hT, neT, sT⟩
      · refine ⟨.atom "badmap", ?_, Or.inl rfl, ⟨fun _ ⟨_, w, hw⟩ => noM w hw, fun _ => rfl⟩,
          ⟨fun h => by simp at h, fun ⟨⟨_, w, hw⟩, _⟩ => absurd hw (noM w)⟩, fun _ h => by cases h⟩
        simp [key, mo, rgS', Lynx.Except.andAlso, bad, Elixir.Module.Types.Descr.«-map_get/2-fun-0-/1», boolAtom]
      have exM := neT ⟨b, Or.inr ⟨X, rfl, hb⟩⟩
      obtain ⟨eb, reb, seb⟩ := emp hT
      cases eb
      · obtain ⟨c, tc, sc, -, ub, lb⟩ := g_static_bounds pk sp lift unf tyA (sub hT) (k + 5)
        refine ⟨.tuple #[.atom "ok", T], ?_, Or.inr (Or.inr ⟨_, rfl⟩), ⟨fun h => by simp at h, fun h => absurd ⟨onlyS, exM⟩ h⟩,
          ⟨fun h => by simp at h, fun ⟨_, h⟩ => ?_⟩, fun T' e => ?_⟩
        · simp [key, mo, rgS', Lynx.Except.andAlso, reb (k + 8) (by omega), Lynx.Term.isMember, boolAtom]
        · exact absurd (seb.mpr fun x hx => h x ((sT x).mp hx)) (by simp)
        · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true, true_and] at e
          subst e
          exact ⟨c, c, lb, ub, tc, tc, fun y => (sc y).trans (sT y), fun y => ((sc y).trans (sT y)).trans
            or_self_iff.symm, Or.inl ⟨trivial, sub hT, sT⟩⟩
      · have noV : ∀ x, ¬ValsKG Nd L N n Ty (.map X) (SplitKey rs neg ds) x := fun x hx =>
          seb.mp rfl x ((sT x).mpr hx)
        refine ⟨.atom "error", ?_, Or.inr (Or.inl rfl), ⟨fun h => by simp at h, fun h => absurd ⟨onlyS, exM⟩ h⟩,
          ⟨fun _ => ⟨⟨onlyS, exM⟩, noV⟩, fun _ => rfl⟩, fun _ h => by cases h⟩
        simp [key, mo, rgS', Lynx.Except.andAlso, reb (k + 8) (by omega), Lynx.Term.isMember, boolAtom]
  | some Dy =>
    obtain ⟨tDy, shD⟩ := tD Dy hD
    have eU : upper (.map X) = Dy := upper_dyn hD
    simp only [OkKG, GetResKG, eU, hD]
    have eS : (X.filter fun entry => !decide (compareExact ((Term.atom "dynamic").fuel entry.fst) (Term.atom "dynamic")
      entry.fst = .eq)) = rmDyn X := rfl
    simp only [eS, Lynx.Except.ok_bind]
    -- Whether the dynamic part has a map field.
    obtain ⟨kd, rkd, hkd⟩ : ∃ kd : Bool, Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "map") =
        .ok (boolAtom kd) ∧ (kd = Bool.true ↔ ∃ b, MFieldOfKG Dy b) := by
      rcases shD with rfl | ⟨B, rfl⟩
      · exact ⟨Bool.true, rfl, ⟨fun _ => ⟨_, Or.inl ⟨rfl, rfl⟩⟩, fun _ => rfl⟩⟩
      · refine ⟨(mapLookup B (.atom "map")).isSome, ?_, ?_⟩
        · cases h : (mapLookup B (.atom "map")).isSome <;>
            simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, boolAtom, h]
        · constructor
          · intro h
            obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
            exact ⟨b, Or.inr ⟨B, rfl, hb⟩⟩
          · rintro ⟨b, ⟨e, -⟩ | ⟨B', e, hb⟩⟩
            · cases e
            · cases e; rw [hb]; rfl
    have noMk : kd = Bool.false → ∀ w, ¬MapsKG Nd L N n Ty Dy w := fun e w ⟨b, hYb, _⟩ => by
      have := hkd.mpr ⟨b, hYb⟩; rw [e] at this; cases this
    cases kd
    · refine ⟨.atom "badmap", ?_, Or.inl rfl, ⟨fun _ ⟨_, w, hw⟩ => noMk rfl w hw, fun _ => rfl⟩,
        ⟨fun h => by simp at h, fun ⟨⟨_, w, hw⟩, _⟩ => absurd hw (noMk rfl w)⟩, fun _ h => by cases h⟩
      simp [rkd, Lynx.Except.andAlso, boolAtom, bad1, Elixir.Module.Types.Descr.«-map_get/2-fun-1-/1»]
    by_cases restE : ∀ w, ¬TDen Nd Tp (.map (rmM (rmDyn X))) w
    rotate_left
    · rw [bp_false.mpr restE] at mo
      refine ⟨.atom "badmap", ?_, Or.inl rfl, ⟨fun _ ⟨h, _⟩ => restE (onlyIff.mpr h), fun _ => rfl⟩,
        ⟨fun h => by simp at h, fun ⟨⟨h, _⟩, _⟩ => absurd (onlyIff.mpr h) restE⟩, fun _ h => by cases h⟩
      simp [rkd, mo, Lynx.Except.andAlso, boolAtom, bad1, Elixir.Module.Types.Descr.«-map_get/2-fun-1-/1»]
    rw [bp_true.mpr restE] at mo
    have onlyS := onlyIff.mp restE
    -- The dynamic part, read at the static split.
    obtain ⟨gD, rgD, hgD⟩ := g_get_staticKG pl sp sp' up tr mapC mono fN inF sub opsM lift tDy
      (shD.imp id fun ⟨B, e⟩ => ⟨B, e, by subst e; exact (g_descr pk tDy).static⟩) hs (hM _ (Or.inr hD))
      (m := k + 8) hm
    have rgD' := (hflat _ (shD.imp id fun ⟨B, e⟩ => ⟨B, e⟩)).trans rgD
    rcases hgD with ⟨rfl, -, noD⟩ | ⟨Td, rfl, hTd, neD, sTd⟩
    · refine ⟨.atom "badmap", ?_, Or.inl rfl, ⟨fun _ ⟨_, w, hw⟩ => noD w hw, fun _ => rfl⟩,
        ⟨fun h => by simp at h, fun ⟨⟨_, w, hw⟩, _⟩ => absurd hw (noD w)⟩, fun _ h => by cases h⟩
      simp [rkd, mo, rgD', Lynx.Except.andAlso, boolAtom, bad1, Elixir.Module.Types.Descr.«-map_get/2-fun-1-/1»]
    have exD := neD (hkd.mp rfl)
    -- The static part's values, or none.
    obtain ⟨st, rst, hst, sst⟩ : ∃ st, (gS = .atom "badmap" ∧ st = .map [] ∨ gS = .tuple #[.atom "ok", st]) ∧
        F M st ∧ ∀ y, TDen Nd Ty st y ↔ ValsKG Nd L N n Ty (.map (rmDyn X)) (SplitKey rs neg ds) y := by
      rcases hgS with ⟨rfl, -, noS⟩ | ⟨Ts, rfl, hTs, -, sTs⟩
      · exact ⟨.map [], Or.inl ⟨rfl, rfl⟩, fN M, fun y => ⟨fun h => absurd h (gdw_none sp.gc y),
          fun ⟨w, hw, _⟩ => absurd hw (noS w)⟩⟩
      · exact ⟨Ts, Or.inr rfl, hTs, sTs⟩
    obtain ⟨eb, reb, seb⟩ := emp hTd
    have reb' := reb (k + 8) (by omega)
    cases eb
    rotate_left
    · have noV : ∀ x, ¬ValsKG Nd L N n Ty Dy (SplitKey rs neg ds) x := fun x hx => seb.mp rfl x ((sTd x).mpr hx)
      refine ⟨.atom "error", ?_, Or.inr (Or.inl rfl), ⟨fun h => by simp at h, fun h => absurd ⟨onlyS, exD⟩ h⟩,
        ⟨fun _ => ⟨⟨onlyS, exD⟩, noV⟩, fun _ => rfl⟩, fun _ h => by cases h⟩
      rcases rst with ⟨rfl, rfl⟩ | rfl <;>
        simp [rkd, mo, rgD', rgS', Lynx.Except.andAlso, boolAtom, reb', Lynx.Term.isMember]
    have neV : ∃ x, ValsKG Nd L N n Ty Dy (SplitKey rs neg ds) x := Classical.byContradiction fun h =>
      absurd (seb.mpr fun x hx => h ⟨x, (sTd x).mp hx⟩) (by simp)
    obtain ⟨c₁, hc₁, sc₁, shc₁, cases₁⟩ := g_dyn_canonGT pk sp mono inF sub lift unf hTd
    obtain ⟨R, rR, gR, lR, uR, sl, su⟩ := g_dyn_unionGT pk sp mono fT fN inF sub cg ops lift unf hc₁ shc₁ hst

    have rR := rR (k + 8) (by omega)
    refine ⟨.tuple #[.atom "ok", R], ?_, Or.inr (Or.inr ⟨_, rfl⟩), ⟨fun h => by simp at h, fun h => absurd ⟨onlyS, exD⟩ h⟩,
      ⟨fun h => by simp at h, fun ⟨_, h⟩ => absurd neV fun ⟨x, hx⟩ => h x hx⟩, fun T e => ?_⟩
    · rcases cases₁ with rfl | ⟨x, y, z, A, rfl, rfl, sA, uA⟩
      · rcases shc₁ with rfl | ⟨Z, rfl, sZ⟩
        · rcases rst with ⟨rfl, rfl⟩ | rfl <;>
            simp [rkd, mo, rgD', rgS', Lynx.Except.andAlso, boolAtom, reb', Lynx.Term.isMember, getMapKeys, rR]
        · rcases rst with ⟨rfl, rfl⟩ | rfl <;>
            simp [rkd, mo, rgD', rgS', Lynx.Except.andAlso, boolAtom, reb', Lynx.Term.isMember, getMapKeys_single,
              sZ, rR]
      · have gt : getMapKeys [Term.atom "dynamic"] (.tuple #[x, y, z]) = [] := by simp [getMapKeys]
        have dY : Elixir.Module.Types.Descr.«dynamic/1» (D (k + 8)) (.map A) =
            .ok (.map [(.atom "dynamic", .map A)]) := by
          unfold Elixir.Module.Types.Descr.«dynamic/1»; simp [getMapKeys_single, sA]
        rcases uA (k + 8) (by omega) with ⟨e, -⟩ | e | ⟨-, r', rr, ⟨rfl, ta⟩ | rfl⟩
        · cases e
        · cases e
        · rcases rst with ⟨rfl, rfl⟩ | rfl <;>
            simp [rkd, mo, rgD', rgS', Lynx.Except.andAlso, boolAtom, reb', Lynx.Term.isMember, gt, rr, unfold_term,
              ta, dY, rR]
        · rcases rst with ⟨rfl, rfl⟩ | rfl <;>
            simp [rkd, mo, rgD', rgS', Lynx.Except.andAlso, boolAtom, reb', Lynx.Term.isMember, gt, rr, unfold_map,
              dY, rR]
    · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true, true_and] at e
      subst e
      refine ⟨_, _, lower_bound_run gR.shape, upper_bound_run (GGT.ubGN gR), sub lR, sub uR,
        fun y => (sl y).trans (sst y), fun y => ?_, Or.inr ⟨by simp, gR, rfl, rfl⟩⟩
      rw [su y, sc₁ y, sTd y, sst y]
      exact or_comm

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The gradual laws of `map_get/2` for every recursive group: `map_get_precise` (`g_get_preciseKG`) and
`map_get_upper_key` (`g_get_upper_keyKG`).

The key type's split is fixed before the call depth (`key_splitKG`), so the levels of the fold are bounded by the
costs of both parts of the map types (`get_levelsKG`). Less precise maps hold more maps in their upper bound and fewer
in their lower bound (`maps_monoKG`), and a key type and its upper bound select the same keys. -/

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a)
  (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [])
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
include pl sp sp' up tr mapC mono inF sub ops lift

omit pl mapC mono ops sp up in
/-- Map values belong to a static map type of a group as its map field holds their maps. -/
theorem gden_mpKG {Z : List (Term × Term)} (hZ : TDA Nd L N (n + 1) (.map Z)) (fs : List (MKey × GW)) :
    GDen Nd L N (n + 1) (.map Z) (gwMp fs) ↔
      ∃ b, mapLookup Z (.atom "map") = some b ∧
        dn "map" (some b) (gptW Tp Nd nodeExp (gwMp fs)).1.2 = Bool.true := by
  rw [lift hZ, tr (sub (inF hZ)), TDen, gdw_map_iff sp'.gc]
  have hn : (gptW Tp Nd nodeExp (gwMp fs)).1.1 = "map" := by rw [gptW_mp]
  rw [hn]
  cases mapLookup Z (.atom "map") <;> simp [dn_none]

omit mono in
/-- Types of a group holding more values hold more maps. -/
theorem maps_monoKG {A B : Term} (hA : TDA Nd L N (n + 1) A) (hB : TDA Nd L N (n + 1) B)
    (sA : A = .atom "term" ∨ ∃ Z, A = .map Z) (sB : B = .atom "term" ∨ ∃ Z, B = .map Z)
    (incl : ∀ w, GDen Nd L N (n + 1) A w → GDen Nd L N (n + 1) B w) {w : MW GW}
    (h : MapsKG Nd L N n Ty A w) : MapsKG Nd L N n Ty B w := by
  obtain ⟨ob, -, -, -, -⟩ := fetch_base pl sp sp' up tr mapC inF sub ops lift
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have hKB : Kp + 3 ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 := by omega
  have opsB := ob.mopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have dopsB := ob.mdopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have fbOf : ∀ {Y c}, TDA Nd L N (n + 1) Y → MFieldOfKG Y c → MField (TDA Nd L N n) c := by
    intro Y c hY hc
    rcases hc with ⟨-, rfl⟩ | ⟨Z, rfl, hc⟩
    · exact Or.inl ⟨_, rfl⟩
    · exact fieldC_map ((tda_succ_fields pl.pk.gc.shape hY).fields "map" c hc)
  obtain ⟨b, hAb, hw⟩ := h
  have fb := fbOf hA hAb
  have inA : ∀ fs : List (MKey × GW),
      dn "map" (some b) (gptW Tp Nd nodeExp (gwMp fs)).1.2 = denMF (TDA Nd L N n) (TDen Nd Ty) b w →
      GDen Nd L N (n + 1) A (gwMp fs) := by
    intro fs hfs
    rcases sA with rfl | ⟨Z', rfl⟩
    · exact (tyBase pl.pk.gc).den_term _
    · rcases hAb with ⟨e, -⟩ | ⟨Z'', e, hc⟩
      · cases e
      · cases e
        exact (gden_mpKG sp' tr inF sub lift hA fs).mpr ⟨b, hc, by rw [hfs]; exact hw⟩
  rcases sB with rfl | ⟨Z, rfl⟩
  · exact ⟨_, Or.inl ⟨rfl, rfl⟩, denMF_top _ w⟩
  cases hb' : mapLookup Z (.atom "map") with
  | none =>
    exfalso
    obtain ⟨fs, hfs⟩ := fin_up sp' up tr subB ob.none hKB opsB dopsB w [b] (by simpa using fb)
    obtain ⟨b', hb'', -⟩ := (gden_mpKG sp' tr inF sub lift hB fs).mp (incl _ (inA fs (hfs b (by simp))))
    rw [hb'] at hb''; cases hb''
  | some b' =>
    have fb' := fbOf hB (Or.inr ⟨Z, rfl, hb'⟩)
    obtain ⟨fs, hfs⟩ := fin_up sp' up tr subB ob.none hKB opsB dopsB w [b, b']
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)
    obtain ⟨b'', hb'', hd⟩ := (gden_mpKG sp' tr inF sub lift hB fs).mp (incl _ (inA fs (hfs b (by simp))))
    rw [hb'] at hb''; cases hb''
    exact ⟨b', Or.inr ⟨Z, rfl, hb'⟩, by rw [← hfs b' (by simp)]; exact hd⟩

omit mono in
theorem vals_monoKG {A B : Term} (hA : TDA Nd L N (n + 1) A) (hB : TDA Nd L N (n + 1) B)
    (sA : A = .atom "term" ∨ ∃ Z, A = .map Z) (sB : B = .atom "term" ∨ ∃ Z, B = .map Z)
    (incl : ∀ w, GDen Nd L N (n + 1) A w → GDen Nd L N (n + 1) B w) {KP : MKey → Prop} {x : GW}
    (h : ValsKG Nd L N n Ty A KP x) : ValsKG Nd L N n Ty B KP x :=
  let ⟨w, hw, κ, hκ, e⟩ := h
  ⟨w, maps_monoKG pl sp sp' up tr mapC inF sub ops lift hA hB sA sB incl hw, κ, hκ, e⟩

end

theorem vals_congrKG {Nd L : List Term} {N n : Nat} {Ty : Term → Prop} {Y : Term} {KP KP' : MKey → Prop}
    (h : ∀ κ, KP κ ↔ KP' κ) (x : GW) : ValsKG Nd L N n Ty Y KP x ↔ ValsKG Nd L N n Ty Y KP' x :=
  ⟨fun ⟨w, hw, κ, hκ, e⟩ => ⟨w, hw, κ, (h κ).mp hκ, e⟩, fun ⟨w, hw, κ, hκ, e⟩ => ⟨w, hw, κ, (h κ).mpr hκ, e⟩⟩

/-- The levels `map_get_static/2` climbs on the top type or a map type, for a fixed split, are bounded. -/
theorem get_bound_partKG (Y : Term) (rs ds : List Term) (neg : Term) :
    ∃ M, ∀ b R, MFieldOfKG Y b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      getCost rs ds R b ≤ M := by
  by_cases hY : Y = .atom "term"
  · subst hY
    obtain ⟨M, hM⟩ := get_bound [(.atom "map", .tuple #[.integer 61102469, .atom "open", .nil])] rs ds neg
    refine ⟨M, fun b R hb hR => hM b R ?_ hR⟩
    rcases hb with ⟨-, rfl⟩ | ⟨B, e, -⟩
    · simp [mapLookup]
    · cases e
  · cases Y with
    | map B =>
      obtain ⟨M, hM⟩ := get_bound B rs ds neg
      refine ⟨M, fun b R hb hR => hM b R ?_ hR⟩
      rcases hb with ⟨e, -⟩ | ⟨B', e, hb⟩
      · cases e
      · cases e; exact hb
    | _ =>
      refine ⟨0, fun b R hb => ?_⟩
      rcases hb with ⟨e, -⟩ | ⟨B', e, -⟩
      · exact absurd e hY
      · cases e

/-- The levels `map_get/2` climbs on both parts of a map type, for a fixed split, are bounded. -/
theorem get_levelsKG (a : Term) (rs ds : List Term) (neg : Term) :
    ∃ M, ∀ X, a = .map X → ∀ Y, (Y = .map (rmDyn X) ∨ mapLookup X (.atom "dynamic") = some Y) → ∀ b R,
      MFieldOfKG Y b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      getCost rs ds R b ≤ M := by
  cases a with
  | map X =>
    obtain ⟨M₁, h₁⟩ := get_bound_partKG (.map (rmDyn X)) rs ds neg
    obtain ⟨M₂, h₂⟩ : ∃ M₂, ∀ Y, mapLookup X (.atom "dynamic") = some Y → ∀ b R, MFieldOfKG Y b →
        (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
        getCost rs ds R b ≤ M₂ := by
      cases hD : mapLookup X (.atom "dynamic") with
      | none => exact ⟨0, fun Y e => by cases e⟩
      | some Dy =>
        obtain ⟨M₂, h₂⟩ := get_bound_partKG Dy rs ds neg
        exact ⟨M₂, fun Y e => by cases e; exact h₂⟩
    refine ⟨M₁ + M₂, fun X' e Y hY b R hb hR => ?_⟩
    cases e
    rcases hY with rfl | hY
    · have := h₁ b R hb hR; omega
    · have := h₂ Y hY b R hb hR; omega
  | _ => exact ⟨0, fun X e => by cases e⟩

/-- The atom sets of the parts of a gradual key type of the laws hold atoms. -/
theorem key_asetKG {Nd L : List Term} {N : Nat} {t : Term} (ct : Canonical t) (mt : t ∈ Nd) (n : Nat) {m : Nat}
    {key : Term} (h : «arrows_gradual?/2» (D m) key (.tuple #[.integer n, t]) = .ok (.atom "true"))
    (ck : Canonical key) (hk : HashD N (· ∈ L) key) :
    ∀ Z, (key = .map Z ∨ ∃ X, key = .map X ∧ mapLookup X (.atom "dynamic") = some (.map Z)) →
      ∀ tag S, mapLookup Z (.atom "atom") = some (.tuple #[.atom tag, .map S]) → (tag = "union" ∨ tag = "negation") →
        ASet S := by
  rcases arrows_gradual_parts h with hs | ⟨X, Dy, rfl, hD, hS, hDy, -⟩
  · obtain ⟨-, st⟩ := arrows_static_tda (Nd := Nd) (L := L) (N := N) ct mt n hs ck hk
    rintro Z (rfl | ⟨X, rfl, hD⟩)
    · exact static_atom_set hs
    · exfalso
      rcases st with e | ⟨A, e, sA⟩
      · cases e
      · cases e; rw [sA] at hD; cases hD
  · rintro Z (e | ⟨X', e, hD'⟩) tag S hZ ht
    · cases e
      exact static_atom_set hS tag S (by rw [lookup_rmDyn_name X (by decide)]; exact hZ) ht
    · cases e
      rw [hD] at hD'
      cases hD'
      exact static_atom_set hDy tag S hZ ht

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)

include pl in
/-- The upper bound of a gradual map type of a group: the top type or a static map. -/
theorem gg_upper_shapeKG {X : List (Term × Term)} (gX : GG Nd L N (n + 1) (.map X)) :
    upper (.map X) = .atom "term" ∨ ∃ Z, upper (.map X) = .map Z := by
  cases hD : mapLookup X (.atom "dynamic") with
  | none => exact Or.inr ⟨X, upper_static hD⟩
  | some Dy =>
    rw [upper_dyn hD]
    exact ((gg_parts pl gX).2 Dy hD).2

end

theorem lower_mapKG (X : List (Term × Term)) : lower (.map X) = .map (rmDyn X) := by simp [lower]

/-- On gradual map types of a group, getting at a key type from less precise maps gives a less precise type. -/
theorem g_get_preciseKG {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key map2 : Term} (cm : Canonical map) (ck : Canonical key) (cm₂ : Canonical map2) :
    ∃ B, ∀ m, B ≤ m →
      «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      «arrows_gradual?/2» (D m) key (.tuple #[.integer (d : Int), node]) = .ok (.atom "true") →
      «arrows_gradual?/2» (D m) map2 (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      «precise?/2» (D m) map map2 = .ok (.atom "true") →
      ∀ T, Elixir.Module.Types.Descr.«map_get/2» (D m) map key = .ok (.tuple #[.atom "ok", T]) →
      ∃ T₂, Elixir.Module.Types.Descr.«map_get/2» (D m) map2 key = .ok (.tuple #[.atom "ok", T₂]) ∧
        «precise?/2» (D m) T T₂ = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_fold_setup cn rn [map, key, map2]
  obtain ⟨Kk, plK⟩ := pkL d
  obtain ⟨K₀, pl⟩ := pkL (d + 1)
  have pk := pl.pk
  by_cases ex : ∃ m₀, Kk + K₀ ≤ m₀ ∧
      «arrows_gradual?/2» (D m₀) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") ∧
      «arrows_gradual?/2» (D m₀) key (.tuple #[.integer (d : Int), node]) = .ok (.atom "true") ∧
      «arrows_gradual?/2» (D m₀) map2 (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")
  rotate_left
  · exact ⟨Kk + K₀, fun m hm h hk h₂ => absurd ⟨m, hm, h, hk, h₂⟩ ex⟩
  obtain ⟨m₀, hm₀, h₀, hk₀, h₀'⟩ := ex
  have gT := gg_of_gradual cn mt (d + 1) pk (by omega) h₀ cm (hx _ (by simp))
  have gK := gg_of_gradual cn mt d plK.pk (by omega) hk₀ ck (hx _ (by simp))
  have gT₂ := gg_of_gradual cn mt (d + 1) pk (by omega) h₀' cm₂ (hx _ (by simp))
  obtain ⟨Rs, Os, neg, Ds, Ds', rs', neg', ds', runK, okK, -, -⟩ :=
    key_splitKG plK.pk gK (key_asetKG cn mt d hk₀ ck (hx _ (by simp)))
  obtain ⟨M₁, hM₁⟩ := get_levelsKG map (Rs ++ Os) (Ds ++ Ds') neg
  obtain ⟨M₂, hM₂⟩ := get_levelsKG map2 (Rs ++ Os) (Ds ++ Ds') neg
  obtain ⟨K, Kp, Kl, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, cg, ops, lift⟩ :=
    lev (d + 1 + 1) (M₁ + M₂ + 1)
  have opsM : ∀ i, i < M₁ + M₂ → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [] :=
    fun i hi => ops i (by omega)
  refine ⟨Kk + K₀ + K₀ + 3 + Kp + Kl + K + 9, fun m hm _ _ _ pr T run => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨hk, -⟩ := runK m' (by omega)
  have hflat := fun (Y : Term) (hY : Y = .atom "term" ∨ ∃ Z, Y = .map Z) => mgs_flatKG m' hY Rs Os neg Ds Ds'
  obtain ⟨lo, upI⟩ := gg_precise_ok pk gT gT₂ (by omega) pr
  rcases gT.shape with rfl | ⟨X, rfl⟩
  · rw [get_map_term] at run; cases run
  obtain ⟨r, run', -, bA, eA, semA⟩ := g_get_gradKG pl sp sp' up tr mapC mono fT fN inF sub cg ops lift unf gT okK
    (fun Y hY b R hb hR => Nat.le_trans (hM₁ X rfl Y hY b R hb hR) (Nat.le_add_right _ _)) (m := m' + 1)
    (by omega) hk hflat
  rw [run] at run'
  cases run'
  have okA : OkKG Nd L N (d + 1) Ty X := Classical.byContradiction fun h => by have := bA.mpr h; simp at this
  obtain ⟨x₀, hx₀⟩ : ∃ x, ValsKG Nd L N (d + 1) Ty (upper (.map X)) (SplitKey (Rs ++ Os) neg (Ds ++ Ds')) x :=
    Classical.byContradiction fun h => by
      have := eA.mpr ⟨okA, fun x hx => h ⟨x, hx⟩⟩; simp at this
  rw [lower_mapKG] at lo
  -- The less precise type is a map type too.
  obtain ⟨X₂, rfl⟩ : ∃ X₂, map2 = .map X₂ := by
    rcases gT₂.shape with rfl | ⟨X₂, rfl⟩
    · exfalso
      have := okA.1 ⟨.atm .nil, wf_atm _⟩ (lo _ ((tyBase pk.gc).den_term _))
      simp [gvNameKG] at this
    · exact ⟨X₂, rfl⟩
  rw [lower_mapKG] at lo
  have tS₁ := (gg_parts pl gT).1
  have tS₂ := (gg_parts pl gT₂).1
  have sU₁ := gg_upper_shapeKG pl gT
  have sU₂ := gg_upper_shapeKG pl gT₂
  have inv₁ := gT.inv
  rw [lower_mapKG] at inv₁
  obtain ⟨r₂, run₂, sh₂, bB, eB, semB⟩ := g_get_gradKG pl sp sp' up tr mapC mono fT fN inF sub cg ops lift unf gT₂
    okK (fun Y hY b R hb hR => Nat.le_trans (hM₂ X₂ rfl Y hY b R hb hR) (Nat.le_add_left _ _)) (m := m' + 1)
    (by omega) hk hflat
  have okB : OkKG Nd L N (d + 1) Ty X₂ := by
    refine ⟨fun w hw => okA.1 w (lo w hw), ?_⟩
    obtain ⟨w, hw⟩ := okA.2
    exact ⟨w, maps_monoKG pl sp sp' up tr mapC inF sub opsM lift gT.up gT₂.up sU₁ sU₂ upI hw⟩
  have vB := (vals_monoKG pl sp sp' up tr mapC inF sub opsM lift) gT.up gT₂.up sU₁ sU₂ upI hx₀
  rcases sh₂ with rfl | rfl | ⟨T₂, rfl⟩
  · exact absurd okB (bB.mp rfl)
  · exact absurd vB ((eB.mp rfl).2 x₀)
  obtain ⟨lt, ut, rlt, rut, tlt, tut, slt, sut, -⟩ := semA T rfl
  obtain ⟨lt₂, ut₂, rlt₂, rut₂, tlt₂, tut₂, slt₂, sut₂, -⟩ := semB T₂ rfl
  refine ⟨T₂, run₂, g_prec_bounds sp (by omega) rlt rut rlt₂ rut₂ tlt tut tlt₂ tut₂ (fun y h => ?_) (fun y h => ?_)⟩
  · exact (slt y).mpr ((vals_monoKG pl sp sp' up tr mapC inF sub opsM lift) tS₂ tS₁ (Or.inr ⟨_, rfl⟩) (Or.inr ⟨_, rfl⟩) lo ((slt₂ y).mp h))
  · refine (sut₂ y).mpr (Or.inr ?_)
    rcases (sut y).mp h with h | h
    · exact (vals_monoKG pl sp sp' up tr mapC inF sub opsM lift) gT.up gT₂.up sU₁ sU₂ upI ((vals_monoKG pl sp sp' up tr mapC inF sub opsM lift) tS₁ gT.up (Or.inr ⟨_, rfl⟩) sU₁ inv₁ h)
    · exact (vals_monoKG pl sp sp' up tr mapC inF sub opsM lift) gT.up gT₂.up sU₁ sU₂ upI h

/-- On gradual map types of a group, getting at a key type gets at its upper bound: the same results, with equal
types. -/
theorem g_get_upper_keyKG {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key : Term} (cm : Canonical map) (ck : Canonical key) :
    ∃ B, ∀ m, B ≤ m →
      «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      «arrows_gradual?/2» (D m) key (.tuple #[.integer (d : Int), node]) = .ok (.atom "true") →
      ∃ u r₁ r₂, Elixir.Module.Types.Descr.«upper_bound/1» (D m) key = .ok u ∧
        Elixir.Module.Types.Descr.«map_get/2» (D m) map key = .ok r₁ ∧
        Elixir.Module.Types.Descr.«map_get/2» (D m) map u = .ok r₂ ∧
        ((∃ T₁ T₂, r₁ = .tuple #[.atom "ok", T₁] ∧ r₂ = .tuple #[.atom "ok", T₂] ∧
            Elixir.Module.Types.Descr.«equal?/2» (D m) T₁ T₂ = .ok (.atom "true")) ∨
          (r₁ = r₂ ∧ (r₁ = .atom "badmap" ∨ r₁ = .atom "error"))) := by
  obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_fold_setup cn rn [map, key]
  obtain ⟨Kk, plK⟩ := pkL d
  obtain ⟨K₀, pl⟩ := pkL (d + 1)
  have pk := pl.pk
  by_cases ex : ∃ m₀, Kk + K₀ ≤ m₀ ∧
      «arrows_gradual?/2» (D m₀) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") ∧
      «arrows_gradual?/2» (D m₀) key (.tuple #[.integer (d : Int), node]) = .ok (.atom "true")
  rotate_left
  · exact ⟨Kk + K₀, fun m hm h hk => absurd ⟨m, hm, h, hk⟩ ex⟩
  obtain ⟨m₀, hm₀, h₀, hk₀⟩ := ex
  have gT := gg_of_gradual cn mt (d + 1) pk (by omega) h₀ cm (hx _ (by simp))
  have gK := gg_of_gradual cn mt d plK.pk (by omega) hk₀ ck (hx _ (by simp))
  obtain ⟨Rs, Os, neg, Ds, Ds', rs', neg', ds', runK, okK, okU, sk⟩ :=
    key_splitKG plK.pk gK (key_asetKG cn mt d hk₀ ck (hx _ (by simp)))
  obtain ⟨M₁, hM₁⟩ := get_levelsKG map (Rs ++ Os) (Ds ++ Ds') neg
  obtain ⟨M₂, hM₂⟩ := get_levelsKG map rs' ds' neg'
  obtain ⟨K, Kp, Kl, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, cg, ops, lift⟩ :=
    lev (d + 1 + 1) (M₁ + M₂ + 1)
  refine ⟨Kk + K₀ + K₀ + 3 + Kp + Kl + K + 9, fun m hm _ _ => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨hk, hku⟩ := runK m' (by omega)
  have hflat := fun (Y : Term) (hY : Y = .atom "term" ∨ ∃ Z, Y = .map Z) => mgs_flatKG m' hY Rs Os neg Ds Ds'
  have ub := upper_bound_run (d := D (m' + 1)) gK.ub
  rcases gT.shape with rfl | ⟨X, rfl⟩
  · exact ⟨_, _, _, ub, get_map_term _ _, get_map_term _ _, Or.inr ⟨rfl, Or.inl rfl⟩⟩
  obtain ⟨r₁, run₁, sh₁, b₁, e₁, sem₁⟩ := g_get_gradKG pl sp sp' up tr mapC mono fT fN inF sub cg ops lift unf gT
    okK (fun Y hY b R hb hR => Nat.le_trans (hM₁ X rfl Y hY b R hb hR) (Nat.le_add_right _ _)) (m := m' + 1)
    (by omega) hk hflat
  obtain ⟨r₂, run₂, sh₂, b₂, e₂, sem₂⟩ := g_get_gradKG pl sp sp' up tr mapC mono fT fN inF sub cg ops lift unf gT
    okU (fun Y hY b R hb hR => Nat.le_trans (hM₂ X rfl Y hY b R hb hR) (Nat.le_add_left _ _)) (m := m' + 1)
    (by omega) hku (fun Y _ => rfl)
  have vc := fun Y x => vals_congrKG (Nd := Nd) (L := L) (N := N) (n := d + 1) (Ty := Ty) (Y := Y) sk x
  refine ⟨_, r₁, r₂, ub, run₁, run₂, ?_⟩
  rcases sh₁ with rfl | rfl | ⟨T₁, rfl⟩ <;> rcases sh₂ with rfl | rfl | ⟨T₂, rfl⟩
  · exact Or.inr ⟨rfl, Or.inl rfl⟩
  · exact absurd (e₂.mp rfl).1 (b₁.mp rfl)
  · exact absurd (Classical.byContradiction fun h => by have := b₂.mpr h; simp at this) (b₁.mp rfl)
  · exact absurd (e₁.mp rfl).1 (b₂.mp rfl)
  · exact Or.inr ⟨rfl, Or.inr rfl⟩
  · obtain ⟨ok, nv⟩ := e₁.mp rfl
    have := e₂.mpr ⟨ok, fun x hx => nv x ((vc _ x).mpr hx)⟩
    simp at this
  · exact absurd (Classical.byContradiction fun h => by have := b₁.mpr h; simp at this) (b₂.mp rfl)
  · obtain ⟨ok, nv⟩ := e₂.mp rfl
    have := e₁.mpr ⟨ok, fun x hx => nv x ((vc _ x).mp hx)⟩
    simp at this
  refine Or.inl ⟨T₁, T₂, rfl, rfl, ?_⟩
  obtain ⟨lt₁, ut₁, -, -, -, -, sl₁, su₁, k₁⟩ := sem₁ T₁ rfl
  obtain ⟨lt₂, ut₂, -, -, -, -, sl₂, su₂, k₂⟩ := sem₂ T₂ rfl
  rcases k₁ with ⟨hD, t₁, s₁⟩ | ⟨nD, g₁, rfl, rfl⟩ <;> rcases k₂ with ⟨hD', t₂, s₂⟩ | ⟨nD', g₂, rfl, rfl⟩
  · exact gT_eq_true sp t₁ t₂ (by omega) fun y => (s₁ y).trans ((vc _ y).trans (s₂ y).symm)
  · exact absurd hD nD'
  · exact absurd hD' nD
  · rw [gg_equalT sp g₁ g₂ (by omega)]
    have lsame : ∀ y, TDen Nd Ty (lower T₁) y ↔ TDen Nd Ty (lower T₂) y := fun y =>
      (sl₁ y).trans ((vc _ y).trans (sl₂ y).symm)
    have usame : ∀ y, TDen Nd Ty (upper T₁) y ↔ TDen Nd Ty (upper T₂) y := fun y =>
      (su₁ y).trans ((or_congr (vc _ y) (vc _ y)).trans (su₂ y).symm)
    rw [bp_true.mpr ⟨fun y => (lsame y).mp, fun y => (usame y).mp⟩,
      bp_true.mpr ⟨fun y => (lsame y).mpr, fun y => (usame y).mpr⟩]
    rfl

end Elixir.STTDescrProofsTest.Nest
