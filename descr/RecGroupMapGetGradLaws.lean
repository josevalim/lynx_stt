module

public import Erlang.program
public import RecGroupMapGetGrad

@[expose] public section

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

omit pl mapC mono ops in
/-- Map values belong to a static map type of a group as its map field holds their maps. -/
theorem gden_mpKG {Z : List (Term × Term)} (hZ : TDA Nd L N (n + 1) (.map Z)) (fs : List (MKey × GW)) :
    GDen Nd L N (n + 1) (.map Z) (gwMp fs) ↔
      ∃ b, mapLookup Z (.atom "map") = some b ∧
        dn "map" (some b) (gptW Tp Nd nodeExp (gwMp fs)).1.2 = Bool.true := by
  rw [lift hZ, tr (sub (inF hZ)), TDen, gdw_map_iff sp'.gc]
  have hn : (gptW Tp Nd nodeExp (gwMp fs)).1.1 = "map" := by rw [gptW_mp]
  rw [hn]
  cases mapLookup Z (.atom "map") <;> simp [dn_none]

/-- Types of a group holding more values hold more maps. -/
theorem maps_monoKG {A B : Term} (hA : TDA Nd L N (n + 1) A) (hB : TDA Nd L N (n + 1) B)
    (sA : A = .atom "term" ∨ ∃ Z, A = .map Z) (sB : B = .atom "term" ∨ ∃ Z, B = .map Z)
    (incl : ∀ w, GDen Nd L N (n + 1) A w → GDen Nd L N (n + 1) B w) {w : MW GW}
    (h : MapsKG Nd L N n Ty A w) : MapsKG Nd L N n Ty B w := by
  obtain ⟨ob, -, -, -, -⟩ := fetch_base pl sp sp' up tr mapC mono inF sub ops lift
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
        exact (gden_mpKG sp sp' up tr inF sub lift hA fs).mpr ⟨b, hc, by rw [hfs]; exact hw⟩
  rcases sB with rfl | ⟨Z, rfl⟩
  · exact ⟨_, Or.inl ⟨rfl, rfl⟩, denMF_top _ w⟩
  cases hb' : mapLookup Z (.atom "map") with
  | none =>
    exfalso
    obtain ⟨fs, hfs⟩ := fin_up sp' up tr subB ob.none hKB opsB dopsB w [b] (by simpa using fb)
    obtain ⟨b', hb'', -⟩ := (gden_mpKG sp sp' up tr inF sub lift hB fs).mp (incl _ (inA fs (hfs b (by simp))))
    rw [hb'] at hb''; cases hb''
  | some b' =>
    have fb' := fbOf hB (Or.inr ⟨Z, rfl, hb'⟩)
    obtain ⟨fs, hfs⟩ := fin_up sp' up tr subB ob.none hKB opsB dopsB w [b, b']
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)
    obtain ⟨b'', hb'', hd⟩ := (gden_mpKG sp sp' up tr inF sub lift hB fs).mp (incl _ (inA fs (hfs b (by simp))))
    rw [hb'] at hb''; cases hb''
    exact ⟨b', Or.inr ⟨Z, rfl, hb'⟩, by rw [← hfs b' (by simp)]; exact hd⟩

theorem vals_monoKG {A B : Term} (hA : TDA Nd L N (n + 1) A) (hB : TDA Nd L N (n + 1) B)
    (sA : A = .atom "term" ∨ ∃ Z, A = .map Z) (sB : B = .atom "term" ∨ ∃ Z, B = .map Z)
    (incl : ∀ w, GDen Nd L N (n + 1) A w → GDen Nd L N (n + 1) B w) {KP : MKey → Prop} {x : GW}
    (h : ValsKG Nd L N n Ty A KP x) : ValsKG Nd L N n Ty B KP x :=
  let ⟨w, hw, κ, hκ, e⟩ := h
  ⟨w, maps_monoKG pl sp sp' up tr mapC mono inF sub ops lift hA hB sA sB incl hw, κ, hκ, e⟩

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
  obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_fold_setupGT cn rn [map, key, map2]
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
    exact ⟨w, maps_monoKG pl sp sp' up tr mapC mono inF sub opsM lift gT.up gT₂.up sU₁ sU₂ upI hw⟩
  have vB := (vals_monoKG pl sp sp' up tr mapC mono inF sub opsM lift) gT.up gT₂.up sU₁ sU₂ upI hx₀
  rcases sh₂ with rfl | rfl | ⟨T₂, rfl⟩
  · exact absurd okB (bB.mp rfl)
  · exact absurd vB ((eB.mp rfl).2 x₀)
  obtain ⟨lt, ut, rlt, rut, tlt, tut, slt, sut, -⟩ := semA T rfl
  obtain ⟨lt₂, ut₂, rlt₂, rut₂, tlt₂, tut₂, slt₂, sut₂, -⟩ := semB T₂ rfl
  refine ⟨T₂, run₂, g_prec_bounds sp (by omega) rlt rut rlt₂ rut₂ tlt tut tlt₂ tut₂ (fun y h => ?_) (fun y h => ?_)⟩
  · exact (slt y).mpr ((vals_monoKG pl sp sp' up tr mapC mono inF sub opsM lift) tS₂ tS₁ (Or.inr ⟨_, rfl⟩) (Or.inr ⟨_, rfl⟩) lo ((slt₂ y).mp h))
  · refine (sut₂ y).mpr (Or.inr ?_)
    rcases (sut y).mp h with h | h
    · exact (vals_monoKG pl sp sp' up tr mapC mono inF sub opsM lift) gT.up gT₂.up sU₁ sU₂ upI ((vals_monoKG pl sp sp' up tr mapC mono inF sub opsM lift) tS₁ gT.up (Or.inr ⟨_, rfl⟩) sU₁ inv₁ h)
    · exact (vals_monoKG pl sp sp' up tr mapC mono inF sub opsM lift) gT.up gT₂.up sU₁ sU₂ upI h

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
  obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_fold_setupGT cn rn [map, key]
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
