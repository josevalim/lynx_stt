module

public import Erlang.program
public import RecGroupGPutD

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The laws `map_put_lower_static` and `map_put_upper_static_key` for every recursive group: putting a static value
at a static key type of a gradual map type gives a gradual type whose lower bound holds the put at the static part
(`g_put_lower_staticGP`) and whose upper bound the put at the dynamic part (`g_put_upper_static_keyGP`). -/

/-- `map_put/3` of a static value at a static key type on the static part of a gradual map type, through `got/1`:
an empty map when the update fails or puts nothing, otherwise the static update. -/
theorem static_gotGP {m : Nat} {X : List (Term × Term)} {key value rS Sd fs : Term} {rs : List Term} {neg : Term}
    {ds : List Term}
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok (splitT rs neg ds))
    (sv : value = .atom "term" ∨ ∃ Z, value = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (.atom "true"))
    (hS : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map (rmDyn X)) (splitT rs neg ds)
      (forceOp value) (.atom "false") (boolAtom st) = .ok rS)
    (eS : StatGP rS Sd fs) (nS : (∀ b, ¬MFieldOfKG (.map (rmDyn X)) b) → fs = .atom "false") :
    ∃ G, (do let r ← Elixir.Module.Types.Descr.«map_put/3» (D m) (.map (rmDyn X)) key value; «got/1» r) = .ok G ∧
      ((G = .map [] ∧ (fs = .atom "false" ∨ fs = .atom "nil" ∨ Sd = .map [])) ∨ G = Sd) := by
  rw [put_static_value hk sv]
  have hSt : Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map (rmDyn X)) (splitT rs neg ds)
      (forceOp value) (.atom "false") (.atom "true") = .ok rS := hS Bool.true
  have sZ := rmDyn_staticGO X
  cases hb : mapLookup (rmDyn X) (.atom "map") with
  | none =>
    have kD : Elixir.Module.Types.Descr.«descr_key?/2» (.map (rmDyn X)) (.atom "map") = .ok (boolAtom Bool.false) := by
      simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, boolAtom]
    have fs0 : fs = .atom "false" := nS fun b h => by
      rcases h with ⟨e, -⟩ | ⟨B', e, hb'⟩
      · cases e
      · cases e; rw [hb] at hb'; cases hb'
    refine ⟨.map [], ?_, Or.inl ⟨rfl, Or.inl fs0⟩⟩
    rw [supd_badGP (bS := Bool.true) sZ mo kD (Or.inr rfl)]
    simp [putRes, «got/1», Elixir.Module.Types.Descr.«none/0»]
  | some b =>
    have kD : Elixir.Module.Types.Descr.«descr_key?/2» (.map (rmDyn X)) (.atom "map") = .ok (.atom "true") := by
      simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb]
    rcases eS with ⟨rfl, rfl, rfl⟩ | rfl
    · refine ⟨.map [], ?_, Or.inl ⟨rfl, Or.inl rfl⟩⟩
      rw [supd_badSGP sZ mo kD hSt]
      simp [putRes, «got/1», Elixir.Module.Types.Descr.«none/0»]
    · by_cases fe : fs = .atom "false" ∨ fs = .atom "nil"
      · refine ⟨.map [], ?_, Or.inl ⟨rfl, fe.imp id Or.inl⟩⟩
        rw [supd_errGP sZ mo kD hSt fe]
        simp [putRes, «got/1», pure, Except.pure]
      · refine ⟨Sd, ?_, Or.inr rfl⟩
        rw [supd_okGP sZ mo kD hSt fe]
        simp [putRes, «got/1», pure, Except.pure]

/-- The canonical parts of a gradual map type, and the inclusion check of its static part in its dynamic part from a
bound on. -/
theorem gradual_partsGP {node : Term} {n : Nat} {X : List (Term × Term)} {Dy : Term} (cm : Canonical (.map X))
    (hD : mapLookup X (.atom "dynamic") = some Dy)
    (hG : ∀ m, «arrows_gradual?/2» (D m) (.map X) (.tuple #[.integer n, node]) = .ok (.atom "true") →
      ∃ X' Dy', Term.map X = .map X' ∧ mapLookup X' (.atom "dynamic") = some Dy' ∧
        «arrows_static?/2» (.map (rmDyn X')) (.tuple #[.integer n, node]) = .ok (.atom "true") ∧
        «arrows_static?/2» Dy' (.tuple #[.integer n, node]) = .ok (.atom "true") ∧
        (Elixir.Module.Types.Descr.«bare_difference/2» (D m) (.map (rmDyn X')) Dy').bind
          (Elixir.Module.Types.Descr.«empty?/1» (D m)) = .ok (.atom "true"))
    {BG : Nat} (hB : ∀ m, BG ≤ m → «arrows_gradual?/2» (D m) (.map X) (.tuple #[.integer n, node]) = .ok (.atom "true")) :
    Canonical (.map (rmDyn X)) ∧ Canonical Dy ∧
      «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer n, node]) = .ok (.atom "true") ∧
      «arrows_static?/2» Dy (.tuple #[.integer n, node]) = .ok (.atom "true") ∧
      ∀ m, BG ≤ m → (Elixir.Module.Types.Descr.«bare_difference/2» (D m) (.map (rmDyn X)) Dy).bind
        (Elixir.Module.Types.Descr.«empty?/1» (D m)) = .ok (.atom "true") := by
  have cDy : Canonical Dy := by
    obtain ⟨e, me, -, rfl⟩ := lookup_found _ _ _ (by rw [mapLookup_mapEntries]; exact hD)
    exact (canon_map cm e (mem_of_mem_mapEntries me)).2
  have get : ∀ m, BG ≤ m → «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer n, node]) = .ok (.atom "true") ∧
      «arrows_static?/2» Dy (.tuple #[.integer n, node]) = .ok (.atom "true") ∧
      (Elixir.Module.Types.Descr.«bare_difference/2» (D m) (.map (rmDyn X)) Dy).bind
        (Elixir.Module.Types.Descr.«empty?/1» (D m)) = .ok (.atom "true") := fun m hm => by
    obtain ⟨X', Dy', e, hD', h₁, h₂, h₃⟩ := hG m (hB m hm)
    cases e; rw [hD] at hD'; cases hD'
    exact ⟨h₁, h₂, h₃⟩
  exact ⟨canon_rmDyn cm, cDy, (get BG (Nat.le_refl _)).1, (get BG (Nat.le_refl _)).2.1, fun m hm => (get m hm).2.2⟩

theorem bind_okGP {x : Except Lynx.Exception Term} {f : Term → Except Lynx.Exception Term} {G : Term}
    (h : (x >>= f) = .ok G) : ∃ r, x = .ok r ∧ f r = .ok G := by
  cases x with
  | error e => cases h
  | ok r => exact ⟨r, rfl, h⟩

/-- The lower bound of a put, and the put at the lower bound through `got/1`, are equal. -/
def LowerOkGP (m : Nat) (map key value R : Term) : Prop :=
  ∃ lo lm r G, Elixir.Module.Types.Descr.«lower_bound/1» (D m) R = .ok lo ∧
    Elixir.Module.Types.Descr.«lower_bound/1» (D m) map = .ok lm ∧
    Elixir.Module.Types.Descr.«map_put/3» (D m) lm key value = .ok r ∧ «got/1» r = .ok G ∧
    Elixir.Module.Types.Descr.«equal?/2» (D m) lo G = .ok (.atom "true")

/-- On gradual map types of a group, putting a static value at a static key type and taking the lower bound gives
the put at the lower bound. -/
theorem g_put_lower_staticGP {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key value : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hk : «arrows_static?/2» key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∃ res, Elixir.Module.Types.Descr.«map_put/3» (D m) map key value = .ok res ∧
      (res = .atom "badmap" ∨ ∃ R, res = .tuple #[.atom "ok", R] ∧ LowerOkGP m map key value R) := by
  obtain ⟨BG, hG'⟩ := hG
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, -⟩ := recursive_group_pkgL cn rn [map, value]
  have sv := (arrows_static_tda (N := N₀) cn mt₀ d hv cv (hx₀ _ (by simp))).2
  rcases arrows_gradual_parts (hG' BG (Nat.le_refl _)) with hs | ⟨X, Dy, rfl, hD, -, -, -⟩
  · -- A static map type is its own lower bound.
    obtain ⟨-, st⟩ := arrows_static_tda (N := N₀) cn mt₀ (d + 1) hs cm (hx₀ _ (by simp))
    rcases st with rfl | ⟨X, rfl, sX⟩
    · exact ⟨0, fun m _ => ⟨_, by simp [Elixir.Module.Types.Descr.«map_put/3»], Or.inl rfl⟩⟩
    obtain ⟨B₀, rs, neg, ds, -, -, -, none | ⟨Nd, L, N, J, X', Y, e, rr, po⟩⟩ := g_dput_setupPK cn rn d cm ck cv hs hk hv
    · exact ⟨B₀, fun m hm => ⟨_, none m hm, Or.inl rfl⟩⟩
    cases e
    refine ⟨B₀, fun m hm => ⟨_, rr m hm, Or.inr ⟨_, rfl, ?_⟩⟩⟩
    have lY : lower (.map Y) = .map Y := by simp [lower, rmDyn_static po.sDY]
    have lX : lower (.map X) = .map X := by simp [lower, rmDyn_static sX]
    refine ⟨.map Y, .map X, _, .map Y, by rw [lower_bound_run (Or.inr ⟨_, rfl⟩), lY],
      by rw [lower_bound_run (Or.inr ⟨_, rfl⟩), lX], rr m hm, by simp [«got/1», pure, Except.pure],
      by simp [Elixir.Module.Types.Descr.«equal?/2», Lynx.Except.orElse, Erlang.erlang.«==/2», Term.true]⟩
  -- A gradual map type: the setup of its puts.
  obtain ⟨cS, cDy, hS, hDy, hI⟩ := gradual_partsGP cm hD (fun m h => by
    rcases arrows_gradual_parts h with hs | ⟨X', Dy', e, hD', h₁, h₂, h₃⟩
    · exfalso
      rcases (arrows_static_tda (N := N₀) cn mt₀ (d + 1) hs cm (hx₀ _ (by simp))).2 with e | ⟨A, e, sA⟩
      · cases e
      · cases e; rw [hD] at sA; cases sA
    · exact ⟨X', Dy', e, hD', h₁, h₂, h₃⟩) hG'
  obtain ⟨B₀, rs, neg, ds, rS, rd, ok, nr, rk, runS, runD, Nd, L, N, J, Sd, fs, -, -, -, po⟩ :=
    g_gput_setupGP cn rn d cS cDy ck cv (Or.inr hS) hDy (Or.inr ⟨BG, hI⟩) hk hv []
  obtain ⟨KJ, plJ⟩ := po.pkL J
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, -, -, -, -, mono, fT, fN, inF, sub, cg, ops, lift, -⟩ := po.lev (J + 1) 1
  refine ⟨B₀ + KJ + Kl + K + 2, fun m hm => ?_⟩
  obtain ⟨bS, res, mo, run, cs⟩ := g_gupd_runGP plJ sp mono fT fN inF sub cg ops lift hD po.tS po.shD po.eS po.tSd
    po.sSd po.dd (m := m) (by omega) (runS m (by omega)) (runD m (by omega))
  have pv := put_static_value (X := X) (rk m (by omega)) sv
  rw [run] at pv
  have lm : Elixir.Module.Types.Descr.«lower_bound/1» (D m) (.map X) = .ok (.map (rmDyn X)) := by
    rw [lower_bound_run (Or.inr ⟨_, rfl⟩), lower_mapKG]
  have nn : ∀ w, ¬TDen Nd Ty (.map []) w := fun w => gdw_none sp.gc w
  have tySd : Ty Sd := sub (inF po.tSd)
  -- Empty static puts hold no value.
  have emp : ∀ G, ((G = .map [] ∧ (fs = .atom "false" ∨ fs = .atom "nil" ∨ Sd = .map [])) ∨ G = Sd) →
      Ty G ∧ ∀ w, TDen Nd Ty G w ↔ TDen Nd Ty Sd w := by
    rintro G (⟨rfl, h⟩ | rfl)
    · refine ⟨sp.gc.ops.none, fun w => ⟨fun h => absurd h (nn w), fun hw => ?_⟩⟩
      rcases h with h | h | rfl
      · exact absurd ((lift po.tSd w).mpr hw) (po.eSd (Or.inl h) w)
      · exact absurd ((lift po.tSd w).mpr hw) (po.eSd (Or.inr h) w)
      · exact absurd hw (nn w)
    · exact ⟨tySd, fun _ => Iff.rfl⟩
  rcases cs with rfl | ⟨rfl, hbD, Yd, fd, erd, ⟨fe, rfl⟩ | ⟨fe, c, rfl, gc, lc, uc, slo, sup⟩⟩
  · exact ⟨_, by rw [pv]; simp [putRes], Or.inl rfl⟩
  · -- No dynamic put: the result is empty, and so is the static put.
    refine ⟨.tuple #[.atom "ok", .map []], by rw [pv]; simp [putRes, pure, Except.pure], Or.inr ⟨_, rfl, ?_⟩⟩
    obtain ⟨G, rG, hG⟩ := static_gotGP (rk m (by omega)) sv mo (runS m (by omega)) po.eS po.nS
    obtain ⟨r, rr, rG⟩ := bind_okGP rG
    obtain ⟨tG, sG⟩ := emp G hG
    have eYd : ∀ w, ¬TDen Nd Ty Sd w := by
      intro w hw
      rcases po.dd with e | nb | ⟨Yd', fd', e, -, -, eY, incl⟩
      · rw [erd] at e; cases e
      · obtain ⟨b, hb⟩ := hbD; exact absurd hb (nb b)
      · rw [erd] at e
        simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.map.injEq, and_true, true_and] at e
        obtain ⟨rfl, rfl⟩ := e
        exact eY fe w (incl w ((lift po.tSd w).mpr hw))
    refine ⟨.map [], .map (rmDyn X), r, G, by rw [lower_bound_run (Or.inr ⟨_, rfl⟩)]; rfl, lm, rr, rG,
      gT_eq_true sp sp.gc.ops.none tG (by omega) fun w => ⟨fun h => absurd h (nn w), fun h => absurd ((sG w).mp h) (eYd w)⟩⟩
  · -- A dynamic put: the result is the union, whose lower bound holds the static put.
    refine ⟨.tuple #[.atom "ok", c], by rw [pv]; simp [putRes, pure, Except.pure], Or.inr ⟨_, rfl, ?_⟩⟩
    obtain ⟨G, rG, hG⟩ := static_gotGP (rk m (by omega)) sv mo (runS m (by omega)) po.eS po.nS
    obtain ⟨r, rr, rG⟩ := bind_okGP rG
    obtain ⟨tG, sG⟩ := emp G hG
    exact ⟨lower c, .map (rmDyn X), r, G, lower_bound_run gc.shape, lm, rr, rG,
      gT_eq_true sp (sub lc) tG (by omega) fun w => (slo w).trans (sG w).symm⟩

end Elixir.STTDescrProofsTest.Nest
