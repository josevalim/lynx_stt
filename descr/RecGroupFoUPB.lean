module

public import Erlang.program
public import RecGroupFoUPA
public import RecGroupGUpdForceUL2

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The maps of forcing a static value and asking for the old values at two splits, from the puts the second deep
invariant of `map_put_gradual_upper` covers (`g_gput_setup2GK`): forcing gives the maps of the put whether it asks for
the old values or not (`rt_mapsUL`), so the maps of the update at the first split, a gradual type over the invariant,
are within those at the second (`g_force_mh_gradUP`, `g_force_mh_staticUP`). -/

/-- The map component of a forced update asking for the old values is the put's. -/
theorem rt_ycUP {k : Nat} {Z s v st₁ st₂ r r₀ y : Term} (hs : FiveUL s)
    (h₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) Z s (forceOp v) (.atom "true") st₁ = .ok r)
    (h₂ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) Z s (forceOp v) (.atom "false") st₂ = .ok r₀)
    (hy : YCUP r y) : YCUP r₀ y := by
  rcases hy with ⟨rfl, rfl⟩ | ⟨a, e, f, rfl⟩
  · exact Or.inl ⟨rt_badUL hs h₁ h₂, rfl⟩
  · obtain ⟨T', er', f', rfl⟩ := rt_mapsUL hs h₁ h₂
    exact Or.inr ⟨_, _, _, rfl⟩

/-- The static part's maps as the put gives them. -/
theorem stat_ycUP {rS Sd fs y : Term} (eS : StatGP rS Sd fs) (h : YCUP rS y) : y = Sd := by
  rcases eS with ⟨rfl, rfl, -⟩ | rfl <;> rcases h with ⟨e, rfl⟩ | ⟨a, e', f, e⟩
  · rfl
  · cases e
  · cases e
  · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e
    exact e.2.1.symm

/-- The dynamic part's maps as the put gives them, when the part has a map field. -/
theorem dyn_ycUP {Nd L : List Term} {N J : Nat} {Dy rd Sd : Term} {Yd : List (Term × Term)}
    (dd : rd = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG Dy b) ∨ ∃ Yd fd, rd = .tuple #[.map [], .map Yd, .nil, fd] ∧
      TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧
      ∀ w, GDen Nd L N (J + 1) Sd w → GDen Nd L N (J + 1) (.map Yd) w)
    (hF : ∃ b, MFieldOfKG Dy b) (h : ∃ a e f, rd = .tuple #[a, .map Yd, e, f]) :
    TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      ∃ fd, rd = .tuple #[.map [], .map Yd, .nil, fd] := by
  obtain ⟨a, e, f, rfl⟩ := h
  rcases dd with e' | nb | ⟨Yd', fd, e', tY, sY, -, -⟩
  · cases e'
  · obtain ⟨b, hb⟩ := hF; exact absurd hb (nb b)
  · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e'
    obtain ⟨rfl, e'', rfl, rfl, -⟩ := e'
    cases e''
    exact ⟨tY, sY, _, rfl⟩

section
variable {Nd L : List Term} {N J KJ : Nat} (plJ : GPkgL Nd L N J KJ) {Fn Ty : Term → Prop} {K Kl : Nat}
  (sp : SPkg Fn Nd Ty nodeExp K) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (inF : ∀ {a}, TDA Nd L N (J + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (cg : ∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A))
  (ops : ∀ S i, i < 1 → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (J + 1) x → ∀ w, GDen Nd L N (J + 1) x w ↔ TDen Nd Ty x w)
include plJ sp mono fT fN inF sub cg ops lift

/-- The maps of forcing at two splits into a gradual map type: the second's hold the first's in both bounds. -/
theorem g_force_mh_gradUP {X : List (Term × Term)} {Dy v rS₁ Sd₁ fs₁ rd₁ rS₂ Sd₂ fs₂ rd₂ : Term}
    (po : GPut2GK Nd L N J X Dy v rS₁ Sd₁ fs₁ rd₁ rS₂ Sd₂ fs₂ rd₂) {s₁ s₂ : Term} (f₁ : FiveUL s₁) (f₂ : FiveUL s₂)
    {k : Nat} (hk : KJ + Kl + K + 3 ≤ k + 2)
    (runS₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) (.map (rmDyn X)) s₁ (forceOp v)
      (.atom "false") (.atom "true") = .ok rS₁)
    (runD₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) Dy s₁ (forceOp v)
      (.atom "false") (.atom "false") = .ok rd₁)
    (runS₂ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) (.map (rmDyn X)) s₂ (forceOp v)
      (.atom "false") (.atom "true") = .ok rS₂)
    (runD₂ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) Dy s₂ (forceOp v)
      (.atom "false") (.atom "false") = .ok rd₂)
    {rT₁ rT₂ dT₁ dT₂ sd sd₂ R : Term} {Yd Yd₂ : List (Term × Term)} (hF : ∃ b, MFieldOfKG Dy b)
    (hS₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) (.map (rmDyn X)) s₁ (forceOp v)
      (.atom "true") (.atom "true") = .ok rT₁)
    (hS₂ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) (.map (rmDyn X)) s₂ (forceOp v)
      (.atom "true") (.atom "true") = .ok rT₂)
    (hd₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) Dy s₁ (forceOp v)
      (.atom "true") (.atom "false") = .ok dT₁)
    (hd₂ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) Dy s₂ (forceOp v)
      (.atom "true") (.atom "false") = .ok dT₂)
    (y₁ : YCUP rT₁ sd) (y₂ : YCUP rT₂ sd₂) (y₃ : ∃ a e f, dT₁ = .tuple #[a, .map Yd, e, f])
    (y₄ : ∃ a e f, dT₂ = .tuple #[a, .map Yd₂, e, f])
    (hR : Elixir.Module.Types.Descr.«opt_union/2» (D (k + 2)) sd (.map [(.atom "dynamic", .map Yd)]) = .ok R) :
    ∃ R₂, Elixir.Module.Types.Descr.«opt_union/2» (D (k + 2)) sd₂ (.map [(.atom "dynamic", .map Yd₂)]) = .ok R₂ ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D (k + 2)) R R₂ = .ok (.atom "true") := by
  obtain rfl := stat_ycUP po.one.eS (rt_ycUP f₁ hS₁ runS₁ y₁)
  obtain rfl := stat_ycUP po.two.eS (rt_ycUP f₂ hS₂ runS₂ y₂)
  obtain ⟨tY₁, sY₁, fd₁, e₁⟩ := dyn_ycUP po.one.dd hF (by
    obtain ⟨a, e, f, rfl⟩ := y₃
    obtain ⟨T', er', f', h⟩ := rt_mapsUL f₁ hd₁ runD₁
    exact ⟨_, _, _, h⟩)
  obtain ⟨tY₂, sY₂, fd₂, e₂⟩ := dyn_ycUP po.two.dd hF (by
    obtain ⟨a, e, f, rfl⟩ := y₄
    obtain ⟨T', er', f', h⟩ := rt_mapsUL f₂ hd₂ runD₂
    exact ⟨_, _, _, h⟩)
  -- The optimized unions of the static maps with the dynamic ones.
  have gu : ∀ {S : Term} {Yl : List (Term × Term)}, TDA Nd L N (J + 1) S →
      (∃ S', S = .map S' ∧ mapLookup S' (.atom "dynamic") = none) → TDA Nd L N (J + 1) (.map Yl) →
      mapLookup Yl (.atom "dynamic") = none →
      ∃ c, Elixir.Module.Types.Descr.«opt_union/2» (D (k + 2)) S (.map [(.atom "dynamic", .map Yl)]) = .ok c ∧
        GGT Nd Ty c ∧ (∀ w, TDen Nd Ty (lower c) w ↔ TDen Nd Ty S w) ∧
        (∀ w, TDen Nd Ty (upper c) w ↔ TDen Nd Ty S w ∨ TDen Nd Ty (.map Yl) w) := by
    intro S Yl tS ⟨S', eS, sS⟩ tY sY
    subst eS
    have ga : GGT Nd Ty (.map S') := Or.inl ⟨sub (inF tS), Or.inr ⟨S', rfl, sS⟩⟩
    have e0 : rmDyn [(Term.atom "dynamic", Term.map Yl)] = [] := by simp [rmDyn]
    have gb : GGT Nd Ty (.map [(.atom "dynamic", .map Yl)]) := by
      refine Or.inr ⟨_, .map Yl, rfl, by simp [mapLookup], ?_, sub (inF tY), fun w h => ?_, Or.inr ⟨Yl, rfl⟩⟩
      · rw [e0]; exact sp.gc.ops.none
      · rw [e0] at h; exact absurd h (gdw_none sp.gc w)
    have loB : lower (.map [(.atom "dynamic", .map Yl)]) = .map [] := by simp [lower, rmDyn]
    have upB : upper (.map [(.atom "dynamic", .map Yl)]) = .map Yl := by simp [upper, mapLookup]
    obtain ⟨c, rc, gc, -, lo, upc⟩ := ggR_opt_union sp mono sub (ops [] 0 (by omega)) (cg 1) (fT 1) ga gb
      (by rw [lower_static sS]; exact inF tS) (by rw [upper_static sS]; exact inF tS)
      (by rw [loB]; exact fN 0) (by rw [upB]; exact inF tY) (m := k + 2) (by omega)
    refine ⟨c, by simpa [Elixir.Module.Types.Descr.«opt_union/2»] using rc, gc, fun w => ?_, fun w => ?_⟩
    · rw [lo w, loB, lower_static sS]
      exact ⟨fun h => h.elim id (fun h => absurd h (gdw_none sp.gc w)), Or.inl⟩
    · rw [upc w, upB, upper_static sS]
  obtain ⟨c₁, rc₁, gc₁, lo₁, up₁⟩ := gu po.one.tSd po.one.sSd tY₁ sY₁
  rw [hR] at rc₁; cases rc₁
  obtain ⟨c₂, rc₂, gc₂, lo₂, up₂⟩ := gu po.two.tSd po.two.sSd tY₂ sY₂
  have inS : ∀ w, TDen Nd Ty sd w → TDen Nd Ty sd₂ w := fun w h =>
    (lift po.two.tSd w).mp (po.inS w ((lift po.one.tSd w).mpr h))
  have inD : ∀ w, TDen Nd Ty (.map Yd) w → TDen Nd Ty (.map Yd₂) w := fun w h =>
    (lift tY₂ w).mp (po.inD _ _ _ _ e₁ e₂ w ((lift tY₁ w).mpr h))
  refine ⟨c₂, rc₂, ?_⟩
  rw [gg_subT sp gc₁ gc₂ (m := k + 2) (by omega), bp_true.mpr ⟨fun w h => (lo₂ w).mpr (inS w ((lo₁ w).mp h)),
    fun w h => (up₂ w).mpr (((up₁ w).mp h).imp (inS w) (inD w))⟩]
  rfl

/-- The maps of forcing at two splits into a static map type, as the dynamic part of a map type with no static part:
the second's hold the first's. -/
theorem g_force_mh_staticUP {B : List (Term × Term)} {v rS₁ Sd₁ fs₁ rd₁ rS₂ Sd₂ fs₂ rd₂ : Term}
    (po : GPut2GK Nd L N J [(.atom "dynamic", .map B)] (.map B) v rS₁ Sd₁ fs₁ rd₁ rS₂ Sd₂ fs₂ rd₂)
    {s₁ s₂ : Term} (hf₁ : FiveUL s₁) (hf₂ : FiveUL s₂) {k : Nat} (hk : KJ + Kl + K + 3 ≤ k + 2)
    (runD₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) (.map B) s₁ (forceOp v)
      (.atom "false") (.atom "true") = .ok rd₁)
    (runD₂ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) (.map B) s₂ (forceOp v)
      (.atom "false") (.atom "true") = .ok rd₂)
    {T Y er f T₂ Y₂ er₂ f₂ : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) (.map B) s₁ (forceOp v)
      (.atom "true") (.atom "true") = .ok (.tuple #[T, Y, er, f]))
    (h₂ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) (.map B) s₂ (forceOp v)
      (.atom "true") (.atom "true") = .ok (.tuple #[T₂, Y₂, er₂, f₂])) :
    Elixir.Module.Types.Descr.«subtype?/2» (D (k + 2)) Y Y₂ = .ok (.atom "true") := by
  by_cases hF : ∃ b, MFieldOfKG (.map B) b
  · obtain ⟨T', er', f', e₁⟩ := rt_mapsUL hf₁ h₁ runD₁
    obtain ⟨T'', er'', f'', e₂⟩ := rt_mapsUL hf₂ h₂ runD₂
    rcases po.one.dd with e | nb | ⟨Yd, fd, e, tY, -, -, -⟩
    · rw [e] at e₁; cases e₁
    · exact absurd hF fun ⟨b, hb⟩ => nb b hb
    rcases po.two.dd with e' | nb | ⟨Yd₂, fd₂, e', tY₂, -, -, -⟩
    · rw [e'] at e₂; cases e₂
    · exact absurd hF fun ⟨b, hb⟩ => nb b hb
    rw [e] at e₁; rw [e'] at e₂
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e₁ e₂
    obtain ⟨-, rfl, -⟩ := e₁
    obtain ⟨-, rfl, -⟩ := e₂
    exact subT_trueGK plJ sp mono fT fN inF sub cg ops lift (sub (inF tY)) (sub (inF tY₂)) (by omega) fun w hw =>
      (lift tY₂ w).mp (po.inD Yd fd Yd₂ fd₂ e e' w ((lift tY w).mpr hw))
  · have hb : mapLookup B (.atom "map") = none := by
      cases h : mapLookup B (.atom "map") with
      | none => rfl
      | some b => exact absurd ⟨b, Or.inr ⟨B, rfl, h⟩⟩ hF
    have none : ∀ {s rt st r : Term}, Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) (.map B) s
        (forceOp v) rt st = .ok r → r = .tuple #[.map [], .map [], .nil, .atom "false"] := by
      intro s rt st r h
      rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at h
      simp [getMapKeys_single, hb] at h
      exact h.symm
    have e₁ := none h₁
    have e₂ := none h₂
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e₁ e₂
    obtain ⟨-, rfl, -⟩ := e₁
    obtain ⟨-, rfl, -⟩ := e₂
    have tN : TDA Nd L N (J + 1) (.map []) := tda_map descrC_nil hashD_none
    exact subT_trueGK plJ sp mono fT fN inF sub cg ops lift (sub (inF tN)) (sub (inF tN)) (by omega) fun w hw => hw

end

end Elixir.STTDescrProofsTest.Nest
