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

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Forcing a static value at the split of a gradual key type and at the split of its upper bound, on a static or
gradual map type whose parts are static types of a recursive group, from a bound on (`g_force_mapUP`): the old values
come from a first deep invariant (`g_part_forceUP`), the maps from the second deep invariant of the puts
(`g_force_mh_gradUP`, `g_force_mh_staticUP`). -/

/-- The dynamic part of a forced update asking for the old values has a static map component. -/
theorem force_dsUP {Nd L : List Term} {N J : Nat} {Z : Term}
    (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {Sd s v rd st₁ st₂ r T Y er f : Term} {k : Nat} (hs : FiveUL s)
    (dd : rd = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG Z b) ∨ ∃ Yd fd, rd = .tuple #[.map [], .map Yd, .nil, fd] ∧
      TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧
      ∀ w, GDen Nd L N (J + 1) Sd w → GDen Nd L N (J + 1) (.map Yd) w)
    (run₀ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) Z s (forceOp v) (.atom "false") st₂ =
      .ok rd)
    (h : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) Z s (forceOp v) (.atom "true") st₁ =
      .ok r) (e : r = .tuple #[T, Y, er, f]) :
    ∃ Y', Y = .map Y' ∧ mapLookup Y' (.atom "dynamic") = none := by
  subst e
  obtain ⟨T', er', f', e'⟩ := rt_mapsUL hs h run₀
  rcases dd with e | nb | ⟨Yd, fd, e, -, sY, -, -⟩
  · rw [e] at e'; cases e'
  · obtain ⟨B, rfl, -⟩ : ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none := by
      rcases shZ with rfl | h
      · exact absurd (Or.inl ⟨rfl, rfl⟩) (nb _)
      · exact h
    have hb : mapLookup B (.atom "map") = none := by
      cases hb : mapLookup B (.atom "map") with
      | none => rfl
      | some b => exact absurd (Or.inr ⟨B, rfl, hb⟩) (nb b)
    rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at h
    simp [getMapKeys_single, hb] at h
    obtain ⟨-, rfl, -⟩ := h
    exact ⟨[], rfl, rfl⟩
  · rw [e] at e'
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e'
    obtain ⟨-, rfl, -⟩ := e'
    exact ⟨Yd, rfl, sY⟩

/-- Forcing a static value of the laws at the split of a gradual key type and at the split of its upper bound, on a
map type of the laws, from a bound on. -/
theorem g_force_mapUP {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (d : Nat)
    {X : List (Term × Term)} (hP : MPartsUP node d X)
    (hI : ∀ Dy, mapLookup X (.atom "dynamic") = some Dy → rmDyn X = [] ∨ ∃ B, ∀ m, B ≤ m →
      (Elixir.Module.Types.Descr.«bare_difference/2» (D m) (.map (rmDyn X)) Dy).bind
        (Elixir.Module.Types.Descr.«empty?/1» (D m)) = .ok (.atom "true"))
    {v : Term} (cv : Canonical v)
    (hv : «arrows_static?/2» v (.tuple #[.integer d, node]) = .ok (.atom "true"))
    {s : Term} {rk₂ Ds₂ : List String} {neg₂ : Term}
    (hs : GForm s (SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)))
    (ok₂ : SplitOk (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) (nr₂ : ∀ N', neg₂ = .map N' → rk₂ = [])
    (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    {neg : Term} {r : Nat} {P₁ : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (g : GDnf s neg r P₁) (na : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    {r₂ : Nat} {P₂ : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (g' : GDnf (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) neg₂ r₂ P₂)
    (hPm₁ : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
      P₁ den M₁ v w → P₁ den M₂ v w)
    (hPm₂ : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
      P₂ den M₁ v w → P₂ den M₂ v w)
    (hmono : ∀ {V : Type} (den : Term → V → Prop) M v w, P₁ den M v w → P₂ den M v w) :
    ∃ B, ∀ m, B ≤ m → ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (forceOp v) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
          (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) (forceOp v) (.atom "true") =
          .ok (.tuple #[T₂, R₂, er₂]) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) T T₂ = .ok (.atom "true") ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) R R₂ = .ok (.atom "true") := by
  have f₁ : FiveUL s := five_gformUL hs
  have f₂ := five_splitTUL (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)
  obtain ⟨rk, Os, ng, Ds, Do, rfl, gs, hkey⟩ := gform_strs hs
  rcases hP with ⟨sX, cX, hXs⟩ | ⟨Dy, hD, cS, hS, cDy, hDy⟩
  · -- A static map type, as the dynamic part of a map type with no static part for the puts.
    have e0 : rmDyn [(Term.atom "dynamic", Term.map X)] = [] := by simp [rmDyn]
    obtain ⟨B₀, rS₁, rd₁, rS₂, rd₂, -, runD₁, -, runD₂, Nd', L', N', J', Sd₁, fs₁, Sd₂, fs₂, -, -, -, po⟩ :=
      g_gput_setup2GK (X := [(.atom "dynamic", .map X)]) cn rn d (by rw [e0]; exact canon_nilGP) cX cv (Or.inl e0)
        hXs (Or.inl e0) hv g na g' na₂ hPm₁ hPm₂ hmono []
    obtain ⟨KJ, plJ⟩ := po.one.pkL J'
    obtain ⟨K', Kp', Kl', Kb', Fn', Ty', Tp', F', sp'', -, -, -, -, mono', fT', fN', inF', sub', cg', ops', lift', -⟩ :=
      po.one.lev (J' + 1) 1
    obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_put_setupUO cn rn [.map X, v]
    obtain ⟨tX, shX⟩ := arrows_static_tda cn mt (d + 1) hXs cX (hx _ (by simp))
    obtain ⟨tV, sV⟩ := arrows_static_tda cn mt d hv cv (hx _ (by simp))
    obtain ⟨K₀, pl⟩ := pkL (d + 1)
    obtain ⟨J₁, hB⟩ := part_boundUO (.map X) rk Os ng Ds Do [] [] (.atom "nil") rk₂ Ds₂ neg₂
    obtain ⟨J₂, hMb⟩ := dput_boundGP (.map X) r₂
    obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift, obT⟩ :=
      lev (d + 1 + 1) (J₁ + J₂ + 1)
    refine ⟨B₀ + KJ + Kl' + K' + K₀ + K₀ + 3 + Kp + Kl + K + Kb + 11, fun m hm T R er run => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    obtain ⟨bS, mo⟩ := map_onlyGP pl tX (m := k + 2) (by omega)
    obtain ⟨bk, kD, -⟩ := descr_keyGP shX
    have good : bS = Bool.true ∧ bk = Bool.true := by
      by_cases bad : bS = Bool.false ∨ bk = Bool.false
      · rw [supd_badUO sX mo kD bad] at run; cases run
      · cases bS <;> cases bk <;> simp_all
    obtain ⟨rfl, rfl⟩ := good
    refine g_upd_static_coreUP sp sub fT fN sX gs ok₂ nr₂ na₂ hkey (md := "force") (J := J₁) (k := k) (by omega) mo
      kD (fun r₁ h => ?_) (fun h₁ h₂ => ?_) run
    · exact g_part_forceUP pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tX shX gs ok₂ nr₂ na₂ g' tV sV
        (J := J₁) (by omega) (fun b hb => by have := hMb b hb; omega) (fun b R hb hR => (hB b R hb).2.2.1 hR)
        (fun b R hb hR => (hB b R hb).2.2.2 hR) (by omega) Bool.true h
    · exact g_force_mh_staticUP plJ sp'' mono' fT' fN' inF' sub' cg' ops' lift' po f₁ f₂ (k := k) (by omega)
        (runD₁ (k + 2) (by omega) Bool.true) (runD₂ (k + 2) (by omega) Bool.true) h₁ h₂
  · obtain ⟨B₀, rS₁, rd₁, rS₂, rd₂, runS₁, runD₁, runS₂, runD₂, Nd', L', N', J', Sd₁, fs₁, Sd₂, fs₂, -, -, -, po⟩ :=
      g_gput_setup2GK cn rn d cS cDy cv hS hDy (hI Dy hD) hv g na g' na₂ hPm₁ hPm₂ hmono []
    obtain ⟨KJ, plJ⟩ := po.one.pkL J'
    obtain ⟨K', Kp', Kl', Kb', Fn', Ty', Tp', F', sp'', -, -, -, -, mono', fT', fN', inF', sub', cg', ops', lift', -⟩ :=
      po.one.lev (J' + 1) 1
    obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_put_setupUO cn rn [.map (rmDyn X), Dy, v]
    have tS : TDA Nd L N (d + 1 + 1) (.map (rmDyn X)) := by
      rcases hS with e | hS
      · rw [e]; exact tda_map descrC_nil hashD_none
      · exact (arrows_static_tda cn mt (d + 1) hS cS (hx _ (by simp))).1
    have shS : Term.map (rmDyn X) = .atom "term" ∨ ∃ B, Term.map (rmDyn X) = .map B ∧
        mapLookup B (.atom "dynamic") = none := Or.inr ⟨_, rfl, rmDyn_staticGO X⟩
    obtain ⟨tD, shD⟩ := arrows_static_tda cn mt (d + 1) hDy cDy (hx _ (by simp))
    obtain ⟨tV, sV⟩ := arrows_static_tda cn mt d hv cv (hx _ (by simp))
    obtain ⟨K₀, pl⟩ := pkL (d + 1)
    obtain ⟨J₁, hB₁⟩ := part_boundUO (.map (rmDyn X)) rk Os ng Ds Do [] [] (.atom "nil") rk₂ Ds₂ neg₂
    obtain ⟨J₂, hB₂⟩ := part_boundUO Dy rk Os ng Ds Do [] [] (.atom "nil") rk₂ Ds₂ neg₂
    obtain ⟨J₃, hM₃⟩ := dput_boundGP (.map (rmDyn X)) r₂
    obtain ⟨J₄, hM₄⟩ := dput_boundGP Dy r₂
    obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, cg, ops, lift, obT⟩ :=
      lev (d + 1 + 1) (J₁ + J₂ + J₃ + J₄ + 1)
    refine ⟨B₀ + KJ + Kl' + K' + K₀ + K₀ + 3 + Kp + Kl + K + Kb + 11, fun m hm T R er run => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    obtain ⟨bS, mo⟩ := map_onlyGP pl tS (m := k + 2) (by omega)
    obtain ⟨bk, kD, hbk⟩ := descr_keyGP shD
    have good : bS = Bool.true ∧ bk = Bool.true := by
      by_cases bad : bS = Bool.false ∨ bk = Bool.false
      · rw [gupd_badUO hD mo kD bad] at run; cases run
      · cases bS <;> cases bk <;> simp_all
    obtain ⟨rfl, rfl⟩ := good
    have part := fun {Z : Term} (hZ : TDA Nd L N (d + 1 + 1) Z)
        (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
        (hB : PartBoundUO Z rk Os ng Ds Do [] [] (.atom "nil") rk₂ Ds₂ neg₂ (J₁ + J₂))
        (hMb : ∀ b, MFieldOfKG Z b → dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) r₂ ≤
          J₁ + J₂ + J₃ + J₄ + 1) (st : Bool) {r₁ : Term}
        (h₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) Z (gsT rk Os ng Ds Do) (forceOp v)
          (.atom "true") (boolAtom st) = .ok r₁) =>
      g_part_forceUP pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hZ shZ gs ok₂ nr₂ na₂ g' tV sV
        (J := J₁ + J₂) (by omega) hMb (fun b R hb hR => (hB b R hb).2.2.1 hR) (fun b R hb hR => (hB b R hb).2.2.2 hR)
        (by omega) st h₁
    refine g_upd_grad_coreUP pl.pk sp mono inF sub ops lift fT fN cg (fun h u => unf h u) hD gs ok₂ nr₂ na₂ hkey
      (md := "force") (J := J₁ + J₂) (by omega) (k := k) (by omega) mo kD (fun r₁ h => ?_) (fun r₁ h => ?_) ?_
      (hbk.mp rfl) (fun hF hS₁ hS₂ hd₁ hd₂ y₁ y₂ y₃ y₄ hR => ?_) run
    · exact part tS shS (part_bound_monoUO (by omega) hB₁) (fun b hb => by have := hM₃ b hb; omega) Bool.true h
    · exact part tD shD (part_bound_monoUO (by omega) hB₂) (fun b hb => by have := hM₄ b hb; omega) Bool.false h
    · intro s' r T Y er f h e hs'
      rcases hs' with rfl | rfl
      · exact force_dsUP shD f₁ po.one.dd (runD₁ (k + 2) (by omega) Bool.false) h e
      · exact force_dsUP shD f₂ po.two.dd (runD₂ (k + 2) (by omega) Bool.false) h e
    · exact g_force_mh_gradUP plJ sp'' mono' fT' fN' inF' sub' cg' ops' lift' po f₁ f₂ (k := k) (by omega)
        (runS₁ (k + 2) (by omega) Bool.true) (runD₁ (k + 2) (by omega) Bool.false)
        (runS₂ (k + 2) (by omega) Bool.true) (runD₂ (k + 2) (by omega) Bool.false) hF hS₁ hS₂ hd₁ hd₂ y₁ y₂ y₃ y₄ hR

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_upper_key` for every recursive group (`g_update_upper_keyUP`): updating at the upper bound of a gradual
key type runs, and its old values and maps hold those of updating at the key type, for every mode (`:keep`/`:reject`
by `g_kr_mapUP`, `:force` by `g_force_mapUP`), static values and gradual ones (whose dynamic part updates the map type
made dynamic, `upd5_gval`). -/

/-- The upper-key law for a static value of the laws on a map type of the laws, for every mode. -/
theorem g_upd_mapUP {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (d : Nat)
    {X : List (Term × Term)} (hP : MPartsUP node d X)
    (hI : ∀ Dy, mapLookup X (.atom "dynamic") = some Dy → rmDyn X = [] ∨ ∃ B, ∀ m, B ≤ m →
      (Elixir.Module.Types.Descr.«bare_difference/2» (D m) (.map (rmDyn X)) Dy).bind
        (Elixir.Module.Types.Descr.«empty?/1» (D m)) = .ok (.atom "true"))
    {v : Term} (cv : Canonical v)
    (hv : «arrows_static?/2» v (.tuple #[.integer d, node]) = .ok (.atom "true"))
    {s : Term} {rk₂ Ds₂ : List String} {neg₂ : Term}
    (hs : GForm s (SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)))
    (ok₂ : SplitOk (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) (nr₂ : ∀ N', neg₂ = .map N' → rk₂ = [])
    (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    {neg : Term} {r : Nat} {P₁ : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (g : GDnf s neg r P₁) (na : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    {r₂ : Nat} {P₂ : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (g' : GDnf (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) neg₂ r₂ P₂)
    (hPm₁ : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
      P₁ den M₁ v w → P₁ den M₂ v w)
    (hPm₂ : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
      P₂ den M₁ v w → P₂ den M₂ v w)
    (hmono : ∀ {V : Type} (den : Term → V → Prop) M v w, P₁ den M v w → P₂ den M v w) :
    ∃ B, ∀ m, B ≤ m → ∀ md, Mode md → Elixir.Module.Types.Descr.«empty?/1» (D m) v = .ok (.atom "false") →
      ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (cOp v Bool.false md) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
          (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) (cOp v Bool.false md) (.atom "true") =
          .ok (.tuple #[T₂, R₂, er₂]) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) T T₂ = .ok (.atom "true") ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨B₁, h₁⟩ := g_kr_mapUP cn rn d hP cv hv hs ok₂ nr₂ na₂ Bool.true
  obtain ⟨B₂, h₂⟩ := g_kr_mapUP cn rn d hP cv hv hs ok₂ nr₂ na₂ Bool.false
  obtain ⟨B₃, h₃⟩ := g_force_mapUP cn rn d hP hI cv hv hs ok₂ nr₂ na₂ g na g' hPm₁ hPm₂ hmono
  refine ⟨B₁ + B₂ + B₃, fun m hm md hmd hne T R er run => ?_⟩
  rcases hmd with rfl | rfl | rfl
  · exact h₃ m (by omega) run
  · have := h₁ m (by omega) hne (T := T) (R := R) (er := er) (by rw [keepOp_cOp]; exact run)
    rw [keepOp_cOp] at this; exact this
  · have := h₂ m (by omega) hne (T := T) (R := R) (er := er) (by rw [keepOp_cOp]; exact run)
    rw [keepOp_cOp] at this; exact this

/-- `map_update_upper_key` for every recursive group. -/
theorem g_update_upper_keyUP {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key value : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (hGv : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) value (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∀ md, Mode md → Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") →
      ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key value (.atom md) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update/5» (D m) map (upper key) value (.atom md)
          (.atom "true") = .ok (.tuple #[T₂, R₂, er₂]) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) T T₂ = .ok (.atom "true") ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨Bk, s, rs', neg', ds', runK, hs, ok', nr', na'⟩ := gkey_gformUK cn rn d ck hGk
  obtain ⟨Bk', s', neg, Ss, r, rs'', neg'', ds'', runK', g, na, g', na'', hPm, hPm', hmono⟩ := gkey_pairGK cn rn d ck hGk
  have e₁ : s' = s := Except.ok.inj ((runK' (Bk + Bk') (by omega)).1.symm.trans (runK (Bk + Bk') (by omega)).1)
  have e₂ : splitT rs'' neg'' ds'' = splitT rs' neg' ds' :=
    Except.ok.inj ((runK' (Bk + Bk') (by omega)).2.symm.trans (runK (Bk + Bk') (by omega)).2)
  subst s'
  simp only [splitT, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e₂
  obtain ⟨e₃, -, e₅, e₄⟩ := e₂
  have e₆ := list_inj e₃
  have e₇ := list_inj e₄
  subst neg'' rs'' ds''
  obtain ⟨rk₂, rfl⟩ := atoms_of ok'.hrs
  obtain ⟨Ds₂, rfl, -⟩ := ds_of ok'.hds
  have nr₂ : ∀ N', neg' = .map N' → rk₂ = [] := fun N' e => by have := nr' N' e; cases rk₂ <;> simp_all
  have hmode : ∀ md, Mode md → Term.atom md = .atom "force" ∨ Term.atom md = .atom "keep" ∨
      Term.atom md = .atom "reject" := fun md h => by rcases h with rfl | rfl | rfl <;> simp
  obtain ⟨BG, hG'⟩ := hG
  obtain ⟨BV, hGv'⟩ := hGv
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, -⟩ := recursive_group_pkgL cn rn [map, value, key]
  -- The core on a map type of the laws.
  have core := fun {X : List (Term × Term)} (hP : MPartsUP node d X) hI {v : Term} (cv : Canonical v)
      (hv : «arrows_static?/2» v (.tuple #[.integer d, node]) = .ok (.atom "true")) =>
    g_upd_mapUP cn rn d (X := X) hP hI cv hv hs ok' nr₂ na' g na g' hPm hPm' hmono
  -- Updating `term()` with a static value gives no tuple.
  have noTerm : ∀ {k v : Term} {s' : Term} {m : Nat} {md : String}, Mode md →
      Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) k = .ok s' →
      (v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) → ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) (.atom "term") k v (.atom md) (.atom "true") ≠
        .ok (.tuple #[T, R, er]) := by
    intro k v s' m md hmd hk sv T R er run
    rw [upd5_val _ hk (hmode md hmd) sv] at run
    simp [Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
  -- The parts of a map type of the laws.
  have parts : ∀ {X : List (Term × Term)}, map = .map X → MPartsUP node d X ∧
      (∀ Dy, mapLookup X (.atom "dynamic") = some Dy → rmDyn X = [] ∨ ∃ B, ∀ m, B ≤ m →
        (Elixir.Module.Types.Descr.«bare_difference/2» (D m) (.map (rmDyn X)) Dy).bind
          (Elixir.Module.Types.Descr.«empty?/1» (D m)) = .ok (.atom "true")) := by
    intro X e
    subst e
    rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X', Dy, e, hD, cS, cDy, hS, hDy, hI⟩
    · rcases sm with e | ⟨X', e, sX⟩
      · cases e
      · cases e
        exact ⟨Or.inl ⟨sX, cm, hs⟩, fun Dy h => by rw [sX] at h; cases h⟩
    · cases e
      exact ⟨Or.inr ⟨Dy, hD, cS, Or.inr hS, cDy, hDy⟩, fun Dy' h => by
        rw [hD] at h; cases h; exact Or.inr ⟨BG, hI⟩⟩
  rcases gradual_casesGP cn mt₀ cv (hx₀ _ (by simp)) hGv' with ⟨hvs, sv⟩ | ⟨Zv, Dv, rfl, hZ, -, cDv, -, hDv, -⟩
  · -- A static value.
    rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨-, sm⟩ | ⟨X, Dy, rfl, -⟩
    · rcases sm with rfl | ⟨X, rfl, -⟩
      · exact ⟨Bk, fun m hm md hmd _ T R er run => absurd run (noTerm hmd (runK m hm).1 sv)⟩
      obtain ⟨hP, hI⟩ := parts rfl
      obtain ⟨B, h⟩ := core hP hI cv hvs
      refine ⟨Bk + B, fun m hm md hmd hne T R er run => ?_⟩
      rw [upd5_val _ (runK m (by omega)).1 (hmode md hmd) sv] at run
      rw [upd5_val _ (runK m (by omega)).2 (hmode md hmd) sv]
      exact h m (by omega) md hmd hne run
    · obtain ⟨hP, hI⟩ := parts rfl
      obtain ⟨B, h⟩ := core hP hI cv hvs
      refine ⟨Bk + B, fun m hm md hmd hne T R er run => ?_⟩
      rw [upd5_val _ (runK m (by omega)).1 (hmode md hmd) sv] at run
      rw [upd5_val _ (runK m (by omega)).2 (hmode md hmd) sv]
      exact h m (by omega) md hmd hne run
  · -- A gradual value: its dynamic part updates the map type made dynamic.
    have sDv := (arrows_static_tda cn mt₀ d hDv cDv (hashD_of_lookup (hx₀ _ (by simp)) hZ)).2
    have gmap : ∀ {X : List (Term × Term)}, map = .map X →
        ∃ B, ∀ m, B ≤ m → ∀ md, Mode md → Elixir.Module.Types.Descr.«empty?/1» (D m) (.map Zv) =
          .ok (.atom "false") → ∀ {T R er : Term},
          Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key (.map Zv) (.atom md) (.atom "true") =
            .ok (.tuple #[T, R, er]) →
          ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) (upper key) (.map Zv) (.atom md)
              (.atom "true") = .ok (.tuple #[T₂, R₂, er₂]) ∧
            Elixir.Module.Types.Descr.«subtype?/2» (D m) T T₂ = .ok (.atom "true") ∧
            Elixir.Module.Types.Descr.«subtype?/2» (D m) R R₂ = .ok (.atom "true") := by
      intro X eX
      obtain ⟨hP, -⟩ := parts eX
      -- The map type made dynamic, and its static part.
      obtain ⟨cU, hU, cR, hR⟩ : Canonical (upper (.map X)) ∧
          «arrows_static?/2» (upper (.map X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") ∧
          Canonical (.map (rmDyn X)) ∧ (rmDyn X = [] ∨
            «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
              .ok (.atom "true")) := by
        rcases hP with ⟨sX, cX, hXs⟩ | ⟨Dy, hD, cS, hS, cDy, hDy⟩
        · rw [upper_static sX, rmDyn_static sX]; exact ⟨cX, hXs, cX, Or.inr hXs⟩
        · rw [upper_dyn hD]; exact ⟨cDy, hDy, cS, hS⟩
      have hD' : mapLookup (dynG X) (.atom "dynamic") = some (upper (.map X)) := by simp [dynG, mapLookup, upper]
      have e0 : rmDyn (dynG X) = [] := by simp [dynG, rmDyn]
      have hP' : MPartsUP node d (dynG X) :=
        Or.inr ⟨_, hD', by rw [e0]; exact canon_nilGP, Or.inl e0, cU, hU⟩
      obtain ⟨B, h⟩ := core hP' (fun _ _ => Or.inl e0) cDv hDv
      obtain ⟨Nd₁, L₁, N₁, mt₁, hx₁, pkL₁⟩ := recursive_group_pkgL cn rn [.map (rmDyn X)]
      obtain ⟨KJ, plJ⟩ := pkL₁ (d + 1)
      have tS : TDA Nd₁ L₁ N₁ (d + 1 + 1) (.map (rmDyn X)) := by
        rcases hR with e | hR
        · rw [e]; exact tda_map descrC_nil hashD_none
        · exact (arrows_static_tda cn mt₁ (d + 1) hR cR (hx₁ _ (by simp))).1
      refine ⟨Bk + B + KJ, fun m hm md hmd hne T R er run => ?_⟩
      obtain ⟨b, mo⟩ := map_onlyGP plJ tS (m := m) (by omega)
      cases b
      · rw [upd5_gval_bad X (runK m (by omega)).1 (hmode md hmd) hZ mo] at run; cases run
      rw [upd5_gval X (runK m (by omega)).1 (hmode md hmd) hZ mo] at run
      rw [upd5_gval X (runK m (by omega)).2 (hmode md hmd) hZ mo]
      rw [empty_gval hZ sDv m] at hne
      exact h m (by omega) md hmd hne run
    rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨-, sm⟩ | ⟨X, Dy, rfl, -⟩
    · rcases sm with rfl | ⟨X, rfl, -⟩
      · refine ⟨Bk, fun m hm md hmd _ T R er run => ?_⟩
        exfalso
        have rk' : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok s := (runK m hm).1
        unfold Elixir.Module.Types.Descr.«map_update/5» at run
        rw [Elixir.Module.Types.Descr.«map_gradual/1».eq_def] at run
        rcases hmd with rfl | rfl | rfl <;>
          simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», Lynx.Term.getMapKeys_single,
            hZ, Elixir.Module.Types.Descr.«map_update_unchecked/4», rk'] at run
      · exact gmap rfl
    · exact gmap rfl

end Elixir.STTDescrProofsTest.Nest
