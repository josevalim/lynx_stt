module

public import Erlang.program
public import RecGroupGUpdUKG

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_gradual_upper` for `:force` on every recursive group (`g_update_gradual_upper_forceUL`). Forcing,
`map_update_static/5` gives the maps of the put whether it returns the old values or not (`static_rt_rel`), so the
forced update reads the puts the second deep invariant of `map_put_gradual_upper` covers (`g_gput_setup2GK`): the
upper bound of the update at the key's split holds the maps of the dynamic put, which the update of the upper bounds
holds. The flags of the two runs may differ, so the update reads the maps of the put's parts, not its result. -/

/-- A gradual update whose dynamic part has no map field gives `:badmap`, for any operation and flag. -/
theorem gupd_nokeyUL {m : Nat} {X : List (Term × Term)} {Dy s op rt : Term}
    (hD : mapLookup X (.atom "dynamic") = some Dy)
    (kD : Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "map") = .ok (boolAtom Bool.false)) :
    Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s op rt = .ok (.atom "badmap") := by
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
  simp only [Erlang.maps.«take/2», hD, equalExact_eq_decide]
  simp [kD, Lynx.Except.andAlso, boolAtom, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-1-/1»]

/-- A static update of a map type without map field gives `:badmap`, for any operation and flag. -/
theorem supd_nokeyUL {m : Nat} {Z : List (Term × Term)} {s op rt : Term} (sZ : mapLookup Z (.atom "dynamic") = none)
    (hb : mapLookup Z (.atom "map") = none) :
    Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map Z) s op rt = .ok (.atom "badmap") := by
  have kD : Elixir.Module.Types.Descr.«descr_key?/2» (.map Z) (.atom "map") = .ok (boolAtom Bool.false) := by
    simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, boolAtom]
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
  simp only [Erlang.maps.«take/2», sZ]
  simp [kD, Lynx.Except.andAlso, boolAtom, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»]

/-- Splits of five lists. -/
def FiveUL (s : Term) : Prop := ∃ a b c d e, s = .tuple #[a, b, c, d, e]

theorem five_splitTUL (rs : List Term) (neg : Term) (ds : List Term) : FiveUL (splitT rs neg ds) :=
  ⟨_, _, _, _, _, rfl⟩

theorem five_gformUL {s : Term} {KP : MKey → Prop} (h : GForm s KP) : FiveUL s := by
  rcases h with ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ <;> exact ⟨_, _, _, _, _, e⟩

/-- Forcing at a split of five lists, `map_update_static/5` returning the old values gives the maps of the run that
does not. -/
theorem rt_mapsUL {k : Nat} {Z s v st₁ st₂ r₂ T Y er f : Term} (hs : FiveUL s)
    (h₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) Z s (forceOp v) (.atom "true") st₁ =
      .ok (.tuple #[T, Y, er, f]))
    (h₂ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) Z s (forceOp v) (.atom "false") st₂ = .ok r₂) :
    ∃ T' er' f', r₂ = .tuple #[T', Y, er', f'] := by
  obtain ⟨a, b, c, d, e, rfl⟩ := hs
  rcases static_rt_rel k Z a b c d e _ st₁ st₂ h₁ h₂ with rfl | ⟨v₁, bd, e₁, f₁, v₂, e₂, f₂, e', rfl⟩
  · exact ⟨T, er, f, rfl⟩
  · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e'
    obtain ⟨-, rfl, -⟩ := e'
    exact ⟨v₂, e₂, f₂, rfl⟩

/-- Forcing at a split of five lists, `map_update_static/5` returning the old values gives `:badmap` only when the run
that does not does. -/
theorem rt_badUL {k : Nat} {Z s v st₁ st₂ r₂ : Term} (hs : FiveUL s)
    (h₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) Z s (forceOp v) (.atom "true") st₁ =
      .ok (.atom "badmap"))
    (h₂ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) Z s (forceOp v) (.atom "false") st₂ = .ok r₂) :
    r₂ = .atom "badmap" := by
  obtain ⟨a, b, c, d, e, rfl⟩ := hs
  rcases static_rt_rel k Z a b c d e _ st₁ st₂ h₁ h₂ with e' | ⟨_, _, _, _, _, _, _, e', -⟩
  · exact e'.symm
  · cases e'

/-- The forced update returning the old values on a static map type at a split, from the static put there: the maps
of the put. -/
theorem g_supd_rtUL {Nd L : List Term} {N J : Nat} {B : List (Term × Term)} (sB : mapLookup B (.atom "dynamic") = none) {Sd v rd s : Term}
    (hs : FiveUL s)
    (dd : rd = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG (.map B) b) ∨ ∃ Yd fd, rd = .tuple #[.map [], .map Yd, .nil, fd] ∧
      TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧
      ∀ w, GDen Nd L N (J + 1) Sd w → GDen Nd L N (J + 1) (.map Yd) w)
    {k : Nat} (hd : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) (.map B) s (forceOp v)
      (.atom "false") (boolAtom st) = .ok rd) {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (k + 2)) (.map B) s (forceOp v) (.atom "true") =
      .ok (.tuple #[T, R, er])) :
    ∃ Yd fd, rd = .tuple #[.map [], .map Yd, .nil, fd] ∧ R = .map Yd ∧ TDA Nd L N (J + 1) (.map Yd) ∧
      mapLookup Yd (.atom "dynamic") = none := by
  obtain ⟨f, h₁⟩ := static_upd_inv sB (m := k + 1) run
  obtain ⟨T', er', f', hrd⟩ := rt_mapsUL hs h₁ (hd Bool.true)
  rcases dd with e | nb | ⟨Yd, fd, e, tY, sY, -⟩
  · rw [e] at hrd; cases hrd
  · have hb : mapLookup B (.atom "map") = none := by
      cases h : mapLookup B (.atom "map") with
      | none => rfl
      | some b => exact absurd (Or.inr ⟨B, rfl, h⟩) (nb b)
    rw [supd_nokeyUL sB hb] at run; cases run
  · rw [e] at hrd
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at hrd
    obtain ⟨-, rfl, -⟩ := hrd
    exact ⟨Yd, fd, e, rfl, tY, sY⟩

section
variable {Nd L : List Term} {N J KJ : Nat} (plJ : GPkgL Nd L N J KJ) {Fn Ty : Term → Prop} {K Kl : Nat}
  (sp : SPkg Fn Nd Ty nodeExp K) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (inF : ∀ {a}, TDA Nd L N (J + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (cg : ∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A))
  (ops : ∀ S i, i < 1 → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (J + 1) x → ∀ w, GDen Nd L N (J + 1) x w ↔ TDen Nd Ty x w)
include plJ sp mono fT fN inF sub cg ops lift

/-- A gradual update returning the old values at a first split, and the static update returning them at a second split
on its dynamic part, whose dynamic puts hold the first's: the upper bound of the first is a subtype of the second. -/
theorem g_gupd_upper2_rtUL {X : List (Term × Term)} {Dy value rS Sd fs rd rd₂ Sd₂ : Term}
    (hD : mapLookup X (.atom "dynamic") = some Dy) (tD : TDA Nd L N (J + 1) Dy)
    (shD : Dy = .atom "term" ∨ ∃ B, Dy = .map B ∧ mapLookup B (.atom "dynamic") = none)
    (eS : StatGP rS Sd fs) (tSd : TDA Nd L N (J + 1) Sd) (sSd : ∃ S, Sd = .map S ∧ mapLookup S (.atom "dynamic") = none)
    (dd : rd = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG Dy b) ∨ ∃ Yd fd, rd = .tuple #[.map [], .map Yd, .nil, fd] ∧
      TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧
      ∀ w, GDen Nd L N (J + 1) Sd w → GDen Nd L N (J + 1) (.map Yd) w)
    (dd₂ : rd₂ = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG Dy b) ∨ ∃ Yd fd, rd₂ = .tuple #[.map [], .map Yd, .nil, fd] ∧
      TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧
      ∀ w, GDen Nd L N (J + 1) Sd₂ w → GDen Nd L N (J + 1) (.map Yd) w)
    (inD : ∀ Yd₁ fd₁ Yd₂ fd₂, rd = .tuple #[.map [], .map Yd₁, .nil, fd₁] → rd₂ = .tuple #[.map [], .map Yd₂, .nil, fd₂] →
      ∀ w, GDen Nd L N (J + 1) (.map Yd₁) w → GDen Nd L N (J + 1) (.map Yd₂) w)
    {s s₂ : Term} (f₁ : FiveUL s) (f₂ : FiveUL s₂) {m : Nat} (hm : KJ + Kl + K + 3 ≤ m)
    (hS : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map (rmDyn X)) s (forceOp value)
      (.atom "false") (boolAtom st) = .ok rS)
    (hd : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy s (forceOp value)
      (.atom "false") (boolAtom st) = .ok rd)
    (hd₂ : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy s₂ (forceOp value)
      (.atom "false") (boolAtom st) = .ok rd₂) {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (forceOp value) (.atom "true") =
      .ok (.tuple #[T, R, er])) :
    ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧ ∀ B, Dy = .map B → ∀ {T' R' er' : Term},
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₂ (forceOp value) (.atom "true") =
        .ok (.tuple #[T', R', er']) →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) u R' = .ok (.atom "true") := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  obtain ⟨bk, kD, hbk⟩ := descr_keyGP shD
  have hasF : ∃ b, MFieldOfKG Dy b := by
    cases bk
    · rw [gupd_nokeyUL hD kD] at run; cases run
    · exact hbk.mp rfl
  have noF : ∀ {P : Prop}, (∀ b, ¬MFieldOfKG Dy b) → P := fun nb => by
    obtain ⟨b, hb⟩ := hasF; exact absurd hb (nb b)
  -- The dynamic update gives the maps of the dynamic put.
  have hdyn : ∀ Td Yd ed fd, Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 1 + 1)) Dy s (forceOp value)
      (.atom "true") (.atom "false") = .ok (.tuple #[Td, Yd, ed, fd]) →
      ∃ Y', Yd = .map Y' ∧ mapLookup Y' (.atom "dynamic") = none := by
    intro Td Yd ed fd h
    obtain ⟨T', e', f', hrd⟩ := rt_mapsUL f₁ h (hd Bool.false)
    rcases dd with e | nb | ⟨Yd₀, fd₀, e, -, sY, -⟩
    · rw [e] at hrd; cases hrd
    · exact noF nb
    · rw [e] at hrd
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at hrd
      obtain ⟨-, rfl, -⟩ := hrd
      exact ⟨Yd₀, rfl, sY⟩
  obtain ⟨Yd', res, sd, ⟨Td, ed, fd₁, hdy⟩, -, hres, hsd, hR⟩ := grad_upd_inv (m := k + 1) hD hdyn run
  obtain ⟨T', e', f', hrd⟩ := rt_mapsUL f₁ hdy (hd Bool.false)
  rcases dd with e | nb | ⟨Yd, fd, e, tYd, sYd, -, incl⟩
  · rw [e] at hrd; cases hrd
  · exact noF nb
  have eY : Yd' = Yd := by
    rw [e] at hrd
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.map.injEq] at hrd
    exact hrd.2.1.symm
  subst eY
  -- The static update gives the maps of the static put.
  have esd : sd = Sd := by
    rcases hsd with ⟨rfl, rfl⟩ | ⟨a, e₁, f₁', rfl⟩
    · rcases eS with ⟨-, rfl, -⟩ | eS
      · rfl
      · have := rt_badUL f₁ hres (hS Bool.true)
        rw [eS] at this; cases this
    · obtain ⟨T'', er'', f'', hrS⟩ := rt_mapsUL f₁ hres (hS Bool.true)
      rcases eS with ⟨e₀, -⟩ | e₀
      · rw [e₀] at hrS; cases hrS
      · rw [e₀] at hrS
        simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at hrS
        exact hrS.2.1.symm
  subst esd
  -- The optimized union of the static update with the dynamic update.
  obtain ⟨S, rfl, sS⟩ := sSd
  have ga : GGT Nd Ty (.map S) := Or.inl ⟨sub (inF tSd), Or.inr ⟨S, rfl, sS⟩⟩
  have e0 : rmDyn [(Term.atom "dynamic", Term.map Yd')] = [] := by simp [rmDyn]
  have gb : GGT Nd Ty (.map [(.atom "dynamic", .map Yd')]) := by
    refine Or.inr ⟨_, .map Yd', rfl, by simp [mapLookup], ?_, sub (inF tYd), fun w h => ?_, Or.inr ⟨Yd', rfl⟩⟩
    · rw [e0]; exact sp.gc.ops.none
    · rw [e0] at h; exact absurd h (gdw_none sp.gc w)
  have loB : lower (.map [(.atom "dynamic", .map Yd')]) = .map [] := by simp [lower, rmDyn]
  have upB : upper (.map [(.atom "dynamic", .map Yd')]) = .map Yd' := by simp [upper, mapLookup]
  obtain ⟨c, rc, gc, ⟨-, uc⟩, -, up⟩ := ggR_opt_union sp mono sub (ops [] 0 (by omega)) (cg 1) (fT 1) ga gb
    (by rw [lower_static sS]; exact inF tSd) (by rw [upper_static sS]; exact inF tSd)
    (by rw [loB]; exact fN 0) (by rw [upB]; exact inF tYd) (m := k + 2) (by omega)
  have rc' : Elixir.Module.Types.Descr.«opt_union/2» (D (k + 2)) (.map S) (.map [(.atom "dynamic", .map Yd')]) =
      .ok c := by
    simpa [Elixir.Module.Types.Descr.«opt_union/2»] using rc
  have eR : R = c := Except.ok.inj (hR.symm.trans rc')
  subst eR
  have semR : ∀ w, TDen Nd Ty (upper R) w → TDen Nd Ty (.map Yd') w := fun w hw => by
    rw [up w, upB, upper_static sS] at hw
    exact hw.elim (fun h => (lift tYd w).mp (incl w ((lift tSd w).mpr h))) id
  refine ⟨upper R, upper_bound_run (GGT.ubGN gc), fun B eB T' R' er' run₂ => ?_⟩
  subst eB
  have sB : mapLookup B (.atom "dynamic") = none := by
    rcases shD with e' | ⟨B', e', h⟩
    · cases e'
    · cases e'; exact h
  obtain ⟨Yd₂, fd₂, e₂, rfl, tY₂, -⟩ := g_supd_rtUL sB f₂ dd₂ hd₂ run₂
  exact subT_trueGK plJ sp mono fT fN inF sub cg ops lift (sub uc) (sub (inF tY₂)) (by omega) fun w hw =>
    (lift tY₂ w).mp (inD Yd' fd Yd₂ fd₂ e e₂ w ((lift tYd w).mpr (semR w hw)))

end

end Elixir.STTDescrProofsTest.Nest
