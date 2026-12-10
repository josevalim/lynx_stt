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

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_gradual_upper` for every recursive group and every mode (`g_update_gradual_upperUL`): `:force` reads
the puts of the second deep invariant of `map_put_gradual_upper` (`g_update_gradual_upper_forceUL`), `:keep` and
`:reject` are `g_update_gradual_upper_krUK`. -/

/-- The forced updates returning the old values at two splits into a static map type: the upper bound of the first is a
subtype of the second. -/
theorem g_supd_upper2_rtUL {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {B : List (Term × Term)} {v : Term} (cB : Canonical (.map B))
    (hB : «arrows_static?/2» (.map B) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (cv : Canonical v) (hv : «arrows_static?/2» v (.tuple #[.integer d, node]) = .ok (.atom "true"))
    {s₁ neg₁ : Term} {r₁ : Nat} {P₁ : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (g₁ : GDnf s₁ neg₁ r₁ P₁) (na₁ : ∀ N', neg₁ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    {s₂ neg₂ : Term} {r₂ : Nat} {P₂ : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (g₂ : GDnf s₂ neg₂ r₂ P₂) (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hPm₁ : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
      P₁ den M₁ v w → P₁ den M₂ v w)
    (hPm₂ : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
      P₂ den M₁ v w → P₂ den M₂ v w)
    (hmono : ∀ {V : Type} (den : Term → V → Prop) M v w, P₁ den M v w → P₂ den M v w)
    (f₁ : FiveUL s₁) (f₂ : FiveUL s₂) :
    ∃ Bd, ∀ m, Bd ≤ m → ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₁ (forceOp v) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧ ∀ {T' R' er' : Term},
        Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₂ (forceOp v) (.atom "true") =
          .ok (.tuple #[T', R', er']) →
        Elixir.Module.Types.Descr.«subtype?/2» (D m) u R' = .ok (.atom "true") := by
  have e0 : rmDyn [(Term.atom "dynamic", Term.map B)] = [] := by simp [rmDyn]
  obtain ⟨B₀, rS₁, rd₁, rS₂, rd₂, -, runD₁, -, runD₂, Nd, L, N, J, Sd₁, fs₁, Sd₂, fs₂, hJ, mt, -, po⟩ :=
    g_gput_setup2GK (X := [(.atom "dynamic", .map B)]) cn rn d (by rw [e0]; exact canon_nilGP) cB cv (Or.inl e0) hB
      (Or.inl e0) hv g₁ na₁ g₂ na₂ hPm₁ hPm₂ hmono []
  obtain ⟨KJ, plJ⟩ := po.one.pkL J
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, -, -, -, -, mono, fT, fN, inF, sub, cg, ops, lift, -⟩ := po.one.lev (J + 1) 1
  have sB : mapLookup B (.atom "dynamic") = none := by
    rcases po.one.shD with e | ⟨B', e, h⟩
    · cases e
    · cases e; exact h
  refine ⟨B₀ + KJ + Kl + K + 2, fun m hm {T R er} run => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  obtain ⟨Yd₁, fd₁, e₁, rfl, tY₁, sY₁⟩ := g_supd_rtUL sB f₁ po.one.dd (runD₁ (k + 2) (by omega)) run
  refine ⟨.map Yd₁, ub_staticGP (Or.inr ⟨Yd₁, rfl, sY₁⟩) _, fun {T' R' er'} run₂ => ?_⟩
  obtain ⟨Yd₂, fd₂, e₂, rfl, tY₂, -⟩ := g_supd_rtUL sB f₂ po.two.dd (runD₂ (k + 2) (by omega)) run₂
  exact subT_trueGK plJ sp mono fT fN inF sub cg ops lift (sub (inF tY₁)) (sub (inF tY₂)) (by omega) fun w hw =>
    (lift tY₂ w).mp (po.inD Yd₁ fd₁ Yd₂ fd₂ e₁ e₂ w ((lift tY₁ w).mpr hw))

/-- The gradual forced update returning the old values at a first split and the static one at a second split on the
dynamic part, at the call depths of a second deep invariant covering the puts and extra static map types, whose
`map_only?/1` runs. -/
theorem g_gupd_upper2_run_rtUL {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {X : List (Term × Term)} {Dy v : Term} (hD : mapLookup X (.atom "dynamic") = some Dy)
    (cS : Canonical (.map (rmDyn X))) (cDy : Canonical Dy) (cv : Canonical v)
    (hS : rmDyn X = [] ∨
      «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hDy : «arrows_static?/2» Dy (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hI : rmDyn X = [] ∨ ∃ B, ∀ m, B ≤ m → (Elixir.Module.Types.Descr.«bare_difference/2» (D m) (.map (rmDyn X)) Dy).bind
      (Elixir.Module.Types.Descr.«empty?/1» (D m)) = .ok (.atom "true"))
    (hv : «arrows_static?/2» v (.tuple #[.integer d, node]) = .ok (.atom "true"))
    {s₁ neg₁ : Term} {r₁ : Nat} {P₁ : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (g₁ : GDnf s₁ neg₁ r₁ P₁) (na₁ : ∀ N', neg₁ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    {s₂ neg₂ : Term} {r₂ : Nat} {P₂ : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (g₂ : GDnf s₂ neg₂ r₂ P₂) (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hPm₁ : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
      P₁ den M₁ v w → P₁ den M₂ v w)
    (hPm₂ : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
      P₂ den M₁ v w → P₂ den M₂ v w)
    (hmono : ∀ {V : Type} (den : Term → V → Prop) M v w, P₁ den M v w → P₂ den M v w)
    (extra : List (List (Term × Term))) (cE : ∀ A ∈ extra, Canonical (.map A))
    (hE : ∀ A ∈ extra, «arrows_static?/2» (.map A) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true")) (f₁ : FiveUL s₁) (f₂ : FiveUL s₂) :
    ∃ B, ∀ m, B ≤ m → (∀ A ∈ extra, ∃ b : Bool, Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map A) =
        .ok (boolAtom b)) ∧
      ∀ {T R er : Term}, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s₁ (forceOp v)
        (.atom "true") = .ok (.tuple #[T, R, er]) →
      ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧ ∀ B, Dy = .map B → ∀ {T' R' er' : Term},
        Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₂ (forceOp v) (.atom "true") =
          .ok (.tuple #[T', R', er']) →
        Elixir.Module.Types.Descr.«subtype?/2» (D m) u R' = .ok (.atom "true") := by
  obtain ⟨B₀, rS₁, rd₁, rS₂, rd₂, runS₁, runD₁, -, runD₂, Nd, L, N, J, Sd₁, fs₁, Sd₂, fs₂, hJ, mt, hxE, po⟩ :=
    g_gput_setup2GK cn rn d cS cDy cv hS hDy hI hv g₁ na₁ g₂ na₂ hPm₁ hPm₂ hmono (extra.map Term.map)
  obtain ⟨KJ, plJ⟩ := po.one.pkL J
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, -, -, -, -, mono, fT, fN, inF, sub, cg, ops, lift, -⟩ := po.one.lev (J + 1) 1
  refine ⟨B₀ + KJ + Kl + K + 3, fun m hm => ⟨fun A mA => ?_, fun {T R er} run => ?_⟩⟩
  · have tA := (arrows_static_tda cn mt (d + 1) (hE A mA) (cE A mA) (hxE _ (List.mem_map_of_mem mA))).1
    exact map_onlyGP plJ (tda_mono (by omega) tA) (m := m) (by omega)
  · exact g_gupd_upper2_rtUL plJ sp mono fT fN inF sub cg ops lift hD po.one.tD po.one.shD po.one.eS po.one.tSd
      po.one.sSd po.one.dd po.two.dd po.inD f₁ f₂ (m := m) (by omega) (runS₁ m (by omega)) (runD₁ m (by omega))
      (runD₂ m (by omega)) run

/-- `map_update_gradual_upper` for `:force`, for every recursive group. -/
theorem g_update_gradual_upper_forceUL {node : Term} (cn : Canonical node)
    (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key value : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (hGv : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) value (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∀ {T R er T' R' er' : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key value (.atom "force") (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      Elixir.Module.Types.Descr.«map_update/5» (D m) (upper map) (upper key) (upper value) (.atom "force")
        (.atom "true") = .ok (.tuple #[T', R', er']) →
      ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) u R' = .ok (.atom "true") := by
  obtain ⟨Bk, s, neg, Ss, r, rs', neg', ds', runK, g, na, g', na', hPm, hPm', hmono⟩ := gkey_pairGK cn rn d ck hGk
  obtain ⟨Bk', s', rs₀, neg₀, ds₀, runK', hs', -⟩ := gkey_gformUK cn rn d ck hGk
  have f₁ : FiveUL s := by
    have e : s = s' := Except.ok.inj ((runK (Bk + Bk') (by omega)).1.symm.trans (runK' (Bk + Bk') (by omega)).1)
    rw [e]; exact five_gformUL hs'
  have f₂ := five_splitTUL rs' neg' ds'
  obtain ⟨BG, hG'⟩ := hG
  obtain ⟨BV, hGv'⟩ := hGv
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, -⟩ := recursive_group_pkgL cn rn [map, value, key]
  have noTerm : ∀ {k v : Term} {s' : Term} {m : Nat},
      Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) k = .ok s' →
      (v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) → ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) (.atom "term") k v (.atom "force") (.atom "true") ≠
        .ok (.tuple #[T, R, er]) := by
    intro k v s' m hk sv T R er run
    rw [upd5_val _ hk (Or.inl rfl) sv] at run
    simp [Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
  rcases gradual_casesGP cn mt₀ cv (hx₀ _ (by simp)) hGv' with ⟨hvs, sv⟩ | ⟨Zv, Dv, rfl, hZ, -, cDv, -, hDv, -⟩
  · have uv : upper value = value := by
      rcases sv with rfl | ⟨Z, rfl, sZ⟩
      · rfl
      · exact upper_static sZ
    rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, hI⟩
    · rcases sm with rfl | ⟨X, rfl, sX⟩
      · exact ⟨Bk, fun m hm {T R er T' R' er'} run _ => absurd run (noTerm (runK m hm).1 sv)⟩
      obtain ⟨Bd, h⟩ := g_supd_upper2_rtUL cn rn d cm hs cv hvs g na g' na' hPm hPm' hmono f₁ f₂
      refine ⟨Bk + Bd, fun m hm {T R er T' R' er'} run runU => ?_⟩
      rw [upd5_val _ (runK m (by omega)).1 (Or.inl rfl) sv] at run
      rw [upper_static sX, uv, upd5_val _ (runK m (by omega)).2 (Or.inl rfl) sv] at runU
      obtain ⟨u, hu, hsub⟩ := h m (by omega) run
      exact ⟨u, hu, hsub runU⟩
    · have shD := (arrows_static_tda cn mt₀ (d + 1) hDy cDy (hashD_of_lookup (hx₀ _ (by simp)) hD)).2
      rcases shD with rfl | ⟨U, rfl, sU⟩
      · exact ⟨Bk, fun m hm T R er T' R' er' _ runU => by
          rw [upper_dyn hD, uv] at runU
          exact (noTerm (runK m hm).2 sv runU).elim⟩
      obtain ⟨B, h⟩ := g_gupd_upper2_run_rtUL cn rn d hD cS cDy cv (Or.inr hS) hDy (Or.inr ⟨BG, hI⟩) hvs g na g' na'
        hPm hPm' hmono [] (by simp) (by simp) f₁ f₂
      refine ⟨Bk + B, fun m hm {T R er T' R' er'} run runU => ?_⟩
      rw [upd5_val _ (runK m (by omega)).1 (Or.inl rfl) sv] at run
      rw [upper_dyn hD, uv, upd5_val _ (runK m (by omega)).2 (Or.inl rfl) sv] at runU
      obtain ⟨u, hu, hsub⟩ := (h m (by omega)).2 run
      exact ⟨u, hu, hsub U rfl runU⟩
  -- A gradual value: its dynamic part updates the type holding the map type's upper bound as dynamic part.
  have svD := (arrows_static_tda cn mt₀ d hDv cDv (hashD_of_lookup (hx₀ _ (by simp)) hZ)).2
  have uv : upper (.map Zv) = Dv := upper_dyn hZ
  have main : ∀ {X : List (Term × Term)}, Canonical (.map (rmDyn X)) →
      «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      Canonical (upper (.map X)) →
      «arrows_static?/2» (upper (.map X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      (upper (.map X) = .atom "term" ∨ ∃ B, upper (.map X) = .map B ∧ mapLookup B (.atom "dynamic") = none) →
      ∃ B, ∀ m, B ≤ m → ∀ {T R er T' R' er' : Term},
        Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key (.map Zv) (.atom "force") (.atom "true") =
          .ok (.tuple #[T, R, er]) →
        Elixir.Module.Types.Descr.«map_update/5» (D m) (upper (.map X)) (upper key) Dv (.atom "force")
          (.atom "true") = .ok (.tuple #[T', R', er']) →
        ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
          Elixir.Module.Types.Descr.«subtype?/2» (D m) u R' = .ok (.atom "true") := by
    intro X cS hS cY hY shY
    have hD' : mapLookup (dynG X) (.atom "dynamic") = some (upper (.map X)) := by simp [dynG, mapLookup, upper]
    have e0 : rmDyn (dynG X) = [] := by simp [dynG, rmDyn]
    have cS' : Canonical (.map (rmDyn (dynG X))) := by rw [e0]; exact canon_nilGP
    obtain ⟨B, h⟩ := g_gupd_upper2_run_rtUL cn rn d hD' cS' cY cDv (Or.inl e0) hY (Or.inl e0) hDv g na g' na'
      hPm hPm' hmono [rmDyn X] (by simpa using cS) (by simpa using hS) f₁ f₂
    refine ⟨Bk + B, fun m hm {T R er T' R' er'} run runU => ?_⟩
    obtain ⟨mos, h'⟩ := h m (by omega)
    obtain ⟨b, mo⟩ := mos (rmDyn X) (by simp)
    cases b
    · rw [upd5_gval_bad X (runK m (by omega)).1 (Or.inl rfl) hZ mo] at run; cases run
    rw [upd5_gval X (runK m (by omega)).1 (Or.inl rfl) hZ mo] at run
    obtain ⟨u, hu, hsub⟩ := h' run
    rcases shY with e | ⟨U, e, -⟩
    · rw [e] at runU; exact (noTerm (runK m (by omega)).2 svD runU).elim
    · rw [e, upd5_val _ (runK m (by omega)).2 (Or.inl rfl) svD] at runU
      exact ⟨u, hu, hsub U e runU⟩
  obtain ⟨B, h⟩ : ∃ B, ∀ m, B ≤ m → ∀ {T R er T' R' er' : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key (.map Zv) (.atom "force") (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      Elixir.Module.Types.Descr.«map_update/5» (D m) (upper map) (upper key) Dv (.atom "force")
        (.atom "true") = .ok (.tuple #[T', R', er']) →
      ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) u R' = .ok (.atom "true") := by
    rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, -⟩
    · rcases sm with rfl | ⟨X, rfl, sX⟩
      · exact ⟨Bk, fun m hm T R er T' R' er' _ runU => (noTerm (runK m hm).2 svD runU).elim⟩
      have uX : upper (.map X) = .map X := upper_static sX
      have rX : rmDyn X = X := rmDyn_static sX
      exact main (by rw [rX]; exact cm) (by rw [rX]; exact hs) (by rw [uX]; exact cm) (by rw [uX]; exact hs)
        (by rw [uX]; exact Or.inr ⟨X, rfl, sX⟩)
    · have uX : upper (.map X) = Dy := upper_dyn hD
      have shD := (arrows_static_tda cn mt₀ (d + 1) hDy cDy (hashD_of_lookup (hx₀ _ (by simp)) hD)).2
      exact main cS hS (by rw [uX]; exact cDy) (by rw [uX]; exact hDy) (by rw [uX]; exact shD)
  exact ⟨B, fun m hm {T R er T' R' er'} run runU => h m hm run (by rw [uv] at runU; exact runU)⟩

/-- `map_update_gradual_upper` for every recursive group and every mode. -/
theorem g_update_gradual_upperUL {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key value : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (hGv : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) value (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∀ md, Mode md → Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") →
      ∀ {T R er T' R' er' : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key value (.atom md) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      Elixir.Module.Types.Descr.«map_update/5» (D m) (upper map) (upper key) (upper value) (.atom md)
        (.atom "true") = .ok (.tuple #[T', R', er']) →
      ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) u R' = .ok (.atom "true") := by
  obtain ⟨B₁, h₁⟩ := g_update_gradual_upper_forceUL cn rn d cm ck cv hG hGk hGv
  obtain ⟨B₂, h₂⟩ := g_update_gradual_upper_krUK cn rn d cm ck cv hG hGk hGv
  refine ⟨B₁ + B₂, fun m hm md hmd hne T R er T' R' er' run runU => ?_⟩
  rcases hmd with rfl | rfl | rfl
  · exact h₁ m (by omega) run runU
  · exact h₂ m (by omega) Bool.true hne run runU
  · exact h₂ m (by omega) Bool.false hne run runU

end Elixir.STTDescrProofsTest.Nest
