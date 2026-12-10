module

public import Erlang.program
public import RecGroupFoUPB

@[expose] public section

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
