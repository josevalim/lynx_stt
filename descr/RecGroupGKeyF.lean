module

public import Erlang.program
public import RecGroupGKeyE

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The upper bound of a gradual put at one split of keys is a subtype of the static put at a second split into the
dynamic part, when the dynamic update at the first split holds values of the one at the second
(`g_gupd_upper2GK`). -/

section
variable {Nd L : List Term} {N J KJ : Nat} (plJ : GPkgL Nd L N J KJ) {Fn Ty : Term → Prop} {K Kl : Nat}
  (sp : SPkg Fn Nd Ty nodeExp K) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (inF : ∀ {a}, TDA Nd L N (J + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (cg : ∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A))
  (ops : ∀ S i, i < 1 → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (J + 1) x → ∀ w, GDen Nd L N (J + 1) x w ↔ TDen Nd Ty x w)
include plJ sp mono fT fN inF sub cg ops lift

theorem subT_trueGK {a b : Term} (ha : Ty a) (hb : Ty b) {m : Nat} (hm : K ≤ m) (h : TSub Nd Ty a b) :
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true") := by
  rw [sub2_eq, g_sub3T sp ha hb hm, bp_true.mpr h]
  rfl

/-- The static update of the dynamic part at a second split: `:badmap`, an error with no value, or the put. -/
theorem g_supd2GK {B : List (Term × Term)} (tD : TDA Nd L N (J + 1) (.map B))
    (sB : mapLookup B (.atom "dynamic") = none) {value rd s : Term} {m : Nat} (hm : KJ + Kl + K + 2 ≤ m)
    (dd : rd = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG (.map B) b) ∨ ∃ Yd fd, rd = .tuple #[.map [], .map Yd, .nil, fd] ∧
      TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧ True)
    (hd : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map B) s (forceOp value)
      (.atom "false") (boolAtom st) = .ok rd) :
    ∃ r, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s (forceOp value) (.atom "false") = .ok r ∧
      (r = .atom "badmap" ∨ ∃ Yd fd, rd = .tuple #[.map [], .map Yd, .nil, fd] ∧ TDA Nd L N (J + 1) (.map Yd) ∧
        mapLookup Yd (.atom "dynamic") = none ∧ ((((fd = .atom "false" ∨ fd = .atom "nil") ∧ ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧
          r = .tuple #[.atom "error", .nil]) ∨ r = .tuple #[.map [], .map Yd, .nil])) := by
  obtain ⟨bB, moB⟩ := map_onlyGP plJ tD (m := m) (by omega)
  cases hb : mapLookup B (.atom "map") with
  | none =>
    have kD : Elixir.Module.Types.Descr.«descr_key?/2» (.map B) (.atom "map") = .ok (boolAtom Bool.false) := by
      simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, boolAtom]
    exact ⟨_, supd_badGP sB moB kD (Or.inr rfl), Or.inl rfl⟩
  | some b =>
    have kD : Elixir.Module.Types.Descr.«descr_key?/2» (.map B) (.atom "map") = .ok (.atom "true") := by
      simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb]
    cases bB
    · exact ⟨_, supd_badGP (bk := Bool.true) sB moB kD (Or.inl rfl), Or.inl rfl⟩
    have moB' : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map B) = .ok (.atom "true") := moB
    have hdt := hd Bool.true
    rcases dd with rfl | nb | ⟨Yd, fd, rfl, tYd, sYd, eYd, -⟩
    · exact ⟨_, supd_badSGP sB moB' kD hdt, Or.inl rfl⟩
    · exact absurd (Or.inr ⟨B, rfl, hb⟩) (nb b)
    by_cases fe : fd = .atom "false" ∨ fd = .atom "nil"
    · exact ⟨_, supd_errGP sB moB' kD hdt fe, Or.inr ⟨Yd, fd, rfl, tYd, sYd, Or.inl ⟨⟨fe, eYd fe⟩, rfl⟩⟩⟩
    · exact ⟨_, supd_okGP sB moB' kD hdt fe, Or.inr ⟨Yd, fd, rfl, tYd, sYd, Or.inr rfl⟩⟩

/-- A gradual update at a first split, and the static update at a second split on its dynamic part, whose dynamic
update holds the first's: the upper bound of the gradual put is a subtype of the static put. -/
theorem g_gupd_upper2GK {X : List (Term × Term)} {Dy value rS Sd fs rd rd₂ Sd₂ : Term}
    (hD : mapLookup X (.atom "dynamic") = some Dy) (tS : TDA Nd L N (J + 1) (.map (rmDyn X)))
    (tD : TDA Nd L N (J + 1) Dy)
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
    {s s₂ : Term} {m : Nat} (hm : KJ + Kl + K + 2 ≤ m)
    (hS : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map (rmDyn X)) s (forceOp value)
      (.atom "false") (boolAtom st) = .ok rS)
    (hd : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy s (forceOp value)
      (.atom "false") (boolAtom st) = .ok rd)
    (hd₂ : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy s₂ (forceOp value)
      (.atom "false") (boolAtom st) = .ok rd₂) :
    ∃ res, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (forceOp value) (.atom "false") =
        .ok res ∧
      (res = .atom "badmap" ∨ ∃ R u, putRes res = .ok (.tuple #[.atom "ok", R]) ∧
        Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
        ∀ B, Dy = .map B → ∃ r, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₂ (forceOp value)
          (.atom "false") = .ok r ∧ (r = .atom "badmap" ∨ ∃ Y, putRes r = .ok (.tuple #[.atom "ok", Y]) ∧
            Elixir.Module.Types.Descr.«subtype?/2» (D m) u Y = .ok (.atom "true"))) := by
  obtain ⟨bS, res, mo, run, cs⟩ := g_gupd_runGP plJ sp mono fT fN inF sub cg ops lift hD tS shD eS tSd sSd dd
    (m := m) (by omega) hS hd
  rcases cs with rfl | ⟨rfl, hbD, Yd, fd, erd, hres⟩
  · exact ⟨_, run, Or.inl rfl⟩
  have nn : ∀ w, ¬TDen Nd Ty (.map []) w := fun w => gdw_none sp.gc w
  have tyN : Ty (.map []) := sp.gc.ops.none
  -- The static update at the second split.
  have stat : ∀ B, Dy = .map B → ∃ r, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₂
      (forceOp value) (.atom "false") = .ok r ∧ (r = .atom "badmap" ∨ ∃ Yd₂ fd₂,
        rd₂ = .tuple #[.map [], .map Yd₂, .nil, fd₂] ∧ TDA Nd L N (J + 1) (.map Yd₂) ∧
        mapLookup Yd₂ (.atom "dynamic") = none ∧ ((((fd₂ = .atom "false" ∨ fd₂ = .atom "nil") ∧ ∀ w, ¬GDen Nd L N (J + 1) (.map Yd₂) w) ∧
          r = .tuple #[.atom "error", .nil]) ∨ r = .tuple #[.map [], .map Yd₂, .nil])) := by
    intro B eB
    subst eB
    have sB : mapLookup B (.atom "dynamic") = none := by
      rcases shD with e | ⟨B', e, h⟩
      · cases e
      · cases e; exact h
    exact g_supd2GK plJ sp mono fT fN inF sub cg ops lift tD sB hm
      (dd₂.imp id (Or.imp id fun ⟨Yd, fd, e, t, sY, em, _⟩ => ⟨Yd, fd, e, t, sY, em, trivial⟩)) hd₂
  have tYd : TDA Nd L N (J + 1) (.map Yd) := by
    rcases dd with e | nb | ⟨Yd', fd', e, tY, -⟩
    · rw [erd] at e; cases e
    · obtain ⟨b, hb⟩ := hbD; exact absurd hb (nb b)
    · rw [erd] at e
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.map.injEq, and_true, true_and] at e
      obtain ⟨rfl, rfl⟩ := e
      exact tY
  -- The right side: from the static update at the second split, given the values of the left side.
  have right : ∀ u, Ty u → (∀ w, TDen Nd Ty u w → GDen Nd L N (J + 1) (.map Yd) w) →
      ∀ B, Dy = .map B → ∃ r, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₂ (forceOp value)
        (.atom "false") = .ok r ∧ (r = .atom "badmap" ∨ ∃ Y, putRes r = .ok (.tuple #[.atom "ok", Y]) ∧
          Elixir.Module.Types.Descr.«subtype?/2» (D m) u Y = .ok (.atom "true")) := by
    intro u tu hu B eB
    obtain ⟨r, rr, h⟩ := stat B eB
    refine ⟨r, rr, ?_⟩
    rcases h with rfl | ⟨Yd₂, fd₂, e₂, tY₂, -, ⟨⟨-, emp⟩, rfl⟩ | rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨.map [], by simp [putRes, pure, Except.pure], subT_trueGK plJ sp mono fT fN inF sub cg ops lift
        tu tyN (by omega) fun w hw => ?_⟩
      exact absurd (inD Yd fd Yd₂ fd₂ erd e₂ w (hu w hw)) (emp w)
    · refine Or.inr ⟨.map Yd₂, by simp [putRes, pure, Except.pure], subT_trueGK plJ sp mono fT fN inF sub cg ops lift
        tu (sub (inF tY₂)) (by omega) fun w hw => ?_⟩
      exact (lift tY₂ w).mp (inD Yd fd Yd₂ fd₂ erd e₂ w (hu w hw))
  rcases hres with ⟨fe, rfl⟩ | ⟨fe, c, rfl, gc, lc, uc, slo, sup⟩
  · -- No dynamic put: the left side is empty.
    refine ⟨_, run, Or.inr ⟨.map [], .map [], by simp [putRes, pure, Except.pure],
      by rw [upper_bound_run (Or.inr ⟨[], rfl, fun Dy h => by simp [mapLookup] at h⟩)]; rfl,
      right _ tyN fun w hw => absurd hw (nn w)⟩⟩
  · refine ⟨_, run, Or.inr ⟨c, upper c, by simp [putRes, pure, Except.pure], upper_bound_run (GGT.ubGN gc),
      right _ (sub uc) fun w hw => (lift tYd w).mpr ((sup w).mp hw)⟩⟩

end

end Elixir.STTDescrProofsTest.Nest
