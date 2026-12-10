module

public import Erlang.program
public import RecGroupGKeyI

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_unchecked/4` forcing a static value on a gradual map type of a group at one call depth, with the
reasons for `:badmap` (`g_gupd_run2GK`), and on a static map type (`g_supd3GK`), which do not depend on the split. -/

section
variable {Nd L : List Term} {N J KJ : Nat} (plJ : GPkgL Nd L N J KJ) {Fn Ty : Term → Prop} {K Kl : Nat}
  (sp : SPkg Fn Nd Ty nodeExp K) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (inF : ∀ {a}, TDA Nd L N (J + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (cg : ∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A))
  (ops : ∀ S i, i < 1 → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (J + 1) x → ∀ w, GDen Nd L N (J + 1) x w ↔ TDen Nd Ty x w)
include plJ sp mono fT fN inF sub cg ops lift

/-- `map_update_unchecked/4` forcing a static value on a gradual map type of a group at one call depth. -/
theorem g_gupd_run2GK {X : List (Term × Term)} {Dy value rS Sd fs rd : Term}
    (hD : mapLookup X (.atom "dynamic") = some Dy) (tS : TDA Nd L N (J + 1) (.map (rmDyn X)))
    (shD : Dy = .atom "term" ∨ ∃ B, Dy = .map B ∧ mapLookup B (.atom "dynamic") = none)
    (eS : StatGP rS Sd fs) (tSd : TDA Nd L N (J + 1) Sd) (sSd : ∃ S, Sd = .map S ∧ mapLookup S (.atom "dynamic") = none)
    (dd : rd = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG Dy b) ∨ ∃ Yd fd, rd = .tuple #[.map [], .map Yd, .nil, fd] ∧
      TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧
      ∀ w, GDen Nd L N (J + 1) Sd w → GDen Nd L N (J + 1) (.map Yd) w)
    {s : Term} {m : Nat} (hm : KJ + Kl + 2 ≤ m)
    (hS : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map (rmDyn X)) s (forceOp value)
      (.atom "false") (boolAtom st) = .ok rS)
    (hd : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy s (forceOp value)
      (.atom "false") (boolAtom st) = .ok rd) :
    ∃ (bS : Bool) (res : Term), Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (boolAtom bS) ∧
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (forceOp value) (.atom "false") = .ok res ∧
      ((res = .atom "badmap" ∧ (bS = Bool.false ∨ (∀ b, ¬MFieldOfKG Dy b) ∨ rd = .atom "badmap")) ∨
        bS = Bool.true ∧ (∃ b, MFieldOfKG Dy b) ∧ ∃ Yd fd, rd = .tuple #[.map [], .map Yd, .nil, fd] ∧
          (((fd = .atom "false" ∨ fd = .atom "nil") ∧ res = .tuple #[.atom "error", .nil]) ∨
            ¬(fd = .atom "false" ∨ fd = .atom "nil") ∧ ∃ c, res = .tuple #[.map [(.atom "dynamic", .map [])], c, .nil] ∧
              GGT Nd Ty c ∧ F 1 (lower c) ∧ F 1 (upper c) ∧
              (∀ w, TDen Nd Ty (lower c) w ↔ TDen Nd Ty Sd w) ∧
              ∀ w, TDen Nd Ty (upper c) w ↔ TDen Nd Ty (.map Yd) w)) := by
  obtain ⟨bS, mo⟩ := map_onlyGP plJ tS (m := m) (by omega)
  obtain ⟨bk, kD, hbk⟩ := descr_keyGP shD
  by_cases bad : bS = Bool.false ∨ bk = Bool.false
  · refine ⟨bS, _, mo, gupd_badGP hD mo kD bad, Or.inl ⟨rfl, bad.imp id fun e => Or.inl fun b hb => ?_⟩⟩
    rw [e] at hbk
    exact absurd (hbk.mpr ⟨b, hb⟩) (by simp)
  obtain ⟨rfl, rfl⟩ : bS = Bool.true ∧ bk = Bool.true := by
    cases bS <;> cases bk <;> simp_all
  have mo' : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (.atom "true") := mo
  have kD' : Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "map") = .ok (.atom "true") := kD
  have hSt : Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map (rmDyn X)) s (forceOp value)
      (.atom "false") (.atom "true") = .ok rS := hS Bool.true
  have hdf : Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy s (forceOp value)
      (.atom "false") (.atom "false") = .ok rd := hd Bool.false
  rcases dd with rfl | nb | ⟨Yd, fd, rfl, tYd, sYd, eYd, incl⟩
  · exact ⟨_, _, mo, gupd_badDGP hD mo' kD' hdf, Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩⟩
  · exact absurd (hbk.mp rfl) fun ⟨b, hb⟩ => nb b hb
  by_cases fe : fd = .atom "false" ∨ fd = .atom "nil"
  · exact ⟨_, _, mo, gupd_errGP hD mo' kD' hSt eS hdf fe,
      Or.inr ⟨rfl, hbk.mp rfl, Yd, fd, rfl, Or.inl ⟨fe, rfl⟩⟩⟩
  -- The optimized union of the static put with the dynamic put.
  obtain ⟨S, rfl, sS⟩ := sSd
  have ga : GGT Nd Ty (.map S) := Or.inl ⟨sub (inF tSd), Or.inr ⟨S, rfl, sS⟩⟩
  have e0 : rmDyn [(Term.atom "dynamic", Term.map Yd)] = [] := by simp [rmDyn]
  have gb : GGT Nd Ty (.map [(.atom "dynamic", .map Yd)]) := by
    refine Or.inr ⟨_, .map Yd, rfl, by simp [mapLookup], ?_, sub (inF tYd), fun w h => ?_, Or.inr ⟨Yd, rfl⟩⟩
    · rw [e0]; exact sp.gc.ops.none
    · rw [e0] at h; exact absurd h (gdw_none sp.gc w)
  have loB : lower (.map [(.atom "dynamic", .map Yd)]) = .map [] := by simp [lower, rmDyn]
  have upB : upper (.map [(.atom "dynamic", .map Yd)]) = .map Yd := by simp [upper, mapLookup]
  obtain ⟨c, rc, gc, ⟨lc, uc⟩, lo, up⟩ := ggR_opt_union sp mono sub (ops [] 0 (by omega)) (cg 1) (fT 1) ga gb
    (by rw [lower_static sS]; exact inF tSd) (by rw [upper_static sS]; exact inF tSd)
    (by rw [loB]; exact fN 0) (by rw [upB]; exact inF tYd) (m := m) (by omega)
  have rc' : Elixir.Module.Types.Descr.«opt_union/2» (D m) (.map S) (.map [(.atom "dynamic", .map Yd)]) = .ok c := by
    simpa [Elixir.Module.Types.Descr.«opt_union/2»] using rc
  refine ⟨_, _, mo, gupd_okGP hD mo' kD' hSt eS hdf fe sYd rc', Or.inr ⟨rfl, hbk.mp rfl, Yd, fd, rfl,
    Or.inr ⟨fe, c, rfl, gc, lc, uc, fun w => ?_, fun w => ?_⟩⟩⟩
  · rw [lo w, loB, lower_static sS]
    exact ⟨fun h => h.resolve_right (gdw_none sp.gc w), Or.inl⟩
  · rw [up w, upB, upper_static sS]
    exact ⟨fun h => h.elim (fun h => (lift tYd w).mp (incl w ((lift tSd w).mpr h))) id, Or.inr⟩

/-- The static update of a static map type at a split, with the reasons for `:badmap`. -/
theorem g_supd3GK {B : List (Term × Term)} (tD : TDA Nd L N (J + 1) (.map B))
    (sB : mapLookup B (.atom "dynamic") = none) {value rd s : Term} {m : Nat} (hm : KJ + Kl + K + 2 ≤ m)
    (dd : rd = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG (.map B) b) ∨ ∃ Yd fd, rd = .tuple #[.map [], .map Yd, .nil, fd] ∧
      TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧ True)
    (hd : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map B) s (forceOp value)
      (.atom "false") (boolAtom st) = .ok rd) :
    ∃ r, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s (forceOp value) (.atom "false") = .ok r ∧
      ((r = .atom "badmap" ∧ (Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map B) = .ok (.atom "false") ∨
          mapLookup B (.atom "map") = none ∨ rd = .atom "badmap")) ∨
        Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map B) = .ok (.atom "true") ∧
        (∃ b, mapLookup B (.atom "map") = some b) ∧ ∃ Yd fd, rd = .tuple #[.map [], .map Yd, .nil, fd] ∧ TDA Nd L N (J + 1) (.map Yd) ∧
        mapLookup Yd (.atom "dynamic") = none ∧ ((((fd = .atom "false" ∨ fd = .atom "nil") ∧
          ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧ r = .tuple #[.atom "error", .nil]) ∨
          r = .tuple #[.map [], .map Yd, .nil])) := by
  obtain ⟨bB, moB⟩ := map_onlyGP plJ tD (m := m) (by omega)
  cases hb : mapLookup B (.atom "map") with
  | none =>
    have kD : Elixir.Module.Types.Descr.«descr_key?/2» (.map B) (.atom "map") = .ok (boolAtom Bool.false) := by
      simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, boolAtom]
    exact ⟨_, supd_badGP sB moB kD (Or.inr rfl), Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩⟩
  | some b =>
    have kD : Elixir.Module.Types.Descr.«descr_key?/2» (.map B) (.atom "map") = .ok (.atom "true") := by
      simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb]
    cases bB
    · exact ⟨_, supd_badGP (bk := Bool.true) sB moB kD (Or.inl rfl), Or.inl ⟨rfl, Or.inl moB⟩⟩
    have moB' : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map B) = .ok (.atom "true") := moB
    have hdt := hd Bool.true
    rcases dd with rfl | nb | ⟨Yd, fd, rfl, tYd, sYd, eYd, -⟩
    · exact ⟨_, supd_badSGP sB moB' kD hdt, Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩⟩
    · exact absurd (Or.inr ⟨B, rfl, hb⟩) (nb b)
    by_cases fe : fd = .atom "false" ∨ fd = .atom "nil"
    · exact ⟨_, supd_errGP sB moB' kD hdt fe, Or.inr ⟨moB', ⟨b, rfl⟩, Yd, fd, rfl, tYd, sYd, Or.inl ⟨⟨fe, eYd fe⟩, rfl⟩⟩⟩
    · exact ⟨_, supd_okGP sB moB' kD hdt fe, Or.inr ⟨moB', ⟨b, rfl⟩, Yd, fd, rfl, tYd, sYd, Or.inr rfl⟩⟩

end

end Elixir.STTDescrProofsTest.Nest
