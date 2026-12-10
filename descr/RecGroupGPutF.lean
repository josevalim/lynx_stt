module

public import Erlang.program
public import RecGroupGPutE

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The law `map_put_upper_static_key` for every recursive group: the upper bound of a put at a static key type into
a gradual map type is the put into the upper bound (`g_put_upper_static_keyGP`). A gradual value is put through the
type holding the map type's upper bound as dynamic part, so both cases put a static value into a gradual map type and
compare its upper bound with the put into the dynamic part (`g_gupd_upperGP`). -/

section
variable {Nd L : List Term} {N J KJ : Nat} (plJ : GPkgL Nd L N J KJ) {Fn Ty : Term → Prop} {K Kl : Nat}
  (sp : SPkg Fn Nd Ty nodeExp K) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (inF : ∀ {a}, TDA Nd L N (J + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (cg : ∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A))
  (ops : ∀ S i, i < 1 → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (J + 1) x → ∀ w, GDen Nd L N (J + 1) x w ↔ TDen Nd Ty x w)
include plJ sp mono fT fN inF sub cg ops lift

/-- A gradual update at one call depth, and the static update on its dynamic part: the upper bound of the gradual
put is the static put. -/
theorem g_gupd_upperGP {X : List (Term × Term)} {Dy value rS Sd fs rd : Term}
    (hD : mapLookup X (.atom "dynamic") = some Dy) (tS : TDA Nd L N (J + 1) (.map (rmDyn X)))
    (tD : TDA Nd L N (J + 1) Dy)
    (shD : Dy = .atom "term" ∨ ∃ B, Dy = .map B ∧ mapLookup B (.atom "dynamic") = none)
    (eS : StatGP rS Sd fs) (tSd : TDA Nd L N (J + 1) Sd) (sSd : ∃ S, Sd = .map S ∧ mapLookup S (.atom "dynamic") = none)
    (dd : rd = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG Dy b) ∨ ∃ Yd fd, rd = .tuple #[.map [], .map Yd, .nil, fd] ∧
      TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧
      ∀ w, GDen Nd L N (J + 1) Sd w → GDen Nd L N (J + 1) (.map Yd) w)
    {s : Term} {m : Nat} (hm : KJ + Kl + K + 2 ≤ m)
    (hS : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map (rmDyn X)) s (forceOp value)
      (.atom "false") (boolAtom st) = .ok rS)
    (hd : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy s (forceOp value)
      (.atom "false") (boolAtom st) = .ok rd) :
    ∃ res, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (forceOp value) (.atom "false") =
        .ok res ∧
      (res = .atom "badmap" ∨ ∃ R u, putRes res = .ok (.tuple #[.atom "ok", R]) ∧
        Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
        ∀ B, Dy = .map B → ∃ r, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s (forceOp value)
          (.atom "false") = .ok r ∧ (r = .atom "badmap" ∨ ∃ Y, putRes r = .ok (.tuple #[.atom "ok", Y]) ∧
            Elixir.Module.Types.Descr.«equal?/2» (D m) u Y = .ok (.atom "true"))) := by
  obtain ⟨bS, res, mo, run, cs⟩ := g_gupd_runGP plJ sp mono fT fN inF sub cg ops lift hD tS shD eS tSd sSd dd
    (m := m) (by omega) hS hd
  rcases cs with rfl | ⟨rfl, hbD, Yd, fd, erd, hres⟩
  · exact ⟨_, run, Or.inl rfl⟩
  -- The static update on the dynamic part.
  have stat : ∀ B, Dy = .map B → ∃ r, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s
      (forceOp value) (.atom "false") = .ok r ∧ (r = .atom "badmap" ∨
        ((fd = .atom "false" ∨ fd = .atom "nil") ∧ r = .tuple #[.atom "error", .nil]) ∨
        (¬(fd = .atom "false" ∨ fd = .atom "nil") ∧ r = .tuple #[.map [], .map Yd, .nil])) := by
    intro B eB
    subst eB
    have sB : mapLookup B (.atom "dynamic") = none := by
      rcases shD with e | ⟨B', e, h⟩
      · cases e
      · cases e; exact h
    obtain ⟨bB, moB⟩ := map_onlyGP plJ tD (m := m) (by omega)
    have kD : Elixir.Module.Types.Descr.«descr_key?/2» (.map B) (.atom "map") = .ok (.atom "true") := by
      obtain ⟨b, hb⟩ := hbD
      rcases hb with ⟨e, -⟩ | ⟨B', e, hb⟩
      · cases e
      · cases e
        simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb]
    cases bB
    · exact ⟨_, supd_badGP (bk := Bool.true) sB moB kD (Or.inl rfl), Or.inl rfl⟩
    have moB' : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map B) = .ok (.atom "true") := moB
    have hdt : Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map B) s (forceOp value) (.atom "false")
        (.atom "true") = .ok (.tuple #[.map [], .map Yd, .nil, fd]) := by rw [← erd]; exact hd Bool.true
    by_cases fe : fd = .atom "false" ∨ fd = .atom "nil"
    · exact ⟨_, supd_errGP sB moB' kD hdt fe, Or.inr (Or.inl ⟨fe, rfl⟩)⟩
    · exact ⟨_, supd_okGP sB moB' kD hdt fe, Or.inr (Or.inr ⟨fe, rfl⟩)⟩
  have refl : ∀ u : Term, Elixir.Module.Types.Descr.«equal?/2» (D m) u u = .ok (.atom "true") := fun u => by
    simp [Elixir.Module.Types.Descr.«equal?/2», Lynx.Except.orElse, Erlang.erlang.«==/2», Term.true]
  rcases hres with ⟨fe, rfl⟩ | ⟨fe, c, rfl, gc, lc, uc, slo, sup⟩
  · -- No dynamic put: both puts are empty.
    refine ⟨_, run, Or.inr ⟨.map [], .map [], by simp [putRes, pure, Except.pure],
      by rw [upper_bound_run (Or.inr ⟨[], rfl, fun Dy h => by simp [mapLookup] at h⟩)]; rfl, fun B eB => ?_⟩⟩
    obtain ⟨r, rr, h⟩ := stat B eB
    refine ⟨r, rr, ?_⟩
    rcases h with rfl | ⟨-, rfl⟩ | ⟨fe', -⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨.map [], by simp [putRes, pure, Except.pure], refl _⟩
    · exact absurd fe fe'
  · -- A dynamic put: the upper bound of the union is the dynamic put.
    have tYd : TDA Nd L N (J + 1) (.map Yd) := by
      rcases dd with e | nb | ⟨Yd', fd', e, tY, -⟩
      · rw [erd] at e; cases e
      · obtain ⟨b, hb⟩ := hbD; exact absurd hb (nb b)
      · rw [erd] at e
        simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.map.injEq, and_true, true_and] at e
        obtain ⟨rfl, rfl⟩ := e
        exact tY
    refine ⟨_, run, Or.inr ⟨c, upper c, by simp [putRes, pure, Except.pure], upper_bound_run (GGT.ubGN gc),
      fun B eB => ?_⟩⟩
    obtain ⟨r, rr, h⟩ := stat B eB
    refine ⟨r, rr, ?_⟩
    rcases h with rfl | ⟨fe', -⟩ | ⟨-, rfl⟩
    · exact Or.inl rfl
    · exact absurd fe' fe
    · exact Or.inr ⟨.map Yd, by simp [putRes, pure, Except.pure],
        gT_eq_true sp (sub uc) (sub (inF tYd)) (by omega) sup⟩

end

/-- A type of the laws, gradual from a bound on: a static type, or a map type with both parts static types. -/
theorem gradual_casesGP {node : Term} (cn : Canonical node) {Nd L : List Term} {N : Nat} (mt : node ∈ Nd) {a : Term}
    {n : Nat} (ca : Canonical a) (ha : HashD N (· ∈ L) a) {B : Nat}
    (hB : ∀ m, B ≤ m → «arrows_gradual?/2» (D m) a (.tuple #[.integer n, node]) = .ok (.atom "true")) :
    («arrows_static?/2» a (.tuple #[.integer n, node]) = .ok (.atom "true") ∧
      (a = .atom "term" ∨ ∃ A, a = .map A ∧ mapLookup A (.atom "dynamic") = none)) ∨
    ∃ X Dy, a = .map X ∧ mapLookup X (.atom "dynamic") = some Dy ∧ Canonical (.map (rmDyn X)) ∧ Canonical Dy ∧
      «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer n, node]) = .ok (.atom "true") ∧
      «arrows_static?/2» Dy (.tuple #[.integer n, node]) = .ok (.atom "true") ∧
      ∀ m, B ≤ m → (Elixir.Module.Types.Descr.«bare_difference/2» (D m) (.map (rmDyn X)) Dy).bind
        (Elixir.Module.Types.Descr.«empty?/1» (D m)) = .ok (.atom "true") := by
  rcases arrows_gradual_parts (hB B (Nat.le_refl _)) with hs | ⟨X, Dy, rfl, hD, -, -, -⟩
  · exact Or.inl ⟨hs, (arrows_static_tda cn mt n hs ca ha).2⟩
  obtain ⟨cS, cDy, hS, hDy, hI⟩ := gradual_partsGP ca hD (fun m h => by
    rcases arrows_gradual_parts h with hs | ⟨X', Dy', e, hD', h₁, h₂, h₃⟩
    · exfalso
      rcases (arrows_static_tda cn mt n hs ca ha).2 with e | ⟨A, e, sA⟩
      · cases e
      · cases e; rw [hD] at sA; cases sA
    · exact ⟨X', Dy', e, hD', h₁, h₂, h₃⟩) hB
  exact Or.inr ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, hI⟩

/-- The upper bound of a put, and the put at the upper bounds. -/
def UpperOkGP (m : Nat) (map key value R : Term) : Prop :=
  ∃ u um uv r, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
    Elixir.Module.Types.Descr.«upper_bound/1» (D m) map = .ok um ∧
    Elixir.Module.Types.Descr.«upper_bound/1» (D m) value = .ok uv ∧
    Elixir.Module.Types.Descr.«map_put/3» (D m) um key uv = .ok r ∧
    (r = .atom "badmap" ∨ ∃ Y, r = .tuple #[.atom "ok", Y] ∧
      Elixir.Module.Types.Descr.«equal?/2» (D m) u Y = .ok (.atom "true"))

theorem ub_staticGP {a : Term} (sa : a = .atom "term" ∨ ∃ A, a = .map A ∧ mapLookup A (.atom "dynamic") = none)
    (d : Dispatcher) : Elixir.Module.Types.Descr.«upper_bound/1» d a = .ok a := by
  rcases sa with rfl | ⟨A, rfl, sA⟩
  · exact upper_bound_run (Or.inl rfl)
  · rw [upper_bound_run (Or.inr ⟨A, rfl, fun Dy h => by rw [sA] at h; cases h⟩), upper_static sA]

theorem ub_dynGP {X : List (Term × Term)} {Dy : Term} (hD : mapLookup X (.atom "dynamic") = some Dy)
    (sD : Dy = .atom "term" ∨ ∃ B, Dy = .map B ∧ mapLookup B (.atom "dynamic") = none) (d : Dispatcher) :
    Elixir.Module.Types.Descr.«upper_bound/1» d (.map X) = .ok Dy := by
  rw [upper_bound_run (Or.inr ⟨X, rfl, fun Dy' h => by
    rw [hD] at h; cases h
    rcases sD with rfl | ⟨B, rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨B, rfl⟩⟩), upper_dyn hD]

/-- The gradual put of a static value at a static key type, and the static put on its dynamic part, at the call depths
of a second deep invariant covering the updates and extra static map types, whose `map_only?/1` runs. -/
theorem g_gput_upper_runGP {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {X : List (Term × Term)} {Dy key v : Term} (hD : mapLookup X (.atom "dynamic") = some Dy)
    (cS : Canonical (.map (rmDyn X))) (cDy : Canonical Dy) (ck : Canonical key) (cv : Canonical v)
    (hS : rmDyn X = [] ∨
      «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hDy : «arrows_static?/2» Dy (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hI : rmDyn X = [] ∨ ∃ B, ∀ m, B ≤ m → (Elixir.Module.Types.Descr.«bare_difference/2» (D m) (.map (rmDyn X)) Dy).bind
      (Elixir.Module.Types.Descr.«empty?/1» (D m)) = .ok (.atom "true"))
    (hk : «arrows_static?/2» key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» v (.tuple #[.integer d, node]) = .ok (.atom "true")) (extra : List (List (Term × Term)))
    (cE : ∀ A ∈ extra, Canonical (.map A))
    (hE : ∀ A ∈ extra, «arrows_static?/2» (.map A) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true")) :
    ∃ (B : Nat) (rs : List Term) (neg : Term) (ds : List Term),
      (∀ m, B ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok (splitT rs neg ds)) ∧
      ∀ m, B ≤ m → (∀ A ∈ extra, ∃ b : Bool, Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map A) = .ok (boolAtom b)) ∧
      ∃ res, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) (splitT rs neg ds) (forceOp v)
          (.atom "false") = .ok res ∧
        (res = .atom "badmap" ∨ ∃ R u, putRes res = .ok (.tuple #[.atom "ok", R]) ∧
          Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
          ∀ B, Dy = .map B → ∃ r, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B)
            (splitT rs neg ds) (forceOp v) (.atom "false") = .ok r ∧ (r = .atom "badmap" ∨ ∃ Y,
              putRes r = .ok (.tuple #[.atom "ok", Y]) ∧
              Elixir.Module.Types.Descr.«equal?/2» (D m) u Y = .ok (.atom "true"))) := by
  obtain ⟨B₀, rs, neg, ds, rS, rd, ok, nr, rk, runS, runD, Nd, L, N, J, Sd, fs, hJ, mt, hxE, po⟩ :=
    g_gput_setupGP cn rn d cS cDy ck cv hS hDy hI hk hv (extra.map Term.map)
  obtain ⟨KJ, plJ⟩ := po.pkL J
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, -, -, -, -, mono, fT, fN, inF, sub, cg, ops, lift, -⟩ := po.lev (J + 1) 1
  refine ⟨B₀ + KJ + Kl + K + 2, rs, neg, ds, fun m hm => rk m (by omega), fun m hm => ⟨fun A mA => ?_, ?_⟩⟩
  · have tA := (arrows_static_tda cn mt (d + 1) (hE A mA) (cE A mA) (hxE _ (List.mem_map_of_mem mA))).1
    exact map_onlyGP plJ (tda_mono (by omega) tA) (m := m) (by omega)
  · exact g_gupd_upperGP plJ sp mono fT fN inF sub cg ops lift hD po.tS po.tD po.shD po.eS po.tSd po.sSd po.dd
      (m := m) (by omega) (runS m (by omega)) (runD m (by omega))

end Elixir.STTDescrProofsTest.Nest
