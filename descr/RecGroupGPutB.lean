module

public import Erlang.program
public import RecGroupGPutA

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The steps of `map_put/3` forcing a static value on a gradual map type, from the runs of `map_update_static/5` on
its static part and its dynamic part: `:badmap` when the static part holds other than maps, the dynamic part no map
field, or the dynamic update gives `:badmap`; an empty map when no dynamic put holds; otherwise the optimized union of
the static put with the dynamic put as a dynamic part. -/

section
variable {m : Nat} {X : List (Term × Term)} {Dy s v rS rd : Term}

private theorem rmDyn_filterGP :
    (X.filter fun entry => !decide (compareExact ((Term.atom "dynamic").fuel entry.fst) (Term.atom "dynamic")
      entry.fst = .eq)) = rmDyn X := rfl

/-- A gradual update gives `:badmap` when the static part holds other than maps or the dynamic part has no map
field. -/
theorem gupd_badGP (hD : mapLookup X (.atom "dynamic") = some Dy) {bS bk : Bool}
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (boolAtom bS))
    (kD : Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "map") = .ok (boolAtom bk))
    (h : bS = Bool.false ∨ bk = Bool.false) :
    Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (forceOp v) (.atom "false") =
      .ok (.atom "badmap") := by
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
  simp only [Erlang.maps.«take/2», hD, equalExact_eq_decide]
  rw [rmDyn_filterGP]
  simp only [Lynx.Except.ok_bind]
  rcases h with rfl | rfl
  · cases bk <;>
      simp [kD, mo, Lynx.Except.andAlso, boolAtom, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-1-/1»]
  · simp [kD, Lynx.Except.andAlso, boolAtom, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-1-/1»]

/-- A gradual update whose dynamic update gives `:badmap` gives `:badmap`. -/
theorem gupd_badDGP (hD : mapLookup X (.atom "dynamic") = some Dy)
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (.atom "true"))
    (kD : Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "map") = .ok (.atom "true"))
    (hd : Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy s (forceOp v) (.atom "false") (.atom "false") =
      .ok (.atom "badmap")) :
    Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (forceOp v) (.atom "false") =
      .ok (.atom "badmap") := by
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
  simp only [Erlang.maps.«take/2», hD, equalExact_eq_decide]
  rw [rmDyn_filterGP]
  simp only [Lynx.Except.ok_bind]
  simp [kD, mo, Lynx.Except.andAlso, hd, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-1-/1»]

/-- The static part's update as the gradual update reads it. -/
def StatGP (rS Sd fs : Term) : Prop :=
  (rS = .atom "badmap" ∧ Sd = .map [] ∧ fs = .atom "false") ∨ rS = .tuple #[.map [], Sd, .nil, fs]

/-- A gradual update whose dynamic update holds no put gives an error. -/
theorem gupd_errGP (hD : mapLookup X (.atom "dynamic") = some Dy)
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (.atom "true"))
    (kD : Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "map") = .ok (.atom "true")) {Sd fs : Term}
    (hS : Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map (rmDyn X)) s (forceOp v) (.atom "false")
      (.atom "true") = .ok rS) (eS : StatGP rS Sd fs) {Yd fd : Term}
    (hd : Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy s (forceOp v) (.atom "false") (.atom "false") =
      .ok (.tuple #[.map [], Yd, .nil, fd])) (fe : fd = .atom "false" ∨ fd = .atom "nil") :
    Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (forceOp v) (.atom "false") =
      .ok (.tuple #[.atom "error", .nil]) := by
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
  simp only [Erlang.maps.«take/2», hD, equalExact_eq_decide]
  rw [rmDyn_filterGP]
  simp only [Lynx.Except.ok_bind]
  simp only [kD, mo, Lynx.Except.andAlso, hd, hS, Lynx.Except.ok_bind, ↓reduceIte]
  rcases eS with ⟨rfl, rfl, rfl⟩ | rfl <;> rcases fe with rfl | rfl <;>
    simp [Lynx.Term.isMember, Erlang.erlang.«++/2», pure, Except.pure]

/-- A gradual update whose dynamic update holds a put gives the optimized union of the static put with the dynamic
put as a dynamic part. -/
theorem gupd_okGP (hD : mapLookup X (.atom "dynamic") = some Dy)
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (.atom "true"))
    (kD : Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "map") = .ok (.atom "true")) {Sd fs : Term}
    (hS : Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map (rmDyn X)) s (forceOp v) (.atom "false")
      (.atom "true") = .ok rS) (eS : StatGP rS Sd fs) {Yd : List (Term × Term)} {fd : Term}
    (hd : Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy s (forceOp v) (.atom "false") (.atom "false") =
      .ok (.tuple #[.map [], .map Yd, .nil, fd])) (fe : ¬(fd = .atom "false" ∨ fd = .atom "nil"))
    (sYd : mapLookup Yd (.atom "dynamic") = none) {c : Term}
    (rc : Elixir.Module.Types.Descr.«opt_union/2» (D m) Sd (.map [(.atom "dynamic", .map Yd)]) = .ok c) :
    Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (forceOp v) (.atom "false") =
      .ok (.tuple #[.map [(.atom "dynamic", .map [])], c, .nil]) := by
  have fe' := not_or.mp fe
  have fm : Lynx.Term.isMember fd [.atom "false", .atom "nil"] = .atom "false" := by
    simp [Lynx.Term.isMember, compareExact_eq_atom, fe'.1, fe'.2]
  have fY : (Yd.find? fun entry => decide (compareExact ((Term.atom "dynamic").fuel entry.fst) (Term.atom "dynamic")
      entry.fst = Ordering.eq)) = none := by
    simpa [mapLookup] using sYd
  have rv : Elixir.Module.Types.Descr.«opt_union/2» (D m) (.map []) (.map [(.atom "dynamic", .map [])]) =
      .ok (.map [(.atom "dynamic", .map [])]) := by
    simp [Elixir.Module.Types.Descr.«opt_union/2», opt_union_nil_l]
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
  simp only [Erlang.maps.«take/2», hD, equalExact_eq_decide]
  rw [rmDyn_filterGP]
  simp only [Lynx.Except.ok_bind]
  simp only [kD, mo, Lynx.Except.andAlso, hd, hS, Lynx.Except.ok_bind, ↓reduceIte]
  rcases eS with ⟨rfl, rfl, rfl⟩ | rfl <;>
    simp [fm, getMapKeys_single, mapLookup, fY, rv, rc, Erlang.erlang.«++/2», pure, Except.pure]

/-! The steps of `map_update_unchecked/4` on a static map type. -/

/-- A static update gives `:badmap` when the type has no map field or holds other than maps. -/
theorem supd_badGP {Z : List (Term × Term)} (sZ : mapLookup Z (.atom "dynamic") = none) {bS bk : Bool}
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map Z) = .ok (boolAtom bS))
    (kD : Elixir.Module.Types.Descr.«descr_key?/2» (.map Z) (.atom "map") = .ok (boolAtom bk))
    (h : bS = Bool.false ∨ bk = Bool.false) :
    Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map Z) s (forceOp v) (.atom "false") =
      .ok (.atom "badmap") := by
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
  simp only [Erlang.maps.«take/2», sZ]
  rcases h with rfl | rfl
  · cases bk <;>
      simp [kD, mo, Lynx.Except.andAlso, boolAtom, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»]
  · simp [kD, Lynx.Except.andAlso, boolAtom, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»]

/-- A static update whose `map_update_static/5` gives `:badmap` gives `:badmap`. -/
theorem supd_badSGP {Z : List (Term × Term)} (sZ : mapLookup Z (.atom "dynamic") = none)
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map Z) = .ok (.atom "true"))
    (kD : Elixir.Module.Types.Descr.«descr_key?/2» (.map Z) (.atom "map") = .ok (.atom "true"))
    (hS : Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map Z) s (forceOp v) (.atom "false")
      (.atom "true") = .ok (.atom "badmap")) :
    Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map Z) s (forceOp v) (.atom "false") =
      .ok (.atom "badmap") := by
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
  simp only [Erlang.maps.«take/2», sZ]
  simp [kD, mo, hS, Lynx.Except.andAlso, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»]

/-- A static update flagged as holding no put gives an error. -/
theorem supd_errGP {Z : List (Term × Term)} (sZ : mapLookup Z (.atom "dynamic") = none)
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map Z) = .ok (.atom "true"))
    (kD : Elixir.Module.Types.Descr.«descr_key?/2» (.map Z) (.atom "map") = .ok (.atom "true")) {Y f : Term}
    (hS : Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map Z) s (forceOp v) (.atom "false")
      (.atom "true") = .ok (.tuple #[.map [], Y, .nil, f])) (fe : f = .atom "false" ∨ f = .atom "nil") :
    Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map Z) s (forceOp v) (.atom "false") =
      .ok (.tuple #[.atom "error", .nil]) := by
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
  simp only [Erlang.maps.«take/2», sZ]
  rcases fe with rfl | rfl <;> simp [kD, mo, hS, Lynx.Except.andAlso, Lynx.Term.isMember]

/-- A static update flagged as holding a put gives the put. -/
theorem supd_okGP {Z : List (Term × Term)} (sZ : mapLookup Z (.atom "dynamic") = none)
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map Z) = .ok (.atom "true"))
    (kD : Elixir.Module.Types.Descr.«descr_key?/2» (.map Z) (.atom "map") = .ok (.atom "true")) {Y f : Term}
    (hS : Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map Z) s (forceOp v) (.atom "false")
      (.atom "true") = .ok (.tuple #[.map [], Y, .nil, f])) (fe : ¬(f = .atom "false" ∨ f = .atom "nil")) :
    Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map Z) s (forceOp v) (.atom "false") =
      .ok (.tuple #[.map [], Y, .nil]) := by
  have fe' := not_or.mp fe
  have fm : Lynx.Term.isMember f [.atom "false", .atom "nil"] = .atom "false" := by
    simp [Lynx.Term.isMember, compareExact_eq_atom, fe'.1, fe'.2]
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
  simp only [Erlang.maps.«take/2», sZ]
  simp [kD, mo, hS, Lynx.Except.andAlso, fm]

end

end Elixir.STTDescrProofsTest.Nest
