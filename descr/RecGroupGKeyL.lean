module

public import Erlang.program
public import RecGroupDPutOtherPB
public import RecGroupUnionU
public import RecGroupMapGetGradLaws

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_static/5` forcing a static value at a static split of keys, on any map type whose map field is a field
of the types of a group (a static map type of the group, the static part or the dynamic part of a gradual one, or the
top map type), with a result fixed at every call depth from a bound on and for either flag (`g_dupdGP`). The gradual
puts of `map_put/3` run it on both parts of a gradual map type. -/

/-- The puts of a static value at a split of keys on the maps of a map field over a class. -/
abbrev PutGP (Nd : List Term) (Ty : Term → Prop) (b : Term) (rs : List Term) (neg : Term) (ds : List Term) (v : Term)
    (w : MW GW) : Prop :=
  PutSem (TDen Nd Ty) (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) rs neg ds v w

/-- What `map_update_static/5` gives forcing a value: `:badmap` when the field holds no map, otherwise the puts on
the maps of the field, and a flag set when some put holds. -/
def UpdGP (Nd : List Term) (Ty : Term → Prop) (b : Term) (rs : List Term) (neg : Term) (ds : List Term) (v res : Term) :
    Prop :=
  (res = .atom "badmap" ∧ ∀ w, denMF Ty (TDen Nd Ty) b w = Bool.false) ∨
    ∃ Y f, res = .tuple #[.map [], Y, .nil, f] ∧ (∃ w, denMF Ty (TDen Nd Ty) b w = Bool.true) ∧
      (f = .atom "true" ∨ ∀ w, ¬PutGP Nd Ty b rs neg ds v w) ∧ DPut Ty (TDen Nd Ty) (PutGP Nd Ty b rs neg ds v) Y

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl Kb M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  (obT : OptBase Ty GW (gdw Ty Nd nodeExp) Kb)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
include pl sp sp' up tr mapC mono inF sub ops lift obT fT fN

/-- `map_update_static/5` forcing a static value of the group at a static split of keys, on a map type whose map field
is a field of the group one depth down, for either flag: the puts over `Ty`, the same at every call depth from a bound
on, once the levels cover the size of the field and the atoms of the split. -/
theorem g_dupdGP {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b)
    (fb : MField (TDA Nd L N n) b) {v : Term} (hv : TDA Nd L N n v)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    {rs : List Term} {neg : Term} {ds : List Term} (ok : SplitOk rs neg ds) (nr : ∀ N', neg = .map N' → rs = [])
    (hNa : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hMb : dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rs.length ≤ M) :
    ∃ res, (∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kb + 11 ≤ m → ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m)
        (.map X) (splitT rs neg ds) (forceOp v) (.atom "false") (boolAtom st) = .ok res) ∧
      UpdGP Nd Ty b rs neg ds v res := by
  obtain ⟨ob, -, -, -, -⟩ := fetch_base pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have inB : ∀ {a}, TDA Nd L N n a → F 0 a := fun h => inF (tda_mono (Nat.le_succ n) h)
  have hKB : Kp + 3 ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 := by omega
  have opsB := ob.mopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have dopsB := ob.mdopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have mz : MapEx (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb + 4) := fun fx =>
    let ⟨b, r, e⟩ := mapEx_up sp' up tr subB ob.none hKB opsB dopsB mapC fx
    ⟨b, fun m hm => r m (by omega), e⟩
  have cI : ∀ {a b c : Term} {m : Nat}, TDA Nd L N n a → TDA Nd L N n b → K₀ ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c → TDA Nd L N n c := fun ha hb hm run => by
    obtain ⟨c', hc', run'⟩ := pl.gc.inter ha hb
    rw [run' _ hm] at run; cases run; exact hc'
  have cD : ∀ {a b c : Term} {m : Nat}, TDA Nd L N n a → TDA Nd L N n b → K₀ ≤ m →
      Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c → TDA Nd L N n c := fun ha hb hm run => by
    obtain ⟨c', hc', run'⟩ := pl.gc.diff ha hb
    rw [run' _ hm] at run; cases run; exact hc'
  have esem : ElemSemS (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) GW (TDen Nd Ty) (· = []) :=
    (((pl.pk.ex.1.restrict fun h => tda_mono (Nat.le_succ n) h).congrDen
      fun he v => lift_down pl lift he v) (tda_term n) cI cD).mono (by omega)
  have jsem : ElemDisjSem (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) GW (TDen Nd Ty) (· = []) :=
    ElemDisjSem.mono (ElemDisjSem.congrDen (ElemDisjSem.restrict pl.pk.ex.2.1 fun h => tda_mono (Nat.le_succ n) h)
      fun he v => lift_down pl lift he v) (by omega)
  have jops : ElemDisj (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := pl.gc.jops.mono (by omega)
  have ob' : OptBase (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := ob.mono (by omega)
  have obT' : OptBase Ty GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := obT.mono (by omega)
  have cv : ∀ {x}, MField (TDA Nd L N n) x → ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) x w = denMF Ty (TDen Nd Ty) x w :=
    fun fx w => denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N n) K₀).mono (by omega)) fx w
  have opsA : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => (ops S i hi).restrict id id id (by omega)
  have subcB : ∀ {a b}, TDA Nd L N n a → TDA Nd L N n b → (∀ v, TDen Nd Ty a v → TDen Nd Ty b v) →
      ∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kb ≤ m →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true") := by
    intro a b ha hb incl m hm
    rw [sub2_eq, g_sub3T sp (subB ha) (subB hb) (by omega), bp_true.mpr (show TSub Nd Ty a b from incl)]
    rfl
  have sv' : v = .atom "term" ∨ ∃ Z, v = .map Z := sv.imp id fun ⟨Z, e, _⟩ => ⟨Z, e⟩
  obtain ⟨res, run, h⟩ := dput_update_staticPK ob' esem jops jsem (Ty := Ty)
    (P := fun Ms w => PutSem (TDen Nd Ty) Ms rs neg ds v w) hNa (v := v) hb fb
    (fun lines hl hne hc hneg => dnf_putPK ob' mz obT' mono sub fT fN opsA inB subcB cv b lines hl
      hne hv sv' ok nr hneg (Nat.le_trans (dputLvl_le (fun Ln mL => (hl Ln mL).1) hc rs) hMb))
  have cvb : (fun u => denMF (TDA Nd L N n) (TDen Nd Ty) b u = Bool.true) =
      (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) := funext fun u => by rw [cv fb u]
  refine ⟨res, fun m hm st => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have r := run (k + 1 - 6) (by omega)
    rw [show k + 1 - 6 + 6 = k + 1 by omega] at r
    cases st
    · rw [show boolAtom Bool.false = .atom "false" from rfl, update_static_flag k]; exact r
    · exact r
  · rcases h with ⟨rfl, emp⟩ | ⟨Y, f, rfl, ⟨w₀, hw₀⟩, hf, hY⟩
    · exact Or.inl ⟨rfl, fun w => by rw [← cv fb w]; exact emp w⟩
    · rw [cvb] at hf hY
      exact Or.inr ⟨Y, f, rfl, ⟨w₀, by rw [← cv fb w₀]; exact hw₀⟩, hf, hY⟩

/-- `g_dupdGP` on the top type or a static map type of the group: a type without map field gives no map. -/
theorem g_dupd_partGP {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (sZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none) {v : Term}
    (hv : TDA Nd L N n v) (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    {rs : List Term} {neg : Term} {ds : List Term} (ok : SplitOk rs neg ds) (nr : ∀ N', neg = .map N' → rs = [])
    (hNa : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hMb : ∀ b, MFieldOfKG Z b → dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rs.length ≤ M) :
    ∃ res, (∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kb + 11 ≤ m → ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m)
        Z (splitT rs neg ds) (forceOp v) (.atom "false") (boolAtom st) = .ok res) ∧
      ((res = .tuple #[.map [], .map [], .nil, .atom "false"] ∧ ∀ b, ¬MFieldOfKG Z b) ∨
        ∃ b, MFieldOfKG Z b ∧ MField (TDA Nd L N n) b ∧ UpdGP Nd Ty b rs neg ds v res) := by
  rcases sZ with rfl | ⟨B, rfl, sB⟩
  · have hb : mapLookup topM (.atom "map") = some (.tuple #[.integer 61102469, .atom "open", .nil]) := rfl
    have fb : MField (TDA Nd L N n) (.tuple #[.integer 61102469, .atom "open", .nil]) := Or.inl ⟨_, rfl⟩
    have mb : MFieldOfKG (.atom "term") (.tuple #[.integer 61102469, .atom "open", .nil]) := Or.inl ⟨rfl, rfl⟩
    obtain ⟨res, run, h⟩ := g_dupdGP pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb fb hv sv ok nr hNa
      (hMb _ mb)
    refine ⟨res, fun m hm st => ?_, Or.inr ⟨_, mb, fb, h⟩⟩
    rw [← run m hm st]
    conv => lhs; rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def]
    simp [Lynx.Term.getMapKeys, topM]
  · cases hb : mapLookup B (.atom "map") with
    | none =>
      refine ⟨_, fun m hm st => ?_, Or.inl ⟨rfl, fun b h => ?_⟩⟩
      · rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def]
        simp [getMapKeys_single, hb, pure, Except.pure]
      · rcases h with ⟨e, -⟩ | ⟨B', e, hb'⟩
        · cases e
        · cases e; rw [hb] at hb'; cases hb'
    | some b =>
      have fb : MField (TDA Nd L N n) b := fieldC_map ((tda_succ_fields pl.pk.gc.shape hZ).fields "map" b hb)
      have mb : MFieldOfKG (.map B) b := Or.inr ⟨B, rfl, hb⟩
      obtain ⟨res, run, h⟩ := g_dupdGP pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb fb hv sv ok nr hNa
        (hMb _ mb)
      exact ⟨res, run, Or.inr ⟨b, mb, fb, h⟩⟩

end

end Elixir.STTDescrProofsTest.Nest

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

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The setup of the gradual put laws: putting a static value at a static key type of a gradual map type of a group
runs `map_update_static/5` on both parts with results fixed at every call depth from a bound on (`g_dupd_partGP` under
a first deep invariant), so a second deep invariant covers them; there they are types of the group of a larger depth,
the static put holds values of the dynamic put, and a put flagged as holding nothing holds no value
(`g_gput_setupGP`). -/

/-- The levels of the group, with classes closed under maps of the same fields, and above them hashed maps over the
class one up are types of the group of any large enough depth. -/
def LevGP (Nd L : List Term) (N : Nat) : Prop :=
  ∀ d M, ∃ (K Kp Kl Kb : Nat) (Fn Ty Tp : Term → Prop) (F : Nat → Term → Prop),
    SPkg Fn Nd Ty nodeExp K ∧ SPkg Fn Nd Tp nodeExp Kp ∧ (∀ {x}, Ty x → Tp x) ∧
    (∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w) ∧ (∀ {x}, MapC Fn Ty x → Tp x) ∧
    (∀ {i a}, F i a → F (i + 1) a) ∧ (∀ i, F i (.atom "term")) ∧ (∀ i, F i (.map [])) ∧
    (∀ {a}, TDA Nd L N d a → F 0 a) ∧ (∀ {i a}, F i a → Ty a) ∧
    (∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A)) ∧
    (∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S) ∧
    (∀ {x}, TDA Nd L N d x → ∀ w, GDen Nd L N d x w ↔ TDen Nd Ty x w) ∧
    OptBase Ty GW (gdw Ty Nd nodeExp) Kb ∧
    ∃ Bz, ∀ j, Bz ≤ j → (∀ {x}, Tp x → HashD N (· ∈ L) x → TDA Nd L N j x) ∧
      ∃ (Fj T : Term → Prop) (KT : Nat), SPkg Fj Nd T nodeExp KT ∧ (∀ {x}, Tp x → T x) ∧
        (∀ {x}, TDA Nd L N j x → T x) ∧ (∀ {x}, Tp x → ∀ w, TDen Nd Tp x w ↔ TDen Nd T x w) ∧
        ∀ {x}, TDA Nd L N j x → ∀ w, GDen Nd L N j x w ↔ TDen Nd T x w

/-- `group_put_setupX`, whose levels are closed under maps of the same fields. -/
theorem group_put_setupXGP {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (ins : List Term) :
    ∃ (Nd L : List Term) (N : Nat), node ∈ Nd ∧ (∀ a ∈ ins, HashD N (· ∈ L) a) ∧
      (∀ d, ∃ K, GPkgL Nd L N d K) ∧ LevGP Nd L N := by
  obtain ⟨k, v, S, A, rfl, env, hn, dis⟩ := recursive_node_spec cn rn
  obtain ⟨L, N, G, hx⟩ := grp_covers (k := k) env hn dis ins
  refine ⟨_, L, N, root_mem, hx, gpkgL_of G, fun d M => ?_⟩
  obtain ⟨C, K, Kl, F, sp, mono, fT, fN, inF, sub, cg, ops⟩ := env_levelsFAC env hn dis G.g G.no d M
  have acov := acov_env (k := k) env hn dis
  have fo := fnOk_FA G.g G.no acov d
  obtain ⟨Kp, sp'⟩ := spkg_FA G.g G.no acov d (C + 1)
  have e : d + 1 + (C + 1) = d + 1 + C + 1 := by omega
  rw [e] at sp'
  have up : ∀ {x}, TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C) x →
      TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C + 1) x :=
    fun h => td_monoNA (Nat.le_succ _) h
  have ob := fo.base sp.gc (fun h => h) (fun h => td_monoNA (by omega) h) sp.tyT
  refine ⟨K, Kp, Kl, _, _, _, _, F, sp, sp', up, fun hx w => gdw_transferFA sp.gc sp'.gc up hx w,
    fun h => Or.inr h, mono, fT, fN, inF, sub, cg, fun S' i hi => ?_, fun hx w => (tda_liftFA G.g G.no sp.gc hx).2 w, ob,
    d + 1 + (d + 1 + C + 1), fun j hj => ⟨fun {x} hz hh => tda_mono (by omega) (tdFA_tda hz hh), ?_⟩⟩
  · obtain ⟨od, oi, ou⟩ := ops S' i hi
    exact OptAt.mk3 ou oi od
  · obtain ⟨KA, gcA, -⟩ := gclassA G.g G.no (exp := nodeExp) j
    obtain ⟨KB, spB⟩ := spkg_FA G.g G.no acov j (d + 1 + C + 1)
    have subA : ∀ {y}, TDA (groupNodes k S A v) L N j y →
        TD (FA (groupNodes k S A v) L N j) (groupNodes k S A v) L N (j + 1 + (d + 1 + C + 1)) y :=
      fun h => td_monoNA (by omega) (tda_tdFA (Nat.le_succ j) h)
    have subZ : ∀ {y}, TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C + 1) y →
        TD (FA (groupNodes k S A v) L N j) (groupNodes k S A v) L N (j + 1 + (d + 1 + C + 1)) y :=
      fun h => td_monoNA (by omega) (td_monoFA (fun f => FunA.mono (fun e he => tda_mono (by omega) he) f) h)
    exact ⟨_, _, KB, spB, subZ, subA, fun hz w => gdw_transferFA sp'.gc spB.gc subZ hz w,
      fun hA w => gdw_transferFA gcA spB.gc subA hA w⟩

/-- The second component of a result of `map_update_static/5`. -/
def r2GP : Term → Term
  | .tuple ⟨[_, y, _, _]⟩ => y
  | _ => .map []

/-- The levels of the puts on the top type or a static map type, for a split with `r` atoms, are bounded. -/
theorem dput_boundGP (Z : Term) (r : Nat) :
    ∃ M, ∀ b, MFieldOfKG Z b → dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) r ≤ M := by
  cases Z with
  | map B =>
    obtain ⟨M, hM⟩ := dput_bound B r
    exact ⟨M, fun b h => by
      rcases h with ⟨e, -⟩ | ⟨B', e, hb⟩
      · cases e
      · cases e; exact hM b hb⟩
  | atom a =>
    refine ⟨dputBound (sizeOf (Term.tuple #[.integer 61102469, .atom "open", .nil]) *
      (sizeOf (Term.tuple #[.integer 61102469, .atom "open", .nil]) +
        2 ^ sizeOf (Term.tuple #[.integer 61102469, .atom "open", .nil]) + 1) + 2) r, fun b h => ?_⟩
    rcases h with ⟨-, rfl⟩ | ⟨B', e, -⟩
    · exact Nat.le_refl _
    · cases e
  | _ => exact ⟨0, fun b h => by rcases h with ⟨e, -⟩ | ⟨B', e, -⟩ <;> cases e⟩

/-- What the second deep invariant gives of a gradual put: the parts of the map type, the value and both updates as
types of the group of depth `J + 1`, the static update holding values of the dynamic one, and updates flagged as
holding no put holding no value. -/
structure GPutSemGP (Nd L : List Term) (N J : Nat) (X : List (Term × Term)) (Dy value rS Sd fs rd : Term) : Prop where
  pkL : ∀ d, ∃ K, GPkgL Nd L N d K
  lev : LevGP Nd L N
  tS : TDA Nd L N (J + 1) (.map (rmDyn X))
  tD : TDA Nd L N (J + 1) Dy
  shD : Dy = .atom "term" ∨ ∃ B, Dy = .map B ∧ mapLookup B (.atom "dynamic") = none
  tV : TDA Nd L N J value
  eS : StatGP rS Sd fs
  tSd : TDA Nd L N (J + 1) Sd
  sSd : ∃ S, Sd = .map S ∧ mapLookup S (.atom "dynamic") = none
  eSd : (fs = .atom "false" ∨ fs = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) Sd w
  nS : (∀ b, ¬MFieldOfKG (.map (rmDyn X)) b) → fs = .atom "false"
  dd : rd = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG Dy b) ∨ ∃ Yd fd, rd = .tuple #[.map [], .map Yd, .nil, fd] ∧
    TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
    ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧
    ∀ w, GDen Nd L N (J + 1) Sd w → GDen Nd L N (J + 1) (.map Yd) w

/-- The result of a put is a map without dynamic part. -/
theorem dput_shapeGP {Ty : Term → Prop} {den : Term → GW → Prop} {P : MW GW → Prop} {Y : Term}
    (h : DPut Ty den P Y) : ∃ Yd, Y = .map Yd ∧ mapLookup Yd (.atom "dynamic") = none := by
  rcases h with ⟨rfl, -⟩ | ⟨r, rfl, -⟩
  · exact ⟨[], rfl, rfl⟩
  · exact ⟨_, rfl, by simp [mapLookup]⟩

/-- Putting a static value at a static key type of a gradual map type of a group: the key splits, and both parts
update, the same way at every call depth from a bound on, and a second deep invariant covers the updates. -/
theorem g_gput_setupGP {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {X : List (Term × Term)} {Dy key value : Term} (cS : Canonical (.map (rmDyn X))) (cDy : Canonical Dy)
    (ck : Canonical key) (cv : Canonical value)
    (hS : rmDyn X = [] ∨
      «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hDy : «arrows_static?/2» Dy (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hI : rmDyn X = [] ∨ ∃ B, ∀ m, B ≤ m → (Elixir.Module.Types.Descr.«bare_difference/2» (D m) (.map (rmDyn X)) Dy).bind
      (Elixir.Module.Types.Descr.«empty?/1» (D m)) = .ok (.atom "true"))
    (hk : «arrows_static?/2» key (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (extra : List Term) :
    ∃ (B₀ : Nat) (rs : List Term) (neg : Term) (ds : List Term) (rS rd : Term),
      SplitOk rs neg ds ∧ (∀ N', neg = .map N' → rs = []) ∧
      (∀ m, B₀ ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok (splitT rs neg ds)) ∧
      (∀ m, B₀ ≤ m → ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map (rmDyn X))
        (splitT rs neg ds) (forceOp value) (.atom "false") (boolAtom st) = .ok rS) ∧
      (∀ m, B₀ ≤ m → ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy
        (splitT rs neg ds) (forceOp value) (.atom "false") (boolAtom st) = .ok rd) ∧
      ∃ (Nd L : List Term) (N J : Nat) (Sd fs : Term), n + 1 ≤ J ∧ node ∈ Nd ∧ (∀ a ∈ extra, HashD N (· ∈ L) a) ∧
        GPutSemGP Nd L N J X Dy value rS Sd fs rd := by
  -- A first deep invariant fixing the updates.
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, pkL₀, lev₀⟩ := group_put_setup cn rn [.map (rmDyn X), Dy, key, value]
  -- The static part, possibly empty.
  have tSany : ∀ {Nd L : List Term} {N : Nat}, node ∈ Nd → HashD N (· ∈ L) (.map (rmDyn X)) →
      TDA Nd L N (n + 1 + 1) (.map (rmDyn X)) ∧ (Term.map (rmDyn X) = .atom "term" ∨
        ∃ A, Term.map (rmDyn X) = .map A ∧ mapLookup A (.atom "dynamic") = none) := fun mt hh => by
    rcases hS with e | hS
    · rw [e]; exact ⟨tda_map descrC_nil hashD_none, Or.inr ⟨[], rfl, rfl⟩⟩
    · exact arrows_static_tda cn mt (n + 1) hS cS hh
  have tS₀ := tSany mt₀ (hx₀ _ (by simp))
  have tD₀ := arrows_static_tda cn mt₀ (n + 1) hDy cDy (hx₀ _ (by simp))
  obtain ⟨tK₀, stK₀⟩ := arrows_static_tda cn mt₀ n hk ck (hx₀ _ (by simp))
  obtain ⟨tV₀, sV⟩ := arrows_static_tda cn mt₀ n hv cv (hx₀ _ (by simp))
  obtain ⟨K₀', pl₀⟩ := pkL₀ (n + 1)
  obtain ⟨rs, neg, ds, rk, ok, nr, na, -⟩ := g_key_splitD pl₀.pk (tda_mono (Nat.le_succ _) tK₀) stK₀
    (fun Y e => by subst e; exact static_atom_set hk)
  have rk' : ∀ m, K₀' + 1 ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key =
      .ok (splitT rs neg ds) := fun m hm => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact rk m' (by omega)
  obtain ⟨MS, hMS⟩ := dput_boundGP (.map (rmDyn X)) rs.length
  obtain ⟨MD, hMD⟩ := dput_boundGP Dy rs.length
  obtain ⟨K', Kp', Kl', Kb', Fn', Ty', Tp', F', sp₀, sp₀', up₀, tr₀, mapC₀, mono₀, fT₀, fN₀, inF₀, sub₀, ops₀, lift₀,
    obT₀⟩ := lev₀ (n + 1 + 1) (MS + MD)
  obtain ⟨rS, runS₀, -⟩ := g_dupd_partGP pl₀ sp₀ sp₀' up₀ tr₀ mapC₀ mono₀ inF₀ sub₀ ops₀ lift₀ obT₀ fT₀ fN₀ tS₀.1 tS₀.2
    tV₀ sV ok nr na (fun b hb => Nat.le_trans (hMS b hb) (Nat.le_add_right _ _))
  obtain ⟨rd, runD₀, -⟩ := g_dupd_partGP pl₀ sp₀ sp₀' up₀ tr₀ mapC₀ mono₀ inF₀ sub₀ ops₀ lift₀ obT₀ fT₀ fN₀ tD₀.1 tD₀.2
    tV₀ sV ok nr na (fun b hb => Nat.le_trans (hMD b hb) (Nat.le_add_left _ _))
  -- A second deep invariant covering the updates.
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_put_setupXGP cn rn ([.map (rmDyn X), Dy, key, value, r2GP rS, r2GP rd] ++ extra)
  have tS := (tSany mt (hx _ (by simp))).1
  have tD := (arrows_static_tda cn mt (n + 1) hDy cDy (hx _ (by simp))).1
  have tV := (arrows_static_tda cn mt n hv cv (hx _ (by simp))).1
  obtain ⟨K₁, pl⟩ := pkL (n + 1)
  have incl : GSub Nd L N (n + 1 + 1) (.map (rmDyn X)) Dy := by
    rcases hI with e | ⟨BI, hI⟩
    · intro w hw
      rw [e] at hw
      exact absurd hw (gdw_none pl.pk.gc w)
    obtain ⟨c, tc, run⟩ := pl.pk.gc.diff tS tD
    have h := hI (BI + K₁) (by omega)
    rw [run (BI + K₁) (by omega)] at h
    simp only [Except.bind] at h
    rw [g_empty1 pl.pk tc (show K₁ ≤ BI + K₁ by omega)] at h
    have none : ∀ w, ¬GDen Nd L N (n + 1 + 1) c w := bp_true.mp (boolAtom_inj (by simpa using h))
    have sem := pl.pk.ex.1.diff tS tD (show K₁ ≤ BI + K₁ by omega) (run (BI + K₁) (by omega))
    exact fun w hw => Classical.byContradiction fun hn => none w ((sem w).mpr ⟨hw, hn⟩)
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift, obT, Bz, top⟩ :=
    lev (n + 1 + 1) (MS + MD)
  obtain ⟨rS', runS, infoS⟩ := g_dupd_partGP pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tS
    (tSany mt (hx _ (by simp))).2
    tV sV ok nr na (fun b hb => Nat.le_trans (hMS b hb) (Nat.le_add_right _ _))
  obtain ⟨rd', runD, infoD⟩ := g_dupd_partGP pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tD
    (arrows_static_tda cn mt (n + 1) hDy cDy (hx _ (by simp))).2
    tV sV ok nr na (fun b hb => Nat.le_trans (hMD b hb) (Nat.le_add_left _ _))
  have eS : rS' = rS := Except.ok.inj ((runS _ (Nat.le_add_left _ (K₀' + K₀' + 3 + Kp' + Kl' + K' + Kb' + 11))
    Bool.true).symm.trans (runS₀ _ (Nat.le_add_right _ _) Bool.true))
  have eD : rd' = rd := Except.ok.inj ((runD _ (Nat.le_add_left _ (K₀' + K₀' + 3 + Kp' + Kl' + K' + Kb' + 11))
    Bool.true).symm.trans (runD₀ _ (Nat.le_add_right _ _) Bool.true))
  subst eS eD
  -- The depth of the group covering the updates.
  obtain ⟨hTp, Fj, T, KT, spT, subTp, subA, trTp, trA⟩ := top (Bz + n + 1 + 1) (by omega)
  obtain ⟨KJ', plJ'⟩ := pkL (Bz + n + 1 + 1)
  have br : ∀ {x}, Tp x → TDA Nd L N (Bz + n + 1 + 1) x → ∀ w, GDen Nd L N (Bz + n + 1 + 1) x w ↔ TDen Nd Tp x w :=
    fun tp ta w => (trA ta w).trans (trTp tp w).symm
  have subB : ∀ {x}, TDA Nd L N (n + 1) x → Ty x := fun h => sub (inF (tda_mono (Nat.le_succ _) h))
  have fT' : ∀ {b}, MField (TDA Nd L N (n + 1)) b → MField Ty b := fun fb =>
    OField.mono (ok := MLit (TDA Nd L N (n + 1))) (fun _ h => MLit.mono (E := TDA Nd L N (n + 1)) (E' := Ty)
      (fun _ h => subB h) h) fb
  have tNone : TDA Nd L N (Bz + n + 1 + 1) (.map []) := tda_map descrC_nil hashD_none
  have nNone : ∀ w, ¬GDen Nd L N (Bz + n + 1 + 1) (.map []) w := fun w => gdw_none plJ'.gc w
  -- The static update.
  obtain ⟨Sd, fs, eSt, tSd, sSd, eSd, puS, nS⟩ : ∃ Sd fs, StatGP rS' Sd fs ∧ TDA Nd L N (Bz + n + 1 + 1) Sd ∧
      (∃ S, Sd = .map S ∧ mapLookup S (.atom "dynamic") = none) ∧
      ((fs = .atom "false" ∨ fs = .atom "nil") → ∀ w, ¬GDen Nd L N (Bz + n + 1 + 1) Sd w) ∧
      (Sd = .map [] ∨ ∃ b, MFieldOfKG (.map (rmDyn X)) b ∧ MField (TDA Nd L N (n + 1)) b ∧
        Tp Sd ∧ DPut Ty (TDen Nd Ty) (PutGP Nd Ty b rs neg ds value) Sd) ∧
      ((∀ b, ¬MFieldOfKG (.map (rmDyn X)) b) → fs = .atom "false") := by
    rcases infoS with ⟨rfl, -⟩ | ⟨b, mb, fb, ⟨rfl, -⟩ | ⟨Y, f, rfl, -, hf, pY⟩⟩
    · exact ⟨.map [], .atom "false", Or.inr rfl, tNone, ⟨[], rfl, rfl⟩, fun _ w => nNone w, Or.inl rfl, fun _ => rfl⟩
    · exact ⟨.map [], .atom "false", Or.inl ⟨rfl, rfl, rfl⟩, tNone, ⟨[], rfl, rfl⟩, fun _ w => nNone w, Or.inl rfl, fun _ => rfl⟩
    · have tpY : Tp Y := dput_tp sp up mapC pY
      have tY : TDA Nd L N (Bz + n + 1 + 1) Y := hTp tpY (hx _ (by simp [r2GP]))
      refine ⟨Y, f, Or.inr rfl, tY, dput_shapeGP pY, fun fe w hw => ?_, Or.inr ⟨b, mb, fb, tpY, pY⟩, fun h => absurd mb (h b)⟩
      obtain ⟨-, w', -, hp⟩ := dput_den sp sp' up tr pY w ((br tpY tY w).mp hw)
      rcases hf with rfl | h
      · rcases fe with e | e <;> simp at e
      · exact h w' hp
  -- The dynamic update.
  have dd : rd' = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG Dy b) ∨ ∃ Yd fd, rd' = .tuple #[.map [], .map Yd, .nil, fd] ∧
      TDA Nd L N (Bz + n + 1 + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (Bz + n + 1 + 1) (.map Yd) w) ∧
      ∀ w, GDen Nd L N (Bz + n + 1 + 1) Sd w → GDen Nd L N (Bz + n + 1 + 1) (.map Yd) w := by
    rcases infoD with ⟨-, nb⟩ | ⟨bD, mbD, fbD, ⟨rfl, -⟩ | ⟨Y, f, rfl, -, hf, pY⟩⟩
    · exact Or.inr (Or.inl nb)
    · exact Or.inl rfl
    obtain ⟨Yd, rfl, sYd⟩ := dput_shapeGP pY
    have tpY : Tp (.map Yd) := dput_tp sp up mapC pY
    have tY : TDA Nd L N (Bz + n + 1 + 1) (.map Yd) := hTp tpY (hx _ (by simp [r2GP]))
    refine Or.inr (Or.inr ⟨Yd, f, rfl, tY, sYd, fun fe w hw => ?_, fun w hw => ?_⟩)
    · obtain ⟨-, w', -, hp⟩ := dput_den sp sp' up tr pY w ((br tpY tY w).mp hw)
      rcases hf with rfl | h
      · rcases fe with e | e <;> simp at e
      · exact h w' hp
    · rcases puS with rfl | ⟨bS, mbS, fbS, tpS, pS⟩
      · exact absurd hw (nNone w)
      obtain ⟨hn, w', hw', hp⟩ := dput_den sp sp' up tr pS w ((br tpS tSd w).mp hw)
      have maps : ∀ u, denMF Ty (TDen Nd Ty) bS u = Bool.true → denMF Ty (TDen Nd Ty) bD u = Bool.true := by
        intro u hu
        rcases mbD with ⟨rfl, rfl⟩ | ⟨B, rfl, hbD⟩
        · exact denMF_top _ u
        · rcases mbS with ⟨e, -⟩ | ⟨S', e, hbS⟩
          · cases e
          · cases e
            have subM : TSub Nd Tp (.map (rmDyn X)) (.map B) := fun w hw =>
              (tr (sub (inF tD)) w).mp ((lift tD w).mp (incl w ((lift tS w).mpr
                ((tr (sub (inF tS)) w).mpr hw))))
            exact mfield_sub_of sp sp' up tr hbS hbD (fT' fbS) (fT' fbD) subM u hu
      exact (br tpY tY w).mpr (dput_mem sp' pY hn hw' (put_mono maps (fun _ h => h) ok ok nr (fun _ h => h) hp))
  refine ⟨K₀' + 1 + (K₀' + K₀' + 3 + Kp' + Kl' + K' + Kb' + 11), rs, neg, ds, rS', rd', ok, nr,
    fun m hm => rk' m (by omega), fun m hm => runS₀ m (by omega), fun m hm => runD₀ m (by omega),
    Nd, L, N, Bz + n + 1, Sd, fs, by omega, mt, fun a ma => hx a (List.mem_append_right _ ma), ⟨pkL, lev, tda_mono (by omega) tS, tda_mono (by omega) tD,
      (arrows_static_tda cn mt (n + 1) hDy cDy (hx _ (by simp))).2, tda_mono (by omega) tV,
      eSt, tSd, sSd, eSd, nS, dd⟩⟩

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_unchecked/4` forcing a static value on a gradual map type of a group, at one call depth, from the
updates of its parts that a second deep invariant covers (`g_gupd_runGP`): `:badmap`, an error when the dynamic put
holds nothing, or the optimized union of the static put with the dynamic put as a dynamic part, a gradual type whose
lower bound holds the static put and whose upper bound the dynamic put. -/

/-- The key test of the dynamic part of a gradual map type: whether it has a map field. -/
theorem descr_keyGP {Dy : Term} (shD : Dy = .atom "term" ∨ ∃ B, Dy = .map B ∧ mapLookup B (.atom "dynamic") = none) :
    ∃ bk : Bool, Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "map") = .ok (boolAtom bk) ∧
      (bk = Bool.true ↔ ∃ b, MFieldOfKG Dy b) := by
  rcases shD with rfl | ⟨B, rfl, -⟩
  · exact ⟨Bool.true, rfl, iff_of_true rfl ⟨_, Or.inl ⟨rfl, rfl⟩⟩⟩
  · cases h : mapLookup B (.atom "map") with
    | none =>
      have k : Elixir.Module.Types.Descr.«descr_key?/2» (.map B) (.atom "map") = .ok (boolAtom Bool.false) := by
        simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, h, boolAtom]
      refine ⟨Bool.false, k, ⟨fun e => (by cases e), fun hb => ?_⟩⟩
      obtain ⟨b, hb⟩ := hb
      rcases hb with ⟨e, -⟩ | ⟨B', e, hb⟩
      · cases e
      · cases e; rw [h] at hb; cases hb
    | some b =>
      exact ⟨Bool.true, by simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, h,
        boolAtom], iff_of_true rfl ⟨b, Or.inr ⟨B, rfl, h⟩⟩⟩

/-- `map_only?/1` on the static part of a gradual map type of a group runs. -/
theorem map_onlyGP {Nd L : List Term} {N J KJ : Nat} (plJ : GPkgL Nd L N J KJ) {Z : List (Term × Term)}
    (tZ : TDA Nd L N (J + 1) (.map Z)) {m : Nat} (hm : KJ ≤ m) :
    ∃ b : Bool, Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map Z) = .ok (boolAtom b) := by
  have sX := tda_succ_fields plJ.pk.gc.shape tZ
  have tR : TDA Nd L N (J + 1) (.map (rmM Z)) := tda_map (descrC_rmM sX) (hashD_rmM (tda_hashD tZ))
  refine ⟨bp (∀ w, ¬GDen Nd L N (J + 1) (.map (rmM Z)) w), ?_⟩
  simp only [Elixir.Module.Types.Descr.«map_only?/1», Erlang.maps.«remove/2», Lynx.Except.ok_bind,
    equalExact_eq_decide]
  exact g_empty1 plJ.pk tR hm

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
theorem g_gupd_runGP {X : List (Term × Term)} {Dy value rS Sd fs rd : Term}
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
      (res = .atom "badmap" ∨
        bS = Bool.true ∧ (∃ b, MFieldOfKG Dy b) ∧ ∃ Yd fd, rd = .tuple #[.map [], .map Yd, .nil, fd] ∧
          (((fd = .atom "false" ∨ fd = .atom "nil") ∧ res = .tuple #[.atom "error", .nil]) ∨
            ¬(fd = .atom "false" ∨ fd = .atom "nil") ∧ ∃ c, res = .tuple #[.map [(.atom "dynamic", .map [])], c, .nil] ∧
              GGT Nd Ty c ∧ F 1 (lower c) ∧ F 1 (upper c) ∧
              (∀ w, TDen Nd Ty (lower c) w ↔ TDen Nd Ty Sd w) ∧
              ∀ w, TDen Nd Ty (upper c) w ↔ TDen Nd Ty (.map Yd) w)) := by
  obtain ⟨bS, mo⟩ := map_onlyGP plJ tS (m := m) (by omega)
  obtain ⟨bk, kD, hbk⟩ := descr_keyGP shD
  by_cases bad : bS = Bool.false ∨ bk = Bool.false
  · exact ⟨bS, _, mo, gupd_badGP hD mo kD bad, Or.inl rfl⟩
  obtain ⟨rfl, rfl⟩ : bS = Bool.true ∧ bk = Bool.true := by
    cases bS <;> cases bk <;> simp_all
  have mo' : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (.atom "true") := mo
  have kD' : Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "map") = .ok (.atom "true") := kD
  have hSt : Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map (rmDyn X)) s (forceOp value)
      (.atom "false") (.atom "true") = .ok rS := hS Bool.true
  have hdf : Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy s (forceOp value)
      (.atom "false") (.atom "false") = .ok rd := hd Bool.false
  rcases dd with rfl | nb | ⟨Yd, fd, rfl, tYd, sYd, eYd, incl⟩
  · exact ⟨_, _, mo, gupd_badDGP hD mo' kD' hdf, Or.inl rfl⟩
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

end

end Elixir.STTDescrProofsTest.Nest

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

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_put_upper_static_key` for every recursive group (`g_put_upper_static_keyGP`). -/

theorem canon_nilGP : Canonical (.map []) := .map [] List.Pairwise.nil (by simp) (by simp)

theorem eq_reflGP (d : Dispatcher) (u : Term) :
    Elixir.Module.Types.Descr.«equal?/2» d u u = .ok (.atom "true") := by
  simp [Elixir.Module.Types.Descr.«equal?/2», Lynx.Except.orElse, Erlang.erlang.«==/2», Term.true]

/-- The static put at the upper bounds: on the top type `:badmap`, otherwise the update on the static map type. -/
theorem upper_put_caseGP {m : Nat} {Dy key v : Term} {rs : List Term} {neg : Term} {ds : List Term} {u : Term}
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok (splitT rs neg ds))
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (shD : Dy = .atom "term" ∨ ∃ B, Dy = .map B ∧ mapLookup B (.atom "dynamic") = none)
    (stat : ∀ B, Dy = .map B → ∃ r, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B)
      (splitT rs neg ds) (forceOp v) (.atom "false") = .ok r ∧ (r = .atom "badmap" ∨ ∃ Y,
        putRes r = .ok (.tuple #[.atom "ok", Y]) ∧ Elixir.Module.Types.Descr.«equal?/2» (D m) u Y = .ok (.atom "true"))) :
    ∃ r, Elixir.Module.Types.Descr.«map_put/3» (D m) Dy key v = .ok r ∧
      (r = .atom "badmap" ∨ ∃ Y, r = .tuple #[.atom "ok", Y] ∧
        Elixir.Module.Types.Descr.«equal?/2» (D m) u Y = .ok (.atom "true")) := by
  rcases shD with rfl | ⟨B, rfl, -⟩
  · exact ⟨_, by simp [Elixir.Module.Types.Descr.«map_put/3»], Or.inl rfl⟩
  obtain ⟨r, rr, h⟩ := stat B rfl
  have ps := put_static_value (X := B) hk sv
  rw [rr] at ps
  rcases h with rfl | ⟨Y, hY, eq⟩
  · exact ⟨_, by rw [ps]; simp [putRes], Or.inl rfl⟩
  · exact ⟨_, by rw [ps]; exact hY, Or.inr ⟨Y, rfl, eq⟩⟩

/-- Putting a gradual value: the put of its dynamic part into the type holding the map type's upper bound as dynamic
part, whose upper bound is the put at the upper bounds. -/
theorem g_put_upper_gvalGP {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {X Zv : List (Term × Term)} {Dv key : Term} (hZ : mapLookup Zv (.atom "dynamic") = some Dv)
    (cDv : Canonical Dv) (hDv : «arrows_static?/2» Dv (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (svD : Dv = .atom "term" ∨ ∃ Z, Dv = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (cS : Canonical (.map (rmDyn X)))
    (hS : «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (cY : Canonical (upper (.map X)))
    (hY : «arrows_static?/2» (upper (.map X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (shY : upper (.map X) = .atom "term" ∨ ∃ B, upper (.map X) = .map B ∧ mapLookup B (.atom "dynamic") = none)
    (ck : Canonical key) (hk : «arrows_static?/2» key (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∃ res, Elixir.Module.Types.Descr.«map_put/3» (D m) (.map X) key (.map Zv) = .ok res ∧
      (res = .atom "badmap" ∨ ∃ R, res = .tuple #[.atom "ok", R] ∧ UpperOkGP m (.map X) key (.map Zv) R) := by
  have hD' : mapLookup (dynG X) (.atom "dynamic") = some (upper (.map X)) := by simp [dynG, mapLookup, upper]
  have e0 : rmDyn (dynG X) = [] := by simp [dynG, rmDyn]
  have cS' : Canonical (.map (rmDyn (dynG X))) := by rw [e0]; exact canon_nilGP
  obtain ⟨B, rs, neg, ds, rk, run⟩ := g_gput_upper_runGP cn rn d hD' cS' cY ck cDv (Or.inl e0) hY (Or.inl e0) hk hDv
    [rmDyn X] (by simpa using cS) (by simpa using hS)
  have ubX : ∀ dd, Elixir.Module.Types.Descr.«upper_bound/1» dd (.map X) = .ok (upper (.map X)) := fun dd =>
    upper_bound_run (Or.inr ⟨X, rfl, fun Dy h => by
      have e : upper (.map X) = Dy := upper_dyn h
      rw [e] at shY
      rcases shY with rfl | ⟨B, rfl, -⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨B, rfl⟩⟩)
  refine ⟨B, fun m hm => ?_⟩
  obtain ⟨mos, res, rres, hres⟩ := run m hm
  obtain ⟨b, mo⟩ := mos (rmDyn X) (by simp)
  cases b
  · exact ⟨_, put_gradual_value_bad (rk m hm) hZ mo, Or.inl rfl⟩
  have pv := put_gradual_value (rk m hm) hZ mo
  rw [rres] at pv
  rcases hres with rfl | ⟨R, u, hR, hu, stat⟩
  · exact ⟨_, by rw [pv]; simp [putRes], Or.inl rfl⟩
  obtain ⟨r, rr, hr⟩ := upper_put_caseGP (rk m hm) svD shY stat
  exact ⟨_, by rw [pv]; exact hR, Or.inr ⟨R, rfl, u, _, Dv, r, hu, ubX _, ub_dynGP hZ svD _, rr, hr⟩⟩

/-- On gradual map types of a group, the upper bound of putting at a static key type is the put at the upper
bounds. -/
theorem g_put_upper_static_keyGP {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key value : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hk : «arrows_static?/2» key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (hGv : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) value (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∃ res, Elixir.Module.Types.Descr.«map_put/3» (D m) map key value = .ok res ∧
      (res = .atom "badmap" ∨ ∃ R, res = .tuple #[.atom "ok", R] ∧ UpperOkGP m map key value R) := by
  obtain ⟨BG, hG'⟩ := hG
  obtain ⟨BV, hGv'⟩ := hGv
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, -⟩ := recursive_group_pkgL cn rn [map, value]
  rcases gradual_casesGP cn mt₀ cv (hx₀ _ (by simp)) hGv' with ⟨hvs, sv⟩ |
    ⟨Zv, Dv, rfl, hZ, -, cDv, -, hDv, -⟩
  · rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, hI⟩
    · -- A static map type and a static value: the put is static.
      rcases sm with rfl | ⟨X, rfl, sX⟩
      · exact ⟨0, fun m _ => ⟨_, by simp [Elixir.Module.Types.Descr.«map_put/3»], Or.inl rfl⟩⟩
      obtain ⟨B₀, rs, neg, ds, -, -, -, none | ⟨Nd, L, N, J, X', Y, e, rr, po⟩⟩ :=
        g_dput_setupPK cn rn d cm ck cv hs hk hvs
      · exact ⟨B₀, fun m hm => ⟨_, none m hm, Or.inl rfl⟩⟩
      cases e
      exact ⟨B₀, fun m hm => ⟨_, rr m hm, Or.inr ⟨_, rfl, .map Y, .map X, value, _,
        ub_staticGP (Or.inr ⟨Y, rfl, po.sDY⟩) _, ub_staticGP (Or.inr ⟨X, rfl, sX⟩) _, ub_staticGP sv _, rr m hm,
        Or.inr ⟨_, rfl, eq_reflGP _ _⟩⟩⟩⟩
    · -- A gradual map type and a static value.
      have shD := (arrows_static_tda cn mt₀ (d + 1) hDy cDy (hashD_of_lookup (hx₀ _ (by simp)) hD)).2
      obtain ⟨B, rs, neg, ds, rk, run⟩ := g_gput_upper_runGP cn rn d hD cS cDy ck cv (Or.inr hS) hDy
        (Or.inr ⟨BG, hI⟩) hk hvs [] (by simp) (by simp)
      refine ⟨B, fun m hm => ?_⟩
      obtain ⟨-, res, rres, hres⟩ := run m hm
      have pv := put_static_value (X := X) (rk m hm) sv
      rw [rres] at pv
      rcases hres with rfl | ⟨R, u, hR, hu, stat⟩
      · exact ⟨_, by rw [pv]; simp [putRes], Or.inl rfl⟩
      obtain ⟨r, rr, hr⟩ := upper_put_caseGP (rk m hm) sv shD stat
      exact ⟨_, by rw [pv]; exact hR, Or.inr ⟨R, rfl, u, Dy, value, r, hu, ub_dynGP hD shD _, ub_staticGP sv _, rr, hr⟩⟩
  -- A gradual value.
  have svD := (arrows_static_tda cn mt₀ d hDv cDv (hashD_of_lookup (hx₀ _ (by simp)) hZ)).2
  rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, -⟩
  · rcases sm with rfl | ⟨X, rfl, sX⟩
    · exact ⟨0, fun m _ => ⟨_, by simp [Elixir.Module.Types.Descr.«map_put/3»], Or.inl rfl⟩⟩
    have uX : upper (.map X) = .map X := upper_static sX
    have rX : rmDyn X = X := rmDyn_static sX
    exact g_put_upper_gvalGP cn rn d hZ cDv hDv svD (by rw [rX]; exact cm) (by rw [rX]; exact hs)
      (by rw [uX]; exact cm) (by rw [uX]; exact hs) (by rw [uX]; exact Or.inr ⟨X, rfl, sX⟩) ck hk
  · have uX : upper (.map X) = Dy := upper_dyn hD
    have shD := (arrows_static_tda cn mt₀ (d + 1) hDy cDy (hashD_of_lookup (hx₀ _ (by simp)) hD)).2
    exact g_put_upper_gvalGP cn rn d hZ cDv hDv svD cS hS (by rw [uX]; exact cDy) (by rw [uX]; exact hDy)
      (by rw [uX]; exact shD) ck hk

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_static_dnf/6` forcing a static value at required atoms inside a negated set and at the atoms outside
it (the split a gradual key type with static atoms and dynamic negated atoms gives), over the leveled classes of a
group, with results fixed at every call depth from a bound on (the phase-1 `negreq_static_dnf` and its empty-value
form): the box of the negated set, then the puts at the required atoms, all united. -/

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4))
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
  (subcB : ∀ {a b}, B a → B b → (∀ v, den a v → den b v) → ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true"))
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
include ob mz obT mono sub fT fN ops inB subcB cv

/-- The puts at required atoms after the box of a negated set, whose map field is `oc`: the union of the map fields
of the puts at the atoms with the box. -/
theorem negreq_finGK {v : Term} (hv : B v) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w)
    (A : List String) (j : Nat) (hM : j + fcost lines + A.length + 1 ≤ M) (oc : Option Term)
    (foc : ∀ c, oc = some c → MField (F j) c) (S : MW V → Prop)
    (soc : ∀ w, (∃ c, oc = some c ∧ denMF Ty den c w = Bool.true) ↔ S w) (bdd s : Term)
    (hrun : ∀ n, K + 4 ≤ n → ∀ (Y : Term) (bs : List Term) (r : Term),
      Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
        (.tuple #[.map [], Term.list oc.toList, .nil, .atom "true"]) (Term.list lines) (Term.list (A.map Term.atom))
        (forceOp v) (.atom "true") (.atom "true") (.atom "false") (.atom "true") =
        .ok (.tuple #[.map [], Term.list (bs ++ oc.toList), .nil, .atom "true"]) →
      Elixir.Module.Types.Descr.«map_union_all/1» (D (n + 6)) (Term.list (bs ++ oc.toList)) = .ok r →
      (r = .atom "bdd_bot" → Y = .map []) → (r ≠ .atom "bdd_bot" → Y = .map [(.atom "map", r)]) →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines) s (forceOp v)
        (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Y, .nil, .atom "true"])) :
    ∃ Y, (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines) s
        (forceOp v) (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Y, .nil, .atom "true"])) ∧
      ((Y = .map [] ∧ ∀ w, ¬(UnionS den (fun u => ∃ L ∈ lines, InMLine den L u) (fun a => a ∈ A) v w ∨ S w)) ∨
        ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.true ↔
          UnionS den (fun u => ∃ L ∈ lines, InMLine den L u) (fun a => a ∈ A) v w ∨ S w) := by
  have fty : ∀ {j : Nat} {c : Term}, MField (F j) c → MField Ty c := fun h =>
    OField.mono (fun _ h => MLit.mono (fun _ h => sub h) h) h
  obtain ⟨bs, rbs, fbs, lbs, sbs⟩ := union_namedPK ob mz obT mono inB (fun h => sub (inB h)) sub
    (fun S i hi => (ops S i hi).toU) cv hv lines hl (by omega) A oc.toList Bool.true
  have lo : (bs ++ oc.toList).length ≤ A.length + 1 := by
    cases oc <;> simp <;> omega
  obtain ⟨r, rr, fr, -, sr⟩ := munion_allLU obT mono sub (fun S i hi => (ops S i hi).toU) (ok := fun _ => True)
    (mergeOk_true obT) (A.length + 1) (j + fcost lines) (bs ++ oc.toList) lo (by omega)
    (fun b mb => by
      have fb : MField (F (j + fcost lines)) b := by
        rcases List.mem_append.mp mb with mb | mb
        · exact mfield_lvl mono (Nat.le_add_left _ _) (fbs b mb)
        · cases oc with
          | none => simp at mb
          | some c => simp at mb; subst mb; exact mfield_lvl mono (Nat.le_add_right _ _) (foc _ rfl)
      exact ⟨fb, OField.mono (fun _ _ => trivial) fb⟩)
  have unionSem : ∀ w, (∃ a ∈ A, PutAt den v a w ∧ ∃ L ∈ lines, ∃ o, InMLine den L (setK a o w)) ↔
      UnionS den (fun u => ∃ L ∈ lines, InMLine den L u) (fun a => a ∈ A) v w := fun w => by
    simp only [UnionS]
    constructor
    · rintro ⟨a, ma, p, L, mL, o, h⟩; exact ⟨a, ma, p, o, L, mL, h⟩
    · rintro ⟨a, ma, p, o, L, mL, h⟩; exact ⟨a, ma, p, L, mL, o, h⟩
  have sem : ∀ w, denMF Ty den r w = Bool.true ↔
      UnionS den (fun u => ∃ L ∈ lines, InMLine den L u) (fun a => a ∈ A) v w ∨ S w := fun w => by
    rw [sr, ← unionSem, ← sbs, ← soc]
    simp only [List.mem_append]
    constructor
    · rintro ⟨b, mb | mb, hb⟩
      · exact Or.inl ⟨b, mb, hb⟩
      · cases oc with
        | none => simp at mb
        | some c => simp at mb; subst mb; exact Or.inr ⟨_, rfl, hb⟩
    · rintro (⟨b, mb, hb⟩ | ⟨c, rfl, hc⟩)
      · exact ⟨b, Or.inl mb, hb⟩
      · exact ⟨c, Or.inr (by simp), hc⟩
  have run : ∀ n, K + 4 ≤ n → ∀ Y, (r = .atom "bdd_bot" → Y = .map []) →
      (r ≠ .atom "bdd_bot" → Y = .map [(.atom "map", r)]) →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines) s (forceOp v)
        (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Y, .nil, .atom "true"]) := fun n hn Y h₁ h₂ =>
    hrun n hn Y bs r (by simpa [boolAtom] using rbs (n + 2) (by omega)) (rr (n + 6) (by omega)) h₁ h₂
  by_cases bot : r = .atom "bdd_bot"
  · refine ⟨.map [], fun n hn => run n hn _ (fun _ => rfl) (fun h => absurd bot h), Or.inl ⟨rfl, fun w h => ?_⟩⟩
    have := (sem w).mpr h; rw [bot] at this; simp [denMF_bot] at this
  · exact ⟨.map [(.atom "map", r)], fun n hn => run n hn _ (fun h => absurd h bot) (fun _ => rfl),
      Or.inr ⟨r, rfl, fty fr, sem⟩⟩

/-- `map_update_static_dnf/6` putting a non-empty static value at required atoms inside a negated set, at the atoms
outside it and at the domains, the same at every call depth from a bound on. -/
theorem negreq_static_dnfGK (bdd : Term) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hne : lines ≠ []) {v : Term} (hv : B v)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z) (vne : ∃ x, den v x) (N : List (Term × Term))
    (hNa : ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) (ks : List String)
    (hR : ∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) bdd =
      .ok (Term.list (ks.map Term.atom)))
    (hks : ∀ s ∈ ks, mapLookup N (.atom s) = none)
    (lnKS : ∀ L ∈ lines, ∀ s, LineNames L s → mapLookup N (.atom s) ≠ none ∨ s ∈ ks)
    (ds : List Term) (hds : ∀ d ∈ ds, ∃ s ∈ domainKinds, d = .atom s) (hat : .atom "atom" ∈ ds)
    (A : List String) (hA : ∀ a ∈ A, mapLookup N (.atom a) ≠ none) (hM : dputLvl lines (A.map Term.atom) ≤ M) :
    ∃ Y, (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (.tuple #[Term.list (A.map Term.atom), .nil, .map N, Term.list ds, .nil]) (forceOp v) (.atom "false")
        (.atom "true") = .ok (.tuple #[.map [], Y, .nil, .atom "true"])) ∧
      ((Y = .map [] ∧ ∀ w, ¬(UnionS den (fun u => ∃ L ∈ lines, InMLine den L u) (fun a => a ∈ A) v w ∨
          NegSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) ds v w)) ∨
        ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.true ↔
          UnionS den (fun u => ∃ L ∈ lines, InMLine den L u) (fun a => a ∈ A) v w ∨
          NegSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) ds v w) := by
  have hM' : negLvl lines + fcost lines + A.length + 1 ≤ M := by unfold dputLvl at hM; simpa using hM
  have keysN := setStrs_keys hNa
  obtain ⟨R', rR', -, mR'⟩ := usort_atoms (ks.map Term.atom ++ (setStrs N).map Term.atom) (fun k mk => by
    rcases List.mem_append.mp mk with mk | mk <;> obtain ⟨s, -, rfl⟩ := List.mem_map.mp mk <;> exact ⟨s, rfl⟩)
  obtain ⟨AK, rfl⟩ : ∃ AK : List String, R' = AK.map Term.atom := by
    have aR : ∀ r ∈ R', ∃ s, r = .atom s := fun r mr => by
      rcases List.mem_append.mp ((mR' r).mp mr) with mk | mk <;> obtain ⟨s, -, rfl⟩ := List.mem_map.mp mk <;>
        exact ⟨s, rfl⟩
    clear rR' mR'
    induction R' with
    | nil => exact ⟨[], rfl⟩
    | cons r rs ih =>
      obtain ⟨s, rfl⟩ := aR r List.mem_cons_self
      obtain ⟨B, rfl⟩ := ih fun x mx => aR x (List.mem_cons_of_mem _ mx)
      exact ⟨s :: B, rfl⟩
  have hAK : ∀ s, s ∈ AK ↔ s ∈ ks ∨ s ∈ setStrs N := fun s => by
    have := mR' (.atom s); simp at this; exact this
  obtain ⟨Ks, rKs, mKs, ndKs, subKs, lenKs⟩ := kinds_usort ds hds
  have appNil : ∀ a : List Term, Erlang.erlang.«++/2» (Term.list a) .nil = .ok (Term.list a) := fun a => by
    simpa using append_list a []
  have kdA' : List.foldl (fun acc y => List.eraseP (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc)
      (ks.map Term.atom) (A.map Term.atom) = ks.map Term.atom := by
    have : ∀ B : List String, (∀ a ∈ B, a ∈ A) → List.foldl (fun acc y => List.eraseP
        (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc) (ks.map Term.atom) (B.map Term.atom) =
          ks.map Term.atom := by
      intro B
      induction B with
      | nil => intro _; rfl
      | cons b B ih =>
        intro hB
        simp only [List.map_cons, List.foldl_cons]
        rw [List.eraseP_of_forall_not]
        · exact ih fun a m => hB a (List.mem_cons_of_mem _ m)
        · intro x mx
          obtain ⟨k, mk, rfl⟩ := List.mem_map.mp mx
          simp only [decide_eq_true_eq, compareExact_eq_atom]
          intro e
          injection e with e
          subst e
          exact hA k (hB k List.mem_cons_self) (hks k mk)
    exact this A fun a m => m
  have kdA : Erlang.erlang.«--/2» (Term.list (ks.map Term.atom)) (Term.list (A.map Term.atom)) =
      .ok (Term.list (ks.map Term.atom)) := by
    simp [Erlang.erlang.«--/2», kdA']
  have kd0 : Erlang.erlang.«--/2» (Term.list (ks.map Term.atom)) .nil = .ok (Term.list (ks.map Term.atom)) := by
    simp [Erlang.erlang.«--/2», Term.properList?]
  have dsCmp : Term.compare ((Term.list ds).fuel .nil) (Term.list ds) .nil ≠ .eq := by
    cases ds with
    | nil => simp at hat
    | cons d ds => rw [Lynx.Term.compare_step]; simp [Lynx.Term.Compare.compareStep]
  have lenK : Erlang.erlang.«length/1» (Term.list (Ks.map Term.atom)) = .ok (.integer (Ks.length : Int)) := by
    simpa using length_list (Ks.map Term.atom)
  have aK : "atom" ∈ Ks := (mKs _).mpr hat
  have hks' : ∀ s ∈ ks, s ∉ setStrs N := fun s m h => setStrs_mem.mp h (hks s m)
  have lnKS' : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ setStrs N ∨ s ∈ ks := fun L mL s h =>
    (lnKS L mL s h).imp setStrs_mem.mpr id
  have runs := fun n => named_keys_skip (n + 5) lines (ks.map Term.atom) (v := v)
  -- The puts at the required atoms after the box, with map field `oc`, from its maps.
  have finish : ∀ (j : Nat) (oc : Option Term) (S : MW V → Prop), j ≤ negLvl lines →
      (∃ R₀, MapsDL (F j) Ty den R₀ S ∧ mapLookup R₀ (.atom "map") = oc) →
      (∀ w, S w ↔ NegSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) ds v w) →
      (∀ n, K + 4 ≤ n → ∀ (Y : Term) (bs : List Term) (r : Term),
        Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
          (.tuple #[.map [], Term.list oc.toList, .nil, .atom "true"]) (Term.list lines)
          (Term.list (A.map Term.atom)) (forceOp v) (.atom "true") (.atom "true") (.atom "false") (.atom "true") =
          .ok (.tuple #[.map [], Term.list (bs ++ oc.toList), .nil, .atom "true"]) →
        Elixir.Module.Types.Descr.«map_union_all/1» (D (n + 6)) (Term.list (bs ++ oc.toList)) = .ok r →
        (r = .atom "bdd_bot" → Y = .map []) → (r ≠ .atom "bdd_bot" → Y = .map [(.atom "map", r)]) →
        Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
          (.tuple #[Term.list (A.map Term.atom), .nil, .map N, Term.list ds, .nil]) (forceOp v) (.atom "false")
          (.atom "true") = .ok (.tuple #[.map [], Y, .nil, .atom "true"])) →
      ∃ Y, (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
          (.tuple #[Term.list (A.map Term.atom), .nil, .map N, Term.list ds, .nil]) (forceOp v) (.atom "false")
          (.atom "true") = .ok (.tuple #[.map [], Y, .nil, .atom "true"])) ∧
        ((Y = .map [] ∧ ∀ w, ¬(UnionS den (fun u => ∃ L ∈ lines, InMLine den L u) (fun a => a ∈ A) v w ∨
            NegSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) ds v w)) ∨
          ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.true ↔
            UnionS den (fun u => ∃ L ∈ lines, InMLine den L u) (fun a => a ∈ A) v w ∨
            NegSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) ds v w) := by
    intro j oc S hj ⟨R₀, m₀, l₀⟩ hS hrun
    refine negreq_finGK ob mz obT mono sub fT fN ops inB subcB cv hv lines hl A (negLvl lines) hM' oc
      (fun c e => mfield_lvl mono hj (m₀.2.1 c (l₀.trans e))) _ (fun w => ?_) bdd _ hrun
    rw [← hS w, ← m₀.2.2 w, l₀]
  by_cases full : FullDs ds
  · have hL : Ks.length = 12 := lenKs.mpr full
    have hL' : ((Ks.length : Int) = 12) := by omega
    obtain ⟨NK, oR, hRb, akNK, lnNK, orNK⟩ := box_runAllPK ob mz obT mono sub fT fN ops inB lines bdd hl hne hv vne ks
      AK Ks subKs aK hL (by unfold negLvl at hM'; omega)
    have bridge : ∀ w, (BoxSynD den lines ks NK Ks v w ∧ w ≠ wNone) ↔
        NegSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) ds v w := fun w => by
      rw [boxSynD_iffO ob lines hl hne v (setStrs N) ks AK NK Ks aK hks' hAK akNK lnNK orNK lnKS' w]
      have eq : (fun d => d ∈ Ks) = (fun d => Term.atom d ∈ ds) := funext fun d => propext (mKs d)
      simp only [NegSem, full, true_and, not_true_eq_false, false_and, or_false, eq]
    refine finish _ oR _ (by unfold negLvl; omega)
      (let ⟨R, _, mR, lR⟩ := hRb (K + 4) (Nat.le_refl _); ⟨R, mR, lR⟩) bridge (fun n hn Y bs r rbs rr hY₁ hY₂ => ?_)
    · obtain ⟨U, rR, MM, lU⟩ := hRb (n + 2) (by omega)
      unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
      simp [hR n hn, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, kd0, kdA,
        Erlang.erlang.«not/1», Erlang.sets.«to_list/1», Erlang.maps.«keys/1», keysN, appNil, append_list, rR', rKs]
      simp [dsCmp, lenK]
      simp [hL', rR, Erlang.erlang.«element/2»]
      cases oR with
      | none =>
        obtain rfl := mapsDL_nonePK MM lU
        simp only [Option.toList, List.append_nil] at rbs rr
        simp [Term.list] at rbs rr ⊢
        simp [rbs, runs, rr]
        by_cases bot : r = .atom "bdd_bot"
        · obtain rfl := hY₁ bot; subst bot; rfl
        · obtain rfl := hY₂ bot
          split
          · exact absurd rfl bot
          · rfl
      | some c =>
        obtain ⟨ne, lc⟩ : U ≠ [] ∧ mapLookup U (.atom "map") = some c :=
          ⟨fun e => by subst e; simp [mapLookup] at lU, lU⟩
        simp only [Option.toList] at rbs rr
        simp [ne, getMapKeys_single, lc, Term.list, rbs, runs, rr] at rbs rr ⊢
        by_cases bot : r = .atom "bdd_bot"
        · obtain rfl := hY₁ bot; subst bot; rfl
        · obtain rfl := hY₂ bot
          split
          · exact absurd rfl bot
          · rfl
  · have hL : Ks.length ≠ 12 := fun h => full (lenKs.mp h)
    have hL' : ¬((Ks.length : Int) = 12) := by omega
    let Ws := Ks.filter (· ≠ "atom")
    have mWs : ∀ s, s ∈ Ws ↔ s ∈ Ks ∧ s ≠ "atom" := fun s => by simp [Ws]
    obtain ⟨NK, res, rres, akNK, lnNK, orNK, hres⟩ := box_runDPK ob mz obT mono sub fT fN ops inB lines bdd hl hne hv sv
      vne ks AK ["atom"] (by simp [domainKinds]) (by simp) (by simp) (by unfold negLvl at hM'; omega)
    obtain ⟨R₁, rfl, m₁⟩ := mapsD_boxL hres
    -- The box at atoms is the box updating no other kind.
    have semBox : ∀ w, (BoxSynD den lines ks NK ["atom"] v w ∧ ¬UnsetSemD den ks AK ["atom"] v w) ↔
        BoxP den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (fun _ => False) v w := fun w => by
      rw [boxSynD_iffO ob lines hl hne v (setStrs N) ks AK NK ["atom"] (by simp) hks' hAK akNK lnNK orNK lnKS' w,
        unsetSemD_iff den v (setStrs N) ks AK ["atom"] (by simp) hks' hAK w]
      have nk : ∀ k : Fin 11, (domKind k ∈ ["atom"]) ↔ False := fun k => by simp [domKind_ne_atom k]
      simp only [BoxP, BoxD, UnsetD, nk]
    have kindsWs : ∀ k : Fin 11, domKind k ∈ Ws ↔ domKind k ∈ dsStrs ds := fun k => by
      rw [mWs, mKs, dsStrs_mem]; simp [domKind_ne_atom k]
    by_cases wn : Ws = []
    · have noK : ¬∃ k, .atom (domKind k) ∈ ds := fun ⟨k, hk⟩ => by
        have := (kindsWs k).mpr (dsStrs_mem.mpr hk); rw [wn] at this; simp at this
      have wn' : List.filter (fun x => !decide (x = "atom")) Ks = [] := by
        have := wn; simp only [Ws] at this; simpa using this
      have bridge : ∀ w, (BoxSynD den lines ks NK ["atom"] v w ∧ ¬UnsetSemD den ks AK ["atom"] v w) ↔
          NegSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) ds v w := fun w => by
        rw [semBox w]; simp [NegSem, full, noK]
      refine finish _ (mapLookup R₁ (.atom "map")) _ (by unfold negLvl; omega) ⟨R₁, m₁, rfl⟩ bridge
        (fun n hn Y bs r rbs rr hY₁ hY₂ => ?_)
      · have rres := rres (n + 2) (by omega)
        simp only [List.map, Term.list] at rres
        have part := partition_atom (n + 5) Ks
        rw [filter_eq_single ndKs aK] at part
        unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
        simp [hR n hn, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, kd0, kdA,
          Erlang.erlang.«not/1», Erlang.sets.«to_list/1», Erlang.maps.«keys/1», keysN, appNil, append_list, rR', rKs]
        simp [dsCmp, lenK]
        simp [hL', part, rres, wn', Erlang.erlang.«element/2»]
        generalize hoc : mapLookup R₁ (.atom "map") = oc at rbs rr
        cases oc with
        | none =>
          obtain rfl := mapsDL_nonePK m₁ hoc
          simp only [Option.toList, List.append_nil] at rbs rr
          simp [Term.list] at rbs rr ⊢
          simp [rbs, runs, rr]
          by_cases bot : r = .atom "bdd_bot"
          · obtain rfl := hY₁ bot; subst bot; rfl
          · obtain rfl := hY₂ bot
            split
            · exact absurd rfl bot
            · rfl
        | some c =>
          obtain ⟨ne, lc⟩ : R₁ ≠ [] ∧ mapLookup R₁ (.atom "map") = some c :=
            ⟨fun e => by subst e; simp [mapLookup] at hoc, hoc⟩
          simp only [Option.toList] at rbs rr
          simp [ne, getMapKeys_single, lc, Term.list, rbs, runs, rr] at rbs rr ⊢
          by_cases bot : r = .atom "bdd_bot"
          · obtain rfl := hY₁ bot; subst bot; rfl
          · obtain rfl := hY₂ bot
            split
            · exact absurd rfl bot
            · rfl
    · have hD' : ∀ d ∈ Ws, d ∈ domainKinds := fun d md => subKs d ((mWs d).mp md).1
      have hA' : "atom" ∉ Ws := fun m => ((mWs _).mp m).2 rfl
      obtain ⟨oW, hW⟩ := widen_runPK obT mono sub fT fN ops inB ob subcB hv vne Ws hA' hD' wn lines
        (fun L mL => (hl L mL).1) (by unfold negLvl at hM'; omega)
      have j₁ : ∀ x, mapLookup R₁ (.atom "map") = some x →
          MField (F (boxLvl lines + mapClimb 1 1 + wlev lines)) x := fun x e =>
        (m₁.mono fun h => lvl_le mono (by omega) h).2.1 x e
      have j₂ : ∀ y, oW = some y → MField (F (boxLvl lines + mapClimb 1 1 + wlev lines)) y := fun y e => by
        obtain ⟨R, -, mR, lR⟩ := hW K (Nat.le_refl _)
        exact (mR.mono fun h => lvl_le mono (by omega) h).2.1 y (lR.trans e)
      obtain ⟨oU, hU⟩ := mapsD_unionPK obT mono sub fT fN ops (j := boxLvl lines + mapClimb 1 1 + wlev lines)
        (by unfold negLvl at hM'; omega) _ oW j₁ j₂
      have wsCmp : Term.compare ((Term.list (Ws.map Term.atom)).fuel .nil) (Term.list (Ws.map Term.atom)) .nil ≠ .eq := by
        cases h : Ws with
        | nil => exact absurd h wn
        | cons d ds => rw [Lynx.Term.compare_step]; simp [Term.list, Lynx.Term.Compare.compareStep]
      have someK : ∃ k, .atom (domKind k) ∈ ds := by
        obtain ⟨d, md⟩ := List.exists_mem_of_ne_nil _ wn
        obtain ⟨k, rfl⟩ := domKind_of (hD' d md) ((mWs d).mp md).2
        exact ⟨k, dsStrs_mem.mp ((kindsWs k).mp md)⟩
      have bridge : ∀ w, ((BoxSynD den lines ks NK ["atom"] v w ∧ ¬UnsetSemD den ks AK ["atom"] v w) ∨
          ((∃ L ∈ lines, WLine den L Ws v w) ∧ w ≠ wNone)) ↔
          NegSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) ds v w := fun w => by
        rw [semBox w, wlines_domcW obT (fun h => sub (inB h)) (fun L mL => (hl L mL).1) hA' hD' w]
        simp only [NegSem, full, false_and, false_or, not_false_eq_true, true_and, someK]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (domC_mono_k (fun u h => h) (fun k m => (kindsWs k).mp m) (fun x h => h) h)
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (domC_mono_k (fun u h => h) (fun k m => (kindsWs k).mpr m) (fun x h => h) h)
      have atN : ∀ n, K + 4 ≤ n → ∃ R₂ U, Elixir.Module.Types.Descr.«map_update_widen/3» (D (n + 6))
          (Term.list lines) (Term.list (Ws.map Term.atom)) (forceOp v) = .ok (.map R₂) ∧
          Elixir.Module.Types.Descr.«opt_union/2» (D (n + 6)) (.map R₁) (.map R₂) = .ok (.map U) ∧
          MapsDL (F (boxLvl lines + mapClimb 1 1 + wlev lines + 1)) Ty den U
            (fun w => (BoxSynD den lines ks NK ["atom"] v w ∧ ¬UnsetSemD den ks AK ["atom"] v w) ∨
              ((∃ L ∈ lines, WLine den L Ws v w) ∧ w ≠ wNone)) ∧ mapLookup U (.atom "map") = oU := by
        intro n hn
        obtain ⟨R₂, rW, m₂, l₂⟩ := hW (n + 1) (by omega)
        obtain ⟨U, rU, MM, lU⟩ := hU (n + 5) (by omega) (m₁.mono fun h => lvl_le mono (by omega) h)
          (m₂.mono fun h => lvl_le mono (by omega) h) rfl l₂
        exact ⟨R₂, U, rW, rU, MM, lU⟩
      refine finish _ oU _ (by unfold negLvl; omega)
        (let ⟨_, U, _, _, MM, lU⟩ := atN (K + 4) (Nat.le_refl _); ⟨U, MM, lU⟩) bridge
        (fun n hn Y bs r rbs rr hY₁ hY₂ => ?_)
      · obtain ⟨R₂, U, rW, rU, MM, lU⟩ := atN n hn
        have rres := rres (n + 2) (by omega)
        simp only [List.map, Term.list] at rres
        have part := partition_atom (n + 5) Ks
        rw [filter_eq_single ndKs aK] at part
        have wsCmp := wsCmp
        unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
        simp [hR n hn, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, kd0, kdA,
          Erlang.erlang.«not/1», Erlang.sets.«to_list/1», Erlang.maps.«keys/1», keysN, appNil, append_list, rR', rKs]
        simp [dsCmp, lenK]
        simp [hL', part, rres, Erlang.erlang.«element/2»]
        simp [Ws] at wsCmp rW
        simp [wsCmp, rW, rU]
        cases oU with
        | none =>
          obtain rfl := mapsDL_nonePK MM lU
          simp only [Option.toList, List.append_nil] at rbs rr
          simp [Term.list] at rbs rr ⊢
          simp [rbs, runs, rr]
          by_cases bot : r = .atom "bdd_bot"
          · obtain rfl := hY₁ bot; subst bot; rfl
          · obtain rfl := hY₂ bot
            split
            · exact absurd rfl bot
            · rfl
        | some c =>
          obtain ⟨ne, lc⟩ : U ≠ [] ∧ mapLookup U (.atom "map") = some c :=
            ⟨fun e => by subst e; simp [mapLookup] at lU, lU⟩
          simp only [Option.toList] at rbs rr
          simp [ne, getMapKeys_single, lc, Term.list, rbs, runs, rr] at rbs rr ⊢
          by_cases bot : r = .atom "bdd_bot"
          · obtain rfl := hY₁ bot; subst bot; rfl
          · obtain rfl := hY₂ bot
            split
            · exact absurd rfl bot
            · rfl
/-- `negreq_static_dnfGK` for an empty value: the result holds no map. -/
theorem negreq_static_dnf_emptyGK (bdd : Term) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) {v : Term} (hv : B v) (nv : ¬∃ x, den v x)
    (N : List (Term × Term)) (hNa : ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) (ks : List String)
    (hR : ∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) bdd =
      .ok (Term.list (ks.map Term.atom)))
    (hks : ∀ s ∈ ks, mapLookup N (.atom s) = none)
    (ds : List Term) (hds : ∀ d ∈ ds, ∃ s ∈ domainKinds, d = .atom s) (hat : .atom "atom" ∈ ds)
    (A : List String) (hA : ∀ a ∈ A, mapLookup N (.atom a) ≠ none) (hM : dputLvl lines (A.map Term.atom) ≤ M) :
    ∃ Y, (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (.tuple #[Term.list (A.map Term.atom), .nil, .map N, Term.list ds, .nil]) (forceOp v) (.atom "false")
        (.atom "true") = .ok (.tuple #[.map [], Y, .nil, .atom "true"])) ∧
      (Y = .map [] ∨ ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.false) := by
  have hM' : negLvl lines + fcost lines + A.length + 1 ≤ M := by unfold dputLvl at hM; simpa using hM
  have keysN := setStrs_keys hNa
  obtain ⟨R', rR', -, mR'⟩ := usort_atoms (ks.map Term.atom ++ (setStrs N).map Term.atom) (fun k mk => by
    rcases List.mem_append.mp mk with mk | mk <;> obtain ⟨s, -, rfl⟩ := List.mem_map.mp mk <;> exact ⟨s, rfl⟩)
  obtain ⟨AK, rfl⟩ : ∃ AK : List String, R' = AK.map Term.atom := by
    have aR : ∀ r ∈ R', ∃ s, r = .atom s := fun r mr => by
      rcases List.mem_append.mp ((mR' r).mp mr) with mk | mk <;> obtain ⟨s, -, rfl⟩ := List.mem_map.mp mk <;>
        exact ⟨s, rfl⟩
    clear rR' mR'
    induction R' with
    | nil => exact ⟨[], rfl⟩
    | cons r rs ih =>
      obtain ⟨s, rfl⟩ := aR r List.mem_cons_self
      obtain ⟨B, rfl⟩ := ih fun x mx => aR x (List.mem_cons_of_mem _ mx)
      exact ⟨s :: B, rfl⟩
  have hAK : ∀ s, s ∈ AK ↔ s ∈ ks ∨ s ∈ setStrs N := fun s => by
    have := mR' (.atom s); simp at this; exact this
  obtain ⟨Ks, rKs, mKs, ndKs, subKs, lenKs⟩ := kinds_usort ds hds
  have appNil : ∀ a : List Term, Erlang.erlang.«++/2» (Term.list a) .nil = .ok (Term.list a) := fun a => by
    simpa using append_list a []
  have kdA' : List.foldl (fun acc y => List.eraseP (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc)
      (ks.map Term.atom) (A.map Term.atom) = ks.map Term.atom := by
    have : ∀ B : List String, (∀ a ∈ B, a ∈ A) → List.foldl (fun acc y => List.eraseP
        (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc) (ks.map Term.atom) (B.map Term.atom) =
          ks.map Term.atom := by
      intro B
      induction B with
      | nil => intro _; rfl
      | cons b B ih =>
        intro hB
        simp only [List.map_cons, List.foldl_cons]
        rw [List.eraseP_of_forall_not]
        · exact ih fun a m => hB a (List.mem_cons_of_mem _ m)
        · intro x mx
          obtain ⟨k, mk, rfl⟩ := List.mem_map.mp mx
          simp only [decide_eq_true_eq, compareExact_eq_atom]
          intro e
          injection e with e
          subst e
          exact hA k (hB k List.mem_cons_self) (hks k mk)
    exact this A fun a m => m
  have kdA : Erlang.erlang.«--/2» (Term.list (ks.map Term.atom)) (Term.list (A.map Term.atom)) =
      .ok (Term.list (ks.map Term.atom)) := by
    simp [Erlang.erlang.«--/2», kdA']
  have kd0 : Erlang.erlang.«--/2» (Term.list (ks.map Term.atom)) .nil = .ok (Term.list (ks.map Term.atom)) := by
    simp [Erlang.erlang.«--/2», Term.properList?]
  have dsCmp : Term.compare ((Term.list ds).fuel .nil) (Term.list ds) .nil ≠ .eq := by
    cases ds with
    | nil => simp at hat
    | cons d ds => rw [Lynx.Term.compare_step]; simp [Lynx.Term.Compare.compareStep]
  have lenK : Erlang.erlang.«length/1» (Term.list (Ks.map Term.atom)) = .ok (.integer (Ks.length : Int)) := by
    simpa using length_list (Ks.map Term.atom)
  have runs := fun n => named_keys_skip (n + 5) lines (ks.map Term.atom) (v := v)
  have box := fun n (hn : K + 4 ≤ n) Ds hD => box_run_emptyL ob mz obT mono sub fT fN ops inB (n := n + 2) (by omega)
    lines bdd hl hv nv ks AK Ds hD (by unfold negLvl at hM'; omega)
  -- The puts at the required atoms after the box, with map field `oc`, from its maps.
  have finish : ∀ (j : Nat) (oc : Option Term), j ≤ negLvl lines →
      (∃ R₀, MapsDL (F j) Ty den R₀ (fun _ => False) ∧ mapLookup R₀ (.atom "map") = oc) →
      (∀ n, K + 4 ≤ n → ∀ (Y : Term) (bs : List Term) (r : Term),
        Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
          (.tuple #[.map [], Term.list oc.toList, .nil, .atom "true"]) (Term.list lines)
          (Term.list (A.map Term.atom)) (forceOp v) (.atom "true") (.atom "true") (.atom "false") (.atom "true") =
          .ok (.tuple #[.map [], Term.list (bs ++ oc.toList), .nil, .atom "true"]) →
        Elixir.Module.Types.Descr.«map_union_all/1» (D (n + 6)) (Term.list (bs ++ oc.toList)) = .ok r →
        (r = .atom "bdd_bot" → Y = .map []) → (r ≠ .atom "bdd_bot" → Y = .map [(.atom "map", r)]) →
        Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
          (.tuple #[Term.list (A.map Term.atom), .nil, .map N, Term.list ds, .nil]) (forceOp v) (.atom "false")
          (.atom "true") = .ok (.tuple #[.map [], Y, .nil, .atom "true"])) →
      ∃ Y, (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
          (.tuple #[Term.list (A.map Term.atom), .nil, .map N, Term.list ds, .nil]) (forceOp v) (.atom "false")
          (.atom "true") = .ok (.tuple #[.map [], Y, .nil, .atom "true"])) ∧
        (Y = .map [] ∨ ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.false) := by
    intro j oc hj ⟨R₀, m₀, l₀⟩ hrun
    obtain ⟨Y, run, h⟩ := negreq_finGK ob mz obT mono sub fT fN ops inB subcB cv hv lines hl A (negLvl lines) hM' oc
      (fun c e => mfield_lvl mono hj (m₀.2.1 c (l₀.trans e))) (fun _ => False)
      (fun w => by rw [← l₀]; exact m₀.2.2 w) bdd _ hrun
    refine ⟨Y, run, ?_⟩
    rcases h with ⟨rfl, -⟩ | ⟨r, rfl, fr, sr⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨r, rfl, fr, fun w => Bool.eq_false_iff.mpr fun h => ?_⟩
      rcases (sr w).mp h with ⟨a, -, ⟨x, -, hx⟩, -⟩ | f
      · exact nv ⟨x, hx⟩
      · exact f
  have none₀ : ∃ R₀, MapsDL (F 0) Ty den R₀ (fun _ => False) ∧ mapLookup R₀ (.atom "map") = none :=
    ⟨[], mapsDL_nil (S := fun _ => False) fun _ h => h, rfl⟩
  by_cases full : FullDs ds
  · have hL' : ((Ks.length : Int) = 12) := by have := lenKs.mpr full; omega
    refine finish 0 none (Nat.zero_le _) none₀ (fun n hn Y bs r rbs rr hY₁ hY₂ => ?_)
    unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
    simp [hR n hn, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, kd0, kdA,
      Erlang.erlang.«not/1», Erlang.sets.«to_list/1», Erlang.maps.«keys/1», keysN, appNil, append_list, rR', rKs]
    simp [dsCmp, lenK]
    simp [hL', box n hn Ks subKs, Erlang.erlang.«element/2»]
    simp only [Option.toList, List.append_nil] at rbs rr
    simp [Term.list] at rbs rr ⊢
    simp [rbs, runs, rr]
    by_cases bot : r = .atom "bdd_bot"
    · obtain rfl := hY₁ bot; subst bot; rfl
    · obtain rfl := hY₂ bot
      split
      · exact absurd rfl bot
      · rfl
  · have hL' : ¬((Ks.length : Int) = 12) := by
      intro h; exact full (lenKs.mp (by omega))
    let Ws := Ks.filter (· ≠ "atom")
    by_cases wn : Ws = []
    · have wn' : List.filter (fun x => !decide (x = "atom")) Ks = [] := by
        have := wn; simp only [Ws] at this; simpa using this
      refine finish 0 none (Nat.zero_le _) none₀ (fun n hn Y bs r rbs rr hY₁ hY₂ => ?_)
      have part := partition_atom (n + 5) Ks
      rw [filter_eq_single ndKs ((mKs _).mpr hat)] at part
      have rb := box n hn ["atom"] (by simp [domainKinds])
      simp only [List.map, Term.list] at rb
      unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
      simp [hR n hn, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, kd0, kdA,
        Erlang.erlang.«not/1», Erlang.sets.«to_list/1», Erlang.maps.«keys/1», keysN, appNil, append_list, rR', rKs]
      simp [dsCmp, lenK]
      simp [hL', part, rb, wn', Erlang.erlang.«element/2»]
      simp only [Option.toList, List.append_nil] at rbs rr
      simp [Term.list] at rbs rr ⊢
      simp [rbs, runs, rr]
      by_cases bot : r = .atom "bdd_bot"
      · obtain rfl := hY₁ bot; subst bot; rfl
      · obtain rfl := hY₂ bot
        split
        · exact absurd rfl bot
        · rfl
    · obtain ⟨oW, hW⟩ := widen_run_emptyPK obT mono sub fT fN ops inB ob subcB hv nv Ws lines
        (fun L mL => (hl L mL).1) (by unfold negLvl at hM'; omega)
      obtain ⟨oU, hU⟩ := mapsD_unionPK obT mono sub fT fN ops (j := wlev lines) (by unfold negLvl at hM'; omega) none oW
        (fun x e => by cases e) (fun y e => by
          obtain ⟨R, -, mR, lR⟩ := hW K (Nat.le_refl _)
          exact mR.2.1 y (lR.trans e))
      have atN : ∀ n, K + 4 ≤ n → ∃ R₂ U, Elixir.Module.Types.Descr.«map_update_widen/3» (D (n + 6))
          (Term.list lines) (Term.list (Ws.map Term.atom)) (forceOp v) = .ok (.map R₂) ∧
          Elixir.Module.Types.Descr.«opt_union/2» (D (n + 6)) (.map []) (.map R₂) = .ok (.map U) ∧
          MapsDL (F (wlev lines + 1)) Ty den U (fun w => False ∨ False) ∧ mapLookup U (.atom "map") = oU := by
        intro n hn
        obtain ⟨R₂, rW, m₂, l₂⟩ := hW (n + 1) (by omega)
        obtain ⟨U, rU, MM, lU⟩ := hU (n + 5) (by omega) (mapsDL_nil (S := fun _ => False) fun _ h => h) m₂
          (by simp [mapLookup]) l₂
        exact ⟨R₂, U, rW, rU, MM, lU⟩
      have wsCmp : Term.compare ((Term.list (Ws.map Term.atom)).fuel .nil) (Term.list (Ws.map Term.atom)) .nil ≠ .eq := by
        cases h : Ws with
        | nil => exact absurd h wn
        | cons d ds => rw [Lynx.Term.compare_step]; simp [Term.list, Lynx.Term.Compare.compareStep]
      refine finish (wlev lines + 1) oU (by unfold negLvl; omega)
        (let ⟨_, U, _, _, MM, lU⟩ := atN (K + 4) (Nat.le_refl _);
          ⟨U, ⟨MM.1, MM.2.1, fun w => (MM.2.2 w).trans (or_self_iff)⟩, lU⟩) (fun n hn Y bs r rbs rr hY₁ hY₂ => ?_)
      obtain ⟨R₂, U, rW, rU, MM, lU⟩ := atN n hn
      have part := partition_atom (n + 5) Ks
      rw [filter_eq_single ndKs ((mKs _).mpr hat)] at part
      have rb := box n hn ["atom"] (by simp [domainKinds])
      simp only [List.map, Term.list] at rb
      have wsCmp := wsCmp
      unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
      simp [hR n hn, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, kd0, kdA,
        Erlang.erlang.«not/1», Erlang.sets.«to_list/1», Erlang.maps.«keys/1», keysN, appNil, append_list, rR', rKs]
      simp [dsCmp, lenK]
      simp [hL', part, rb, Erlang.erlang.«element/2»]
      simp [Ws] at wsCmp rW
      simp [wsCmp, rW, rU]
      cases oU with
      | none =>
        obtain rfl := mapsDL_nonePK MM lU
        simp only [Option.toList, List.append_nil] at rbs rr
        simp [Term.list] at rbs rr ⊢
        simp [rbs, runs, rr]
        by_cases bot : r = .atom "bdd_bot"
        · obtain rfl := hY₁ bot; subst bot; rfl
        · obtain rfl := hY₂ bot
          split
          · exact absurd rfl bot
          · rfl
      | some c =>
        obtain ⟨ne, lc⟩ : U ≠ [] ∧ mapLookup U (.atom "map") = some c :=
          ⟨fun e => by subst e; simp [mapLookup] at lU, lU⟩
        simp only [Option.toList] at rbs rr
        simp [ne, getMapKeys_single, lc, Term.list, rbs, runs, rr] at rbs rr ⊢
        by_cases bot : r = .atom "bdd_bot"
        · obtain rfl := hY₁ bot; subst bot; rfl
        · obtain rfl := hY₂ bot
          split
          · exact absurd rfl bot
          · rfl

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Splits of keys whose runs of `map_update_static_dnf/6` over the leveled classes of a group update with a
predicate `P`, the same at every call depth from a bound on (`GDnf`, the group form of the phase-1 `DnfPuts`): the
static splits, and the three forms of splits of gradual key types (optional atoms without a negated set, atoms
outside a negated set, required atoms inside one). -/

/-- The runs of `map_update_static_dnf/6` at a split `s` update with `P`, within `r` atoms of levels. -/
structure GDnf (s neg : Term) (r : Nat)
    (P : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop) : Prop where
  run : ∀ {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop},
    OptBase B V den K → MapEx B V den (K + 4) → OptBase Ty V den K → (∀ {i a}, F i a → F (i + 1) a) →
    (∀ {i a}, F i a → Ty a) → (∀ i, F i (.atom "term")) → (∀ i, F i (.map [])) →
    (∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) → (∀ {a}, B a → F 0 a) →
    (∀ {a b}, B a → B b → (∀ v, den a v → den b v) → ∀ m, K ≤ m →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true")) →
    (∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w) →
    ∀ (bdd : Term) (lines : List Term), (∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) → lines ≠ [] →
    ∀ {v : Term}, B v → (v = .atom "term" ∨ ∃ Z, v = .map Z) →
    (∀ N, neg = .map N → (∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧ ∃ ks : List String,
      (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) bdd =
        .ok (Term.list (ks.map Term.atom))) ∧ (∀ s ∈ ks, mapLookup N (.atom s) = none) ∧
      ∀ L ∈ lines, ∀ s, LineNames L s → mapLookup N (.atom s) ≠ none ∨ s ∈ ks) →
    negLvl lines + fcost lines + r + 1 ≤ M →
    ∃ Y f, (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        s (forceOp v) (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Y, .nil, f])) ∧
      (f = .atom "true" ∨ ∀ w, ¬P den (fun u => ∃ L ∈ lines, InMLine den L u) v w) ∧
      ((Y = .map [] ∧ ∀ w, ¬P den (fun u => ∃ L ∈ lines, InMLine den L u) v w) ∨
        ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.true ↔
          P den (fun u => ∃ L ∈ lines, InMLine den L u) v w)

theorem gdnf_mono {s neg : Term} {r r' : Nat}
    {P : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (h : GDnf s neg r P) (le : r ≤ r') : GDnf s neg r' P :=
  ⟨fun ob mz obT mono sub fT fN ops inB subcB cv bdd lines hl hne _ hv sv hneg hM =>
    h.run ob mz obT mono sub fT fN ops inB subcB cv bdd lines hl hne hv sv hneg (by omega)⟩

/-- Splits running alike update alike. -/
theorem gdnf_eq {s₁ s₂ neg : Term} {r : Nat}
    {P : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (h : ∀ m bdd dnf v, Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 1)) bdd dnf s₁ (forceOp v)
      (.atom "false") (.atom "true") = Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 1)) bdd dnf s₂
        (forceOp v) (.atom "false") (.atom "true")) (hP : GDnf s₂ neg r P) : GDnf s₁ neg r P := by
  refine ⟨?_⟩
  intro B Ty V den K M F ob mz obT mono sub fT fN ops inB subcB cv bdd lines hl hne v hv sv hneg hM
  obtain ⟨Y, f, run, h₁, h₂⟩ := hP.run ob mz obT mono sub fT fN ops inB subcB cv bdd lines hl hne hv sv hneg hM
  exact ⟨Y, f, fun n hn => by rw [h (n + 5)]; exact run n hn, h₁, h₂⟩

theorem gdnf_iff {s neg : Term} {r : Nat}
    {P Q : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (hP : GDnf s neg r P) (h : ∀ {V : Type} (den : Term → V → Prop) M v w, P den M v w ↔ Q den M v w) :
    GDnf s neg r Q := by
  refine ⟨?_⟩
  intro B Ty V den K M F ob mz obT mono sub fT fN ops inB subcB cv bdd lines hl hne v hv sv hneg hM
  obtain ⟨Y, f, run, h₁, h₂⟩ := hP.run ob mz obT mono sub fT fN ops inB subcB cv bdd lines hl hne hv sv hneg hM
  refine ⟨Y, f, run, h₁.imp id fun e w hw => e w ((h den _ v w).mpr hw), ?_⟩
  rcases h₂ with ⟨e, emp⟩ | ⟨r, e, fr, sr⟩
  · exact Or.inl ⟨e, fun w hw => emp w ((h den _ v w).mpr hw)⟩
  · exact Or.inr ⟨r, e, fr, fun w => (sr w).trans (h den _ v w)⟩

/-- Static splits update with their puts. -/
theorem gdnf_split {rs : List Term} {neg : Term} {ds : List Term} (ok : SplitOk rs neg ds)
    (nr : ∀ N, neg = .map N → rs = []) :
    GDnf (splitT rs neg ds) neg rs.length (fun den M v w => PutSem den M rs neg ds v w) :=
  ⟨fun ob mz obT mono sub fT fN ops inB subcB cv bdd lines hl hne _ hv sv hneg hM =>
    dnf_putPK ob mz obT mono sub fT fN ops inB subcB cv bdd lines hl hne hv sv ok nr hneg
      (by unfold dputLvl; exact hM)⟩

/-- Splits without a negated set put their optional atoms as required ones. -/
theorem gdnf_nil {rs os ds ods : List Term} (ok : SplitOk (rs ++ os) (.atom "nil") (ds ++ ods)) :
    GDnf (.tuple #[Term.list rs, Term.list os, .atom "nil", Term.list ds, Term.list ods]) (.atom "nil")
      (rs ++ os).length (PutAny [(rs ++ os, .atom "nil", ds ++ ods)]) := by
  have h₁ : GDnf (splitT (rs ++ os) (.atom "nil") (ds ++ ods)) (.atom "nil") (rs ++ os).length
      (fun den M v w => PutSem den M (rs ++ os) (.atom "nil") (ds ++ ods) v w) := gdnf_split ok fun N e => nomatch e
  have h₂ : GDnf (.tuple #[Term.list rs, Term.list os, .atom "nil", Term.list ds, Term.list ods]) (.atom "nil")
      (rs ++ os).length (fun den M v w => PutSem den M (rs ++ os) (.atom "nil") (ds ++ ods) v w) := by
    apply gdnf_eq _ h₁
    intro m bdd dnf v
    exact (dnf_domains (m + 1) bdd dnf _ _ _ ds ods v _).trans (dnf_optional m bdd dnf rs os (ds ++ ods) v _)
  exact gdnf_iff h₂ fun den M v w => (putAny_single (sp := (rs ++ os, .atom "nil", ds ++ ods)) den M v w).symm

/-- Splits of atoms outside a negated set. -/
theorem gdnf_neg {N : List (Term × Term)} {ds ods : List Term} (ok : SplitOk [] (.map N) (ds ++ ods)) :
    GDnf (.tuple #[.nil, .nil, .map N, Term.list ds, Term.list ods]) (.map N) 0
      (PutAny [([], .map N, ds ++ ods)]) := by
  have h₁ : GDnf (splitT [] (.map N) (ds ++ ods)) (.map N) ([] : List Term).length
      (fun den M v w => PutSem den M [] (.map N) (ds ++ ods) v w) := gdnf_split ok fun N e => rfl
  have h₂ : GDnf (.tuple #[.nil, .nil, .map N, Term.list ds, Term.list ods]) (.map N) 0
      (fun den M v w => PutSem den M [] (.map N) (ds ++ ods) v w) := by
    apply gdnf_eq _ h₁
    intro m bdd dnf v
    exact dnf_domains (m + 1) bdd dnf _ _ _ ds ods v _
  exact gdnf_iff h₂ fun den M v w => (putAny_single (sp := ([], .map N, ds ++ ods)) den M v w).symm

/-- Splits of required atoms inside a negated set, and of the atoms outside it. -/
theorem gdnf_req {A : List String} {N : List (Term × Term)} {ds ods : List Term}
    (hds : ∀ d ∈ ds ++ ods, ∃ s ∈ domainKinds, d = .atom s)
    (hat : .atom "atom" ∈ ds ++ ods) (hA : ∀ a ∈ A, mapLookup N (.atom a) ≠ none) :
    GDnf (.tuple #[Term.list (A.map Term.atom), .nil, .map N, Term.list ds, Term.list ods]) (.map N) A.length
      (PutAny [(A.map Term.atom, .atom "nil", []), ([], .map N, ds ++ ods)]) := by
  have h₁ : GDnf (.tuple #[Term.list (A.map Term.atom), .nil, .map N, Term.list (ds ++ ods), .nil]) (.map N)
      A.length (fun den M v w => PutSem den M (A.map Term.atom) (.atom "nil") [] v w ∨
        PutSem den M [] (.map N) (ds ++ ods) v w) := by
    refine ⟨?_⟩
    intro B Ty V den K M F ob mz obT mono sub fT fN ops inB subcB cv bdd lines hl hne v hv sv hneg hM
    obtain ⟨hNa, ks, hR, hks, lnKS⟩ := hneg N rfl
    have hM' : dputLvl lines (A.map Term.atom) ≤ M := by unfold dputLvl; simpa using hM
    have uS : ∀ (Mp : MW V → Prop) w, PutSem den Mp (A.map Term.atom) (.atom "nil") [] v w ↔
        UnionS den Mp (fun a => a ∈ A) v w := fun Mp w => by
      simp only [PutSem, List.mem_map, Term.atom.injEq, exists_eq_right, true_and, List.not_mem_nil, false_and,
        exists_false, or_false]
      constructor
      · rintro (h | ⟨N', e, -⟩)
        · exact h
        · cases e
      · exact Or.inl
    by_cases vne : ∃ x, den v x
    · obtain ⟨Y, run, h⟩ := negreq_static_dnfGK ob mz obT mono sub fT fN ops inB subcB cv bdd lines hl hne hv sv vne
        N hNa ks hR hks lnKS (ds ++ ods) hds hat A hA hM'
      refine ⟨Y, _, run, Or.inl rfl, ?_⟩
      have conv : ∀ w, (PutSem den (fun u => ∃ L ∈ lines, InMLine den L u) (A.map Term.atom) (.atom "nil") [] v w ∨
          PutSem den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) (ds ++ ods) v w) ↔
          (UnionS den (fun u => ∃ L ∈ lines, InMLine den L u) (fun a => a ∈ A) v w ∨
            NegSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (ds ++ ods) v w) := fun w => by
        rw [uS, putSem_neg vne]
      rcases h with ⟨rfl, emp⟩ | ⟨r, rfl, fr, sr⟩
      · exact Or.inl ⟨rfl, fun w hw => emp w ((conv w).mp hw)⟩
      · exact Or.inr ⟨r, rfl, fr, fun w => (sr w).trans (conv w).symm⟩
    · obtain ⟨Y, run, h⟩ := negreq_static_dnf_emptyGK ob mz obT mono sub fT fN ops inB subcB cv bdd lines hl hv vne
        N hNa ks hR hks (ds ++ ods) hds hat A hA hM'
      have none : ∀ w, ¬(PutSem den (fun u => ∃ L ∈ lines, InMLine den L u) (A.map Term.atom) (.atom "nil") [] v w ∨
          PutSem den (fun u => ∃ L ∈ lines, InMLine den L u) [] (.map N) (ds ++ ods) v w) := fun w h =>
        h.elim (putSem_empty vne w) (putSem_empty vne w)
      refine ⟨Y, _, run, Or.inl rfl, ?_⟩
      rcases h with rfl | ⟨r, rfl, fr, sr⟩
      · exact Or.inl ⟨rfl, none⟩
      · exact Or.inr ⟨r, rfl, fr, fun w => by rw [sr w]; simp only [Bool.false_eq_true, false_iff]; exact none w⟩
  have h₂ : GDnf (.tuple #[Term.list (A.map Term.atom), .nil, .map N, Term.list ds, Term.list ods]) (.map N)
      A.length (fun den M v w => PutSem den M (A.map Term.atom) (.atom "nil") [] v w ∨
        PutSem den M [] (.map N) (ds ++ ods) v w) := by
    apply gdnf_eq _ h₁
    intro m bdd dnf v
    exact dnf_domains (m + 1) bdd dnf _ _ _ ds ods v _
  refine gdnf_iff h₂ ?_
  intro V den M v w
  simp [PutAny]

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The split of a gradual key type of a group as a list of static splits whose puts its runs of
`map_update_static_dnf/6` give (`GDnf`), selecting the keys of the split of its upper bound (`key_splitGK`). -/

section
variable {Nd L : List Term} {N d K : Nat} (pk : GPkg Nd L N (d + 1) K)
include pk

/-- `map_split_keys_and_domains/1` on a gradual key type of a group, the same at every call depth: required and
optional atoms, a negated set, and required and optional domains, which read as a static split of all of them, and
select the keys of the dynamic part. -/
theorem gsplitXGK {X : List (Term × Term)} {Dy : Term} (hD : mapLookup X (.atom "dynamic") = some Dy)
    (tS : TDA Nd L N (d + 1) (.map (rmDyn X))) (tD : TDA Nd L N (d + 1) Dy)
    (shD : Dy = .atom "term" ∨ ∃ B, Dy = .map B) (incl : GSub Nd L N (d + 1) (.map (rmDyn X)) Dy)
    (aS : ∀ tag S, mapLookup X (.atom "atom") = some (.tuple #[.atom tag, .map S]) →
      (tag = "union" ∨ tag = "negation") → ASet S)
    (aD : ∀ Y, Dy = .map Y → ∀ tag S, mapLookup Y (.atom "atom") = some (.tuple #[.atom tag, .map S]) →
      (tag = "union" ∨ tag = "negation") → ASet S) :
    ∃ Yd Rs Os neg Ds Ds', (Dy = .atom "term" ∧ Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map Yd) ∨
        Dy = .map Yd) ∧ TDA Nd L N (d + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      (∀ m, K ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) (.map X) =
        .ok (.tuple #[Term.list Rs, Term.list Os, neg, Term.list Ds, Term.list Ds'])) ∧
      (neg = .atom "nil" ∨ ∃ Nn, neg = .map Nn ∧ Os = [] ∧ ASet Nn ∧
        ∀ r ∈ Rs, ∃ a, r = .atom a ∧ mapLookup Nn (.atom a) ≠ none) ∧
      SplitOk (Rs ++ Os) neg (Ds ++ Ds') ∧ ∀ κ, SplitKey (Rs ++ Os) neg (Ds ++ Ds') κ ↔ KPuKG Nd L N (d + 1) Yd κ := by
  obtain ⟨Yd, dds, unf, tYd, sYd, semY, rdd, hdds, hdat, hdk, aY⟩ := dyn_infoKG pk tD shD aD
  have sS := (g_descr pk tS).static
  obtain ⟨rds, rrd, hrds, hrat, hrk⟩ := dom_kindsKG pk tS sS
  have lX : mapLookup (rmDyn X) (.atom "atom") = mapLookup X (.atom "atom") := lookup_rmDyn_name X (by decide)
  obtain ⟨odds, rod, sod, ind⟩ := diff_atoms dds rds fun x mx => let ⟨s, _, e⟩ := hdds x mx; ⟨s, e⟩
  have rem : Erlang.maps.«remove/2» (.atom "dynamic") (.map X) = .ok (.map (rmDyn X)) := by
    simp [Erlang.maps.«remove/2», rmDyn]
  -- Atoms and kinds of the static part are those of the dynamic part.
  have inclA : ∀ s, amemV (mapLookup X (.atom "atom")) (.atom s) = Bool.true →
      amemV (mapLookup Yd (.atom "atom")) (.atom s) = Bool.true := fun s h =>
    (gden_atmKG pk (Z := Yd) _).mp ((semY _).mp (incl _ ((gden_atmKG pk (Z := rmDyn X) _).mpr (by rw [lX]; exact h))))
  have inclK : ∀ k, Term.atom (domKind k) ∈ rds → Term.atom (domKind k) ∈ dds := fun k h => by
    obtain ⟨w, hw, pw⟩ := (hrk _ (domKind_ne_atom k)).mp h
    exact (hdk _ (domKind_ne_atom k)).mpr ⟨w, (semY w).mp (incl w hw), pw⟩
  have dsK : ∀ k i, Term.atom (domKind k) ∈ rds ++ odds ↔ KPuKG Nd L N (d + 1) Yd (.dom k i) := fun k i => by
    have : KPuKG Nd L N (d + 1) Yd (.dom k i) ↔ Term.atom (domKind k) ∈ dds := (hdk _ (domKind_ne_atom k)).symm
    rw [this, List.mem_append]
    constructor
    · rintro (h | h)
      · exact inclK k h
      · exact sod _ h
    · intro h
      by_cases r : Term.atom (domKind k) ∈ rds
      · exact Or.inl r
      · exact Or.inr (ind _ h r)
  have hds : ∀ d ∈ rds ++ odds, ∃ s ∈ domainKinds, d = .atom s := fun d md =>
    (List.mem_append.mp md).elim (hrds d) fun h => hdds d (sod d h)
  have datom : Term.atom "atom" ∈ rds ++ odds ↔ Term.atom "atom" ∈ rds ∨ Term.atom "atom" ∈ dds := by
    rw [List.mem_append]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (sod _ h)
    · rintro (h | h)
      · exact Or.inl h
      · by_cases r : Term.atom "atom" ∈ rds
        · exact Or.inl r
        · exact Or.inr (ind _ h r)
  -- Splits with the domains of the dynamic part.
  have single : ∀ rs neg, (∀ s, SplitKey rs neg (rds ++ odds) (.atom s) ↔
      amemV (mapLookup Yd (.atom "atom")) (.atom s) = Bool.true) →
      ∀ κ, SplitKey rs neg (rds ++ odds) κ ↔ KPuKG Nd L N (d + 1) Yd κ := by
    intro rs neg h κ
    cases κ with
    | atom s => exact h s
    | dom k i => exact dsK k i
  -- The shapes of the atoms.
  have shapeX : mapLookup X (.atom "atom") = none ∨ ∃ (pos : Bool) (S : List (Term × Term)), ASet S ∧
      mapLookup X (.atom "atom") = some (.tuple #[.atom (if pos then "union" else "negation"), .map S]) := by
    cases h : mapLookup X (.atom "atom") with
    | none => exact Or.inl rfl
    | some x =>
      obtain ⟨⟨pos, S, rfl, -⟩, -⟩ := fieldC_atom ((tda_succ_fields pk.gc.shape tS).fields _ _ (lX.trans h))
      exact Or.inr ⟨pos, S, aS _ S h (by cases pos <;> simp), rfl⟩
  have shapeY : mapLookup Yd (.atom "atom") = none ∨ ∃ (pos : Bool) (S : List (Term × Term)), ASet S ∧
      mapLookup Yd (.atom "atom") = some (.tuple #[.atom (if pos then "union" else "negation"), .map S]) := by
    cases h : mapLookup Yd (.atom "atom") with
    | none => exact Or.inl rfl
    | some x =>
      obtain ⟨⟨pos, S, rfl, -⟩, -⟩ := fieldC_atom ((tda_succ_fields pk.gc.shape tYd).fields _ _ h)
      exact Or.inr ⟨pos, S, aY _ S h (by cases pos <;> simp), rfl⟩
  have noRat : mapLookup X (.atom "atom") = none ∨ (∃ S, mapLookup X (.atom "atom") =
      some (.tuple #[.atom "union", .map S])) → Term.atom "atom" ∉ rds := by
    rintro (h | ⟨S, h⟩) m
    · obtain ⟨S', h'⟩ := hrat.mp m; rw [lX, h] at h'; simp at h'
    · obtain ⟨S', h'⟩ := hrat.mp m; rw [lX, h] at h'; simp at h'
  have noDat : mapLookup Yd (.atom "atom") = none ∨ (∃ S, mapLookup Yd (.atom "atom") =
      some (.tuple #[.atom "union", .map S])) → Term.atom "atom" ∉ dds := by
    rintro (h | ⟨S, h⟩) m
    · obtain ⟨S', h'⟩ := hdat.mp m; rw [h] at h'; simp at h'
    · obtain ⟨S', h'⟩ := hdat.mp m; rw [h] at h'; simp at h'
  -- Splits without a negated set, or with one, and their domains.
  have okNil : ∀ rs : List Term, (∀ r ∈ rs, ∃ s, r = .atom s) → Term.atom "atom" ∉ rds ++ odds →
      SplitOk rs (.atom "nil") (rds ++ odds) := fun rs hrs na =>
    ⟨hrs, Or.inl rfl, hds, ⟨fun h => absurd h na, fun ⟨N, e⟩ => nomatch e⟩⟩
  have okNeg : ∀ rs : List Term, (∀ r ∈ rs, ∃ s, r = .atom s) → ∀ N, Term.atom "atom" ∈ rds ++ odds →
      SplitOk rs (.map N) (rds ++ odds) := fun rs hrs N ha =>
    ⟨hrs, Or.inr ⟨N, rfl⟩, hds, ⟨fun _ => ⟨N, rfl⟩, fun _ => ha⟩⟩
  have atomsOf : ∀ A : List String, ∀ r ∈ A.map Term.atom, ∃ s, r = .atom s := fun A r mr => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp mr; exact ⟨s, rfl⟩
  have memA : ∀ (A : List String) (s : String), Term.atom s ∈ A.map Term.atom ↔ s ∈ A := fun A s => by simp
  refine ⟨Yd, ?_⟩
  rcases shapeX with hx | ⟨px, S, aSS, hx⟩ <;> rcases shapeY with hy | ⟨py, Dn, aDD, hy⟩
  · -- No atoms.
    have na : Term.atom "atom" ∉ rds ++ odds := fun m => (datom.mp m).elim (noRat (Or.inl hx)) (noDat (Or.inl hy))
    refine ⟨[], [], .atom "nil", rds, odds, unf, tYd, sYd, fun m hm => ?_, Or.inl rfl, okNil _ (by simp) na,
      single _ _ fun s => by simp [SplitKey, hy, amemV]⟩
    rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
    rcases unf with ⟨rfl, ut⟩ | rfl
    · simp [getMapKeys_single, hD, ut, hx, hy, rem, rrd m hm, rdd m hm, rod]
    · simp [getMapKeys_single, hD, hx, hy, rem, rrd m hm, rdd m hm, rod]
  · cases py <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy
    · -- Atoms outside a dynamic negated set.
      have ha : Term.atom "atom" ∈ rds ++ odds := datom.mpr (Or.inr (hdat.mpr ⟨Dn, hy⟩))
      refine ⟨[], [], .map Dn, rds, odds, unf, tYd, sYd, fun m hm => ?_, Or.inr ⟨Dn, rfl, rfl, aDD, by simp⟩, okNeg _ (by simp) Dn ha,
        single _ _ fun s => by simp [SplitKey, hy, amemV]⟩
      rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
      rcases unf with ⟨rfl, ut⟩ | rfl
      · simp [getMapKeys_single, hD, ut, hx, hy, rem, rrd m hm, rdd m hm, rod]
      · simp [getMapKeys_single, hD, hx, hy, rem, rrd m hm, rdd m hm, rod]
    · -- Dynamic atoms, optional.
      obtain ⟨Dl, rDl, mDl⟩ := aset_listKG aDD
      have na : Term.atom "atom" ∉ rds ++ odds := fun m =>
        (datom.mp m).elim (noRat (Or.inl hx)) (noDat (Or.inr ⟨Dn, hy⟩))
      refine ⟨[], Dl.map Term.atom, .atom "nil", rds, odds, unf, tYd, sYd, fun m hm => ?_,
        Or.inl rfl, okNil _ (by simpa using atomsOf Dl) na, single _ _ fun s => by simp [SplitKey, hy, amemV, mDl]⟩
      rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
      rcases unf with ⟨rfl, ut⟩ | rfl
      · simp [getMapKeys_single, hD, ut, hx, hy, rem, rrd m hm, rdd m hm, rod, rDl]
      · simp [getMapKeys_single, hD, hx, hy, rem, rrd m hm, rdd m hm, rod, rDl]
  · cases px <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx
    · -- A static negated set without dynamic atoms: impossible, as some atom outside it would be dynamic.
      exfalso
      obtain ⟨c, hc⟩ := fresh_str (keyStrs S)
      have := inclA c (by simp [hx, amemV, lookup_fresh' hc])
      simp [hy, amemV] at this
    · -- Static atoms without dynamic atoms: none, as they would be dynamic.
      obtain ⟨Sl, rSl, mSl⟩ := aset_listKG aSS
      have na : Term.atom "atom" ∉ rds ++ odds := fun m =>
        (datom.mp m).elim (noRat (Or.inr ⟨S, hx⟩)) (noDat (Or.inl hy))
      refine ⟨Sl.map Term.atom, [], .atom "nil", rds, odds, unf, tYd, sYd, fun m hm => ?_,
        Or.inl rfl, okNil _ (by simpa using atomsOf Sl) na, single _ _ fun s => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
        rcases unf with ⟨rfl, ut⟩ | rfl
        · simp [getMapKeys_single, hD, ut, hx, hy, rem, rrd m hm, rdd m hm, rod, rSl]
        · simp [getMapKeys_single, hD, hx, hy, rem, rrd m hm, rdd m hm, rod, rSl]
      · simp only [SplitKey, List.append_nil, memA, mSl, hy, amemV]
        constructor
        · rintro (h | ⟨N, e, -⟩)
          · have := inclA s (by simpa [hx, amemV] using h)
            simp [hy, amemV] at this
          · cases e
        · intro h; cases h
  · cases px <;> cases py <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx hy
    · -- Both negated: the atoms outside both sets.
      obtain ⟨R, rR, aR, mR⟩ := aset_inter aDD aSS
      have ha : Term.atom "atom" ∈ rds ++ odds := datom.mpr (Or.inr (hdat.mpr ⟨Dn, hy⟩))
      refine ⟨[], [], .map R, rds, odds, unf, tYd, sYd, fun m hm => ?_, Or.inr ⟨R, rfl, rfl, aR, by simp⟩, okNeg _ (by simp) R ha,
        single _ _ fun s => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
        rcases unf with ⟨rfl, ut⟩ | rfl
        · simp [getMapKeys_single, hD, ut, hx, hy, rem, rrd m hm, rdd m hm, rod, rR]
        · simp [getMapKeys_single, hD, hx, hy, rem, rrd m hm, rdd m hm, rod, rR]
      · have i := inclA s
        simp only [hx, hy, amemV, Bool.not_eq_true'] at i
        simp only [SplitKey, List.append_nil, List.not_mem_nil, false_or, hy, amemV, Bool.not_eq_true']
        constructor
        · rintro ⟨N, e, h⟩
          cases e
          have := mR (.atom s)
          rw [h] at this
          cases hd : (mapLookup Dn (.atom s)).isSome
          · rfl
          · cases hs : (mapLookup S (.atom s)).isSome
            · have := i (by simpa using hs); simp [hd] at this
            · simp [hd, hs] at this
        · intro h
          refine ⟨R, rfl, ?_⟩
          have := mR (.atom s)
          cases hR : mapLookup R (.atom s)
          · rfl
          · rw [hR] at this; simp [h] at this
    · -- A static negated set with dynamic atoms: impossible, as some atom outside both would be dynamic.
      exfalso
      obtain ⟨c, hc⟩ := fresh_str (keyStrs S ++ keyStrs Dn)
      have := inclA c (by simp [hx, amemV, lookup_fresh' (fun m => hc (List.mem_append_left _ m))])
      simp [hy, amemV, lookup_fresh' (fun m => hc (List.mem_append_right _ m))] at this
    · -- Static atoms and a dynamic negated set: the static atoms, and the atoms outside both.
      obtain ⟨Sl, rSl, mSl⟩ := aset_listKG aSS
      obtain ⟨R, rR, aR, mR⟩ := aset_union aDD aSS
      have ha : Term.atom "atom" ∈ rds ++ odds := datom.mpr (Or.inr (hdat.mpr ⟨Dn, hy⟩))
      refine ⟨Sl.map Term.atom, [], .map R, rds, odds, unf, tYd, sYd, fun m hm => ?_,
        Or.inr ⟨R, rfl, rfl, aR, fun r mr => by
          obtain ⟨a, ma, rfl⟩ := List.mem_map.mp mr
          refine ⟨a, rfl, ?_⟩
          have := mR (.atom a)
          rw [(mSl a).mp ma, Bool.or_true] at this
          exact Option.isSome_iff_ne_none.mp this⟩,
        okNeg _ (by simpa using atomsOf Sl) R ha, single _ _ fun s => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
        rcases unf with ⟨rfl, ut⟩ | rfl
        · simp [getMapKeys_single, hD, ut, hx, hy, rem, rrd m hm, rdd m hm, rod, rSl, rR]
        · simp [getMapKeys_single, hD, hx, hy, rem, rrd m hm, rdd m hm, rod, rSl, rR]
      · have i := inclA s
        simp only [hx, hy, amemV, Bool.not_eq_true'] at i
        simp only [SplitKey, List.append_nil, memA, mSl, hy, amemV, Bool.not_eq_true']
        constructor
        · rintro (h | ⟨N, e, h⟩)
          · exact i h
          · cases e
            have := mR (.atom s)
            rw [h] at this
            cases hd : (mapLookup Dn (.atom s)).isSome
            · rfl
            · simp [hd] at this
        · intro h
          by_cases hs : (mapLookup S (.atom s)).isSome = Bool.true
          · exact Or.inl hs
          · refine Or.inr ⟨R, rfl, ?_⟩
            have := mR (.atom s)
            simp only [h, Bool.false_or] at this
            simp only [Bool.not_eq_true] at hs
            rw [hs] at this
            cases hR : mapLookup R (.atom s)
            · rfl
            · rw [hR] at this; cases this
    · -- Static and dynamic atoms: the static ones, and the dynamic ones they miss.
      obtain ⟨Sl, rSl, mSl⟩ := aset_listKG aSS
      obtain ⟨R, rR, aR, mR⟩ := aset_sub aDD aSS
      obtain ⟨Rl, rRl, mRl⟩ := aset_listKG aR
      have na : Term.atom "atom" ∉ rds ++ odds := fun m =>
        (datom.mp m).elim (noRat (Or.inr ⟨S, hx⟩)) (noDat (Or.inr ⟨Dn, hy⟩))
      have hrs : ∀ r ∈ Sl.map Term.atom ++ Rl.map Term.atom, ∃ s, r = .atom s := fun r mr =>
        (List.mem_append.mp mr).elim (atomsOf Sl r) (atomsOf Rl r)
      refine ⟨Sl.map Term.atom, Rl.map Term.atom, .atom "nil", rds, odds, unf, tYd, sYd, fun m hm => ?_,
        Or.inl rfl, okNil _ hrs na, single _ _ fun s => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
        rcases unf with ⟨rfl, ut⟩ | rfl
        · simp [getMapKeys_single, hD, ut, hx, hy, rem, rrd m hm, rdd m hm, rod, rSl, rR, rRl]
        · simp [getMapKeys_single, hD, hx, hy, rem, rrd m hm, rdd m hm, rod, rSl, rR, rRl]
      · have i := inclA s
        simp only [hx, hy, amemV] at i
        simp only [SplitKey, List.mem_append, memA, mSl, mRl, mR, hy, amemV]
        constructor
        · rintro ((h | h) | ⟨N, e, -⟩)
          · exact i h
          · exact (Bool.and_eq_true_iff.mp h).1
          · cases e
        · intro h
          by_cases hs : (mapLookup S (.atom s)).isSome = Bool.true
          · exact Or.inl (Or.inl hs)
          · exact Or.inl (Or.inr (by simp [h, hs]))


/-- A split of five lists from a gradual key type, as static splits whose puts its runs give. -/
theorem five_ssGK {Rs Os : List Term} {neg : Term} {Ds Ds' : List Term}
    (ex : neg = .atom "nil" ∨ ∃ Nn, neg = .map Nn ∧ Os = [] ∧ ASet Nn ∧
      ∀ r ∈ Rs, ∃ a, r = .atom a ∧ mapLookup Nn (.atom a) ≠ none)
    (ok : SplitOk (Rs ++ Os) neg (Ds ++ Ds')) :
    ∃ (Ss : List (List Term × Term × List Term)) (r : Nat),
      GDnf (.tuple #[Term.list Rs, Term.list Os, neg, Term.list Ds, Term.list Ds']) neg r (PutAny Ss) ∧
      (∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧
      (∀ sp ∈ Ss, SplitOk sp.1 sp.2.1 sp.2.2 ∧ ∀ N, sp.2.1 = .map N → sp.1 = []) ∧
      ∀ κ, (∃ sp ∈ Ss, SplitKey sp.1 sp.2.1 sp.2.2 κ) ↔ SplitKey (Rs ++ Os) neg (Ds ++ Ds') κ := by
  rcases ex with rfl | ⟨Nn, rfl, rfl, aN, hRs⟩
  · refine ⟨[(Rs ++ Os, .atom "nil", Ds ++ Ds')], (Rs ++ Os).length, gdnf_nil ok, ⟨fun N e => (nomatch e), ?_,
      fun κ => by simp⟩⟩
    intro sp msp
    simp only [List.mem_singleton] at msp
    subst msp
    exact ⟨ok, fun N e => nomatch e⟩
  · obtain ⟨A, rfl⟩ : ∃ A : List String, Rs = A.map Term.atom := by
      clear ok
      induction Rs with
      | nil => exact ⟨[], rfl⟩
      | cons x Rs ih =>
        obtain ⟨a, rfl, -⟩ := hRs x List.mem_cons_self
        obtain ⟨B, rfl⟩ := ih fun r mr => hRs r (List.mem_cons_of_mem _ mr)
        exact ⟨a :: B, rfl⟩
    have hA : ∀ a ∈ A, mapLookup Nn (.atom a) ≠ none := fun a ma => by
      obtain ⟨b, e, h⟩ := hRs _ (List.mem_map_of_mem ma)
      cases e; exact h
    have hat : Term.atom "atom" ∈ Ds ++ Ds' := ok.hatom.mpr ⟨Nn, rfl⟩
    have g := gdnf_req (A := A) (N := Nn) (ds := Ds) (ods := Ds') ok.hds hat hA
    have nilL : Term.list ([] : List Term) = .nil := rfl
    refine ⟨[(A.map Term.atom, .atom "nil", []), ([], .map Nn, Ds ++ Ds')], A.length, by rw [nilL]; exact g,
      fun N e => by cases e; exact aset_hNa aN, ?_, ?_⟩
    · intro sp msp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at msp
      rcases msp with rfl | rfl
      · refine ⟨⟨fun r mr => ?_, Or.inl rfl, by simp, ⟨by simp, fun ⟨N, e⟩ => nomatch e⟩⟩, fun N e => nomatch e⟩
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp mr; exact ⟨a, rfl⟩
      · exact ⟨⟨by simp, Or.inr ⟨Nn, rfl⟩, ok.hds, ok.hatom⟩, fun _ _ => rfl⟩
    · intro κ
      cases κ with
      | atom s => simp [SplitKey]
      | dom k i => simp [SplitKey]

/-- `map_split_keys_and_domains/1` on a gradual key type of a group whose atom sets hold atoms, the same at every
call depth: static splits whose puts its runs give, selecting the keys of the split of its upper bound. -/
theorem key_splitGK {key : Term} (gk : GG Nd L N (d + 1) key)
    (hA : ∀ Z, (key = .map Z ∨ ∃ X, key = .map X ∧ mapLookup X (.atom "dynamic") = some (.map Z)) →
      ∀ tag S, mapLookup Z (.atom "atom") = some (.tuple #[.atom tag, .map S]) → (tag = "union" ∨ tag = "negation") →
        ASet S) :
    ∃ (s neg : Term) (Ss : List (List Term × Term × List Term)) (r : Nat) (rs' : List Term) (neg' : Term)
      (ds' : List Term), (∀ m, K ≤ m →
        Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) key = .ok s ∧
        Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) (upper key) =
          .ok (splitT rs' neg' ds')) ∧
      GDnf s neg r (PutAny Ss) ∧ (∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧
      (∀ sp ∈ Ss, SplitOk sp.1 sp.2.1 sp.2.2 ∧ ∀ N, sp.2.1 = .map N → sp.1 = []) ∧
      SplitOk rs' neg' ds' ∧ (∀ N, neg' = .map N → rs' = []) ∧
      (∀ N, neg' = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧
      ∀ κ, (∃ sp ∈ Ss, SplitKey sp.1 sp.2.1 sp.2.2 κ) ↔ SplitKey rs' neg' ds' κ := by
  -- A static key type: its split, which is its upper bound's.
  have stat : ∀ {a : Term} {rs : List Term} {neg : Term} {ds : List Term}, upper a = a →
      (∀ m, K ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) a = .ok (splitT rs neg ds)) →
      SplitOk rs neg ds → (∀ N, neg = .map N → rs = []) → (∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) →
      ∃ (s neg₀ : Term) (Ss : List (List Term × Term × List Term)) (r : Nat) (rs' : List Term) (neg' : Term)
        (ds' : List Term), (∀ m, K ≤ m →
          Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) a = .ok s ∧
          Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) (upper a) =
            .ok (splitT rs' neg' ds')) ∧
        GDnf s neg₀ r (PutAny Ss) ∧ (∀ N, neg₀ = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧
        (∀ sp ∈ Ss, SplitOk sp.1 sp.2.1 sp.2.2 ∧ ∀ N, sp.2.1 = .map N → sp.1 = []) ∧
        SplitOk rs' neg' ds' ∧ (∀ N, neg' = .map N → rs' = []) ∧
        (∀ N, neg' = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧
        ∀ κ, (∃ sp ∈ Ss, SplitKey sp.1 sp.2.1 sp.2.2 κ) ↔ SplitKey rs' neg' ds' κ := by
    intro a rs neg ds ua run ok nr na
    refine ⟨_, neg, [(rs, neg, ds)], rs.length, rs, neg, ds, fun m hm => ⟨run m hm, by rw [ua]; exact run m hm⟩,
      gdnf_iff (gdnf_split ok nr) fun den M v w => (putAny_single (sp := (rs, neg, ds)) den M v w).symm, na,
      fun sp msp => by simp only [List.mem_singleton] at msp; subst msp; exact ⟨ok, nr⟩, ok, nr, na,
      fun κ => by simp⟩
  have naOf : ∀ {Z : List (Term × Term)}, (∀ tag S, mapLookup Z (.atom "atom") = some (.tuple #[.atom tag, .map S]) →
      (tag = "union" ∨ tag = "negation") → ASet S) → ∀ {neg : Term},
      (∀ N, neg = .map N → mapLookup Z (.atom "atom") = some (.tuple #[.atom "negation", .map N])) →
      ∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s := fun hZ neg nn N e =>
    aset_hNa (hZ "negation" N (nn N e) (Or.inr rfl))
  rcases gk with ⟨tk, rfl | ⟨A, rfl, sA⟩⟩ | ⟨X, Dy, rfl, hD, tS, tD, incl, -, shD⟩
  · obtain ⟨T, rs, neg, ds, term, run, ok, nr, nn, -⟩ := split_termKG pk
    obtain ⟨-, -, -, tA, -, -⟩ := unfolded_term_fields
    refine stat rfl run ok nr fun N e => ?_
    have := nn N e
    obtain ⟨T', term', -, tA', -, -⟩ := unfolded_term_fields
    rw [term] at term'; cases term'
    rw [tA'] at this
    simp only [Option.some.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.map.injEq] at this
    obtain ⟨-, rfl, -⟩ := this
    intro e me; simp at me
  · obtain ⟨rs, neg, ds, run, ok, nr, nn, -⟩ := split_mapKG pk tk sA
      (fun S h q hq => aset_atom (hA A (Or.inl rfl) "union" S h (Or.inl rfl)) hq)
    exact stat (upper_static sA) run ok nr (naOf (hA A (Or.inl rfl)) nn)
  · obtain ⟨Yd, Rs, Os, neg, Ds, Ds', unf, tYd, sYd, run, ex, ok, sk⟩ := gsplitXGK pk hD tS tD shD incl
      (fun tag S h ht => hA X (Or.inl rfl) tag S h ht)
      (fun Y e tag S h ht => hA Y (Or.inr ⟨X, rfl, by rw [hD, e]⟩) tag S h ht)
    obtain ⟨Ss, r, g, na, oks, skS⟩ := five_ssGK pk ex ok
    rw [upper_dyn hD]
    rcases unf with ⟨rfl, ut⟩ | rfl
    · obtain ⟨T, rs, neg', ds, ut', run', ok', nr', nn', sk'⟩ := split_termKG pk
      rw [ut] at ut'
      cases ut'
      refine ⟨_, neg, Ss, r, rs, neg', ds, fun m hm => ⟨run m hm, run' m hm⟩, g, na, oks, ok', nr', ?_,
        fun κ => (skS κ).trans ((sk κ).trans (sk' κ).symm)⟩
      intro N e
      have := nn' N e
      obtain ⟨T', term', -, tA', -, -⟩ := unfolded_term_fields
      rw [ut] at term'; cases term'
      rw [tA'] at this
      simp only [Option.some.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.map.injEq] at this
      obtain ⟨-, rfl, -⟩ := this
      intro e me; simp at me
    · obtain ⟨rs, neg', ds, run', ok', nr', nn', sk'⟩ := split_mapKG pk tYd sYd
        (fun S h q hq => aset_atom (hA Yd (Or.inr ⟨X, rfl, hD⟩) "union" S h (Or.inl rfl)) hq)
      exact ⟨_, neg, Ss, r, rs, neg', ds, fun m hm => ⟨run m hm, run' m hm⟩, g, na, oks, ok', nr',
        naOf (hA Yd (Or.inr ⟨X, rfl, hD⟩)) nn', fun κ => (skS κ).trans ((sk κ).trans (sk' κ).symm)⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_static/5` forcing a static value at a static split of keys, on any map type whose map field is a field
of the types of a group (a static map type of the group, the static part or the dynamic part of a gradual one, or the
top map type), with a result fixed at every call depth from a bound on and for either flag (`g_dupdGK`). The gradual
puts of `map_put/3` run it on both parts of a gradual map type. -/

/-- The puts of a static value at a split of keys on the maps of a map field over a class. -/
abbrev PutGK (Nd : List Term) (Ty : Term → Prop) (b : Term)
    (P : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop) (v : Term) (w : MW GW) : Prop :=
  P (TDen Nd Ty) (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) v w

/-- What `map_update_static/5` gives forcing a value: `:badmap` when the field holds no map, otherwise the puts on
the maps of the field, and a flag set when some put holds. -/
def UpdGK (Nd : List Term) (Ty : Term → Prop) (b : Term)
    (P : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop) (v res : Term) : Prop :=
  (res = .atom "badmap" ∧ ∀ w, denMF Ty (TDen Nd Ty) b w = Bool.false) ∨
    ∃ Y f, res = .tuple #[.map [], Y, .nil, f] ∧ (∃ w, denMF Ty (TDen Nd Ty) b w = Bool.true) ∧
      (f = .atom "true" ∨ ∀ w, ¬PutGK Nd Ty b P v w) ∧ DPut Ty (TDen Nd Ty) (PutGK Nd Ty b P v) Y

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl Kb M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  (obT : OptBase Ty GW (gdw Ty Nd nodeExp) Kb)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
include pl sp sp' up tr mapC mono inF sub ops lift obT fT fN

/-- `map_update_static/5` forcing a static value of the group at a static split of keys, on a map type whose map field
is a field of the group one depth down, for either flag: the puts over `Ty`, the same at every call depth from a bound
on, once the levels cover the size of the field and the atoms of the split. -/
theorem g_dupdGK {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b)
    (fb : MField (TDA Nd L N n) b) {v : Term} (hv : TDA Nd L N n v)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    {s neg : Term} {r : Nat} {P : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (hP : GDnf s neg r P) (hNa : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hMb : dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) r ≤ M) :
    ∃ res, (∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kb + 11 ≤ m → ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m)
        (.map X) s (forceOp v) (.atom "false") (boolAtom st) = .ok res) ∧
      UpdGK Nd Ty b P v res := by
  obtain ⟨ob, -, -, -, -⟩ := fetch_base pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have inB : ∀ {a}, TDA Nd L N n a → F 0 a := fun h => inF (tda_mono (Nat.le_succ n) h)
  have hKB : Kp + 3 ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 := by omega
  have opsB := ob.mopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have dopsB := ob.mdopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have mz : MapEx (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb + 4) := fun fx =>
    let ⟨b, r, e⟩ := mapEx_up sp' up tr subB ob.none hKB opsB dopsB mapC fx
    ⟨b, fun m hm => r m (by omega), e⟩
  have cI : ∀ {a b c : Term} {m : Nat}, TDA Nd L N n a → TDA Nd L N n b → K₀ ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c → TDA Nd L N n c := fun ha hb hm run => by
    obtain ⟨c', hc', run'⟩ := pl.gc.inter ha hb
    rw [run' _ hm] at run; cases run; exact hc'
  have cD : ∀ {a b c : Term} {m : Nat}, TDA Nd L N n a → TDA Nd L N n b → K₀ ≤ m →
      Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c → TDA Nd L N n c := fun ha hb hm run => by
    obtain ⟨c', hc', run'⟩ := pl.gc.diff ha hb
    rw [run' _ hm] at run; cases run; exact hc'
  have esem : ElemSemS (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) GW (TDen Nd Ty) (· = []) :=
    (((pl.pk.ex.1.restrict fun h => tda_mono (Nat.le_succ n) h).congrDen
      fun he v => lift_down pl lift he v) (tda_term n) cI cD).mono (by omega)
  have jsem : ElemDisjSem (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) GW (TDen Nd Ty) (· = []) :=
    ElemDisjSem.mono (ElemDisjSem.congrDen (ElemDisjSem.restrict pl.pk.ex.2.1 fun h => tda_mono (Nat.le_succ n) h)
      fun he v => lift_down pl lift he v) (by omega)
  have jops : ElemDisj (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := pl.gc.jops.mono (by omega)
  have ob' : OptBase (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := ob.mono (by omega)
  have obT' : OptBase Ty GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := obT.mono (by omega)
  have cv : ∀ {x}, MField (TDA Nd L N n) x → ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) x w = denMF Ty (TDen Nd Ty) x w :=
    fun fx w => denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N n) K₀).mono (by omega)) fx w
  have opsA : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => (ops S i hi).restrict id id id (by omega)
  have subcB : ∀ {a b}, TDA Nd L N n a → TDA Nd L N n b → (∀ v, TDen Nd Ty a v → TDen Nd Ty b v) →
      ∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kb ≤ m →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true") := by
    intro a b ha hb incl m hm
    rw [sub2_eq, g_sub3T sp (subB ha) (subB hb) (by omega), bp_true.mpr (show TSub Nd Ty a b from incl)]
    rfl
  have sv' : v = .atom "term" ∨ ∃ Z, v = .map Z := sv.imp id fun ⟨Z, e, _⟩ => ⟨Z, e⟩
  obtain ⟨res, run, h⟩ := dput_update_staticPK ob' esem jops jsem (Ty := Ty) (s := s)
    (P := fun Ms w => P (TDen Nd Ty) Ms v w) hNa (v := v) hb fb
    (fun lines hl hne hc hneg => hP.run ob' mz obT' mono sub fT fN opsA inB subcB cv b lines hl
      hne hv sv' hneg (by
        have := Nat.le_trans (dputLvl_le (fun Ln mL => (hl Ln mL).1) hc (List.replicate r Term.nil)) (by simpa using hMb)
        simpa [dputLvl] using this))
  have cvb : (fun u => denMF (TDA Nd L N n) (TDen Nd Ty) b u = Bool.true) =
      (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) := funext fun u => by rw [cv fb u]
  refine ⟨res, fun m hm st => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have r := run (k + 1 - 6) (by omega)
    rw [show k + 1 - 6 + 6 = k + 1 by omega] at r
    cases st
    · rw [show boolAtom Bool.false = .atom "false" from rfl, update_static_flag k]; exact r
    · exact r
  · rcases h with ⟨rfl, emp⟩ | ⟨Y, f, rfl, ⟨w₀, hw₀⟩, hf, hY⟩
    · exact Or.inl ⟨rfl, fun w => by rw [← cv fb w]; exact emp w⟩
    · rw [cvb] at hf hY
      exact Or.inr ⟨Y, f, rfl, ⟨w₀, by rw [← cv fb w₀]; exact hw₀⟩, hf, hY⟩

/-- `g_dupdGK` on the top type or a static map type of the group: a type without map field gives no map. -/
theorem g_dupd_partGK {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (sZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none) {v : Term}
    (hv : TDA Nd L N n v) (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    {s neg : Term} {r : Nat} {P : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (hP : GDnf s neg r P) (hNa : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hMb : ∀ b, MFieldOfKG Z b → dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) r ≤ M) :
    ∃ res, (∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kb + 11 ≤ m → ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m)
        Z s (forceOp v) (.atom "false") (boolAtom st) = .ok res) ∧
      ((res = .tuple #[.map [], .map [], .nil, .atom "false"] ∧ ∀ b, ¬MFieldOfKG Z b) ∨
        ∃ b, MFieldOfKG Z b ∧ MField (TDA Nd L N n) b ∧ UpdGK Nd Ty b P v res) := by
  rcases sZ with rfl | ⟨B, rfl, sB⟩
  · have hb : mapLookup topM (.atom "map") = some (.tuple #[.integer 61102469, .atom "open", .nil]) := rfl
    have fb : MField (TDA Nd L N n) (.tuple #[.integer 61102469, .atom "open", .nil]) := Or.inl ⟨_, rfl⟩
    have mb : MFieldOfKG (.atom "term") (.tuple #[.integer 61102469, .atom "open", .nil]) := Or.inl ⟨rfl, rfl⟩
    obtain ⟨res, run, h⟩ := g_dupdGK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb fb hv sv hP hNa
      (hMb _ mb)
    refine ⟨res, fun m hm st => ?_, Or.inr ⟨_, mb, fb, h⟩⟩
    rw [← run m hm st]
    conv => lhs; rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def]
    simp [Lynx.Term.getMapKeys, topM]
  · cases hb : mapLookup B (.atom "map") with
    | none =>
      refine ⟨_, fun m hm st => ?_, Or.inl ⟨rfl, fun b h => ?_⟩⟩
      · rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def]
        simp [getMapKeys_single, hb, pure, Except.pure]
      · rcases h with ⟨e, -⟩ | ⟨B', e, hb'⟩
        · cases e
        · cases e; rw [hb] at hb'; cases hb'
    | some b =>
      have fb : MField (TDA Nd L N n) b := fieldC_map ((tda_succ_fields pl.pk.gc.shape hZ).fields "map" b hb)
      have mb : MFieldOfKG (.map B) b := Or.inr ⟨B, rfl, hb⟩
      obtain ⟨res, run, h⟩ := g_dupdGK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb fb hv sv hP hNa
        (hMb _ mb)
      exact ⟨res, run, Or.inr ⟨b, mb, fb, h⟩⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The setup of the gradual put laws at two splits of keys: putting a static value at two splits (each updating
with a predicate, `GDnf`) into both parts of a gradual map type runs `map_update_static/5` with results fixed at every
call depth from a bound on, which a second deep invariant covers (`GPutSemGP` for each split), and when the first
predicate implies the second, the puts at the first split hold values of the puts at the second
(`g_gput_setup2GK`). -/

theorem mfieldOf_uniqGK {Z b b' : Term} (h : MFieldOfKG Z b) (h' : MFieldOfKG Z b') : b = b' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨B, rfl, hb⟩ <;> rcases h' with ⟨e, rfl⟩ | ⟨B', e, hb'⟩
  · rfl
  · cases e
  · cases e
  · cases e; rw [hb] at hb'; exact Option.some.inj hb'


/-- Updates of the same map type at two splits give `:badmap` alike: exactly when its map field holds no map. -/
theorem upd_bad_iffGK {Nd : List Term} {Ty E : Term → Prop} {Z v r₁ r₂ : Term}
    {P₁ P₂ : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (i₁ : (r₁ = .tuple #[.map [], .map [], .nil, .atom "false"] ∧ ∀ b, ¬MFieldOfKG Z b) ∨
      ∃ b, MFieldOfKG Z b ∧ MField E b ∧ UpdGK Nd Ty b P₁ v r₁)
    (i₂ : (r₂ = .tuple #[.map [], .map [], .nil, .atom "false"] ∧ ∀ b, ¬MFieldOfKG Z b) ∨
      ∃ b, MFieldOfKG Z b ∧ MField E b ∧ UpdGK Nd Ty b P₂ v r₂) :
    r₁ = .atom "badmap" ↔ r₂ = .atom "badmap" := by
  have c : ∀ {P : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop} {r : Term},
      ((r = .tuple #[.map [], .map [], .nil, .atom "false"] ∧ ∀ b, ¬MFieldOfKG Z b) ∨
        ∃ b, MFieldOfKG Z b ∧ MField E b ∧ UpdGK Nd Ty b P v r) →
      (r = .atom "badmap" ↔ ∃ b, MFieldOfKG Z b ∧ ∀ w, denMF Ty (TDen Nd Ty) b w = Bool.false) := by
    intro P r i
    rcases i with ⟨rfl, nb⟩ | ⟨b, mb, -, ⟨rfl, emp⟩ | ⟨Y, f, rfl, ⟨w, hw⟩, -⟩⟩
    · exact iff_of_false (by simp) fun ⟨b, mb, _⟩ => nb b mb
    · exact iff_of_true rfl ⟨b, mb, emp⟩
    · refine iff_of_false (by simp) fun ⟨b', mb', emp⟩ => ?_
      obtain rfl := mfieldOf_uniqGK mb mb'
      rw [emp w] at hw; cases hw
  rw [c i₁, c i₂]

/-- The updates at two splits, and their inclusion when the first predicate implies the second. -/
structure GPut2GK (Nd L : List Term) (N J : Nat) (X : List (Term × Term)) (Dy value : Term)
    (rS₁ Sd₁ fs₁ rd₁ rS₂ Sd₂ fs₂ rd₂ : Term) : Prop where
  one : GPutSemGP Nd L N J X Dy value rS₁ Sd₁ fs₁ rd₁
  two : GPutSemGP Nd L N J X Dy value rS₂ Sd₂ fs₂ rd₂
  inS : ∀ w, GDen Nd L N (J + 1) Sd₁ w → GDen Nd L N (J + 1) Sd₂ w
  inD : ∀ Yd₁ fd₁ Yd₂ fd₂, rd₁ = .tuple #[.map [], .map Yd₁, .nil, fd₁] → rd₂ = .tuple #[.map [], .map Yd₂, .nil, fd₂] →
    ∀ w, GDen Nd L N (J + 1) (.map Yd₁) w → GDen Nd L N (J + 1) (.map Yd₂) w
  badS : rS₁ = .atom "badmap" ↔ rS₂ = .atom "badmap"
  badD : rd₁ = .atom "badmap" ↔ rd₂ = .atom "badmap"

/-- Putting a static value at two splits of keys into a gradual map type of a group: both parts update at both
splits, the same way at every call depth from a bound on, and a second deep invariant covers the updates. -/
theorem g_gput_setup2GK {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {X : List (Term × Term)} {Dy value : Term} (cS : Canonical (.map (rmDyn X))) (cDy : Canonical Dy)
    (cv : Canonical value)
    (hS : rmDyn X = [] ∨
      «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hDy : «arrows_static?/2» Dy (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hI : rmDyn X = [] ∨ ∃ B, ∀ m, B ≤ m → (Elixir.Module.Types.Descr.«bare_difference/2» (D m) (.map (rmDyn X)) Dy).bind
      (Elixir.Module.Types.Descr.«empty?/1» (D m)) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true"))
    {s₁ neg₁ : Term} {r₁ : Nat} {P₁ : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (g₁ : GDnf s₁ neg₁ r₁ P₁) (na₁ : ∀ N', neg₁ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    {s₂ neg₂ : Term} {r₂ : Nat} {P₂ : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (g₂ : GDnf s₂ neg₂ r₂ P₂) (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hPm₁ : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
      P₁ den M₁ v w → P₁ den M₂ v w)
    (hPm₂ : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
      P₂ den M₁ v w → P₂ den M₂ v w)
    (hmono : ∀ {V : Type} (den : Term → V → Prop) M v w, P₁ den M v w → P₂ den M v w) (extra : List Term) :
    ∃ (B₀ : Nat) (rS₁ rd₁ rS₂ rd₂ : Term),
      (∀ m, B₀ ≤ m → ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map (rmDyn X)) s₁
        (forceOp value) (.atom "false") (boolAtom st) = .ok rS₁) ∧
      (∀ m, B₀ ≤ m → ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy s₁
        (forceOp value) (.atom "false") (boolAtom st) = .ok rd₁) ∧
      (∀ m, B₀ ≤ m → ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map (rmDyn X)) s₂
        (forceOp value) (.atom "false") (boolAtom st) = .ok rS₂) ∧
      (∀ m, B₀ ≤ m → ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy s₂
        (forceOp value) (.atom "false") (boolAtom st) = .ok rd₂) ∧
      ∃ (Nd L : List Term) (N J : Nat) (Sd₁ fs₁ Sd₂ fs₂ : Term), n + 1 ≤ J ∧ node ∈ Nd ∧
        (∀ a ∈ extra, HashD N (· ∈ L) a) ∧ GPut2GK Nd L N J X Dy value rS₁ Sd₁ fs₁ rd₁ rS₂ Sd₂ fs₂ rd₂ := by
  -- A first deep invariant fixing the updates.
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, pkL₀, lev₀⟩ := group_put_setup cn rn [.map (rmDyn X), Dy, value]
  -- The static part, possibly empty.
  have tSany : ∀ {Nd L : List Term} {N : Nat}, node ∈ Nd → HashD N (· ∈ L) (.map (rmDyn X)) →
      TDA Nd L N (n + 1 + 1) (.map (rmDyn X)) ∧ (Term.map (rmDyn X) = .atom "term" ∨
        ∃ A, Term.map (rmDyn X) = .map A ∧ mapLookup A (.atom "dynamic") = none) := fun mt hh => by
    rcases hS with e | hS
    · rw [e]; exact ⟨tda_map descrC_nil hashD_none, Or.inr ⟨[], rfl, rfl⟩⟩
    · exact arrows_static_tda cn mt (n + 1) hS cS hh
  have tS₀ := tSany mt₀ (hx₀ _ (by simp))
  have tD₀ := arrows_static_tda cn mt₀ (n + 1) hDy cDy (hx₀ _ (by simp))
  obtain ⟨tV₀, sV⟩ := arrows_static_tda cn mt₀ n hv cv (hx₀ _ (by simp))
  obtain ⟨K₀', pl₀⟩ := pkL₀ (n + 1)
  obtain ⟨MS₁, hMS₁⟩ := dput_boundGP (.map (rmDyn X)) r₁
  obtain ⟨MD₁, hMD₁⟩ := dput_boundGP Dy r₁
  obtain ⟨MS₂, hMS₂⟩ := dput_boundGP (.map (rmDyn X)) r₂
  obtain ⟨MD₂, hMD₂⟩ := dput_boundGP Dy r₂
  have bS₁ : ∀ b, MFieldOfKG (.map (rmDyn X)) b → dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) r₁ ≤
      MS₁ + MD₁ + MS₂ + MD₂ := fun b hb => by have := hMS₁ b hb; omega
  have bD₁ : ∀ b, MFieldOfKG Dy b → dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) r₁ ≤
      MS₁ + MD₁ + MS₂ + MD₂ := fun b hb => by have := hMD₁ b hb; omega
  have bS₂ : ∀ b, MFieldOfKG (.map (rmDyn X)) b → dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) r₂ ≤
      MS₁ + MD₁ + MS₂ + MD₂ := fun b hb => by have := hMS₂ b hb; omega
  have bD₂ : ∀ b, MFieldOfKG Dy b → dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) r₂ ≤
      MS₁ + MD₁ + MS₂ + MD₂ := fun b hb => by have := hMD₂ b hb; omega
  obtain ⟨K', Kp', Kl', Kb', Fn', Ty', Tp', F', sp₀, sp₀', up₀, tr₀, mapC₀, mono₀, fT₀, fN₀, inF₀, sub₀, ops₀, lift₀,
    obT₀⟩ := lev₀ (n + 1 + 1) (MS₁ + MD₁ + MS₂ + MD₂)
  obtain ⟨rS₁, runS₁₀, -⟩ := g_dupd_partGK pl₀ sp₀ sp₀' up₀ tr₀ mapC₀ mono₀ inF₀ sub₀ ops₀ lift₀ obT₀ fT₀ fN₀ tS₀.1
    tS₀.2 tV₀ sV g₁ na₁ bS₁
  obtain ⟨rd₁, runD₁₀, -⟩ := g_dupd_partGK pl₀ sp₀ sp₀' up₀ tr₀ mapC₀ mono₀ inF₀ sub₀ ops₀ lift₀ obT₀ fT₀ fN₀ tD₀.1
    tD₀.2 tV₀ sV g₁ na₁ bD₁
  obtain ⟨rS₂, runS₂₀, -⟩ := g_dupd_partGK pl₀ sp₀ sp₀' up₀ tr₀ mapC₀ mono₀ inF₀ sub₀ ops₀ lift₀ obT₀ fT₀ fN₀ tS₀.1
    tS₀.2 tV₀ sV g₂ na₂ bS₂
  obtain ⟨rd₂, runD₂₀, -⟩ := g_dupd_partGK pl₀ sp₀ sp₀' up₀ tr₀ mapC₀ mono₀ inF₀ sub₀ ops₀ lift₀ obT₀ fT₀ fN₀ tD₀.1
    tD₀.2 tV₀ sV g₂ na₂ bD₂
  -- A second deep invariant covering the updates.
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_put_setupXGP cn rn
    ([.map (rmDyn X), Dy, value, r2GP rS₁, r2GP rd₁, r2GP rS₂, r2GP rd₂] ++ extra)
  have tS := (tSany mt (hx _ (by simp))).1
  have tD := (arrows_static_tda cn mt (n + 1) hDy cDy (hx _ (by simp))).1
  have tV := (arrows_static_tda cn mt n hv cv (hx _ (by simp))).1
  obtain ⟨K₁, pl⟩ := pkL (n + 1)
  have incl : GSub Nd L N (n + 1 + 1) (.map (rmDyn X)) Dy := by
    rcases hI with e | ⟨BI, hI⟩
    · intro w hw
      rw [e] at hw
      exact absurd hw (gdw_none pl.pk.gc w)
    obtain ⟨c, tc, run⟩ := pl.pk.gc.diff tS tD
    have h := hI (BI + K₁) (by omega)
    rw [run (BI + K₁) (by omega)] at h
    simp only [Except.bind] at h
    rw [g_empty1 pl.pk tc (show K₁ ≤ BI + K₁ by omega)] at h
    have none : ∀ w, ¬GDen Nd L N (n + 1 + 1) c w := bp_true.mp (boolAtom_inj (by simpa using h))
    have sem := pl.pk.ex.1.diff tS tD (show K₁ ≤ BI + K₁ by omega) (run (BI + K₁) (by omega))
    exact fun w hw => Classical.byContradiction fun hn => none w ((sem w).mpr ⟨hw, hn⟩)
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift, obT, Bz, top⟩ :=
    lev (n + 1 + 1) (MS₁ + MD₁ + MS₂ + MD₂)
  have sS := (tSany mt (hx _ (by simp))).2
  have sD := (arrows_static_tda cn mt (n + 1) hDy cDy (hx _ (by simp))).2
  obtain ⟨rS₁', runS₁, infoS₁⟩ := g_dupd_partGK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tS sS tV sV g₁
    na₁ bS₁
  obtain ⟨rd₁', runD₁, infoD₁⟩ := g_dupd_partGK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tD sD tV sV g₁
    na₁ bD₁
  obtain ⟨rS₂', runS₂, infoS₂⟩ := g_dupd_partGK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tS sS tV sV g₂
    na₂ bS₂
  obtain ⟨rd₂', runD₂, infoD₂⟩ := g_dupd_partGK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tD sD tV sV g₂
    na₂ bD₂
  have big : K₀' + K₀' + 3 + Kp' + Kl' + K' + Kb' + 11 ≤
      K₀' + K₀' + 3 + Kp' + Kl' + K' + Kb' + 11 + (K₁ + K₁ + 3 + Kp + Kl + K + Kb + 11) := by omega
  have big' : K₁ + K₁ + 3 + Kp + Kl + K + Kb + 11 ≤
      K₀' + K₀' + 3 + Kp' + Kl' + K' + Kb' + 11 + (K₁ + K₁ + 3 + Kp + Kl + K + Kb + 11) := by omega
  have eS₁ : rS₁ = rS₁' := Except.ok.inj ((runS₁₀ _ big Bool.true).symm.trans (runS₁ _ big' Bool.true))
  have eD₁ : rd₁ = rd₁' := Except.ok.inj ((runD₁₀ _ big Bool.true).symm.trans (runD₁ _ big' Bool.true))
  have eS₂ : rS₂ = rS₂' := Except.ok.inj ((runS₂₀ _ big Bool.true).symm.trans (runS₂ _ big' Bool.true))
  have eD₂ : rd₂ = rd₂' := Except.ok.inj ((runD₂₀ _ big Bool.true).symm.trans (runD₂ _ big' Bool.true))
  subst eS₁ eD₁ eS₂ eD₂
  -- The depth of the group covering the updates.
  obtain ⟨hTp, Fj, T, KT, spT, subTp, subA, trTp, trA⟩ := top (Bz + n + 1 + 1) (by omega)
  obtain ⟨KJ', plJ'⟩ := pkL (Bz + n + 1 + 1)
  have br : ∀ {x}, Tp x → TDA Nd L N (Bz + n + 1 + 1) x → ∀ w, GDen Nd L N (Bz + n + 1 + 1) x w ↔ TDen Nd Tp x w :=
    fun tp ta w => (trA ta w).trans (trTp tp w).symm
  have subB : ∀ {x}, TDA Nd L N (n + 1) x → Ty x := fun h => sub (inF (tda_mono (Nat.le_succ _) h))
  have fT' : ∀ {b}, MField (TDA Nd L N (n + 1)) b → MField Ty b := fun fb =>
    OField.mono (ok := MLit (TDA Nd L N (n + 1))) (fun _ h => MLit.mono (E := TDA Nd L N (n + 1)) (E' := Ty)
      (fun _ h => subB h) h) fb
  have tNone : TDA Nd L N (Bz + n + 1 + 1) (.map []) := tda_map descrC_nil hashD_none
  have nNone : ∀ w, ¬GDen Nd L N (Bz + n + 1 + 1) (.map []) w := fun w => gdw_none plJ'.gc w
  have shD : Dy = .atom "term" ∨ ∃ B, Dy = .map B ∧ mapLookup B (.atom "dynamic") = none := sD
  -- The maps of the static part are maps of the dynamic part.
  have maps : ∀ bS bD, MFieldOfKG (.map (rmDyn X)) bS → MFieldOfKG Dy bD → MField (TDA Nd L N (n + 1)) bS →
      MField (TDA Nd L N (n + 1)) bD →
      ∀ u, denMF Ty (TDen Nd Ty) bS u = Bool.true → denMF Ty (TDen Nd Ty) bD u = Bool.true := by
    intro bS bD mbS mbD fbS fbD u hu
    rcases mbD with ⟨rfl, rfl⟩ | ⟨B, rfl, hbD⟩
    · exact denMF_top _ u
    · rcases mbS with ⟨e, -⟩ | ⟨S', e, hbS⟩
      · cases e
      · cases e
        have subM : TSub Nd Tp (.map (rmDyn X)) (.map B) := fun w hw =>
          (tr (sub (inF tD)) w).mp ((lift tD w).mp (incl w ((lift tS w).mpr
            ((tr (sub (inF tS)) w).mpr hw))))
        exact mfield_sub_of sp sp' up tr hbS hbD (fT' fbS) (fT' fbD) subM u hu
  have memL : ∀ {a : Term}, a ∈ [r2GP rS₁, r2GP rd₁, r2GP rS₂, r2GP rd₂] →
      a ∈ ([.map (rmDyn X), Dy, value, r2GP rS₁, r2GP rd₁, r2GP rS₂, r2GP rd₂] ++ extra) := fun h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp
  -- The static update at a split.
  have statU : ∀ {P : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop} (rS : Term),
      ((rS = .tuple #[.map [], .map [], .nil, .atom "false"] ∧ ∀ b, ¬MFieldOfKG (.map (rmDyn X)) b) ∨
        ∃ b, MFieldOfKG (.map (rmDyn X)) b ∧ MField (TDA Nd L N (n + 1)) b ∧ UpdGK Nd Ty b P value rS) →
      r2GP rS ∈ ([.map (rmDyn X), Dy, value, r2GP rS₁, r2GP rd₁, r2GP rS₂, r2GP rd₂] ++ extra) →
      ∃ Sd fs, StatGP rS Sd fs ∧ TDA Nd L N (Bz + n + 1 + 1) Sd ∧
        (∃ S, Sd = .map S ∧ mapLookup S (.atom "dynamic") = none) ∧
        ((fs = .atom "false" ∨ fs = .atom "nil") → ∀ w, ¬GDen Nd L N (Bz + n + 1 + 1) Sd w) ∧
        ((Sd = .map [] ∧ ∀ b, MFieldOfKG (.map (rmDyn X)) b → ∀ w, denMF Ty (TDen Nd Ty) b w = Bool.false) ∨
          ∃ b, MFieldOfKG (.map (rmDyn X)) b ∧ MField (TDA Nd L N (n + 1)) b ∧
          Tp Sd ∧ DPut Ty (TDen Nd Ty) (PutGK Nd Ty b P value) Sd ∧ ∃ w, denMF Ty (TDen Nd Ty) b w = Bool.true) ∧
        ((∀ b, ¬MFieldOfKG (.map (rmDyn X)) b) → fs = .atom "false") := by
    intro P rS infoS mem
    rcases infoS with ⟨rfl, nb⟩ | ⟨b, mb, fb, ⟨rfl, emp⟩ | ⟨Y, f, rfl, ne, hf, pY⟩⟩
    · exact ⟨.map [], .atom "false", Or.inr rfl, tNone, ⟨[], rfl, rfl⟩, fun _ w => nNone w,
        Or.inl ⟨rfl, fun b h => absurd h (nb b)⟩, fun _ => rfl⟩
    · exact ⟨.map [], .atom "false", Or.inl ⟨rfl, rfl, rfl⟩, tNone, ⟨[], rfl, rfl⟩, fun _ w => nNone w,
        Or.inl ⟨rfl, fun b' h => by rw [← mfieldOf_uniqGK mb h]; exact emp⟩, fun _ => rfl⟩
    · have tpY : Tp Y := dput_tp sp up mapC pY
      have tY : TDA Nd L N (Bz + n + 1 + 1) Y := hTp tpY (hx _ mem)
      refine ⟨Y, f, Or.inr rfl, tY, dput_shapeGP pY, fun fe w hw => ?_, Or.inr ⟨b, mb, fb, tpY, pY, ne⟩,
        fun h => absurd mb (h b)⟩
      obtain ⟨-, w', -, hp⟩ := dput_den sp sp' up tr pY w ((br tpY tY w).mp hw)
      rcases hf with rfl | h
      · rcases fe with e | e <;> simp at e
      · exact h w' hp
  -- The dynamic update at a split.
  have dynU : ∀ {P : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop},
      (∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
        P den M₁ v w → P den M₂ v w) → ∀ (rd Sd : Term),
      ((rd = .tuple #[.map [], .map [], .nil, .atom "false"] ∧ ∀ b, ¬MFieldOfKG Dy b) ∨
        ∃ b, MFieldOfKG Dy b ∧ MField (TDA Nd L N (n + 1)) b ∧ UpdGK Nd Ty b P value rd) →
      r2GP rd ∈ ([.map (rmDyn X), Dy, value, r2GP rS₁, r2GP rd₁, r2GP rS₂, r2GP rd₂] ++ extra) →
      ((Sd = .map [] ∧ ∀ b, MFieldOfKG (.map (rmDyn X)) b → ∀ w, denMF Ty (TDen Nd Ty) b w = Bool.false) ∨
          ∃ b, MFieldOfKG (.map (rmDyn X)) b ∧ MField (TDA Nd L N (n + 1)) b ∧
          Tp Sd ∧ DPut Ty (TDen Nd Ty) (PutGK Nd Ty b P value) Sd ∧ ∃ w, denMF Ty (TDen Nd Ty) b w = Bool.true) →
      TDA Nd L N (Bz + n + 1 + 1) Sd →
      (rd = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG Dy b) ∨ ∃ Yd fd, rd = .tuple #[.map [], .map Yd, .nil, fd] ∧
        TDA Nd L N (Bz + n + 1 + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
        ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (Bz + n + 1 + 1) (.map Yd) w) ∧
        ∀ w, GDen Nd L N (Bz + n + 1 + 1) Sd w → GDen Nd L N (Bz + n + 1 + 1) (.map Yd) w) ∧
      ∀ Yd fd, rd = .tuple #[.map [], .map Yd, .nil, fd] → (Yd = [] ∧ ∀ b, ¬MFieldOfKG Dy b) ∨ ∃ b, MFieldOfKG Dy b ∧
        TDA Nd L N (Bz + n + 1 + 1) (.map Yd) ∧ Tp (.map Yd) ∧ DPut Ty (TDen Nd Ty) (PutGK Nd Ty b P value) (.map Yd) := by
    intro P hPm rd Sd infoD mem puS tSd
    rcases infoD with ⟨rfl, nb⟩ | ⟨bD, mbD, fbD, ⟨rfl, -⟩ | ⟨Y, f, rfl, ne, hf, pY⟩⟩
    · refine ⟨Or.inr (Or.inl nb), fun Yd fd e => ?_⟩
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.map.injEq, and_true, true_and] at e
      exact Or.inl ⟨e.1.symm, nb⟩
    · exact ⟨Or.inl rfl, fun Yd fd e => by cases e⟩
    obtain ⟨Yd, rfl, sYd⟩ := dput_shapeGP pY
    have tpY : Tp (.map Yd) := dput_tp sp up mapC pY
    have tY : TDA Nd L N (Bz + n + 1 + 1) (.map Yd) := hTp tpY (hx _ mem)
    refine ⟨Or.inr (Or.inr ⟨Yd, f, rfl, tY, sYd, fun fe w hw => ?_, fun w hw => ?_⟩), fun Yd' fd' e => ?_⟩
    · obtain ⟨-, w', -, hp⟩ := dput_den sp sp' up tr pY w ((br tpY tY w).mp hw)
      rcases hf with rfl | h
      · rcases fe with e | e <;> simp at e
      · exact h w' hp
    · rcases puS with ⟨rfl, -⟩ | ⟨bS, mbS, fbS, tpS, pS, -⟩
      · exact absurd hw (nNone w)
      obtain ⟨hn, w', hw', hp⟩ := dput_den sp sp' up tr pS w ((br tpS tSd w).mp hw)
      exact (br tpY tY w).mpr (dput_mem sp' pY hn hw' (hPm _ _ _ _ _ (maps bS bD mbS mbD fbS fbD) hp))
    · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.map.injEq, and_true, true_and] at e
      obtain ⟨rfl, -⟩ := e
      exact Or.inr ⟨bD, mbD, tY, tpY, pY⟩
  obtain ⟨Sd₁, fs₁, eSt₁, tSd₁, sSd₁, eSd₁, puS₁, nS₁⟩ := statU rS₁ infoS₁ (memL (by simp))
  obtain ⟨Sd₂, fs₂, eSt₂, tSd₂, sSd₂, eSd₂, puS₂, nS₂⟩ := statU rS₂ infoS₂ (memL (by simp))
  obtain ⟨dd₁, pd₁⟩ := dynU hPm₁ rd₁ Sd₁ infoD₁ (memL (by simp)) puS₁ tSd₁
  obtain ⟨dd₂, pd₂⟩ := dynU hPm₂ rd₂ Sd₂ infoD₂ (memL (by simp)) puS₂ tSd₂
  -- Puts at the first split are puts at the second.
  have trans : ∀ {Y₁ Y₂ : Term} {b : Term}, Tp Y₁ → TDA Nd L N (Bz + n + 1 + 1) Y₁ → Tp Y₂ →
      TDA Nd L N (Bz + n + 1 + 1) Y₂ → DPut Ty (TDen Nd Ty) (PutGK Nd Ty b P₁ value) Y₁ →
      DPut Ty (TDen Nd Ty) (PutGK Nd Ty b P₂ value) Y₂ →
      ∀ w, GDen Nd L N (Bz + n + 1 + 1) Y₁ w → GDen Nd L N (Bz + n + 1 + 1) Y₂ w := by
    intro Y₁ Y₂ b tp₁ t₁ tp₂ t₂ p₁ p₂ w hw
    obtain ⟨hn, w', hw', hp⟩ := dput_den sp sp' up tr p₁ w ((br tp₁ t₁ w).mp hw)
    exact (br tp₂ t₂ w).mpr (dput_mem sp' p₂ hn hw' (hmono _ _ _ _ hp))
  have inS : ∀ w, GDen Nd L N (Bz + n + 1 + 1) Sd₁ w → GDen Nd L N (Bz + n + 1 + 1) Sd₂ w := by
    intro w hw
    rcases puS₁ with ⟨rfl, -⟩ | ⟨b, mb, fb, tp₁, p₁, w₀, hw₀⟩
    · exact absurd hw (nNone w)
    rcases puS₂ with ⟨rfl, emp⟩ | ⟨b', mb', fb', tp₂, p₂, -⟩
    · have := emp b mb w₀; rw [hw₀] at this; cases this
    obtain rfl := mfieldOf_uniqGK mb mb'
    exact trans tp₁ tSd₁ tp₂ tSd₂ p₁ p₂ w hw
  have inD : ∀ Yd₁ fd₁ Yd₂ fd₂, rd₁ = .tuple #[.map [], .map Yd₁, .nil, fd₁] →
      rd₂ = .tuple #[.map [], .map Yd₂, .nil, fd₂] →
      ∀ w, GDen Nd L N (Bz + n + 1 + 1) (.map Yd₁) w → GDen Nd L N (Bz + n + 1 + 1) (.map Yd₂) w := by
    intro Yd₁ fd₁ Yd₂ fd₂ e₁ e₂ w hw
    rcases pd₁ Yd₁ fd₁ e₁ with ⟨rfl, -⟩ | ⟨b, mb, t₁, tp₁, p₁⟩
    · exact absurd hw (nNone w)
    rcases pd₂ Yd₂ fd₂ e₂ with ⟨-, nb⟩ | ⟨b', mb', t₂, tp₂, p₂⟩
    · exact absurd mb (nb b)
    obtain rfl := mfieldOf_uniqGK mb mb'
    exact trans tp₁ t₁ tp₂ t₂ p₁ p₂ w hw
  refine ⟨K₀' + K₀' + 3 + Kp' + Kl' + K' + Kb' + 11, rS₁, rd₁, rS₂, rd₂, runS₁₀, runD₁₀, runS₂₀, runD₂₀,
    Nd, L, N, Bz + n + 1, Sd₁, fs₁, Sd₂, fs₂, by omega, mt, fun a ma => hx a (List.mem_append_right _ ma),
    ⟨⟨pkL, lev, tda_mono (by omega) tS, tda_mono (by omega) tD, shD, tda_mono (by omega) tV, eSt₁, tSd₁, sSd₁, eSd₁,
      nS₁, dd₁⟩, ⟨pkL, lev, tda_mono (by omega) tS, tda_mono (by omega) tD, shD, tda_mono (by omega) tV, eSt₂, tSd₂,
      sSd₂, eSd₂, nS₂, dd₂⟩, inS, inD, upd_bad_iffGK infoS₁ infoS₂, upd_bad_iffGK infoD₁ infoD₂⟩⟩

end Elixir.STTDescrProofsTest.Nest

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

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_put_gradual_upper` for every recursive group (`g_put_gradual_upperGK`): the upper bound of putting at a
gradual key type is a subtype of the put at the upper bounds. The key type and its upper bound split into static
splits whose puts the runs give (`gkey_pairGK`), the first selecting the keys of the second, so the puts at the
first are puts at the second. -/

/-- The puts at a list of splits are monotone in the maps. -/
theorem putAny_monoGK {Ss : List (List Term × Term × List Term)}
    (oks : ∀ sp ∈ Ss, SplitOk sp.1 sp.2.1 sp.2.2 ∧ ∀ N, sp.2.1 = .map N → sp.1 = [])
    {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) (v : Term) (w : MW V) (h : ∀ u, M₁ u → M₂ u)
    (p : PutAny Ss den M₁ v w) : PutAny Ss den M₂ v w := by
  obtain ⟨sp, msp, hp⟩ := p
  exact ⟨sp, msp, put_mono h (fun _ h => h) (oks sp msp).1 (oks sp msp).1 (oks sp msp).2 (fun _ h => h) hp⟩

/-- The splits of a gradual key type of the laws and of its upper bound, fixed from a bound on: the puts at the
first are puts at the second. -/
theorem gkey_pairGK {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (d : Nat)
    {key : Term} (ck : Canonical key)
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    ∃ (Bk : Nat) (s neg : Term) (Ss : List (List Term × Term × List Term)) (r : Nat) (rs' : List Term) (neg' : Term)
      (ds' : List Term), (∀ m, Bk ≤ m →
        Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok s ∧
        Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) (upper key) = .ok (splitT rs' neg' ds')) ∧
      GDnf s neg r (PutAny Ss) ∧ (∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧
      GDnf (splitT rs' neg' ds') neg' rs'.length (PutAny [(rs', neg', ds')]) ∧
      (∀ N, neg' = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧
      (∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
        PutAny Ss den M₁ v w → PutAny Ss den M₂ v w) ∧
      (∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
        PutAny [(rs', neg', ds')] den M₁ v w → PutAny [(rs', neg', ds')] den M₂ v w) ∧
      (∀ {V : Type} (den : Term → V → Prop) M v w, PutAny Ss den M v w → PutAny [(rs', neg', ds')] den M v w) := by
  obtain ⟨BK, hK⟩ := hGk
  obtain ⟨Nd, L, N, mt, hx, pkL⟩ := recursive_group_pkgL cn rn [key]
  obtain ⟨Kk, plK⟩ := pkL d
  have hk₀ := hK (BK + Kk) (by omega)
  have gK := gg_of_gradual cn mt d plK.pk (m := BK + Kk) (by omega) hk₀ ck (hx _ (by simp))
  obtain ⟨s, neg, Ss, r, rs', neg', ds', run, g, na, oks, ok', nr', na', sk⟩ :=
    key_splitGK plK.pk gK (key_asetKG cn mt d hk₀ ck (hx _ (by simp)))
  have oks' : ∀ sp ∈ [(rs', neg', ds')], SplitOk sp.1 sp.2.1 sp.2.2 ∧ ∀ N, sp.2.1 = .map N → sp.1 = [] := by
    intro sp msp; simp only [List.mem_singleton] at msp; subst msp; exact ⟨ok', nr'⟩
  refine ⟨Kk + 1, s, neg, Ss, r, rs', neg', ds', fun m hm => ?_, g, na,
    gdnf_iff (gdnf_split ok' nr') fun den M v w => (putAny_single (sp := (rs', neg', ds')) den M v w).symm, na',
    fun den M₁ M₂ v w h p => putAny_monoGK oks den M₁ M₂ v w h p,
    fun den M₁ M₂ v w h p => putAny_monoGK oks' den M₁ M₂ v w h p, fun den M v w p => ?_⟩
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact run m' (by omega)
  · obtain ⟨sp, msp, hp⟩ := p
    exact ⟨_, List.mem_singleton_self _, put_mono (fun u h => h) (fun x h => h) (oks sp msp).1 ok' nr'
      (fun κ h => (sk κ).mp ⟨sp, msp, h⟩) hp⟩

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_put_gradual_upper` for every recursive group (`g_put_gradual_upperGK`). -/

/-- The gradual put at a first split and the static put at a second split on the dynamic part, at the call depths of a
second deep invariant covering the updates and extra static map types, whose `map_only?/1` runs. -/
theorem g_gput_upper2_runGK {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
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
      .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → (∀ A ∈ extra, ∃ b : Bool, Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map A) =
        .ok (boolAtom b)) ∧
      ∃ res, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s₁ (forceOp v) (.atom "false") =
          .ok res ∧
        (res = .atom "badmap" ∨ ∃ R u, putRes res = .ok (.tuple #[.atom "ok", R]) ∧
          Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
          ∀ B, Dy = .map B → ∃ r, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₂ (forceOp v)
            (.atom "false") = .ok r ∧ (r = .atom "badmap" ∨ ∃ Y, putRes r = .ok (.tuple #[.atom "ok", Y]) ∧
              Elixir.Module.Types.Descr.«subtype?/2» (D m) u Y = .ok (.atom "true"))) := by
  obtain ⟨B₀, rS₁, rd₁, rS₂, rd₂, runS₁, runD₁, -, runD₂, Nd, L, N, J, Sd₁, fs₁, Sd₂, fs₂, hJ, mt, hxE, po⟩ :=
    g_gput_setup2GK cn rn d cS cDy cv hS hDy hI hv g₁ na₁ g₂ na₂ hPm₁ hPm₂ hmono (extra.map Term.map)
  obtain ⟨KJ, plJ⟩ := po.one.pkL J
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, -, -, -, -, mono, fT, fN, inF, sub, cg, ops, lift, -⟩ := po.one.lev (J + 1) 1
  refine ⟨B₀ + KJ + Kl + K + 2, fun m hm => ⟨fun A mA => ?_, ?_⟩⟩
  · have tA := (arrows_static_tda cn mt (d + 1) (hE A mA) (cE A mA) (hxE _ (List.mem_map_of_mem mA))).1
    exact map_onlyGP plJ (tda_mono (by omega) tA) (m := m) (by omega)
  · exact g_gupd_upper2GK plJ sp mono fT fN inF sub cg ops lift hD po.one.tS po.one.tD po.one.shD po.one.eS po.one.tSd
      po.one.sSd po.one.dd po.two.dd po.inD (m := m) (by omega) (runS₁ m (by omega)) (runD₁ m (by omega))
      (runD₂ m (by omega))

/-- The static puts at two splits into a static map type: the first is a subtype of the second. -/
theorem g_supd_upper2GK {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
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
    (hmono : ∀ {V : Type} (den : Term → V → Prop) M v w, P₁ den M v w → P₂ den M v w) :
    ∃ Bd, ∀ m, Bd ≤ m → ∃ r₁, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₁ (forceOp v)
        (.atom "false") = .ok r₁ ∧ (r₁ = .atom "badmap" ∨ ∃ Y₁ u, putRes r₁ = .ok (.tuple #[.atom "ok", Y₁]) ∧
        Elixir.Module.Types.Descr.«upper_bound/1» (D m) Y₁ = .ok u ∧
        ∃ r₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₂ (forceOp v) (.atom "false") =
          .ok r₂ ∧ (r₂ = .atom "badmap" ∨ ∃ Y₂, putRes r₂ = .ok (.tuple #[.atom "ok", Y₂]) ∧
            Elixir.Module.Types.Descr.«subtype?/2» (D m) u Y₂ = .ok (.atom "true"))) := by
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
  have nn : ∀ w, ¬GDen Nd L N (J + 1) (.map []) w := fun w => gdw_none plJ.pk.gc w
  have tN : TDA Nd L N (J + 1) (.map []) := tda_map descrC_nil hashD_none
  have weak : ∀ {rd Sd : Term}, (rd = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG (.map B) b) ∨ ∃ Yd fd,
      rd = .tuple #[.map [], .map Yd, .nil, fd] ∧ TDA Nd L N (J + 1) (.map Yd) ∧
      mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧
      ∀ w, GDen Nd L N (J + 1) Sd w → GDen Nd L N (J + 1) (.map Yd) w) →
      (rd = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG (.map B) b) ∨ ∃ Yd fd, rd = .tuple #[.map [], .map Yd, .nil, fd] ∧
      TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧ True) :=
    fun h => h.imp id (Or.imp id fun ⟨Yd, fd, e, t, sY, em, _⟩ => ⟨Yd, fd, e, t, sY, em, trivial⟩)
  refine ⟨B₀ + KJ + Kl + K + 2, fun m hm => ?_⟩
  obtain ⟨q₁, rq₁, h₁⟩ := g_supd2GK plJ sp mono fT fN inF sub cg ops lift po.one.tD sB (m := m) (by omega)
    (weak po.one.dd) (runD₁ m (by omega))
  obtain ⟨q₂, rq₂, h₂⟩ := g_supd2GK plJ sp mono fT fN inF sub cg ops lift po.one.tD sB (m := m) (by omega)
    (weak po.two.dd) (runD₂ m (by omega))
  refine ⟨q₁, rq₁, ?_⟩
  rcases h₁ with rfl | ⟨Yd₁, fd₁, e₁, tY₁, sY₁, h₁⟩
  · exact Or.inl rfl
  -- The left put, empty or the update, with the values of the dynamic update.
  obtain ⟨Y₁, hY₁, tY₁', sY₁', sem₁⟩ : ∃ Y₁ : List (Term × Term), putRes q₁ = .ok (.tuple #[.atom "ok", .map Y₁]) ∧
      TDA Nd L N (J + 1) (.map Y₁) ∧ mapLookup Y₁ (.atom "dynamic") = none ∧
      ∀ w, GDen Nd L N (J + 1) (.map Y₁) w → GDen Nd L N (J + 1) (.map Yd₁) w := by
    rcases h₁ with ⟨⟨-, emp⟩, rfl⟩ | rfl
    · exact ⟨[], by simp [putRes, pure, Except.pure], tN, rfl, fun w hw => absurd hw (nn w)⟩
    · exact ⟨Yd₁, by simp [putRes, pure, Except.pure], tY₁, sY₁, fun w hw => hw⟩
  refine Or.inr ⟨.map Y₁, .map Y₁, hY₁, ub_staticGP (Or.inr ⟨Y₁, rfl, sY₁'⟩) _, q₂, rq₂, ?_⟩
  rcases h₂ with rfl | ⟨Yd₂, fd₂, e₂, tY₂, sY₂, ⟨⟨-, emp⟩, rfl⟩ | rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨.map [], by simp [putRes, pure, Except.pure], subT_trueGK plJ sp mono fT fN inF sub cg ops lift
      (sub (inF tY₁')) sp.gc.ops.none (by omega) fun w hw => ?_⟩
    exact absurd (po.inD Yd₁ fd₁ Yd₂ fd₂ e₁ e₂ w (sem₁ w ((lift tY₁' w).mpr hw))) (emp w)
  · refine Or.inr ⟨.map Yd₂, by simp [putRes, pure, Except.pure], subT_trueGK plJ sp mono fT fN inF sub cg ops lift
      (sub (inF tY₁')) (sub (inF tY₂)) (by omega) fun w hw => ?_⟩
    exact (lift tY₂ w).mp (po.inD Yd₁ fd₁ Yd₂ fd₂ e₁ e₂ w (sem₁ w ((lift tY₁' w).mpr hw)))

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_put_gradual_upper` for every recursive group: the upper bound of a put at a gradual key type is a subtype of
the put at the upper bounds (`g_put_gradual_upperGK`). -/

/-- The static put at the upper bounds: on the top type `:badmap`, otherwise the update on the static map type. -/
theorem upper_put_case2GK {m : Nat} {Dy key v : Term} {rs : List Term} {neg : Term} {ds : List Term} {u : Term}
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok (splitT rs neg ds))
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (shD : Dy = .atom "term" ∨ ∃ B, Dy = .map B ∧ mapLookup B (.atom "dynamic") = none)
    (stat : ∀ B, Dy = .map B → ∃ r, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B)
      (splitT rs neg ds) (forceOp v) (.atom "false") = .ok r ∧ (r = .atom "badmap" ∨ ∃ Y,
        putRes r = .ok (.tuple #[.atom "ok", Y]) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) u Y = .ok (.atom "true"))) :
    ∃ r, Elixir.Module.Types.Descr.«map_put/3» (D m) Dy key v = .ok r ∧
      (r = .atom "badmap" ∨ ∃ Y, r = .tuple #[.atom "ok", Y] ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) u Y = .ok (.atom "true")) := by
  rcases shD with rfl | ⟨B, rfl, -⟩
  · exact ⟨_, by simp [Elixir.Module.Types.Descr.«map_put/3»], Or.inl rfl⟩
  obtain ⟨r, rr, h⟩ := stat B rfl
  have ps := put_static_value (X := B) hk sv
  rw [rr] at ps
  rcases h with rfl | ⟨Y, hY, eq⟩
  · exact ⟨_, by rw [ps]; simp [putRes], Or.inl rfl⟩
  · exact ⟨_, by rw [ps]; exact hY, Or.inr ⟨Y, rfl, eq⟩⟩

/-- The upper bound of a type of the laws, gradual from a bound on. -/
theorem ub_upperGK {node : Term} (cn : Canonical node) {Nd L : List Term} {N : Nat} (mt : node ∈ Nd) {a : Term}
    {n : Nat} (ca : Canonical a) (ha : HashD N (· ∈ L) a) {B : Nat}
    (hB : ∀ m, B ≤ m → «arrows_gradual?/2» (D m) a (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (dd : Dispatcher) : Elixir.Module.Types.Descr.«upper_bound/1» dd a = .ok (upper a) := by
  rcases gradual_casesGP cn mt ca ha hB with ⟨-, sa⟩ | ⟨X, Dy, rfl, hD, -, cDy, -, hDy, -⟩
  · rw [ub_staticGP sa dd]
    rcases sa with rfl | ⟨A, rfl, sA⟩
    · rfl
    · rw [upper_static sA]
  · have sD := (arrows_static_tda cn mt n hDy cDy (hashD_of_lookup ha hD)).2
    rw [ub_dynGP hD sD dd, upper_dyn hD]

/-- The upper bound of a put, and a supertype at the upper bounds. -/
def UpperOk2GK (m : Nat) (map key value R : Term) : Prop :=
  ∃ u um uk uv r, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
    Elixir.Module.Types.Descr.«upper_bound/1» (D m) map = .ok um ∧
    Elixir.Module.Types.Descr.«upper_bound/1» (D m) key = .ok uk ∧
    Elixir.Module.Types.Descr.«upper_bound/1» (D m) value = .ok uv ∧
    Elixir.Module.Types.Descr.«map_put/3» (D m) um uk uv = .ok r ∧
    (r = .atom "badmap" ∨ ∃ Y, r = .tuple #[.atom "ok", Y] ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) u Y = .ok (.atom "true"))

/-- On gradual types of a group, the upper bound of a put is a subtype of the put at the upper bounds. -/
theorem g_put_gradual_upperGK {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key value : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (hGv : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) value (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∃ res, Elixir.Module.Types.Descr.«map_put/3» (D m) map key value = .ok res ∧
      (res = .atom "badmap" ∨ ∃ R, res = .tuple #[.atom "ok", R] ∧ UpperOk2GK m map key value R) := by
  obtain ⟨Bk, s, neg, Ss, r, rs', neg', ds', runK, g, na, g', na', hPm, hPm', hmono⟩ := gkey_pairGK cn rn d ck hGk
  obtain ⟨BG, hG'⟩ := hG
  obtain ⟨BV, hGv'⟩ := hGv
  obtain ⟨BK, hGk'⟩ := hGk
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, -⟩ := recursive_group_pkgL cn rn [map, value, key]
  have ubK : ∀ dd, Elixir.Module.Types.Descr.«upper_bound/1» dd key = .ok (upper key) :=
    ub_upperGK cn mt₀ ck (hx₀ _ (by simp)) hGk'
  rcases gradual_casesGP cn mt₀ cv (hx₀ _ (by simp)) hGv' with ⟨hvs, sv⟩ |
    ⟨Zv, Dv, rfl, hZ, -, cDv, -, hDv, -⟩
  · rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, hI⟩
    · -- A static map type and a static value: both puts are static.
      rcases sm with rfl | ⟨X, rfl, sX⟩
      · exact ⟨0, fun m _ => ⟨_, by simp [Elixir.Module.Types.Descr.«map_put/3»], Or.inl rfl⟩⟩
      obtain ⟨Bd, run⟩ := g_supd_upper2GK cn rn d cm hs cv hvs g na g' na' hPm hPm' hmono
      refine ⟨Bk + Bd, fun m hm => ?_⟩
      obtain ⟨hk₁, hk₂⟩ := runK m (by omega)
      have pv := put_static_value_g (X := X) hk₁ sv
      obtain ⟨r₁, rr₁, h₁⟩ := run m (by omega)
      rw [rr₁] at pv
      rcases h₁ with rfl | ⟨Y₁, u, hY₁, hu, r₂, rr₂, h₂⟩
      · exact ⟨_, by rw [pv]; simp [putRes], Or.inl rfl⟩
      have pv₂ := put_static_value (X := X) hk₂ sv
      rw [rr₂] at pv₂
      rcases h₂ with rfl | ⟨Y₂, hY₂, sub⟩
      · exact ⟨_, by rw [pv]; exact hY₁, Or.inr ⟨Y₁, rfl, u, .map X, upper key, value, .atom "badmap", hu,
          ub_staticGP (Or.inr ⟨X, rfl, sX⟩) _, ubK _, ub_staticGP sv _, by rw [pv₂]; simp [putRes], Or.inl rfl⟩⟩
      · exact ⟨_, by rw [pv]; exact hY₁, Or.inr ⟨Y₁, rfl, u, .map X, upper key, value, _, hu,
          ub_staticGP (Or.inr ⟨X, rfl, sX⟩) _, ubK _, ub_staticGP sv _, by rw [pv₂]; exact hY₂,
          Or.inr ⟨Y₂, rfl, sub⟩⟩⟩
    · -- A gradual map type and a static value.
      have shD := (arrows_static_tda cn mt₀ (d + 1) hDy cDy (hashD_of_lookup (hx₀ _ (by simp)) hD)).2
      obtain ⟨B, run⟩ := g_gput_upper2_runGK cn rn d hD cS cDy cv (Or.inr hS) hDy (Or.inr ⟨BG, hI⟩) hvs g na g' na'
        hPm hPm' hmono [] (by simp) (by simp)
      refine ⟨Bk + B, fun m hm => ?_⟩
      obtain ⟨hk₁, hk₂⟩ := runK m (by omega)
      obtain ⟨-, res, rres, hres⟩ := run m (by omega)
      have pv := put_static_value_g (X := X) hk₁ sv
      rw [rres] at pv
      rcases hres with rfl | ⟨R, u, hR, hu, stat⟩
      · exact ⟨_, by rw [pv]; simp [putRes], Or.inl rfl⟩
      obtain ⟨r, rr, hr⟩ := upper_put_case2GK hk₂ sv shD stat
      exact ⟨_, by rw [pv]; exact hR, Or.inr ⟨R, rfl, u, Dy, upper key, value, r, hu, ub_dynGP hD shD _, ubK _,
        ub_staticGP sv _, rr, hr⟩⟩
  -- A gradual value: its dynamic part is put into the type holding the map type's upper bound as dynamic part.
  have svD := (arrows_static_tda cn mt₀ d hDv cDv (hashD_of_lookup (hx₀ _ (by simp)) hZ)).2
  have main : ∀ {X : List (Term × Term)}, Canonical (.map (rmDyn X)) →
      «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      Canonical (upper (.map X)) →
      «arrows_static?/2» (upper (.map X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      (upper (.map X) = .atom "term" ∨ ∃ B, upper (.map X) = .map B ∧ mapLookup B (.atom "dynamic") = none) →
      ∃ B, ∀ m, B ≤ m → ∃ res, Elixir.Module.Types.Descr.«map_put/3» (D m) (.map X) key (.map Zv) = .ok res ∧
        (res = .atom "badmap" ∨ ∃ R, res = .tuple #[.atom "ok", R] ∧ UpperOk2GK m (.map X) key (.map Zv) R) := by
    intro X cS hS cY hY shY
    have hD' : mapLookup (dynG X) (.atom "dynamic") = some (upper (.map X)) := by simp [dynG, mapLookup, upper]
    have e0 : rmDyn (dynG X) = [] := by simp [dynG, rmDyn]
    have cS' : Canonical (.map (rmDyn (dynG X))) := by rw [e0]; exact canon_nilGP
    obtain ⟨B, run⟩ := g_gput_upper2_runGK cn rn d hD' cS' cY cDv (Or.inl e0) hY (Or.inl e0) hDv g na g' na'
      hPm hPm' hmono [rmDyn X] (by simpa using cS) (by simpa using hS)
    have ubX : ∀ dd, Elixir.Module.Types.Descr.«upper_bound/1» dd (.map X) = .ok (upper (.map X)) := fun dd =>
      upper_bound_run (Or.inr ⟨X, rfl, fun Dy h => by
        have e : upper (.map X) = Dy := upper_dyn h
        rw [e] at shY
        rcases shY with rfl | ⟨B, rfl, -⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨B, rfl⟩⟩)
    refine ⟨Bk + B, fun m hm => ?_⟩
    obtain ⟨hk₁, hk₂⟩ := runK m (by omega)
    obtain ⟨mos, res, rres, hres⟩ := run m (by omega)
    obtain ⟨b, mo⟩ := mos (rmDyn X) (by simp)
    cases b
    · exact ⟨_, put_gradual_value_bad hk₁ hZ mo, Or.inl rfl⟩
    have pv := put_gradual_value_g hk₁ hZ mo
    rw [rres] at pv
    rcases hres with rfl | ⟨R, u, hR, hu, stat⟩
    · exact ⟨_, by rw [pv]; simp [putRes], Or.inl rfl⟩
    obtain ⟨r, rr, hr⟩ := upper_put_case2GK hk₂ svD shY stat
    exact ⟨_, by rw [pv]; exact hR, Or.inr ⟨R, rfl, u, _, upper key, Dv, r, hu, ubX _, ubK _, ub_dynGP hZ svD _, rr,
      hr⟩⟩
  rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, -⟩
  · rcases sm with rfl | ⟨X, rfl, sX⟩
    · exact ⟨0, fun m _ => ⟨_, by simp [Elixir.Module.Types.Descr.«map_put/3»], Or.inl rfl⟩⟩
    have uX : upper (.map X) = .map X := upper_static sX
    have rX : rmDyn X = X := rmDyn_static sX
    exact main (by rw [rX]; exact cm) (by rw [rX]; exact hs) (by rw [uX]; exact cm) (by rw [uX]; exact hs)
      (by rw [uX]; exact Or.inr ⟨X, rfl, sX⟩)
  · have uX : upper (.map X) = Dy := upper_dyn hD
    have shD := (arrows_static_tda cn mt₀ (d + 1) hDy cDy (hashD_of_lookup (hx₀ _ (by simp)) hD)).2
    exact main cS hS (by rw [uX]; exact cDy) (by rw [uX]; exact hDy) (by rw [uX]; exact shD)

end Elixir.STTDescrProofsTest.Nest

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

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Puts at two splits into the same map type, the first's puts being puts of the second: when the first does not give
`:badmap` neither does the second, and its result is a subtype (`g_gupd_sub2GK` on gradual map types,
`g_supd_sub2GK` on static ones). -/

section
variable {Nd L : List Term} {N J KJ : Nat} (plJ : GPkgL Nd L N J KJ) {Fn Ty : Term → Prop} {K Kl : Nat}
  (sp : SPkg Fn Nd Ty nodeExp K) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (inF : ∀ {a}, TDA Nd L N (J + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (cg : ∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A))
  (ops : ∀ S i, i < 1 → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (J + 1) x → ∀ w, GDen Nd L N (J + 1) x w ↔ TDen Nd Ty x w)
include plJ sp mono fT fN inF sub cg ops lift

omit plJ mono fT fN inF sub cg ops lift in
theorem ggt_noneGK : GGT Nd Ty (.map []) := Or.inl ⟨sp.gc.ops.none, Or.inr ⟨[], rfl, rfl⟩⟩

/-- Gradual updates at two splits of a gradual map type of a group. -/
theorem g_gupd_sub2GK {X : List (Term × Term)} {Dy value rS₁ Sd₁ fs₁ rd₁ rS₂ Sd₂ fs₂ rd₂ : Term}
    (hD : mapLookup X (.atom "dynamic") = some Dy) (tS : TDA Nd L N (J + 1) (.map (rmDyn X)))
    (shD : Dy = .atom "term" ∨ ∃ B, Dy = .map B ∧ mapLookup B (.atom "dynamic") = none)
    (eS₁ : StatGP rS₁ Sd₁ fs₁) (tSd₁ : TDA Nd L N (J + 1) Sd₁)
    (sSd₁ : ∃ S, Sd₁ = .map S ∧ mapLookup S (.atom "dynamic") = none)
    (dd₁ : rd₁ = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG Dy b) ∨ ∃ Yd fd, rd₁ = .tuple #[.map [], .map Yd, .nil, fd] ∧
      TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧
      ∀ w, GDen Nd L N (J + 1) Sd₁ w → GDen Nd L N (J + 1) (.map Yd) w)
    (eS₂ : StatGP rS₂ Sd₂ fs₂) (tSd₂ : TDA Nd L N (J + 1) Sd₂)
    (sSd₂ : ∃ S, Sd₂ = .map S ∧ mapLookup S (.atom "dynamic") = none)
    (dd₂ : rd₂ = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG Dy b) ∨ ∃ Yd fd, rd₂ = .tuple #[.map [], .map Yd, .nil, fd] ∧
      TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧
      ∀ w, GDen Nd L N (J + 1) Sd₂ w → GDen Nd L N (J + 1) (.map Yd) w)
    (inS : ∀ w, GDen Nd L N (J + 1) Sd₁ w → GDen Nd L N (J + 1) Sd₂ w)
    (inD : ∀ Yd₁ fd₁ Yd₂ fd₂, rd₁ = .tuple #[.map [], .map Yd₁, .nil, fd₁] →
      rd₂ = .tuple #[.map [], .map Yd₂, .nil, fd₂] →
      ∀ w, GDen Nd L N (J + 1) (.map Yd₁) w → GDen Nd L N (J + 1) (.map Yd₂) w)
    (badD : rd₁ = .atom "badmap" ↔ rd₂ = .atom "badmap")
    {s₁ s₂ : Term} {m : Nat} (hm : KJ + Kl + K + 2 ≤ m)
    (hS₁ : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map (rmDyn X)) s₁ (forceOp value)
      (.atom "false") (boolAtom st) = .ok rS₁)
    (hd₁ : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy s₁ (forceOp value)
      (.atom "false") (boolAtom st) = .ok rd₁)
    (hS₂ : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map (rmDyn X)) s₂ (forceOp value)
      (.atom "false") (boolAtom st) = .ok rS₂)
    (hd₂ : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy s₂ (forceOp value)
      (.atom "false") (boolAtom st) = .ok rd₂) :
    ∃ res₁ res₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s₁ (forceOp value)
        (.atom "false") = .ok res₁ ∧
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s₂ (forceOp value) (.atom "false") =
        .ok res₂ ∧
      (res₁ = .atom "badmap" ∨ ∃ R₁ R₂, putRes res₁ = .ok (.tuple #[.atom "ok", R₁]) ∧
        putRes res₂ = .ok (.tuple #[.atom "ok", R₂]) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) R₁ R₂ = .ok (.atom "true")) := by
  obtain ⟨bS₁, res₁, mo₁, run₁, cs₁⟩ := g_gupd_run2GK plJ sp mono fT fN inF sub cg ops lift hD tS shD eS₁ tSd₁ sSd₁
    dd₁ (m := m) (by omega) hS₁ hd₁
  obtain ⟨bS₂, res₂, mo₂, run₂, cs₂⟩ := g_gupd_run2GK plJ sp mono fT fN inF sub cg ops lift hD tS shD eS₂ tSd₂ sSd₂
    dd₂ (m := m) (by omega) hS₂ hd₂
  refine ⟨res₁, res₂, run₁, run₂, ?_⟩
  rcases cs₁ with ⟨rfl, -⟩ | ⟨rfl, hbD, Yd₁, fd₁, erd₁, hres₁⟩
  · exact Or.inl rfl
  have eb : bS₂ = Bool.true := by
    rw [mo₁] at mo₂
    have := Except.ok.inj mo₂
    cases bS₂
    · simp [boolAtom] at this
    · rfl
  subst eb
  rcases cs₂ with ⟨rfl, bad⟩ | ⟨-, -, Yd₂, fd₂, erd₂, hres₂⟩
  · exfalso
    rcases bad with e | nb | e
    · cases e
    · obtain ⟨b, hb⟩ := hbD; exact nb b hb
    · rw [← badD, erd₁] at e; cases e
  -- The values of both dynamic updates, and the static ones within them.
  have info : ∀ {rd Sd : Term} {Yd : List (Term × Term)} {fd : Term}, rd = .tuple #[.map [], .map Yd, .nil, fd] →
      (rd = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG Dy b) ∨ ∃ Yd fd, rd = .tuple #[.map [], .map Yd, .nil, fd] ∧
        TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
        ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧
        ∀ w, GDen Nd L N (J + 1) Sd w → GDen Nd L N (J + 1) (.map Yd) w) →
      TDA Nd L N (J + 1) (.map Yd) ∧
        ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧
        ∀ w, GDen Nd L N (J + 1) Sd w → GDen Nd L N (J + 1) (.map Yd) w := by
    intro rd Sd Yd fd e dd
    rcases dd with e' | nb | ⟨Yd', fd', e', tY, -, em, incl⟩
    · rw [e] at e'; cases e'
    · obtain ⟨b, hb⟩ := hbD; exact absurd hb (nb b)
    · rw [e] at e'
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.map.injEq, and_true, true_and] at e'
      obtain ⟨rfl, rfl⟩ := e'
      exact ⟨tY, em, incl⟩
  obtain ⟨tY₁, em₁, -⟩ := info erd₁ dd₁
  obtain ⟨tY₂, em₂, incl₂⟩ := info erd₂ dd₂
  have i12 := inD Yd₁ fd₁ Yd₂ fd₂ erd₁ erd₂
  have nn : ∀ w, ¬TDen Nd Ty (.map []) w := fun w => gdw_none sp.gc w
  have lN : lower (.map []) = .map [] := by simp [lower, rmDyn]
  have uN : upper (.map []) = .map [] := by simp [upper, mapLookup]
  have gN := ggt_noneGK sp (Nd := Nd)
  have hmK : K ≤ m := by omega
  have pE : putRes (.tuple #[.atom "error", .nil]) = .ok (.tuple #[.atom "ok", .map []]) := by
    simp [putRes, pure, Except.pure]
  have pC : ∀ c, putRes (.tuple #[.map [(.atom "dynamic", .map [])], c, .nil]) = .ok (.tuple #[.atom "ok", c]) := by
    intro c; simp [putRes, pure, Except.pure]
  rcases hres₁ with ⟨fe₁, rfl⟩ | ⟨fe₁, c₁, rfl, gc₁, -, uc₁, slo₁, sup₁⟩ <;>
    rcases hres₂ with ⟨fe₂, rfl⟩ | ⟨fe₂, c₂, rfl, gc₂, -, uc₂, slo₂, sup₂⟩
  · exact Or.inr ⟨_, _, pE, pE, ggT_sub_true sp gN gN hmK (fun w h => h) (fun w h => h)⟩
  · exact Or.inr ⟨_, _, pE, pC c₂, ggT_sub_true sp gN gc₂ hmK (fun w h => by rw [lN] at h; exact absurd h (nn w))
      (fun w h => by rw [uN] at h; exact absurd h (nn w))⟩
  · exact Or.inr ⟨_, _, pC c₁, pE, ggT_sub_true sp gc₁ gN hmK
      (fun w h => absurd (incl₂ w (inS w ((lift tSd₁ w).mpr ((slo₁ w).mp h)))) (em₂ fe₂ w))
      (fun w h => absurd (i12 w ((lift tY₁ w).mpr ((sup₁ w).mp h))) (em₂ fe₂ w))⟩
  · exact Or.inr ⟨_, _, pC c₁, pC c₂, ggT_sub_true sp gc₁ gc₂ hmK
      (fun w h => (slo₂ w).mpr ((lift tSd₂ w).mp (inS w ((lift tSd₁ w).mpr ((slo₁ w).mp h)))))
      (fun w h => (sup₂ w).mpr ((lift tY₂ w).mp (i12 w ((lift tY₁ w).mpr ((sup₁ w).mp h)))))⟩

/-- Static updates at two splits of a static map type of a group. -/
theorem g_supd_sub2GK {B : List (Term × Term)} (tD : TDA Nd L N (J + 1) (.map B))
    (sB : mapLookup B (.atom "dynamic") = none) {value rd₁ rd₂ s₁ s₂ : Term} {m : Nat} (hm : KJ + Kl + K + 2 ≤ m)
    (dd₁ : rd₁ = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG (.map B) b) ∨ ∃ Yd fd, rd₁ = .tuple #[.map [], .map Yd, .nil, fd] ∧
      TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧ True)
    (dd₂ : rd₂ = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG (.map B) b) ∨ ∃ Yd fd, rd₂ = .tuple #[.map [], .map Yd, .nil, fd] ∧
      TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧ True)
    (inD : ∀ Yd₁ fd₁ Yd₂ fd₂, rd₁ = .tuple #[.map [], .map Yd₁, .nil, fd₁] →
      rd₂ = .tuple #[.map [], .map Yd₂, .nil, fd₂] →
      ∀ w, GDen Nd L N (J + 1) (.map Yd₁) w → GDen Nd L N (J + 1) (.map Yd₂) w)
    (badD : rd₁ = .atom "badmap" ↔ rd₂ = .atom "badmap")
    (hd₁ : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map B) s₁ (forceOp value)
      (.atom "false") (boolAtom st) = .ok rd₁)
    (hd₂ : ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map B) s₂ (forceOp value)
      (.atom "false") (boolAtom st) = .ok rd₂) :
    ∃ r₁ r₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₁ (forceOp value) (.atom "false") =
        .ok r₁ ∧
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₂ (forceOp value) (.atom "false") = .ok r₂ ∧
      (r₁ = .atom "badmap" ∨ ∃ R₁ R₂, putRes r₁ = .ok (.tuple #[.atom "ok", R₁]) ∧
        putRes r₂ = .ok (.tuple #[.atom "ok", R₂]) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) R₁ R₂ = .ok (.atom "true")) := by
  obtain ⟨r₁, rr₁, h₁⟩ := g_supd3GK plJ sp mono fT fN inF sub cg ops lift tD sB hm dd₁ hd₁
  obtain ⟨r₂, rr₂, h₂⟩ := g_supd3GK plJ sp mono fT fN inF sub cg ops lift tD sB hm dd₂ hd₂
  refine ⟨r₁, r₂, rr₁, rr₂, ?_⟩
  rcases h₁ with ⟨rfl, -⟩ | ⟨mo, ⟨b, hb⟩, Yd₁, fd₁, e₁, tY₁, sY₁, h₁⟩
  · exact Or.inl rfl
  rcases h₂ with ⟨rfl, bad⟩ | ⟨-, -, Yd₂, fd₂, e₂, tY₂, sY₂, h₂⟩
  · exfalso
    rcases bad with e | e | e
    · rw [mo] at e; simp at e
    · rw [hb] at e; cases e
    · rw [← badD, e₁] at e; cases e
  have i12 := inD Yd₁ fd₁ Yd₂ fd₂ e₁ e₂
  have nn : ∀ w, ¬GDen Nd L N (J + 1) (.map []) w := fun w => gdw_none plJ.pk.gc w
  have tN : TDA Nd L N (J + 1) (.map []) := tda_map descrC_nil hashD_none
  have hmK : K ≤ m := by omega
  obtain ⟨Y₁, p₁, t₁, s₁'⟩ : ∃ Y₁ : List (Term × Term), putRes r₁ = .ok (.tuple #[.atom "ok", .map Y₁]) ∧
      TDA Nd L N (J + 1) (.map Y₁) ∧ ∀ w, GDen Nd L N (J + 1) (.map Y₁) w → GDen Nd L N (J + 1) (.map Yd₁) w := by
    rcases h₁ with ⟨-, rfl⟩ | rfl
    · exact ⟨[], by simp [putRes, pure, Except.pure], tN, fun w h => absurd h (nn w)⟩
    · exact ⟨Yd₁, by simp [putRes, pure, Except.pure], tY₁, fun w h => h⟩
  rcases h₂ with ⟨⟨-, emp⟩, rfl⟩ | rfl
  · refine Or.inr ⟨_, .map [], p₁, by simp [putRes, pure, Except.pure], subT_trueGK plJ sp mono fT fN inF sub cg ops
      lift (sub (inF t₁)) sp.gc.ops.none hmK fun w h => ?_⟩
    exact absurd (i12 w (s₁' w ((lift t₁ w).mpr h))) (emp w)
  · exact Or.inr ⟨_, .map Yd₂, p₁, by simp [putRes, pure, Except.pure], subT_trueGK plJ sp mono fT fN inF sub cg ops
      lift (sub (inF t₁)) (sub (inF tY₂)) hmK fun w h => (lift tY₂ w).mp (i12 w (s₁' w ((lift t₁ w).mpr h)))⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_put_upper_key` for every recursive group (`g_put_upper_keyGK`): putting at a gradual key type is a subtype of
putting at its upper bound, which does not give `:badmap` when the first does not. -/

/-- Puts at two splits of keys into a gradual map type, at the call depths of a second deep invariant covering the
updates and extra static map types, whose `map_only?/1` runs. -/
theorem g_gput_sub2_runGK {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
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
      .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → (∀ A ∈ extra, ∃ b : Bool, Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map A) =
        .ok (boolAtom b)) ∧
      ∃ res₁ res₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s₁ (forceOp v)
          (.atom "false") = .ok res₁ ∧
        Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s₂ (forceOp v) (.atom "false") =
          .ok res₂ ∧
        (res₁ = .atom "badmap" ∨ ∃ R₁ R₂, putRes res₁ = .ok (.tuple #[.atom "ok", R₁]) ∧
          putRes res₂ = .ok (.tuple #[.atom "ok", R₂]) ∧
          Elixir.Module.Types.Descr.«subtype?/2» (D m) R₁ R₂ = .ok (.atom "true")) := by
  obtain ⟨B₀, rS₁, rd₁, rS₂, rd₂, runS₁, runD₁, runS₂, runD₂, Nd, L, N, J, Sd₁, fs₁, Sd₂, fs₂, hJ, mt, hxE, po⟩ :=
    g_gput_setup2GK cn rn d cS cDy cv hS hDy hI hv g₁ na₁ g₂ na₂ hPm₁ hPm₂ hmono (extra.map Term.map)
  obtain ⟨KJ, plJ⟩ := po.one.pkL J
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, -, -, -, -, mono, fT, fN, inF, sub, cg, ops, lift, -⟩ := po.one.lev (J + 1) 1
  refine ⟨B₀ + KJ + Kl + K + 2, fun m hm => ⟨fun A mA => ?_, ?_⟩⟩
  · have tA := (arrows_static_tda cn mt (d + 1) (hE A mA) (cE A mA) (hxE _ (List.mem_map_of_mem mA))).1
    exact map_onlyGP plJ (tda_mono (by omega) tA) (m := m) (by omega)
  · exact g_gupd_sub2GK plJ sp mono fT fN inF sub cg ops lift hD po.one.tS po.one.shD po.one.eS po.one.tSd po.one.sSd
      po.one.dd po.two.eS po.two.tSd po.two.sSd po.two.dd po.inS po.inD po.badD (m := m) (by omega)
      (runS₁ m (by omega)) (runD₁ m (by omega)) (runS₂ m (by omega)) (runD₂ m (by omega))

/-- Static puts at two splits of keys into a static map type. -/
theorem g_supd_sub2_runGK {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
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
    (hmono : ∀ {V : Type} (den : Term → V → Prop) M v w, P₁ den M v w → P₂ den M v w) :
    ∃ Bd, ∀ m, Bd ≤ m → ∃ r₁ r₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₁ (forceOp v)
        (.atom "false") = .ok r₁ ∧
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map B) s₂ (forceOp v) (.atom "false") = .ok r₂ ∧
      (r₁ = .atom "badmap" ∨ ∃ R₁ R₂, putRes r₁ = .ok (.tuple #[.atom "ok", R₁]) ∧
        putRes r₂ = .ok (.tuple #[.atom "ok", R₂]) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) R₁ R₂ = .ok (.atom "true")) := by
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
  have weak : ∀ {rd Sd : Term}, (rd = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG (.map B) b) ∨ ∃ Yd fd,
      rd = .tuple #[.map [], .map Yd, .nil, fd] ∧ TDA Nd L N (J + 1) (.map Yd) ∧
      mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧
      ∀ w, GDen Nd L N (J + 1) Sd w → GDen Nd L N (J + 1) (.map Yd) w) →
      (rd = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG (.map B) b) ∨ ∃ Yd fd, rd = .tuple #[.map [], .map Yd, .nil, fd] ∧
      TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧ True) :=
    fun h => h.imp id (Or.imp id fun ⟨Yd, fd, e, t, sY, em, _⟩ => ⟨Yd, fd, e, t, sY, em, trivial⟩)
  refine ⟨B₀ + KJ + Kl + K + 2, fun m hm => ?_⟩
  exact g_supd_sub2GK plJ sp mono fT fN inF sub cg ops lift po.one.tD sB (m := m) (by omega) (weak po.one.dd)
    (weak po.two.dd) po.inD po.badD (runD₁ m (by omega)) (runD₂ m (by omega))

/-- On gradual types of a group, putting at a key type is a subtype of putting at its upper bound. -/
theorem g_put_upper_keyGK {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key value : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (hGv : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) value (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∀ R, Elixir.Module.Types.Descr.«map_put/3» (D m) map key value = .ok (.tuple #[.atom "ok", R]) →
      Elixir.Module.Types.Descr.«upper_bound/1» (D m) key = .ok (upper key) ∧
      ∃ R₂, Elixir.Module.Types.Descr.«map_put/3» (D m) map (upper key) value = .ok (.tuple #[.atom "ok", R₂]) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨Bk, s, neg, Ss, r, rs', neg', ds', runK, g, na, g', na', hPm, hPm', hmono⟩ := gkey_pairGK cn rn d ck hGk
  obtain ⟨BG, hG'⟩ := hG
  obtain ⟨BV, hGv'⟩ := hGv
  obtain ⟨BK, hGk'⟩ := hGk
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, -⟩ := recursive_group_pkgL cn rn [map, value, key]
  have ubK : ∀ dd, Elixir.Module.Types.Descr.«upper_bound/1» dd key = .ok (upper key) :=
    ub_upperGK cn mt₀ ck (hx₀ _ (by simp)) hGk'
  -- Both puts from the updates at both splits.
  have fin : ∀ {mp : Term} {m : Nat} {R : Term} {res₁ res₂ : Term},
      Elixir.Module.Types.Descr.«map_put/3» (D m) mp key value = putRes res₁ →
      Elixir.Module.Types.Descr.«map_put/3» (D m) mp (upper key) value = putRes res₂ →
      (res₁ = .atom "badmap" ∨ ∃ R₁ R₂, putRes res₁ = .ok (.tuple #[.atom "ok", R₁]) ∧
        putRes res₂ = .ok (.tuple #[.atom "ok", R₂]) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) R₁ R₂ = .ok (.atom "true")) →
      Elixir.Module.Types.Descr.«map_put/3» (D m) mp key value = .ok (.tuple #[.atom "ok", R]) →
      Elixir.Module.Types.Descr.«upper_bound/1» (D m) key = .ok (upper key) ∧
      ∃ R₂, Elixir.Module.Types.Descr.«map_put/3» (D m) mp (upper key) value = .ok (.tuple #[.atom "ok", R₂]) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) R R₂ = .ok (.atom "true") := by
    intro mp m R res₁ res₂ f₁ f₂ h run
    refine ⟨ubK _, ?_⟩
    rw [f₁] at run
    rw [f₂]
    rcases h with rfl | ⟨R₁, R₂, h₁, h₂, sub⟩
    · simp [putRes] at run
    · rw [h₁] at run
      cases run
      exact ⟨R₂, h₂, sub⟩
  rcases gradual_casesGP cn mt₀ cv (hx₀ _ (by simp)) hGv' with ⟨hvs, sv⟩ |
    ⟨Zv, Dv, rfl, hZ, -, cDv, -, hDv, -⟩
  · rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, hI⟩
    · rcases sm with rfl | ⟨X, rfl, sX⟩
      · exact ⟨0, fun m _ R run => by simp [Elixir.Module.Types.Descr.«map_put/3»] at run⟩
      obtain ⟨Bd, run⟩ := g_supd_sub2_runGK cn rn d cm hs cv hvs g na g' na' hPm hPm' hmono
      refine ⟨Bk + Bd, fun m hm R => ?_⟩
      obtain ⟨hk₁, hk₂⟩ := runK m (by omega)
      obtain ⟨r₁, r₂, rr₁, rr₂, h⟩ := run m (by omega)
      exact fin (by rw [put_static_value_g (X := X) hk₁ sv, rr₁]; rfl) (by rw [put_static_value_g (X := X) hk₂ sv, rr₂]; rfl) h
    · obtain ⟨B, run⟩ := g_gput_sub2_runGK cn rn d hD cS cDy cv (Or.inr hS) hDy (Or.inr ⟨BG, hI⟩) hvs g na g' na'
        hPm hPm' hmono [] (by simp) (by simp)
      refine ⟨Bk + B, fun m hm R => ?_⟩
      obtain ⟨hk₁, hk₂⟩ := runK m (by omega)
      obtain ⟨-, r₁, r₂, rr₁, rr₂, h⟩ := run m (by omega)
      exact fin (by rw [put_static_value_g (X := X) hk₁ sv, rr₁]; rfl) (by rw [put_static_value_g (X := X) hk₂ sv, rr₂]; rfl) h
  -- A gradual value: its dynamic part is put into the type holding the map type's upper bound as dynamic part.
  have main : ∀ {X : List (Term × Term)}, Canonical (.map (rmDyn X)) →
      «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      Canonical (upper (.map X)) →
      «arrows_static?/2» (upper (.map X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      ∃ B, ∀ m, B ≤ m → ∀ R, Elixir.Module.Types.Descr.«map_put/3» (D m) (.map X) key (.map Zv) =
        .ok (.tuple #[.atom "ok", R]) →
        Elixir.Module.Types.Descr.«upper_bound/1» (D m) key = .ok (upper key) ∧
        ∃ R₂, Elixir.Module.Types.Descr.«map_put/3» (D m) (.map X) (upper key) (.map Zv) =
          .ok (.tuple #[.atom "ok", R₂]) ∧ Elixir.Module.Types.Descr.«subtype?/2» (D m) R R₂ = .ok (.atom "true") := by
    intro X cS hS cY hY
    have hD' : mapLookup (dynG X) (.atom "dynamic") = some (upper (.map X)) := by simp [dynG, mapLookup, upper]
    have e0 : rmDyn (dynG X) = [] := by simp [dynG, rmDyn]
    have cS' : Canonical (.map (rmDyn (dynG X))) := by rw [e0]; exact canon_nilGP
    obtain ⟨B, run⟩ := g_gput_sub2_runGK cn rn d hD' cS' cY cDv (Or.inl e0) hY (Or.inl e0) hDv g na g' na'
      hPm hPm' hmono [rmDyn X] (by simpa using cS) (by simpa using hS)
    refine ⟨Bk + B, fun m hm R hput => ?_⟩
    obtain ⟨hk₁, hk₂⟩ := runK m (by omega)
    obtain ⟨mos, r₁, r₂, rr₁, rr₂, h⟩ := run m (by omega)
    obtain ⟨b, mo⟩ := mos (rmDyn X) (by simp)
    cases b
    · rw [put_gradual_value_bad hk₁ hZ mo] at hput; cases hput
    exact fin (by rw [put_gradual_value_g hk₁ hZ mo, rr₁]; rfl) (by rw [put_gradual_value_g hk₂ hZ mo, rr₂]; rfl) h hput
  rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, -⟩
  · rcases sm with rfl | ⟨X, rfl, sX⟩
    · exact ⟨0, fun m _ R run => by simp [Elixir.Module.Types.Descr.«map_put/3»] at run⟩
    have uX : upper (.map X) = .map X := upper_static sX
    have rX : rmDyn X = X := rmDyn_static sX
    exact main (by rw [rX]; exact cm) (by rw [rX]; exact hs) (by rw [uX]; exact cm) (by rw [uX]; exact hs)
  · have uX : upper (.map X) = Dy := upper_dyn hD
    exact main cS hS (by rw [uX]; exact cDy) (by rw [uX]; exact hDy)

end Elixir.STTDescrProofsTest.Nest
