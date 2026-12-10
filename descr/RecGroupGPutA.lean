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
