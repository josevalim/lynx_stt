module

public import Erlang.program
public import RecGroupGOldUOH
public import RecGroupStExUP
public import RecGroupUpdFound
public import RecGroupBadDomainPB

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Updating with a constant at the split of a gradual key type, asking for the old values, on the parts of a map type
of a group (`g_type_old_updUP`: the old values at the keys and the found flag `FoundG`, as when deleting), and keeping
or rejecting at a static split (`g_type_kr_exactUP`: the run exists for either static flag, and its maps are exactly
those of the static splits the split selects). -/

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

/-- `map_update_static/5` for a constant `fld` at the split of a gradual key type, on a map whose map field is a field of the group,
for either flag: `:badmap`, or the old values at the keys, at level `M`, and the found flag `FoundG` of the maps of the
field. -/
theorem g_static_old_updUP {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b)
    (fb : MField (TDA Nd L N n) b) {rk Os : List String} {neg : Term} {Ds Do : List String}
    (gs : GSplit rk Os neg Ds Do) (fld : Term) {md : String} (hmd : Mode md) (st : Bool)
    (hM : ∀ R : List Term, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b =
      .ok (Term.list R)) →
      2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds.length + Do.length + rk.length + R.length + Os.length ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m)
    (hkL : ∀ k, k + 10 = m → HkLUG Nd L N n Ty F M k fld md) {res : Term}
    (run : Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map X) (gsT rk Os neg Ds Do)
      (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (.atom "true") (boolAtom st) = .ok res) :
    (res = .atom "badmap" ∧ ∀ w, denMF Ty (TDen Nd Ty) b w = Bool.false) ∨
      ∃ T Y el f, res = .tuple #[T, Y, Term.list el, boolAtom f] ∧
      (∃ w, denMF Ty (TDen Nd Ty) b w = Bool.true) ∧ F M T ∧
      (∀ x, TDen Nd Ty T x ↔ ∃ w, denMF Ty (TDen Nd Ty) b w = Bool.true ∧ ∃ κ, GKey rk Os neg Ds Do κ ∧
        w κ = some x) ∧
      (f = Bool.true ↔ FoundG (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) rk Os neg Ds Do md st) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
  obtain ⟨ob, -, -, -, resp⟩ := fetch_base pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift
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
  have ops' : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => ⟨fun ha hb => let ⟨c, hc, run, sem⟩ := (ops S i hi).opt_unionU ha hb
      ⟨c, hc, fun m hm => run m (by omega), sem⟩⟩
  have cv : ∀ {x}, MField (TDA Nd L N n) x → ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) x w = denMF Ty (TDen Nd Ty) x w :=
    fun fx w => denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N n) K₀).mono (by omega)) fx w
  have cvF : (fun u => denMF (TDA Nd L N n) (TDen Nd Ty) b u = Bool.true) =
      (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) := funext fun u => by rw [cv fb u]
  obtain ⟨R₀, rR₀, -, -⟩ := neg_keys_splitU (den := TDen Nd Ty) ob fb gs.ok
  have hM₀ := hM R₀ rR₀
  rcases gvf_staticUO ob' mz obT' mono inB sub ops' resp esem jops jsem (n := k + 4) (by omega) hmd gs st hb fb
      fld (fun R hR => by have := hM R hR; omega)
      (fun lines hl hc bd a => by
        obtain ⟨ba, Fo, rb, hF, sF⟩ := hkL k rfl lines hl (by omega) bd a
        exact ⟨ba, Fo, rb, dg_fv_le mono hc hF, sF⟩) res run with
    ⟨rfl, nm⟩ | ⟨T, Y, el, f, e, ⟨w₀, hw₀⟩, hT, sT, fT'⟩
  · exact Or.inl ⟨rfl, fun w => by rw [← cv fb]; exact nm w⟩
  · rw [cvF] at fT'
    exact Or.inr ⟨T, Y, el, f, e, ⟨w₀, by rw [← cv fb]; exact hw₀⟩, hT,
      fun x => (sT x).trans (by simp only [cv fb]), fT'⟩

/-- `g_static_old_updUP` on the top type or a static map type of the group, for a constant. -/
theorem g_type_old_updUP {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {rk Os : List String} {neg : Term} {Ds Do : List String}
    (gs : GSplit rk Os neg Ds Do) (fld : Term) {md : String} (hmd : Mode md) (st : Bool)
    (hM : ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds.length + Do.length + rk.length + R.length + Os.length ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m)
    (hkL : ∀ k, k + 10 = m → HkLUG Nd L N n Ty F M k fld md) {res : Term}
    (run : Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z (gsT rk Os neg Ds Do)
      (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (.atom "true") (boolAtom st) = .ok res) :
    OldDelUO Nd Ty (F M) Z rk Os neg Ds Do md st res := by
  have fin : ∀ {b : Term}, MFieldOfKG Z b → (r : Term) → mapLookup (fieldsGU Z) (.atom "map") = some b →
      MField (TDA Nd L N n) b →
      Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map (fieldsGU Z)) (gsT rk Os neg Ds Do)
        (.tuple #[.tuple #[.atom "constant", fld], .atom md]) (.atom "true") (boolAtom st) = .ok r → r = res →
      OldDelUO Nd Ty (F M) Z rk Os neg Ds Do md st res := by
    intro b hZb r hb fb h e
    subst e
    unfold OldDelUO
    rw [mOf_fieldUK hZb]
    rcases g_static_old_updUP pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb fb gs fld hmd st
        (fun R hR => hM b R hb hR) hm hkL h with ⟨rfl, nm⟩ | ⟨T, Y, el, f, e, ex, hT, sT, fT'⟩
    · exact Or.inl ⟨Or.inl rfl, fun u h => by have := nm u; simp only at h; rw [this] at h; cases h⟩
    · exact Or.inr ⟨T, Y, el, f, e, ex, hT, sT, fT'⟩
  rcases shZ with rfl | ⟨B, rfl, sB⟩
  · have hb : mapLookup [(Term.atom "map", Term.tuple #[.integer 61102469, .atom "open", .nil])] (.atom "map") =
        some (.tuple #[.integer 61102469, .atom "open", .nil]) := by simp [mapLookup]
    refine fin (Or.inl ⟨rfl, rfl⟩) res hb (Or.inl ⟨61102469, rfl⟩) ?_ rfl
    rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at run
    have gk : getMapKeys [Term.atom "map"] (.atom "term") = [] := by simp [getMapKeys]
    simp only [gk] at run
    exact run
  · have sX : DescrT Nd L N n B := tda_succ_fields pl.pk.gc.shape hZ
    cases hb : mapLookup B (.atom "map") with
    | some b => exact fin (Or.inr ⟨B, rfl, hb⟩) res hb (fieldC_map (sX.fields "map" b hb)) run rfl
    | none =>
      rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at run
      simp [getMapKeys_single, hb] at run
      refine Or.inl ⟨Or.inr run.symm, fun u ⟨b, hZb, _⟩ => ?_⟩
      rcases hZb with ⟨e, -⟩ | ⟨B', e, hb'⟩
      · cases e
      · cases e; rw [hb] at hb'; cases hb'


/-- `map_update_static/5` keeping or rejecting a static value at a static split, on a map whose map field is a field of
the group, for either flag: the run exists, and gives `:badmap` exactly when the field has no maps, or maps exactly those
of the static splits the split selects, at level `M'`. -/
theorem g_static_kr_exactUP {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b)
    (fb : MField (TDA Nd L N n) b) {rk Ds : List String} {neg : Term}
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N', neg = .map N' → rk = [])
    (hNa : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s) {v : Term} (hv : TDA Nd L N n v) (vne : ∃ x, TDen Nd Ty v x)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) (keep : Bool)
    {M' : Nat} (hM' : M' < M)
    (hMk : ∀ R, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk.length Ds.length R.length ≤ M')
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Bool) :
    ∃ res, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map X) (splitT (rk.map Term.atom) neg
        (Ds.map Term.atom)) (keepOp v keep) (.atom "true") (boolAtom st) = .ok res ∧
      ((res = .atom "badmap" ∧ ∀ w, denMF Ty (TDen Nd Ty) b w = Bool.false) ∨
        ∃ T Y er f, res = .tuple #[T, Y, er, f] ∧ (∃ w, denMF Ty (TDen Nd Ty) b w = Bool.true) ∧
          MapsYL (F M') Ty (TDen Nd Ty) Y (KRSemUK (TDen Nd Ty) (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true)
            (SplitKey (rk.map Term.atom) neg (Ds.map Term.atom)) v keep)) := by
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
  have opsA : ∀ S i, i < M' → OptAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => (ops S i (by omega)).restrict id id id (by omega)
  have subcB : ∀ {a b}, TDA Nd L N n a → TDA Nd L N n b → (∀ v, TDen Nd Ty a v → TDen Nd Ty b v) →
      ∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kb ≤ m →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true") := by
    intro a b ha hb incl m hm
    rw [sub2_eq, g_sub3T sp (subB ha) (subB hb) (by omega), bp_true.mpr (show TSub Nd Ty a b from incl)]
    rfl
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
  obtain ⟨R₀, rR₀, -, -⟩ := neg_keys_splitU (den := TDen Nd Ty) ob fb ok
  have kkR : ∀ kk : Nat, (neg = .atom "nil" → kk = 0) → (∀ N', neg = .map N' → ∀ R : List Term,
      Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (k + 4 + 6)) (.map N') b = .ok (Term.list R) →
        kk = R.length) → kk = R₀.length := by
    intro kk h0 hR
    rcases ok.hneg with e | ⟨N', e⟩
    · subst e; rw [h0 rfl]
      have := rR₀ 0
      simp [Elixir.Module.Types.Descr.«map_keys_from_negated_set/2»] at this
      cases R₀ with
      | nil => rfl
      | cons _ _ => simp [Term.list] at this
    · subst e; exact hR N' rfl R₀ (rR₀ (k + 9))
  have cvF : (fun u => denMF (TDA Nd L N n) (TDen Nd Ty) b u = Bool.true) =
      (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) := funext fun u => by rw [cv fb u]
  have sv' : v = .atom "term" ∨ ∃ Z, v = .map Z := sv.imp id fun ⟨Z, e, _⟩ => ⟨Z, e⟩
  -- A static split selected by the split updates with fewer maps.
  have back : ∀ {Mx : MW GW → Prop} {Dm : List String}, (∀ d, d ∈ Dm ↔ d ∈ Ds ∧ (keep = Bool.true ∨ KindHeld Mx d)) →
      ∀ w, KRSemUK (TDen Nd Ty) Mx (SplitKey (rk.map Term.atom) neg (Ds.map Term.atom)) v keep w →
        UpdSemKR (TDen Nd Ty) Mx rk neg Dm v keep w := by
    rintro Mx Dm mDm w ⟨rs, Dsx, Dmx, negx, okx, -, keysx, mDmx, hx⟩
    exact upd_mono (fun u h => h) (fun x h => h) vne okx ok nr keysx mDmx mDm hx
  obtain ⟨res', rs', hres⟩ := upd_staticGBW ob' esem jops jsem
      (Q := fun Mx Y => MapsYL (F M') Ty (TDen Nd Ty) Y
        (KRSemUK (TDen Nd Ty) Mx (SplitKey (rk.map Term.atom) neg (Ds.map Term.atom)) v keep))
      (s := splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (op := keepOp v keep)
      (f₁ := .atom "true") (f₂ := .atom "true") hNa (n := k + 4) (by omega) hb fb (fun lines hl hne hc inB' hneg => by
        have sbd : ∀ w, denMF Ty (TDen Nd Ty) b w = Bool.true ↔ ∃ L ∈ lines, InMLine (TDen Nd Ty) L w :=
          fun w => by rw [← cv fb w]; exact inB' w
        obtain ⟨T, Y, er, f, run, Dm, mDm, hY⟩ := upd_dnf_krUK ob' mz obT' mono sub fT fN opsA inB cv subcB
          (n := k + 4) (by omega) hv sv' vne keep b fb lines hl hne sbd ok nr hneg (fun kk h0 hR =>
            Nat.le_trans (updLvlBW_le (fun Ln mL => (hl Ln mL).1) hc _ _ _) (Nat.le_trans (by
              rw [kkR kk h0 hR]; unfold updBoundBW; omega) (hMk R₀ rR₀)))
        exact ⟨T, Y, er, f, run, hY.congrUO fun w =>
          ⟨fun hw => ⟨rk, Ds, Dm, neg, ok, nr, fun κ h => h, mDm, hw⟩, back mDm w⟩⟩)
  have hst : ∃ res, Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 10)) (.map X)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (keepOp v keep) (.atom "true") (boolAtom st) = .ok res ∧
      (res' = res ∨ RelFUP res' res) := by
    cases st
    · rw [keepOp_cOp] at rs' ⊢
      exact static_st_exUP (k + 8) _ _ _ _ _ _ _ (mode_modeS keep) rs'
    · exact ⟨res', rs', Or.inl rfl⟩
  obtain ⟨res, rr, rel⟩ := hst
  rw [cvF] at hres
  refine ⟨res, rr, ?_⟩
  rcases hres with ⟨rfl, h⟩ | ⟨T', Y', er', f', rfl, ex, hQ⟩
  · refine Or.inl ⟨?_, fun w => ?_⟩
    · rcases rel with rfl | ⟨_, _, _, _, _, _, e, -⟩
      · rfl
      · cases e
    · have := h w
      rwa [cv fb w] at this
  · rcases rel with rfl | ⟨v', bd, e₁, f₁, e₂, f₂, e, rfl⟩
    · exact Or.inr ⟨T', Y', er', f', rfl, by rw [← cvF] at ex ⊢; exact ex, hQ⟩
    · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      exact Or.inr ⟨_, _, _, _, rfl, by rw [← cvF] at ex ⊢; exact ex, hQ⟩

/-- `g_static_kr_exactUP` on the top type or a static map type of the group. -/
theorem g_type_kr_exactUP {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none) {rk Ds : List String} {neg : Term}
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N', neg = .map N' → rk = [])
    (hNa : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s) {v : Term} (hv : TDA Nd L N n v) (vne : ∃ x, TDen Nd Ty v x)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) (keep : Bool)
    {M' : Nat} (hM' : M' < M)
    (hMk : ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk.length Ds.length R.length ≤ M')
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Bool) :
    ∃ res, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z (splitT (rk.map Term.atom) neg
        (Ds.map Term.atom)) (keepOp v keep) (.atom "true") (boolAtom st) = .ok res ∧
      (((res = .atom "badmap" ∨ res = .tuple #[.map [], .map [], .nil, .atom "false"]) ∧ ∀ u, ¬MOfUK Nd Ty Z u) ∨
        ∃ T Y er f, res = .tuple #[T, Y, er, f] ∧ (∃ u, MOfUK Nd Ty Z u) ∧
          MapsYL (F M') Ty (TDen Nd Ty) Y (KRSemUK (TDen Nd Ty) (MOfUK Nd Ty Z)
            (SplitKey (rk.map Term.atom) neg (Ds.map Term.atom)) v keep)) := by
  have fin : ∀ {b : Term}, MFieldOfKG Z b → (W : List (Term × Term)) → mapLookup W (.atom "map") = some b →
      MField (TDA Nd L N n) b → (∀ R, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b =
        .ok (Term.list R)) → updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk.length Ds.length R.length ≤
        M') →
      (∀ r, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map W) (splitT (rk.map Term.atom) neg
        (Ds.map Term.atom)) (keepOp v keep) (.atom "true") (boolAtom st) = .ok r →
        Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z (splitT (rk.map Term.atom) neg
        (Ds.map Term.atom)) (keepOp v keep) (.atom "true") (boolAtom st) = .ok r) →
      ∃ res, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z (splitT (rk.map Term.atom) neg
        (Ds.map Term.atom)) (keepOp v keep) (.atom "true") (boolAtom st) = .ok res ∧
      (((res = .atom "badmap" ∨ res = .tuple #[.map [], .map [], .nil, .atom "false"]) ∧ ∀ u, ¬MOfUK Nd Ty Z u) ∨
        ∃ T Y er f, res = .tuple #[T, Y, er, f] ∧ (∃ u, MOfUK Nd Ty Z u) ∧
          MapsYL (F M') Ty (TDen Nd Ty) Y (KRSemUK (TDen Nd Ty) (MOfUK Nd Ty Z)
            (SplitKey (rk.map Term.atom) neg (Ds.map Term.atom)) v keep)) := by
    intro b hZb W hb fb hMb tr'
    rw [mOf_fieldUK hZb]
    obtain ⟨res, rr, h⟩ := g_static_kr_exactUP pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb fb ok nr hNa
      hv vne sv keep hM' hMb hm st
    refine ⟨res, tr' res rr, ?_⟩
    rcases h with ⟨rfl, nm⟩ | h
    · exact Or.inl ⟨Or.inl rfl, fun u h => by have := nm u; simp only at h; rw [this] at h; cases h⟩
    · exact Or.inr h
  rcases shZ with rfl | ⟨B, rfl, sB⟩
  · have hb : mapLookup [(Term.atom "map", Term.tuple #[.integer 61102469, .atom "open", .nil])] (.atom "map") =
        some (.tuple #[.integer 61102469, .atom "open", .nil]) := by simp [mapLookup]
    refine fin (Or.inl ⟨rfl, rfl⟩) _ hb (Or.inl ⟨61102469, rfl⟩) (fun R hR => hMk _ R hb hR) fun r h => ?_
    rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def]
    have gk : getMapKeys [Term.atom "map"] (.atom "term") = [] := by simp [getMapKeys]
    simp only [gk]
    exact h
  · have sX : DescrT Nd L N n B := tda_succ_fields pl.pk.gc.shape hZ
    cases hb : mapLookup B (.atom "map") with
    | some b =>
      exact fin (Or.inr ⟨B, rfl, hb⟩) B hb (fieldC_map (sX.fields "map" b hb)) (fun R hR => hMk _ R hb hR)
        fun r h => h
    | none =>
      refine ⟨_, ?_, Or.inl ⟨Or.inr rfl, fun u ⟨b, hZb, _⟩ => ?_⟩⟩
      · rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def]
        simp [getMapKeys_single, hb]
      · rcases hZb with ⟨e, -⟩ | ⟨B', e, hb'⟩
        · cases e
        · cases e; rw [hb] at hb'; cases hb'


end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The upper-key law for an update at one call depth, given the old values of both parts at the split of a gradual
key type and at the split of its upper bound, and the maps of the results (`g_upd_grad_coreUP`, `g_upd_static_coreUP`):
the update at the upper bound's split runs, its old values hold those at the key's split, and its maps those the
hypothesis on the maps gives. The modes differ only in where the maps come from. -/

/-- The map component of a result of `map_update_static/5` as `map_update_unchecked/4` reads it. -/
def YCUP (r y : Term) : Prop :=
  (r = .atom "badmap" ∧ y = .map []) ∨ ∃ a e f, r = .tuple #[a, y, e, f]

/-- The old values of a part at two splits: the run at the second exists when the first does. -/
def PartOldUP (Nd : List Term) (Ty E : Term → Prop) (m : Nat) (Z s₁ s₂ op : Term) (rk Os : List String) (ng : Term)
    (Ds Do : List String) (rk₂ Ds₂ : List String) (neg₂ : Term) (md : String) (st : Bool) : Prop :=
  ∀ r₁, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z s₁ op (.atom "true") (boolAtom st) = .ok r₁ →
    OldDelUO Nd Ty E Z rk Os ng Ds Do md st r₁ ∧ ∃ r₂,
      Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z s₂ op (.atom "true") (boolAtom st) = .ok r₂ ∧
      OldDelUO Nd Ty E Z rk₂ [] neg₂ Ds₂ [] md st r₂

section
variable {Nd L : List Term} {N n K₀ : Nat} (pk : GPkg Nd L N (n + 1) K₀)
  {Fn Ty : Term → Prop} {K Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (cg : ∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A))
  (unf : ∀ {a} {A : List (Term × Term)}, TDA Nd L N (n + 1) a → (∀ m, 3 ≤ m → Unf (D m) a A) →
    TDA Nd L N (n + 1) (.map A))
include pk sp mono inF sub ops lift fT fN cg unf

/-- The upper-key law of an update on a gradual map type at one call depth. -/
theorem g_upd_grad_coreUP {X : List (Term × Term)} {Dy : Term} (hD : mapLookup X (.atom "dynamic") = some Dy)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {rk₂ Ds₂ : List String} {neg₂ : Term} (ok₂ : SplitOk (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom))
    (nr₂ : ∀ N', neg₂ = .map N' → rk₂ = []) (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hkey : ∀ κ, GKey rk Os ng Ds Do κ ↔ SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    {op : Term} {md : String} {J : Nat} (hJ : J < M) {k : Nat} (hk : Kl + K + 4 ≤ k)
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D (k + 2)) (.map (rmDyn X)) = .ok (.atom "true"))
    (kD : Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "map") = .ok (.atom "true"))
    (PS : PartOldUP Nd Ty (F J) (k + 2) (.map (rmDyn X)) (gsT rk Os ng Ds Do)
      (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) op rk Os ng Ds Do rk₂ Ds₂ neg₂ md Bool.true)
    (PD : PartOldUP Nd Ty (F J) (k + 2) Dy (gsT rk Os ng Ds Do)
      (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) op rk Os ng Ds Do rk₂ Ds₂ neg₂ md Bool.false)
    (DS : ∀ s r T Y er f, Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) Dy s op (.atom "true")
      (.atom "false") = .ok r → r = .tuple #[T, Y, er, f] →
      (s = gsT rk Os ng Ds Do ∨ s = splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) →
      ∃ Y', Y = .map Y' ∧ mapLookup Y' (.atom "dynamic") = none)
    (hF : ∃ b, MFieldOfKG Dy b)
    (MH : ∀ {rS₁ rS₂ rd₁ rd₂ sd sd₂ R : Term} {Yd Yd₂ : List (Term × Term)}, (∃ b, MFieldOfKG Dy b) →
      Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) (.map (rmDyn X)) (gsT rk Os ng Ds Do) op
        (.atom "true") (.atom "true") = .ok rS₁ →
      Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) (.map (rmDyn X))
        (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) op (.atom "true") (.atom "true") = .ok rS₂ →
      Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) Dy (gsT rk Os ng Ds Do) op
        (.atom "true") (.atom "false") = .ok rd₁ →
      Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) Dy
        (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) op (.atom "true") (.atom "false") = .ok rd₂ →
      YCUP rS₁ sd → YCUP rS₂ sd₂ → (∃ a e f, rd₁ = .tuple #[a, .map Yd, e, f]) →
      (∃ a e f, rd₂ = .tuple #[a, .map Yd₂, e, f]) →
      Elixir.Module.Types.Descr.«opt_union/2» (D (k + 2)) sd (.map [(.atom "dynamic", .map Yd)]) = .ok R →
      ∃ R₂, Elixir.Module.Types.Descr.«opt_union/2» (D (k + 2)) sd₂ (.map [(.atom "dynamic", .map Yd₂)]) = .ok R₂ ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D (k + 2)) R R₂ = .ok (.atom "true"))
    {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (k + 2)) (.map X) (gsT rk Os ng Ds Do) op
      (.atom "true") = .ok (.tuple #[T, R, er])) :
    ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (k + 2)) (.map X)
        (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) op (.atom "true") = .ok (.tuple #[T₂, R₂, er₂]) ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D (k + 2)) T T₂ = .ok (.atom "true") ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D (k + 2)) R R₂ = .ok (.atom "true") := by
  have hdyn : ∀ Td Yd ed fd, Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 1 + 1)) Dy (gsT rk Os ng Ds Do)
      op (.atom "true") (.atom "false") = .ok (.tuple #[Td, Yd, ed, fd]) →
      ∃ Y', Yd = .map Y' ∧ mapLookup Y' (.atom "dynamic") = none :=
    fun Td Yd ed fd h => DS _ _ _ _ _ _ h rfl (Or.inl rfl)
  obtain ⟨Yd₀, res, sd₀, ⟨Td₀, ed₀, fd₀, hdy⟩, sY₀, hres, hsd, hR⟩ := grad_upd_inv hD hdyn run
  obtain ⟨od, r₂d, rr₂d, od₂⟩ := PD _ hdy
  obtain ⟨os, r₂s, rr₂s, os₂⟩ := PS _ hres
  -- The static part's view at both splits.
  obtain ⟨sv, se, sS, hsv, vS⟩ : ∃ sv se, ((res = .atom "badmap" ∧ sv = .map [] ∧ sd₀ = .map [] ∧ se = []) ∨
      ∃ fs, res = .tuple #[sv, sd₀, Term.list se, fs]) ∧ F J sv ∧
      ∀ x, TDen Nd Ty sv x ↔ ∃ w, MOfUK Nd Ty (.map (rmDyn X)) w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x := by
    rcases os with ⟨rfl | rfl, nm⟩ | ⟨T', Y', el, f, rfl, -, hT, sT, -⟩
    · rcases hsd with ⟨-, rfl⟩ | ⟨_, _, _, e⟩
      · exact ⟨.map [], [], Or.inl ⟨rfl, rfl, rfl, rfl⟩, fN J, fun x =>
          ⟨fun h => absurd h (gdw_none sp.gc x), fun ⟨w, hw, _⟩ => absurd hw (nm w)⟩⟩
      · cases e
    · rcases hsd with ⟨e, -⟩ | ⟨_, _, _, e⟩
      · cases e
      · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e
        obtain ⟨-, rfl, -⟩ := e
        exact ⟨.map [], [], Or.inr ⟨.atom "false", by simp [Term.list]⟩, fN J, fun x =>
          ⟨fun h => absurd h (gdw_none sp.gc x), fun ⟨w, hw, _⟩ => absurd hw (nm w)⟩⟩
    · rcases hsd with ⟨e, -⟩ | ⟨_, _, _, e⟩
      · cases e
      · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e
        obtain ⟨-, rfl, -⟩ := e
        exact ⟨T', el, Or.inr ⟨boolAtom f, rfl⟩, hT, sT⟩
  obtain ⟨sv₂, sd₂, se₂, sS₂, hsv₂, vS₂⟩ : ∃ sv₂ sd₂ se₂, ((r₂s = .atom "badmap" ∧ sv₂ = .map [] ∧ sd₂ = .map [] ∧
      se₂ = []) ∨ ∃ fs, r₂s = .tuple #[sv₂, sd₂, Term.list se₂, fs]) ∧ F J sv₂ ∧
      ∀ x, TDen Nd Ty sv₂ x ↔ ∃ w, MOfUK Nd Ty (.map (rmDyn X)) w ∧ ∃ κ, GKey rk₂ [] neg₂ Ds₂ [] κ ∧
        w κ = some x := by
    rcases os₂ with ⟨rfl | rfl, nm⟩ | ⟨T', Y', el, f, rfl, -, hT, sT, -⟩
    · exact ⟨.map [], .map [], [], Or.inl ⟨rfl, rfl, rfl, rfl⟩, fN J, fun x =>
        ⟨fun h => absurd h (gdw_none sp.gc x), fun ⟨w, hw, _⟩ => absurd hw (nm w)⟩⟩
    · exact ⟨.map [], .map [], [], Or.inr ⟨.atom "false", by simp [Term.list]⟩, fN J, fun x =>
        ⟨fun h => absurd h (gdw_none sp.gc x), fun ⟨w, hw, _⟩ => absurd hw (nm w)⟩⟩
    · exact ⟨T', Y', el, Or.inr ⟨boolAtom f, rfl⟩, hT, sT⟩
  -- The dynamic part at the key's split.
  rcases old_viewUO sp (fN J) od with ⟨e, -⟩ | ⟨Td, Yd', el, fd, e, hTd, sTd, fF, -, fM⟩
  · cases e
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  obtain ⟨dT, T', shT, rT, gT, loT, upT⟩ := g_old_unionUO pk sp mono fT fN inF sub cg ops lift unf hJ hsv hTd
    (m := k + 2) (by omega)
  have run' := gupd_runUO hD kD mo hres sS hdy sY₀ shT rT hR
  rw [run] at run'
  have ft : fd = Bool.true := by cases fd <;> simp_all
  subst ft
  simp only [↓reduceIte, Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at run'
  obtain ⟨rfl, -⟩ := run'
  -- The flag of the dynamic part carries to the upper bound's split.
  obtain ⟨rk', Ds', -, gs₂, hk₂, -, erk, eDs⟩ := splitT_strs ok₂ (fun N' e => by rw [nr₂ N' e]; rfl) na₂
    (fun κ => Iff.rfl)
  obtain rfl : rk₂ = rk' := map_atom_injUO erk
  obtain rfl : Ds₂ = Ds' := map_atom_injUO eDs
  have fnd₂ := foundG_key gs gs₂ (fun κ h => (hk₂ κ).mpr ((hkey κ).mp h)) rfl nr₂ (fF rfl)
  have exD := fM rfl
  rcases old_viewUO sp (fN J) od₂ with ⟨rfl, nm⟩ | ⟨Td₂, Yd₂, el₂, fd₂, rfl, hTd₂, sTd₂, -, fF₂, -⟩
  · obtain ⟨u, hu⟩ := exD; exact absurd hu (nm u)
  obtain rfl := fF₂ exD fnd₂
  obtain ⟨Ydl₂, rfl, sY₂⟩ := DS _ _ _ _ _ _ rr₂d rfl (Or.inr rfl)
  obtain ⟨dT₂, T₂, shT₂, rT₂, gT₂, loT₂, upT₂⟩ := g_old_unionUO pk sp mono fT fN inF sub cg ops lift unf hJ hsv₂
    hTd₂ (m := k + 2) (by omega)
  have y₁ : YCUP res sd₀ := by
    rcases sS with ⟨e, -, e', -⟩ | ⟨fs, e⟩
    · exact Or.inl ⟨e, e'⟩
    · exact Or.inr ⟨_, _, _, e⟩
  have y₂ : YCUP r₂s sd₂ := by
    rcases sS₂ with ⟨e, -, e', -⟩ | ⟨fs, e⟩
    · exact Or.inl ⟨e, e'⟩
    · exact Or.inr ⟨_, _, _, e⟩
  obtain ⟨R₂, rR₂, sR⟩ := MH (sd := sd₀) (sd₂ := sd₂) (Yd := Yd₀) (Yd₂ := Ydl₂) hF hres rr₂s hdy rr₂d y₁ y₂
    ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩ hR
  have run₂ := gupd_runUO hD kD mo rr₂s sS₂ rr₂d sY₂ shT₂ rT₂ rR₂
  simp only [↓reduceIte] at run₂
  have vals : ∀ {x : GW}, (∃ w, MOfUK Nd Ty (.map (rmDyn X)) w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x) →
      ∃ w, MOfUK Nd Ty (.map (rmDyn X)) w ∧ ∃ κ, GKey rk₂ [] neg₂ Ds₂ [] κ ∧ w κ = some x :=
    fun ⟨w, hw, κ, hκ, e⟩ => ⟨w, hw, κ, (hk₂ κ).mpr ((hkey κ).mp hκ), e⟩
  have valsD : ∀ {x : GW}, (∃ w, MOfUK Nd Ty Dy w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x) →
      ∃ w, MOfUK Nd Ty Dy w ∧ ∃ κ, GKey rk₂ [] neg₂ Ds₂ [] κ ∧ w κ = some x :=
    fun ⟨w, hw, κ, hκ, e⟩ => ⟨w, hw, κ, (hk₂ κ).mpr ((hkey κ).mp hκ), e⟩
  have lT : TSub Nd Ty (lower T) (lower T₂) := fun x hx =>
    (loT₂ x).mpr ((vS₂ x).mpr (vals ((vS x).mp ((loT x).mp hx))))
  have uT : TSub Nd Ty (upper T) (upper T₂) := fun x hx => by
    rcases (upT x).mp hx with h | h
    · exact (upT₂ x).mpr (Or.inl ((vS₂ x).mpr (vals ((vS x).mp h))))
    · exact (upT₂ x).mpr (Or.inr ((sTd₂ x).mpr (valsD ((sTd x).mp h))))
  refine ⟨T₂, R₂, Term.list (se₂ ++ el₂), run₂, ?_, sR⟩
  rw [gg_subT sp gT gT₂ (m := k + 2) (by omega), bp_true.mpr ⟨lT, uT⟩]; rfl

omit pk mono inF ops lift cg unf in
/-- The upper-key law of an update on a static map type at one call depth. -/
theorem g_upd_static_coreUP {X : List (Term × Term)} (sX : mapLookup X (.atom "dynamic") = none)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {rk₂ Ds₂ : List String} {neg₂ : Term} (ok₂ : SplitOk (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom))
    (nr₂ : ∀ N', neg₂ = .map N' → rk₂ = []) (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hkey : ∀ κ, GKey rk Os ng Ds Do κ ↔ SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    {op : Term} {md : String} {J : Nat} {k : Nat} (hk : K ≤ k)
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D (k + 2)) (.map X) = .ok (.atom "true"))
    (kD : Elixir.Module.Types.Descr.«descr_key?/2» (.map X) (.atom "map") = .ok (.atom "true"))
    (PS : PartOldUP Nd Ty (F J) (k + 2) (.map X) (gsT rk Os ng Ds Do)
      (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) op rk Os ng Ds Do rk₂ Ds₂ neg₂ md Bool.true)
    (MH : ∀ {T Y er f T₂ Y₂ er₂ f₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) (.map X) (gsT rk Os ng Ds Do) op
        (.atom "true") (.atom "true") = .ok (.tuple #[T, Y, er, f]) →
      Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) (.map X)
        (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) op (.atom "true") (.atom "true") =
        .ok (.tuple #[T₂, Y₂, er₂, f₂]) →
      Elixir.Module.Types.Descr.«subtype?/2» (D (k + 2)) Y Y₂ = .ok (.atom "true"))
    {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (k + 2)) (.map X) (gsT rk Os ng Ds Do) op
      (.atom "true") = .ok (.tuple #[T, R, er])) :
    ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (k + 2)) (.map X)
        (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) op (.atom "true") = .ok (.tuple #[T₂, R₂, er₂]) ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D (k + 2)) T T₂ = .ok (.atom "true") ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D (k + 2)) R R₂ = .ok (.atom "true") := by
  obtain ⟨f₀, h₁⟩ := static_upd_inv sX (m := k + 1) run
  obtain ⟨o₁, r₂, rr₂, o₂⟩ := PS _ h₁
  rcases old_viewUO sp (fN J) o₁ with ⟨e, -⟩ | ⟨T', Y', el, f, e, hT, sT, fF, -, fM⟩
  · cases e
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  have runE := supd_runUO sX mo kD h₁
  rw [run] at runE
  have ft : f = Bool.true := by cases f <;> simp_all
  subst ft
  have fnd := fF rfl
  obtain ⟨rk', Ds', -, gs₂, hk₂, -, erk, eDs⟩ := splitT_strs ok₂ (fun N' e => by rw [nr₂ N' e]; rfl) na₂
    (fun κ => Iff.rfl)
  obtain rfl : rk₂ = rk' := map_atom_injUO erk
  obtain rfl : Ds₂ = Ds' := map_atom_injUO eDs
  have fnd₂ := foundG_key gs gs₂ (fun κ h => (hk₂ κ).mpr ((hkey κ).mp h)) rfl nr₂ fnd
  have ex := fM rfl
  rcases old_viewUO sp (fN J) o₂ with ⟨rfl, nm⟩ | ⟨T₂, Y₂, el₂, f₂, rfl, hT₂, sT₂, -, fF₂, -⟩
  · obtain ⟨u, hu⟩ := ex; exact absurd hu (nm u)
  obtain rfl := fF₂ ex fnd₂
  have run₂ := supd_runUO sX mo kD (s := splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) rr₂
  refine ⟨T₂, Y₂, Term.list el₂, by rw [run₂]; rfl, ?_, MH h₁ rr₂⟩
  rw [sub2_eq, g_sub3T sp (sub hT) (sub hT₂) (by omega), bp_true.mpr (show TSub Nd Ty T T₂ from fun x hx => by
    obtain ⟨w, hw, κ, hκ, e⟩ := (sT x).mp hx
    exact (sT₂ x).mpr ⟨w, hw, κ, (hk₂ κ).mpr ((hkey κ).mp hκ), e⟩)]
  rfl

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The upper-key law of `:keep` and `:reject` of a static value on a map type of a group at one call depth
(`g_kr_grad_coreUP`, `g_kr_static_coreUP`): on each part, the update at the key's split has the old values at its keys
and maps among those of static splits selecting keys of the upper bound's split, and the update at the upper bound's
split runs with exactly those maps (`g_part_krUP`); the generic cores of `RecGroupKrUPB` assemble them. -/

/-- The maps of the update of a part at the upper bound's split: none when the part has no maps, else exactly a set. -/
def MapsExUP {V : Type} (E Ty : Term → Prop) (den : Term → V → Prop) (Ex : Prop) (Y : Term) (S : MW V → Prop) :
    Prop :=
  (Y = .map [] ∧ ¬Ex) ∨ (Ex ∧ MapsYL E Ty den Y S)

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

/-- Keeping or rejecting a static value at the split of a gradual key type and at the split of its upper bound, on a
part of a map type: the old values and flags of both, the maps of the first among those the second gives exactly. -/
theorem g_part_krUP {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {rk₂ Ds₂ : List String} {neg₂ : Term} (ok₂ : SplitOk (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom))
    (nr₂ : ∀ N', neg₂ = .map N' → rk₂ = []) (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    {A Df : List String} {nf : Term} (hsf : SFormUK A nf Df)
    (hKP : ∀ κ, SplitKey (A.map Term.atom) nf (Df.map Term.atom) κ →
      SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    {v : Term} (hv : TDA Nd L N n v) (vne : ∃ x, TDen Nd Ty v x)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) (keep : Bool)
    (HR : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf (gsT rk Os ng Ds Do)
        (keepOp v keep) (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) nf (Df.map Term.atom)) (keepOp v keep) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂)
    {J : Nat} (hJ : J < M) (hB : PartBoundUO Z rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂ J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Bool) {r₁ : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z (gsT rk Os ng Ds Do) (keepOp v keep)
      (.atom "true") (boolAtom st) = .ok r₁) :
    OldDelUO Nd Ty (F J) Z rk Os ng Ds Do (modeS keep) st r₁ ∧
      (∀ T Y er f, r₁ = .tuple #[T, Y, er, f] →
        MapsYLS (F J) Ty (TDen Nd Ty) Y (KRSemUK (TDen Nd Ty) (MOfUK Nd Ty Z)
          (SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) v keep)) ∧
      ∃ r₂, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z (splitT (rk₂.map Term.atom) neg₂
          (Ds₂.map Term.atom)) (keepOp v keep) (.atom "true") (boolAtom st) = .ok r₂ ∧
        OldDelUO Nd Ty (F J) Z rk₂ [] neg₂ Ds₂ [] (modeS keep) st r₂ ∧
        (∀ T Y er f, r₂ = .tuple #[T, Y, er, f] →
          MapsExUP (F J) Ty (TDen Nd Ty) (∃ u, MOfUK Nd Ty Z u) Y (KRSemUK (TDen Nd Ty) (MOfUK Nd Ty Z)
            (SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) v keep)) := by
  have opsJ : ∀ S i, i < J → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S :=
    fun S i hi => ops S i (by omega)
  have hkL : ∀ M', (∀ S i, i < M' → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S) → ∀ k,
      k + 10 = m → HkLUG Nd L N n Ty F M' k (.tuple #[v, .atom "false"]) (modeS keep) := fun M' ops' k hk => by
    have := g_hkL_valUG pl sp sp' up tr mapC mono inF sub ops' lift obT hv vne keep k (by omega)
    cases keep <;> exact this
  obtain ⟨rk', Ds', e₂, gs₂, -, -, erk, eDs⟩ := splitT_strs ok₂ (fun N' e => by rw [nr₂ N' e]; rfl) na₂
    (fun κ => Iff.rfl)
  obtain rfl : rk' = rk₂ := (map_atom_injUO erk).symm
  obtain rfl : Ds' = Ds₂ := (map_atom_injUO eDs).symm
  refine ⟨g_type_old_updUP pl sp sp' up tr mapC mono inF sub opsJ lift obT fT fN hZ shZ gs (.tuple #[v, .atom "false"])
      (mode_modeS keep) st (fun b R hb hR => (hB b R hb).2.2.1 hR) hm (hkL J opsJ) (by cases keep <;> exact h₁),
    fun T Y er f e => ?_, ?_⟩
  · subst e
    exact g_type_krUK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hZ shZ hsf hKP hv vne sv keep hJ
      (fun b R hb hR => (hB b R hb).1 hR) HR hm (boolAtom st) h₁
  · obtain ⟨r₂, rr, hr⟩ := g_type_kr_exactUP pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hZ shZ ok₂ nr₂ na₂
      hv vne sv keep hJ (fun b R hb hR => (hB b R hb).2.1 hR) hm st
    refine ⟨r₂, rr, g_type_old_updUP pl sp sp' up tr mapC mono inF sub opsJ lift obT fT fN hZ shZ gs₂
      (.tuple #[v, .atom "false"]) (mode_modeS keep) st (fun b R hb hR => (hB b R hb).2.2.2 hR) hm (hkL J opsJ)
      (by rw [← e₂]; cases keep <;> exact rr), fun T Y er f e => ?_⟩
    rcases hr with ⟨rfl | rfl, nm⟩ | ⟨T', Y', er', f', e', ex, hY⟩
    · cases e
    · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e
      obtain ⟨-, rfl, -⟩ := e
      exact Or.inl ⟨rfl, fun ⟨u, hu⟩ => nm u hu⟩
    · rw [e] at e'
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e'
      obtain ⟨-, rfl, -⟩ := e'
      exact Or.inr ⟨ex, hY⟩

end

section
variable {Nd : List Term} {Ty : Term → Prop} {F : Nat → Term → Prop}

/-- The maps of a part at the key's split, from its result, as a map type with a single map field of a level, every
map of which is a map of the static splits selecting keys of the upper bound's split over maps of the part. -/
theorem kr_view₁UP {Z : Term} {rk Os : List String} {ng : Term} {Ds Do : List String} {md : String} {st : Bool}
    {J : Nat} {KP : MKey → Prop} {v : Term} {keep : Bool} {r sd : Term}
    (o : OldDelUO Nd Ty (F J) Z rk Os ng Ds Do md st r)
    (ys : ∀ T Y er f, r = .tuple #[T, Y, er, f] →
      MapsYLS (F J) Ty (TDen Nd Ty) Y (KRSemUK (TDen Nd Ty) (MOfUK Nd Ty Z) KP v keep))
    (y : YCUP r sd) :
    ∃ Yl S, sd = .map Yl ∧ MapsDL (F J) Ty (TDen Nd Ty) Yl S ∧
      ∀ w, S w → (∃ u, MOfUK Nd Ty Z u) ∧ KRSemUK (TDen Nd Ty) (MOfUK Nd Ty Z) KP v keep w := by
  rcases y with ⟨-, rfl⟩ | ⟨a, e, f, rfl⟩
  · exact ⟨[], fun _ => False, rfl, mapsDL_nil fun _ h => h, fun _ h => h.elim⟩
  obtain ⟨Yl, S, eY, mY, sY⟩ := mapsDL_of_ylsUK (ys _ _ _ _ rfl)
  refine ⟨Yl, S, eY, mY, fun w hw => ⟨?_, sY w hw⟩⟩
  rcases o with ⟨e', -⟩ | ⟨T, Y, el, f', e', ex, -⟩
  · rcases e' with e' | e'
    · cases e'
    · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e'
      obtain ⟨-, rfl, -⟩ := e'
      cases eY
      obtain ⟨c, hc, -⟩ := (mY.2.2 w).mpr hw
      simp [mapLookup] at hc
  · exact ex

/-- The maps of a part at the upper bound's split, from its result: when the part has maps, all those of the static
splits. -/
theorem kr_view₂UP {Z : Term} {rk₂ Ds₂ : List String} {neg₂ : Term} {md : String} {st : Bool}
    {J : Nat} {KP : MKey → Prop} {v : Term} {keep : Bool} {r sd : Term}
    (o : OldDelUO Nd Ty (F J) Z rk₂ [] neg₂ Ds₂ [] md st r)
    (ys : ∀ T Y er f, r = .tuple #[T, Y, er, f] →
      MapsExUP (F J) Ty (TDen Nd Ty) (∃ u, MOfUK Nd Ty Z u) Y (KRSemUK (TDen Nd Ty) (MOfUK Nd Ty Z) KP v keep))
    (y : YCUP r sd) :
    ∃ Yl S, sd = .map Yl ∧ MapsDL (F J) Ty (TDen Nd Ty) Yl S ∧
      ((∃ u, MOfUK Nd Ty Z u) → ∀ w, KRSemUK (TDen Nd Ty) (MOfUK Nd Ty Z) KP v keep w → S w) := by
  rcases y with ⟨rfl, rfl⟩ | ⟨a, e, f, rfl⟩
  · rcases o with ⟨-, nm⟩ | ⟨T, Y, el, f', e', -⟩
    · exact ⟨[], fun _ => False, rfl, mapsDL_nil fun _ h => h, fun ⟨u, hu⟩ => absurd hu (nm u)⟩
    · cases e'
  rcases ys _ _ _ _ rfl with ⟨rfl, nex⟩ | ⟨ex, hY⟩
  · exact ⟨[], fun _ => False, rfl, mapsDL_nil fun _ h => h, fun h => absurd h nex⟩
  · obtain ⟨Yl, rfl, mY⟩ := mapsDL_of_ylUO hY
    exact ⟨Yl, _, rfl, mY, fun _ w h => h⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The upper-key law of `:keep` and `:reject` of a static value on a gradual or static map type of a group at one call
depth (`g_kr_grad_coreUP`, `g_kr_static_coreUP`): the parts' updates (`g_part_krUP`) into the generic cores. -/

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
  (cg : ∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A))
  (unf : ∀ {a} {A : List (Term × Term)}, TDA Nd L N (n + 1) a → (∀ m, 3 ≤ m → Unf (D m) a A) →
    TDA Nd L N (n + 1) (.map A))
include pl sp sp' up tr mapC mono inF sub ops lift obT fT fN cg unf

/-- `:keep` and `:reject` at the upper bound of a gradual key type, on a gradual map type of a group at one call
depth. -/
theorem g_kr_grad_coreUP {X : List (Term × Term)} {Dy : Term} (hD : mapLookup X (.atom "dynamic") = some Dy)
    (tS : TDA Nd L N (n + 1) (.map (rmDyn X))) (tD : TDA Nd L N (n + 1) Dy)
    (shD : Dy = .atom "term" ∨ ∃ B, Dy = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {rk₂ Ds₂ : List String} {neg₂ : Term} (ok₂ : SplitOk (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom))
    (nr₂ : ∀ N', neg₂ = .map N' → rk₂ = []) (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hkey : ∀ κ, GKey rk Os ng Ds Do κ ↔ SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    {A Df : List String} {nf : Term} (hsf : SFormUK A nf Df)
    (hKP : ∀ κ, SplitKey (A.map Term.atom) nf (Df.map Term.atom) κ →
      SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    {v : Term} (hv : TDA Nd L N n v) (vne : ∃ x, TDen Nd Ty v x)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) (keep : Bool)
    (HR : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf (gsT rk Os ng Ds Do)
        (keepOp v keep) (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) nf (Df.map Term.atom)) (keepOp v keep) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂)
    {J : Nat} (hJ : J < M) (hBS : PartBoundUO (.map (rmDyn X)) rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂ J)
    (hBD : PartBoundUO Dy rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂ J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) (gsT rk Os ng Ds Do)
      (keepOp v keep) (.atom "true") = .ok (.tuple #[T, R, er])) :
    ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
        (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) (keepOp v keep) (.atom "true") =
        .ok (.tuple #[T₂, R₂, er₂]) ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) T T₂ = .ok (.atom "true") ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have shS : Term.map (rmDyn X) = .atom "term" ∨ ∃ B, Term.map (rmDyn X) = .map B ∧
      mapLookup B (.atom "dynamic") = none := Or.inr ⟨_, rfl, rmDyn_staticGO X⟩
  obtain ⟨bS, mo⟩ := map_onlyGP pl tS (m := k + 2) (by omega)
  obtain ⟨bk, kD, hbk⟩ := descr_keyGP shD
  have good : bS = Bool.true ∧ bk = Bool.true := by
    by_cases bad : bS = Bool.false ∨ bk = Bool.false
    · rw [gupd_badUO hD mo kD bad] at run; cases run
    · cases bS <;> cases bk <;> simp_all
  obtain ⟨rfl, rfl⟩ := good
  have opsW : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) (Kl + Kb) S :=
    fun S i hi => (ops S i hi).restrict id id id (by omega)
  have obW : OptBase Ty GW (gdw Ty Nd nodeExp) (Kl + Kb) := obT.mono (by omega)
  have part := fun {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
      (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
      (hB : PartBoundUO Z rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂ J) (st : Bool) {r₁ : Term}
      (h₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) Z (gsT rk Os ng Ds Do)
        (keepOp v keep) (.atom "true") (boolAtom st) = .ok r₁) =>
    g_part_krUP pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hZ shZ gs ok₂ nr₂ na₂ hsf hKP hv vne sv keep HR
      hJ hB hm st h₁
  have exact₂ := fun {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
      (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
      (hB : PartBoundUO Z rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂ J) (st : Bool) =>
    g_type_kr_exactUP pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hZ shZ ok₂ nr₂ na₂ hv vne sv keep hJ
      (fun b R hb hR => (hB b R hb).2.1 hR) hm st
  refine g_upd_grad_coreUP pl.pk sp mono inF sub ops lift fT fN cg unf hD gs ok₂ nr₂ na₂ hkey (md := modeS keep) hJ
    (k := k) (by omega) mo kD (fun r₁ h => ?_) (fun r₁ h => ?_) ?_ (hbk.mp rfl) ?_ run
  · obtain ⟨o, -, r₂, rr, o₂, -⟩ := part tS shS hBS Bool.true h
    exact ⟨o, r₂, rr, o₂⟩
  · obtain ⟨o, -, r₂, rr, o₂, -⟩ := part tD shD hBD Bool.false h
    exact ⟨o, r₂, rr, o₂⟩
  · intro s r T Y er f h e hs
    rcases hs with rfl | rfl
    · obtain ⟨-, ys, -⟩ := part tD shD hBD Bool.false h
      obtain ⟨Yl, S', rfl, mY, -⟩ := mapsDL_of_ylsUK (ys T Y er f e)
      exact ⟨Yl, rfl, mapsDL_static mY⟩
    · obtain ⟨r', rr, hr⟩ := exact₂ tD shD hBD Bool.false
      obtain rfl : r' = r := Except.ok.inj (rr.symm.trans h)
      rcases hr with ⟨rfl | rfl, -⟩ | ⟨T', Y', er', f', e', -, hY⟩
      · cases e
      · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e
        obtain ⟨-, rfl, -⟩ := e
        exact ⟨[], rfl, rfl⟩
      · rw [e] at e'
        simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e'
        obtain ⟨-, rfl, -⟩ := e'
        obtain ⟨Yl, rfl, mY⟩ := mapsDL_of_ylUO hY
        exact ⟨Yl, rfl, mapsDL_static mY⟩
  · intro rS₁ rS₂ rd₁ rd₂ sd sd₂ R Yd Yd₂ _ hS₁ hS₂ hd₁ hd₂ y₁ y₂ y₃ y₄ hR
    obtain ⟨oS, yS, rS₂', rrS, oS₂, yS₂⟩ := part tS shS hBS Bool.true hS₁
    obtain rfl : rS₂' = rS₂ := Except.ok.inj (rrS.symm.trans hS₂)
    obtain ⟨oD, yD, rd₂', rrD, oD₂, yD₂⟩ := part tD shD hBD Bool.false hd₁
    obtain rfl : rd₂' = rd₂ := Except.ok.inj (rrD.symm.trans hd₂)
    obtain ⟨Yl, S₁, rfl, mS, iS⟩ := kr_view₁UP oS yS y₁
    obtain ⟨Yl₂, S₁₂, rfl, mS₂, iS₂⟩ := kr_view₂UP oS₂ yS₂ y₂
    obtain ⟨Ydl, S₂, eD, mD, iD⟩ := kr_view₁UP oD yD (Or.inr y₃)
    obtain ⟨Ydl₂, S₂₂, eD₂, mD₂, iD₂⟩ := kr_view₂UP oD₂ yD₂ (Or.inr y₄)
    simp only [Term.map.injEq] at eD eD₂
    subst eD eD₂
    obtain ⟨R', rR', gR, loR, upR⟩ := g_map_unionUO sp sp' up tr mapC mono sub fT fN opsW obW hJ mS mD
      (m := k + 2) (by omega)
    rw [hR] at rR'; cases rR'
    obtain ⟨R₂, rR₂, gR₂, loR₂, upR₂⟩ := g_map_unionUO sp sp' up tr mapC mono sub fT fN opsW obW hJ mS₂ mD₂
      (m := k + 2) (by omega)
    have s₁ : ∀ w, S₁ w → S₁₂ w := fun w h => let ⟨ex, d⟩ := iS w h; iS₂ ex w d
    have s₂ : ∀ w, S₂ w → S₂₂ w := fun w h => let ⟨ex, d⟩ := iD w h; iD₂ ex w d
    have lR : TSub Nd Tp (lower R) (lower R₂) := fun w hw => (loR₂ w).mpr (msem_monoUO s₁ ((loR w).mp hw))
    have uR : TSub Nd Tp (upper R) (upper R₂) := fun w hw =>
      (upR₂ w).mpr (msem_monoUO (fun u h => h.imp (s₁ u) (s₂ u)) ((upR w).mp hw))
    exact ⟨R₂, rR₂, by rw [gg_subT sp' gR gR₂ (m := k + 2) (by omega), bp_true.mpr ⟨lR, uR⟩]; rfl⟩

omit cg unf in
/-- `:keep` and `:reject` at the upper bound of a gradual key type, on a static map type of a group at one call
depth. -/
theorem g_kr_static_coreUP {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sX : mapLookup X (.atom "dynamic") = none)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {rk₂ Ds₂ : List String} {neg₂ : Term} (ok₂ : SplitOk (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom))
    (nr₂ : ∀ N', neg₂ = .map N' → rk₂ = []) (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hkey : ∀ κ, GKey rk Os ng Ds Do κ ↔ SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    {A Df : List String} {nf : Term} (hsf : SFormUK A nf Df)
    (hKP : ∀ κ, SplitKey (A.map Term.atom) nf (Df.map Term.atom) κ →
      SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    {v : Term} (hv : TDA Nd L N n v) (vne : ∃ x, TDen Nd Ty v x)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) (keep : Bool)
    (HR : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf (gsT rk Os ng Ds Do)
        (keepOp v keep) (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) nf (Df.map Term.atom)) (keepOp v keep) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂)
    {J : Nat} (hJ : J < M) (hB : PartBoundUO (.map X) rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂ J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) (gsT rk Os ng Ds Do)
      (keepOp v keep) (.atom "true") = .ok (.tuple #[T, R, er])) :
    ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
        (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) (keepOp v keep) (.atom "true") =
        .ok (.tuple #[T₂, R₂, er₂]) ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) T T₂ = .ok (.atom "true") ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have shX : Term.map X = .atom "term" ∨ ∃ B, Term.map X = .map B ∧ mapLookup B (.atom "dynamic") = none :=
    Or.inr ⟨X, rfl, sX⟩
  obtain ⟨bS, mo⟩ := map_onlyGP pl hX (m := k + 2) (by omega)
  obtain ⟨bk, kD, -⟩ := descr_keyGP shX
  have good : bS = Bool.true ∧ bk = Bool.true := by
    by_cases bad : bS = Bool.false ∨ bk = Bool.false
    · rw [supd_badUO sX mo kD bad] at run; cases run
    · cases bS <;> cases bk <;> simp_all
  obtain ⟨rfl, rfl⟩ := good
  have part := fun {r₁ : Term}
      (h₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) (.map X) (gsT rk Os ng Ds Do)
        (keepOp v keep) (.atom "true") (boolAtom Bool.true) = .ok r₁) =>
    g_part_krUP pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hX shX gs ok₂ nr₂ na₂ hsf hKP hv vne sv keep HR
      hJ hB hm Bool.true h₁
  refine g_upd_static_coreUP sp sub fT fN sX gs ok₂ nr₂ na₂ hkey (md := modeS keep) (J := J) (k := k) (by omega) mo kD
    (fun r₁ h => ?_) ?_ run
  · obtain ⟨o, -, r₂, rr, o₂, -⟩ := part h
    exact ⟨o, r₂, rr, o₂⟩
  · intro T Y er f T₂ Y₂ er₂ f₂ h h₂
    obtain ⟨o, ys, r₂, rr, o₂, ys₂⟩ := part h
    obtain rfl : r₂ = _ := Except.ok.inj (rr.symm.trans h₂)
    obtain ⟨Yl, S, rfl, mS, iS⟩ := kr_view₁UP o ys (Or.inr ⟨_, _, _, rfl⟩)
    obtain ⟨Yl₂, S₂, rfl, mS₂, iS₂⟩ := kr_view₂UP o₂ ys₂ (Or.inr ⟨_, _, _, rfl⟩)
    have tU : Tp (.map Yl) := mapC ⟨Yl, rfl, descrC_mapsDLUK mS sub⟩
    have tU₂ : Tp (.map Yl₂) := mapC ⟨Yl₂, rfl, descrC_mapsDLUK mS₂ sub⟩
    rw [sub2_eq, g_sub3T sp' tU tU₂ (by omega), bp_true.mpr (show TSub Nd Tp (.map Yl) (.map Yl₂) from fun w hw => by
      refine (mapsDL_iffUO sp sp' up tr (fun h => sub h) mS₂ w).mpr ?_
      exact msem_monoUO (fun u h => let ⟨ex, d⟩ := iS u h; iS₂ ex u d)
        ((mapsDL_iffUO sp sp' up tr (fun h => sub h) mS w).mp hw))]
    rfl

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `:keep` and `:reject` of a static value at the split of a gradual key type and at the split of its upper bound, on a
static or gradual map type whose parts are static types of a recursive group, from a bound on (`g_kr_mapUP`). -/

/-- The parts of a map type of the laws: a static map type, or a gradual one whose static part is empty or a static
type of the group and whose dynamic part is a static type of the group. -/
def MPartsUP (node : Term) (d : Nat) (X : List (Term × Term)) : Prop :=
  (mapLookup X (.atom "dynamic") = none ∧ Canonical (.map X) ∧
    «arrows_static?/2» (.map X) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")) ∨
  ∃ Dy, mapLookup X (.atom "dynamic") = some Dy ∧ Canonical (.map (rmDyn X)) ∧
    (rmDyn X = [] ∨
      «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")) ∧
    Canonical Dy ∧ «arrows_static?/2» Dy (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")

/-- `:keep` and `:reject` of a static value of the laws at the split of a gradual key type and at the split of its
upper bound, on a map type of the laws, from a bound on. -/
theorem g_kr_mapUP {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (d : Nat)
    {X : List (Term × Term)} (hP : MPartsUP node d X) {v : Term} (cv : Canonical v)
    (hv : «arrows_static?/2» v (.tuple #[.integer d, node]) = .ok (.atom "true"))
    {s : Term} {rk₂ Ds₂ : List String} {neg₂ : Term}
    (hs : GForm s (SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)))
    (ok₂ : SplitOk (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) (nr₂ : ∀ N', neg₂ = .map N' → rk₂ = [])
    (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s) (keep : Bool) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) v = .ok (.atom "false") → ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (keepOp v keep) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
          (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) (keepOp v keep) (.atom "true") =
          .ok (.tuple #[T₂, R₂, er₂]) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) T T₂ = .ok (.atom "true") ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨A, Df, nf, hsf, hKP, HR⟩ := forms_ofUK hs (modeS keep) (mode_modeS keep)
  obtain ⟨rk, Os, ng, Ds, Do, rfl, gs, hkey⟩ := gform_strs hs
  have HR' : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf (gsT rk Os ng Ds Do)
        (keepOp v keep) (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) nf (Df.map Term.atom)) (keepOp v keep) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂ := fun m bdd dnf st₁ st₂ r₁ r₂ h₁ h₂ =>
    HR m bdd dnf _ st₁ st₂ (by rw [keepOp_cOp] at h₁; exact h₁) (by rw [keepOp_cOp] at h₂; exact h₂)
  rcases hP with ⟨sX, cX, hXs⟩ | ⟨Dy, hD, cS, hS, cDy, hDy⟩
  · obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_put_setupUO cn rn [.map X, v]
    obtain ⟨tX, -⟩ := arrows_static_tda cn mt (d + 1) hXs cX (hx _ (by simp))
    obtain ⟨tV, sV⟩ := arrows_static_tda cn mt d hv cv (hx _ (by simp))
    obtain ⟨K₀, pl⟩ := pkL (d + 1)
    obtain ⟨J, hB⟩ := part_boundUO (.map X) rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂
    obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift, obT⟩ :=
      lev (d + 1 + 1) (J + 1)
    refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10, fun m hm hne T R er run => ?_⟩
    have tyV : Ty v := sub (inF (tda_mono (Nat.le_succ _) tV))
    have vne : ∃ x, TDen Nd Ty v x := by
      rw [g_empty1T sp tyV (m := m) (by omega)] at hne
      by_cases h : ∀ w, ¬TDen Nd Ty v w
      · rw [bp_true.mpr h] at hne; simp [boolAtom] at hne
      · exact Classical.byContradiction fun e => h fun w hw => e ⟨w, hw⟩
    exact g_kr_static_coreUP pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tX sX gs ok₂ nr₂ na₂ hkey hsf hKP
      tV vne sV keep HR' (J := J) (by omega) hB hm run
  · obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_put_setupUO cn rn [.map (rmDyn X), Dy, v]
    have tS : TDA Nd L N (d + 1 + 1) (.map (rmDyn X)) := by
      rcases hS with e | hS
      · rw [e]; exact tda_map descrC_nil hashD_none
      · exact (arrows_static_tda cn mt (d + 1) hS cS (hx _ (by simp))).1
    obtain ⟨tD, shD⟩ := arrows_static_tda cn mt (d + 1) hDy cDy (hx _ (by simp))
    obtain ⟨tV, sV⟩ := arrows_static_tda cn mt d hv cv (hx _ (by simp))
    obtain ⟨K₀, pl⟩ := pkL (d + 1)
    obtain ⟨J₁, hB₁⟩ := part_boundUO (.map (rmDyn X)) rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂
    obtain ⟨J₂, hB₂⟩ := part_boundUO Dy rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂
    obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, cg, ops, lift, obT⟩ :=
      lev (d + 1 + 1) (J₁ + J₂ + 1)
    refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10, fun m hm hne T R er run => ?_⟩
    have tyV : Ty v := sub (inF (tda_mono (Nat.le_succ _) tV))
    have vne : ∃ x, TDen Nd Ty v x := by
      rw [g_empty1T sp tyV (m := m) (by omega)] at hne
      by_cases h : ∀ w, ¬TDen Nd Ty v w
      · rw [bp_true.mpr h] at hne; simp [boolAtom] at hne
      · exact Classical.byContradiction fun e => h fun w hw => e ⟨w, hw⟩
    exact g_kr_grad_coreUP pl sp sp' up tr mapC mono inF sub ops lift obT fT fN cg (fun h u => unf h u) hD tS tD shD
      gs ok₂ nr₂ na₂ hkey hsf hKP tV vne sV keep HR' (J := J₁ + J₂) (by omega)
      (part_bound_monoUO (by omega) hB₁) (part_bound_monoUO (by omega) hB₂) hm run

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Forcing a static value and asking for the old values at the split of the upper bound of a gradual key type, on the
parts of a map type of a group (`g_part_forceUP`): the run exists for either static flag (from the put, which runs,
by `upd_old_staticUG` and `static_st_exUP`), and the old values and flags of both splits. -/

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

/-- Forcing a static value at a static split and asking for the old values runs when the put runs, on a map whose map
field is a field of the group. -/
theorem g_static_force_exUP {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b)
    (fb : MField (TDA Nd L N n) b) {v : Term} (hv : TDA Nd L N n v) {rk Ds : List String} {neg : Term}
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N', neg = .map N' → rk = [])
    (hMo : ∀ R, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 + Ds.length + rk.length + R.length ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) {res₀ : Term}
    (run₀ : Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map X)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (forceOp v) (.atom "false") (.atom "true") = .ok res₀)
    (hres : (res₀ = .atom "badmap" ∧ ∀ w, denMF Ty (TDen Nd Ty) b w = Bool.false) ∨
      ∃ Y f, res₀ = .tuple #[.map [], Y, .nil, f] ∧ ∃ w, denMF Ty (TDen Nd Ty) b w = Bool.true) :
    ∃ r, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map X)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (forceOp v) (.atom "true") (.atom "true") = .ok r := by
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
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
  have hres' : (res₀ = .atom "badmap" ∧ ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.false) ∨
      ∃ Y f, res₀ = .tuple #[.map [], Y, .nil, f] ∧ ∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true := by
    rcases hres with ⟨e, h⟩ | ⟨Y, f, e, w, hw⟩
    · exact Or.inl ⟨e, fun w => by rw [cv fb w]; exact h w⟩
    · exact Or.inr ⟨Y, f, e, w, by rw [cv fb w]; exact hw⟩
  rcases upd_old_staticUG ob' mz obT' mono sub fT fN opsA inB cv esem jops jsem (n := k + 4) (by omega) hv ok nr
      hb fb hMo run₀ hres' with ⟨-, run'⟩ | ⟨Y, f, -, T, er, run', -⟩
  · exact ⟨_, run'⟩
  · exact ⟨_, run'⟩

/-- `g_static_force_exUP` on the top type or a static map type of the group, from the put of `g_dupd_partGK`, for
either static flag. -/
theorem g_type_force_exUP {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {v : Term} (hv : TDA Nd L N n v) {rk Ds : List String} {neg : Term}
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N', neg = .map N' → rk = [])
    (hMo : ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 + Ds.length + rk.length + R.length ≤ M)
    {P : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop} {res₀ : Term}
    (info : (res₀ = .tuple #[.map [], .map [], .nil, .atom "false"] ∧ ∀ b, ¬MFieldOfKG Z b) ∨
      ∃ b, MFieldOfKG Z b ∧ MField (TDA Nd L N n) b ∧ UpdGK Nd Ty b P v res₀)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m)
    (run₀ : Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (forceOp v) (.atom "false") (.atom "true") = .ok res₀)
    (st : Bool) :
    ∃ r, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (forceOp v) (.atom "true") (boolAtom st) = .ok r := by
  have fin : ∃ r, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (forceOp v) (.atom "true") (.atom "true") = .ok r := by
    rcases info with ⟨-, nb⟩ | ⟨b, mb, fb, hU⟩
    · rcases shZ with rfl | ⟨B, rfl, sB⟩
      · exact absurd (Or.inl ⟨rfl, rfl⟩) (nb _)
      · have hb : mapLookup B (.atom "map") = none := by
          cases h : mapLookup B (.atom "map") with
          | none => rfl
          | some b => exact absurd (Or.inr ⟨B, rfl, h⟩) (nb b)
        refine ⟨.tuple #[.map [], .map [], .nil, .atom "false"], ?_⟩
        rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def]
        simp [getMapKeys_single, hb]
    · have hres : (res₀ = .atom "badmap" ∧ ∀ w, denMF Ty (TDen Nd Ty) b w = Bool.false) ∨
          ∃ Y f, res₀ = .tuple #[.map [], Y, .nil, f] ∧ ∃ w, denMF Ty (TDen Nd Ty) b w = Bool.true := by
        rcases hU with h | ⟨Y, f, e, ne, -⟩
        · exact Or.inl h
        · exact Or.inr ⟨Y, f, e, ne⟩
      rcases mb with ⟨rfl, rfl⟩ | ⟨B, rfl, hb⟩
      · have hb : mapLookup [(Term.atom "map", Term.tuple #[.integer 61102469, .atom "open", .nil])] (.atom "map") =
            some (.tuple #[.integer 61102469, .atom "open", .nil]) := by simp [mapLookup]
        have gk : getMapKeys [Term.atom "map"] (.atom "term") = [] := by simp [getMapKeys]
        rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at run₀
        simp only [gk] at run₀
        obtain ⟨r, rr⟩ := g_static_force_exUP pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb fb hv ok nr
          (fun R hR => hMo _ R hb hR) hm run₀ hres
        refine ⟨r, ?_⟩
        rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def]
        simp only [gk]
        exact rr
      · exact g_static_force_exUP pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb fb hv ok nr
          (fun R hR => hMo _ R hb hR) hm run₀ hres
  obtain ⟨r, rr⟩ := fin
  cases st
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    obtain ⟨r₂, rr₂, -⟩ := static_st_exUP k Z _ _ _ _ _ _ (Or.inl rfl) rr
    exact ⟨r₂, rr₂⟩
  · exact ⟨r, rr⟩

/-- Forcing a static value at the split of a gradual key type and at the split of its upper bound, asking for the old
values, on a part of a map type: the old values and flags of the first, and the second runs with its old values and
flags. -/
theorem g_part_forceUP {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {rk₂ Ds₂ : List String} {neg₂ : Term} (ok₂ : SplitOk (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom))
    (nr₂ : ∀ N', neg₂ = .map N' → rk₂ = []) (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    {r₂ : Nat} {P₂ : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (g₂ : GDnf (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) neg₂ r₂ P₂)
    {v : Term} (hv : TDA Nd L N n v) (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    {J : Nat} (hJ : J < M)
    (hMb : ∀ b, MFieldOfKG Z b → dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) r₂ ≤ M)
    (hB₁ : ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) ng b = .ok (Term.list R)) →
      2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds.length + Do.length + rk.length + R.length +
        Os.length ≤ J)
    (hB₂ : ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg₂ b = .ok (Term.list R)) →
      2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds₂.length + ([] : List String).length + rk₂.length +
        R.length + ([] : List String).length ≤ J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 11 ≤ m) (st : Bool) {r₁ : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z (gsT rk Os ng Ds Do) (forceOp v)
      (.atom "true") (boolAtom st) = .ok r₁) :
    OldDelUO Nd Ty (F J) Z rk Os ng Ds Do "force" st r₁ ∧ ∃ r₂,
      Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z (splitT (rk₂.map Term.atom) neg₂
        (Ds₂.map Term.atom)) (forceOp v) (.atom "true") (boolAtom st) = .ok r₂ ∧
      OldDelUO Nd Ty (F J) Z rk₂ [] neg₂ Ds₂ [] "force" st r₂ := by
  have opsJ : ∀ S i, i < J → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S :=
    fun S i hi => ops S i (by omega)
  have hkL : ∀ k, k + 10 = m → HkLUG Nd L N n Ty F J k (.tuple #[v, .atom "false"]) "force" := fun k hk =>
    g_hkL_forcePB pl sp sp' up tr mapC mono inF sub opsJ lift obT hv k (by omega)
  obtain ⟨rk', Ds', e₂, gs₂, -, -, erk, eDs⟩ := splitT_strs ok₂ (fun N' e => by rw [nr₂ N' e]; rfl) na₂
    (fun κ => Iff.rfl)
  obtain rfl : rk' = rk₂ := (map_atom_injUO erk).symm
  obtain rfl : Ds' = Ds₂ := (map_atom_injUO eDs).symm
  obtain ⟨res₀, run₀, info⟩ := g_dupd_partGK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hZ shZ hv sv g₂ na₂
    hMb
  obtain ⟨r₂', rr⟩ := g_type_force_exUP pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hZ shZ hv ok₂ nr₂
    (fun b R hb hR => by have := hB₂ b R hb hR; simp at this; omega) info (by omega) (run₀ m hm Bool.true) st
  refine ⟨g_type_old_updUP pl sp sp' up tr mapC mono inF sub opsJ lift obT fT fN hZ shZ gs (.tuple #[v, .atom "false"])
      (Or.inl rfl) st hB₁ (by omega) hkL h₁, r₂', rr, ?_⟩
  exact g_type_old_updUP pl sp sp' up tr mapC mono inF sub opsJ lift obT fT fN hZ shZ gs₂ (.tuple #[v, .atom "false"])
    (Or.inl rfl) st hB₂ (by omega) hkL (by rw [← e₂]; exact rr)

end

end Elixir.STTDescrProofsTest.Nest
