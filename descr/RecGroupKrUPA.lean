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
