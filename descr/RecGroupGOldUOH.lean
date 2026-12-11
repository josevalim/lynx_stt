module

public import Erlang.program
public import RecGroupGOldUOA
public import RecGroupGUpdUKG
public import RecGroupGPrecPD
public import RecGroupUpdFound

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Deleting at a static split, on a static type of a group, from the levels (`g_static_del_exactUO`,
`g_type_del_exactUO`): the run exists, and the maps of the result are exactly those of the static splits the split
selects, with its map field at a level. -/

-- Old names still used by `RecGroupDelExPRD`; drop these once it uses the new ones.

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

/-- `map_update/5` deleting at a static split on a map whose map field is a field of the group, for either flag: the
run exists, and gives `:badmap` exactly when the field has no maps, or maps exactly those of the static splits the split
selects, at level `M'`. -/
theorem g_static_del_exactUO {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b)
    (fb : MField (TDA Nd L N n) b) {rk Ds : List String} {neg : Term}
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N', neg = .map N' → rk = [])
    (hNa : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s) {md : String} (hmd : Mode md)
    {M' : Nat} (hM' : M' < M)
    (hMk : ∀ R, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk.length Ds.length R.length ≤ M')
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Bool) :
    ∃ res, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map X) (splitT (rk.map Term.atom) neg
        (Ds.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") (boolAtom st) = .ok res ∧
      ((res = .atom "badmap" ∧ ∀ w, denMF Ty (TDen Nd Ty) b w = Bool.false) ∨
        ∃ T Y er f, res = .tuple #[T, Y, er, f] ∧ (∃ w, denMF Ty (TDen Nd Ty) b w = Bool.true) ∧
          MapsYL (F M') Ty (TDen Nd Ty) Y (DelSemUK (TDen Nd Ty) (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true)
            (SplitKey (rk.map Term.atom) neg (Ds.map Term.atom)) md)) := by
  obtain ⟨ob, -, -, -, -⟩ := fetch_base pl sp sp' up tr mapC inF sub (fun i hi => ops [] i hi) lift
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
      fun he v => lift_down lift he v) (tda_term n) cI cD).mono (by omega)
  have jsem : ElemDisjSem (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) GW (TDen Nd Ty) (· = []) :=
    ElemDisjSem.mono (ElemDisjSem.congrDen (ElemDisjSem.restrict pl.pk.ex.2.1 fun h => tda_mono (Nat.le_succ n) h)
      fun he v => lift_down lift he v) (by omega)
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
  obtain ⟨R₀, rR₀, -, -⟩ := neg_keys_split (den := TDen Nd Ty) ob fb ok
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
  -- A static split selected by the split updates with fewer maps.
  have back : ∀ {Mx : MW GW → Prop} {Dm : List String}, (∀ d, d ∈ Dm ↔ d ∈ Ds ∧ (md ≠ "reject" ∨ KindHeld Mx d)) →
      ∀ w, DelSemUK (TDen Nd Ty) Mx (SplitKey (rk.map Term.atom) neg (Ds.map Term.atom)) md w →
        UpdSemD (TDen Nd Ty) Mx rk neg Dm md w := by
    rintro Mx Dm mDm w ⟨rs, Dsx, Dmx, negx, okx, -, keysx, mDmx, hx⟩
    exact del_mono (fun x => gdw_none sp.gc x) (fun u h => h) hmd okx ok nr keysx mDmx mDm hx
  obtain ⟨res', rs', hres⟩ := upd_staticGBW ob' esem jops jsem
      (Q := fun Mx Y => MapsYL (F M') Ty (TDen Nd Ty) Y
        (DelSemUK (TDen Nd Ty) Mx (SplitKey (rk.map Term.atom) neg (Ds.map Term.atom)) md))
      (s := splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (op := cOp (.map []) Bool.true md)
      (f₁ := .atom "true") (f₂ := boolAtom st) hNa (n := k + 4) (by omega) hb fb (fun lines hl hne hc inB' hneg => by
        have sbd : ∀ w, denMF Ty (TDen Nd Ty) b w = Bool.true ↔ ∃ L ∈ lines, InMLine (TDen Nd Ty) L w :=
          fun w => by rw [← cv fb w]; exact inB' w
        have hDs : ∀ s ∈ Ds, s ∈ domainKinds := fun s ms => by
          obtain ⟨s', ms', e⟩ := ok.hds _ (List.mem_map_of_mem ms); cases e; exact ms'
        rcases ok.hneg with rfl | ⟨N', rfl⟩
        · have hna : "atom" ∉ Ds := fun mm => by
            obtain ⟨N', e⟩ := ok.hatom.mp (List.mem_map_of_mem mm); cases e
          obtain ⟨T, Y, er, f, run, Dm, mDm, hY⟩ := upd_dnf_nil_del ob' mz obT' mono sub fT fN opsA inB cv subcB
            (n := k + 4) (by omega) hmd st b lines hl hne rk Ds hDs hna (by
              refine Nat.le_trans (updLvlBW_le (fun Ln mL => (hl Ln mL).1) hc _ _ _) (Nat.le_trans ?_ (hMk R₀ rR₀))
              rw [kkR 0 (fun _ => rfl) (fun N' e => by cases e)]; unfold updBoundBW; omega)
          refine ⟨T, Y, er, f, run, hY.congr fun w => ⟨fun hw => ?_, back mDm w⟩⟩
          exact ⟨rk, Ds, Dm, .atom "nil", ok, fun N' e => (by cases e), fun κ h => h, mDm, hw⟩
        · obtain rfl := nr N' rfl
          obtain ⟨-, ks, hR, hks, lnKS⟩ := hneg N' rfl
          have hat : "atom" ∈ Ds := by
            obtain ⟨s, ms, e⟩ := List.mem_map.mp (ok.hatom.mpr ⟨N', rfl⟩); cases e; exact ms
          obtain ⟨T, Y, er, f, run, Dm, mDm, hY⟩ := upd_dnf_negreq_delBW ob' mz obT' mono sub fT fN opsA inB cv subcB
            (n := k + 4) (by omega) hmd st b fb lines hl hne sbd N' (hNa N' rfl) ks hR hks lnKS [] (by simp) Ds hDs
            hat (by
              refine Nat.le_trans (updLvlBW_le (fun Ln mL => (hl Ln mL).1) hc _ _ _) (Nat.le_trans ?_ (hMk R₀ rR₀))
              rw [kkR ks.length (fun e => by cases e) (fun N'' e R hR' => by
                cases e
                have := list_inj (Except.ok.inj (hR'.symm.trans hR))
                rw [this]; simp)]; unfold updBoundBW; omega)
          refine ⟨T, Y, er, f, run, hY.congr fun w => ⟨fun hw => ?_, fun hw => Or.inl (back mDm w hw)⟩⟩
          rcases hw with hw | ⟨a, ma, -⟩
          · exact ⟨[], Ds, Dm, .map N', ok, fun _ _ => rfl, fun κ h => h, mDm, hw⟩
          · simp at ma)
  rw [cvF] at hres
  refine ⟨res', rs', ?_⟩
  rcases hres with ⟨e, h⟩ | ⟨T', Y', er', f', e, ex, hQ⟩
  · refine Or.inl ⟨e, fun w => ?_⟩
    have := h w
    rwa [cv fb w] at this
  · exact Or.inr ⟨T', Y', er', f', e, by rw [← cvF] at ex ⊢; exact ex, hQ⟩

omit fT fN in
/-- `map_update_static/5` deleting at the split of a gradual key type, on a map whose map field is a field of the group,
for either flag: `:badmap`, or the old values at the keys, at level `M`, and the found flag `FoundG` of the maps of the
field. -/
theorem g_static_old_delUO {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b)
    (fb : MField (TDA Nd L N n) b) {rk Os : List String} {neg : Term} {Ds Do : List String}
    (gs : GSplit rk Os neg Ds Do) {md : String} (hmd : Mode md) (st : Bool)
    (hM : ∀ R : List Term, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b =
      .ok (Term.list R)) →
      2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds.length + Do.length + rk.length + R.length + Os.length ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) {res : Term}
    (run : Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map X) (gsT rk Os neg Ds Do)
      (cOp (.map []) Bool.true md) (.atom "true") (boolAtom st) = .ok res) :
    (res = .atom "badmap" ∧ ∀ w, denMF Ty (TDen Nd Ty) b w = Bool.false) ∨
      ∃ T Y el f, res = .tuple #[T, Y, Term.list el, boolAtom f] ∧
      (∃ w, denMF Ty (TDen Nd Ty) b w = Bool.true) ∧ F M T ∧
      (∀ x, TDen Nd Ty T x ↔ ∃ w, denMF Ty (TDen Nd Ty) b w = Bool.true ∧ ∃ κ, GKey rk Os neg Ds Do κ ∧
        w κ = some x) ∧
      (f = Bool.true ↔ FoundG (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) rk Os neg Ds Do md st) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
  obtain ⟨ob, -, -, -, resp⟩ := fetch_base pl sp sp' up tr mapC inF sub (fun i hi => ops [] i hi) lift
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
      fun he v => lift_down lift he v) (tda_term n) cI cD).mono (by omega)
  have jsem : ElemDisjSem (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) GW (TDen Nd Ty) (· = []) :=
    ElemDisjSem.mono (ElemDisjSem.congrDen (ElemDisjSem.restrict pl.pk.ex.2.1 fun h => tda_mono (Nat.le_succ n) h)
      fun he v => lift_down lift he v) (by omega)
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
  obtain ⟨R₀, rR₀, -, -⟩ := neg_keys_split (den := TDen Nd Ty) ob fb gs.ok
  have hM₀ := hM R₀ rR₀
  rcases gvf_staticUO ob' mz obT' mono inB sub ops' resp esem jops jsem (n := k + 4) (by omega) hmd gs st hb fb
      (.tuple #[.map [], boolAtom Bool.true]) (fun R hR => by have := hM R hR; omega)
      (fun lines hl hc bd a => by
        obtain ⟨ba, Fo, rb, hF, sF⟩ := hk_del ob' mz obT' mono inB subB sub ops' cv resp (n := k + 4 + 2) (by omega)
          hmd lines hl (by omega) bd a
        exact ⟨ba, Fo, rb, fv_lvl mono hc hF, sF⟩) res run with
    ⟨rfl, nm⟩ | ⟨T, Y, el, f, e, ⟨w₀, hw₀⟩, hT, sT, fT'⟩
  · exact Or.inl ⟨rfl, fun w => by rw [← cv fb]; exact nm w⟩
  · rw [cvF] at fT'
    exact Or.inr ⟨T, Y, el, f, e, ⟨w₀, by rw [← cv fb]; exact hw₀⟩, hT,
      fun x => (sT x).trans (by simp only [cv fb]), fT'⟩

/-- The results of deleting at a split of the shapes on the top type or a static map type: no maps and `:badmap` or
no map field, or the old values at the keys and the found flag `FoundG` of its maps. -/
def OldDelUO (Nd : List Term) (Ty : Term → Prop) (E : Term → Prop) (Z : Term) (rk Os : List String) (neg : Term)
    (Ds Do : List String) (md : String) (st : Bool) (res : Term) : Prop :=
  ((res = .atom "badmap" ∨ res = .tuple #[.map [], .map [], .nil, .atom "false"]) ∧ ∀ u, ¬MOfUK Nd Ty Z u) ∨
  ∃ T Y el f, res = .tuple #[T, Y, Term.list el, boolAtom f] ∧ (∃ u, MOfUK Nd Ty Z u) ∧ E T ∧
    (∀ x, TDen Nd Ty T x ↔ ∃ w, MOfUK Nd Ty Z w ∧ ∃ κ, GKey rk Os neg Ds Do κ ∧ w κ = some x) ∧
    (f = Bool.true ↔ FoundG (MOfUK Nd Ty Z) rk Os neg Ds Do md st)

omit fT fN in
/-- `g_static_old_delUO` on the top type or a static map type of the group. -/
theorem g_type_old_delUO {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {rk Os : List String} {neg : Term} {Ds Do : List String}
    (gs : GSplit rk Os neg Ds Do) {md : String} (hmd : Mode md) (st : Bool)
    (hM : ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds.length + Do.length + rk.length + R.length + Os.length ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) {res : Term}
    (run : Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z (gsT rk Os neg Ds Do)
      (cOp (.map []) Bool.true md) (.atom "true") (boolAtom st) = .ok res) :
    OldDelUO Nd Ty (F M) Z rk Os neg Ds Do md st res := by
  have fin : ∀ {b : Term}, MFieldOfKG Z b → (r : Term) → mapLookup (fieldsGU Z) (.atom "map") = some b →
      MField (TDA Nd L N n) b →
      Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map (fieldsGU Z)) (gsT rk Os neg Ds Do)
        (cOp (.map []) Bool.true md) (.atom "true") (boolAtom st) = .ok r → r = res →
      OldDelUO Nd Ty (F M) Z rk Os neg Ds Do md st res := by
    intro b hZb r hb fb h e
    subst e
    unfold OldDelUO
    rw [mOf_fieldUK hZb]
    rcases g_static_old_delUO pl sp sp' up tr mapC mono inF sub ops lift obT hb fb gs hmd st
        (fun R hR => hM b R hb hR) hm h with ⟨rfl, nm⟩ | ⟨T, Y, el, f, e, ex, hT, sT, fT'⟩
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

/-- `g_static_del_exactUO` on the top type or a static map type of the group. -/
theorem g_type_del_exactUO {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none) {rk Ds : List String} {neg : Term}
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N', neg = .map N' → rk = [])
    (hNa : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s) {md : String} (hmd : Mode md)
    {M' : Nat} (hM' : M' < M)
    (hMk : ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk.length Ds.length R.length ≤ M')
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Bool) :
    ∃ res, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z (splitT (rk.map Term.atom) neg
        (Ds.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") (boolAtom st) = .ok res ∧
      (((res = .atom "badmap" ∨ res = .tuple #[.map [], .map [], .nil, .atom "false"]) ∧ ∀ u, ¬MOfUK Nd Ty Z u) ∨
        ∃ T Y er f, res = .tuple #[T, Y, er, f] ∧ (∃ u, MOfUK Nd Ty Z u) ∧
          MapsYL (F M') Ty (TDen Nd Ty) Y (DelSemUK (TDen Nd Ty) (MOfUK Nd Ty Z)
            (SplitKey (rk.map Term.atom) neg (Ds.map Term.atom)) md)) := by
  have fin : ∀ {b : Term}, MFieldOfKG Z b → (W : List (Term × Term)) → mapLookup W (.atom "map") = some b →
      MField (TDA Nd L N n) b → (∀ R, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b =
        .ok (Term.list R)) → updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk.length Ds.length R.length ≤
        M') →
      (∀ r, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map W) (splitT (rk.map Term.atom) neg
        (Ds.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") (boolAtom st) = .ok r →
        Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z (splitT (rk.map Term.atom) neg
        (Ds.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") (boolAtom st) = .ok r) →
      ∃ res, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z (splitT (rk.map Term.atom) neg
        (Ds.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") (boolAtom st) = .ok res ∧
      (((res = .atom "badmap" ∨ res = .tuple #[.map [], .map [], .nil, .atom "false"]) ∧ ∀ u, ¬MOfUK Nd Ty Z u) ∨
        ∃ T Y er f, res = .tuple #[T, Y, er, f] ∧ (∃ u, MOfUK Nd Ty Z u) ∧
          MapsYL (F M') Ty (TDen Nd Ty) Y (DelSemUK (TDen Nd Ty) (MOfUK Nd Ty Z)
            (SplitKey (rk.map Term.atom) neg (Ds.map Term.atom)) md)) := by
    intro b hZb W hb fb hMb tr'
    rw [mOf_fieldUK hZb]
    obtain ⟨res, rr, h⟩ := g_static_del_exactUO pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb fb ok nr hNa
      hmd hM' hMb hm st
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

/-! `map_update_unchecked/4` on a gradual map type from the static updates of its parts (`gupd_runUO`), and on a static
map type (`supd_runUO`): the old values unite the static ones with the dynamic ones made dynamic, and the maps
likewise; an error when the dynamic part (or the static type) finds no key. -/

/-- `map_update_unchecked/4` on a gradual map type whose parts pass the checks, from their static updates. -/
theorem gupd_runUO {m : Nat} {X : List (Term × Term)} {Dy : Term} (hD : mapLookup X (.atom "dynamic") = some Dy)
    {s op : Term} (kD : Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "map") = .ok (.atom "true"))
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (.atom "true")) {rS : Term}
    (hS : Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map (rmDyn X)) s op (.atom "true") (.atom "true") =
      .ok rS)
    {sv sd : Term} {se : List Term}
    (sS : (rS = .atom "badmap" ∧ sv = .map [] ∧ sd = .map [] ∧ se = []) ∨ ∃ fs, rS = .tuple #[sv, sd, Term.list se, fs])
    {Y : List (Term × Term)} {ed : List Term} {fd : Bool} {T₀ : Term}
    (hd : Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy s op (.atom "true") (.atom "false") =
      .ok (.tuple #[T₀, .map Y, Term.list ed, boolAtom fd]))
    (sY : mapLookup Y (.atom "dynamic") = none) {dT : Term}
    (hTd : ((T₀ = .atom "term" ∨ ∃ Z, T₀ = .map Z ∧ mapLookup Z (.atom "dynamic") = none) ∧
        dT = .map [(.atom "dynamic", T₀)]) ∨
      ∃ x y z A, T₀ = .tuple #[x, y, z] ∧ Unf (D m) T₀ A ∧ mapLookup A (.atom "dynamic") = none ∧
        dT = .map [(.atom "dynamic", .map A)])
    {T R : Term} (rT : Elixir.Module.Types.Descr.«opt_union/2» (D m) sv dT = .ok T)
    (rR : Elixir.Module.Types.Descr.«opt_union/2» (D m) sd (.map [(.atom "dynamic", .map Y)]) = .ok R) :
    Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s op (.atom "true") =
      .ok (if fd then .tuple #[T, R, Term.list (se ++ ed)] else .tuple #[.atom "error", Term.list (se ++ ed)]) := by
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
  simp only [Erlang.maps.«take/2», hD, equalExact_eq_decide]
  have eS : (X.filter fun entry => !decide (compareExact ((Term.atom "dynamic").fuel entry.fst) (Term.atom "dynamic")
      entry.fst = .eq)) = rmDyn X := rfl
  rw [eS]
  simp only [Lynx.Except.ok_bind]
  simp only [kD, mo, Lynx.Except.andAlso, hd, Lynx.Except.ok_bind, hS]
  have fY : (Y.find? fun entry => decide (compareExact ((Term.atom "dynamic").fuel entry.fst) (Term.atom "dynamic")
      entry.fst = Ordering.eq)) = none := by
    simpa [mapLookup] using sY
  cases fd
  · rcases sS with ⟨rfl, rfl, rfl, rfl⟩ | ⟨fs, rfl⟩ <;>
      simp [boolAtom, Lynx.Term.isMember, app_nil_l]
  rcases hTd with ⟨sh, rfl⟩ | ⟨x, y, z, A, rfl, uA, sA, rfl⟩
  · rcases sh with rfl | ⟨Z, rfl, sZ⟩
    · rcases sS with ⟨rfl, rfl, rfl, rfl⟩ | ⟨fs, rfl⟩ <;>
        simp [boolAtom, Lynx.Term.isMember, getMapKeys, fY, rT, rR, app_nil_l]
    · rcases sS with ⟨rfl, rfl, rfl, rfl⟩ | ⟨fs, rfl⟩ <;>
        simp [boolAtom, Lynx.Term.isMember, getMapKeys_single, sZ, sY, rT, rR, app_nil_l]
  · have dA : Elixir.Module.Types.Descr.«dynamic/1» (D m) (.map A) = .ok (.map [(.atom "dynamic", .map A)]) := by
      unfold Elixir.Module.Types.Descr.«dynamic/1»; simp [getMapKeys_single, sA]
    have gt : getMapKeys [Term.atom "dynamic"] (.tuple #[x, y, z]) = [] := by simp [getMapKeys]
    rcases uA with ⟨e, -⟩ | e | ⟨-, r', rr, ⟨rfl, ta⟩ | rfl⟩
    · cases e
    · cases e
    · rcases sS with ⟨rfl, rfl, rfl, rfl⟩ | ⟨fs, rfl⟩ <;>
        simp [boolAtom, Lynx.Term.isMember, gt, rr, unfold_term, ta, dA, getMapKeys_single, sY, rT, rR,
          app_nil_l]
    · rcases sS with ⟨rfl, rfl, rfl, rfl⟩ | ⟨fs, rfl⟩ <;>
        simp [boolAtom, Lynx.Term.isMember, gt, rr, unfold_map, dA, getMapKeys_single, sY, rT, rR,
          app_nil_l]

section
variable {m : Nat} {s op : Term}

/-- A gradual update gives `:badmap` when the static part holds other than maps or the dynamic part has no map
field, for any operation. -/
theorem gupd_badUO {X : List (Term × Term)} {Dy : Term} (hD : mapLookup X (.atom "dynamic") = some Dy) {bS bk : Bool}
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (boolAtom bS))
    (kD : Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "map") = .ok (boolAtom bk))
    (h : bS = Bool.false ∨ bk = Bool.false) :
    Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s op (.atom "true") = .ok (.atom "badmap") := by
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
  simp only [Erlang.maps.«take/2», hD, equalExact_eq_decide]
  have eS : (X.filter fun entry => !decide (compareExact ((Term.atom "dynamic").fuel entry.fst) (Term.atom "dynamic")
      entry.fst = .eq)) = rmDyn X := rfl
  rw [eS]
  simp only [Lynx.Except.ok_bind]
  rcases h with rfl | rfl
  · cases bk <;>
      simp [kD, mo, Lynx.Except.andAlso, boolAtom, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-1-/1»]
  · simp [kD, Lynx.Except.andAlso, boolAtom, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-1-/1»]

/-- A gradual update whose dynamic update gives `:badmap` gives `:badmap`, for any operation. -/
theorem gupd_badDUO {X : List (Term × Term)} {Dy : Term} (hD : mapLookup X (.atom "dynamic") = some Dy)
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (.atom "true"))
    (kD : Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "map") = .ok (.atom "true"))
    (hd : Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy s op (.atom "true") (.atom "false") =
      .ok (.atom "badmap")) :
    Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s op (.atom "true") = .ok (.atom "badmap") := by
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
  simp only [Erlang.maps.«take/2», hD, equalExact_eq_decide]
  have eS : (X.filter fun entry => !decide (compareExact ((Term.atom "dynamic").fuel entry.fst) (Term.atom "dynamic")
      entry.fst = .eq)) = rmDyn X := rfl
  rw [eS]
  simp only [Lynx.Except.ok_bind]
  simp [kD, mo, Lynx.Except.andAlso, hd, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-1-/1»]

/-- A static update gives `:badmap` when the type holds other than maps or has no map field, for any operation. -/
theorem supd_badUO {Z : List (Term × Term)} (sZ : mapLookup Z (.atom "dynamic") = none) {bS bk : Bool}
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map Z) = .ok (boolAtom bS))
    (kD : Elixir.Module.Types.Descr.«descr_key?/2» (.map Z) (.atom "map") = .ok (boolAtom bk))
    (h : bS = Bool.false ∨ bk = Bool.false) :
    Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map Z) s op (.atom "true") = .ok (.atom "badmap") := by
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
  simp only [Erlang.maps.«take/2», sZ]
  rcases h with rfl | rfl
  · cases bk <;>
      simp [kD, mo, Lynx.Except.andAlso, boolAtom, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»]
  · simp [kD, Lynx.Except.andAlso, boolAtom, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»]

/-- A static update: `:badmap` when `map_update_static/5` gives `:badmap`, an error when it finds no key, the
result otherwise, for any operation. -/
theorem supd_runUO {Z : List (Term × Term)} (sZ : mapLookup Z (.atom "dynamic") = none)
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map Z) = .ok (.atom "true"))
    (kD : Elixir.Module.Types.Descr.«descr_key?/2» (.map Z) (.atom "map") = .ok (.atom "true")) {T Y : Term}
    {el : List Term} {f : Bool}
    (hS : Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map Z) s op (.atom "true") (.atom "true") =
      .ok (.tuple #[T, Y, Term.list el, boolAtom f])) :
    Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map Z) s op (.atom "true") =
      .ok (if f then .tuple #[T, Y, Term.list el] else .tuple #[.atom "error", Term.list el]) := by
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
  simp only [Erlang.maps.«take/2», sZ]
  cases f <;> simp [kD, mo, hS, Lynx.Except.andAlso, boolAtom, Lynx.Term.isMember]

theorem supd_badSUO {Z : List (Term × Term)} (sZ : mapLookup Z (.atom "dynamic") = none)
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map Z) = .ok (.atom "true"))
    (kD : Elixir.Module.Types.Descr.«descr_key?/2» (.map Z) (.atom "map") = .ok (.atom "true"))
    (hS : Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map Z) s op (.atom "true") (.atom "true") =
      .ok (.atom "badmap")) :
    Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map Z) s op (.atom "true") = .ok (.atom "badmap") := by
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
  simp only [Erlang.maps.«take/2», sZ]
  simp [kD, mo, hS, Lynx.Except.andAlso, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»]

end

/-- `opt_union/3` of a node unfolding to a static map `A` and a map with a dynamic part: the union with `A` aligned. -/
theorem opt_union_node_dynUO (d : Dispatcher) {Xa A : List (Term × Term)} {c : Term}
    (hXa : mapLookup Xa (.atom "dynamic") = some c) (sA : mapLookup A (.atom "dynamic") = none) {e : Term}
    (tr : IsTriple e) (uA : Unf d e A) (S : Term) :
    Elixir.Module.Types.Descr.«opt_union/3» d e (.map Xa) S =
      Elixir.Module.Types.Descr.«opt_union/3» d (.map (alignT A)) (.map Xa) S := by
  have nXa : Xa ≠ [] := by intro h; subst h; simp [mapLookup] at hXa
  have nA : alignT A ≠ [] := by simp [alignT, sA]
  rw [opt_union_run_grad d S nA nXa (Or.inr (by rw [hXa]; rfl))]
  have aX : alignT Xa = Xa := by simp [alignT, hXa]
  have aA : alignT (alignT A) = alignT A := by
    rw [alignT.eq_1 (alignT A), align_dyn A]
  rw [aX, aA]
  obtain ⟨x, y, z, rfl⟩ := tr
  have cm : Term.compare (Term.fuel (.tuple #[x, y, z]) (.map [])) (.tuple #[x, y, z]) (.map []) ≠ .eq := by
    rw [Term.compare_step]; simp [Compare.compareStep]
  have gt : getMapKeys [Term.atom "dynamic"] (.tuple #[x, y, z]) = [] := by simp [getMapKeys]
  rcases uA with ⟨e, -⟩ | e | ⟨-, r, rr, ⟨rfl, ta⟩ | rfl⟩
  · cases e
  · cases e
  · unfold Elixir.Module.Types.Descr.«opt_union/3»
    simp [getMapKeys_single, Erlang.erlang.«==/2», hXa, sA, rr, unfold_term, ta, Erlang.maps.«put/3», alignT, cm,
      mapPut_of_lookup_none sA, nXa]
  · unfold Elixir.Module.Types.Descr.«opt_union/3»
    simp [getMapKeys_single, Erlang.erlang.«==/2», hXa, sA, rr, unfold_map, Erlang.maps.«put/3», alignT, cm,
      mapPut_of_lookup_none sA, nXa]

section
variable {Nd L : List Term} {N n K₀ : Nat} (pk : GPkg Nd L N (n + 1) K₀)
  {Fn Ty : Term → Prop} {K Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (cg : ∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  (unf : ∀ {a} {A : List (Term × Term)}, TDA Nd L N (n + 1) a → (∀ m, 3 ≤ m → Unf (D m) a A) →
    TDA Nd L N (n + 1) (.map A))
include pk sp mono fT fN inF sub cg ops lift unf

/-- The old values of a gradual update: `opt_union/2` of the static old values with the dynamic ones made dynamic, a
gradual type one level up with the static ones as lower bound and both as upper bound. -/
theorem g_old_unionUO {j : Nat} (hj : j < M) {sv T₀ : Term} (hsv : F j sv) (hT₀ : F j T₀) {m : Nat}
    (hm : Kl + 3 ≤ m) :
    ∃ dT T, (((T₀ = .atom "term" ∨ ∃ Z, T₀ = .map Z ∧ mapLookup Z (.atom "dynamic") = none) ∧
        dT = .map [(.atom "dynamic", T₀)]) ∨
      ∃ x y z A, T₀ = .tuple #[x, y, z] ∧ Unf (D m) T₀ A ∧ mapLookup A (.atom "dynamic") = none ∧
        dT = .map [(.atom "dynamic", .map A)]) ∧
      Elixir.Module.Types.Descr.«opt_union/2» (D m) sv dT = .ok T ∧ GGT Nd Ty T ∧
      (∀ y, TDen Nd Ty (lower T) y ↔ TDen Nd Ty sv y) ∧
      ∀ y, TDen Nd Ty (upper T) y ↔ TDen Nd Ty sv y ∨ TDen Nd Ty T₀ y := by
  obtain ⟨c₁, hc₁, sc₁, shc₁, cases₁⟩ := g_dyn_canonGT pk sp mono inF sub lift unf hT₀
  have gb : GGT Nd Ty (.map [(.atom "dynamic", c₁)]) := by
    refine Or.inr ⟨_, c₁, rfl, by simp [mapLookup], ?_, sub hc₁, fun w h => ?_,
      shc₁.imp id fun ⟨C, e, _⟩ => ⟨C, e⟩⟩
    · rw [show rmDyn [(Term.atom "dynamic", c₁)] = [] by simp [rmDyn]]; exact sp.gc.ops.none
    · rw [show rmDyn [(Term.atom "dynamic", c₁)] = [] by simp [rmDyn]] at h; exact absurd h (gdw_none sp.gc w)
  have loB : lower (.map [(.atom "dynamic", c₁)]) = .map [] := by simp [lower, rmDyn]
  have upB : upper (.map [(.atom "dynamic", c₁)]) = c₁ := by simp [upper, mapLookup]
  -- The static old values, as a gradual type.
  obtain ⟨b₂, ga, lb, ub, elb, eub, eq⟩ : ∃ b₂, GGT Nd Ty b₂ ∧ (∀ y, TDen Nd Ty (lower b₂) y ↔ TDen Nd Ty sv y) ∧
      (∀ y, TDen Nd Ty (upper b₂) y ↔ TDen Nd Ty sv y) ∧ F j (lower b₂) ∧ F j (upper b₂) ∧
      Elixir.Module.Types.Descr.«opt_union/2» (D m) sv (.map [(.atom "dynamic", c₁)]) =
        Elixir.Module.Types.Descr.«opt_union/2» (D m) b₂ (.map [(.atom "dynamic", c₁)]) := by
    obtain ⟨c, hc, sc, shc, cases⟩ := g_dyn_canonGT pk sp mono inF sub lift unf hsv
    rcases cases with rfl | ⟨x, y, z, A, rfl, rfl, sA, uA⟩
    · rcases shc with rfl | ⟨C, rfl, sC⟩
      · exact ⟨_, ggT_term sp, fun _ => Iff.rfl, fun _ => Iff.rfl, hc, hc, rfl⟩
      · exact ⟨_, Or.inl ⟨sub hc, Or.inr ⟨C, rfl, sC⟩⟩, by rw [lower_static sC]; exact fun _ => Iff.rfl,
          by rw [upper_static sC]; exact fun _ => Iff.rfl, by rw [lower_static sC]; exact hc,
          by rw [upper_static sC]; exact hc, rfl⟩
    · have eA : lower (.map (alignT A)) = .map A ∧ upper (.map (alignT A)) = .map A := by
        refine ⟨by simp only [lower, rmDyn_alignT, rmDyn_static sA], ?_⟩
        rw [upper_dyn (align_dyn A), upper_static sA]
      refine ⟨.map (alignT A), Or.inr ⟨_, .map A, rfl, by rw [align_dyn A, upper_static sA], ?_, sub hc,
        fun w h => ?_, Or.inr ⟨A, rfl⟩⟩, by rw [eA.1]; exact sc, by rw [eA.2]; exact sc,
        by rw [eA.1]; exact hc, by rw [eA.2]; exact hc, ?_⟩
      · rw [rmDyn_alignT, rmDyn_static sA]; exact sub hc
      · rwa [rmDyn_alignT, rmDyn_static sA] at h
      · simp only [Elixir.Module.Types.Descr.«opt_union/2»]
        exact opt_union_node_dynUO (D m) (c := c₁) (by simp [mapLookup]) sA ⟨_, _, _, rfl⟩ (uA m (by omega)) _
  obtain ⟨c, rc, gc, -, lo, up⟩ := ggR_opt_union sp mono sub (ops [] j hj).toU (cg (j + 1)) (fT (j + 1))
    ga gb elb eub (by rw [loB]; exact fN j) (by rw [upB]; exact hc₁) (m := m) (by omega)
  refine ⟨.map [(.atom "dynamic", c₁)], c, ?_, by rw [eq]; simpa [Elixir.Module.Types.Descr.«opt_union/2»] using rc,
    gc, fun y => ?_, fun y => ?_⟩
  · rcases cases₁ with rfl | ⟨x, y, z, A, rfl, rfl, sA, uA⟩
    · exact Or.inl ⟨shc₁, rfl⟩
    · exact Or.inr ⟨x, y, z, A, rfl, uA m (by omega), sA, rfl⟩
  · rw [lo y, loB, lb y]
    exact ⟨fun h => h.resolve_right (gdw_none sp.gc y), Or.inl⟩
  · rw [up y, upB, ub y, sc₁ y]

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Deleting at the split of a gradual key type and at the split of its upper bound, on the parts of a map type of a
group, at one call depth (`g_part_delUO`): the old values and found flags of the first, with its maps among those of
the second; the second runs, its maps exactly those of the static splits selecting its keys. -/

/-- The bounds of the levels of a part, for the splits of the shapes, its static form and the upper bound's. -/
def PartBoundUO (Z : Term) (rk Os : List String) (ng : Term) (Ds Do : List String) (A Df : List String) (nf : Term)
    (rk₂ Ds₂ : List String) (neg₂ : Term) (J : Nat) : Prop :=
  ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
    ((∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) nf b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) A.length Df.length R.length ≤ J) ∧
    ((∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg₂ b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk₂.length Ds₂.length R.length ≤ J) ∧
    ((∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) ng b = .ok (Term.list R)) →
      2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds.length + Do.length + rk.length + R.length +
        Os.length ≤ J) ∧
    ((∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg₂ b = .ok (Term.list R)) →
      2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds₂.length + ([] : List String).length + rk₂.length +
        R.length + ([] : List String).length ≤ J)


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

/-- Deleting at the split of a gradual key type, related to a static split of the shapes, and at the split of its upper
bound, on a part of a map type: the first's old values and flag, with its maps among those the second gives exactly;
the second runs, with its old values and flag. -/
theorem g_part_delUO {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {rk₂ Ds₂ : List String} {neg₂ : Term} (ok₂ : SplitOk (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom))
    (nr₂ : ∀ N', neg₂ = .map N' → rk₂ = []) (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    {A Df : List String} {nf : Term} (hsf : SFormUK A nf Df)
    (hKP : ∀ κ, SplitKey (A.map Term.atom) nf (Df.map Term.atom) κ →
      SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    {md : String} (hmd : Mode md)
    (HR : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf (gsT rk Os ng Ds Do)
        (cOp (.map []) Bool.true md) (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) nf (Df.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂)
    {J : Nat} (hJ : J < M) (hB : PartBoundUO Z rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂ J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Bool) {r₁ : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z (gsT rk Os ng Ds Do) (cOp (.map []) Bool.true md)
      (.atom "true") (boolAtom st) = .ok r₁) :
    OldDelUO Nd Ty (F J) Z rk Os ng Ds Do md st r₁ ∧
      (∀ T Y er f, r₁ = .tuple #[T, Y, er, f] →
        MapsYLS (F J) Ty (TDen Nd Ty) Y (DelSemUK (TDen Nd Ty) (MOfUK Nd Ty Z)
          (SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) md)) ∧
      ∃ r₂, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z (splitT (rk₂.map Term.atom) neg₂
          (Ds₂.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") (boolAtom st) = .ok r₂ ∧
        OldDelUO Nd Ty (F J) Z rk₂ [] neg₂ Ds₂ [] md st r₂ ∧
        (∀ T Y er f, r₂ = .tuple #[T, Y, er, f] → (∃ u, MOfUK Nd Ty Z u) →
          MapsYL (F J) Ty (TDen Nd Ty) Y (DelSemUK (TDen Nd Ty) (MOfUK Nd Ty Z)
            (SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) md)) := by
  have opsJ : ∀ S i, i < J → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S :=
    fun S i hi => ops S i (by omega)
  obtain ⟨rk', Ds', e₂, gs₂, -, -, erk, eDs⟩ := splitT_strs ok₂ (fun N' e => by rw [nr₂ N' e]; rfl) na₂
    (fun κ => Iff.rfl)
  obtain rfl : rk' = rk₂ := (map_atom_inj erk).symm
  obtain rfl : Ds' = Ds₂ := (map_atom_inj eDs).symm
  refine ⟨g_type_old_delUO pl sp sp' up tr mapC mono inF sub opsJ lift obT hZ shZ gs hmd st
      (fun b R hb hR => (hB b R hb).2.2.1 hR) hm h₁,
    fun T Y er f e => ?_, ?_⟩
  · subst e
    exact g_type_delUK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hZ shZ hsf hKP hmd hJ
      (fun b R hb hR => (hB b R hb).1 hR) HR hm (boolAtom st) h₁
  · obtain ⟨r₂, rr, hr⟩ := g_type_del_exactUO pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hZ shZ ok₂ nr₂ na₂
      hmd hJ (fun b R hb hR => (hB b R hb).2.1 hR) hm st
    refine ⟨r₂, rr, g_type_old_delUO pl sp sp' up tr mapC mono inF sub opsJ lift obT hZ shZ gs₂ hmd st
      (fun b R hb hR => (hB b R hb).2.2.2 hR) hm (by rw [← e₂]; exact rr), fun T Y er f e ex => ?_⟩
    rcases hr with ⟨-, nm⟩ | ⟨T', Y', er', f', e', -, hY⟩
    · exact absurd ex fun ⟨u, hu⟩ => nm u hu
    · rw [e] at e'
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e'
      obtain ⟨-, rfl, -⟩ := e'
      exact hY

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_delete_upper_key` on a static map type of a group at one call depth (`g_del_static_coreUO`): deleting at the
upper bound of a gradual key type runs, with old values and maps holding those of deleting at the key type. -/

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty Tp : Term → Prop} {K Kp : Nat}
  (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop} (sub : ∀ {i a}, F i a → Ty a)
include sp sp' up tr mapC sub

/-- A map type whose maps are among those another gives exactly is its subtype. -/
theorem maps_subUO {J : Nat} {Y Y₂ : Term} {S : MW GW → Prop} (h₁ : MapsYLS (F J) Ty (TDen Nd Ty) Y S)
    (h₂ : MapsYL (F J) Ty (TDen Nd Ty) Y₂ S) {m : Nat} (hm : Kp ≤ m) :
    Elixir.Module.Types.Descr.«subtype?/2» (D m) Y Y₂ = .ok (.atom "true") := by
  obtain ⟨Yl, S', rfl, mU, sS⟩ := mapsD_of_ylsUK h₁
  have pR : DPut Ty (TDen Nd Ty) S Y₂ := by
    rcases h₂ with ⟨e, nn⟩ | ⟨r, e, fr, sr⟩
    · exact Or.inl ⟨e, nn⟩
    · exact Or.inr ⟨r, e, OField.mono (fun _ h => MLit.mono (fun _ h => sub h) h) fr, sr⟩
  have tU : Tp (.map Yl) := mapC ⟨Yl, rfl, descrC_mapsDLUK mU sub⟩
  have incl : TSub Nd Tp (.map Yl) Y₂ := by
    intro w hw
    obtain ⟨hn, w', hw', hS'⟩ := mapsD_denUK sp sp' up tr (fun h => sub h) mU w hw
    exact dput_mem sp' pR hn hw' (sS w' hS')
  rw [sub2_eq, g_sub3T sp' tU (dput_tp sp up mapC pR) hm, bp_true.mpr incl]
  rfl

end

/-- The results of deleting at a split of the shapes, normalized: `:badmap` with no maps, or old values at the keys and
a flag that holds only when `FoundG` does, and does when there are maps. -/
theorem old_viewUO {Nd : List Term} {Fn Ty : Term → Prop} {K : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
    {E : Term → Prop} (eN : E (.map [])) {Z : Term} {rk Os : List String} {ng : Term} {Ds Do : List String}
    {md : String} {st : Bool} {r : Term} (h : OldDelUO Nd Ty E Z rk Os ng Ds Do md st r) :
    (r = .atom "badmap" ∧ ∀ u, ¬MOfUK Nd Ty Z u) ∨ ∃ T Y el f, r = .tuple #[T, Y, Term.list el, boolAtom f] ∧ E T ∧
      (∀ x, TDen Nd Ty T x ↔ ∃ w, MOfUK Nd Ty Z w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x) ∧
      (f = Bool.true → FoundG (MOfUK Nd Ty Z) rk Os ng Ds Do md st) ∧
      ((∃ u, MOfUK Nd Ty Z u) → FoundG (MOfUK Nd Ty Z) rk Os ng Ds Do md st → f = Bool.true) ∧
      (f = Bool.true → ∃ u, MOfUK Nd Ty Z u) := by
  rcases h with ⟨rfl | rfl, nm⟩ | ⟨T, Y, el, f, e, ex, hT, sT, fT'⟩
  · exact Or.inl ⟨rfl, nm⟩
  · refine Or.inr ⟨.map [], .map [], [], Bool.false, by simp [Term.list, boolAtom], eN, fun x => ?_,
      fun h => absurd h (by decide), fun ⟨u, hu⟩ => absurd hu (nm u), fun h => absurd h (by decide)⟩
    exact ⟨fun h => absurd h (gdw_none sp.gc x), fun ⟨w, hw, _⟩ => absurd hw (nm w)⟩
  · exact Or.inr ⟨T, Y, el, f, e, hT, sT, fT'.mp, fun _ h => fT'.mpr h, fun _ => ex⟩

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

/-- `map_delete_upper_key` on a static map type of a group at one call depth. -/
theorem g_del_static_coreUO {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sX : mapLookup X (.atom "dynamic") = none)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {rk₂ Ds₂ : List String} {neg₂ : Term} (ok₂ : SplitOk (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom))
    (nr₂ : ∀ N', neg₂ = .map N' → rk₂ = []) (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hkey : ∀ κ, GKey rk Os ng Ds Do κ ↔ SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    {A Df : List String} {nf : Term} (hsf : SFormUK A nf Df)
    (hKP : ∀ κ, SplitKey (A.map Term.atom) nf (Df.map Term.atom) κ →
      SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    {md : String} (hmd : Mode md)
    (HR : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf (gsT rk Os ng Ds Do)
        (cOp (.map []) Bool.true md) (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) nf (Df.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂)
    {J : Nat} (hJ : J < M) (hB : PartBoundUO (.map X) rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂ J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) (gsT rk Os ng Ds Do)
      (cOp (.map []) Bool.true md) (.atom "true") = .ok (.tuple #[T, R, er])) :
    ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
        (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") =
        .ok (.tuple #[T₂, R₂, er₂]) ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) T T₂ = .ok (.atom "true") ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have shX : Term.map X = .atom "term" ∨ ∃ B, Term.map X = .map B ∧ mapLookup B (.atom "dynamic") = none :=
    Or.inr ⟨X, rfl, sX⟩
  obtain ⟨bS, mo⟩ := map_onlyGP pl hX (m := k + 1) (by omega)
  obtain ⟨bk, kD, -⟩ := descr_keyGP shX
  have good : bS = Bool.true ∧ bk = Bool.true := by
    by_cases bad : bS = Bool.false ∨ bk = Bool.false
    · rw [supd_badUO sX mo kD bad] at run; cases run
    · cases bS <;> cases bk <;> simp_all
  obtain ⟨rfl, rfl⟩ := good
  have mo' : Elixir.Module.Types.Descr.«map_only?/1» (D (k + 1)) (.map X) = .ok (.atom "true") := mo
  have kD' : Elixir.Module.Types.Descr.«descr_key?/2» (.map X) (.atom "map") = .ok (.atom "true") := kD
  obtain ⟨f₀, h₁⟩ := static_upd_inv sX run
  have h₁' : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 1)) (.map X) (gsT rk Os ng Ds Do)
      (cOp (.map []) Bool.true md) (.atom "true") (boolAtom Bool.true) = .ok (.tuple #[T, R, er, f₀]) := h₁
  obtain ⟨o₁, y₁, r₂, rr₂, o₂, y₂⟩ := g_part_delUO pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hX shX gs ok₂
    nr₂ na₂ hsf hKP hmd HR hJ hB hm Bool.true h₁'
  have hY := y₁ T R er f₀ rfl
  rcases old_viewUO sp (fN J) o₁ with ⟨e, -⟩ | ⟨T', Y', el, f, e, hT, sT, fF, -, fM⟩
  · cases e
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  have runE := supd_runUO sX mo' kD' h₁
  rw [run] at runE
  have ft : f = Bool.true := by cases f <;> simp_all
  subst ft
  have fnd := fF rfl
  obtain ⟨rk', Ds', -, gs₂, hk₂, -, erk, eDs⟩ := splitT_strs ok₂ (fun N' e => by rw [nr₂ N' e]; rfl) na₂
    (fun κ => Iff.rfl)
  obtain rfl : rk₂ = rk' := map_atom_inj erk
  obtain rfl : Ds₂ = Ds' := map_atom_inj eDs
  have fnd₂ := foundG_key gs gs₂ (fun κ h => (hk₂ κ).mpr ((hkey κ).mp h)) rfl nr₂ fnd
  have ex := fM rfl
  rcases old_viewUO sp (fN J) o₂ with ⟨rfl, nm⟩ | ⟨T₂, Y₂, el₂, f₂, rfl, hT₂, sT₂, -, fF₂, -⟩
  · obtain ⟨u, hu⟩ := ex; exact absurd hu (nm u)
  obtain rfl := fF₂ ex fnd₂
  have run₂ := supd_runUO sX mo' kD' (s := splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) rr₂
  refine ⟨T₂, Y₂, Term.list el₂, by rw [run₂]; rfl, ?_, maps_subUO (F := F) sp sp' up tr mapC sub (J := J) hY
    (y₂ T₂ Y₂ (Term.list el₂) (boolAtom Bool.true) rfl ex) (by omega)⟩
  rw [sub2_eq, g_sub3T sp (sub hT) (sub hT₂) (by omega), bp_true.mpr (show TSub Nd Ty T T₂ from fun x hx => by
    obtain ⟨w, hw, κ, hκ, e⟩ := (sT x).mp hx
    exact (sT₂ x).mpr ⟨w, hw, κ, (hk₂ κ).mpr ((hkey κ).mp hκ), e⟩)]
  rfl

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The maps of updates as gradual types over the class one up: map types with a single map field read as the sets of
maps over `Ty` their field holds (`mapsD_iffUO`), and `opt_union/2` of a static update with a dynamic one made dynamic
is a gradual type whose bounds hold the maps of the static one and of both (`g_map_unionUO`). -/

/-- The values of the class one up that are maps whose map field, read over `Ty`, holds a map of a set. -/
def MSemUO (Nd : List Term) (Ty Tp : Term → Prop) (S : MW GW → Prop) (w : GW) : Prop :=
  (gptW Tp Nd nodeExp w).1.1 = "map" ∧ ∃ w' : MW GW, (∀ x, MField Ty x →
    dn "map" (some x) (gptW Tp Nd nodeExp w).1.2 = denMF Ty (TDen Nd Ty) x w') ∧ S w'

theorem msem_monoUO {Nd : List Term} {Ty Tp : Term → Prop} {S S' : MW GW → Prop} (h : ∀ w, S w → S' w) {w : GW}
    (hw : MSemUO Nd Ty Tp S w) : MSemUO Nd Ty Tp S' w :=
  let ⟨hn, w', hw', hs⟩ := hw; ⟨hn, w', hw', h w' hs⟩

/-- A map type with a single map field of a class exactly as maps of a set. -/
theorem mapsD_of_ylUO {V : Type} {E Ty : Term → Prop} {den : Term → V → Prop} {Y : Term} {S : MW V → Prop}
    (h : MapsYL E Ty den Y S) : ∃ Yl, Y = .map Yl ∧ MapsD E Ty den Yl S := by
  rcases h with ⟨rfl, n⟩ | ⟨r, rfl, fr, sr⟩
  · exact ⟨[], rfl, mapsD_nil n⟩
  · exact ⟨_, rfl, mapsD_field fr sr⟩

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty Tp : Term → Prop} {K Kp : Nat}
  (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
include sp sp' up tr

/-- The values of a map type with a single map field of a class, in the class one up. -/
theorem mapsD_iffUO {E : Term → Prop} (inc : ∀ {a}, E a → Ty a) {U : List (Term × Term)} {S : MW GW → Prop}
    (h : MapsD E Ty (TDen Nd Ty) U S) (w : GW) : TDen Nd Tp (.map U) w ↔ MSemUO Nd Ty Tp S w := by
  refine ⟨fun hw => mapsD_denUK sp sp' up tr inc h w hw, fun ⟨hn, w', hw', hs⟩ => ?_⟩
  obtain ⟨c, hc, hcw⟩ := (h.2.2 w').mpr hs
  have fc : MField Ty c := OField.mono (fun _ h => MLit.mono (fun _ h => inc h) h) (h.2.1 c hc)
  rw [TDen, gdw_map_iff sp'.gc, hn, hc, hw' c fc]
  exact hcw

end

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty Tp : Term → Prop} {K Kp Kl M : Nat}
  (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (obT : OptBase Ty GW (gdw Ty Nd nodeExp) Kl)
include sp sp' up tr mapC mono sub fT fN ops obT

omit fT fN in
/-- `opt_union/2` of a static map type with a single map field of a level and a dynamic one: a gradual type over the
class one up, whose lower bound holds the maps of the first and whose upper bound those of both. -/
theorem g_map_unionUO {j : Nat} (hj : j < M) {A B : List (Term × Term)} {S₁ S₂ : MW GW → Prop}
    (hA : MapsD (F j) Ty (TDen Nd Ty) A S₁) (hB : MapsD (F j) Ty (TDen Nd Ty) B S₂) {m : Nat} (hm : Kl + 4 ≤ m) :
    ∃ R, Elixir.Module.Types.Descr.«opt_union/2» (D m) (.map A) (.map [(.atom "dynamic", .map B)]) = .ok R ∧
      GGT Nd Tp R ∧ (∀ w, TDen Nd Tp (lower R) w ↔ MSemUO Nd Ty Tp S₁ w) ∧
      ∀ w, TDen Nd Tp (upper R) w ↔ MSemUO Nd Ty Tp (fun u => S₁ u ∨ S₂ u) w := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  -- The run exists.
  obtain ⟨R, run⟩ : ∃ R, Elixir.Module.Types.Descr.«opt_union/2» (D (k + 2)) (.map A)
      (.map [(.atom "dynamic", .map B)]) = .ok R := by
    rw [show Elixir.Module.Types.Descr.«opt_union/2» (D (k + 2)) (.map A) (.map [(.atom "dynamic", .map B)]) =
      Elixir.Module.Types.Descr.«opt_union/3» (D (k + 2)) (.map A) (.map [(.atom "dynamic", .map B)]) (.map [])
      from rfl]
    by_cases nA : A = []
    · subst nA; rw [opt_union_nil_l]; exact ⟨_, rfl⟩
    · have nB : [(Term.atom "dynamic", Term.map B)] ≠ [] := by simp
      rw [opt_union_run_grad _ _ nA nB (Or.inr (by simp [mapLookup]))]
      have aB : alignT [(Term.atom "dynamic", Term.map B)] = [(Term.atom "dynamic", Term.map B)] := by
        simp [alignT, mapLookup]
      rw [aB]
      have keys : ∀ q, (mapLookup [(Term.atom "dynamic", Term.map B)] q).isSome → ∃ n, q = .atom n := by
        intro q h
        by_cases e : compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") = .eq
        · exact ⟨"dynamic", (compareExact_eq_atom q _).mp e⟩
        · simp [mapLookup, equalExact_eq_decide, e] at h
      obtain ⟨U', rU', -⟩ := dyn_unionUK obT mono sub ops hj (k := k) (by omega) hA hB
      have sA : mapLookup A (.atom "dynamic") = none := mapsD_static hA
      have aA : mapLookup (alignT A) (.atom "dynamic") = some (.map A) := by
        rw [align_dyn, upper_static sA]
      obtain ⟨U, rU, -⟩ := merge_gen (D (k + 2)) "Elixir.Module.Types.Descr" "-opt_union/3-anonymous-0-" #[.map []]
        (fun q x y => Elixir.Module.Types.Descr.«opt_union/4» (D (k + 1)) q x y (.map []))
        (fun q x y => ouF_callGO (k + 1) (.map []) q x y) _ _ keys (fun q x y hx hy => by
          have hq : q = .atom "dynamic" := by
            by_cases e : compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") = .eq
            · exact (compareExact_eq_atom q _).mp e
            · simp [mapLookup, equalExact_eq_decide, e] at hy
          subst hq
          rw [aA] at hx; cases hx
          simp [mapLookup] at hy; subst hy
          exact ⟨_, by rw [opt_union_dyn]; exact rU'⟩)
      exact ⟨_, rU⟩
  obtain ⟨U, U', rfl, lU, mU⟩ := opt_union_dynUK obT mono sub ops hj (k := k) (by omega) hA hB run
  obtain ⟨U₀, e₀, look⟩ := opt_union_dyn_lookGU (D (k + 2)) (mapsD_static hA) _ run
  cases e₀
  have dA : DescrC Fn (TField Ty) (LF Ty) (MField Ty) A := descrC_mapsDLUK hA sub
  have dU : DescrC Fn (TField Ty) (LF Ty) (MField Ty) (rmDyn U) :=
    ⟨fun q h => dA.keys q (by rw [← look]; exact h), fun name x h => dA.fields name x (by rw [← look]; exact h)⟩
  have loU : ∀ w, TDen Nd Tp (lower (.map U)) w ↔ MSemUO Nd Ty Tp S₁ w := fun w => by
    simp only [lower]
    rw [TDen, gdw_lookup_congr sp'.gc look w]
    exact mapsD_iffUO sp sp' up tr (fun h => sub h) hA w
  have upU : ∀ w, TDen Nd Tp (upper (.map U)) w ↔ MSemUO Nd Ty Tp (fun u => S₁ u ∨ S₂ u) w := fun w => by
    rw [upper_dyn lU]
    exact mapsD_iffUO sp sp' up tr (fun h => sub h) mU w
  refine ⟨_, run, Or.inr ⟨U, .map U', rfl, lU, mapC ⟨_, rfl, dU⟩, mapC ⟨U', rfl, descrC_mapsDLUK mU sub⟩,
    fun w hw => ?_, Or.inr ⟨U', rfl⟩⟩, loU, upU⟩
  have := (upU w).mpr (msem_monoUO (fun u h => Or.inl h) ((loU w).mp hw))
  rwa [upper_dyn lU] at this

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_delete_upper_key` on a gradual map type of a group at one call depth (`g_del_grad_coreUO`): deleting at the
upper bound of a gradual key type runs, and its old values and maps, gradual types, hold those of deleting at the key
type in both bounds. -/

/-- The static update of a part, normalized as the gradual update reads it, with the maps of its result. -/
theorem spart_viewUO {Nd : List Term} {Fn Ty : Term → Prop} {K : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
    {E : Term → Prop} (eN : E (.map [])) {Z : Term} {rk Os : List String} {ng : Term} {Ds Do : List String}
    {md : String} {st : Bool} {r : Term} (o : OldDelUO Nd Ty E Z rk Os ng Ds Do md st r)
    {Rl : (MW GW → Prop) → Prop} (rF : (∀ u, ¬MOfUK Nd Ty Z u) → Rl (fun _ => False))
    (hY : ∀ T Y er f, r = .tuple #[T, Y, er, f] → (∃ u, MOfUK Nd Ty Z u) →
      ∃ A S, Y = .map A ∧ MapsD E Ty (TDen Nd Ty) A S ∧ Rl S) :
    ∃ (sv sd : Term) (se : List Term) (A : List (Term × Term)) (S : MW GW → Prop),
      ((r = .atom "badmap" ∧ sv = .map [] ∧ sd = .map [] ∧ se = []) ∨ ∃ fs, r = .tuple #[sv, sd, Term.list se, fs]) ∧
      E sv ∧ sd = .map A ∧ MapsD E Ty (TDen Nd Ty) A S ∧ Rl S ∧
      ∀ x, TDen Nd Ty sv x ↔ ∃ w, MOfUK Nd Ty Z w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x := by
  rcases o with ⟨rfl | rfl, nm⟩ | ⟨T, Y, el, f, rfl, ex, hT, sT, -⟩
  · exact ⟨.map [], .map [], [], [], fun _ => False, Or.inl ⟨rfl, rfl, rfl, rfl⟩, eN, rfl, mapsD_nil fun _ h => h,
      rF nm, fun x => ⟨fun h => absurd h (gdw_none sp.gc x), fun ⟨w, hw, _⟩ => absurd hw (nm w)⟩⟩
  · exact ⟨.map [], .map [], [], [], fun _ => False, Or.inr ⟨.atom "false", by simp [Term.list]⟩, eN, rfl,
      mapsD_nil fun _ h => h, rF nm, fun x => ⟨fun h => absurd h (gdw_none sp.gc x), fun ⟨w, hw, _⟩ => absurd hw (nm w)⟩⟩
  · obtain ⟨A, S, rfl, mA, rS⟩ := hY T Y (Term.list el) (boolAtom f) rfl ex
    exact ⟨T, .map A, el, A, S, Or.inr ⟨boolAtom f, rfl⟩, hT, rfl, mA, rS, sT⟩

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

/-- `map_delete_upper_key` on a gradual map type of a group at one call depth. -/
theorem g_del_grad_coreUO {X : List (Term × Term)} {Dy : Term} (hD : mapLookup X (.atom "dynamic") = some Dy)
    (tS : TDA Nd L N (n + 1) (.map (rmDyn X))) (tD : TDA Nd L N (n + 1) Dy)
    (shD : Dy = .atom "term" ∨ ∃ B, Dy = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {rk₂ Ds₂ : List String} {neg₂ : Term} (ok₂ : SplitOk (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom))
    (nr₂ : ∀ N', neg₂ = .map N' → rk₂ = []) (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hkey : ∀ κ, GKey rk Os ng Ds Do κ ↔ SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    {A Df : List String} {nf : Term} (hsf : SFormUK A nf Df)
    (hKP : ∀ κ, SplitKey (A.map Term.atom) nf (Df.map Term.atom) κ →
      SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    {md : String} (hmd : Mode md)
    (HR : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf (gsT rk Os ng Ds Do)
        (cOp (.map []) Bool.true md) (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) nf (Df.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂)
    {J : Nat} (hJ : J < M) (hBS : PartBoundUO (.map (rmDyn X)) rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂ J)
    (hBD : PartBoundUO Dy rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂ J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) (gsT rk Os ng Ds Do)
      (cOp (.map []) Bool.true md) (.atom "true") = .ok (.tuple #[T, R, er])) :
    ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
        (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") =
        .ok (.tuple #[T₂, R₂, er₂]) ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) T T₂ = .ok (.atom "true") ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have shS : Term.map (rmDyn X) = .atom "term" ∨ ∃ B, Term.map (rmDyn X) = .map B ∧
      mapLookup B (.atom "dynamic") = none := Or.inr ⟨_, rfl, rmDyn_staticGO X⟩
  obtain ⟨bS, mo⟩ := map_onlyGP pl tS (m := k + 1) (by omega)
  obtain ⟨bk, kD, hbk⟩ := descr_keyGP shD
  have good : bS = Bool.true ∧ bk = Bool.true := by
    by_cases bad : bS = Bool.false ∨ bk = Bool.false
    · rw [gupd_badUO hD mo kD bad] at run; cases run
    · cases bS <;> cases bk <;> simp_all
  obtain ⟨rfl, rfl⟩ := good
  have mo' : Elixir.Module.Types.Descr.«map_only?/1» (D (k + 1)) (.map (rmDyn X)) = .ok (.atom "true") := mo
  have kD' : Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "map") = .ok (.atom "true") := kD
  have opsW : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) (Kl + Kb) S :=
    fun S i hi => (ops S i hi).restrict id id id (by omega)
  have obW : OptBase Ty GW (gdw Ty Nd nodeExp) (Kl + Kb) := obT.mono (by omega)
  -- The dynamic part's update gives static maps.
  have part := fun {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
      (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
      (hB : PartBoundUO Z rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂ J) (st : Bool) {r₁ : Term}
      (h₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 1)) Z (gsT rk Os ng Ds Do)
        (cOp (.map []) Bool.true md) (.atom "true") (boolAtom st) = .ok r₁) =>
    g_part_delUO pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hZ shZ gs ok₂ nr₂ na₂ hsf hKP hmd HR hJ hB hm st h₁
  have hdyn : ∀ Td Yd ed fd, Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 1)) Dy (gsT rk Os ng Ds Do)
      (cOp (.map []) Bool.true md) (.atom "true") (.atom "false") = .ok (.tuple #[Td, Yd, ed, fd]) →
      ∃ Y', Yd = .map Y' ∧ mapLookup Y' (.atom "dynamic") = none := by
    intro Td Yd ed fd h
    obtain ⟨-, y, -⟩ := part tD shD hBD Bool.false h
    obtain ⟨Yl, S', rfl, mY, -⟩ := mapsD_of_ylsUK (y _ _ _ _ rfl)
    exact ⟨Yl, rfl, mapsD_static mY⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨Yd₀, res, sd₀, ⟨Td₀, ed₀, fd₀, hdy⟩, -, hres, -, -⟩ := grad_upd_inv hD hdyn run
  obtain ⟨od, yd, r₂d, rr₂d, od₂, yd₂⟩ := part tD shD hBD Bool.false hdy
  obtain ⟨os, ys, r₂s, rr₂s, os₂, ys₂⟩ := part tS shS hBS Bool.true hres
  -- The static part at the key's split.
  obtain ⟨sv, sd, se, Sa, S₁, sS, hsv, rfl, mS, iS, vS⟩ := spart_viewUO sp (fN J) os
    (Rl := fun S => ∀ w, S w → (∃ u, MOfUK Nd Ty (.map (rmDyn X)) u) ∧ DelSemUK (TDen Nd Ty)
      (MOfUK Nd Ty (.map (rmDyn X))) (SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) md w)
    (fun _ w h => h.elim)
    (fun T Y er f e ex => by
      obtain ⟨Yl, S', e', mY, sY⟩ := mapsD_of_ylsUK (ys T Y er f e)
      exact ⟨Yl, S', e', mY, fun w h => ⟨ex, sY w h⟩⟩)
  -- The static part at the upper bound's split.
  obtain ⟨sv₂, sd₂, se₂, Sa₂, S₁₂, sS₂, hsv₂, rfl, mS₂, iS₂, vS₂⟩ := spart_viewUO sp (fN J) os₂
    (Rl := fun S => (∃ u, MOfUK Nd Ty (.map (rmDyn X)) u) → ∀ w, DelSemUK (TDen Nd Ty) (MOfUK Nd Ty (.map (rmDyn X)))
      (SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) md w → S w) (fun nm ex => absurd ex fun ⟨u, hu⟩ => nm u hu)
    (fun T Y er f e ex => by
      obtain ⟨Yl, e', mY⟩ := mapsD_of_ylUO (ys₂ T Y er f e ex)
      exact ⟨Yl, _, e', mY, fun _ w h => h⟩)
  -- The dynamic part at the key's split.
  rcases old_viewUO sp (fN J) od with ⟨e, -⟩ | ⟨Td, Yd', el, fd, e, hTd, sTd, fF, -, fM⟩
  · cases e
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  obtain ⟨Ydl, S₂, eY, mD, iD⟩ := mapsD_of_ylsUK (yd _ _ _ _ rfl)
  simp only [Term.map.injEq] at eY
  subst eY
  -- The run from the parts.
  obtain ⟨dT, T', shT, rT, gT, loT, upT⟩ := g_old_unionUO pl.pk sp mono fT fN inF sub cg ops lift unf hJ hsv hTd
    (m := k' + 1 + 1) (by omega)
  obtain ⟨R', rR, gR, loR, upR⟩ := g_map_unionUO sp sp' up tr mapC mono sub opsW obW hJ mS mD
    (m := k' + 1 + 1) (by omega)
  have run' := gupd_runUO hD kD' mo' hres sS hdy (mapsD_static mD) shT rT rR
  rw [run] at run'
  have ft : fd = Bool.true := by cases fd <;> simp_all
  subst ft
  simp only [↓reduceIte, Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at run'
  obtain ⟨rfl, rfl, -⟩ := run'
  -- The flag of the dynamic part carries to the upper bound's split.
  obtain ⟨rk', Ds', -, gs₂, hk₂, -, erk, eDs⟩ := splitT_strs ok₂ (fun N' e => by rw [nr₂ N' e]; rfl) na₂
    (fun κ => Iff.rfl)
  obtain rfl : rk₂ = rk' := map_atom_inj erk
  obtain rfl : Ds₂ = Ds' := map_atom_inj eDs
  have fnd₂ := foundG_key gs gs₂ (fun κ h => (hk₂ κ).mpr ((hkey κ).mp h)) rfl nr₂ (fF rfl)
  have exD := fM rfl
  rcases old_viewUO sp (fN J) od₂ with ⟨rfl, nm⟩ | ⟨Td₂, Yd₂, el₂, fd₂, rfl, hTd₂, sTd₂, -, fF₂, -⟩
  · obtain ⟨u, hu⟩ := exD; exact absurd hu (nm u)
  obtain rfl := fF₂ exD fnd₂
  obtain ⟨Ydl₂, rfl, mD₂⟩ := mapsD_of_ylUO (yd₂ _ _ _ _ rfl exD)
  obtain ⟨dT₂, T₂, shT₂, rT₂, gT₂, loT₂, upT₂⟩ := g_old_unionUO pl.pk sp mono fT fN inF sub cg ops lift unf hJ hsv₂
    hTd₂ (m := k' + 1 + 1) (by omega)
  obtain ⟨R₂, rR₂, gR₂, loR₂, upR₂⟩ := g_map_unionUO sp sp' up tr mapC mono sub opsW obW hJ mS₂ mD₂
    (m := k' + 1 + 1) (by omega)
  have run₂ := gupd_runUO hD kD' mo' rr₂s sS₂ rr₂d (mapsD_static mD₂) shT₂ rT₂ rR₂
  simp only [↓reduceIte] at run₂
  -- The keys of both splits hold the same values.
  have vals : ∀ {Z : Term} {x : GW}, (∃ w, MOfUK Nd Ty Z w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x) →
      ∃ w, MOfUK Nd Ty Z w ∧ ∃ κ, GKey rk₂ [] neg₂ Ds₂ [] κ ∧ w κ = some x := fun ⟨w, hw, κ, hκ, e⟩ =>
    ⟨w, hw, κ, (hk₂ κ).mpr ((hkey κ).mp hκ), e⟩
  have s₁ : ∀ w, S₁ w → S₁₂ w := fun w h => let ⟨ex, d⟩ := iS w h; iS₂ ex w d
  have lT : TSub Nd Ty (lower T) (lower T₂) := fun x hx =>
    (loT₂ x).mpr ((vS₂ x).mpr (vals ((vS x).mp ((loT x).mp hx))))
  have uT : TSub Nd Ty (upper T) (upper T₂) := fun x hx => by
    rcases (upT x).mp hx with h | h
    · exact (upT₂ x).mpr (Or.inl ((vS₂ x).mpr (vals ((vS x).mp h))))
    · exact (upT₂ x).mpr (Or.inr ((sTd₂ x).mpr (vals ((sTd x).mp h))))
  have lR : TSub Nd Tp (lower R) (lower R₂) := fun w hw => (loR₂ w).mpr (msem_monoUO s₁ ((loR w).mp hw))
  have uR : TSub Nd Tp (upper R) (upper R₂) := fun w hw =>
    (upR₂ w).mpr (msem_monoUO (fun u h => h.imp (s₁ u) (iD u)) ((upR w).mp hw))
  refine ⟨T₂, R₂, Term.list (se₂ ++ el₂), run₂, ?_, ?_⟩
  · rw [gg_subT sp gT gT₂ (m := k' + 1 + 1) (by omega), bp_true.mpr ⟨lT, uT⟩]; rfl
  · rw [gg_subT sp' gR gR₂ (m := k' + 1 + 1) (by omega), bp_true.mpr ⟨lR, uR⟩]; rfl

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_delete_upper_key` for every recursive group (`g_delete_upper_keyUO`): deleting at the upper bound of a
gradual key type runs, and its old values and maps hold those of deleting at the key type. -/

/-- The atoms outside a negated set a map field holds are bounded. -/
theorem keys_lenUO (b neg : Term) : ∃ C, ∀ R : List Term,
    (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
    R.length ≤ C := by
  by_cases ex : ∃ R, ∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b =
      .ok (Term.list R)
  · obtain ⟨R₀, hR₀⟩ := ex
    refine ⟨R₀.length, fun R hR => ?_⟩
    obtain rfl := list_inj (Except.ok.inj ((hR 0).symm.trans (hR₀ 0)))
    exact Nat.le_refl _
  · exact ⟨0, fun R hR => absurd ⟨R, hR⟩ ex⟩

/-- The levels of a part are bounded. -/
theorem part_boundUO (Z : Term) (rk Os : List String) (ng : Term) (Ds Do A Df : List String) (nf : Term)
    (rk₂ Ds₂ : List String) (neg₂ : Term) : ∃ J, PartBoundUO Z rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂ J := by
  cases hb : mapLookup (fieldsGU Z) (.atom "map") with
  | none => exact ⟨0, fun b R h => by rw [hb] at h; cases h⟩
  | some b =>
    obtain ⟨C₁, h₁⟩ := keys_lenUO b nf
    obtain ⟨C₂, h₂⟩ := keys_lenUO b neg₂
    obtain ⟨C₃, h₃⟩ := keys_lenUO b ng
    refine ⟨updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) A.length Df.length C₁ +
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk₂.length Ds₂.length C₂ +
      (2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds.length + Do.length + rk.length + C₃ + Os.length) +
      (2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds₂.length + rk₂.length + C₂), fun b' R h => ?_⟩
    rw [hb] at h
    obtain rfl := Option.some.inj h
    refine ⟨fun hR => ?_, fun hR => ?_, fun hR => ?_, fun hR => ?_⟩
    · have := h₁ R hR; unfold updBoundBW at *; omega
    · have := h₂ R hR; unfold updBoundBW at *; omega
    · have := h₃ R hR; omega
    · have := h₂ R hR; simp only [List.length_nil]; omega

theorem part_bound_monoUO {Z : Term} {rk Os : List String} {ng : Term} {Ds Do A Df : List String} {nf : Term}
    {rk₂ Ds₂ : List String} {neg₂ : Term} {J J' : Nat} (le : J ≤ J')
    (h : PartBoundUO Z rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂ J) : PartBoundUO Z rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂ J' :=
  fun b R hb => let ⟨a, c, e, f⟩ := h b R hb
    ⟨fun x => Nat.le_trans (a x) le, fun x => Nat.le_trans (c x) le, fun x => Nat.le_trans (e x) le,
      fun x => Nat.le_trans (f x) le⟩

/-- `map_delete_upper_key` for every recursive group, for one mode. -/
theorem g_delete_upper_key_mdUO {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key : Term} (cm : Canonical map) (ck : Canonical key)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    {md : String} (hmd : Mode md) :
    ∃ B, ∀ m, B ≤ m → ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key (.atom "delete") (.atom md) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update/5» (D m) map (upper key) (.atom "delete") (.atom md)
          (.atom "true") = .ok (.tuple #[T₂, R₂, er₂]) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) T T₂ = .ok (.atom "true") ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨Bk, s, rs', neg', ds', runK, hs, ok', nr', na'⟩ := gkey_gformUK cn rn d ck hGk
  obtain ⟨rk₂, rfl⟩ := atoms_of ok'.hrs
  obtain ⟨Ds₂, rfl, -⟩ := ds_of ok'.hds
  have nr₂ : ∀ N', neg' = .map N' → rk₂ = [] := fun N' e => by have := nr' N' e; cases rk₂ <;> simp_all
  obtain ⟨A, Df, nf, hsf, hKP, HR⟩ := forms_ofUK hs md hmd
  obtain ⟨rk, Os, ng, Ds, Do, rfl, gs, hkey⟩ := gform_strs hs
  have HR' : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf (gsT rk Os ng Ds Do)
        (cOp (.map []) Bool.true md) (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) nf (Df.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂ := fun m bdd dnf st₁ st₂ r₁ r₂ h₁ h₂ => HR m bdd dnf _ st₁ st₂ h₁ h₂
  obtain ⟨BG, hG'⟩ := hG
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, -⟩ := recursive_group_pkgL cn rn [map]
  rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hsS, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, -⟩
  · rcases sm with rfl | ⟨X, rfl, sX⟩
    · refine ⟨Bk, fun m hm T R er run => ?_⟩
      rw [upd5_del _ (runK m hm).1 hmd] at run
      simp [Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
    obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_put_setup cn rn [.map X]
    obtain ⟨tX, -⟩ := arrows_static_tda cn mt (d + 1) hsS cm (hx _ (by simp))
    obtain ⟨K₀, pl⟩ := pkL (d + 1)
    obtain ⟨J, hB⟩ := part_boundUO (.map X) rk Os ng Ds Do A Df nf rk₂ Ds₂ neg'
    obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift, obT⟩ :=
      lev (d + 1 + 1) (J + 1)
    refine ⟨Bk + K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10, fun m hm T R er run => ?_⟩
    have hk := runK m (by omega)
    rw [upd5_del _ hk.1 hmd] at run
    obtain ⟨T₂, R₂, er₂, run₂, sT, sR⟩ := g_del_static_coreUO pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tX
      sX gs ok' nr₂ na' hkey hsf hKP hmd HR' (J := J) (by omega) hB (by omega) run
    exact ⟨T₂, R₂, er₂, by rw [upd5_del _ hk.2 hmd]; exact run₂, sT, sR⟩
  · obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_put_setup cn rn [.map (rmDyn X), Dy]
    obtain ⟨tS, -⟩ := arrows_static_tda cn mt (d + 1) hS cS (hx _ (by simp))
    obtain ⟨tD, shD⟩ := arrows_static_tda cn mt (d + 1) hDy cDy (hx _ (by simp))
    obtain ⟨K₀, pl⟩ := pkL (d + 1)
    obtain ⟨J₁, hB₁⟩ := part_boundUO (.map (rmDyn X)) rk Os ng Ds Do A Df nf rk₂ Ds₂ neg'
    obtain ⟨J₂, hB₂⟩ := part_boundUO Dy rk Os ng Ds Do A Df nf rk₂ Ds₂ neg'
    obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, cg, ops, lift, obT⟩ :=
      lev (d + 1 + 1) (J₁ + J₂ + 1)
    refine ⟨Bk + K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10, fun m hm T R er run => ?_⟩
    have hk := runK m (by omega)
    rw [upd5_del _ hk.1 hmd] at run
    obtain ⟨T₂, R₂, er₂, run₂, sT, sR⟩ := g_del_grad_coreUO pl sp sp' up tr mapC mono inF sub ops lift obT fT fN cg
      (fun h u => unf h u) hD tS tD shD gs ok' nr₂ na' hkey hsf hKP hmd HR' (J := J₁ + J₂) (by omega)
      (part_bound_monoUO (by omega) hB₁) (part_bound_monoUO (by omega) hB₂) (by omega) run
    exact ⟨T₂, R₂, er₂, by rw [upd5_del _ hk.2 hmd]; exact run₂, sT, sR⟩

/-- `map_delete_upper_key` for every recursive group. -/
theorem g_delete_upper_keyUO {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key : Term} (cm : Canonical map) (ck : Canonical key)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∀ md, Mode md → ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key (.atom "delete") (.atom md) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update/5» (D m) map (upper key) (.atom "delete") (.atom md)
          (.atom "true") = .ok (.tuple #[T₂, R₂, er₂]) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) T T₂ = .ok (.atom "true") ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨B₁, h₁⟩ := g_delete_upper_key_mdUO cn rn d cm ck hG hGk (md := "force") (Or.inl rfl)
  obtain ⟨B₂, h₂⟩ := g_delete_upper_key_mdUO cn rn d cm ck hG hGk (md := "keep") (Or.inr (Or.inl rfl))
  obtain ⟨B₃, h₃⟩ := g_delete_upper_key_mdUO cn rn d cm ck hG hGk (md := "reject") (Or.inr (Or.inr rfl))
  refine ⟨B₁ + B₂ + B₃, fun m hm md hmd T R er run => ?_⟩
  rcases hmd with rfl | rfl | rfl
  · exact h₁ m (by omega) run
  · exact h₂ m (by omega) run
  · exact h₃ m (by omega) run

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-- The bounds of the levels of a part: of the static split of the shapes, of the split's existence and old values. -/
def PartBoundPR (Z : Term) (rk Os : List String) (ng : Term) (Ds Do : List String) (A Df : List String) (nf : Term)
    (J : Nat) : Prop :=
  ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
    ((∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) nf b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) A.length Df.length R.length ≤ J) ∧
    ((∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) ng b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) (rk ++ Os).length (Ds ++ Do).length R.length ≤ J) ∧
    ((∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) ng b = .ok (Term.list R)) →
      2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds.length + Do.length + rk.length + R.length +
        Os.length ≤ J)

/-- The levels of a part are bounded. -/
theorem part_boundPR (Z : Term) (rk Os : List String) (ng : Term) (Ds Do A Df : List String) (nf : Term) :
    ∃ J, PartBoundPR Z rk Os ng Ds Do A Df nf J := by
  cases hb : mapLookup (fieldsGU Z) (.atom "map") with
  | none => exact ⟨0, fun b R h => by rw [hb] at h; cases h⟩
  | some b =>
    obtain ⟨C₁, h₁⟩ := keys_lenUO b nf
    obtain ⟨C₃, h₃⟩ := keys_lenUO b ng
    refine ⟨updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) A.length Df.length C₁ +
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) (rk ++ Os).length (Ds ++ Do).length C₃ +
      (2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds.length + Do.length + rk.length + C₃ + Os.length),
      fun b' R h => ?_⟩
    rw [hb] at h
    obtain rfl := Option.some.inj h
    refine ⟨fun hR => ?_, fun hR => ?_, fun hR => ?_⟩
    · have := h₁ R hR; unfold updBoundBW at *; omega
    · have := h₃ R hR; unfold updBoundBW at *; omega
    · have := h₃ R hR; omega

theorem part_bound_monoPR {Z : Term} {rk Os : List String} {ng : Term} {Ds Do A Df : List String} {nf : Term}
    {J J' : Nat} (le : J ≤ J') (h : PartBoundPR Z rk Os ng Ds Do A Df nf J) :
    PartBoundPR Z rk Os ng Ds Do A Df nf J' :=
  fun b R hb => let ⟨a, c, e⟩ := h b R hb
    ⟨fun x => Nat.le_trans (a x) le, fun x => Nat.le_trans (c x) le, fun x => Nat.le_trans (e x) le⟩

/-- The static split of the `DRS` parameters of a static split of the shapes. -/
theorem drs_okPR {A Df : List String} {nf : Term} (hsf : SFormUK A nf Df) {rs A' : List String}
    (hp : (nf = .atom "nil" ∧ rs = A ∧ A' = []) ∨ (∃ N, nf = .map N ∧ rs = [] ∧ A' = A)) :
    SplitOk (rs.map Term.atom) nf (Df.map Term.atom) ∧ ∀ N, nf = .map N → rs = [] := by
  rcases hsf with ⟨rfl, ok⟩ | ⟨N, rfl, ok, -, -⟩
  · rcases hp with ⟨-, rfl, -⟩ | ⟨N, e, -⟩
    · exact ⟨ok, fun N e => by cases e⟩
    · cases e
  · rcases hp with ⟨e, -⟩ | ⟨N', e, rfl, -⟩
    · cases e
    · exact ⟨ok, fun _ _ => rfl⟩

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs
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
variable (cg : ∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A))
  (unf : ∀ {a} {A : List (Term × Term)}, TDA Nd L N (n + 1) a → (∀ m, 3 ≤ m → Unf (D m) a A) →
    TDA Nd L N (n + 1) (.map A))
include cg unf

omit cg unf sp sp' up tr mapC mono ops lift obT fT fN in
/-- The map field of a part is a field over `Ty`. -/
theorem mfield_tyPR {Z b : Term} (hZ : TDA Nd L N (n + 1) Z) (hb : MFieldOfKG Z b) : MField Ty b := by
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  rcases hb with ⟨rfl, rfl⟩ | ⟨B, rfl, hb⟩
  · exact Or.inl ⟨61102469, rfl⟩
  · have sX : DescrT Nd L N n B := tda_succ_fields pl.pk.gc.shape hZ
    exact OField.mono (ok := MLit (TDA Nd L N n)) (fun _ h => MLit.mono (E := TDA Nd L N n) (E' := Ty)
      (fun _ h => subB h) h) (fieldC_map (sX.fields "map" b hb))

omit cg unf pl sp sp' up mapC mono ops obT fT fN in
/-- Inclusions of parts as inclusions over `Tp`. -/
theorem tsubPR {a b : Term} (ta : TDA Nd L N (n + 1) a) (tb : TDA Nd L N (n + 1) b)
    (h : GSub Nd L N (n + 1) a b) : TSub Nd Tp a b := fun w hw =>
  (tr (sub (inF tb)) w).mp ((lift tb w).mp (h w ((lift ta w).mpr ((tr (sub (inF ta)) w).mpr hw))))

omit cg unf mapC mono ops obT fT fN in
/-- The maps of an included part are maps of the other. -/
theorem mofPR {Z₁ Z₂ : Term} (t₁ : TDA Nd L N (n + 1) Z₁) (t₂ : TDA Nd L N (n + 1) Z₂)
    (sh₂ : Z₂ = .atom "term" ∨ ∃ B, Z₂ = .map B ∧ mapLookup B (.atom "dynamic") = none)
    (h : GSub Nd L N (n + 1) Z₁ Z₂) : ∀ u, MOfUK Nd Ty Z₁ u → MOfUK Nd Ty Z₂ u := by
  intro u ⟨b₁, hb₁, hu⟩
  have ts := tsubPR tr inF sub lift t₁ t₂ h
  have fb₁ := mfield_tyPR pl inF sub t₁ hb₁
  obtain ⟨b₂, hb₂⟩ := mfield_existsPA sp sp' up tr hb₁ fb₁ ts (sh₂.imp id fun ⟨B, e, _⟩ => ⟨B, e⟩) hu
  exact ⟨b₂, hb₂, mfield_subPA sp sp' up tr hb₁ hb₂ fb₁ (mfield_tyPR pl inF sub t₂ hb₂) ts u hu⟩

end
end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-- The `DRS` parameters of a static split of the shapes. -/
theorem drs_paramsPR {A Df : List String} {nf : Term} (hsf : SFormUK A nf Df) :
    ∃ rs A' : List String, (nf = .atom "nil" ∧ rs = A ∧ A' = []) ∨ (∃ N, nf = .map N ∧ rs = [] ∧ A' = A) := by
  rcases hsf with ⟨rfl, -⟩ | ⟨N, rfl, -⟩
  · exact ⟨A, [], Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨[], A, Or.inr ⟨N, rfl, rfl, rfl⟩⟩

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs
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

omit fT fN in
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
  obtain ⟨ob, -, -, -, resp⟩ := fetch_base pl sp sp' up tr mapC inF sub (fun i hi => ops [] i hi) lift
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
      fun he v => lift_down lift he v) (tda_term n) cI cD).mono (by omega)
  have jsem : ElemDisjSem (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) GW (TDen Nd Ty) (· = []) :=
    ElemDisjSem.mono (ElemDisjSem.congrDen (ElemDisjSem.restrict pl.pk.ex.2.1 fun h => tda_mono (Nat.le_succ n) h)
      fun he v => lift_down lift he v) (by omega)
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
  obtain ⟨R₀, rR₀, -, -⟩ := neg_keys_split (den := TDen Nd Ty) ob fb gs.ok
  have hM₀ := hM R₀ rR₀
  rcases gvf_staticUO ob' mz obT' mono inB sub ops' resp esem jops jsem (n := k + 4) (by omega) hmd gs st hb fb
      fld (fun R hR => by have := hM R hR; omega)
      (fun lines hl hc bd a => by
        obtain ⟨ba, Fo, rb, hF, sF⟩ := hkL k rfl lines hl (by omega) bd a
        exact ⟨ba, Fo, rb, fv_lvl mono hc hF, sF⟩) res run with
    ⟨rfl, nm⟩ | ⟨T, Y, el, f, e, ⟨w₀, hw₀⟩, hT, sT, fT'⟩
  · exact Or.inl ⟨rfl, fun w => by rw [← cv fb]; exact nm w⟩
  · rw [cvF] at fT'
    exact Or.inr ⟨T, Y, el, f, e, ⟨w₀, by rw [← cv fb]; exact hw₀⟩, hT,
      fun x => (sT x).trans (by simp only [cv fb]), fT'⟩

omit fT fN in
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
    rcases g_static_old_updUP pl sp sp' up tr mapC mono inF sub ops lift obT hb fb gs fld hmd st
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

end
end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-- The parts of a map type of the laws: a static map type, or a gradual one whose static part is empty or a static
type of the group and whose dynamic part is a static type of the group. -/
def MPartsUP (node : Term) (d : Nat) (X : List (Term × Term)) : Prop :=
  (mapLookup X (.atom "dynamic") = none ∧ Canonical (.map X) ∧
    «arrows_static?/2» (.map X) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")) ∨
  ∃ Dy, mapLookup X (.atom "dynamic") = some Dy ∧ Canonical (.map (rmDyn X)) ∧
    (rmDyn X = [] ∨
      «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")) ∧
    Canonical Dy ∧ «arrows_static?/2» Dy (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")

end Elixir.STTDescrProofsTest.Nest
