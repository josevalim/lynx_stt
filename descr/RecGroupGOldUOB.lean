module

public import Erlang.program
public import RecGroupGOldUOA
public import RecGroupGUpdUKG

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Deleting at a static split, on a static type of a group, from the levels (`g_static_del_exactUO`,
`g_type_del_exactUO`): the run exists, and the maps of the result are exactly those of the static splits the split
selects, with its map field at a level. -/

theorem MapsYL.congrUO {V : Type} {E Ty : Term → Prop} {den : Term → V → Prop} {Y : Term} {S S' : MW V → Prop}
    (h : MapsYL E Ty den Y S) (hS : ∀ w, S w ↔ S' w) : MapsYL E Ty den Y S' := by
  rcases h with ⟨e, n⟩ | ⟨r, e, fr, sr⟩
  · exact Or.inl ⟨e, fun w hw => n w ((hS w).mpr hw)⟩
  · exact Or.inr ⟨r, e, fr, fun w => (sr w).trans (hS w)⟩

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
          obtain ⟨T, Y, er, f, run, Dm, mDm, hY⟩ := upd_dnf_nil_delUK ob' mz obT' mono sub fT fN opsA inB cv subcB
            (n := k + 4) (by omega) hmd st b lines hl hne rk Ds hDs hna (by
              refine Nat.le_trans (updLvlBW_le (fun Ln mL => (hl Ln mL).1) hc _ _ _) (Nat.le_trans ?_ (hMk R₀ rR₀))
              rw [kkR 0 (fun _ => rfl) (fun N' e => by cases e)]; unfold updBoundBW; omega)
          refine ⟨T, Y, er, f, run, hY.congrUO fun w => ⟨fun hw => ?_, back mDm w⟩⟩
          exact ⟨rk, Ds, Dm, .atom "nil", ok, fun N' e => (by cases e), fun κ h => h, mDm, hw⟩
        · obtain rfl := nr N' rfl
          obtain ⟨-, ks, hR, hks, lnKS⟩ := hneg N' rfl
          have hat : "atom" ∈ Ds := by
            obtain ⟨s, ms, e⟩ := List.mem_map.mp (ok.hatom.mpr ⟨N', rfl⟩); cases e; exact ms
          obtain ⟨T, Y, er, f, run, Dm, mDm, hY⟩ := upd_dnf_negreq_delUK ob' mz obT' mono sub fT fN opsA inB cv subcB
            (n := k + 4) (by omega) hmd st b fb lines hl hne sbd N' (hNa N' rfl) ks hR hks lnKS [] (by simp) Ds hDs
            hat (by
              refine Nat.le_trans (updLvlBW_le (fun Ln mL => (hl Ln mL).1) hc _ _ _) (Nat.le_trans ?_ (hMk R₀ rR₀))
              rw [kkR ks.length (fun e => by cases e) (fun N'' e R hR' => by
                cases e
                have := list_inj (Except.ok.inj (hR'.symm.trans hR))
                rw [this]; simp)]; unfold updBoundBW; omega)
          refine ⟨T, Y, er, f, run, hY.congrUO fun w => ⟨fun hw => ?_, fun hw => Or.inl (back mDm w hw)⟩⟩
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
      (.tuple #[.map [], boolAtom Bool.true]) (fun R hR => by have := hM R hR; omega)
      (fun lines hl hc bd a => by
        obtain ⟨ba, Fo, rb, hF, sF⟩ := dg_hk_del ob' mz obT' mono inB subB sub ops' cv resp (n := k + 4 + 2) (by omega)
          hmd lines hl (by omega) bd a
        exact ⟨ba, Fo, rb, dg_fv_le mono hc hF, sF⟩) res run with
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
    rcases g_static_old_delUO pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb fb gs hmd st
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
