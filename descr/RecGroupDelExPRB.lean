module

public import Erlang.program
public import RecGroupDelExPRA

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Deleting at the split of a gradual key type runs on every static map type of a group (`g_static_gs_exPR`): the
run at the static split requiring its atoms and kinds runs over the levels, and the one at the split follows it. -/

/-- `map_update_named_key/5` runs only with a boolean build flag. -/
theorem nk_bo_boolPR {d : Dispatcher} {dnf key op bo ov r : Term}
    (h : Elixir.Module.Types.Descr.«map_update_named_key/5» d dnf key op bo ov = .ok r) : ∃ b : Bool, bo = boolAtom b := by
  unfold Elixir.Module.Types.Descr.«map_update_named_key/5» at h
  split at h
  · exact ⟨Bool.false, rfl⟩
  · exact ⟨Bool.true, rfl⟩
  · exact ⟨Bool.true, rfl⟩
  · cases h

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

/-- `map_update_static/5` deleting at the split of a gradual key type runs on a map whose map field is a field of the
group. -/
theorem g_static_gs_exPR {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b)
    (fb : MField (TDA Nd L N n) b) {rk Os : List String} {ng : Term} {Ds Do : List String}
    (gs : GSplit rk Os ng Ds Do) {md : String} (hmd : Mode md) {M' : Nat} (hM' : M' < M)
    (hMk : ∀ R, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) ng b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) (rk ++ Os).length (Ds ++ Do).length R.length ≤ M')
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Bool) :
    ∃ res, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map X) (gsT rk Os ng Ds Do)
      (cOp (.map []) Bool.true md) (.atom "true") (boolAtom st) = .ok res := by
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
  have cv : ∀ {x}, MField (TDA Nd L N n) x → ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) x w = denMF Ty (TDen Nd Ty) x w :=
    fun fx w => denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N n) K₀).mono (by omega)) fx w
  have opsA : ∀ S i, i < M' → OptAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => (ops S i (by omega)).restrict id id id (by omega)
  have opsU : ∀ S i, i < M' → OptUAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => ⟨fun ha hb => let ⟨c, hc, run, sem⟩ := (opsA S i hi).opt_unionU ha hb
      ⟨c, hc, fun m hm => run m (by omega), sem⟩⟩
  have subcB : ∀ {a b}, TDA Nd L N n a → TDA Nd L N n b → (∀ v, TDen Nd Ty a v → TDen Nd Ty b v) →
      ∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kb ≤ m →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true") := by
    intro a b ha hb incl m hm
    rw [sub2_eq, g_sub3T sp (subB ha) (subB hb) (by omega), bp_true.mpr (show TSub Nd Ty a b from incl)]
    rfl
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
  have hDs : ∀ s ∈ Ds ++ Do, s ∈ domainKinds := fun s ms => by
    obtain ⟨s', ms', e⟩ := gs.ok.hds _ (List.mem_map_of_mem ms); cases e; exact ms'
  have hD : ∀ d ∈ Ds.map Term.atom ++ Do.map Term.atom, ∃ s, d = .atom s := fun d md' => by
    rcases List.mem_append.mp md' with md' | md' <;> obtain ⟨s, -, rfl⟩ := List.mem_map.mp md' <;> exact ⟨s, rfl⟩
  obtain ⟨R₀, rR₀, -, -⟩ := neg_keys_splitU (den := TDen Nd Ty) ob fb gs.ok
  have kkR : ∀ kk : Nat, (ng = .atom "nil" → kk = 0) → (∀ N', ng = .map N' → ∀ R : List Term,
      Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (k + 4 + 6)) (.map N') b = .ok (Term.list R) →
        kk = R.length) → kk = R₀.length := by
    intro kk h0 hR
    rcases gs.ok.hneg with e | ⟨N', e⟩
    · subst e; rw [h0 rfl]
      have := rR₀ 0
      simp [Elixir.Module.Types.Descr.«map_keys_from_negated_set/2»] at this
      cases R₀ with
      | nil => rfl
      | cons _ _ => simp [Term.list] at this
    · subst e; exact hR N' rfl R₀ (rR₀ (k + 9))
  -- The named keys read the old fields of the lines with boolean flags.
  have hk : ∀ lines : List Term, (∀ Ln ∈ lines, MLine (TDA Nd L N n) Ln ∧ ∃ w, InMLine (TDen Nd Ty) Ln w) →
      2 * fcost lines ≤ M' → ∀ (bo : Term) (a : String) (r : Term),
      Elixir.Module.Types.Descr.«map_update_named_key/5» (D (k + 8 + 1)) (Term.list lines) (.atom a)
        (.tuple #[.tuple #[.atom "constant", .tuple #[.map [], .atom "true"]], .atom md]) bo (.atom "true") =
        .ok r → ∃ (ba : List Term) (t : Term) (o : Bool), r = .tuple #[Term.list ba, .tuple #[t, boolAtom o]] := by
    intro lines hl hc bo a r h
    obtain ⟨bd, rfl⟩ := nk_bo_boolPR h
    obtain ⟨ba, Fo, rb, hF, -⟩ := dg_hk_del ob' mz obT' mono inB subB sub opsU cv resp (n := k + 4 + 2) (by omega)
      hmd lines hl hc bd a
    rw [show k + 8 + 1 = k + 4 + 2 + 3 by omega, rb] at h
    obtain ⟨t, o, rfl, -⟩ := hF
    cases h
    exact ⟨ba, t, o, rfl⟩
  obtain ⟨res', rs', -⟩ := upd_staticGBW ob' esem jops jsem
      (Q := fun _ _ => True) (s := gsT rk Os ng Ds Do) (op := cOp (.map []) Bool.true md) (f₁ := .atom "true")
      (f₂ := boolAtom st) gs.na (n := k + 4) (by omega) hb fb (fun lines hl hne hc inB' hneg => by
        have sbd : ∀ w, denMF Ty (TDen Nd Ty) b w = Bool.true ↔ ∃ L ∈ lines, InMLine (TDen Nd Ty) L w :=
          fun w => by rw [← cv fb w]; exact inB' w
        have hc2 : 2 * fcost lines ≤ M' := by
          have := hMk R₀ rR₀; unfold updBoundBW at this; omega
        rcases gs.ok.hneg with rfl | ⟨N', rfl⟩
        · have hna : "atom" ∉ Ds ++ Do := fun mm => by
            obtain ⟨N', e⟩ := gs.ok.hatom.mp (List.mem_map_of_mem mm); cases e
          obtain ⟨T, Y, er, f, run, -⟩ := upd_dnf_nil_delUK ob' mz obT' mono sub fT fN opsA inB cv subcB
            (n := k + 4) (by omega) hmd st b lines hl hne (rk ++ Os) (Ds ++ Do) hDs hna (by
              refine Nat.le_trans (updLvlBW_le (fun Ln mL => (hl Ln mL).1) hc _ _ _) (Nat.le_trans ?_ (hMk R₀ rR₀))
              rw [kkR 0 (fun _ => rfl) (fun N' e => by cases e)]; unfold updBoundBW; omega)
          simp only [splitT, List.map_append] at run
          obtain ⟨T', Y', er', f', run'⟩ := dnf_nil_exPR (k + 8) b (Term.list lines) rk Os _ _ hD _ md hmd st
            (hk lines hl hc2) run
          exact ⟨T', Y', er', f', run', trivial⟩
        · obtain rfl := gs.os N' rfl
          have hat : "atom" ∈ Ds ++ Do := by
            obtain ⟨s, ms, e⟩ := List.mem_map.mp (gs.ok.hatom.mpr ⟨N', rfl⟩); cases e; exact ms
          obtain ⟨-, ks', hR', hks', lnKS⟩ := hneg N' rfl
          obtain ⟨T, Y, er, f, run, -⟩ := upd_dnf_negreq_delUK ob' mz obT' mono sub fT fN opsA inB cv subcB
            (n := k + 4) (by omega) hmd st b fb lines hl hne sbd N' (gs.na N' rfl) ks' hR' hks' lnKS rk (gs.rk N' rfl)
            (Ds ++ Do) hDs hat (by
              refine Nat.le_trans (updLvlBW_le (fun Ln mL => (hl Ln mL).1) hc _ _ _) (Nat.le_trans ?_ (hMk R₀ rR₀))
              rw [kkR ks'.length (fun e => by cases e) (fun N'' e R hR'' => by
                cases e
                have := list_inj (Except.ok.inj (hR''.symm.trans hR'))
                rw [this]; simp)]; simp only [List.append_nil]; unfold updBoundBW; omega)
          simp only [splitT, List.map_append] at run
          obtain ⟨T', Y', er', f', run'⟩ := dnf_neg_exPR (k + 8) b (Term.list lines) rk N' _ _ hD _ md hmd st
            (hk lines hl hc2) ks' hR' run
          exact ⟨T', Y', er', f', run', trivial⟩)
  exact ⟨res', rs'⟩

end

end Elixir.STTDescrProofsTest.Nest
