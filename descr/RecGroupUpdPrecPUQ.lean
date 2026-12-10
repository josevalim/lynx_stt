module

public import Erlang.program
public import RecGroupDelExPRH
public import RecGroupUpdUKeyUP

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Keeping or rejecting a static value at the split of a gradual key type runs on every static map type of a group
(`g_static_gs_krPU`): from the run at the static split requiring its atoms and kinds, for either static flag. -/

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
theorem g_static_gs_krPU {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b)
    (fb : MField (TDA Nd L N n) b) {rk Os : List String} {ng : Term} {Ds Do : List String}
    (gs : GSplit rk Os ng Ds Do) {v : Term} (hv : TDA Nd L N n v) (vne : ∃ x, TDen Nd Ty v x)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) (keep : Bool) {M' : Nat}
    (hM' : M' < M)
    (hMk : ∀ R, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) ng b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) (rk ++ Os).length (Ds ++ Do).length R.length ≤ M')
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Bool) :
    ∃ res, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map X) (gsT rk Os ng Ds Do)
      (cOp v Bool.false (modeS keep)) (.atom "true") (boolAtom st) = .ok res := by
  have hmd := mode_modeS keep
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
  have vne' : ∃ x, TDen Nd Ty v x := vne
  have hk : ∀ lines : List Term, (∀ Ln ∈ lines, MLine (TDA Nd L N n) Ln ∧ ∃ w, InMLine (TDen Nd Ty) Ln w) →
      2 * fcost lines ≤ M' → ∀ (bo : Term) (a : String) (r : Term),
      Elixir.Module.Types.Descr.«map_update_named_key/5» (D (k + 8 + 1)) (Term.list lines) (.atom a)
        (.tuple #[.tuple #[.atom "constant", .tuple #[v, boolAtom Bool.false]], .atom (modeS keep)]) bo (.atom "true") =
        .ok r → ∃ (ba : List Term) (t : Term) (o : Bool), r = .tuple #[Term.list ba, .tuple #[t, boolAtom o]] := by
    intro lines hl hc bo a r h
    obtain ⟨bd, rfl⟩ := nk_bo_boolPR h
    obtain ⟨ba, Fo, rb, hF, -⟩ := hk_valUG ob' mz obT' mono sub opsA inB cv (n := k + 4 + 2) (by omega)
      (tda_mono (Nat.le_refl _) hv) vne' keep lines hl hc bd a
    have rb' : Elixir.Module.Types.Descr.«map_update_named_key/5» (D (k + 8 + 1)) (Term.list lines) (.atom a)
        (.tuple #[.tuple #[.atom "constant", .tuple #[v, boolAtom Bool.false]], .atom (modeS keep)]) (boolAtom bd)
          (.atom "true") = .ok (.tuple #[Term.list ba, Fo]) := by
      rw [show k + 8 + 1 = k + 4 + 2 + 3 by omega]; cases keep <;> exact rb
    rw [rb'] at h
    obtain ⟨t, o, rfl, -⟩ := hF
    cases h
    exact ⟨ba, t, o, rfl⟩
  obtain ⟨res', rs', -⟩ := upd_staticGBW ob' esem jops jsem
      (Q := fun _ _ => True) (s := gsT rk Os ng Ds Do) (op := cOp v Bool.false (modeS keep)) (f₁ := .atom "true")
      (f₂ := .atom "true") gs.na (n := k + 4) (by omega) hb fb (fun lines hl hne hc inB' hneg => by
        have sbd : ∀ w, denMF Ty (TDen Nd Ty) b w = Bool.true ↔ ∃ L ∈ lines, InMLine (TDen Nd Ty) L w :=
          fun w => by rw [← cv fb w]; exact inB' w
        have hc2 : 2 * fcost lines ≤ M' := by
          have := hMk R₀ rR₀; unfold updBoundBW at this; omega
        rcases gs.ok.hneg with rfl | ⟨N', rfl⟩
        · have hna : "atom" ∉ Ds ++ Do := fun mm => by
            obtain ⟨N', e⟩ := gs.ok.hatom.mp (List.mem_map_of_mem mm); cases e
          have okN : SplitOk ((rk ++ Os).map Term.atom) (.atom "nil") ((Ds ++ Do).map Term.atom) :=
            ⟨fun r mr => by obtain ⟨s, -, rfl⟩ := List.mem_map.mp mr; exact ⟨s, rfl⟩, Or.inl rfl, gs.ok.hds,
              gs.ok.hatom⟩
          obtain ⟨T, Y, er, f, run, -⟩ := upd_dnf_krUK ob' mz obT' mono sub fT fN opsA inB cv subcB
            (n := k + 4) (by omega) (tda_mono (Nat.le_refl _) hv) (sv.imp id fun ⟨Z, e, _⟩ => ⟨Z, e⟩) vne' keep b fb
            lines hl hne sbd okN (fun N' e => by cases e) (fun N' e => by cases e) (by
              intro kk h0 _
              refine Nat.le_trans (updLvlBW_le (fun Ln mL => (hl Ln mL).1) hc _ _ _) (Nat.le_trans ?_ (hMk R₀ rR₀))
              rw [h0 rfl, kkR 0 (fun _ => rfl) (fun N' e => by cases e)]; unfold updBoundBW; omega)
          rw [keepOp_cOp] at run
          simp only [splitT, List.map_append] at run
          obtain ⟨T', Y', er', f', run'⟩ := dnf_nil_exPR (k + 8) b (Term.list lines) rk Os _ _ hD _ (modeS keep) hmd
            Bool.true (hk lines hl hc2) run
          exact ⟨T', Y', er', f', run', trivial⟩
        · obtain rfl := gs.os N' rfl
          have hat : "atom" ∈ Ds ++ Do := by
            obtain ⟨s, ms, e⟩ := List.mem_map.mp (gs.ok.hatom.mpr ⟨N', rfl⟩); cases e; exact ms
          obtain ⟨-, ks', hR', hks', lnKS⟩ := hneg N' rfl
          obtain ⟨T, Y, er, f, run, -⟩ := upd_dnf_negreqUK ob' mz obT' mono sub fT fN opsA inB cv subcB
            (n := k + 4) (by omega) (tda_mono (Nat.le_refl _) hv) (sv.imp id fun ⟨Z, e, _⟩ => ⟨Z, e⟩) vne' keep b fb
            lines hl hne sbd N' (gs.na N' rfl) ks' hR' hks' lnKS rk (gs.rk N' rfl)
            (Ds ++ Do) hDs hat (by
              refine Nat.le_trans (updLvlBW_le (fun Ln mL => (hl Ln mL).1) hc _ _ _) (Nat.le_trans ?_ (hMk R₀ rR₀))
              rw [kkR ks'.length (fun e => by cases e) (fun N'' e R hR'' => by
                cases e
                have := list_inj (Except.ok.inj (hR''.symm.trans hR'))
                rw [this]; simp)]; simp only [List.append_nil]; unfold updBoundBW; omega)
          rw [keepOp_cOp] at run
          simp only [splitT, List.map_append] at run
          obtain ⟨T', Y', er', f', run'⟩ := dnf_neg_exPR (k + 8) b (Term.list lines) rk N' _ _ hD _ (modeS keep) hmd
            Bool.true (hk lines hl hc2) ks' hR' run
          exact ⟨T', Y', er', f', run', trivial⟩)
  cases st
  · obtain ⟨r₂, h₂, -⟩ := static_st_exUP (k + 8) (.map X) _ _ _ _ _ _ hmd rs'
    exact ⟨r₂, h₂⟩
  · exact ⟨res', rs'⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The maps of keeping or rejecting at the split of a gradual key type, exactly (`g_static_krsPU`): those `KRS`
gives of the static split of the shapes related to it, over the maps of the field. -/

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

/-- `map_update_static/5` keeping or rejecting at a split related to a static split of the shapes, on a map whose
map field is a field of the group: when the field holds maps, the maps of the result are exactly those `KRS` gives. -/
theorem g_static_krsPU {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b)
    (fb : MField (TDA Nd L N n) b) {A Ds : List String} {neg : Term} (hsf : SFormUK A neg Ds) {rs A' : List String}
    (hp : (neg = .atom "nil" ∧ rs = A ∧ A' = []) ∨ (∃ N, neg = .map N ∧ rs = [] ∧ A' = A)) {v : Term} (hv : TDA Nd L N n v)
    (vne : ∃ x, TDen Nd Ty v x) (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (keep : Bool) {M' : Nat} (hM' : M' < M)
    (hMk : ∀ R, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) A.length Ds.length R.length ≤ M')
    {s : Term} (HR : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf s (keepOp v keep) (.atom "true") st₁ =
        .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) neg (Ds.map Term.atom)) (keepOp v keep) (.atom "true") st₂ = .ok r₂ → RelB r₁ r₂)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Term) {T Y er f : Term}
    (h : Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map X) s (keepOp v keep) (.atom "true") st =
      .ok (.tuple #[T, Y, er, f])) :
    (∃ w, denMF Ty (TDen Nd Ty) b w = Bool.true) → MapsYL (F M') Ty (TDen Nd Ty) Y
      (KRS (TDen Nd Ty) (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) rs neg Ds A' v keep) := by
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
  have sv' : v = .atom "term" ∨ ∃ Z, v = .map Z := sv.imp id fun ⟨Z, e, _⟩ => ⟨Z, e⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
  obtain ⟨rs₀, ok₀⟩ : ∃ rs₀ : List Term, SplitOk rs₀ neg (Ds.map Term.atom) := by
    rcases hsf with ⟨-, ok⟩ | ⟨N', -, ok, -, -⟩
    · exact ⟨_, ok⟩
    · exact ⟨_, ok⟩
  obtain ⟨R₀, rR₀, -, -⟩ := neg_keys_splitU (den := TDen Nd Ty) ob fb ok₀
  have hNa : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s := by
    intro N' e
    rcases hsf with ⟨e', -⟩ | ⟨N'', e', -, na, -⟩
    · rw [e] at e'; cases e'
    · rw [e] at e'; cases e'; exact na
  have kkR : ∀ kk : Nat, (neg = .atom "nil" → kk = 0) → (∀ N', neg = .map N' → ∀ R : List Term,
      Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (k + 4 + 6)) (.map N') b = .ok (Term.list R) →
        kk = R.length) → kk = R₀.length := by
    intro kk h0 hR
    rcases ok₀.hneg with e | ⟨N', e⟩
    · subst e; rw [h0 rfl]
      have := rR₀ 0
      simp [Elixir.Module.Types.Descr.«map_keys_from_negated_set/2»] at this
      cases R₀ with
      | nil => rfl
      | cons _ _ => simp [Term.list] at this
    · subst e; exact hR N' rfl R₀ (rR₀ (k + 9))
  have cvF : (fun u => denMF (TDA Nd L N n) (TDen Nd Ty) b u = Bool.true) =
      (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) := funext fun u => by rw [cv fb u]
  obtain ⟨res', rs', hres⟩ := upd_staticGBW ob' esem jops jsem
      (Q := fun Mx Y => MapsYL (F M') Ty (TDen Nd Ty) Y (KRS (TDen Nd Ty) Mx rs neg Ds A' v keep))
      (s := splitT (A.map Term.atom) neg (Ds.map Term.atom)) (op := keepOp v keep) (f₁ := .atom "true")
      (f₂ := .atom "true") hNa (n := k + 4) (by omega) hb fb (fun lines hl hne hc inB' hneg => by
        have vneL : ∃ x, TDen Nd Ty v x := vne
        have sbd : ∀ w, denMF Ty (TDen Nd Ty) b w = Bool.true ↔ ∃ L ∈ lines, InMLine (TDen Nd Ty) L w :=
          fun w => by rw [← cv fb w]; exact inB' w
        rcases hsf with ⟨rfl, ok⟩ | ⟨N', rfl, ok, na, hA⟩
        · have hDs : ∀ s ∈ Ds, s ∈ domainKinds := fun s ms => by
            obtain ⟨s', ms', e⟩ := ok.hds _ (List.mem_map_of_mem ms); cases e; exact ms'
          have hna : "atom" ∉ Ds := fun mm => by
            obtain ⟨N', e⟩ := ok.hatom.mp (List.mem_map_of_mem mm); cases e
          obtain ⟨T, Y, er, f, run, Dm, mDm, hY⟩ := upd_dnf_nilUK ob' mz obT' mono sub fT fN opsA inB cv subcB
            (n := k + 4) (by omega) hv sv' vne keep b lines hl hne A Ds hDs hna (by
              refine Nat.le_trans (updLvlBW_le (fun Ln mL => (hl Ln mL).1) hc _ _ _) (Nat.le_trans ?_ (hMk R₀ rR₀))
              rw [kkR 0 (fun _ => rfl) (fun N' e => by cases e)]; unfold updBoundBW; omega)
          obtain ⟨rfl, rfl⟩ : rs = A ∧ A' = [] := by
            rcases hp with ⟨-, h⟩ | ⟨N', e, -⟩
            · exact h
            · cases e
          refine ⟨T, Y, er, f, run, MapsYL.congrUO hY fun w => ⟨fun h => ⟨Dm, mDm, Or.inl h⟩, ?_⟩⟩
          rintro ⟨Dm', mDm', h | ⟨a, ma, -⟩⟩
          · exact upd_mono (fun u h => h) (fun x h => h) vneL ok ok (fun N' e => by cases e) (fun κ h => h) mDm'
              mDm h
          · simp at ma
        · obtain ⟨-, ks, hR, hks, lnKS⟩ := hneg N' rfl
          have hDs : ∀ s ∈ Ds, s ∈ domainKinds := fun s ms => by
            obtain ⟨s', ms', e⟩ := ok.hds _ (List.mem_map_of_mem ms); cases e; exact ms'
          have hat : "atom" ∈ Ds := by
            obtain ⟨s, ms, e⟩ := List.mem_map.mp (ok.hatom.mpr ⟨N', rfl⟩); cases e; exact ms
          obtain ⟨T, Y, er, f, run, Dm, mDm, hY⟩ := upd_dnf_negreqUK ob' mz obT' mono sub fT fN opsA inB cv subcB
            (n := k + 4) (by omega) hv sv' vne keep b fb lines hl hne sbd N' na ks hR hks lnKS A hA Ds hDs hat (by
              refine Nat.le_trans (updLvlBW_le (fun Ln mL => (hl Ln mL).1) hc _ _ _) (Nat.le_trans ?_ (hMk R₀ rR₀))
              rw [kkR ks.length (fun e => by cases e) (fun N'' e R hR' => by
                cases e
                have := list_inj (Except.ok.inj (hR'.symm.trans hR))
                rw [this]; simp)]; unfold updBoundBW; omega)
          obtain ⟨rfl, rfl⟩ : rs = [] ∧ A' = A := by
            rcases hp with ⟨e, -⟩ | ⟨N'', e, h⟩
            · cases e
            · exact h
          refine ⟨T, Y, er, f, run, MapsYL.congrUO hY fun w => ⟨fun h => ⟨Dm, mDm, h⟩, ?_⟩⟩
          rintro ⟨Dm', mDm', h | h⟩
          · exact Or.inl (upd_mono (rs₁ := []) (rs₂ := []) (fun u h => h) (fun x h => h) vneL ok ok (fun _ _ => rfl)
              (fun κ h => h) mDm' mDm h)
          · exact Or.inr h)
  rw [cvF] at hres
  intro ex
  rcases static_split_rel (k + 8) (.map X) s (splitT (A.map Term.atom) neg (Ds.map Term.atom)) (keepOp v keep) st
      (.atom "true") (fun bdd dnf r₁ r₂ h₁ h₂ => HR (k + 8) bdd dnf st (.atom "true") h₁ h₂) h rs' with
    rfl | ⟨_, bd, _, _, _, _, _, e₁, rfl⟩
  · rcases hres with ⟨e, -⟩ | ⟨T', Y', er', f', e, -, hQ⟩
    · cases e
    · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e
      obtain ⟨-, rfl, -⟩ := e
      exact hQ
  · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e₁
    obtain ⟨-, rfl, -⟩ := e₁
    rcases hres with ⟨e, -⟩ | ⟨T', Y', er', f', e, -, hQ⟩
    · cases e
    · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e
      obtain ⟨-, rfl, -⟩ := e
      exact hQ

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Keeping or rejecting a static value at the split of a gradual key type on a part of a map type of a group
(`g_part_krPU`): the run exists for either static flag, its old values and flag are those `OldDelUO` gives, and its
maps, when the part has maps, exactly those `KRS` gives. -/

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

/-- `g_static_krsPU` on the top type or a static map type of the group. -/
theorem g_type_krsPU {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {A Ds : List String} {neg : Term} (hsf : SFormUK A neg Ds) {rs A' : List String}
    (hp : (neg = .atom "nil" ∧ rs = A ∧ A' = []) ∨ (∃ N, neg = .map N ∧ rs = [] ∧ A' = A)) {v : Term}
    (hv : TDA Nd L N n v) (vne : ∃ x, TDen Nd Ty v x)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) (keep : Bool) {M' : Nat}
    (hM' : M' < M)
    (hMk : ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) A.length Ds.length R.length ≤ M')
    {s : Term} (HR : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf s (keepOp v keep)
        (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) neg (Ds.map Term.atom)) (keepOp v keep) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Term) {T Y er f : Term}
    (h : Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z s (keepOp v keep) (.atom "true") st =
      .ok (.tuple #[T, Y, er, f])) :
    (∃ u, MOfUK Nd Ty Z u) →
      MapsYL (F M') Ty (TDen Nd Ty) Y (KRS (TDen Nd Ty) (MOfUK Nd Ty Z) rs neg Ds A' v keep) := by
  rcases shZ with rfl | ⟨B, rfl, sB⟩
  · rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at h
    have gk : getMapKeys [Term.atom "map"] (.atom "term") = [] := by simp [getMapKeys]
    simp only [gk] at h
    have hb : mapLookup [(Term.atom "map", Term.tuple #[.integer 61102469, .atom "open", .nil])] (.atom "map") =
        some (.tuple #[.integer 61102469, .atom "open", .nil]) := by simp [mapLookup]
    rw [mOf_fieldUK (Or.inl ⟨rfl, rfl⟩)]
    exact g_static_krsPU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb (Or.inl ⟨61102469, rfl⟩) hsf hp hv vne sv keep
      hM' (fun R hR => hMk _ R hb hR) HR hm st h
  · have sX : DescrT Nd L N n B := tda_succ_fields pl.pk.gc.shape hZ
    cases hb : mapLookup B (.atom "map") with
    | some b =>
      rw [mOf_fieldUK (Or.inr ⟨B, rfl, hb⟩)]
      exact g_static_krsPU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb (fieldC_map (sX.fields "map" b hb))
        hsf hp hv vne sv keep hM' (fun R hR => hMk _ R hb hR) HR hm st h
    | none =>
      intro ⟨u, b, hZb, _⟩
      rcases hZb with ⟨e, -⟩ | ⟨B', e, hb'⟩
      · cases e
      · cases e; rw [hb] at hb'; cases hb'

/-- `g_static_gs_krPU` on the top type or a static map type of the group. -/
theorem g_type_gs_krPU {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {rk Os : List String} {ng : Term} {Ds Do : List String}
    (gs : GSplit rk Os ng Ds Do) {v : Term} (hv : TDA Nd L N n v) (vne : ∃ x, TDen Nd Ty v x)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) (keep : Bool) {M' : Nat}
    (hM' : M' < M)
    (hMk : ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) ng b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) (rk ++ Os).length (Ds ++ Do).length R.length ≤ M')
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Bool) :
    ∃ res, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z (gsT rk Os ng Ds Do)
      (cOp v Bool.false (modeS keep)) (.atom "true") (boolAtom st) = .ok res := by
  rcases shZ with rfl | ⟨B, rfl, sB⟩
  · have hb : mapLookup [(Term.atom "map", Term.tuple #[.integer 61102469, .atom "open", .nil])] (.atom "map") =
        some (.tuple #[.integer 61102469, .atom "open", .nil]) := by simp [mapLookup]
    obtain ⟨res, h⟩ := g_static_gs_krPU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb (Or.inl ⟨61102469, rfl⟩) gs hv vne sv keep
      hM' (fun R hR => hMk _ R hb hR) hm st
    refine ⟨res, ?_⟩
    rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def]
    have gk : getMapKeys [Term.atom "map"] (.atom "term") = [] := by simp [getMapKeys]
    simp only [gk]
    exact h
  · have sX : DescrT Nd L N n B := tda_succ_fields pl.pk.gc.shape hZ
    cases hb : mapLookup B (.atom "map") with
    | some b =>
      exact g_static_gs_krPU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb (fieldC_map (sX.fields "map" b hb))
        gs hv vne sv keep hM' (fun R hR => hMk _ R hb hR) hm st
    | none =>
      rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def]
      simp [getMapKeys_single, hb]


/-- Keeping or rejecting at the split of a gradual key type on a part of a map type: the run, its old values and flag,
and its maps. -/
theorem g_part_krPU {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {A Df : List String} {nf : Term} (hsf : SFormUK A nf Df) {rs A' : List String}
    (hp : (nf = .atom "nil" ∧ rs = A ∧ A' = []) ∨ (∃ N, nf = .map N ∧ rs = [] ∧ A' = A))
    {v : Term} (hv : TDA Nd L N n v) (vne : ∃ x, TDen Nd Ty v x)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) (keep : Bool)
    (HR : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf (gsT rk Os ng Ds Do)
        (keepOp v keep) (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) nf (Df.map Term.atom)) (keepOp v keep) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂)
    {J : Nat} (hJ : J < M) (hB : PartBoundPR Z rk Os ng Ds Do A Df nf J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Bool) :
    ∃ r, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z (gsT rk Os ng Ds Do)
        (cOp v Bool.false (modeS keep)) (.atom "true") (boolAtom st) = .ok r ∧
      OldDelUO Nd Ty (F J) Z rk Os ng Ds Do (modeS keep) st r ∧
      ∀ T Y er f, r = .tuple #[T, Y, er, f] → (∃ u, MOfUK Nd Ty Z u) →
        MapsYL (F J) Ty (TDen Nd Ty) Y (KRS (TDen Nd Ty) (MOfUK Nd Ty Z) rs nf Df A' v keep) := by
  have opsJ : ∀ S i, i < J → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S :=
    fun S i hi => ops S i (by omega)
  have hkL : ∀ k, k + 10 = m → HkLUG Nd L N n Ty F J k (.tuple #[v, .atom "false"]) (modeS keep) := fun k hk => by
    have := g_hkL_valUG pl sp sp' up tr mapC mono inF sub opsJ lift obT hv vne keep k (by omega)
    cases keep <;> exact this
  obtain ⟨r, hr⟩ := g_type_gs_krPU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hZ shZ gs hv vne sv keep hJ (fun b R hb hR => (hB b R hb).2.1 hR) hm st
  refine ⟨r, hr, g_type_old_updUP pl sp sp' up tr mapC mono inF sub opsJ lift obT fT fN hZ shZ gs
      (.tuple #[v, .atom "false"]) (mode_modeS keep) st (fun b R hb hR => (hB b R hb).2.2 hR) hm hkL hr,
    fun T Y er f e ex => ?_⟩
  subst e
  exact g_type_krsPU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hZ shZ hsf hp hv vne sv keep hJ (fun b R hb hR => (hB b R hb).1 hR) HR hm (boolAtom st)
    (by rw [keepOp_cOp]; exact hr) ex

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_precise` keeping or rejecting on gradual map types of a group at one call depth (`g_kr_prec_ggPU`):
updating at the split of a gradual key type a less precise gradual map type with a value holding the first's runs, and
its old values and maps are less precise. -/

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

/-- `map_update_precise` keeping or rejecting static values on gradual map types of a group at one call depth. -/
theorem g_kr_prec_ggPU {X X₂ : List (Term × Term)} {Dy Dy₂ : Term}
    (hD : mapLookup X (.atom "dynamic") = some Dy) (hD₂ : mapLookup X₂ (.atom "dynamic") = some Dy₂)
    (tS : TDA Nd L N (n + 1) (.map (rmDyn X))) (tD : TDA Nd L N (n + 1) Dy)
    (shD : Dy = .atom "term" ∨ ∃ B, Dy = .map B ∧ mapLookup B (.atom "dynamic") = none)
    (tS₂ : TDA Nd L N (n + 1) (.map (rmDyn X₂))) (tD₂ : TDA Nd L N (n + 1) Dy₂)
    (shD₂ : Dy₂ = .atom "term" ∨ ∃ B, Dy₂ = .map B ∧ mapLookup B (.atom "dynamic") = none)
    (sSD : GSub Nd L N (n + 1) (.map (rmDyn X)) Dy)
    (sLo : GSub Nd L N (n + 1) (.map (rmDyn X₂)) (.map (rmDyn X))) (sUp : GSub Nd L N (n + 1) Dy Dy₂)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {A Df : List String} {nf : Term} (hsf : SFormUK A nf Df) {rs A' : List String}
    (hp : (nf = .atom "nil" ∧ rs = A ∧ A' = []) ∨ (∃ N, nf = .map N ∧ rs = [] ∧ A' = A))
    {v₁ v₂ : Term} (hv₁ : TDA Nd L N n v₁) (vne₁ : ∃ x, TDen Nd Ty v₁ x)
    (sv₁ : v₁ = .atom "term" ∨ ∃ Z, v₁ = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (hv₂ : TDA Nd L N n v₂) (vne₂ : ∃ x, TDen Nd Ty v₂ x)
    (sv₂ : v₂ = .atom "term" ∨ ∃ Z, v₂ = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (vUp : ∀ x, TDen Nd Ty v₁ x → TDen Nd Ty v₂ x)
    (vLo : (∀ x, TDen Nd Ty v₂ x → TDen Nd Ty v₁ x) ∨ ∀ u, ¬MOfUK Nd Ty (.map (rmDyn X₂)) u) (keep : Bool)
    (HR : ∀ (v : Term) (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf (gsT rk Os ng Ds Do)
        (keepOp v keep) (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) nf (Df.map Term.atom)) (keepOp v keep) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂)
    {J : Nat} (hJ : J < M) (hBS : PartBoundPR (.map (rmDyn X)) rk Os ng Ds Do A Df nf J)
    (hBD : PartBoundPR Dy rk Os ng Ds Do A Df nf J) (hBS₂ : PartBoundPR (.map (rmDyn X₂)) rk Os ng Ds Do A Df nf J)
    (hBD₂ : PartBoundPR Dy₂ rk Os ng Ds Do A Df nf J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) (gsT rk Os ng Ds Do)
      (cOp v₁ Bool.false (modeS keep)) (.atom "true") = .ok (.tuple #[T, R, er])) :
    ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X₂) (gsT rk Os ng Ds Do)
        (cOp v₂ Bool.false (modeS keep)) (.atom "true") = .ok (.tuple #[T₂, R₂, er₂]) ∧
      «precise?/2» (D m) T T₂ = .ok (.atom "true") ∧ «precise?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have shS : ∀ {X : List (Term × Term)}, Term.map (rmDyn X) = .atom "term" ∨ ∃ B, Term.map (rmDyn X) = .map B ∧
      mapLookup B (.atom "dynamic") = none := fun {X} => Or.inr ⟨_, rfl, rmDyn_staticGO X⟩
  obtain ⟨okD, nrD⟩ := drs_okPR hsf hp
  have nn : ∀ x, ¬TDen Nd Ty (.map []) x := fun x => gdw_none sp.gc x
  have krsM : ∀ {M₁ M₂ : MW GW → Prop} {u₁ u₂ : Term}, (∀ u, M₁ u → M₂ u) → (∀ x, TDen Nd Ty u₁ x → TDen Nd Ty u₂ x) →
      (∃ x, TDen Nd Ty u₁ x) → ∀ w,
      KRS (TDen Nd Ty) M₁ rs nf Df A' u₁ keep w → KRS (TDen Nd Ty) M₂ rs nf Df A' u₂ keep w :=
    fun hM hv vne w h => krs_mono hM hv vne okD okD nrD (fun κ h => h) (fun a m => Or.inl m) h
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
  have part := fun {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
      (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
      (hB : PartBoundPR Z rk Os ng Ds Do A Df nf J) {v : Term} (hv : TDA Nd L N n v) (vne : ∃ x, TDen Nd Ty v x)
      (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) (st : Bool) =>
    g_part_krPU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hZ shZ gs hsf hp hv vne sv keep (HR v) hJ hB hm st
  -- The dynamic part's update gives static maps.
  have stat : ∀ {Z v : Term} {st : Bool} {r : Term}, OldDelUO Nd Ty (F J) Z rk Os ng Ds Do (modeS keep) st r →
      (∀ T Y er f, r = .tuple #[T, Y, er, f] → (∃ u, MOfUK Nd Ty Z u) →
        MapsYL (F J) Ty (TDen Nd Ty) Y (KRS (TDen Nd Ty) (MOfUK Nd Ty Z) rs nf Df A' v keep)) →
      ∀ Td Yd ed fd, r = .tuple #[Td, Yd, ed, fd] → ∃ Y', Yd = .map Y' ∧ mapLookup Y' (.atom "dynamic") = none := by
    intro Z v st r o y Td Yd ed fd e
    rcases o with ⟨h | h, -⟩ | ⟨T', Y', el, f, e', ex, -⟩
    · rw [e] at h; cases h
    · rw [e] at h
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at h
      exact ⟨[], h.2.1, rfl⟩
    · obtain ⟨Yl, eY, mY⟩ := mapsDL_of_ylUO (y _ _ _ _ e ex)
      exact ⟨Yl, eY, mapsDL_static mY⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨rd, hrd, od, yd⟩ := part tD shD hBD hv₁ vne₁ sv₁ Bool.false
  obtain ⟨rs₁, hrs, os, ys⟩ := part tS shS hBS hv₁ vne₁ sv₁ Bool.true
  replace hrd : Elixir.Module.Types.Descr.«map_update_static/5» (D (k' + 1 + 1)) Dy (gsT rk Os ng Ds Do)
      (cOp v₁ Bool.false (modeS keep)) (.atom "true") (.atom "false") = .ok rd := hrd
  replace hrs : Elixir.Module.Types.Descr.«map_update_static/5» (D (k' + 1 + 1)) (.map (rmDyn X)) (gsT rk Os ng Ds Do)
      (cOp v₁ Bool.false (modeS keep)) (.atom "true") (.atom "true") = .ok rs₁ := hrs
  have hdyn : ∀ Td Yd ed fd, Elixir.Module.Types.Descr.«map_update_static/5» (D (k' + 1 + 1)) Dy (gsT rk Os ng Ds Do)
      (cOp v₁ Bool.false (modeS keep)) (.atom "true") (.atom "false") = .ok (.tuple #[Td, Yd, ed, fd]) →
      ∃ Y', Yd = .map Y' ∧ mapLookup Y' (.atom "dynamic") = none := fun Td Yd ed fd h =>
    stat od yd Td Yd ed fd (Except.ok.inj (hrd.symm.trans h))
  obtain ⟨Yd₀, res, sd₀, ⟨Td₀, ed₀, fd₀, hdy⟩, -, hres, -, -⟩ := grad_upd_inv hD hdyn run
  rw [hrd] at hdy; cases hdy
  rw [hrs] at hres; cases hres
  -- The exact maps of a static part.
  have sview := fun {Z v : Term} {st : Bool} {r : Term}
      (o : OldDelUO Nd Ty (F J) Z rk Os ng Ds Do (modeS keep) st r)
      (y : ∀ T Y er f, r = .tuple #[T, Y, er, f] → (∃ u, MOfUK Nd Ty Z u) →
        MapsYL (F J) Ty (TDen Nd Ty) Y (KRS (TDen Nd Ty) (MOfUK Nd Ty Z) rs nf Df A' v keep)) =>
    spart_viewUO sp (fN J) o
      (Rl := fun S => ∀ w, S w ↔ (∃ u, MOfUK Nd Ty Z u) ∧ KRS (TDen Nd Ty) (MOfUK Nd Ty Z) rs nf Df A' v keep w)
      (fun nm w => ⟨fun h => h.elim, fun ⟨⟨u, hu⟩, _⟩ => nm u hu⟩)
      (fun T Y er f e ex => by
        obtain ⟨Yl, e', mY⟩ := mapsDL_of_ylUO (y T Y er f e ex)
        exact ⟨Yl, _, e', mY, fun w => ⟨fun h => ⟨ex, h⟩, fun h => h.2⟩⟩)
  obtain ⟨sv, sd, se, Sa, S₁, sS, hsv, rfl, mS, iS, vS⟩ := sview os ys
  obtain ⟨dv, dd, de, Ad, Sd, dS, hdv, rfl, mD, iD, vD⟩ := sview od yd
  rcases old_viewUO sp (fN J) od with ⟨e, -⟩ | ⟨Td, Yd', el, fd, e, hTd, sTd, fF, -, fM⟩
  · cases e
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  rcases dS with ⟨e, -⟩ | ⟨fs, e⟩
  · cases e
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true, Term.map.injEq] at e
  obtain ⟨rfl, rfl, e₃, -⟩ := e
  obtain rfl := list_inj e₃
  -- The run from the parts.
  obtain ⟨dT, T', shT, rT, gT, loT, upT⟩ := g_old_unionUO pl.pk sp mono fT fN inF sub cg ops lift unf hJ hsv hTd
    (m := k' + 1 + 1) (by omega)
  obtain ⟨R', rR, gR, loR, upR⟩ := g_map_unionUO sp sp' up tr mapC mono sub fT fN opsW obW hJ mS mD
    (m := k' + 1 + 1) (by omega)
  have run' := gupd_runUO hD kD' mo' hrs sS hrd (mapsDL_static mD) shT rT rR
  rw [run] at run'
  have ft : fd = Bool.true := by cases fd <;> simp_all
  subst ft
  simp only [↓reduceIte, Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at run'
  obtain ⟨rfl, rfl, -⟩ := run'
  have exD := fM rfl
  have fnd := fF rfl
  -- The less precise map type: its parts.
  have mS₂₁ := mofPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tS₂ tS shS sLo
  have mD₁₂ := mofPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tD tD₂ shD₂ sUp
  have mSD := mofPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tS tD shD sSD
  have mo₂ := map_only_monoPA pl tS tS₂ sLo (m := k' + 1 + 1) (by omega) mo'
  obtain ⟨bk₂, kD₂, hbk₂⟩ := descr_keyGP shD₂
  obtain ⟨u₀, hu₀⟩ := exD
  obtain ⟨b₀, hb₀, -⟩ := mD₁₂ u₀ hu₀
  have kD₂' : Elixir.Module.Types.Descr.«descr_key?/2» Dy₂ (.atom "map") = .ok (.atom "true") := by
    rw [kD₂, hbk₂.mpr ⟨b₀, hb₀⟩]; rfl
  obtain ⟨rd₂, hrd₂, od₂, yd₂⟩ := part tD₂ shD₂ hBD₂ hv₂ vne₂ sv₂ Bool.false
  obtain ⟨rs₂, hrs₂, os₂, ys₂⟩ := part tS₂ shS hBS₂ hv₂ vne₂ sv₂ Bool.true
  replace hrd₂ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k' + 1 + 1)) Dy₂ (gsT rk Os ng Ds Do)
      (cOp v₂ Bool.false (modeS keep)) (.atom "true") (.atom "false") = .ok rd₂ := hrd₂
  replace hrs₂ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k' + 1 + 1)) (.map (rmDyn X₂))
      (gsT rk Os ng Ds Do) (cOp v₂ Bool.false (modeS keep)) (.atom "true") (.atom "true") = .ok rs₂ := hrs₂
  obtain ⟨sv₂, sd₂, se₂, Sa₂, S₁₂, sS₂, hsv₂, rfl, mS₂, iS₂, vS₂⟩ := sview os₂ ys₂
  obtain ⟨dv₂, dd₂, de₂, Ad₂, Sd₂, dS₂, hdv₂, rfl, mD₂, iD₂, vD₂⟩ := sview od₂ yd₂
  rcases old_viewUO sp (fN J) od₂ with ⟨rfl, nm⟩ | ⟨Td₂, Yd₂, el₂, fd₂, rfl, hTd₂, sTd₂, -, fF₂, -⟩
  · exact absurd (mD₁₂ u₀ hu₀) (nm u₀)
  obtain rfl := fF₂ ⟨u₀, mD₁₂ u₀ hu₀⟩ (foundG_mono mD₁₂ fnd)
  rcases dS₂ with ⟨e, -⟩ | ⟨fs, e⟩
  · cases e
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl, e₃, -⟩ := e
  obtain rfl := list_inj e₃
  obtain ⟨dT₂, T₂, shT₂, rT₂, gT₂, loT₂, upT₂⟩ := g_old_unionUO pl.pk sp mono fT fN inF sub cg ops lift unf hJ hsv₂
    hTd₂ (m := k' + 1 + 1) (by omega)
  obtain ⟨R₂, rR₂, gR₂, loR₂, upR₂⟩ := g_map_unionUO sp sp' up tr mapC mono sub fT fN opsW obW hJ mS₂ mD₂
    (m := k' + 1 + 1) (by omega)
  have run₂ := gupd_runUO hD₂ kD₂' mo₂ hrs₂ sS₂ hrd₂ (mapsDL_static mD₂) shT₂ rT₂ rR₂
  simp only [↓reduceIte] at run₂
  -- The old values and maps are less precise.
  have vals : ∀ {Z₁ Z₂ : Term} {x : GW}, (∀ u, MOfUK Nd Ty Z₁ u → MOfUK Nd Ty Z₂ u) →
      (∃ w, MOfUK Nd Ty Z₁ w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x) →
      ∃ w, MOfUK Nd Ty Z₂ w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x := fun hM ⟨w, hw, κ, hκ, e⟩ =>
    ⟨w, hM w hw, κ, hκ, e⟩
  have lT : TSub Nd Ty (lower T₂) (lower T) := fun x hx =>
    (loT x).mpr ((vS x).mpr (vals mS₂₁ ((vS₂ x).mp ((loT₂ x).mp hx))))
  have uT : TSub Nd Ty (upper T) (upper T₂) := fun x hx => by
    rcases (upT x).mp hx with h | h
    · exact (upT₂ x).mpr (Or.inr ((sTd₂ x).mpr (vals (fun u h => mD₁₂ u (mSD u h)) ((vS x).mp h))))
    · exact (upT₂ x).mpr (Or.inr ((sTd₂ x).mpr (vals mD₁₂ ((sTd x).mp h))))
  have lR : TSub Nd Tp (lower R₂) (lower R) := fun w hw => (loR w).mpr (msem_monoUO (fun u h => by
    obtain ⟨⟨v, hv⟩, h⟩ := (iS₂ u).mp h
    rcases vLo with vLo | nm
    · exact (iS u).mpr ⟨⟨v, mS₂₁ v hv⟩, krsM mS₂₁ vLo vne₂ u h⟩
    · exact absurd hv (nm v)) ((loR₂ w).mp hw))
  have uR : TSub Nd Tp (upper R) (upper R₂) := fun w hw => (upR₂ w).mpr (msem_monoUO (fun u h => by
    refine Or.inr ((iD₂ u).mpr ⟨⟨u₀, mD₁₂ u₀ hu₀⟩, ?_⟩)
    rcases h with h | h
    · obtain ⟨-, h⟩ := (iS u).mp h
      exact krsM (fun v h => mD₁₂ v (mSD v h)) vUp vne₁ u h
    · obtain ⟨-, h⟩ := (iD u).mp h
      exact krsM mD₁₂ vUp vne₁ u h) ((upR w).mp hw))
  exact ⟨T₂, R₂, Term.list (se₂ ++ el₂), run₂, ggT_precise_true sp gT gT₂ (by omega) lT uT,
    ggT_precise_true sp' gR gR₂ (by omega) lR uR⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_precise` keeping or rejecting on a static map type of a group at one call depth, with a static
(`g_kr_prec_ssPU`) or a gradual (`g_kr_prec_sgPU`) less precise map type. -/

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

/-- Keeping or rejecting a static value at the split of a gradual key type on a static map type: the run's parts, from its success. -/
theorem g_kr_sviewPU {X : List (Term × Term)} (tX : TDA Nd L N (n + 1) (.map X))
    (sX : mapLookup X (.atom "dynamic") = none)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {A Df : List String} {nf : Term} (hsf : SFormUK A nf Df) {rs A' : List String}
    (hp : (nf = .atom "nil" ∧ rs = A ∧ A' = []) ∨ (∃ N, nf = .map N ∧ rs = [] ∧ A' = A))
    {v₁ : Term} (hv₁ : TDA Nd L N n v₁) (vne₁ : ∃ x, TDen Nd Ty v₁ x)
    (sv₁ : v₁ = .atom "term" ∨ ∃ Z, v₁ = .map Z ∧ mapLookup Z (.atom "dynamic") = none) (keep : Bool)
    (HR : ∀ (v : Term) (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf (gsT rk Os ng Ds Do)
        (keepOp v keep) (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) nf (Df.map Term.atom)) (keepOp v keep) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂)
    {J : Nat} (hJ : J < M) (hB : PartBoundPR (.map X) rk Os ng Ds Do A Df nf J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m + 1)) (.map X) (gsT rk Os ng Ds Do)
      (cOp v₁ Bool.false (modeS keep)) (.atom "true") = .ok (.tuple #[T, R, er])) :
    Elixir.Module.Types.Descr.«map_only?/1» (D (m + 1)) (.map X) = .ok (.atom "true") ∧ F J T ∧
      (∀ x, TDen Nd Ty T x ↔ ∃ w, MOfUK Nd Ty (.map X) w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x) ∧
      FoundG (MOfUK Nd Ty (.map X)) rk Os ng Ds Do (modeS keep) Bool.true ∧ (∃ u, MOfUK Nd Ty (.map X) u) ∧
      ∃ Yl, R = .map Yl ∧ MapsDL (F J) Ty (TDen Nd Ty) Yl
        (KRS (TDen Nd Ty) (MOfUK Nd Ty (.map X)) rs nf Df A' v₁ keep) := by
  have shX : Term.map X = .atom "term" ∨ ∃ B, Term.map X = .map B ∧ mapLookup B (.atom "dynamic") = none :=
    Or.inr ⟨X, rfl, sX⟩
  obtain ⟨bS, mo⟩ := map_onlyGP pl tX (m := m + 1) (by omega)
  obtain ⟨bk, kD, -⟩ := descr_keyGP shX
  have good : bS = Bool.true ∧ bk = Bool.true := by
    by_cases bad : bS = Bool.false ∨ bk = Bool.false
    · rw [supd_badUO sX mo kD bad] at run; cases run
    · cases bS <;> cases bk <;> simp_all
  obtain ⟨rfl, rfl⟩ := good
  have mo' : Elixir.Module.Types.Descr.«map_only?/1» (D (m + 1)) (.map X) = .ok (.atom "true") := mo
  have kD' : Elixir.Module.Types.Descr.«descr_key?/2» (.map X) (.atom "map") = .ok (.atom "true") := kD
  obtain ⟨f₀, h₁⟩ := static_upd_inv sX run
  obtain ⟨r, hr, o, y⟩ := g_part_krPU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tX shX gs hsf hp hv₁ vne₁ sv₁ keep (HR v₁) hJ hB (m := m + 1) (by omega) Bool.true
  replace hr : Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 1)) (.map X) (gsT rk Os ng Ds Do)
      (cOp v₁ Bool.false (modeS keep)) (.atom "true") (.atom "true") = .ok r := hr
  rw [hr] at h₁; cases h₁
  rcases old_viewUO sp (fN J) o with ⟨e, -⟩ | ⟨T', Y', el, f, e, hT, sT, fF, -, fM⟩
  · cases e
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  have runE := supd_runUO sX mo' kD' hr
  rw [run] at runE
  have ft : f = Bool.true := by cases f <;> simp_all
  subst ft
  have ex := fM rfl
  obtain ⟨Yl, eY, mY⟩ := mapsDL_of_ylUO (y _ _ _ _ rfl ex)
  exact ⟨mo', hT, sT, fF rfl, ex, Yl, eY, mY⟩

/-- `map_update_precise` keeping or rejecting on static map types of a group at one call depth. -/
theorem g_kr_prec_ssPU {X X₂ : List (Term × Term)}
    (tX : TDA Nd L N (n + 1) (.map X)) (sX : mapLookup X (.atom "dynamic") = none)
    (tX₂ : TDA Nd L N (n + 1) (.map X₂)) (sX₂ : mapLookup X₂ (.atom "dynamic") = none)
    (s21 : GSub Nd L N (n + 1) (.map X₂) (.map X)) (s12 : GSub Nd L N (n + 1) (.map X) (.map X₂))
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {A Df : List String} {nf : Term} (hsf : SFormUK A nf Df) {rs A' : List String}
    (hp : (nf = .atom "nil" ∧ rs = A ∧ A' = []) ∨ (∃ N, nf = .map N ∧ rs = [] ∧ A' = A))
    {v₁ : Term} (hv₁ : TDA Nd L N n v₁) (vne₁ : ∃ x, TDen Nd Ty v₁ x)
    (sv₁ : v₁ = .atom "term" ∨ ∃ Z, v₁ = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    {v₂ : Term} (hv₂ : TDA Nd L N n v₂) (vne₂ : ∃ x, TDen Nd Ty v₂ x)
    (sv₂ : v₂ = .atom "term" ∨ ∃ Z, v₂ = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (vUp : ∀ x, TDen Nd Ty v₁ x → TDen Nd Ty v₂ x) (vLo : ∀ x, TDen Nd Ty v₂ x → TDen Nd Ty v₁ x) (keep : Bool)
    (HR : ∀ (v : Term) (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf (gsT rk Os ng Ds Do)
        (keepOp v keep) (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) nf (Df.map Term.atom)) (keepOp v keep) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂)
    {J : Nat} (hJ : J < M) (hB : PartBoundPR (.map X) rk Os ng Ds Do A Df nf J)
    (hB₂ : PartBoundPR (.map X₂) rk Os ng Ds Do A Df nf J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m + 1)) (.map X) (gsT rk Os ng Ds Do)
      (cOp v₁ Bool.false (modeS keep)) (.atom "true") = .ok (.tuple #[T, R, er])) :
    ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m + 1)) (.map X₂) (gsT rk Os ng Ds Do)
        (cOp v₂ Bool.false (modeS keep)) (.atom "true") = .ok (.tuple #[T₂, R₂, er₂]) ∧
      «precise?/2» (D (m + 1)) T T₂ = .ok (.atom "true") ∧ «precise?/2» (D (m + 1)) R R₂ = .ok (.atom "true") := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  have shX₂ : Term.map X₂ = .atom "term" ∨ ∃ B, Term.map X₂ = .map B ∧ mapLookup B (.atom "dynamic") = none :=
    Or.inr ⟨X₂, rfl, sX₂⟩
  have shX : Term.map X = .atom "term" ∨ ∃ B, Term.map X = .map B ∧ mapLookup B (.atom "dynamic") = none :=
    Or.inr ⟨X, rfl, sX⟩
  obtain ⟨okD, nrD⟩ := drs_okPR hsf hp
  have nn : ∀ x, ¬TDen Nd Ty (.map []) x := fun x => gdw_none sp.gc x
  have krsM : ∀ {M₁ M₂ : MW GW → Prop} {u₁ u₂ : Term}, (∀ u, M₁ u → M₂ u) → (∀ x, TDen Nd Ty u₁ x → TDen Nd Ty u₂ x) →
      (∃ x, TDen Nd Ty u₁ x) → ∀ w,
      KRS (TDen Nd Ty) M₁ rs nf Df A' u₁ keep w → KRS (TDen Nd Ty) M₂ rs nf Df A' u₂ keep w :=
    fun hM hv vne w h => krs_mono hM hv vne okD okD nrD (fun κ h => h) (fun a m => Or.inl m) h
  obtain ⟨mo, hT, sT, fnd, ⟨u₀, hu₀⟩, Yl, rfl, mY⟩ := g_kr_sviewPU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN cg unf tX sX gs hsf hp hv₁ vne₁ sv₁ keep HR hJ hB hm run
  have m21 := mofPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tX₂ tX shX s21
  have m12 := mofPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tX tX₂ shX₂ s12
  have mo₂ := map_only_monoPA pl tX tX₂ s21 (m := m' + 2 + 1) (by omega) mo
  obtain ⟨bk₂, kD₂, hbk₂⟩ := descr_keyGP shX₂
  obtain ⟨b₀, hb₀, -⟩ := m12 u₀ hu₀
  have kD₂' : Elixir.Module.Types.Descr.«descr_key?/2» (.map X₂) (.atom "map") = .ok (.atom "true") := by
    rw [kD₂, hbk₂.mpr ⟨b₀, hb₀⟩]; rfl
  obtain ⟨r₂, hr₂, o₂, y₂⟩ := g_part_krPU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tX₂ shX₂ gs hsf hp hv₂ vne₂ sv₂ keep (HR v₂) hJ hB₂ (m := m' + 2 + 1) (by omega) Bool.true
  replace hr₂ : Elixir.Module.Types.Descr.«map_update_static/5» (D (m' + 2 + 1)) (.map X₂) (gsT rk Os ng Ds Do)
      (cOp v₂ Bool.false (modeS keep)) (.atom "true") (.atom "true") = .ok r₂ := hr₂
  rcases old_viewUO sp (fN J) o₂ with ⟨rfl, nm⟩ | ⟨T₂, Y₂, el₂, f₂, rfl, hT₂, sT₂, -, fF₂, -⟩
  · exact absurd (m12 u₀ hu₀) (nm u₀)
  obtain rfl := fF₂ ⟨u₀, m12 u₀ hu₀⟩ (foundG_congr (fun u => ⟨m12 u, m21 u⟩) fnd)
  obtain ⟨Yl₂, rfl, mY₂⟩ := mapsDL_of_ylUO (y₂ _ _ _ _ rfl ⟨u₀, m12 u₀ hu₀⟩)
  have run₂ := supd_runUO sX₂ mo₂ kD₂' hr₂
  simp only [↓reduceIte] at run₂
  -- The old values.
  have tyA : ∀ {x}, TDA Nd L N (n + 1) x → Ty x := fun h => sub (inF h)
  obtain ⟨c, tc, sc, -, uc, lc⟩ := g_static_bounds pl.pk sp lift unf tyA (sub hT) m'
  obtain ⟨c₂, tc₂, sc₂, -, uc₂, lc₂⟩ := g_static_bounds pl.pk sp lift unf tyA (sub hT₂) m'
  have vals : ∀ {Z₁ Z₂ : Term} {x : GW}, (∀ u, MOfUK Nd Ty Z₁ u → MOfUK Nd Ty Z₂ u) →
      (∃ w, MOfUK Nd Ty Z₁ w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x) →
      ∃ w, MOfUK Nd Ty Z₂ w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x := fun hM ⟨w, hw, κ, hκ, e⟩ =>
    ⟨w, hM w hw, κ, hκ, e⟩
  have pT := g_prec_bounds sp (m := m' + 3) (by omega) lc uc lc₂ uc₂ tc tc tc₂ tc₂
    (fun x h => (sc x).mpr ((sT x).mpr (vals m21 ((sT₂ x).mp ((sc₂ x).mp h)))))
    (fun x h => (sc₂ x).mpr ((sT₂ x).mpr (vals m12 ((sT x).mp ((sc x).mp h)))))
  -- The maps.
  have gY : ∀ {Y : List (Term × Term)} {S : MW GW → Prop}, MapsDL (F J) Ty (TDen Nd Ty) Y S → GGT Nd Tp (.map Y) :=
    fun mY => Or.inl ⟨mapC ⟨_, rfl, descrC_mapsDLUK mY sub⟩, Or.inr ⟨_, rfl, mapsDL_static mY⟩⟩
  have pR := ggT_precise_true sp' (gY mY) (gY mY₂) (m := m' + 2 + 1) (by omega)
    (fun w hw => by
      rw [lower_static (mapsDL_static mY₂)] at hw; rw [lower_static (mapsDL_static mY)]
      exact (mapsDL_iffUO sp sp' up tr (fun h => sub h) mY w).mpr (msem_monoUO (fun u h => krsM m21 vLo vne₂ u h)
        ((mapsDL_iffUO sp sp' up tr (fun h => sub h) mY₂ w).mp hw)))
    (fun w hw => by
      rw [upper_static (mapsDL_static mY)] at hw; rw [upper_static (mapsDL_static mY₂)]
      exact (mapsDL_iffUO sp sp' up tr (fun h => sub h) mY₂ w).mpr (msem_monoUO (fun u h => krsM m12 vUp vne₁ u h)
        ((mapsDL_iffUO sp sp' up tr (fun h => sub h) mY w).mp hw)))
  exact ⟨T₂, .map Yl₂, Term.list el₂, run₂, pT, pR⟩

/-- `map_update_precise` keeping or rejecting on a static map type and a less precise gradual map type of a group at one call depth. -/
theorem g_kr_prec_sgPU {X X₂ : List (Term × Term)} {Dy₂ : Term}
    (tX : TDA Nd L N (n + 1) (.map X)) (sX : mapLookup X (.atom "dynamic") = none)
    (hD₂ : mapLookup X₂ (.atom "dynamic") = some Dy₂)
    (tS₂ : TDA Nd L N (n + 1) (.map (rmDyn X₂))) (tD₂ : TDA Nd L N (n + 1) Dy₂)
    (shD₂ : Dy₂ = .atom "term" ∨ ∃ B, Dy₂ = .map B ∧ mapLookup B (.atom "dynamic") = none)
    (sLo : GSub Nd L N (n + 1) (.map (rmDyn X₂)) (.map X)) (sUp : GSub Nd L N (n + 1) (.map X) Dy₂)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {A Df : List String} {nf : Term} (hsf : SFormUK A nf Df) {rs A' : List String}
    (hp : (nf = .atom "nil" ∧ rs = A ∧ A' = []) ∨ (∃ N, nf = .map N ∧ rs = [] ∧ A' = A))
    {v₁ : Term} (hv₁ : TDA Nd L N n v₁) (vne₁ : ∃ x, TDen Nd Ty v₁ x)
    (sv₁ : v₁ = .atom "term" ∨ ∃ Z, v₁ = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    {v₂ : Term} (hv₂ : TDA Nd L N n v₂) (vne₂ : ∃ x, TDen Nd Ty v₂ x)
    (sv₂ : v₂ = .atom "term" ∨ ∃ Z, v₂ = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (vUp : ∀ x, TDen Nd Ty v₁ x → TDen Nd Ty v₂ x) 
    (vLo : (∀ x, TDen Nd Ty v₂ x → TDen Nd Ty v₁ x) ∨ ∀ u, ¬MOfUK Nd Ty (.map (rmDyn X₂)) u) (keep : Bool)
    (HR : ∀ (v : Term) (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf (gsT rk Os ng Ds Do)
        (keepOp v keep) (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) nf (Df.map Term.atom)) (keepOp v keep) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂)
    {J : Nat} (hJ : J < M) (hB : PartBoundPR (.map X) rk Os ng Ds Do A Df nf J)
    (hBS₂ : PartBoundPR (.map (rmDyn X₂)) rk Os ng Ds Do A Df nf J) (hBD₂ : PartBoundPR Dy₂ rk Os ng Ds Do A Df nf J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m + 1)) (.map X) (gsT rk Os ng Ds Do)
      (cOp v₁ Bool.false (modeS keep)) (.atom "true") = .ok (.tuple #[T, R, er])) :
    ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m + 1)) (.map X₂) (gsT rk Os ng Ds Do)
        (cOp v₂ Bool.false (modeS keep)) (.atom "true") = .ok (.tuple #[T₂, R₂, er₂]) ∧
      «precise?/2» (D (m + 1)) T T₂ = .ok (.atom "true") ∧ «precise?/2» (D (m + 1)) R R₂ = .ok (.atom "true") := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  have shX : Term.map X = .atom "term" ∨ ∃ B, Term.map X = .map B ∧ mapLookup B (.atom "dynamic") = none :=
    Or.inr ⟨X, rfl, sX⟩
  have shS : ∀ {X : List (Term × Term)}, Term.map (rmDyn X) = .atom "term" ∨ ∃ B, Term.map (rmDyn X) = .map B ∧
      mapLookup B (.atom "dynamic") = none := fun {X} => Or.inr ⟨_, rfl, rmDyn_staticGO X⟩
  obtain ⟨okD, nrD⟩ := drs_okPR hsf hp
  have nn : ∀ x, ¬TDen Nd Ty (.map []) x := fun x => gdw_none sp.gc x
  have krsM : ∀ {M₁ M₂ : MW GW → Prop} {u₁ u₂ : Term}, (∀ u, M₁ u → M₂ u) → (∀ x, TDen Nd Ty u₁ x → TDen Nd Ty u₂ x) →
      (∃ x, TDen Nd Ty u₁ x) → ∀ w,
      KRS (TDen Nd Ty) M₁ rs nf Df A' u₁ keep w → KRS (TDen Nd Ty) M₂ rs nf Df A' u₂ keep w :=
    fun hM hv vne w h => krs_mono hM hv vne okD okD nrD (fun κ h => h) (fun a m => Or.inl m) h
  obtain ⟨mo, hT, sT, fnd, ⟨u₀, hu₀⟩, Yl, rfl, mY⟩ := g_kr_sviewPU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN cg unf tX sX gs hsf hp hv₁ vne₁ sv₁ keep HR hJ hB hm run
  have mS₂₁ := mofPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tS₂ tX shX sLo
  have mXD := mofPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tX tD₂ shD₂ sUp
  have mo₂ := map_only_monoPA pl tX tS₂ sLo (m := m' + 2 + 1) (by omega) mo
  obtain ⟨bk₂, kD₂, hbk₂⟩ := descr_keyGP shD₂
  obtain ⟨b₀, hb₀, -⟩ := mXD u₀ hu₀
  have kD₂' : Elixir.Module.Types.Descr.«descr_key?/2» Dy₂ (.atom "map") = .ok (.atom "true") := by
    rw [kD₂, hbk₂.mpr ⟨b₀, hb₀⟩]; rfl
  have opsW : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) (Kl + Kb) S :=
    fun S i hi => (ops S i hi).restrict id id id (by omega)
  have obW : OptBase Ty GW (gdw Ty Nd nodeExp) (Kl + Kb) := obT.mono (by omega)
  have sview := fun {Z : Term} {st : Bool} {r : Term} (o : OldDelUO Nd Ty (F J) Z rk Os ng Ds Do (modeS keep) st r)
      (y : ∀ T Y er f, r = .tuple #[T, Y, er, f] → (∃ u, MOfUK Nd Ty Z u) →
        MapsYL (F J) Ty (TDen Nd Ty) Y (KRS (TDen Nd Ty) (MOfUK Nd Ty Z) rs nf Df A' v₂ keep)) =>
    spart_viewUO sp (fN J) o
      (Rl := fun S => ∀ w, S w ↔ (∃ u, MOfUK Nd Ty Z u) ∧ KRS (TDen Nd Ty) (MOfUK Nd Ty Z) rs nf Df A' v₂ keep w)
      (fun nm w => ⟨fun h => h.elim, fun ⟨⟨u, hu⟩, _⟩ => nm u hu⟩)
      (fun T Y er f e ex => by
        obtain ⟨Yl, e', mY⟩ := mapsDL_of_ylUO (y T Y er f e ex)
        exact ⟨Yl, _, e', mY, fun w => ⟨fun h => ⟨ex, h⟩, fun h => h.2⟩⟩)
  obtain ⟨rd₂, hrd₂, od₂, yd₂⟩ := g_part_krPU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tD₂ shD₂ gs hsf hp hv₂ vne₂ sv₂ keep (HR v₂) hJ hBD₂ (m := m' + 2 + 1)
    (by omega) Bool.false
  obtain ⟨rs₂, hrs₂, os₂, ys₂⟩ := g_part_krPU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tS₂ shS gs hsf hp hv₂ vne₂ sv₂ keep (HR v₂) hJ hBS₂ (m := m' + 2 + 1)
    (by omega) Bool.true
  replace hrd₂ : Elixir.Module.Types.Descr.«map_update_static/5» (D (m' + 2 + 1)) Dy₂ (gsT rk Os ng Ds Do)
      (cOp v₂ Bool.false (modeS keep)) (.atom "true") (.atom "false") = .ok rd₂ := hrd₂
  replace hrs₂ : Elixir.Module.Types.Descr.«map_update_static/5» (D (m' + 2 + 1)) (.map (rmDyn X₂))
      (gsT rk Os ng Ds Do) (cOp v₂ Bool.false (modeS keep)) (.atom "true") (.atom "true") = .ok rs₂ := hrs₂
  obtain ⟨sv₂, sd₂, se₂, Sa₂, S₁₂, sS₂, hsv₂, rfl, mS₂, iS₂, vS₂⟩ := sview os₂ ys₂
  obtain ⟨dv₂, dd₂, de₂, Ad₂, Sd₂, dS₂, hdv₂, rfl, mD₂, iD₂, vD₂⟩ := sview od₂ yd₂
  rcases old_viewUO sp (fN J) od₂ with ⟨rfl, nm⟩ | ⟨Td₂, Yd₂, el₂, fd₂, rfl, hTd₂, sTd₂, -, fF₂, -⟩
  · exact absurd (mXD u₀ hu₀) (nm u₀)
  obtain rfl := fF₂ ⟨u₀, mXD u₀ hu₀⟩ (foundG_mono mXD (foundG_weak fnd))
  rcases dS₂ with ⟨e, -⟩ | ⟨fs, e⟩
  · cases e
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl, e₃, -⟩ := e
  obtain rfl := list_inj e₃
  obtain ⟨dT₂, T₂, shT₂, rT₂, gT₂, loT₂, upT₂⟩ := g_old_unionUO pl.pk sp mono fT fN inF sub cg ops lift unf hJ hsv₂
    hTd₂ (m := m' + 2 + 1) (by omega)
  obtain ⟨R₂, rR₂, gR₂, loR₂, upR₂⟩ := g_map_unionUO sp sp' up tr mapC mono sub fT fN opsW obW hJ mS₂ mD₂
    (m := m' + 2 + 1) (by omega)
  have run₂ := gupd_runUO hD₂ kD₂' mo₂ hrs₂ sS₂ hrd₂ (mapsDL_static mD₂) shT₂ rT₂ rR₂
  simp only [↓reduceIte] at run₂
  have vals : ∀ {Z₁ Z₂ : Term} {x : GW}, (∀ u, MOfUK Nd Ty Z₁ u → MOfUK Nd Ty Z₂ u) →
      (∃ w, MOfUK Nd Ty Z₁ w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x) →
      ∃ w, MOfUK Nd Ty Z₂ w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x := fun hM ⟨w, hw, κ, hκ, e⟩ =>
    ⟨w, hM w hw, κ, hκ, e⟩
  have tyA : ∀ {x}, TDA Nd L N (n + 1) x → Ty x := fun h => sub (inF h)
  obtain ⟨c, tc, sc, -, uc, lc⟩ := g_static_bounds pl.pk sp lift unf tyA (sub hT) m'
  have pT := g_prec_bounds sp (m := m' + 3) (by omega) lc uc (lower_bound_run gT₂.shape)
    (upper_bound_run (GGT.ubGN gT₂)) tc tc (GGT.lo gT₂) (GGT.up gT₂)
    (fun x h => (sc x).mpr ((sT x).mpr (vals mS₂₁ ((vS₂ x).mp ((loT₂ x).mp h)))))
    (fun x h => (upT₂ x).mpr (Or.inr ((sTd₂ x).mpr (vals mXD ((sT x).mp ((sc x).mp h))))))
  have gY : GGT Nd Tp (.map Yl) := Or.inl ⟨mapC ⟨_, rfl, descrC_mapsDLUK mY sub⟩, Or.inr ⟨_, rfl, mapsDL_static mY⟩⟩
  have pR := ggT_precise_true sp' gY gR₂ (m := m' + 2 + 1) (by omega)
    (fun w hw => by
      rw [lower_static (mapsDL_static mY)]
      exact (mapsDL_iffUO sp sp' up tr (fun h => sub h) mY w).mpr (msem_monoUO (fun u h => by
        obtain ⟨⟨v, hv⟩, h⟩ := (iS₂ u).mp h
        rcases vLo with vLo | nm
        · exact krsM mS₂₁ vLo vne₂ u h
        · exact absurd hv (nm v)) ((loR₂ w).mp hw)))
    (fun w hw => by
      rw [upper_static (mapsDL_static mY)] at hw
      exact (upR₂ w).mpr (msem_monoUO (fun u h => Or.inr ((iD₂ u).mpr ⟨⟨u₀, mXD u₀ hu₀⟩, krsM mXD vUp vne₁ u h⟩))
        ((mapsDL_iffUO sp sp' up tr (fun h => sub h) mY w).mp hw)))
  exact ⟨T₂, R₂, Term.list (se₂ ++ el₂), run₂, pT, pR⟩


end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_precise` keeping or rejecting static values on map types of the laws, from a bound on
(`g_kr_map_precPU`): the parts of both map types and both values are static types of one deep invariant, and the
cores of `RecGroupUpdPrecPUD`/`PUE` apply. -/

/-- The values of an included type of a part are values of the other. -/
theorem suball_denPU {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N (n + 1) K₀) {Ty : Term → Prop}
    (lift : ∀ {x}, TDA Nd L N (n + 1 + 1) x → ∀ w, GDen Nd L N (n + 1 + 1) x w ↔ TDen Nd Ty x w)
    {a b : Term} (ta : TDA Nd L N (n + 1) a) (tb : TDA Nd L N (n + 1) b) (h : SubAllPA a b) :
    ∀ x, TDen Nd Ty a x → TDen Nd Ty b x := fun x hx => by
  have ta' := tda_mono (Nat.le_succ _) ta
  have tb' := tda_mono (Nat.le_succ _) tb
  exact (lift tb' x).mp (h _ _ _ _ _ pl.pk ta' tb' x ((lift ta' x).mpr hx))

/-- `map_update_precise` keeping or rejecting static values on map types of the laws, from a bound on. -/
theorem g_kr_map_precPU {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (d : Nat)
    {X X₂ : List (Term × Term)} (hP : MPartsUP node d X) (hP₂ : MPartsUP node d X₂)
    (kdX : ∀ Dy, mapLookup X (.atom "dynamic") = some Dy → ∃ Dy₂, mapLookup X₂ (.atom "dynamic") = some Dy₂)
    (sLo : SubAllPA (.map (rmDyn X₂)) (.map (rmDyn X))) (sUp : SubAllPA (upper (.map X)) (upper (.map X₂)))
    (sSD : ∀ Dy, mapLookup X (.atom "dynamic") = some Dy → SubAllPA (.map (rmDyn X)) Dy)
    {v₁ v₂ : Term} (cv₁ : Canonical v₁) (hv₁ : «arrows_static?/2» v₁ (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (cv₂ : Canonical v₂) (hv₂ : «arrows_static?/2» v₂ (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (vUp : SubAllPA v₁ v₂)
    (vLo : SubAllPA v₂ v₁ ∨ (rmDyn X₂ = [] ∧ ∃ Dy₂, mapLookup X₂ (.atom "dynamic") = some Dy₂))
    {s : Term} {rk₂ Ds₂ : List String} {neg₂ : Term}
    (hs : GForm s (SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom))) (keep : Bool) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) v₁ = .ok (.atom "false") → ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (keepOp v₁ keep) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X₂) s (keepOp v₂ keep)
          (.atom "true") = .ok (.tuple #[T₂, R₂, er₂]) ∧
        «precise?/2» (D m) T T₂ = .ok (.atom "true") ∧ «precise?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨A, Df, nf, hsf, -, HR⟩ := forms_ofUK hs (modeS keep) (mode_modeS keep)
  obtain ⟨rk, Os, ng, Ds, Do, rfl, gs, -⟩ := gform_strs hs
  obtain ⟨rs, A', hp⟩ := drs_paramsPR hsf
  have HR' : ∀ (v : Term) (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf (gsT rk Os ng Ds Do)
        (keepOp v keep) (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) nf (Df.map Term.atom)) (keepOp v keep) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂ := fun v m bdd dnf st₁ st₂ r₁ r₂ h₁ h₂ =>
    HR m bdd dnf _ st₁ st₂ (by rw [keepOp_cOp] at h₁; exact h₁) (by rw [keepOp_cOp] at h₂; exact h₂)
  have noMaps : ∀ {Nd : List Term} {Ty : Term → Prop} (u : MW GW), ¬MOfUK Nd Ty (.map []) u :=
    fun u ⟨b, hb, _⟩ => by rcases hb with ⟨e, -⟩ | ⟨B, e, hb⟩ <;> cases e; simp [mapLookup] at hb
  have tSof : ∀ {Nd L : List Term} {N : Nat} {Y : List (Term × Term)}, node ∈ Nd → HashD N (· ∈ L) (.map Y) →
      Canonical (.map Y) → (Y = [] ∨
        «arrows_static?/2» (.map Y) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")) →
      TDA Nd L N (d + 1 + 1) (.map Y) := fun mt hh c h => by
    rcases h with e | h
    · rw [e]; exact tda_map descrC_nil hashD_none
    · exact (arrows_static_tda cn mt (d + 1) h c hh).1
  rcases hP with ⟨sX, cX, hXs⟩ | ⟨Dy, hD, cS, hS, cDy, hDy⟩ <;>
    rcases hP₂ with ⟨sX₂, cX₂, hXs₂⟩ | ⟨Dy₂, hD₂, cS₂, hS₂, cDy₂, hDy₂⟩
  · -- Static map types.
    obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_put_setupUO cn rn [.map X, .map X₂, v₁, v₂]
    obtain ⟨tX, -⟩ := arrows_static_tda cn mt (d + 1) hXs cX (hx _ (by simp))
    obtain ⟨tX₂, -⟩ := arrows_static_tda cn mt (d + 1) hXs₂ cX₂ (hx _ (by simp))
    obtain ⟨tV₁, sV₁⟩ := arrows_static_tda cn mt d hv₁ cv₁ (hx _ (by simp))
    obtain ⟨tV₂, sV₂⟩ := arrows_static_tda cn mt d hv₂ cv₂ (hx _ (by simp))
    obtain ⟨K₀, pl⟩ := pkL (d + 1)
    obtain ⟨J₁, hB₁⟩ := part_boundPR (.map X) rk Os ng Ds Do A Df nf
    obtain ⟨J₂, hB₂⟩ := part_boundPR (.map X₂) rk Os ng Ds Do A Df nf
    obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, cg, ops, lift, obT⟩ :=
      lev (d + 1 + 1) (J₁ + J₂ + 1)
    have s21 : GSub Nd L N (d + 1 + 1) (.map X₂) (.map X) := by
      have h := sLo
      rw [rmDyn_static sX, rmDyn_static sX₂] at h
      exact h _ _ _ _ _ pl.pk tX₂ tX
    have s12 : GSub Nd L N (d + 1 + 1) (.map X) (.map X₂) := by
      have h := sUp
      rw [upper_static sX, upper_static sX₂] at h
      exact h _ _ _ _ _ pl.pk tX tX₂
    have vU := suball_denPU pl lift tV₁ tV₂ vUp
    have vL : ∀ x, TDen Nd Ty v₂ x → TDen Nd Ty v₁ x := by
      rcases vLo with h | ⟨-, Dy₂, h⟩
      · exact suball_denPU pl lift tV₂ tV₁ h
      · rw [sX₂] at h; cases h
    refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 11, fun m hm hne T R er run => ?_⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have tyV : Ty v₁ := sub (inF (tda_mono (Nat.le_succ _) tV₁))
    have vne₁ : ∃ x, TDen Nd Ty v₁ x := by
      rw [g_empty1T sp tyV (m := m' + 1) (by omega)] at hne
      by_cases h : ∀ w, ¬TDen Nd Ty v₁ w
      · rw [bp_true.mpr h] at hne; simp [boolAtom] at hne
      · exact Classical.byContradiction fun e => h fun w hw => e ⟨w, hw⟩
    obtain ⟨x₀, hx₀⟩ := vne₁
    rw [keepOp_cOp] at run
    obtain ⟨T₂, R₂, er₂, run₂, pT, pR⟩ := g_kr_prec_ssPU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN cg
      (fun h u => unf h u) tX sX tX₂ sX₂ s21 s12 gs hsf hp tV₁ ⟨x₀, hx₀⟩ sV₁ tV₂ ⟨x₀, vU x₀ hx₀⟩ sV₂ vU vL keep HR'
      (J := J₁ + J₂) (by omega) (part_bound_monoPR (by omega) hB₁) (part_bound_monoPR (by omega) hB₂) (m := m')
      (by omega) run
    exact ⟨T₂, R₂, er₂, by rw [keepOp_cOp]; exact run₂, pT, pR⟩
  · -- A static map type and a less precise gradual one.
    obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_put_setupUO cn rn [.map X, .map (rmDyn X₂), Dy₂, v₁, v₂]
    obtain ⟨tX, -⟩ := arrows_static_tda cn mt (d + 1) hXs cX (hx _ (by simp))
    have tS₂ := tSof mt (hx _ (by simp)) cS₂ hS₂
    obtain ⟨tD₂, shD₂⟩ := arrows_static_tda cn mt (d + 1) hDy₂ cDy₂ (hx _ (by simp))
    obtain ⟨tV₁, sV₁⟩ := arrows_static_tda cn mt d hv₁ cv₁ (hx _ (by simp))
    obtain ⟨tV₂, sV₂⟩ := arrows_static_tda cn mt d hv₂ cv₂ (hx _ (by simp))
    obtain ⟨K₀, pl⟩ := pkL (d + 1)
    obtain ⟨J₁, hB₁⟩ := part_boundPR (.map X) rk Os ng Ds Do A Df nf
    obtain ⟨J₂, hB₂⟩ := part_boundPR (.map (rmDyn X₂)) rk Os ng Ds Do A Df nf
    obtain ⟨J₃, hB₃⟩ := part_boundPR Dy₂ rk Os ng Ds Do A Df nf
    obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, cg, ops, lift, obT⟩ :=
      lev (d + 1 + 1) (J₁ + J₂ + J₃ + 1)
    have s21 : GSub Nd L N (d + 1 + 1) (.map (rmDyn X₂)) (.map X) := by
      have h := sLo
      rw [rmDyn_static sX] at h
      exact h _ _ _ _ _ pl.pk tS₂ tX
    have s12 : GSub Nd L N (d + 1 + 1) (.map X) Dy₂ := by
      have h := sUp
      rw [upper_static sX, upper_dyn hD₂] at h
      exact h _ _ _ _ _ pl.pk tX tD₂
    have vU := suball_denPU pl lift tV₁ tV₂ vUp
    have vL : (∀ x, TDen Nd Ty v₂ x → TDen Nd Ty v₁ x) ∨ ∀ u, ¬MOfUK Nd Ty (.map (rmDyn X₂)) u := by
      rcases vLo with h | ⟨e, -⟩
      · exact Or.inl (suball_denPU pl lift tV₂ tV₁ h)
      · rw [e]; exact Or.inr noMaps
    refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 11, fun m hm hne T R er run => ?_⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have tyV : Ty v₁ := sub (inF (tda_mono (Nat.le_succ _) tV₁))
    have vne₁ : ∃ x, TDen Nd Ty v₁ x := by
      rw [g_empty1T sp tyV (m := m' + 1) (by omega)] at hne
      by_cases h : ∀ w, ¬TDen Nd Ty v₁ w
      · rw [bp_true.mpr h] at hne; simp [boolAtom] at hne
      · exact Classical.byContradiction fun e => h fun w hw => e ⟨w, hw⟩
    obtain ⟨x₀, hx₀⟩ := vne₁
    rw [keepOp_cOp] at run
    obtain ⟨T₂, R₂, er₂, run₂, pT, pR⟩ := g_kr_prec_sgPU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN cg
      (fun h u => unf h u) tX sX hD₂ tS₂ tD₂ shD₂ s21 s12 gs hsf hp tV₁ ⟨x₀, hx₀⟩ sV₁ tV₂ ⟨x₀, vU x₀ hx₀⟩ sV₂ vU vL
      keep HR' (J := J₁ + J₂ + J₃) (by omega) (part_bound_monoPR (by omega) hB₁) (part_bound_monoPR (by omega) hB₂)
      (part_bound_monoPR (by omega) hB₃) (m := m') (by omega) run
    exact ⟨T₂, R₂, er₂, by rw [keepOp_cOp]; exact run₂, pT, pR⟩
  · -- A gradual map type and a static one: excluded.
    obtain ⟨Dy₂, h⟩ := kdX Dy hD
    rw [sX₂] at h; cases h
  · -- Gradual map types.
    obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ :=
      group_put_setupUO cn rn [.map (rmDyn X), Dy, .map (rmDyn X₂), Dy₂, v₁, v₂]
    have tS := tSof mt (hx _ (by simp)) cS hS
    obtain ⟨tD, shD⟩ := arrows_static_tda cn mt (d + 1) hDy cDy (hx _ (by simp))
    have tS₂ := tSof mt (hx _ (by simp)) cS₂ hS₂
    obtain ⟨tD₂, shD₂⟩ := arrows_static_tda cn mt (d + 1) hDy₂ cDy₂ (hx _ (by simp))
    obtain ⟨tV₁, sV₁⟩ := arrows_static_tda cn mt d hv₁ cv₁ (hx _ (by simp))
    obtain ⟨tV₂, sV₂⟩ := arrows_static_tda cn mt d hv₂ cv₂ (hx _ (by simp))
    obtain ⟨K₀, pl⟩ := pkL (d + 1)
    obtain ⟨J₁, hB₁⟩ := part_boundPR (.map (rmDyn X)) rk Os ng Ds Do A Df nf
    obtain ⟨J₂, hB₂⟩ := part_boundPR Dy rk Os ng Ds Do A Df nf
    obtain ⟨J₃, hB₃⟩ := part_boundPR (.map (rmDyn X₂)) rk Os ng Ds Do A Df nf
    obtain ⟨J₄, hB₄⟩ := part_boundPR Dy₂ rk Os ng Ds Do A Df nf
    obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, cg, ops, lift, obT⟩ :=
      lev (d + 1 + 1) (J₁ + J₂ + J₃ + J₄ + 1)
    have sSD' : GSub Nd L N (d + 1 + 1) (.map (rmDyn X)) Dy := sSD Dy hD _ _ _ _ _ pl.pk tS tD
    have s21 : GSub Nd L N (d + 1 + 1) (.map (rmDyn X₂)) (.map (rmDyn X)) := sLo _ _ _ _ _ pl.pk tS₂ tS
    have s12 : GSub Nd L N (d + 1 + 1) Dy Dy₂ := by
      have h := sUp
      rw [upper_dyn hD, upper_dyn hD₂] at h
      exact h _ _ _ _ _ pl.pk tD tD₂
    have vU := suball_denPU pl lift tV₁ tV₂ vUp
    have vL : (∀ x, TDen Nd Ty v₂ x → TDen Nd Ty v₁ x) ∨ ∀ u, ¬MOfUK Nd Ty (.map (rmDyn X₂)) u := by
      rcases vLo with h | ⟨e, -⟩
      · exact Or.inl (suball_denPU pl lift tV₂ tV₁ h)
      · rw [e]; exact Or.inr noMaps
    refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 11, fun m hm hne T R er run => ?_⟩
    have tyV : Ty v₁ := sub (inF (tda_mono (Nat.le_succ _) tV₁))
    have vne₁ : ∃ x, TDen Nd Ty v₁ x := by
      rw [g_empty1T sp tyV (m := m) (by omega)] at hne
      by_cases h : ∀ w, ¬TDen Nd Ty v₁ w
      · rw [bp_true.mpr h] at hne; simp [boolAtom] at hne
      · exact Classical.byContradiction fun e => h fun w hw => e ⟨w, hw⟩
    obtain ⟨x₀, hx₀⟩ := vne₁
    rw [keepOp_cOp] at run
    obtain ⟨T₂, R₂, er₂, run₂, pT, pR⟩ := g_kr_prec_ggPU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN cg
      (fun h u => unf h u) hD hD₂ tS tD shD tS₂ tD₂ shD₂ sSD' s21 s12 gs hsf hp tV₁ ⟨x₀, hx₀⟩ sV₁ tV₂
      ⟨x₀, vU x₀ hx₀⟩ sV₂ vU vL keep HR' (J := J₁ + J₂ + J₃ + J₄) (by omega) (part_bound_monoPR (by omega) hB₁)
      (part_bound_monoPR (by omega) hB₂) (part_bound_monoPR (by omega) hB₃) (part_bound_monoPR (by omega) hB₄)
      (m := m) (by omega) run
    exact ⟨T₂, R₂, er₂, by rw [keepOp_cOp]; exact run₂, pT, pR⟩

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Forcing a static value at a static split and returning the old values, from the run that does not (the
`dnf_oldUG` of `RecGroupUpdOld` for splits whose required atoms are outside the atoms read from a negated set, as for
required atoms inside the set): `dnf_oldPU`. -/

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4))
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
include ob mz obT mono sub fT fN ops inB cv

theorem dnf_oldPU {n : Nat} (hn : K + 4 ≤ n) {v : Term} (hv : B v) (bdd : Term)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (rk : List String) (neg : Term)
    (Ds : List String) (hDs : ∀ s ∈ Ds, s ∈ domainKinds) (st : Term) (R : List String)
    (hR : Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) neg bdd = .ok (Term.list (R.map Term.atom)))
    (hRk : ∀ s ∈ R, s ∉ rk) (hM : fcost lines + Ds.length + rk.length + R.length ≤ M) (Y f : Term)
    (h : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (forceOp v) (.atom "false") st =
        .ok (.tuple #[.map [], Y, .nil, f])) :
    ∃ T er, Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (forceOp v) (.atom "true") st =
        .ok (.tuple #[T, Y, er, f]) ∧ F M T ∧
      (∀ x, den T x ↔ (∃ s ∈ Ds, ∃ L ∈ lines, LineTag den L s x) ∨
        ∃ a, (a ∈ rk ∨ a ∈ R) ∧ ∃ L ∈ lines, LongM den L a (some x)) ∧ (Ds = [] → er = .nil) ∧
      (rk ≠ [] → f = .atom "true") := by
  have hlen : lines.length ≤ fcost lines := len_le_fcost fun L mL => (hl L mL).1
  have m₀ : Erlang.erlang.«--/2» (Term.list (R.map Term.atom)) .nil = .ok (Term.list (R.map Term.atom)) := by
    simp [Erlang.erlang.«--/2», Term.properList?]
  have m₁ : Erlang.erlang.«--/2» (Term.list (R.map Term.atom)) (Term.list (rk.map Term.atom)) =
      .ok (Term.list (R.map Term.atom)) := by
    exact minus_disj R rk hRk
  have m₂ : Erlang.erlang.«++/2» (Term.list (R.map Term.atom)) .nil = .ok (Term.list (R.map Term.atom)) := by
    simpa using append_list (R.map Term.atom) []
  have m₃ : Erlang.erlang.«++/2» (Term.list (Ds.map Term.atom)) .nil = .ok (Term.list (Ds.map Term.atom)) := by
    simpa using append_list (Ds.map Term.atom) []
  let OK := R
  have mOK : ∀ a, a ∈ OK ↔ a ∈ R := fun a => Iff.rfl
  obtain ⟨c, hc⟩ := any_named_okUG ob mz obT mono sub fT fN ops inB (n := n) (by omega) lines hl (by omega) (rk ++ OK)
  have hcb : (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
      #[Term.list lines, Term.list (OK.map Term.atom), Term.list (rk.map Term.atom)]) #[] = .ok (boolAtom c) := by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_static_dnf/6-fun-0-/0».pure]
    simpa [Elixir.Module.Types.Descr.«-map_update_static_dnf/6-fun-0-/3», append_list] using hc
  obtain ⟨f₁, val₁, mis₁, T₁, r₁, hT₁, sT₁, fD₁, mD₁⟩ := upd_domainsUG obT mono sub fT fN ops inB (n := n + 2) (by omega) lines
    (fun L mL => (hl L mL).1) _ ⟨c, hcb⟩ Ds (fN (fcost lines)) hlen (by omega)
  obtain ⟨f₂, val₂, mis₂, T₂, r₂, hT₂, sT₂, fD₂, mD₂⟩ := upd_domainsUG obT mono sub fT fN ops inB (n := n + 2) (by omega) lines
    (fun L mL => (hl L mL).1) _ ⟨c, hcb⟩ [] hT₁ (by omega) (by first | omega | (simp <;> omega))
  obtain ⟨errs, rE⟩ := domain_errors_ok (n + 5) mis₁ fun d md => by
    obtain ⟨s, ms, rfl⟩ := mD₁ d md; exact ⟨s, hDs s ms, rfl⟩
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6» at h ⊢
  simp only [splitT] at h ⊢
  simp [Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«not/1», hR, m₀, m₁, m₂, m₃] at h ⊢
  have r₁' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines)
      (Term.list (Ds.map Term.atom)) (.map []) (.atom "true") (.function false "Elixir.Module.Types.Descr"
        "-map_update_static_dnf/6-fun-0-" 0 #[Term.list lines, Term.list (R.map Term.atom), Term.list (rk.map Term.atom)]) =
      .ok (.tuple #[boolAtom f₁, Term.list val₁, Term.list mis₁, T₁]) := r₁
  have r₂' : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 6)) (Term.list lines) .nil T₁ (.atom "true")
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0
        #[Term.list lines, Term.list (R.map Term.atom), Term.list (rk.map Term.atom)]) =
      .ok (.tuple #[boolAtom f₂, Term.list val₂, Term.list mis₂, T₂]) := r₂
  have rE' : Erlang.lists.«map/2» (D (n + 6))
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list mis₁) =
      .ok (Term.list errs) := rE
  have f₂0 : f₂ = Bool.false := fD₂ rfl
  subst f₂0
  simp only [r₁', r₂', rE', Lynx.Except.ok_bind]
  by_cases hD : Ds = []
  · subst hD
    obtain rfl : f₁ = Bool.false := fD₁ rfl
    simp [boolAtom, Lynx.Except.orElse, Term.list] at h ⊢
    obtain ⟨X, hX, h⟩ := bind_ok h
    have hb : X.2 = .atom "false" ∨ X.2 = .atom "true" := by
      clear h
      simp only [bind, Except.bind, Except.tryWith] at hX
      repeat' split at hX
      all_goals first | (cases hX; done) | (injection hX with hX; subst hX; simp) | skip
      all_goals done
    rw [hX]; simp only [Lynx.Except.ok_bind]
    obtain ⟨B96, hB, h⟩ := bind_ok h
    rw [hB]; simp only [Lynx.Except.ok_bind]
    obtain ⟨Bl, rfl⟩ : ∃ Bl : List Term, B96 = Term.list Bl := by
      clear h
      split at hB
      · obtain ⟨y, -, hB⟩ := bind_ok hB; cases hB; exact ⟨[y], rfl⟩
      · cases hB; exact ⟨[], rfl⟩
      · cases hB
    obtain ⟨B', f', T', e0, e1, hT', sT', ef'⟩ := named_oldUG ob mz obT mono sub ops inB cv (n := n + 2) (by omega) hv lines hl Bool.true st Bool.true rk
      Bl Bool.false (.map []) .nil T₂ (Term.list errs) _ hT₂ (by simp) (by first | omega | (simp <;> omega))
    have e0' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
        (.tuple #[.map [], Term.list Bl, .nil, .atom "false"]) (Term.list lines) (Term.list (rk.map Term.atom))
        (forceOp v) (.atom "true") st (.atom "false") (.atom "true") =
        .ok (.tuple #[.map [], Term.list B', .nil, boolAtom f']) := by simpa using e0
    have e1' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
        (.tuple #[T₂, Term.list Bl, Term.list errs, .atom "false"]) (Term.list lines) (Term.list (rk.map Term.atom))
        (forceOp v) (.atom "true") st (.atom "true") (.atom "true") =
        .ok (.tuple #[T', Term.list B', Term.list errs, boolAtom f']) := by simpa using e1
    rw [e0'] at h; rw [e1']; simp only [Lynx.Except.ok_bind] at h ⊢
    obtain ⟨bd, ebd⟩ : ∃ bd : Bool, X.2 = boolAtom bd := by
      rcases hb with hb | hb
      · exact ⟨Bool.false, hb⟩
      · exact ⟨Bool.true, hb⟩
    rw [ebd] at h ⊢
    obtain ⟨B'', f'', T'', e2, e3, hT'', sT'', ef''⟩ := named_oldUG ob mz obT mono sub ops inB cv (n := n + 2) (by omega) hv lines hl Bool.false st bd R
      B' f' (.map []) .nil T' (Term.list errs) _ hT' (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))
    have e2' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
        (.tuple #[.map [], Term.list B', .nil, boolAtom f']) (Term.list lines) (Term.list (R.map Term.atom))
        (forceOp v) (.atom "false") st (.atom "false") (boolAtom bd) =
        .ok (.tuple #[.map [], Term.list B'', .nil, boolAtom f'']) := by simpa using e2
    have e3' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
        (.tuple #[T', Term.list B', Term.list errs, boolAtom f']) (Term.list lines) (Term.list (R.map Term.atom))
        (forceOp v) (.atom "false") st (.atom "true") (boolAtom bd) =
        .ok (.tuple #[T'', Term.list B'', Term.list errs, boolAtom f'']) := by simpa using e3
    rw [e2'] at h; rw [e3']; simp only [Lynx.Except.ok_bind] at h ⊢
    obtain ⟨u, hu, h⟩ := bind_ok h
    rw [hu]; simp only [Lynx.Except.ok_bind]
    have fY : ∀ Y', (Except.ok (Term.tuple #[.map [], Y', .nil, boolAtom f'']) : Except Exception Term) =
        Except.ok (Term.tuple #[.map [], Y, .nil, f]) →
        f = boolAtom f'' := fun Y' e => by simp at e; exact e.2.symm
    refine ⟨T'', Term.list errs, ?_, lvl_le mono (by first | omega | (simp <;> omega)) hT'', fun x => ?_, ?_, fun hk => ?_⟩
    · split at h <;> simp_all
    · rw [sT'', sT', sT₂, sT₁]
      simp only [ob.den_none x, false_or, List.not_mem_nil, false_and, exists_false, or_false]
      constructor
      · rintro (⟨a, ma, hh⟩ | ⟨a, ma, hh⟩)
        · exact ⟨a, Or.inl ma, hh⟩
        · exact ⟨a, Or.inr ma, hh⟩
      · rintro ⟨a, ma | ma, hh⟩
        · exact Or.inl ⟨a, ma, hh⟩
        · exact Or.inr ⟨a, ma, hh⟩
    · obtain rfl : mis₁ = [] := by
        cases mis₁ with
        | nil => rfl
        | cons d ds => obtain ⟨s, ms, -⟩ := mD₁ d List.mem_cons_self; simp at ms
      simp [Erlang.lists.«map/2», Erlang.erlang.«is_function/2»] at rE'
      cases errs with
      | nil => rfl
      | cons e es => simp [Term.list] at rE'
    · have : f = boolAtom f'' := by split at h <;> exact fY _ h
      rw [this, ef'', ef']
      cases rk with
      | nil => exact absurd rfl hk
      | cons a rk => simp
  · have dsCmp : Term.compare ((Term.list (Ds.map Term.atom)).fuel .nil) (Term.list (Ds.map Term.atom)) .nil ≠ .eq := by
      cases Ds with
      | nil => exact absurd rfl hD
      | cons d ds => rw [Lynx.Term.compare_step]; simp [Lynx.Term.Compare.compareStep, Term.list]
    cases f₁ <;> simp [boolAtom, Lynx.Except.orElse, dsCmp] at h ⊢
    all_goals (
      obtain ⟨X, hX, h⟩ := bind_ok h
      have hb : X.2 = .atom "false" ∨ X.2 = .atom "true" := by
        clear h
        simp only [bind, Except.bind, Except.tryWith] at hX
        repeat' split at hX
        all_goals first | (cases hX; done) | (injection hX with hX; subst hX; simp) | skip
        all_goals done
      rw [hX]; simp only [Lynx.Except.ok_bind]
      obtain ⟨B96, hB, h⟩ := bind_ok h
      rw [hB]; simp only [Lynx.Except.ok_bind]
      obtain ⟨Bl, rfl⟩ : ∃ Bl : List Term, B96 = Term.list Bl := by
        clear h
        split at hB
        · obtain ⟨y, -, hB⟩ := bind_ok hB; cases hB; exact ⟨[y], rfl⟩
        · cases hB; exact ⟨[], rfl⟩
        · cases hB
      obtain ⟨B', f', T', e0, e1, hT', sT', ef'⟩ := named_oldUG ob mz obT mono sub ops inB cv (n := n + 2) (by omega) hv lines hl Bool.true st Bool.true rk
        Bl Bool.true (.map []) .nil T₂ (Term.list errs) _ hT₂ (by simp) (by first | omega | (simp <;> omega))
      have e0' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
          (.tuple #[.map [], Term.list Bl, .nil, .atom "true"]) (Term.list lines) (Term.list (rk.map Term.atom))
          (forceOp v) (.atom "true") st (.atom "false") (.atom "true") =
          .ok (.tuple #[.map [], Term.list B', .nil, boolAtom f']) := by simpa using e0
      have e1' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
          (.tuple #[T₂, Term.list Bl, Term.list errs, .atom "true"]) (Term.list lines) (Term.list (rk.map Term.atom))
          (forceOp v) (.atom "true") st (.atom "true") (.atom "true") =
          .ok (.tuple #[T', Term.list B', Term.list errs, boolAtom f']) := by simpa using e1
      rw [e0'] at h; rw [e1']; simp only [Lynx.Except.ok_bind] at h ⊢
      obtain ⟨bd, ebd⟩ : ∃ bd : Bool, X.2 = boolAtom bd := by
        rcases hb with hb | hb
        · exact ⟨Bool.false, hb⟩
        · exact ⟨Bool.true, hb⟩
      rw [ebd] at h ⊢
      obtain ⟨B'', f'', T'', e2, e3, hT'', sT'', ef''⟩ := named_oldUG ob mz obT mono sub ops inB cv (n := n + 2) (by omega) hv lines hl Bool.false st bd R
        B' f' (.map []) .nil T' (Term.list errs) _ hT' (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))
      have e2' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
          (.tuple #[.map [], Term.list B', .nil, boolAtom f']) (Term.list lines) (Term.list (R.map Term.atom))
          (forceOp v) (.atom "false") st (.atom "false") (boolAtom bd) =
          .ok (.tuple #[.map [], Term.list B'', .nil, boolAtom f'']) := by simpa using e2
      have e3' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6))
          (.tuple #[T', Term.list B', Term.list errs, boolAtom f']) (Term.list lines) (Term.list (R.map Term.atom))
          (forceOp v) (.atom "false") st (.atom "true") (boolAtom bd) =
          .ok (.tuple #[T'', Term.list B'', Term.list errs, boolAtom f'']) := by simpa using e3
      rw [e2'] at h; rw [e3']; simp only [Lynx.Except.ok_bind] at h ⊢
      obtain ⟨u, hu, h⟩ := bind_ok h
      rw [hu]; simp only [Lynx.Except.ok_bind]
      have fY : ∀ Y', (Except.ok (Term.tuple #[.map [], Y', .nil, boolAtom f'']) : Except Exception Term) =
          Except.ok (Term.tuple #[.map [], Y, .nil, f]) →
          f = boolAtom f'' := fun Y' e => by simp at e; exact e.2.symm
      refine ⟨T'', Term.list errs, ?_, lvl_le mono (by first | omega | (simp <;> omega)) hT'', fun x => ?_, ?_, fun hk => ?_⟩
      · split at h <;> simp_all
      · rw [sT'', sT', sT₂, sT₁]
        simp only [ob.den_none x, false_or, List.not_mem_nil, false_and, exists_false, or_false]
        constructor
        · rintro ((hy | ⟨a, ma, hh⟩) | ⟨a, ma, hh⟩)
          · exact Or.inl hy
          · exact Or.inr ⟨a, Or.inl ma, hh⟩
          · exact Or.inr ⟨a, Or.inr ma, hh⟩
        · rintro (hy | ⟨a, ma | ma, hh⟩)
          · exact Or.inl (Or.inl hy)
          · exact Or.inl (Or.inr ⟨a, ma, hh⟩)
          · exact Or.inr ⟨a, ma, hh⟩
      · intro hD'; exact absurd hD' hD
      · have : f = boolAtom f'' := by split at h <;> exact fY _ h
        rw [this, ef'', ef']
        cases rk with
        | nil => exact absurd rfl hk
        | cons a rk => simp)

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Forcing a static value and returning the old values at the split of a gradual key type runs on every static map
type of a group (`g_static_gs_forcePU`): the put at the static split requiring its atoms and kinds runs
(`gdnf_split`, `gdnf_req`), so does the update returning the old values (`dnf_oldPU`), and the one at the split
follows it. -/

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
theorem g_static_gs_forcePU {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b)
    (fb : MField (TDA Nd L N n) b) {rk Os : List String} {ng : Term} {Ds Do : List String}
    (gs : GSplit rk Os ng Ds Do) {v : Term} (hv : TDA Nd L N n v)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) {M' : Nat}
    (hM' : M' < M)
    (hMk : ∀ R, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) ng b = .ok (Term.list R)) →
      dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) (rk ++ Os).length +
        2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + (Ds ++ Do).length + (rk ++ Os).length + R.length ≤ M')
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Bool) :
    ∃ res, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map X) (gsT rk Os ng Ds Do)
      (forceOp v) (.atom "true") (boolAtom st) = .ok res := by
  have hmd : Mode "force" := Or.inl rfl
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
  have sv' : v = .atom "term" ∨ ∃ Z, v = .map Z := sv.imp id fun ⟨Z, e, _⟩ => ⟨Z, e⟩
  have hk : ∀ lines : List Term, (∀ Ln ∈ lines, MLine (TDA Nd L N n) Ln ∧ ∃ w, InMLine (TDen Nd Ty) Ln w) →
      2 * fcost lines ≤ M' → ∀ (bo : Term) (a : String) (r : Term),
      Elixir.Module.Types.Descr.«map_update_named_key/5» (D (k + 8 + 1)) (Term.list lines) (.atom a)
        (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], .atom "force"]) bo (.atom "true") =
        .ok r → ∃ (ba : List Term) (t : Term) (o : Bool), r = .tuple #[Term.list ba, .tuple #[t, boolAtom o]] := by
    intro lines hl hc bo a r h
    obtain ⟨bd, rfl⟩ := nk_bo_boolPR h
    obtain ⟨ba, Fo, rb, hF, -⟩ := hk_forceUG ob' mz obT' mono sub opsA inB cv (n := k + 4 + 2) (by omega)
      (tda_mono (Nat.le_refl _) hv) lines hl hc bd a
    rw [show k + 8 + 1 = k + 4 + 2 + 3 by omega] at h
    rw [rb] at h
    obtain ⟨t, o, rfl, -⟩ := hF
    cases h
    exact ⟨ba, t, o, rfl⟩
  obtain ⟨res', rs', -⟩ := upd_staticGBW ob' esem jops jsem
      (Q := fun _ _ => True) (s := gsT rk Os ng Ds Do) (op := forceOp v) (f₁ := .atom "true")
      (f₂ := .atom "true") gs.na (n := k + 4) (by omega) hb fb (fun lines hl hne hc inB' hneg => by
        have sbd : ∀ w, denMF Ty (TDen Nd Ty) b w = Bool.true ↔ ∃ L ∈ lines, InMLine (TDen Nd Ty) L w :=
          fun w => by rw [← cv fb w]; exact inB' w
        have hc2 : 2 * fcost lines ≤ M' := by
          have := hMk R₀ rR₀; omega
        have hdp : negLvl lines + fcost lines + (rk ++ Os).length + 1 ≤ M' := by
          have h1 := dputLvl_le (fun Ln mL => (hl Ln mL).1) hc (List.replicate (rk ++ Os).length Term.nil)
          have h2 := hMk R₀ rR₀
          simp only [dputLvl, List.length_replicate] at h1
          omega
        rcases gs.ok.hneg with rfl | ⟨N', rfl⟩
        · have hna : "atom" ∉ Ds ++ Do := fun mm => by
            obtain ⟨N', e⟩ := gs.ok.hatom.mp (List.mem_map_of_mem mm); cases e
          have okN : SplitOk ((rk ++ Os).map Term.atom) (.atom "nil") ((Ds ++ Do).map Term.atom) :=
            ⟨fun r mr => by obtain ⟨s, -, rfl⟩ := List.mem_map.mp mr; exact ⟨s, rfl⟩, Or.inl rfl, gs.ok.hds,
              gs.ok.hatom⟩
          obtain ⟨Y₀, f₀, run₀, -, -⟩ := (gdnf_split okN (fun N' e => by cases e)).run ob' mz obT' mono sub fT fN
            opsA inB subcB cv b lines hl hne (tda_mono (Nat.le_refl _) hv) sv' (fun N' e => by cases e)
            (by simpa using hdp)
          have hR0 : Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (k + 4 + 6)) (.atom "nil") b =
              .ok (Term.list (([] : List String).map Term.atom)) := by
            simp [Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», Term.list]
          obtain ⟨T, er, run, -⟩ := dnf_oldPU ob' mz obT' mono sub fT fN opsA inB cv (n := k + 4) (by omega)
            (tda_mono (Nat.le_refl _) hv) b lines hl (rk ++ Os) (.atom "nil") (Ds ++ Do) hDs (.atom "true") []
            hR0 (by simp) (by
              have h1 := hMk R₀ rR₀
              simp only [List.length_nil]; omega) Y₀ f₀ (run₀ (k + 4) (by omega))
          simp only [splitT, List.map_append] at run
          obtain ⟨T', Y', er', f', run'⟩ := dnf_nil_exPR (k + 8) b (Term.list lines) rk Os _ _ hD _ "force" hmd
            Bool.true (hk lines hl hc2) run
          exact ⟨T', Y', er', f', run', trivial⟩
        · obtain rfl := gs.os N' rfl
          have hat : "atom" ∈ Ds ++ Do := by
            obtain ⟨s, ms, e⟩ := List.mem_map.mp (gs.ok.hatom.mpr ⟨N', rfl⟩); cases e; exact ms
          obtain ⟨hNa', ks', hR', hks', lnKS⟩ := hneg N' rfl
          have eR : R₀ = ks'.map Term.atom := list_inj (Except.ok.inj ((rR₀ (k + 9)).symm.trans hR'))
          obtain ⟨Y₀, f₀, run₀, -, -⟩ := (gdnf_req (A := rk) (ds := (Ds ++ Do).map Term.atom) (ods := [])
            (fun d md' => gs.ok.hds d (by simpa using md'))
            (by simpa using List.mem_map_of_mem (f := Term.atom) hat) (gs.rk N' rfl)).run ob' mz obT' mono sub fT fN
            opsA inB subcB cv b lines hl hne (tda_mono (Nat.le_refl _) hv) sv'
            (fun N'' e => by
              cases e
              exact ⟨hNa', ks', fun n' _ => by rw [← eR]; exact rR₀ (n' + 5), hks', lnKS⟩)
            (by simpa using hdp)
          obtain ⟨T, er, run, -⟩ := dnf_oldPU ob' mz obT' mono sub fT fN opsA inB cv (n := k + 4) (by omega)
            (tda_mono (Nat.le_refl _) hv) b lines hl rk (.map N') (Ds ++ Do) hDs (.atom "true") ks'
            hR' (fun s ms mr => (gs.rk N' rfl s mr) (hks' s ms)) (by
              have h1 := hMk R₀ rR₀
              rw [eR] at h1; simp only [List.length_map, List.append_nil] at h1; omega) Y₀ f₀
            (by simpa [splitT, Term.list] using run₀ (k + 4) (by omega))
          simp only [splitT, List.map_append] at run
          obtain ⟨T', Y', er', f', run'⟩ := dnf_neg_exPR (k + 8) b (Term.list lines) rk N' _ _ hD _ "force" hmd
            Bool.true (hk lines hl hc2) ks' hR' run
          exact ⟨T', Y', er', f', run', trivial⟩)
  cases st
  · obtain ⟨r₂, h₂, -⟩ := static_st_exUP (k + 8) (.map X) _ _ _ _ _ _ hmd rs'
    exact ⟨r₂, h₂⟩
  · exact ⟨res', rs'⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Forcing, the run of `map_update_static_dnf/6` returning the old values gives the run that does not, with the same
maps and the same found flag (`dnf_rt_exPU`, `static_rt_exPU`): the named keys read no old fields, and every key read
sets the flag in both. -/

/-- Accumulators of `map_update_named_keys/8` with the same maps and the same boolean flag, the second without values
or errors. -/
def RelBFPU (x y : Term) : Prop :=
  ∃ (v₁ bd e₁ : Term) (f : Bool), x = .tuple #[v₁, bd, e₁, boolAtom f] ∧ y = .tuple #[.map [], bd, .nil, boolAtom f]

theorem nkey_ovPU (d : Dispatcher) (dnf key v : Term) (bld : Bool) {bds o : Term}
    (h : Elixir.Module.Types.Descr.«map_update_named_key/5» d dnf key (forceOp v) (boolAtom bld) (.atom "true") =
      .ok (.tuple #[bds, o])) :
    Elixir.Module.Types.Descr.«map_update_named_key/5» d dnf key (forceOp v) (boolAtom bld) (.atom "false") =
      .ok (.tuple #[bds, .atom "nil"]) := by
  unfold Elixir.Module.Types.Descr.«map_update_named_key/5» at h ⊢
  cases bld <;> simp [boolAtom, Lynx.Term.isMember] at h ⊢ <;> simp only [bind, Except.bind] at h ⊢
  all_goals
    repeat' (split at h <;> (try (cases h; done)))
  all_goals
    simp only [Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at h
  all_goals
    obtain ⟨rfl, -, -⟩ := h
    first | rfl | simp_all

set_option maxHeartbeats 4000000 in
theorem nk_step_rtPU (d : Dispatcher) (dnf v req st key : Term) (bo : Term)
    (hreq : req = .atom "true" ∨ req = .atom "false") {x y x' : Term} (hxy : RelBFPU x y)
    (h₁ : Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9» d dnf (forceOp v) req st bo
      (.atom "true") (.atom "true") key x = .ok x') :
    ∃ y', Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9» d dnf (forceOp v) req st bo
      (.atom "false") (.atom "true") key y = .ok y' ∧ RelBFPU x' y' := by
  obtain ⟨v₁, bd, e₁, f, rfl, rfl⟩ := hxy
  obtain ⟨bds, o, hk⟩ : ∃ bds o, Elixir.Module.Types.Descr.«map_update_named_key/5» d dnf key (forceOp v)
      bo (.atom "true") = .ok (.tuple #[bds, o]) := by
    simp only [Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9»] at h₁
    cases hr : Elixir.Module.Types.Descr.«map_update_named_key/5» d dnf key (forceOp v) bo (.atom "true") with
    | error e => simp [hr] at h₁
    | ok r =>
      simp only [hr, Lynx.Except.ok_bind] at h₁
      split at h₁
      · rename_i a b; exact ⟨a, b, rfl⟩
      · simp at h₁
  obtain ⟨b, rfl⟩ := nk_bo_boolPR hk
  have hk' := nkey_ovPU d dnf key v b hk
  simp only [Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9», hk, hk', Lynx.Except.ok_bind] at h₁ ⊢
  cases hb : Erlang.erlang.«++/2» bds bd with
  | error e => simp [hb] at h₁
  | ok B =>
    simp only [hb, Lynx.Except.ok_bind] at h₁ ⊢
    refine ⟨_, rfl, ?_⟩
    simp only [bind, Except.bind, Lynx.Except.guard, pure, Except.pure, Lynx.Except.tryWith] at h₁
    split at h₁
    · simp only [Except.ok.injEq] at h₁; subst h₁; exact ⟨_, _, _, Bool.true, rfl, rfl⟩
    · rename_i t opt
      cases hu : Elixir.Module.Types.Descr.«opt_union/2» d t v₁ with
      | error e => simp [hu, Lynx.Term.isMember] at h₁
      | ok U =>
        rcases hreq with rfl | rfl <;> cases f <;>
          simp [hu, Lynx.Term.isMember, Lynx.Except.andAlso, Lynx.Except.orElse, boolAtom, Erlang.erlang.«not/1»] at h₁ <;>
          subst h₁ <;> exact ⟨_, _, _, Bool.true, rfl, rfl⟩
    · simp at h₁

theorem nk_rtPU (m' m : Nat) (hm : m' = m + 1) (dnf v req st : Term) (bo : Term) (hreq : req = .atom "true" ∨ req = .atom "false")
    (keys : Term) {x y x' : Term} (hxy : RelBFPU x y)
    (h₁ : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D m') x dnf keys (forceOp v) req st
      (.atom "true") bo = .ok x') :
    ∃ y', Elixir.Module.Types.Descr.«map_update_named_keys/8» (D m') y dnf keys (forceOp v) req st
      (.atom "false") bo = .ok y' ∧ RelBFPU x' y' := by
  subst hm
  simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
    Lynx.Except.orElse, Erlang.erlang.«not/1»] at h₁ ⊢
  refine foldl_exUP RelBFPU _ (fun k a b a' hab e => ?_) keys x y hxy h₁
  rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_keys/8-fun-0-/2».pure] at e ⊢
  exact nk_step_rtPU _ dnf v req st k bo hreq hab e

/-- The results of forcing returning the old values and not: `:badmap` both, or the same maps and found flag. -/
def RtRelPU (r r' : Term) : Prop :=
  (r = .atom "badmap" ∧ r' = .atom "badmap") ∨
    ∃ T Y er f, r = .tuple #[T, Y, er, f] ∧ r' = .tuple #[.map [], Y, .nil, f]

set_option maxHeartbeats 8000000 in
theorem dnf_rt_exPU (m : Nat) (bdd dnf Rk Ok neg : Term) (Dr Do : List Term) (v st : Term) {r : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
      (.tuple #[Rk, Ok, neg, Term.list Dr, Term.list Do]) (forceOp v) (.atom "true") st = .ok r) :
    ∃ r', Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
      (.tuple #[Rk, Ok, neg, Term.list Dr, Term.list Do]) (forceOp v) (.atom "false") st = .ok r' ∧ RtRelPU r r' := by
  have gnil : ∀ a cb, Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf .nil a (.atom "true") cb =
      .ok (.tuple #[.atom "false", .nil, .nil, a]) := fun a cb => by
    simp [Elixir.Module.Types.Descr.«map_update_get_domains/5», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  have hE : (Dr ++ Do).isEmpty = Bool.true ∨ (Dr ++ Do).isEmpty = Bool.false := by
    cases (Dr ++ Do).isEmpty <;> simp
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6» at h₁ ⊢
  simp [Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Erlang.erlang.«not/1», Lynx.Term.isMember,
    Lynx.Except.andAlso, append_list, eqnilPR] at h₁ ⊢
  simp only [bind, Except.bind] at h₁ ⊢
  -- The prefix shared by both runs.
  split at h₁ <;> (try (cases h₁; done))
  rename_i ks hks
  try simp only [hks]
  split at h₁ <;> (try (cases h₁; done))
  rename_i k1 hk1
  try simp only [hk1]
  split at h₁ <;> (try (cases h₁; done))
  rename_i k2 hk2
  try simp only [hk2]
  split at h₁ <;> (try (cases h₁; done))
  rename_i k3 hk3
  try simp only [hk3]
  -- The domains of the first run.
  split at h₁ <;> (try (cases h₁; done))
  rename_i G hG
  obtain ⟨g₁, V₁, M₁, a₁, rfl, hg₁, -⟩ := gd_bool (m + 1) _ _ _ _ _ hG
  simp only at h₁
  obtain ⟨G', hG'⟩ : ∃ G', Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list Do) a₁
      (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0 #[dnf, k3, Rk]) =
      .ok G' := by
    cases h : Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (m + 2)) dnf (Term.list Do) a₁
        (.atom "true") (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-0-" 0 #[dnf, k3, Rk]) with
    | error e => simp [h] at h₁
    | ok G => exact ⟨G, rfl⟩
  obtain ⟨g₁', V₁', M₁', a₁', rfl, hg₁', -⟩ := gd_bool (m + 1) _ _ _ _ _ hG'
  simp only [hG'] at h₁
  obtain ⟨E, hEr⟩ : ∃ E, Erlang.lists.«map/2» (D (m + 2))
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list M₁) = .ok E := by
    cases h : Erlang.lists.«map/2» (D (m + 2))
        (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list M₁) with
    | error e => simp [h] at h₁
    | ok E => exact ⟨E, rfl⟩
  simp only [hEr] at h₁
  obtain ⟨F, hF, bF⟩ := orElse_boolT hg₁ hg₁'
  simp only [hF] at h₁
  simp only [eqnilPR] at h₁ ⊢
  have oT : Lynx.Except.orElse (.ok F) (.ok (.atom "true")) true = .ok (.atom "true") := by
    rcases bF with rfl | rfl <;> rfl
  rcases hE with e | e
  · -- No domains: the first run's flag is unset.
    have eD : Dr = [] ∧ Do = [] := by simpa using e
    obtain ⟨rfl, rfl⟩ := eD
    simp only [Term.list, gnil, Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at hG hG'
    obtain ⟨rfl, -, -, rfl⟩ := hG
    obtain ⟨rfl, -, -, rfl⟩ := hG'
    simp only [List.append_nil, List.isEmpty_nil] at h₁ ⊢
    simp [Lynx.Except.orElse] at hF
    subst hF
    simp at h₁ ⊢
    try simp only [bind, Except.bind] at h₁ ⊢
    repeat' (split at h₁ <;> (try (cases h₁; done)) <;> (try simp only [*]))
    all_goals
      first
        | (obtain ⟨y₁, hy₁, r₁⟩ := nk_rtPU (m + 2) (m + 1) rfl dnf v (.atom "true") st (.atom "true") (Or.inl rfl) Rk
              (x := .tuple #[_, _, _, .atom "true"]) (y := .tuple #[.map [], _, .nil, .atom "true"])
              ⟨_, _, _, Bool.true, rfl, rfl⟩ (by with_reducible assumption)
           rw [hy₁]
           obtain ⟨y₂, hy₂, r₂⟩ := nk_rtPU (m + 2) (m + 1) rfl dnf v (.atom "false") st _ (Or.inr rfl) k3 r₁ (by with_reducible assumption)
           obtain ⟨u₁, bd, e₁', fl, he, rfl⟩ := r₂
           simp only [hy₂]
           simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at he
           obtain ⟨rfl, rfl, rfl, rfl⟩ := he
           simp only [*]
           simp only [Except.ok.injEq] at h₁
           subst h₁
           exact ⟨_, rfl, Or.inr ⟨_, _, _, _, rfl, rfl⟩⟩)
        | (obtain ⟨y₁, hy₁, r₁⟩ := nk_rtPU (m + 2) (m + 1) rfl dnf v (.atom "true") st (.atom "true") (Or.inl rfl) Rk
              (x := .tuple #[_, _, _, .atom "false"]) (y := .tuple #[.map [], _, .nil, .atom "false"])
              ⟨_, _, _, Bool.false, rfl, rfl⟩ (by with_reducible assumption)
           rw [hy₁]
           obtain ⟨y₂, hy₂, r₂⟩ := nk_rtPU (m + 2) (m + 1) rfl dnf v (.atom "false") st _ (Or.inr rfl) k3 r₁ (by with_reducible assumption)
           obtain ⟨u₁, bd, e₁', fl, he, rfl⟩ := r₂
           simp only [hy₂]
           simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at he
           obtain ⟨rfl, rfl, rfl, rfl⟩ := he
           simp only [*]
           simp only [Except.ok.injEq] at h₁
           subst h₁
           exact ⟨_, rfl, Or.inr ⟨_, _, _, _, rfl, rfl⟩⟩)
  · rw [e] at h₁ ⊢
    simp [oT] at h₁ ⊢
    try simp only [bind, Except.bind] at h₁ ⊢
    repeat' (split at h₁ <;> (try (cases h₁; done)) <;> (try simp only [*]))
    all_goals
      first
        | (obtain ⟨y₁, hy₁, r₁⟩ := nk_rtPU (m + 2) (m + 1) rfl dnf v (.atom "true") st (.atom "true") (Or.inl rfl) Rk
              (x := .tuple #[_, _, _, .atom "true"]) (y := .tuple #[.map [], _, .nil, .atom "true"])
              ⟨_, _, _, Bool.true, rfl, rfl⟩ (by with_reducible assumption)
           rw [hy₁]
           obtain ⟨y₂, hy₂, r₂⟩ := nk_rtPU (m + 2) (m + 1) rfl dnf v (.atom "false") st _ (Or.inr rfl) k3 r₁ (by with_reducible assumption)
           obtain ⟨u₁, bd, e₁', fl, he, rfl⟩ := r₂
           simp only [hy₂]
           simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at he
           obtain ⟨rfl, rfl, rfl, rfl⟩ := he
           simp only [*]
           simp only [Except.ok.injEq] at h₁
           subst h₁
           exact ⟨_, rfl, Or.inr ⟨_, _, _, _, rfl, rfl⟩⟩)
        | (obtain ⟨y₁, hy₁, r₁⟩ := nk_rtPU (m + 2) (m + 1) rfl dnf v (.atom "true") st (.atom "true") (Or.inl rfl) Rk
              (x := .tuple #[_, _, _, .atom "false"]) (y := .tuple #[.map [], _, .nil, .atom "false"])
              ⟨_, _, _, Bool.false, rfl, rfl⟩ (by with_reducible assumption)
           rw [hy₁]
           obtain ⟨y₂, hy₂, r₂⟩ := nk_rtPU (m + 2) (m + 1) rfl dnf v (.atom "false") st _ (Or.inr rfl) k3 r₁ (by with_reducible assumption)
           obtain ⟨u₁, bd, e₁', fl, he, rfl⟩ := r₂
           simp only [hy₂]
           simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at he
           obtain ⟨rfl, rfl, rfl, rfl⟩ := he
           simp only [*]
           simp only [Except.ok.injEq] at h₁
           subst h₁
           exact ⟨_, rfl, Or.inr ⟨_, _, _, _, rfl, rfl⟩⟩)

theorem static_rt_ex_nePU (m : Nat) (Z Rk Ok neg : Term) (Dr Do : List Term) (v st : Term)
    (hd : Z ≠ .atom "term") {r : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 2)) Z
      (.tuple #[Rk, Ok, neg, Term.list Dr, Term.list Do]) (forceOp v) (.atom "true") st = .ok r) :
    ∃ r', Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 2)) Z
      (.tuple #[Rk, Ok, neg, Term.list Dr, Term.list Do]) (forceOp v) (.atom "false") st = .ok r' ∧ RtRelPU r r' := by
  rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at h₁ ⊢
  simp only [bind, Except.bind, Lynx.Except.guard, pure, Except.pure, Lynx.Except.tryWith] at h₁ ⊢
  repeat' (split at h₁ <;> (try (cases h₁; done)) <;> (try simp only [*]))
  all_goals first
    | exact dnf_rt_exPU m _ _ Rk Ok neg Dr Do v _ h₁
    | (simp only [Except.ok.injEq] at h₁; subst h₁; exact ⟨_, rfl, Or.inl ⟨rfl, rfl⟩⟩)
    | (simp only [Except.ok.injEq] at h₁; subst h₁; exact ⟨_, rfl, Or.inr ⟨_, _, _, _, rfl, rfl⟩⟩)
    | exact absurd rfl hd

theorem static_rt_exPU (m : Nat) (Z Rk Ok neg : Term) (Dr Do : List Term) (v st : Term) {r : Term}
    (h₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 2)) Z
      (.tuple #[Rk, Ok, neg, Term.list Dr, Term.list Do]) (forceOp v) (.atom "true") st = .ok r) :
    ∃ r', Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 2)) Z
      (.tuple #[Rk, Ok, neg, Term.list Dr, Term.list Do]) (forceOp v) (.atom "false") st = .ok r' ∧ RtRelPU r r' := by
  by_cases h : Z = .atom "term"
  · subst h
    rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at h₁ ⊢
    simp only at h₁ ⊢
    exact static_rt_ex_nePU m _ _ _ _ _ _ _ _ (by simp) h₁
  · exact static_rt_ex_nePU m Z _ _ _ _ _ _ _ h h₁

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Forcing a static value at the split of a gradual key type on a part of a map type of a group (`g_part_forcePU`):
the run exists for either static flag, and its old values and flag are those `OldDelUO` gives. -/

/-- The bounds of the levels of a part, for forcing at the split of a gradual key type. -/
def PartBoundFPU (Z : Term) (rk Os : List String) (ng : Term) (Ds Do : List String) (J : Nat) : Prop :=
  ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
    ((∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) ng b = .ok (Term.list R)) →
      dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) (rk ++ Os).length +
        2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + (Ds ++ Do).length + (rk ++ Os).length + R.length ≤ J) ∧
    ((∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) ng b = .ok (Term.list R)) →
      2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + Ds.length + Do.length + rk.length + R.length +
        Os.length ≤ J)

theorem part_boundFPU (Z : Term) (rk Os : List String) (ng : Term) (Ds Do : List String) :
    ∃ J, PartBoundFPU Z rk Os ng Ds Do J := by
  cases hb : mapLookup (fieldsGU Z) (.atom "map") with
  | none => exact ⟨0, fun b R h => by rw [hb] at h; cases h⟩
  | some b =>
    obtain ⟨C₃, h₃⟩ := keys_lenUO b ng
    refine ⟨dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) (rk ++ Os).length +
      2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + (Ds ++ Do).length + (rk ++ Os).length + C₃ +
      Ds.length + Do.length + rk.length + Os.length, fun b' R h => ?_⟩
    rw [hb] at h
    obtain rfl := Option.some.inj h
    refine ⟨fun hR => ?_, fun hR => ?_⟩
    · have := h₃ R hR; omega
    · have := h₃ R hR; omega

theorem part_bound_monoFPU {Z : Term} {rk Os : List String} {ng : Term} {Ds Do : List String} {J J' : Nat}
    (le : J ≤ J') (h : PartBoundFPU Z rk Os ng Ds Do J) : PartBoundFPU Z rk Os ng Ds Do J' :=
  fun b R hb => let ⟨a, c⟩ := h b R hb; ⟨fun x => Nat.le_trans (a x) le, fun x => Nat.le_trans (c x) le⟩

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

/-- `g_static_gs_forcePU` on the top type or a static map type of the group. -/
theorem g_type_gs_forcePU {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {rk Os : List String} {ng : Term} {Ds Do : List String}
    (gs : GSplit rk Os ng Ds Do) {v : Term} (hv : TDA Nd L N n v)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) {M' : Nat} (hM' : M' < M)
    (hMk : ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) ng b = .ok (Term.list R)) →
      dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) (rk ++ Os).length +
        2 * (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) + (Ds ++ Do).length + (rk ++ Os).length + R.length ≤ M')
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Bool) :
    ∃ res, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z (gsT rk Os ng Ds Do)
      (forceOp v) (.atom "true") (boolAtom st) = .ok res := by
  rcases shZ with rfl | ⟨B, rfl, sB⟩
  · have hb : mapLookup [(Term.atom "map", Term.tuple #[.integer 61102469, .atom "open", .nil])] (.atom "map") =
        some (.tuple #[.integer 61102469, .atom "open", .nil]) := by simp [mapLookup]
    obtain ⟨res, h⟩ := g_static_gs_forcePU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb (Or.inl ⟨61102469, rfl⟩) gs hv sv
      hM' (fun R hR => hMk _ R hb hR) hm st
    refine ⟨res, ?_⟩
    rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def]
    have gk : getMapKeys [Term.atom "map"] (.atom "term") = [] := by simp [getMapKeys]
    simp only [gk]
    exact h
  · have sX : DescrT Nd L N n B := tda_succ_fields pl.pk.gc.shape hZ
    cases hb : mapLookup B (.atom "map") with
    | some b =>
      exact g_static_gs_forcePU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb (fieldC_map (sX.fields "map" b hb))
        gs hv sv hM' (fun R hR => hMk _ R hb hR) hm st
    | none =>
      rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def]
      simp [getMapKeys_single, hb]

/-- Forcing at the split of a gradual key type on a part of a map type: the run, and its old values and flag. -/
theorem g_part_forcePU {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {v : Term} (hv : TDA Nd L N n v) (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    {J : Nat} (hJ : J < M) (hB : PartBoundFPU Z rk Os ng Ds Do J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Bool) :
    ∃ r, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z (gsT rk Os ng Ds Do)
        (forceOp v) (.atom "true") (boolAtom st) = .ok r ∧
      OldDelUO Nd Ty (F J) Z rk Os ng Ds Do "force" st r := by
  have opsJ : ∀ S i, i < J → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S :=
    fun S i hi => ops S i (by omega)
  have hkL : ∀ k, k + 10 = m → HkLUG Nd L N n Ty F J k (.tuple #[v, .atom "false"]) "force" := fun k hk =>
    g_hkL_forcePB pl sp sp' up tr mapC mono inF sub opsJ lift obT hv k (by omega)
  obtain ⟨r, hr⟩ := g_type_gs_forcePU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hZ shZ gs hv sv hJ (fun b R hb hR => (hB b R hb).1 hR) hm st
  exact ⟨r, hr, g_type_old_updUP pl sp sp' up tr mapC mono inF sub opsJ lift obT fT fN hZ shZ gs
    (.tuple #[v, .atom "false"]) (Or.inl rfl) st (fun b R hb hR => (hB b R hb).2 hR) hm hkL hr⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Forcing a static value and returning the old values at the split of a gradual key type, on a gradual map type of a
group (`g_force_gviewPU`): the run reads maps only of the parts, the dynamic part holds maps, the old values are a
gradual type whose bounds hold the values at the keys of the parts, and the put gives the same maps. -/

/-- The puts of a part give no map or static maps. -/
def PutShPU (Z s v : Term) (m₀ : Nat) : Prop :=
  ∀ m, m₀ ≤ m → ∀ (st : Bool) (r : Term), Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z s (forceOp v)
    (.atom "false") (boolAtom st) = .ok r →
    r = .atom "badmap" ∨ ∃ Yd f, r = .tuple #[.map [], .map Yd, .nil, f] ∧ mapLookup Yd (.atom "dynamic") = none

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

omit cg unf in
/-- The puts of a part at a split of the put laws give no map or static maps. -/
theorem put_shPU {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (sZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none) {v : Term}
    (hv : TDA Nd L N n v) (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    {s neg : Term} {r : Nat} {P : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (hP : GDnf s neg r P) (hNa : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hMb : ∀ b, MFieldOfKG Z b → dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) r ≤ M) :
    PutShPU Z s v (K₀ + K₀ + 3 + Kp + Kl + K + Kb + 11) := by
  obtain ⟨res, run, h⟩ := g_dupd_partGK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hZ sZ hv sv hP hNa hMb
  intro m hm st r hr
  rw [run m hm st] at hr; cases hr
  rcases h with ⟨rfl, -⟩ | ⟨b, -, -, ⟨rfl, -⟩ | ⟨Y, f, rfl, -, -, pY⟩⟩
  · exact Or.inr ⟨[], _, rfl, rfl⟩
  · exact Or.inl rfl
  · obtain ⟨Yd, rfl, sYd⟩ := dput_shapeGP pY
    exact Or.inr ⟨Yd, f, rfl, sYd⟩

/-- Forcing on a gradual map type at the split of a gradual key type: what the run gives. -/
theorem g_force_gviewPU {X : List (Term × Term)} {Dy : Term} (hD : mapLookup X (.atom "dynamic") = some Dy)
    (tS : TDA Nd L N (n + 1) (.map (rmDyn X))) (tD : TDA Nd L N (n + 1) Dy)
    (shD : Dy = .atom "term" ∨ ∃ B, Dy = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {v : Term} (hv : TDA Nd L N n v) (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    {J : Nat} (hJ : J < M) (hBS : PartBoundFPU (.map (rmDyn X)) rk Os ng Ds Do J)
    (hBD : PartBoundFPU Dy rk Os ng Ds Do J) {m₀ : Nat} (hpD : PutShPU Dy (gsT rk Os ng Ds Do) v m₀)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 + m₀ ≤ m) {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) (gsT rk Os ng Ds Do)
      (forceOp v) (.atom "true") = .ok (.tuple #[T, R, er])) :
    Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (.atom "true") ∧
      Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "map") = .ok (.atom "true") ∧
      (∃ u, MOfUK Nd Ty Dy u) ∧ FoundG (MOfUK Nd Ty Dy) rk Os ng Ds Do "force" Bool.false ∧ GGT Nd Ty T ∧
      (∀ y, TDen Nd Ty (lower T) y ↔ ∃ w, MOfUK Nd Ty (.map (rmDyn X)) w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧
        w κ = some y) ∧
      (∀ y, TDen Nd Ty (upper T) y ↔ (∃ w, MOfUK Nd Ty (.map (rmDyn X)) w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧
        w κ = some y) ∨ ∃ w, MOfUK Nd Ty Dy w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some y) ∧
      ∃ T' er', Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) (gsT rk Os ng Ds Do)
        (forceOp v) (.atom "false") = .ok (.tuple #[T', R, er']) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have shS : Term.map (rmDyn X) = .atom "term" ∨ ∃ B, Term.map (rmDyn X) = .map B ∧
      mapLookup B (.atom "dynamic") = none := Or.inr ⟨_, rfl, rmDyn_staticGO X⟩
  obtain ⟨bS, mo⟩ := map_onlyGP pl tS (m := k + 2) (by omega)
  obtain ⟨bk, kD, -⟩ := descr_keyGP shD
  have good : bS = Bool.true ∧ bk = Bool.true := by
    by_cases bad : bS = Bool.false ∨ bk = Bool.false
    · rw [gupd_badUO hD mo kD bad] at run; cases run
    · cases bS <;> cases bk <;> simp_all
  obtain ⟨rfl, rfl⟩ := good
  have mo' : Elixir.Module.Types.Descr.«map_only?/1» (D (k + 2)) (.map (rmDyn X)) = .ok (.atom "true") := mo
  have kD' : Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "map") = .ok (.atom "true") := kD
  obtain ⟨rd, hrd, od⟩ := g_part_forcePU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tD shD gs hv sv hJ hBD (m := k + 2) (by omega) Bool.false
  obtain ⟨rs₁, hrs, os⟩ := g_part_forcePU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tS shS gs hv sv hJ hBS (m := k + 2) (by omega) Bool.true
  replace hrd : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) Dy (gsT rk Os ng Ds Do)
      (forceOp v) (.atom "true") (.atom "false") = .ok rd := hrd
  replace hrs : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) (.map (rmDyn X)) (gsT rk Os ng Ds Do)
      (forceOp v) (.atom "true") (.atom "true") = .ok rs₁ := hrs
  -- The puts of the parts, with the same maps and flags.
  obtain ⟨rd', hrd', red⟩ := static_rt_exPU k Dy _ _ ng _ _ v _ hrd
  obtain ⟨rs', hrs', res⟩ := static_rt_exPU k (.map (rmDyn X)) _ _ ng _ _ v _ hrs
  have hdyn : ∀ Td Yd ed fd, Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 1 + 1)) Dy (gsT rk Os ng Ds Do)
      (forceOp v) (.atom "true") (.atom "false") = .ok (.tuple #[Td, Yd, ed, fd]) →
      ∃ Y', Yd = .map Y' ∧ mapLookup Y' (.atom "dynamic") = none := fun Td Yd ed fd h => by
    rw [hrd] at h; cases h
    rcases red with ⟨e, -⟩ | ⟨T₀, Y₀, er₀, f₀, e, rfl⟩
    · cases e
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    rcases hpD (k + 2) (by omega) Bool.false _ hrd' with e | ⟨Y', f', e, sY'⟩
    · cases e
    · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
      exact ⟨Y', e.2.1, sY'⟩
  obtain ⟨Yd₀, res₀, sd₀, ⟨Td₀, ed₀, fd₀, hdy⟩, sYd₀, hres, hsd, rR⟩ := grad_upd_inv hD hdyn run
  rw [hrd] at hdy; cases hdy
  rw [hrs] at hres; cases hres
  -- The static part.
  have none : ∀ (Z : Term), (∀ u, ¬MOfUK Nd Ty Z u) → ∀ x, TDen Nd Ty (.map []) x ↔
      ∃ w, MOfUK Nd Ty Z w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x :=
    fun Z nm x => ⟨fun h => absurd h (gdw_none sp.gc x), fun ⟨w, hw, _⟩ => absurd hw (nm w)⟩
  obtain ⟨sv, se, sS, hsv, vS⟩ : ∃ (sv : Term) (se : List Term),
      ((rs₁ = .atom "badmap" ∧ sv = .map [] ∧ sd₀ = .map [] ∧ se = []) ∨
        ∃ fs, rs₁ = .tuple #[sv, sd₀, Term.list se, fs]) ∧ F J sv ∧
      ∀ x, TDen Nd Ty sv x ↔ ∃ w, MOfUK Nd Ty (.map (rmDyn X)) w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x := by
    rcases os with ⟨h | h, nm⟩ | ⟨T₀, Y₀, el₀, f₀, e, -, hT₀, sT₀, -⟩
    · subst h
      rcases hsd with ⟨-, rfl⟩ | ⟨a, e, f, h⟩
      · exact ⟨.map [], [], Or.inl ⟨rfl, rfl, rfl, rfl⟩, fN J, none _ nm⟩
      · cases h
    · subst h
      rcases hsd with ⟨h, -⟩ | ⟨a, e, f, h⟩
      · cases h
      · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨.map [], [], Or.inr ⟨_, rfl⟩, fN J, none _ nm⟩
    · subst e
      rcases hsd with ⟨h, -⟩ | ⟨a, e, f, h⟩
      · cases h
      · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨T₀, el₀, Or.inr ⟨_, rfl⟩, hT₀, sT₀⟩
  -- The dynamic part.
  rcases old_viewUO sp (fN J) od with ⟨e, -⟩ | ⟨Td, Yd', el, fd, e, hTd, sTd, fF, -, fM⟩
  · cases e
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  obtain ⟨dT, T', shT, rT, gT, loT, upT⟩ := g_old_unionUO pl.pk sp mono fT fN inF sub cg ops lift unf hJ hsv hTd
    (m := k + 2) (by omega)
  have run' := gupd_runUO hD kD' mo' hrs sS hrd sYd₀ shT rT rR
  rw [run] at run'
  have ft : fd = Bool.true := by cases fd <;> simp_all
  subst ft
  simp only [↓reduceIte, Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at run'
  obtain ⟨rfl, -⟩ := run'
  refine ⟨mo', kD', fM rfl, fF rfl, gT, fun y => (loT y).trans (vS y), fun y => (upT y).trans (or_congr (vS y) (sTd y)), ?_⟩
  -- The put.
  obtain ⟨fs, eS⟩ : ∃ fs, StatGP rs' sd₀ fs := by
    rcases res with ⟨rfl, rfl⟩ | ⟨T₀, Y₀, er₀, f₀, e, rfl⟩
    · rcases sS with ⟨-, -, rfl, -⟩ | ⟨fs, e⟩
      · exact ⟨_, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · cases e
    · rcases sS with ⟨e', -⟩ | ⟨fs, e'⟩
      · rw [e'] at e; cases e
      · rw [e'] at e
        simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
        obtain ⟨-, rfl, -, -⟩ := e
        exact ⟨_, Or.inr rfl⟩
  have hd' : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) Dy (gsT rk Os ng Ds Do) (forceOp v)
      (.atom "false") (.atom "false") = .ok (.tuple #[.map [], .map Yd₀, .nil, boolAtom Bool.true]) := by
    rcases red with ⟨e, -⟩ | ⟨T₀, Y₀, er₀, f₀, e, rfl⟩
    · cases e
    · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      exact hrd'
  exact ⟨_, _, gupd_okGP hD mo' kD' hrs' eS hd' (by simp [boolAtom]) sYd₀ rR⟩
end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Forcing a static value and returning the old values at the split of a gradual key type, on a static map type
(`g_force_sviewPU`), and from the put on a less precise map type (`g_force_gbuildPU`, `g_force_sbuildPU`): the run
gives the old values at the keys of the parts and the maps of the put. -/

/-- A gradual put whose parts hold maps runs exactly when the union of its maps does. -/
theorem gupd_ok_invPU {m : Nat} {X : List (Term × Term)} {Dy s v rS r : Term}
    (hD : mapLookup X (.atom "dynamic") = some Dy)
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (.atom "true"))
    (kD : Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "map") = .ok (.atom "true")) {Sd fs : Term}
    (hS : Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map (rmDyn X)) s (forceOp v) (.atom "false")
      (.atom "true") = .ok rS) (eS : StatGP rS Sd fs) {Yd : List (Term × Term)}
    (hd : Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy s (forceOp v) (.atom "false") (.atom "false") =
      .ok (.tuple #[.map [], .map Yd, .nil, .atom "true"]))
    (sYd : mapLookup Yd (.atom "dynamic") = none)
    (hr : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (forceOp v) (.atom "false") = .ok r) :
    ∃ c, Elixir.Module.Types.Descr.«opt_union/2» (D m) Sd (.map [(.atom "dynamic", .map Yd)]) = .ok c ∧
      r = .tuple #[.map [(.atom "dynamic", .map [])], c, .nil] := by
  cases hc : Elixir.Module.Types.Descr.«opt_union/2» (D m) Sd (.map [(.atom "dynamic", .map Yd)]) with
  | ok c =>
    refine ⟨c, rfl, ?_⟩
    rw [gupd_okGP hD mo kD hS eS hd (by simp) sYd hc] at hr
    exact (Except.ok.inj hr).symm
  | error e =>
    exfalso
    have fY : (Yd.find? fun entry => decide (compareExact ((Term.atom "dynamic").fuel entry.fst) (Term.atom "dynamic")
        entry.fst = Ordering.eq)) = none := by
      simpa [mapLookup] using sYd
    have rv : Elixir.Module.Types.Descr.«opt_union/2» (D m) (.map []) (.map [(.atom "dynamic", .map [])]) =
        .ok (.map [(.atom "dynamic", .map [])]) := by
      simp [Elixir.Module.Types.Descr.«opt_union/2», opt_union_nil_l]
    rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def] at hr
    simp only [Erlang.maps.«take/2», hD, equalExact_eq_decide] at hr
    rw [show (X.filter fun entry => !decide (compareExact ((Term.atom "dynamic").fuel entry.fst)
      (Term.atom "dynamic") entry.fst = .eq)) = rmDyn X from rfl] at hr
    simp only [Lynx.Except.ok_bind] at hr
    simp only [kD, mo, Lynx.Except.andAlso, hd, hS, Lynx.Except.ok_bind, ↓reduceIte] at hr
    rcases eS with ⟨rfl, rfl, rfl⟩ | rfl <;>
      simp [Lynx.Term.isMember, getMapKeys_single, mapLookup, fY, rv, hc, Erlang.erlang.«++/2», pure, Except.pure]
        at hr

/-- `FoundG` when forcing holds whatever the maps. -/
theorem foundG_forcePU {V : Type} {M₁ M₂ : MW V → Prop} {rk Os : List String} {neg : Term} {Ds Do : List String}
    {st₁ st₂ : Bool} (h : FoundG M₁ rk Os neg Ds Do "force" st₁) : FoundG M₂ rk Os neg Ds Do "force" st₂ := by
  rcases h with h | ⟨nf, -⟩
  · exact Or.inl h
  · exact absurd rfl nf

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

omit cg unf in
/-- Forcing on a static map type at the split of a gradual key type: what the run gives. -/
theorem g_force_sviewPU {X : List (Term × Term)} (tX : TDA Nd L N (n + 1) (.map X))
    (sX : mapLookup X (.atom "dynamic") = none)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {v : Term} (hv : TDA Nd L N n v) (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    {J : Nat} (hJ : J < M) (hB : PartBoundFPU (.map X) rk Os ng Ds Do J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m + 2)) (.map X) (gsT rk Os ng Ds Do)
      (forceOp v) (.atom "true") = .ok (.tuple #[T, R, er])) :
    Elixir.Module.Types.Descr.«map_only?/1» (D (m + 2)) (.map X) = .ok (.atom "true") ∧ F J T ∧
      (∀ x, TDen Nd Ty T x ↔ ∃ w, MOfUK Nd Ty (.map X) w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x) ∧
      FoundG (MOfUK Nd Ty (.map X)) rk Os ng Ds Do "force" Bool.true ∧ (∃ u, MOfUK Nd Ty (.map X) u) ∧
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m + 2)) (.map X) (gsT rk Os ng Ds Do)
        (forceOp v) (.atom "false") = .ok (.tuple #[.map [], R, .nil]) := by
  have shX : Term.map X = .atom "term" ∨ ∃ B, Term.map X = .map B ∧ mapLookup B (.atom "dynamic") = none :=
    Or.inr ⟨X, rfl, sX⟩
  obtain ⟨bS, mo⟩ := map_onlyGP pl tX (m := m + 2) (by omega)
  obtain ⟨bk, kD, -⟩ := descr_keyGP shX
  have good : bS = Bool.true ∧ bk = Bool.true := by
    by_cases bad : bS = Bool.false ∨ bk = Bool.false
    · rw [supd_badUO sX mo kD bad] at run; cases run
    · cases bS <;> cases bk <;> simp_all
  obtain ⟨rfl, rfl⟩ := good
  have mo' : Elixir.Module.Types.Descr.«map_only?/1» (D (m + 2)) (.map X) = .ok (.atom "true") := mo
  have kD' : Elixir.Module.Types.Descr.«descr_key?/2» (.map X) (.atom "map") = .ok (.atom "true") := kD
  obtain ⟨f₀, h₁⟩ := static_upd_inv sX run
  obtain ⟨r, hr, o⟩ := g_part_forcePU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tX shX gs hv sv hJ hB (m := m + 2) (by omega) Bool.true
  replace hr : Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 2)) (.map X) (gsT rk Os ng Ds Do)
      (forceOp v) (.atom "true") (.atom "true") = .ok r := hr
  rw [hr] at h₁; cases h₁
  rcases old_viewUO sp (fN J) o with ⟨e, -⟩ | ⟨T', Y', el, f, e, hT, sT, fF, -, fM⟩
  · cases e
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  have runE := supd_runUO sX mo' kD' hr
  rw [run] at runE
  have ft : f = Bool.true := by cases f <;> simp_all
  subst ft
  obtain ⟨r', hr', rel⟩ := static_rt_exPU m (.map X) _ _ ng _ _ v _ hr
  rcases rel with ⟨e, -⟩ | ⟨T₀, Y₀, er₀, f₀, e, rfl⟩
  · cases e
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  exact ⟨mo', hT, sT, fF rfl, fM rfl, supd_okGP sX mo' kD' hr' (by simp [boolAtom])⟩

/-- Forcing on a gradual map type at the split of a gradual key type, from the put: the run, its old values, and the
put's maps. -/
theorem g_force_gbuildPU {X : List (Term × Term)} {Dy : Term} (hD : mapLookup X (.atom "dynamic") = some Dy)
    (tS : TDA Nd L N (n + 1) (.map (rmDyn X))) (tD : TDA Nd L N (n + 1) Dy)
    (shD : Dy = .atom "term" ∨ ∃ B, Dy = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {v : Term} (hv : TDA Nd L N n v) (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    {J : Nat} (hJ : J < M) (hBS : PartBoundFPU (.map (rmDyn X)) rk Os ng Ds Do J)
    (hBD : PartBoundFPU Dy rk Os ng Ds Do J) {m₀ : Nat} (hpD : PutShPU Dy (gsT rk Os ng Ds Do) v m₀)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 + m₀ ≤ m)
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (.atom "true"))
    (kD : Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "map") = .ok (.atom "true"))
    (exD : ∃ u, MOfUK Nd Ty Dy u) (fnd : FoundG (MOfUK Nd Ty Dy) rk Os ng Ds Do "force" Bool.false) {r : Term}
    (hr : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) (gsT rk Os ng Ds Do)
      (forceOp v) (.atom "false") = .ok r) :
    ∃ T R er, r = .tuple #[.map [(.atom "dynamic", .map [])], R, .nil] ∧
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) (gsT rk Os ng Ds Do)
        (forceOp v) (.atom "true") = .ok (.tuple #[T, R, er]) ∧ GGT Nd Ty T ∧
      (∀ y, TDen Nd Ty (lower T) y ↔ ∃ w, MOfUK Nd Ty (.map (rmDyn X)) w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧
        w κ = some y) ∧
      ∀ y, TDen Nd Ty (upper T) y ↔ (∃ w, MOfUK Nd Ty (.map (rmDyn X)) w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧
        w κ = some y) ∨ ∃ w, MOfUK Nd Ty Dy w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some y := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have shS : Term.map (rmDyn X) = .atom "term" ∨ ∃ B, Term.map (rmDyn X) = .map B ∧
      mapLookup B (.atom "dynamic") = none := Or.inr ⟨_, rfl, rmDyn_staticGO X⟩
  obtain ⟨rd, hrd, od⟩ := g_part_forcePU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tD shD gs hv sv hJ hBD (m := k + 2) (by omega) Bool.false
  obtain ⟨rs₁, hrs, os⟩ := g_part_forcePU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tS shS gs hv sv hJ hBS (m := k + 2) (by omega) Bool.true
  replace hrd : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) Dy (gsT rk Os ng Ds Do)
      (forceOp v) (.atom "true") (.atom "false") = .ok rd := hrd
  replace hrs : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) (.map (rmDyn X)) (gsT rk Os ng Ds Do)
      (forceOp v) (.atom "true") (.atom "true") = .ok rs₁ := hrs
  obtain ⟨rd', hrd', red⟩ := static_rt_exPU k Dy _ _ ng _ _ v _ hrd
  obtain ⟨rs', hrs', res⟩ := static_rt_exPU k (.map (rmDyn X)) _ _ ng _ _ v _ hrs
  -- The dynamic part.
  rcases old_viewUO sp (fN J) od with ⟨rfl, nm⟩ | ⟨Td, Yd', el, fd, rfl, hTd, sTd, -, fF, -⟩
  · obtain ⟨u, hu⟩ := exD; exact absurd hu (nm u)
  obtain rfl := fF exD fnd
  rcases red with ⟨e, -⟩ | ⟨T₀, Y₀, er₀, f₀, e, rfl⟩
  · cases e
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  obtain ⟨Yd, rfl, sYd⟩ : ∃ Yd, Yd' = .map Yd ∧ mapLookup Yd (.atom "dynamic") = none := by
    rcases hpD (k + 2) (by omega) Bool.false _ hrd' with e | ⟨Y', f', e, sY'⟩
    · cases e
    · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
      exact ⟨Y', e.2.1, sY'⟩
  -- The static part.
  have none : ∀ (Z : Term), (∀ u, ¬MOfUK Nd Ty Z u) → ∀ x, TDen Nd Ty (.map []) x ↔
      ∃ w, MOfUK Nd Ty Z w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x :=
    fun Z nm x => ⟨fun h => absurd h (gdw_none sp.gc x), fun ⟨w, hw, _⟩ => absurd hw (nm w)⟩
  obtain ⟨sv', sd, se, fs, sS, eS, hsv, vS⟩ : ∃ (sv' sd : Term) (se : List Term) (fs : Term),
      ((rs₁ = .atom "badmap" ∧ sv' = .map [] ∧ sd = .map [] ∧ se = []) ∨
        ∃ fs, rs₁ = .tuple #[sv', sd, Term.list se, fs]) ∧ StatGP rs' sd fs ∧ F J sv' ∧
      ∀ x, TDen Nd Ty sv' x ↔ ∃ w, MOfUK Nd Ty (.map (rmDyn X)) w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x := by
    rcases os with ⟨h | h, nm⟩ | ⟨T₀, Y₀, el₀, f₀, e, -, hT₀, sT₀, -⟩
    · subst h
      rcases res with ⟨-, rfl⟩ | ⟨_, _, _, _, e, -⟩
      · exact ⟨.map [], .map [], [], _, Or.inl ⟨rfl, rfl, rfl, rfl⟩, Or.inl ⟨rfl, rfl, rfl⟩, fN J, none _ nm⟩
      · cases e
    · subst h
      rcases res with ⟨e, -⟩ | ⟨T₁, Y₁, er₁, f₁, e, rfl⟩
      · cases e
      · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e
        exact ⟨.map [], .map [], [], _, Or.inr ⟨_, rfl⟩, Or.inr rfl, fN J, none _ nm⟩
    · subst e
      rcases res with ⟨e, -⟩ | ⟨T₁, Y₁, er₁, f₁, e, rfl⟩
      · cases e
      · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e
        exact ⟨T₀, Y₀, el₀, _, Or.inr ⟨_, rfl⟩, Or.inr rfl, hT₀, sT₀⟩
  obtain ⟨c, rc, rfl⟩ := gupd_ok_invPU hD mo kD hrs' eS hrd' sYd hr
  obtain ⟨dT, T', shT, rT, gT, loT, upT⟩ := g_old_unionUO pl.pk sp mono fT fN inF sub cg ops lift unf hJ hsv hTd
    (m := k + 2) (by omega)
  have run' := gupd_runUO hD kD mo hrs sS hrd sYd shT rT rc
  simp only [↓reduceIte] at run'
  exact ⟨T', c, _, rfl, run', gT, fun y => (loT y).trans (vS y), fun y => (upT y).trans (or_congr (vS y) (sTd y))⟩

omit cg unf in
/-- Forcing on a static map type at the split of a gradual key type, from the put: the run, its old values, and the
put's maps. -/
theorem g_force_sbuildPU {X : List (Term × Term)} (tX : TDA Nd L N (n + 1) (.map X))
    (sX : mapLookup X (.atom "dynamic") = none)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {v : Term} (hv : TDA Nd L N n v) (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    {J : Nat} (hJ : J < M) (hB : PartBoundFPU (.map X) rk Os ng Ds Do J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m)
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D (m + 2)) (.map X) = .ok (.atom "true"))
    (kD : Elixir.Module.Types.Descr.«descr_key?/2» (.map X) (.atom "map") = .ok (.atom "true"))
    (ex : ∃ u, MOfUK Nd Ty (.map X) u) (fnd : FoundG (MOfUK Nd Ty (.map X)) rk Os ng Ds Do "force" Bool.true)
    {r : Term}
    (hr : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m + 2)) (.map X) (gsT rk Os ng Ds Do)
      (forceOp v) (.atom "false") = .ok r) :
    ∃ T Y er, r = .tuple #[.map [], Y, .nil] ∧
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m + 2)) (.map X) (gsT rk Os ng Ds Do)
        (forceOp v) (.atom "true") = .ok (.tuple #[T, Y, er]) ∧ F J T ∧
      ∀ x, TDen Nd Ty T x ↔ ∃ w, MOfUK Nd Ty (.map X) w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x := by
  have shX : Term.map X = .atom "term" ∨ ∃ B, Term.map X = .map B ∧ mapLookup B (.atom "dynamic") = none :=
    Or.inr ⟨X, rfl, sX⟩
  obtain ⟨r₀, hr₀, o⟩ := g_part_forcePU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tX shX gs hv sv hJ hB (m := m + 2) (by omega) Bool.true
  replace hr₀ : Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 2)) (.map X) (gsT rk Os ng Ds Do)
      (forceOp v) (.atom "true") (.atom "true") = .ok r₀ := hr₀
  rcases old_viewUO sp (fN J) o with ⟨rfl, nm⟩ | ⟨T, Y, el, f, rfl, hT, sT, -, fF, -⟩
  · obtain ⟨u, hu⟩ := ex; exact absurd hu (nm u)
  obtain rfl := fF ex fnd
  obtain ⟨r', hr', rel⟩ := static_rt_exPU m (.map X) _ _ ng _ _ v _ hr₀
  rcases rel with ⟨e, -⟩ | ⟨T₀, Y₀, er₀, f₀, e, rfl⟩
  · cases e
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  have hp : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m + 2)) (.map X) (gsT rk Os ng Ds Do)
      (forceOp v) (.atom "false") = .ok (.tuple #[.map [], Y, .nil]) := supd_okGP sX mo kD hr' (by simp [boolAtom])
  rw [hp] at hr
  cases hr
  have run := supd_runUO sX mo kD hr₀
  simp only [↓reduceIte] at run
  exact ⟨T, Y, _, rfl, run, hT, sT⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_precise` forcing static values on map types of a group at one call depth (`g_force_prec_ggPU`,
`g_force_prec_sgPU`, `g_force_prec_ssPU`): the update of the first map type gives the maps of its put, and every put
on a less precise map type gives the maps of its update, whose old values are less precise. -/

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

/-- Forcing on gradual map types of a group at one call depth. -/
theorem g_force_prec_ggPU {X X₂ : List (Term × Term)} {Dy Dy₂ : Term}
    (hD : mapLookup X (.atom "dynamic") = some Dy) (hD₂ : mapLookup X₂ (.atom "dynamic") = some Dy₂)
    (tS : TDA Nd L N (n + 1) (.map (rmDyn X))) (tD : TDA Nd L N (n + 1) Dy)
    (shD : Dy = .atom "term" ∨ ∃ B, Dy = .map B ∧ mapLookup B (.atom "dynamic") = none)
    (tS₂ : TDA Nd L N (n + 1) (.map (rmDyn X₂))) (tD₂ : TDA Nd L N (n + 1) Dy₂)
    (shD₂ : Dy₂ = .atom "term" ∨ ∃ B, Dy₂ = .map B ∧ mapLookup B (.atom "dynamic") = none)
    (sSD : GSub Nd L N (n + 1) (.map (rmDyn X)) Dy)
    (sLo : GSub Nd L N (n + 1) (.map (rmDyn X₂)) (.map (rmDyn X))) (sUp : GSub Nd L N (n + 1) Dy Dy₂)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {v₁ v₂ : Term} (hv₁ : TDA Nd L N n v₁)
    (sv₁ : v₁ = .atom "term" ∨ ∃ Z, v₁ = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (hv₂ : TDA Nd L N n v₂) (sv₂ : v₂ = .atom "term" ∨ ∃ Z, v₂ = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    {J : Nat} (hJ : J < M) (hBS : PartBoundFPU (.map (rmDyn X)) rk Os ng Ds Do J)
    (hBD : PartBoundFPU Dy rk Os ng Ds Do J) (hBS₂ : PartBoundFPU (.map (rmDyn X₂)) rk Os ng Ds Do J)
    (hBD₂ : PartBoundFPU Dy₂ rk Os ng Ds Do J) {m₀ : Nat} (hpD : PutShPU Dy (gsT rk Os ng Ds Do) v₁ m₀)
    (hpD₂ : PutShPU Dy₂ (gsT rk Os ng Ds Do) v₂ m₀)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 + m₀ ≤ m) {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) (gsT rk Os ng Ds Do)
      (forceOp v₁) (.atom "true") = .ok (.tuple #[T, R, er])) :
    (∃ T' er', Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) (gsT rk Os ng Ds Do)
      (forceOp v₁) (.atom "false") = .ok (.tuple #[T', R, er'])) ∧
    ∀ r₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X₂) (gsT rk Os ng Ds Do)
      (forceOp v₂) (.atom "false") = .ok r₂ →
      ∃ T₀ T₂ R₂ er₀ er₂, r₂ = .tuple #[T₀, R₂, er₀] ∧
        Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X₂) (gsT rk Os ng Ds Do)
          (forceOp v₂) (.atom "true") = .ok (.tuple #[T₂, R₂, er₂]) ∧
        «precise?/2» (D m) T T₂ = .ok (.atom "true") := by
  have shS : ∀ {X : List (Term × Term)}, Term.map (rmDyn X) = .atom "term" ∨ ∃ B, Term.map (rmDyn X) = .map B ∧
      mapLookup B (.atom "dynamic") = none := fun {X} => Or.inr ⟨_, rfl, rmDyn_staticGO X⟩
  obtain ⟨mo, kD, ⟨u₀, hu₀⟩, fnd, gT, loT, upT, put₁⟩ := g_force_gviewPU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN cg unf hD tS tD shD gs hv₁ sv₁ hJ hBS
    hBD hpD hm run
  refine ⟨put₁, fun r₂ hr₂ => ?_⟩
  have mS₂₁ := mofPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tS₂ tS shS sLo
  have mD₁₂ := mofPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tD tD₂ shD₂ sUp
  have mSD := mofPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tS tD shD sSD
  have mo₂ := map_only_monoPA pl tS tS₂ sLo (m := m) (by omega) mo
  obtain ⟨bk₂, kD₂, hbk₂⟩ := descr_keyGP shD₂
  obtain ⟨b₀, hb₀, -⟩ := mD₁₂ u₀ hu₀
  have kD₂' : Elixir.Module.Types.Descr.«descr_key?/2» Dy₂ (.atom "map") = .ok (.atom "true") := by
    rw [kD₂, hbk₂.mpr ⟨b₀, hb₀⟩]; rfl
  obtain ⟨T₂, R₂, er₂, rfl, run₂, gT₂, loT₂, upT₂⟩ := g_force_gbuildPU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN cg unf hD₂ tS₂ tD₂ shD₂ gs hv₂ sv₂ hJ
    hBS₂ hBD₂ hpD₂ hm mo₂ kD₂' ⟨u₀, mD₁₂ u₀ hu₀⟩ (foundG_forcePU fnd) hr₂
  have vals : ∀ {Z₁ Z₂ : Term} {x : GW}, (∀ u, MOfUK Nd Ty Z₁ u → MOfUK Nd Ty Z₂ u) →
      (∃ w, MOfUK Nd Ty Z₁ w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x) →
      ∃ w, MOfUK Nd Ty Z₂ w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x := fun hM ⟨w, hw, κ, hκ, e⟩ =>
    ⟨w, hM w hw, κ, hκ, e⟩
  have lT : TSub Nd Ty (lower T₂) (lower T) := fun x hx => (loT x).mpr (vals mS₂₁ ((loT₂ x).mp hx))
  have uT : TSub Nd Ty (upper T) (upper T₂) := fun x hx => by
    rcases (upT x).mp hx with h | h
    · exact (upT₂ x).mpr (Or.inr (vals (fun u h => mD₁₂ u (mSD u h)) h))
    · exact (upT₂ x).mpr (Or.inr (vals mD₁₂ h))
  exact ⟨_, T₂, R₂, _, er₂, rfl, run₂, ggT_precise_true sp gT gT₂ (by omega) lT uT⟩

/-- Forcing on a static map type and a less precise gradual one of a group at one call depth. -/
theorem g_force_prec_sgPU {X X₂ : List (Term × Term)} {Dy₂ : Term}
    (tX : TDA Nd L N (n + 1) (.map X)) (sX : mapLookup X (.atom "dynamic") = none)
    (hD₂ : mapLookup X₂ (.atom "dynamic") = some Dy₂)
    (tS₂ : TDA Nd L N (n + 1) (.map (rmDyn X₂))) (tD₂ : TDA Nd L N (n + 1) Dy₂)
    (shD₂ : Dy₂ = .atom "term" ∨ ∃ B, Dy₂ = .map B ∧ mapLookup B (.atom "dynamic") = none)
    (sLo : GSub Nd L N (n + 1) (.map (rmDyn X₂)) (.map X)) (sUp : GSub Nd L N (n + 1) (.map X) Dy₂)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {v₁ v₂ : Term} (hv₁ : TDA Nd L N n v₁)
    (sv₁ : v₁ = .atom "term" ∨ ∃ Z, v₁ = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (hv₂ : TDA Nd L N n v₂) (sv₂ : v₂ = .atom "term" ∨ ∃ Z, v₂ = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    {J : Nat} (hJ : J < M) (hB : PartBoundFPU (.map X) rk Os ng Ds Do J)
    (hBS₂ : PartBoundFPU (.map (rmDyn X₂)) rk Os ng Ds Do J) (hBD₂ : PartBoundFPU Dy₂ rk Os ng Ds Do J)
    {m₀ : Nat} (hpD₂ : PutShPU Dy₂ (gsT rk Os ng Ds Do) v₂ m₀)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 + m₀ ≤ m) {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m + 2)) (.map X) (gsT rk Os ng Ds Do)
      (forceOp v₁) (.atom "true") = .ok (.tuple #[T, R, er])) :
    (∃ T' er', Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m + 2)) (.map X) (gsT rk Os ng Ds Do)
      (forceOp v₁) (.atom "false") = .ok (.tuple #[T', R, er'])) ∧
    ∀ r₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m + 2)) (.map X₂) (gsT rk Os ng Ds Do)
      (forceOp v₂) (.atom "false") = .ok r₂ →
      ∃ T₀ T₂ R₂ er₀ er₂, r₂ = .tuple #[T₀, R₂, er₀] ∧
        Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m + 2)) (.map X₂) (gsT rk Os ng Ds Do)
          (forceOp v₂) (.atom "true") = .ok (.tuple #[T₂, R₂, er₂]) ∧
        «precise?/2» (D (m + 2)) T T₂ = .ok (.atom "true") := by
  have shS : ∀ {X : List (Term × Term)}, Term.map (rmDyn X) = .atom "term" ∨ ∃ B, Term.map (rmDyn X) = .map B ∧
      mapLookup B (.atom "dynamic") = none := fun {X} => Or.inr ⟨_, rfl, rmDyn_staticGO X⟩
  have shX : Term.map X = .atom "term" ∨ ∃ B, Term.map X = .map B ∧ mapLookup B (.atom "dynamic") = none :=
    Or.inr ⟨X, rfl, sX⟩
  obtain ⟨mo, hT, sT, fnd, ⟨u₀, hu₀⟩, put₁⟩ := g_force_sviewPU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tX sX gs hv₁ sv₁ hJ hB (m := m) (by omega) run
  refine ⟨⟨_, _, put₁⟩, fun r₂ hr₂ => ?_⟩
  have mS₂₁ := mofPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tS₂ tX shX sLo
  have mXD := mofPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tX tD₂ shD₂ sUp
  have mo₂ := map_only_monoPA pl tX tS₂ sLo (m := m + 2) (by omega) mo
  obtain ⟨bk₂, kD₂, hbk₂⟩ := descr_keyGP shD₂
  obtain ⟨b₀, hb₀, -⟩ := mXD u₀ hu₀
  have kD₂' : Elixir.Module.Types.Descr.«descr_key?/2» Dy₂ (.atom "map") = .ok (.atom "true") := by
    rw [kD₂, hbk₂.mpr ⟨b₀, hb₀⟩]; rfl
  obtain ⟨T₂, R₂, er₂, rfl, run₂, gT₂, loT₂, upT₂⟩ := g_force_gbuildPU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN cg unf hD₂ tS₂ tD₂ shD₂ gs hv₂ sv₂ hJ
    hBS₂ hBD₂ hpD₂ (m := m + 2) (by omega) mo₂ kD₂' ⟨u₀, mXD u₀ hu₀⟩ (foundG_forcePU fnd) hr₂
  have vals : ∀ {Z₁ Z₂ : Term} {x : GW}, (∀ u, MOfUK Nd Ty Z₁ u → MOfUK Nd Ty Z₂ u) →
      (∃ w, MOfUK Nd Ty Z₁ w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x) →
      ∃ w, MOfUK Nd Ty Z₂ w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x := fun hM ⟨w, hw, κ, hκ, e⟩ =>
    ⟨w, hM w hw, κ, hκ, e⟩
  have tyA : ∀ {x}, TDA Nd L N (n + 1) x → Ty x := fun h => sub (inF h)
  obtain ⟨c, tc, sc, -, uc, lc⟩ := g_static_bounds pl.pk sp lift unf tyA (sub hT) (m - 1)
  have pT := g_prec_bounds sp (m := m - 1 + 3) (by omega) lc uc (lower_bound_run gT₂.shape)
    (upper_bound_run (GGT.ubGN gT₂)) tc tc (GGT.lo gT₂) (GGT.up gT₂)
    (fun x h => (sc x).mpr ((sT x).mpr (vals mS₂₁ ((loT₂ x).mp h))))
    (fun x h => (upT₂ x).mpr (Or.inr (vals mXD ((sT x).mp ((sc x).mp h)))))
  rw [show m - 1 + 3 = m + 2 by omega] at pT
  exact ⟨_, T₂, R₂, _, er₂, rfl, run₂, pT⟩

/-- Forcing on static map types of a group at one call depth. -/
theorem g_force_prec_ssPU {X X₂ : List (Term × Term)}
    (tX : TDA Nd L N (n + 1) (.map X)) (sX : mapLookup X (.atom "dynamic") = none)
    (tX₂ : TDA Nd L N (n + 1) (.map X₂)) (sX₂ : mapLookup X₂ (.atom "dynamic") = none)
    (s21 : GSub Nd L N (n + 1) (.map X₂) (.map X)) (s12 : GSub Nd L N (n + 1) (.map X) (.map X₂))
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {v₁ v₂ : Term} (hv₁ : TDA Nd L N n v₁)
    (sv₁ : v₁ = .atom "term" ∨ ∃ Z, v₁ = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (hv₂ : TDA Nd L N n v₂) (sv₂ : v₂ = .atom "term" ∨ ∃ Z, v₂ = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    {J : Nat} (hJ : J < M) (hB : PartBoundFPU (.map X) rk Os ng Ds Do J)
    (hB₂ : PartBoundFPU (.map X₂) rk Os ng Ds Do J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m + 2)) (.map X) (gsT rk Os ng Ds Do)
      (forceOp v₁) (.atom "true") = .ok (.tuple #[T, R, er])) :
    (∃ T' er', Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m + 2)) (.map X) (gsT rk Os ng Ds Do)
      (forceOp v₁) (.atom "false") = .ok (.tuple #[T', R, er'])) ∧
    ∀ r₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m + 2)) (.map X₂) (gsT rk Os ng Ds Do)
      (forceOp v₂) (.atom "false") = .ok r₂ →
      ∃ T₀ T₂ R₂ er₀ er₂, r₂ = .tuple #[T₀, R₂, er₀] ∧
        Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m + 2)) (.map X₂) (gsT rk Os ng Ds Do)
          (forceOp v₂) (.atom "true") = .ok (.tuple #[T₂, R₂, er₂]) ∧
        «precise?/2» (D (m + 2)) T T₂ = .ok (.atom "true") := by
  have shX₂ : Term.map X₂ = .atom "term" ∨ ∃ B, Term.map X₂ = .map B ∧ mapLookup B (.atom "dynamic") = none :=
    Or.inr ⟨X₂, rfl, sX₂⟩
  have shX : Term.map X = .atom "term" ∨ ∃ B, Term.map X = .map B ∧ mapLookup B (.atom "dynamic") = none :=
    Or.inr ⟨X, rfl, sX⟩
  obtain ⟨mo, hT, sT, fnd, ⟨u₀, hu₀⟩, put₁⟩ := g_force_sviewPU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tX sX gs hv₁ sv₁ hJ hB hm run
  refine ⟨⟨_, _, put₁⟩, fun r₂ hr₂ => ?_⟩
  have m21 := mofPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tX₂ tX shX s21
  have m12 := mofPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tX tX₂ shX₂ s12
  have mo₂ := map_only_monoPA pl tX tX₂ s21 (m := m + 2) (by omega) mo
  obtain ⟨bk₂, kD₂, hbk₂⟩ := descr_keyGP shX₂
  obtain ⟨b₀, hb₀, -⟩ := m12 u₀ hu₀
  have kD₂' : Elixir.Module.Types.Descr.«descr_key?/2» (.map X₂) (.atom "map") = .ok (.atom "true") := by
    rw [kD₂, hbk₂.mpr ⟨b₀, hb₀⟩]; rfl
  obtain ⟨T₂, Y₂, er₂, rfl, run₂, hT₂, sT₂⟩ := g_force_sbuildPU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tX₂ sX₂ gs hv₂ sv₂ hJ hB₂ hm mo₂ kD₂'
    ⟨u₀, m12 u₀ hu₀⟩ (foundG_forcePU fnd) hr₂
  have vals : ∀ {Z₁ Z₂ : Term} {x : GW}, (∀ u, MOfUK Nd Ty Z₁ u → MOfUK Nd Ty Z₂ u) →
      (∃ w, MOfUK Nd Ty Z₁ w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x) →
      ∃ w, MOfUK Nd Ty Z₂ w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x := fun hM ⟨w, hw, κ, hκ, e⟩ =>
    ⟨w, hM w hw, κ, hκ, e⟩
  have tyA : ∀ {x}, TDA Nd L N (n + 1) x → Ty x := fun h => sub (inF h)
  obtain ⟨c, tc, sc, -, uc, lc⟩ := g_static_bounds pl.pk sp lift unf tyA (sub hT) (m - 1)
  obtain ⟨c₂, tc₂, sc₂, -, uc₂, lc₂⟩ := g_static_bounds pl.pk sp lift unf tyA (sub hT₂) (m - 1)
  have pT := g_prec_bounds sp (m := m - 1 + 3) (by omega) lc uc lc₂ uc₂ tc tc tc₂ tc₂
    (fun x h => (sc x).mpr ((sT x).mpr (vals m21 ((sT₂ x).mp ((sc₂ x).mp h)))))
    (fun x h => (sc₂ x).mpr ((sT₂ x).mpr (vals m12 ((sT x).mp ((sc x).mp h)))))
  rw [show m - 1 + 3 = m + 2 by omega] at pT
  exact ⟨_, T₂, Y₂, _, er₂, rfl, run₂, pT⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_precise` forcing static values on map types of the laws, from a bound on (`g_force_map_precPU`): the
parts of both map types and both values are static types of one deep invariant, and the cores of
`RecGroupUpdPrecPUM` apply. -/

/-- `map_update_precise` forcing static values on map types of the laws, from a bound on: the update of the first map
type gives the maps of its put, and every put on the second gives the maps of its update, with less precise old
values. -/
theorem g_force_map_precPU {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {X X₂ : List (Term × Term)} (hP : MPartsUP node d X) (hP₂ : MPartsUP node d X₂)
    (kdX : ∀ Dy, mapLookup X (.atom "dynamic") = some Dy → ∃ Dy₂, mapLookup X₂ (.atom "dynamic") = some Dy₂)
    (sLo : SubAllPA (.map (rmDyn X₂)) (.map (rmDyn X))) (sUp : SubAllPA (upper (.map X)) (upper (.map X₂)))
    (sSD : ∀ Dy, mapLookup X (.atom "dynamic") = some Dy → SubAllPA (.map (rmDyn X)) Dy)
    {v₁ v₂ : Term} (cv₁ : Canonical v₁) (hv₁ : «arrows_static?/2» v₁ (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (cv₂ : Canonical v₂) (hv₂ : «arrows_static?/2» v₂ (.tuple #[.integer d, node]) = .ok (.atom "true"))
    {s : Term} {rk₂ Ds₂ : List String} {neg₂ : Term}
    (hs : GForm s (SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)))
    {neg : Term} {r : Nat} {P : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (g : GDnf s neg r P) (na : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s) :
    ∃ B, ∀ m, B ≤ m → ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (forceOp v₁) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      (∃ T' er', Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (forceOp v₁) (.atom "false") =
        .ok (.tuple #[T', R, er'])) ∧
      ∀ r₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X₂) s (forceOp v₂) (.atom "false") =
        .ok r₂ →
        ∃ T₀ T₂ R₂ er₀ er₂, r₂ = .tuple #[T₀, R₂, er₀] ∧
          Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X₂) s (forceOp v₂) (.atom "true") =
            .ok (.tuple #[T₂, R₂, er₂]) ∧ «precise?/2» (D m) T T₂ = .ok (.atom "true") := by
  obtain ⟨rk, Os, ng, Ds, Do, rfl, gs, -⟩ := gform_strs hs
  have tSof : ∀ {Nd L : List Term} {N : Nat} {Y : List (Term × Term)}, node ∈ Nd → HashD N (· ∈ L) (.map Y) →
      Canonical (.map Y) → (Y = [] ∨
        «arrows_static?/2» (.map Y) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")) →
      TDA Nd L N (d + 1 + 1) (.map Y) := fun mt hh c h => by
    rcases h with e | h
    · rw [e]; exact tda_map descrC_nil hashD_none
    · exact (arrows_static_tda cn mt (d + 1) h c hh).1
  rcases hP with ⟨sX, cX, hXs⟩ | ⟨Dy, hD, cS, hS, cDy, hDy⟩ <;>
    rcases hP₂ with ⟨sX₂, cX₂, hXs₂⟩ | ⟨Dy₂, hD₂, cS₂, hS₂, cDy₂, hDy₂⟩
  · -- Static map types.
    obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_put_setupUO cn rn [.map X, .map X₂, v₁, v₂]
    obtain ⟨tX, -⟩ := arrows_static_tda cn mt (d + 1) hXs cX (hx _ (by simp))
    obtain ⟨tX₂, -⟩ := arrows_static_tda cn mt (d + 1) hXs₂ cX₂ (hx _ (by simp))
    obtain ⟨tV₁, sV₁⟩ := arrows_static_tda cn mt d hv₁ cv₁ (hx _ (by simp))
    obtain ⟨tV₂, sV₂⟩ := arrows_static_tda cn mt d hv₂ cv₂ (hx _ (by simp))
    obtain ⟨K₀, pl⟩ := pkL (d + 1)
    obtain ⟨J₁, hB₁⟩ := part_boundFPU (.map X) rk Os ng Ds Do
    obtain ⟨J₂, hB₂⟩ := part_boundFPU (.map X₂) rk Os ng Ds Do
    obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, cg, ops, lift, obT⟩ :=
      lev (d + 1 + 1) (J₁ + J₂ + 1)
    have s21 : GSub Nd L N (d + 1 + 1) (.map X₂) (.map X) := by
      have h := sLo
      rw [rmDyn_static sX, rmDyn_static sX₂] at h
      exact h _ _ _ _ _ pl.pk tX₂ tX
    have s12 : GSub Nd L N (d + 1 + 1) (.map X) (.map X₂) := by
      have h := sUp
      rw [upper_static sX, upper_static sX₂] at h
      exact h _ _ _ _ _ pl.pk tX tX₂
    refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 12, fun m hm T R er run => ?_⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    exact g_force_prec_ssPU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN cg (fun h u => unf h u) tX sX tX₂
      sX₂ s21 s12 gs tV₁ sV₁ tV₂ sV₂ (J := J₁ + J₂) (by omega) (part_bound_monoFPU (by omega) hB₁)
      (part_bound_monoFPU (by omega) hB₂) (m := m') (by omega) run
  · -- A static map type and a less precise gradual one.
    obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_put_setupUO cn rn [.map X, .map (rmDyn X₂), Dy₂, v₁, v₂]
    obtain ⟨tX, -⟩ := arrows_static_tda cn mt (d + 1) hXs cX (hx _ (by simp))
    have tS₂ := tSof mt (hx _ (by simp)) cS₂ hS₂
    obtain ⟨tD₂, shD₂⟩ := arrows_static_tda cn mt (d + 1) hDy₂ cDy₂ (hx _ (by simp))
    obtain ⟨tV₁, sV₁⟩ := arrows_static_tda cn mt d hv₁ cv₁ (hx _ (by simp))
    obtain ⟨tV₂, sV₂⟩ := arrows_static_tda cn mt d hv₂ cv₂ (hx _ (by simp))
    obtain ⟨K₀, pl⟩ := pkL (d + 1)
    obtain ⟨J₁, hB₁⟩ := part_boundFPU (.map X) rk Os ng Ds Do
    obtain ⟨J₂, hB₂⟩ := part_boundFPU (.map (rmDyn X₂)) rk Os ng Ds Do
    obtain ⟨J₃, hB₃⟩ := part_boundFPU Dy₂ rk Os ng Ds Do
    obtain ⟨Jp, hJp⟩ := dput_boundGP Dy₂ r
    obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, cg, ops, lift, obT⟩ :=
      lev (d + 1 + 1) (J₁ + J₂ + J₃ + Jp + 1)
    have s21 : GSub Nd L N (d + 1 + 1) (.map (rmDyn X₂)) (.map X) := by
      have h := sLo
      rw [rmDyn_static sX] at h
      exact h _ _ _ _ _ pl.pk tS₂ tX
    have s12 : GSub Nd L N (d + 1 + 1) (.map X) Dy₂ := by
      have h := sUp
      rw [upper_static sX, upper_dyn hD₂] at h
      exact h _ _ _ _ _ pl.pk tX tD₂
    have hpD₂ := put_shPU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tD₂ shD₂ tV₂ sV₂ g na
      (fun b hb => Nat.le_trans (hJp b hb) (by omega))
    refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 + (K₀ + K₀ + 3 + Kp + Kl + K + Kb + 11) + 2,
      fun m hm T R er run => ?_⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    exact g_force_prec_sgPU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN cg (fun h u => unf h u) tX sX hD₂
      tS₂ tD₂ shD₂ s21 s12 gs tV₁ sV₁ tV₂ sV₂ (J := J₁ + J₂ + J₃ + Jp) (by omega) (part_bound_monoFPU (by omega) hB₁)
      (part_bound_monoFPU (by omega) hB₂) (part_bound_monoFPU (by omega) hB₃) hpD₂ (m := m') (by omega) run
  · -- A gradual map type and a static one: excluded.
    obtain ⟨Dy₂, h⟩ := kdX Dy hD
    rw [sX₂] at h; cases h
  · -- Gradual map types.
    obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ :=
      group_put_setupUO cn rn [.map (rmDyn X), Dy, .map (rmDyn X₂), Dy₂, v₁, v₂]
    have tS := tSof mt (hx _ (by simp)) cS hS
    obtain ⟨tD, shD⟩ := arrows_static_tda cn mt (d + 1) hDy cDy (hx _ (by simp))
    have tS₂ := tSof mt (hx _ (by simp)) cS₂ hS₂
    obtain ⟨tD₂, shD₂⟩ := arrows_static_tda cn mt (d + 1) hDy₂ cDy₂ (hx _ (by simp))
    obtain ⟨tV₁, sV₁⟩ := arrows_static_tda cn mt d hv₁ cv₁ (hx _ (by simp))
    obtain ⟨tV₂, sV₂⟩ := arrows_static_tda cn mt d hv₂ cv₂ (hx _ (by simp))
    obtain ⟨K₀, pl⟩ := pkL (d + 1)
    obtain ⟨J₁, hB₁⟩ := part_boundFPU (.map (rmDyn X)) rk Os ng Ds Do
    obtain ⟨J₂, hB₂⟩ := part_boundFPU Dy rk Os ng Ds Do
    obtain ⟨J₃, hB₃⟩ := part_boundFPU (.map (rmDyn X₂)) rk Os ng Ds Do
    obtain ⟨J₄, hB₄⟩ := part_boundFPU Dy₂ rk Os ng Ds Do
    obtain ⟨Jp, hJp⟩ := dput_boundGP Dy r
    obtain ⟨Jp₂, hJp₂⟩ := dput_boundGP Dy₂ r
    obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, cg, ops, lift, obT⟩ :=
      lev (d + 1 + 1) (J₁ + J₂ + J₃ + J₄ + Jp + Jp₂ + 1)
    have sSD' : GSub Nd L N (d + 1 + 1) (.map (rmDyn X)) Dy := sSD Dy hD _ _ _ _ _ pl.pk tS tD
    have s21 : GSub Nd L N (d + 1 + 1) (.map (rmDyn X₂)) (.map (rmDyn X)) := sLo _ _ _ _ _ pl.pk tS₂ tS
    have s12 : GSub Nd L N (d + 1 + 1) Dy Dy₂ := by
      have h := sUp
      rw [upper_dyn hD, upper_dyn hD₂] at h
      exact h _ _ _ _ _ pl.pk tD tD₂
    have hpD := put_shPU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tD shD tV₁ sV₁ g na
      (fun b hb => Nat.le_trans (hJp b hb) (by omega))
    have hpD₂ := put_shPU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tD₂ shD₂ tV₂ sV₂ g na
      (fun b hb => Nat.le_trans (hJp₂ b hb) (by omega))
    refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 + (K₀ + K₀ + 3 + Kp + Kl + K + Kb + 11),
      fun m hm T R er run => ?_⟩
    exact g_force_prec_ggPU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN cg (fun h u => unf h u) hD hD₂ tS tD
      shD tS₂ tD₂ shD₂ sSD' s21 s12 gs tV₁ sV₁ tV₂ sV₂ (J := J₁ + J₂ + J₃ + J₄ + Jp + Jp₂) (by omega)
      (part_bound_monoFPU (by omega) hB₁) (part_bound_monoFPU (by omega) hB₂) (part_bound_monoFPU (by omega) hB₃)
      (part_bound_monoFPU (by omega) hB₄) hpD hpD₂ (m := m) hm run

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The map types of `map_update_precise` for every recursive group: an update that runs reads a static part holding
maps only (`mo_runPU`), so does the less precise map type (`mo_transPU`), and the parts of the map types and of the
map types made dynamic (`mparts_ofPU`, `mparts_dynPU`). -/

/-- The parts of a map type of the laws. -/
theorem mparts_ofPU {node : Term} (cn : Canonical node) (d : Nat) {X : List (Term × Term)}
    (cm : Canonical (.map X))
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) (.map X) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true")) {Nd L : List Term} {N : Nat} (mt : node ∈ Nd) (hx : HashD N (· ∈ L) (.map X)) :
    MPartsUP node d X ∧ ∀ Dy, mapLookup X (.atom "dynamic") = some Dy → SubAllPA (.map (rmDyn X)) Dy := by
  obtain ⟨BG, hG'⟩ := hG
  rcases gradual_casesGP cn mt cm hx hG' with ⟨hs, sm⟩ | ⟨X', Dy, e, hD, cS, cDy, hS, hDy, hI⟩
  · rcases sm with e | ⟨X', e, sX⟩
    · cases e
    · cases e
      exact ⟨Or.inl ⟨sX, cm, hs⟩, fun Dy h => by rw [sX] at h; cases h⟩
  · cases e
    exact ⟨Or.inr ⟨Dy, hD, cS, Or.inr hS, cDy, hDy⟩, fun Dy' h => by
      rw [hD] at h; cases h; exact suball_of_diffPA ⟨BG, hI⟩⟩

/-- The parts of a map type of the laws made dynamic. -/
theorem mparts_dynPU {node : Term} {d : Nat} {X : List (Term × Term)} (hP : MPartsUP node d X) :
    MPartsUP node d (dynG X) ∧ (∀ Dy, mapLookup (dynG X) (.atom "dynamic") = some Dy →
      SubAllPA (.map (rmDyn (dynG X))) Dy) ∧ rmDyn (dynG X) = [] ∧
      mapLookup (dynG X) (.atom "dynamic") = some (upper (.map X)) := by
  obtain ⟨cU, hU⟩ : Canonical (upper (.map X)) ∧
      «arrows_static?/2» (upper (.map X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") := by
    rcases hP with ⟨sX, cX, hXs⟩ | ⟨Dy, hD, cS, hS, cDy, hDy⟩
    · rw [upper_static sX]; exact ⟨cX, hXs⟩
    · rw [upper_dyn hD]; exact ⟨cDy, hDy⟩
  have hD' : mapLookup (dynG X) (.atom "dynamic") = some (upper (.map X)) := by simp [dynG, mapLookup, upper]
  have e0 : rmDyn (dynG X) = [] := by simp [dynG, rmDyn]
  refine ⟨Or.inr ⟨_, hD', by rw [e0]; exact canon_nilGP, Or.inl e0, cU, hU⟩, fun Dy _ => ?_, e0, hD'⟩
  rw [e0]; exact suball_nonePA _

/-- An update that runs on a map type of the laws reads a static part holding maps only. -/
theorem mo_runPU {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (d : Nat)
    {X : List (Term × Term)} (hP : MPartsUP node d X) :
    ∃ B, ∀ m, B ≤ m → ∀ {s op T R er : Term},
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s op (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (.atom "true") := by
  rcases hP with ⟨sX, cX, hXs⟩ | ⟨Dy, hD, cS, hS, cDy, hDy⟩
  · obtain ⟨Nd, L, N, mt, hx, pkL⟩ := recursive_group_pkgL cn rn [.map X]
    obtain ⟨tX, -⟩ := arrows_static_tda cn mt (d + 1) hXs cX (hx _ (by simp))
    obtain ⟨KJ, plJ⟩ := pkL (d + 1)
    refine ⟨KJ, fun m hm s op T R er run => ?_⟩
    rw [rmDyn_static sX]
    obtain ⟨bS, mo⟩ := map_onlyGP plJ tX (m := m) hm
    obtain ⟨bk, kD, -⟩ := descr_keyGP (Dy := .map X) (Or.inr ⟨X, rfl, sX⟩)
    by_cases bad : bS = Bool.false ∨ bk = Bool.false
    · rw [supd_badUO sX mo kD bad] at run; cases run
    · cases bS <;> simp_all
  · obtain ⟨Nd, L, N, mt, hx, pkL⟩ := recursive_group_pkgL cn rn [.map (rmDyn X), Dy]
    have tS : TDA Nd L N (d + 1 + 1) (.map (rmDyn X)) := by
      rcases hS with e | hS
      · rw [e]; exact tda_map descrC_nil hashD_none
      · exact (arrows_static_tda cn mt (d + 1) hS cS (hx _ (by simp))).1
    obtain ⟨-, shD⟩ := arrows_static_tda cn mt (d + 1) hDy cDy (hx _ (by simp))
    obtain ⟨KJ, plJ⟩ := pkL (d + 1)
    refine ⟨KJ, fun m hm s op T R er run => ?_⟩
    obtain ⟨bS, mo⟩ := map_onlyGP plJ tS (m := m) hm
    obtain ⟨bk, kD, -⟩ := descr_keyGP shD
    by_cases bad : bS = Bool.false ∨ bk = Bool.false
    · rw [gupd_badUO hD mo kD bad] at run; cases run
    · cases bS <;> simp_all

/-- A less precise map type of the laws than one whose static part holds maps only is a map type whose static part
holds maps only. -/
theorem mo_transPU {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (d : Nat)
    {X : List (Term × Term)} (hP : MPartsUP node d X) {map2 : Term} (cm₂ : Canonical map2)
    (hG₂ : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map2 (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true")) (sLo : SubAllPA (lower map2) (.map (rmDyn X))) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (.atom "true") →
      ∃ X₂, map2 = .map X₂ ∧ Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X₂)) = .ok (.atom "true") := by
  obtain ⟨cS, hS⟩ : Canonical (.map (rmDyn X)) ∧ (rmDyn X = [] ∨
      «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")) := by
    rcases hP with ⟨sX, cX, hXs⟩ | ⟨Dy, hD, cS, hS, cDy, hDy⟩
    · rw [rmDyn_static sX]; exact ⟨cX, Or.inr hXs⟩
    · exact ⟨cS, hS⟩
  obtain ⟨BG, hG'⟩ := hG₂
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, -⟩ := recursive_group_pkgL cn rn [map2]
  have tSof : ∀ {Nd L : List Term} {N : Nat} {Y : List (Term × Term)}, node ∈ Nd → HashD N (· ∈ L) (.map Y) →
      Canonical (.map Y) → (Y = [] ∨
        «arrows_static?/2» (.map Y) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")) →
      TDA Nd L N (d + 1 + 1) (.map Y) := fun mt hh c h => by
    rcases h with e | h
    · rw [e]; exact tda_map descrC_nil hashD_none
    · exact (arrows_static_tda cn mt (d + 1) h c hh).1
  rcases gradual_casesGP cn mt₀ cm₂ (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X₂, Dy₂, rfl, hD₂, cS₂, cDy₂, hS₂, -, -⟩
  · rcases sm with rfl | ⟨B, rfl, sB⟩
    · obtain ⟨Nd, L, N, mt, hx, pkL⟩ := recursive_group_pkgL cn rn [.map (rmDyn X)]
      have tS := tSof mt (hx _ (by simp)) cS hS
      obtain ⟨KJ, plJ⟩ := pkL (d + 1)
      refine ⟨KJ, fun m hm mo => ?_⟩
      exact (map_only_termPA plJ tS (sLo _ _ _ _ _ plJ.pk (tda_term _) tS) (m := m) hm mo).elim
    · obtain ⟨Nd, L, N, mt, hx, pkL⟩ := recursive_group_pkgL cn rn [.map (rmDyn X), .map B]
      have tS := tSof mt (hx _ (by simp)) cS hS
      obtain ⟨tB, -⟩ := arrows_static_tda cn mt (d + 1) hs cm₂ (hx _ (by simp))
      obtain ⟨KJ, plJ⟩ := pkL (d + 1)
      refine ⟨KJ, fun m hm mo => ⟨B, rfl, ?_⟩⟩
      rw [rmDyn_static sB]
      have h := sLo
      rw [show lower (.map B) = .map B from lower_static sB] at h
      exact map_only_monoPA plJ tS tB (h _ _ _ _ _ plJ.pk tB tS) (m := m) hm mo
  · obtain ⟨Nd, L, N, mt, hx, pkL⟩ := recursive_group_pkgL cn rn [.map (rmDyn X), .map (rmDyn X₂)]
    have tS := tSof mt (hx _ (by simp)) cS hS
    have tS₂ := tSof mt (hx _ (by simp)) cS₂ (Or.inr hS₂)
    obtain ⟨KJ, plJ⟩ := pkL (d + 1)
    refine ⟨KJ, fun m hm mo => ⟨X₂, rfl, ?_⟩⟩
    exact map_only_monoPA plJ tS tS₂ (sLo _ _ _ _ _ plJ.pk tS₂ tS) (m := m) hm mo

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_precise` on the split of a gradual key type for every recursive group (`g_upd_unchPU`): `:keep` and
`:reject` from `g_kr_map_precPU`, and `:force` from `g_force_map_precPU` with the precision of the puts. -/

/-- The modes as terms. -/
theorem mode_termPU {md : String} (hmd : Mode md) :
    Term.atom md = .atom "force" ∨ Term.atom md = .atom "keep" ∨ Term.atom md = .atom "reject" := by
  rcases hmd with rfl | rfl | rfl <;> simp

/-- `map_update/5` with a static value on the top type is not a result. -/
theorem upd5_term_svPU {m : Nat} {key s v : Term} {md : String}
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok s) (hmd : Mode md)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) {T R er : Term} :
    Elixir.Module.Types.Descr.«map_update/5» (D m) (.atom "term") key v (.atom md) (.atom "true") ≠
      .ok (.tuple #[T, R, er]) := by
  intro h
  rw [upd5_val _ hk (mode_termPU hmd) sv] at h
  simp [Elixir.Module.Types.Descr.«map_update_unchecked/4»] at h

/-- `map_update/5` with a gradual value on the top type is not a result. -/
theorem upd5_term_gvPU {m : Nat} {key s : Term} {md : String} {Zv : List (Term × Term)} {Dv : Term}
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok s) (hmd : Mode md)
    (hZ : mapLookup Zv (.atom "dynamic") = some Dv) {T R er : Term} :
    Elixir.Module.Types.Descr.«map_update/5» (D m) (.atom "term") key (.map Zv) (.atom md) (.atom "true") ≠
      .ok (.tuple #[T, R, er]) := by
  intro h
  unfold Elixir.Module.Types.Descr.«map_update/5» at h
  rcases hmd with rfl | rfl | rfl <;>
    simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», hk, getMapKeys_single, hZ,
      Elixir.Module.Types.Descr.«map_gradual/1», Elixir.Module.Types.Descr.«map_update_unchecked/4»] at h

/-- `map_update/5` with a gradual value that gives a result reads a static part holding maps only. -/
theorem upd5_gval_moPU {m : Nat} {X : List (Term × Term)} {key s : Term} {md : String} {Zv : List (Term × Term)}
    {Dv : Term} (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok s) (hmd : Mode md)
    (hZ : mapLookup Zv (.atom "dynamic") = some Dv) {b : Bool}
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (boolAtom b)) {T R er : Term}
    (h : Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key (.map Zv) (.atom md) (.atom "true") =
      .ok (.tuple #[T, R, er])) :
    Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (.atom "true") := by
  cases b
  · rw [upd5_gval_bad X hk (mode_termPU hmd) hZ mo] at h; cases h
  · exact mo

/-- The put of a static value from the update that does not return the old values. -/
theorem put_of_svPU {m : Nat} {X : List (Term × Term)} {key v s : Term}
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok s)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) {r : Term}
    (h : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (forceOp v) (.atom "false") = .ok r) :
    Elixir.Module.Types.Descr.«map_put/3» (D m) (.map X) key v = putRes r := by
  rw [put_static_value_g hk sv, h]; rfl

/-- The put of a gradual value from the update that does not return the old values. -/
theorem put_of_gvPU {m : Nat} {X : List (Term × Term)} {key s : Term} {Zv : List (Term × Term)} {Dv : Term}
    (hk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok s)
    (hZ : mapLookup Zv (.atom "dynamic") = some Dv)
    (mo : Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (.atom "true")) {r : Term}
    (h : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map (dynG X)) s (forceOp Dv) (.atom "false") =
      .ok r) :
    Elixir.Module.Types.Descr.«map_put/3» (D m) (.map X) key (.map Zv) = putRes r := by
  rw [put_gradual_value_g hk hZ mo, h]; rfl

/-- The update that does not return the old values from a put. -/
theorem unch_of_putPU {m : Nat} {Y : List (Term × Term)} {s v : Term} {P : Except Lynx.Exception Term} {R : Term}
    (hp : P = (do
      let r ← Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map Y) s (forceOp v) (.atom "false")
      putRes r))
    (h : P = .ok (.tuple #[.atom "ok", R])) :
    ∃ r, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map Y) s (forceOp v) (.atom "false") = .ok r ∧
      putRes r = .ok (.tuple #[.atom "ok", R]) := by
  rw [hp] at h
  cases e : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map Y) s (forceOp v) (.atom "false") with
  | error x => rw [e] at h; cases h
  | ok r => rw [e] at h; exact ⟨r, rfl, h⟩

/-- `map_update_precise` on the split of a gradual key type: `:keep` and `:reject` from `g_kr_map_precPU`, and `:force`
from `g_force_map_precPU` given the precision of the puts whenever `Q` holds. -/
theorem g_upd_unchPU {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {X X₂ : List (Term × Term)} (hP : MPartsUP node d X) (hP₂ : MPartsUP node d X₂)
    (kdX : ∀ Dy, mapLookup X (.atom "dynamic") = some Dy → ∃ Dy₂, mapLookup X₂ (.atom "dynamic") = some Dy₂)
    (sLo : SubAllPA (.map (rmDyn X₂)) (.map (rmDyn X))) (sUp : SubAllPA (upper (.map X)) (upper (.map X₂)))
    (sSD : ∀ Dy, mapLookup X (.atom "dynamic") = some Dy → SubAllPA (.map (rmDyn X)) Dy)
    {v₁ v₂ : Term} (cv₁ : Canonical v₁) (hv₁ : «arrows_static?/2» v₁ (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (cv₂ : Canonical v₂) (hv₂ : «arrows_static?/2» v₂ (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (vUp : SubAllPA v₁ v₂)
    (vLo : SubAllPA v₂ v₁ ∨ (rmDyn X₂ = [] ∧ ∃ Dy₂, mapLookup X₂ (.atom "dynamic") = some Dy₂))
    {s : Term} {rk₂ Ds₂ : List String} {neg₂ : Term}
    (hs : GForm s (SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)))
    {neg : Term} {r : Nat} {P : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (g : GDnf s neg r P) (na : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s) (Q : Nat → Prop)
    (hpp : ∃ Bp, ∀ m, Bp ≤ m → Q m → ∀ {T' R er'},
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (forceOp v₁) (.atom "false") =
        .ok (.tuple #[T', R, er']) →
      ∃ R₂ r₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X₂) s (forceOp v₂) (.atom "false") =
        .ok r₂ ∧ putRes r₂ = .ok (.tuple #[.atom "ok", R₂]) ∧ «precise?/2» (D m) R R₂ = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → Q m → ∀ md, Mode md → Elixir.Module.Types.Descr.«empty?/1» (D m) v₁ = .ok (.atom "false") →
      ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s
        (.tuple #[.tuple #[.atom "constant", .tuple #[v₁, .atom "false"]], .atom md]) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X₂) s
          (.tuple #[.tuple #[.atom "constant", .tuple #[v₂, .atom "false"]], .atom md]) (.atom "true") =
          .ok (.tuple #[T₂, R₂, er₂]) ∧
        «precise?/2» (D m) T T₂ = .ok (.atom "true") ∧ «precise?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨Bk, hK⟩ := g_kr_map_precPU cn rn d hP hP₂ kdX sLo sUp sSD cv₁ hv₁ cv₂ hv₂ vUp vLo hs Bool.true
  obtain ⟨Br, hR⟩ := g_kr_map_precPU cn rn d hP hP₂ kdX sLo sUp sSD cv₁ hv₁ cv₂ hv₂ vUp vLo hs Bool.false
  obtain ⟨Bf, hF⟩ := g_force_map_precPU cn rn d hP hP₂ kdX sLo sUp sSD cv₁ hv₁ cv₂ hv₂ hs g na
  obtain ⟨Bp, hp⟩ := hpp
  refine ⟨Bk + Br + Bf + Bp, fun m hm q md hmd hne T R er run => ?_⟩
  rcases hmd with rfl | rfl | rfl
  · obtain ⟨⟨T', er', put₁⟩, tr⟩ := hF m (by omega) run
    obtain ⟨R₂, r₂, put₂, pr₂, pR⟩ := hp m (by omega) q put₁
    obtain ⟨T₀, T₂, R₂', er₀, er₂, rfl, run₂, pT⟩ := tr r₂ put₂
    have e : R₂' = R₂ := by
      simp only [putRes, pure, Except.pure, Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq,
        and_true, true_and] at pr₂
      exact pr₂
    subst e
    exact ⟨T₂, R₂', er₂, run₂, pT, pR⟩
  · exact hK m (by omega) hne run
  · exact hR m (by omega) hne run

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_precise` for every recursive group (`g_update_precisePU`): updating a gradual key type of the laws
with a value on a less precise map type, with a less precise value that keeps the dynamic part, runs, and its old
values and maps are less precise. Gradual values update the map types made dynamic with their dynamic parts. -/

theorem lu_svPU {v : Term} (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) :
    lower v = v ∧ upper v = v := by
  rcases sv with rfl | ⟨Z, rfl, sZ⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨lower_static sZ, upper_static sZ⟩

/-- `map_only?/1` of the static part of a map type of the laws is a boolean from a bound on. -/
theorem mo_boolPU {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (d : Nat)
    {X : List (Term × Term)} (hP : MPartsUP node d X) :
    ∃ B, ∀ m, B ≤ m → ∃ b : Bool,
      Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (boolAtom b) := by
  obtain ⟨cS, hS⟩ : Canonical (.map (rmDyn X)) ∧ (rmDyn X = [] ∨
      «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")) := by
    rcases hP with ⟨sX, cX, hXs⟩ | ⟨Dy, hD, cS, hS, cDy, hDy⟩
    · rw [rmDyn_static sX]; exact ⟨cX, Or.inr hXs⟩
    · exact ⟨cS, hS⟩
  obtain ⟨Nd, L, N, mt, hx, pkL⟩ := recursive_group_pkgL cn rn [.map (rmDyn X)]
  have tS : TDA Nd L N (d + 1 + 1) (.map (rmDyn X)) := by
    rcases hS with e | hS
    · rw [e]; exact tda_map descrC_nil hashD_none
    · exact (arrows_static_tda cn mt (d + 1) hS cS (hx _ (by simp))).1
  obtain ⟨KJ, plJ⟩ := pkL (d + 1)
  exact ⟨KJ, fun m hm => map_onlyGP plJ tS (m := m) hm⟩

/-- `map_update_precise` for every recursive group. -/
theorem g_update_precisePU {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key value map2 value2 : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (cm₂ : Canonical map2) (cv₂ : Canonical value2)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (hGv : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) value (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (hG₂ : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map2 (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGv₂ : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) value2 (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (pr : ∃ B, ∀ m, B ≤ m → «precise?/2» (D m) map map2 = .ok (.atom "true"))
    (prv : ∃ B, ∀ m, B ≤ m → «precise?/2» (D m) value value2 = .ok (.atom "true"))
    (kd : ∀ X, map = .map X → mapLookup X (.atom "dynamic") ≠ none →
      ∃ X₂, map2 = .map X₂ ∧ mapLookup X₂ (.atom "dynamic") ≠ none)
    (kdv : ∀ Z, value = .map Z → mapLookup Z (.atom "dynamic") ≠ none →
      ∃ Z₂, value2 = .map Z₂ ∧ mapLookup Z₂ (.atom "dynamic") ≠ none) :
    ∃ B, ∀ m, B ≤ m → ∀ md, Mode md → Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") →
      ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key value (.atom md) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update/5» (D m) map2 key value2 (.atom md) (.atom "true") =
          .ok (.tuple #[T₂, R₂, er₂]) ∧
        «precise?/2» (D m) T T₂ = .ok (.atom "true") ∧ «precise?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨Bk, s, rs', neg', ds', runK, hs, ok', -, -⟩ := gkey_gformUK cn rn d ck hGk
  obtain ⟨rk₂, rfl⟩ := atoms_of ok'.hrs
  obtain ⟨Ds₂, rfl, -⟩ := ds_of ok'.hds
  obtain ⟨Bk', s', ng, Ss, r, rs'', neg'', ds'', runK', g, na, -⟩ := gkey_pairGK cn rn d ck hGk
  have es : s' = s := by
    have h₁ := (runK' (Bk + Bk') (by omega)).1
    rw [(runK (Bk + Bk') (by omega)).1] at h₁
    cases h₁; rfl
  subst es
  have hk : ∀ m, Bk ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok s' :=
    fun m hm => (runK m hm).1
  obtain ⟨sLo, sUp⟩ := prec_suballPA cn rn cm cm₂ hG hG₂ pr
  obtain ⟨sLoV, sUpV⟩ := prec_suballPA cn rn cv cv₂ hGv hGv₂ prv
  obtain ⟨BP, hPP⟩ := g_put_precisePA cn rn d cm ck cv cm₂ cv₂ hG hGk hGv hG₂ hGv₂ pr prv kdv
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, -⟩ := recursive_group_pkgL cn rn [map, map2, value, value2]
  have ⟨BG, hGB⟩ := hG
  have ⟨BG₂, hGB₂⟩ := hG₂
  obtain ⟨BV, hGvB⟩ := hGv
  obtain ⟨BV₂, hGvB₂⟩ := hGv₂
  -- The shapes of the values.
  have shV := gradual_casesGP cn mt₀ cv (hx₀ _ (by simp)) hGvB
  have shV₂ := gradual_casesGP cn mt₀ cv₂ (hx₀ _ (by simp)) hGvB₂
  -- A run on the top type gives no result.
  have noTerm : ∀ m, Bk ≤ m → ∀ md, Mode md → ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) (.atom "term") key value (.atom md) (.atom "true") ≠
        .ok (.tuple #[T, R, er]) := fun m hm md hmd T R er => by
    rcases shV with ⟨-, sv⟩ | ⟨Zv, Dv, rfl, hZ, -⟩
    · exact upd5_term_svPU (hk m hm) hmd sv
    · exact upd5_term_gvPU (hk m hm) hmd hZ
  have shM : map = .atom "term" ∨ ∃ X, map = .map X := by
    rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hGB with ⟨-, rfl | ⟨A, rfl, -⟩⟩ | ⟨X, -, rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨A, rfl⟩
    · exact Or.inr ⟨X, rfl⟩
  rcases shM with rfl | ⟨X, rfl⟩
  · exact ⟨Bk, fun m hm md hmd _ T R er run => absurd run (noTerm m hm md hmd)⟩
  obtain ⟨hP, sSD⟩ := mparts_ofPU cn d cm hG mt₀ (hx₀ _ (by simp))
  -- The static part of the map type holds maps only whenever the update gives a result.
  obtain ⟨Bmo, hmo⟩ := mo_runPU cn rn d hP
  obtain ⟨Bmb, hmb⟩ := mo_boolPU cn rn d hP
  have moOf : ∀ m, Bk + Bmo + Bmb ≤ m → ∀ md, Mode md → ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key value (.atom md) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (.atom "true") :=
    fun m hm md hmd T R er run => by
      rcases shV with ⟨-, sv⟩ | ⟨Zv, Dv, rfl, hZ, -⟩
      · rw [upd5_val _ (hk m (by omega)) (mode_termPU hmd) sv] at run
        exact hmo m (by omega) run
      · obtain ⟨b, hb⟩ := hmb m (by omega)
        exact upd5_gval_moPU (hk m (by omega)) hmd hZ hb run
  obtain ⟨Btr, htr⟩ := mo_transPU cn rn d hP cm₂ hG₂ sLo
  have shM₂ : map2 = .atom "term" ∨ ∃ X₂, map2 = .map X₂ := by
    rcases gradual_casesGP cn mt₀ cm₂ (hx₀ _ (by simp)) hGB₂ with ⟨-, rfl | ⟨A, rfl, -⟩⟩ | ⟨X, -, rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨A, rfl⟩
    · exact Or.inr ⟨X, rfl⟩
  rcases shM₂ with rfl | ⟨X₂, rfl⟩
  · -- A less precise top type: the static part of the map type holds maps only, a contradiction.
    refine ⟨Bk + Bmo + Bmb + Btr, fun m hm md hmd _ T R er run => ?_⟩
    obtain ⟨X₂, e, -⟩ := htr m (by omega) (moOf m (by omega) md hmd run)
    cases e
  have hP₂ := (mparts_ofPU cn d cm₂ hG₂ mt₀ (hx₀ _ (by simp))).1
  have mo₂ : ∀ m, Btr ≤ m → Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X₂)) = .ok (.atom "true") := fun m hm q => by
    obtain ⟨X₂', e, h⟩ := htr m hm q
    cases e; exact h
  have kdX : ∀ Dy, mapLookup X (.atom "dynamic") = some Dy → ∃ Dy₂, mapLookup X₂ (.atom "dynamic") = some Dy₂ :=
    fun Dy h => by
      obtain ⟨X₂', e, h₂⟩ := kd X rfl (by rw [h]; simp)
      cases e
      exact Option.ne_none_iff_exists'.mp h₂
  rcases shV with ⟨hsv, sv⟩ | ⟨Zv, Dv, rfl, hZ, -, cDv, -, hDv, -⟩ <;>
    rcases shV₂ with ⟨hsv₂, sv₂⟩ | ⟨Zv₂, Dv₂, rfl, hZ₂, -, cDv₂, -, hDv₂, -⟩
  · -- Static values.
    have vUp : SubAllPA value value2 := by
      have h := sUpV; rw [(lu_svPU sv).2, (lu_svPU sv₂).2] at h; exact h
    have vLo : SubAllPA value2 value := by
      have h := sLoV; rw [(lu_svPU sv).1, (lu_svPU sv₂).1] at h; exact h
    obtain ⟨BU, hU⟩ := g_upd_unchPU cn rn d hP hP₂ kdX sLo sUp sSD cv hsv cv₂ hsv₂ vUp (Or.inl vLo) hs g na
      (fun m => Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (.atom "true"))
      ⟨Bk + BP, fun m hm q T' R er' h => by
        have p₁ : Elixir.Module.Types.Descr.«map_put/3» (D m) (.map X) key value = .ok (.tuple #[.atom "ok", R]) := by
          rw [put_of_svPU (hk m (by omega)) sv h]; rfl
        obtain ⟨R₂, p₂, pR⟩ := hPP m (by omega) R p₁
        obtain ⟨r₂, u₂, pr₂⟩ := unch_of_putPU (put_static_value_g (hk m (by omega)) sv₂) p₂
        exact ⟨R₂, r₂, u₂, pr₂, pR⟩⟩
    refine ⟨Bk + Bmo + Bmb + BU, fun m hm md hmd hne T R er run => ?_⟩
    have q := moOf m (by omega) md hmd run
    rw [upd5_val _ (hk m (by omega)) (mode_termPU hmd) sv] at run
    obtain ⟨T₂, R₂, er₂, run₂, pT, pR⟩ := hU m (by omega) q md hmd hne run
    exact ⟨T₂, R₂, er₂, by rw [upd5_val _ (hk m (by omega)) (mode_termPU hmd) sv₂]; exact run₂, pT, pR⟩
  · -- A static value and a less precise gradual one: the less precise map type is made dynamic.
    obtain ⟨hPd₂, -, e0₂, hD₂⟩ := mparts_dynPU hP₂
    have vUp : SubAllPA value Dv₂ := by
      have h := sUpV; rw [(lu_svPU sv).2, upper_dyn hZ₂] at h; exact h
    obtain ⟨BU, hU⟩ := g_upd_unchPU cn rn d hP hPd₂ (fun _ _ => ⟨_, hD₂⟩) (by rw [e0₂]; exact suball_nonePA _)
      (by rw [upper_dyn hD₂]; exact sUp) sSD cv hsv cDv₂ hDv₂ vUp (Or.inr ⟨e0₂, _, hD₂⟩) hs g na
      (fun m => Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (.atom "true"))
      ⟨Bk + BP + Btr, fun m hm q T' R er' h => by
        have p₁ : Elixir.Module.Types.Descr.«map_put/3» (D m) (.map X) key value = .ok (.tuple #[.atom "ok", R]) := by
          rw [put_of_svPU (hk m (by omega)) sv h]; rfl
        obtain ⟨R₂, p₂, pR⟩ := hPP m (by omega) R p₁
        obtain ⟨r₂, u₂, pr₂⟩ := unch_of_putPU (put_gradual_value_g (hk m (by omega)) hZ₂ (mo₂ m (by omega) q)) p₂
        exact ⟨R₂, r₂, u₂, pr₂, pR⟩⟩
    refine ⟨Bk + Bmo + Bmb + Btr + BU, fun m hm md hmd hne T R er run => ?_⟩
    have q := moOf m (by omega) md hmd run
    rw [upd5_val _ (hk m (by omega)) (mode_termPU hmd) sv] at run
    obtain ⟨T₂, R₂, er₂, run₂, pT, pR⟩ := hU m (by omega) q md hmd hne run
    exact ⟨T₂, R₂, er₂, by rw [upd5_gval X₂ (hk m (by omega)) (mode_termPU hmd) hZ₂ (mo₂ m (by omega) q)]; exact run₂,
      pT, pR⟩
  · -- A gradual value and a static one: excluded.
    exfalso
    obtain ⟨Z₂, e, h⟩ := kdv Zv rfl (by rw [hZ]; simp)
    subst e
    rcases sv₂ with e | ⟨Z', e, sZ⟩
    · cases e
    · cases e; exact h sZ
  · -- Gradual values: both map types are made dynamic.
    obtain ⟨hPd, sSDd, e0, hD⟩ := mparts_dynPU hP
    obtain ⟨hPd₂, -, e0₂, hD₂⟩ := mparts_dynPU hP₂
    have vUp : SubAllPA Dv Dv₂ := by
      have h := sUpV; rw [upper_dyn hZ, upper_dyn hZ₂] at h; exact h
    have sDv : Dv = .atom "term" ∨ ∃ A, Dv = .map A ∧ mapLookup A (.atom "dynamic") = none := by
      obtain ⟨Nd, L, N, mt, hx, -⟩ := recursive_group_pkgL cn rn [Dv]
      exact (arrows_static_tda cn mt d hDv cDv (hx _ (by simp))).2
    obtain ⟨BU, hU⟩ := g_upd_unchPU cn rn d hPd hPd₂ (fun _ _ => ⟨_, hD₂⟩) (by rw [e0₂]; exact suball_nonePA _)
      (by rw [upper_dyn hD, upper_dyn hD₂]; exact sUp) sSDd cDv hDv cDv₂ hDv₂ vUp (Or.inr ⟨e0₂, _, hD₂⟩) hs g na
      (fun m => Elixir.Module.Types.Descr.«map_only?/1» (D m) (.map (rmDyn X)) = .ok (.atom "true"))
      ⟨Bk + BP + Btr, fun m hm q T' R er' h => by
        have p₁ : Elixir.Module.Types.Descr.«map_put/3» (D m) (.map X) key (.map Zv) =
            .ok (.tuple #[.atom "ok", R]) := by
          rw [put_of_gvPU (hk m (by omega)) hZ q h]; rfl
        obtain ⟨R₂, p₂, pR⟩ := hPP m (by omega) R p₁
        obtain ⟨r₂, u₂, pr₂⟩ := unch_of_putPU (put_gradual_value_g (hk m (by omega)) hZ₂ (mo₂ m (by omega) q)) p₂
        exact ⟨R₂, r₂, u₂, pr₂, pR⟩⟩
    refine ⟨Bk + Bmo + Bmb + Btr + BU, fun m hm md hmd hne T R er run => ?_⟩
    have q := moOf m (by omega) md hmd run
    rw [upd5_gval X (hk m (by omega)) (mode_termPU hmd) hZ q] at run
    rw [empty_gval hZ sDv m] at hne
    obtain ⟨T₂, R₂, er₂, run₂, pT, pR⟩ := hU m (by omega) q md hmd hne run
    exact ⟨T₂, R₂, er₂, by rw [upd5_gval X₂ (hk m (by omega)) (mode_termPU hmd) hZ₂ (mo₂ m (by omega) q)]; exact run₂,
      pT, pR⟩

end Elixir.STTDescrProofsTest.Nest
