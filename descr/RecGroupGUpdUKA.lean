module

public import Erlang.program
public import RecGroupDelDnfUK
public import RecGroupLowerGU
public import RecGroupGKeyL

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_static/5` keeping, rejecting or deleting at a split of keys of the shapes a gradual key type gives
(`GForm`), on a static type of a group whose map field is a field of the group, at one call depth: the map field of the
result is at a level of the classes, and its maps are those of some static split of keys selected by the split. -/

/-- A type given by no map field or a single one of the class `E`, whose maps (over `Ty`) are in a set. -/
def MapsYLS {V : Type} (E Ty : Term → Prop) (den : Term → V → Prop) (Y : Term) (S : MW V → Prop) : Prop :=
  Y = .map [] ∨ ∃ r, Y = .map [(.atom "map", r)] ∧ MField E r ∧ ∀ w, denMF Ty den r w = Bool.true → S w

theorem MapsYL.sub {V : Type} {E Ty : Term → Prop} {den : Term → V → Prop} {Y : Term} {S S' : MW V → Prop}
    (h : MapsYL E Ty den Y S) (hS : ∀ w, S w → S' w) : MapsYLS E Ty den Y S' := by
  rcases h with ⟨e, -⟩ | ⟨r, e, fr, sr⟩
  · exact Or.inl e
  · exact Or.inr ⟨r, e, fr, fun w hw => hS w ((sr w).mp hw)⟩

theorem MapsYLS.mono {V : Type} {E E' Ty : Term → Prop} {den : Term → V → Prop} {Y : Term} {S S' : MW V → Prop}
    (h : MapsYLS E Ty den Y S) (hE : ∀ {a}, E a → E' a) (hS : ∀ w, S w → S' w) : MapsYLS E' Ty den Y S' := by
  rcases h with e | ⟨r, e, fr, sr⟩
  · exact Or.inl e
  · exact Or.inr ⟨r, e, OField.mono (fun _ h => MLit.mono (fun _ h => hE h) h) fr, fun w hw => hS w (sr w hw)⟩

/-- The maps a keep or reject update may give at a split selecting keys `KP`: those of some static split of keys in
`KP`. -/
def KRSemUK {V : Type} (den : Term → V → Prop) (M : MW V → Prop) (KP : MKey → Prop) (v : Term) (keep : Bool)
    (w : MW V) : Prop :=
  ∃ (rs Ds Dm : List String) (neg : Term), SplitOk (rs.map Term.atom) neg (Ds.map Term.atom) ∧
    (∀ N, neg = .map N → rs = []) ∧ (∀ κ, SplitKey (rs.map Term.atom) neg (Ds.map Term.atom) κ → KP κ) ∧
    (∀ d, d ∈ Dm ↔ d ∈ Ds ∧ (keep = Bool.true ∨ KindHeld M d)) ∧
    UpdSemKR den M rs neg Dm v keep w

/-- The maps a deletion may give at a split selecting keys `KP`: those of some static split of keys in `KP`. -/
def DelSemUK {V : Type} (den : Term → V → Prop) (M : MW V → Prop) (KP : MKey → Prop) (md : String) (w : MW V) :
    Prop :=
  ∃ (rs Ds Dm : List String) (neg : Term), SplitOk (rs.map Term.atom) neg (Ds.map Term.atom) ∧
    (∀ N, neg = .map N → rs = []) ∧ (∀ κ, SplitKey (rs.map Term.atom) neg (Ds.map Term.atom) κ → KP κ) ∧
    (∀ d, d ∈ Dm ↔ d ∈ Ds ∧ (md ≠ "reject" ∨ KindHeld M d)) ∧
    UpdSemD den M rs neg Dm md w

/-- The static splits of the shapes: of atoms, or of required atoms inside a negated set and the atoms outside it. -/
def SFormUK (A : List String) (neg : Term) (Ds : List String) : Prop :=
  (neg = .atom "nil" ∧ SplitOk (A.map Term.atom) neg (Ds.map Term.atom)) ∨
  ∃ N, neg = .map N ∧ SplitOk [] neg (Ds.map Term.atom) ∧ (∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧
    ∀ a ∈ A, mapLookup N (.atom a) ≠ none

theorem sform_of_sformUK {s : Term} {KP : MKey → Prop} (h : SForm s KP) :
    ∃ (A : List String) (neg : Term) (Ds : List String), s = splitT (A.map Term.atom) neg (Ds.map Term.atom) ∧
      SFormUK A neg Ds ∧ ∀ κ, SplitKey (A.map Term.atom) neg (Ds.map Term.atom) κ → KP κ := by
  rcases h with ⟨rs, Ds, rfl, ok, sk⟩ | ⟨N, Ds, rfl, ok, na, sk⟩ | ⟨A, N, Ds, rfl, ok, na, hA, sk⟩
  · obtain ⟨A, rfl⟩ := atoms_of ok.hrs
    obtain ⟨Ds', rfl, -⟩ := ds_of ok.hds
    exact ⟨A, _, Ds', rfl, Or.inl ⟨rfl, ok⟩, fun κ h => (sk κ).mp h⟩
  · obtain ⟨Ds', rfl, -⟩ := ds_of ok.hds
    exact ⟨[], _, Ds', rfl, Or.inr ⟨N, rfl, ok, na, by simp⟩, fun κ h => (sk κ).mp h⟩
  · obtain ⟨Ds', rfl, -⟩ := ds_of ok.hds
    refine ⟨A, _, Ds', rfl, Or.inr ⟨N, rfl, ok, na, hA⟩, fun κ h => (sk κ).mp ?_⟩
    cases κ with
    | atom s =>
      rcases h with h | h
      · obtain ⟨a, ma, e⟩ := List.mem_map.mp h
        exact Or.inl ⟨a, ma, by cases e; rfl⟩
      · exact Or.inr (Or.inr h)
    | dom k i => exact Or.inr h

/-- Keys of a split without required atoms are keys of the split with them. -/
theorem splitKey_addUK {A : List String} {neg : Term} {Ds : List Term} {κ : MKey}
    (h : SplitKey [] neg Ds κ) : SplitKey (A.map Term.atom) neg Ds κ := by
  cases κ with
  | atom s => rcases h with h | h
              · simp at h
              · exact Or.inr h
  | dom k i => exact h

/-- The split of required atoms alone. -/
theorem splitOk_atomsUK (A : List String) : SplitOk (A.map Term.atom) (.atom "nil") (([] : List String).map Term.atom) :=
  ⟨fun r mr => by obtain ⟨s, -, rfl⟩ := List.mem_map.mp mr; exact ⟨s, rfl⟩, Or.inl rfl, by simp,
    ⟨by simp, fun ⟨N, e⟩ => nomatch e⟩⟩

theorem splitKey_atomsUK {A : List String} {neg : Term} {Ds : List Term} {κ : MKey}
    (h : SplitKey (A.map Term.atom) (.atom "nil") (([] : List String).map Term.atom) κ) :
    SplitKey (A.map Term.atom) neg Ds κ := by
  cases κ with
  | atom s => rcases h with h | ⟨N, e, -⟩
              · exact Or.inl h
              · cases e
  | dom k i => simp [SplitKey] at h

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

/-- `map_update_static/5` keeping or rejecting a static value at a split related to a static split of the shapes, on a
map whose map field is a field of the group, for either flag: the maps of the result are those of static splits
selected by the split, over the maps of the field, its map field at level `M'`. -/
theorem g_static_krUK {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b)
    (fb : MField (TDA Nd L N n) b) {A Ds : List String} {neg : Term} (hsf : SFormUK A neg Ds) {KP : MKey → Prop}
    (hKP : ∀ κ, SplitKey (A.map Term.atom) neg (Ds.map Term.atom) κ → KP κ) {v : Term} (hv : TDA Nd L N n v)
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
    MapsYLS (F M') Ty (TDen Nd Ty) Y
      (KRSemUK (TDen Nd Ty) (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) KP v keep) := by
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
      (Q := fun Mx Y => MapsYLS (F M') Ty (TDen Nd Ty) Y (KRSemUK (TDen Nd Ty) Mx KP v keep))
      (s := splitT (A.map Term.atom) neg (Ds.map Term.atom)) (op := keepOp v keep) (f₁ := .atom "true")
      (f₂ := .atom "true") hNa (n := k + 4) (by omega) hb fb (fun lines hl hne hc inB' hneg => by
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
          refine ⟨T, Y, er, f, run, MapsYL.sub hY ?_⟩
          intro w hw
          exact ⟨A, Ds, Dm, .atom "nil", ok, fun N' e => (by cases e), fun κ h => hKP κ h, mDm, hw⟩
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
          refine ⟨T, Y, er, f, run, MapsYL.sub hY ?_⟩
          intro w hw
          rcases hw with hw | ⟨a, ma, hw⟩
          · exact ⟨[], Ds, Dm, .map N', ok, fun _ _ => rfl, fun κ h => hKP κ (splitKey_addUK h), mDm, hw⟩
          · exact ⟨A, [], [], .atom "nil", splitOk_atomsUK A, fun N e => (by cases e),
              fun κ h => hKP κ (splitKey_atomsUK h), fun d => by simp, Or.inl ⟨rfl, Or.inl ⟨a, ma, hw⟩⟩⟩)
  rw [cvF] at hres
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


/-- `map_update_static/5` deleting at a split related to a static split of the shapes, on a
map whose map field is a field of the group, for either flag: the maps of the result are those of static splits
selected by the split, over the maps of the field, its map field at level `M'`. -/
theorem g_static_delUK {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b)
    (fb : MField (TDA Nd L N n) b) {A Ds : List String} {neg : Term} (hsf : SFormUK A neg Ds) {KP : MKey → Prop}
    (hKP : ∀ κ, SplitKey (A.map Term.atom) neg (Ds.map Term.atom) κ → KP κ) {md : String} (hmd : Mode md)
    {M' : Nat} (hM' : M' < M)
    (hMk : ∀ R, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) A.length Ds.length R.length ≤ M')
    {s : Term} (HR : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf s (cOp (.map []) Bool.true md) (.atom "true") st₁ =
        .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) neg (Ds.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") st₂ = .ok r₂ → RelB r₁ r₂)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Term) {T Y er f : Term}
    (h : Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map X) s (cOp (.map []) Bool.true md) (.atom "true") st =
      .ok (.tuple #[T, Y, er, f])) :
    MapsYLS (F M') Ty (TDen Nd Ty) Y
      (DelSemUK (TDen Nd Ty) (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) KP md) := by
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
      (Q := fun Mx Y => MapsYLS (F M') Ty (TDen Nd Ty) Y (DelSemUK (TDen Nd Ty) Mx KP md))
      (s := splitT (A.map Term.atom) neg (Ds.map Term.atom)) (op := cOp (.map []) Bool.true md) (f₁ := .atom "true")
      (f₂ := boolAtom Bool.true) hNa (n := k + 4) (by omega) hb fb (fun lines hl hne hc inB' hneg => by
        have sbd : ∀ w, denMF Ty (TDen Nd Ty) b w = Bool.true ↔ ∃ L ∈ lines, InMLine (TDen Nd Ty) L w :=
          fun w => by rw [← cv fb w]; exact inB' w
        rcases hsf with ⟨rfl, ok⟩ | ⟨N', rfl, ok, na, hA⟩
        · have hDs : ∀ s ∈ Ds, s ∈ domainKinds := fun s ms => by
            obtain ⟨s', ms', e⟩ := ok.hds _ (List.mem_map_of_mem ms); cases e; exact ms'
          have hna : "atom" ∉ Ds := fun mm => by
            obtain ⟨N', e⟩ := ok.hatom.mp (List.mem_map_of_mem mm); cases e
          obtain ⟨T, Y, er, f, run, Dm, mDm, hY⟩ := upd_dnf_nil_delUK ob' mz obT' mono sub fT fN opsA inB cv subcB
            (n := k + 4) (by omega) hmd Bool.true b lines hl hne A Ds hDs hna (by
              refine Nat.le_trans (updLvlBW_le (fun Ln mL => (hl Ln mL).1) hc _ _ _) (Nat.le_trans ?_ (hMk R₀ rR₀))
              rw [kkR 0 (fun _ => rfl) (fun N' e => by cases e)]; unfold updBoundBW; omega)
          refine ⟨T, Y, er, f, run, MapsYL.sub hY ?_⟩
          intro w hw
          exact ⟨A, Ds, Dm, .atom "nil", ok, fun N' e => (by cases e), fun κ h => hKP κ h, mDm, hw⟩
        · obtain ⟨-, ks, hR, hks, lnKS⟩ := hneg N' rfl
          have hDs : ∀ s ∈ Ds, s ∈ domainKinds := fun s ms => by
            obtain ⟨s', ms', e⟩ := ok.hds _ (List.mem_map_of_mem ms); cases e; exact ms'
          have hat : "atom" ∈ Ds := by
            obtain ⟨s, ms, e⟩ := List.mem_map.mp (ok.hatom.mpr ⟨N', rfl⟩); cases e; exact ms
          obtain ⟨T, Y, er, f, run, Dm, mDm, hY⟩ := upd_dnf_negreq_delUK ob' mz obT' mono sub fT fN opsA inB cv subcB
            (n := k + 4) (by omega) hmd Bool.true b fb lines hl hne sbd N' na ks hR hks lnKS A hA Ds hDs hat (by
              refine Nat.le_trans (updLvlBW_le (fun Ln mL => (hl Ln mL).1) hc _ _ _) (Nat.le_trans ?_ (hMk R₀ rR₀))
              rw [kkR ks.length (fun e => by cases e) (fun N'' e R hR' => by
                cases e
                have := list_inj (Except.ok.inj (hR'.symm.trans hR))
                rw [this]; simp)]; unfold updBoundBW; omega)
          refine ⟨T, Y, er, f, run, MapsYL.sub hY ?_⟩
          intro w hw
          rcases hw with hw | ⟨a, ma, hw⟩
          · exact ⟨[], Ds, Dm, .map N', ok, fun _ _ => rfl, fun κ h => hKP κ (splitKey_addUK h), mDm, hw⟩
          · exact ⟨A, [], [], .atom "nil", splitOk_atomsUK A, fun N e => (by cases e),
              fun κ h => hKP κ (splitKey_atomsUK h), fun d => by simp, Or.inl ⟨rfl, Or.inl ⟨a, ma, hw⟩⟩⟩)
  rw [cvF] at hres
  simp only [boolAtom, ↓reduceIte] at rs'
  rcases static_split_rel (k + 8) (.map X) s (splitT (A.map Term.atom) neg (Ds.map Term.atom)) (cOp (.map []) Bool.true md) st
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
