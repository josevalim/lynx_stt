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

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The optimized union `map_update_unchecked/4` builds on a gradual map type, of a static result and a dynamic one
whose map fields are at a level of the classes: its upper bound unites both, one level up. -/

section
variable {V : Type}

/-- A type with no map field or a single one, whose maps are in a set, as the exact maps of its fields. -/
theorem mapsDL_of_ylsUK {E Ty : Term → Prop} {den : Term → V → Prop} {Y : Term} {S : MW V → Prop}
    (h : MapsYLS E Ty den Y S) : ∃ (Yl : List (Term × Term)) (S' : MW V → Prop), Y = .map Yl ∧
      MapsDL E Ty den Yl S' ∧ ∀ w, S' w → S w := by
  rcases h with rfl | ⟨r, rfl, fr, sr⟩
  · exact ⟨[], fun _ => False, rfl, mapsDL_nil fun _ h => h, fun _ h => h.elim⟩
  · exact ⟨_, fun w => denMF Ty den r w = Bool.true, rfl, mapsDL_field fr fun _ => Iff.rfl, sr⟩

/-- The fields of a map type whose only field is a map field of a class. -/
theorem descrC_mapsDLUK {Fn E Ty : Term → Prop} {den : Term → V → Prop} {U : List (Term × Term)} {S : MW V → Prop}
    (h : MapsDL E Ty den U S) (inc : ∀ {a}, E a → Ty a) : DescrC Fn (TField Ty) (LF Ty) (MField Ty) U :=
  ⟨fun q hq => ⟨"map", by simp [names], h.1 q hq⟩, fun name x hx => by
    have e := h.1 (.atom name) (by rw [hx]; rfl)
    simp only [Term.atom.injEq] at e
    subst e
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, OField.mono (fun _ h => MLit.mono (fun _ h => inc h) h)
      (h.2.1 x hx)⟩))))⟩

end

section
variable {Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S)
include obT mono sub fT fN ops

/-- The union of the dynamic parts of two map types whose fields are map fields of a level: one level up, uniting
their maps. -/
theorem dyn_unionUK {j : Nat} (hj : j < M) {k : Nat} (hk : K + 2 ≤ k) {A B : List (Term × Term)}
    {S₁ S₂ : MW V → Prop} (hA : MapsDL (F j) Ty den A S₁) (hB : MapsDL (F j) Ty den B S₂) :
    ∃ U, Elixir.Module.Types.Descr.«dynamic_union/3» (D (k + 1)) (.map A) (.map B) (ouDGO (.map [])) = .ok (.map U) ∧
      MapsDL (F (j + 1)) Ty den U (fun w => S₁ w ∨ S₂ w) := by
  rw [dyn_union_maps]
  have keysB : ∀ q, (mapLookup B q).isSome → ∃ n, q = .atom n := fun q h => ⟨"map", hB.1 q h⟩
  obtain ⟨U, rU, lU⟩ := merge_gen (D (k + 1)) "Elixir.Module.Types.Descr" "-opt_union/4-fun-0-" #[.map []]
    (fun q x y => Elixir.Module.Types.Descr.«opt_union/4» (D k) q x y (.map []))
    (fun q x y => ouD_callGO k (.map []) q x y) A B keysB (fun q x y hx hy => by
      have := hA.1 q (by rw [hx]; rfl); subst this
      obtain ⟨u, ru, -, -⟩ := mfield_unionL obT mono sub fT fN ops hj (hA.2.1 x hx) (hB.2.1 y hy)
      exact ⟨u, ru k hk⟩)
  refine ⟨U, rU, fun q hq => ?_, fun c hc => ?_, fun w => ?_⟩
  · obtain ⟨l₁, l₂, -⟩ := lU q
    cases hy : mapLookup B q with
    | none => rw [l₁ hy] at hq; exact hA.1 q hq
    | some y => exact hB.1 q (by rw [hy]; rfl)
  · obtain ⟨l₁, l₂, l₃⟩ := lU (.atom "map")
    cases hx : mapLookup A (.atom "map") with
    | none =>
      cases hy : mapLookup B (.atom "map") with
      | none => rw [l₁ hy, hx] at hc; cases hc
      | some y => rw [l₂ y hy hx] at hc; cases hc; exact mfield_lvl mono (Nat.le_succ _) (hB.2.1 _ hy)
    | some x =>
      cases hy : mapLookup B (.atom "map") with
      | none => rw [l₁ hy, hx] at hc; cases hc; exact mfield_lvl mono (Nat.le_succ _) (hA.2.1 _ hx)
      | some y =>
        obtain ⟨u, ru, fu, -⟩ := mfield_unionL obT mono sub fT fN ops hj (hA.2.1 x hx) (hB.2.1 y hy)
        rw [l₃ x y u hx hy (ru k hk)] at hc; cases hc; exact fu
  · obtain ⟨l₁, l₂, l₃⟩ := lU (.atom "map")
    show _ ↔ S₁ w ∨ S₂ w
    rw [← hA.2.2 w, ← hB.2.2 w]
    cases hx : mapLookup A (.atom "map") with
    | none =>
      cases hy : mapLookup B (.atom "map") with
      | none => simp [l₁ hy, hx]
      | some y => simp [l₂ y hy hx]
    | some x =>
      cases hy : mapLookup B (.atom "map") with
      | none => simp [l₁ hy, hx]
      | some y =>
        obtain ⟨u, ru, fu, su⟩ := mfield_unionL obT mono sub fT fN ops hj (hA.2.1 x hx) (hB.2.1 y hy)
        simp [l₃ x y u hx hy (ru k hk), su]

/-- The optimized union of a static map type and a map type with only a dynamic part, whose fields are map fields of
a level: a gradual map type whose dynamic part is a map type uniting both, one level up. -/
theorem opt_union_dynUK {j : Nat} (hj : j < M) {k : Nat} (hk : K + 2 ≤ k) {A B : List (Term × Term)}
    {S₁ S₂ : MW V → Prop} (hA : MapsDL (F j) Ty den A S₁) (hB : MapsDL (F j) Ty den B S₂) {R : Term}
    (run : Elixir.Module.Types.Descr.«opt_union/2» (D (k + 2)) (.map A) (.map [(.atom "dynamic", .map B)]) = .ok R) :
    ∃ U U', R = .map U ∧ mapLookup U (.atom "dynamic") = some (.map U') ∧
      MapsDL (F (j + 1)) Ty den U' (fun w => S₁ w ∨ S₂ w) := by
  rw [show Elixir.Module.Types.Descr.«opt_union/2» (D (k + 2)) (.map A) (.map [(.atom "dynamic", .map B)]) =
    Elixir.Module.Types.Descr.«opt_union/3» (D (k + 2)) (.map A) (.map [(.atom "dynamic", .map B)]) (.map []) from rfl]
    at run
  by_cases nA : A = []
  · subst nA
    rw [opt_union_nil_l] at run
    cases run
    have e₁ : ∀ w, ¬S₁ w := fun w h => by
      obtain ⟨c, hc, -⟩ := (hA.2.2 w).mpr h; simp [mapLookup] at hc
    refine ⟨_, B, rfl, by simp [mapLookup], ⟨hB.1, fun c hc => mfield_lvl mono (Nat.le_succ _) (hB.2.1 c hc),
      fun w => (hB.2.2 w).trans ⟨Or.inr, fun h => h.elim (fun h => absurd h (e₁ w)) id⟩⟩⟩
  · have nB : [(Term.atom "dynamic", Term.map B)] ≠ [] := by simp
    rw [opt_union_run_grad _ _ nA nB (Or.inr (by simp [mapLookup]))] at run
    have aB : alignT [(Term.atom "dynamic", Term.map B)] = [(Term.atom "dynamic", Term.map B)] := by
      simp [alignT, mapLookup]
    rw [aB] at run
    have keys : ∀ q, (mapLookup [(Term.atom "dynamic", Term.map B)] q).isSome → ∃ n, q = .atom n := by
      intro q h
      by_cases e : compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") = .eq
      · exact ⟨"dynamic", (compareExact_eq_atom q _).mp e⟩
      · simp [mapLookup, equalExact_eq_decide, e] at h
    obtain ⟨U', rU', mU'⟩ := dyn_unionUK obT mono sub fT fN ops hj hk hA hB
    have sA : mapLookup A (.atom "dynamic") = none := mapsDL_static hA
    have aA : mapLookup (alignT A) (.atom "dynamic") = some (.map A) := by
      rw [align_dyn, upper_static sA]
    obtain ⟨U, rU, lU⟩ := merge_gen (D (k + 2)) "Elixir.Module.Types.Descr" "-opt_union/3-anonymous-0-" #[.map []]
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
    rw [rU] at run
    cases run
    refine ⟨U, U', rfl, ?_, mU'⟩
    exact (lU (.atom "dynamic")).2.2 _ (.map B) _ aA (by simp [mapLookup]) (by rw [opt_union_dyn]; exact rU')

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_static/5` keeping, rejecting or deleting at a split related to a static split of the shapes, on the top
type or a static map type of a group (`g_type_krUK`, `g_type_delUK`), and the upper bound of `map_update_unchecked/4`
on a gradual map type from the updates of its parts (`g_gupd_upperUK`). -/

/-- The maps of the map field of the top type or a static map type, over a class. -/
def MOfUK (Nd : List Term) (Ty : Term → Prop) (Z : Term) (u : MW GW) : Prop :=
  ∃ b, MFieldOfKG Z b ∧ denMF Ty (TDen Nd Ty) b u = Bool.true

theorem mOf_fieldUK {Nd : List Term} {Ty : Term → Prop} {Z b : Term} (hb : MFieldOfKG Z b) :
    MOfUK Nd Ty Z = fun u => denMF Ty (TDen Nd Ty) b u = Bool.true :=
  funext fun u => propext ⟨fun ⟨b', hb', h⟩ => by rw [mfieldOf_uniqGK hb hb']; exact h, fun h => ⟨b, hb, h⟩⟩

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

/-- `g_static_krUK` on the top type or a static map type of the group. -/
theorem g_type_krUK {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {A Ds : List String} {neg : Term} (hsf : SFormUK A neg Ds) {KP : MKey → Prop}
    (hKP : ∀ κ, SplitKey (A.map Term.atom) neg (Ds.map Term.atom) κ → KP κ) {v : Term} (hv : TDA Nd L N n v)
    (vne : ∃ x, TDen Nd Ty v x) (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (keep : Bool) {M' : Nat} (hM' : M' < M)
    (hMk : ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) A.length Ds.length R.length ≤ M')
    {s : Term} (HR : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf s (keepOp v keep) (.atom "true") st₁ =
        .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) neg (Ds.map Term.atom)) (keepOp v keep) (.atom "true") st₂ = .ok r₂ → RelB r₁ r₂)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Term) {T Y er f : Term}
    (h : Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z s (keepOp v keep) (.atom "true") st =
      .ok (.tuple #[T, Y, er, f])) :
    MapsYLS (F M') Ty (TDen Nd Ty) Y (KRSemUK (TDen Nd Ty) (MOfUK Nd Ty Z) KP v keep) := by
  rcases shZ with rfl | ⟨B, rfl, sB⟩
  · rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at h
    have gk : getMapKeys [Term.atom "map"] (.atom "term") = [] := by simp [getMapKeys]
    simp only [gk] at h
    have hb : mapLookup [(Term.atom "map", Term.tuple #[.integer 61102469, .atom "open", .nil])] (.atom "map") =
        some (.tuple #[.integer 61102469, .atom "open", .nil]) := by simp [mapLookup]
    rw [mOf_fieldUK (Or.inl ⟨rfl, rfl⟩)]
    exact g_static_krUK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb (Or.inl ⟨61102469, rfl⟩) hsf hKP hv
      vne sv keep hM' (fun R hR => hMk _ R hb hR) HR hm st h
  · have sX : DescrT Nd L N n B := tda_succ_fields pl.pk.gc.shape hZ
    cases hb : mapLookup B (.atom "map") with
    | some b =>
      rw [mOf_fieldUK (Or.inr ⟨B, rfl, hb⟩)]
      exact g_static_krUK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb (fieldC_map (sX.fields "map" b hb))
        hsf hKP hv vne sv keep hM' (fun R hR => hMk _ R hb hR) HR hm st h
    | none =>
      rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at h
      simp [getMapKeys_single, hb] at h
      exact Or.inl h.2.1.symm

/-- `g_static_delUK` on the top type or a static map type of the group. -/
theorem g_type_delUK {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {A Ds : List String} {neg : Term} (hsf : SFormUK A neg Ds) {KP : MKey → Prop}
    (hKP : ∀ κ, SplitKey (A.map Term.atom) neg (Ds.map Term.atom) κ → KP κ) {md : String} (hmd : Mode md)
    {M' : Nat} (hM' : M' < M)
    (hMk : ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) A.length Ds.length R.length ≤ M')
    {s : Term} (HR : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf s (cOp (.map []) Bool.true md)
        (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) neg (Ds.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Term) {T Y er f : Term}
    (h : Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z s (cOp (.map []) Bool.true md) (.atom "true") st =
      .ok (.tuple #[T, Y, er, f])) :
    MapsYLS (F M') Ty (TDen Nd Ty) Y (DelSemUK (TDen Nd Ty) (MOfUK Nd Ty Z) KP md) := by
  rcases shZ with rfl | ⟨B, rfl, sB⟩
  · rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at h
    have gk : getMapKeys [Term.atom "map"] (.atom "term") = [] := by simp [getMapKeys]
    simp only [gk] at h
    have hb : mapLookup [(Term.atom "map", Term.tuple #[.integer 61102469, .atom "open", .nil])] (.atom "map") =
        some (.tuple #[.integer 61102469, .atom "open", .nil]) := by simp [mapLookup]
    rw [mOf_fieldUK (Or.inl ⟨rfl, rfl⟩)]
    exact g_static_delUK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb (Or.inl ⟨61102469, rfl⟩) hsf hKP hmd
      hM' (fun R hR => hMk _ R hb hR) HR hm st h
  · have sX : DescrT Nd L N n B := tda_succ_fields pl.pk.gc.shape hZ
    cases hb : mapLookup B (.atom "map") with
    | some b =>
      rw [mOf_fieldUK (Or.inr ⟨B, rfl, hb⟩)]
      exact g_static_delUK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb (fieldC_map (sX.fields "map" b hb))
        hsf hKP hmd hM' (fun R hR => hMk _ R hb hR) HR hm st h
    | none =>
      rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at h
      simp [getMapKeys_single, hb] at h
      exact Or.inl h.2.1.symm

end

section
variable {Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S)
include obT mono sub fT fN ops

/-- The upper bound of `map_update_unchecked/4` on a map type whose parts' updates have map fields of level `j`: a
static map type, one level up, whose maps are maps of the parts' updates. -/
theorem g_gupd_upperUK {j : Nat} (hj : j < M) {X : List (Term × Term)} {s op : Term} {S : Term → MW V → Prop}
    {m : Nat} (hm : K + 4 ≤ m)
    (hsem : ∀ Z st T Y er f, (Z = .map (rmDyn X) ∨ mapLookup X (.atom "dynamic") = some Z) →
      Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z s op (.atom "true") st = .ok (.tuple #[T, Y, er, f]) →
      MapsYLS (F j) Ty den Y (S Z))
    {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s op (.atom "true") =
      .ok (.tuple #[T, R, er])) :
    ∃ (U : List (Term × Term)) (S' : MW V → Prop),
      Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok (.map U) ∧ MapsDL (F (j + 1)) Ty den U S' ∧
      ∀ w, S' w → S (.map (rmDyn X)) w ∨ ∃ Dy, mapLookup X (.atom "dynamic") = some Dy ∧ S Dy w := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  cases hD : mapLookup X (.atom "dynamic") with
  | none =>
    obtain ⟨f, hs⟩ := static_upd_inv (m := k + 1) hD run
    obtain ⟨Yl, S', rfl, mY, sY⟩ := mapsDL_of_ylsUK (hsem _ _ _ _ _ _ (Or.inl (by rw [rmDyn_static hD])) hs)
    refine ⟨Yl, S', ?_, ⟨mY.1, fun c hc => mfield_lvl mono (Nat.le_succ _) (mY.2.1 c hc), mY.2.2⟩,
      fun w h => Or.inl (by rw [rmDyn_static hD]; exact sY w h)⟩
    rw [upper_bound_run (Or.inr ⟨Yl, rfl, fun Dy e => by rw [mapsDL_static mY] at e; cases e⟩),
      upper_static (mapsDL_static mY)]
  | some Dy =>
    obtain ⟨Yd, res, sd, ⟨Td, ed, fd, hdy⟩, sYd, hres, hsd, hR⟩ := grad_upd_inv (m := k + 1) hD
      (fun Td Yd ed fd h => by
        rcases hsem _ _ _ _ _ _ (Or.inr hD) h with rfl | ⟨r, rfl, -, -⟩
        · exact ⟨[], rfl, by simp [mapLookup]⟩
        · exact ⟨_, rfl, by simp [mapLookup]⟩) run
    obtain ⟨Yd', S₂, eYd, mYd, sYd'⟩ := mapsDL_of_ylsUK (hsem _ _ _ _ _ _ (Or.inr hD) hdy)
    cases eYd
    obtain ⟨Sd, S₁, rfl, mSd, sSd⟩ : ∃ (Sd : List (Term × Term)) (S₁ : MW V → Prop), sd = .map Sd ∧
        MapsDL (F j) Ty den Sd S₁ ∧ ∀ w, S₁ w → S (.map (rmDyn X)) w := by
      rcases hsd with ⟨rfl, rfl⟩ | ⟨a, e, f, rfl⟩
      · exact ⟨[], fun _ => False, rfl, mapsDL_nil fun _ h => h, fun _ h => h.elim⟩
      · exact mapsDL_of_ylsUK (hsem _ _ _ _ _ _ (Or.inl rfl) hres)
    obtain ⟨U, U', rfl, lU, mU⟩ := opt_union_dynUK obT mono sub fT fN ops hj (k := k) (by omega) mSd mYd hR
    refine ⟨U', _, ?_, mU, fun w h => h.elim (fun h => Or.inl (sSd w h)) fun h => Or.inr ⟨Dy, rfl, sYd' w h⟩⟩
    rw [upper_bound_run (Or.inr ⟨U, rfl, fun Dy' e => by rw [lU] at e; cases e; exact Or.inr ⟨U', rfl⟩⟩),
      upper_dyn lU]

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The split of a key type of the laws as a split of the shapes `GForm` reads like a static one, selecting the keys
of the split of its upper bound, the same at every call depth from a bound on (`gkey_gformUK`). -/

/-- A static split as a split of the shapes. -/
theorem gform_staticUK {rs : List Term} {neg : Term} {ds : List Term} (ok : SplitOk rs neg ds)
    (nr : ∀ N, neg = .map N → rs = []) (na : ∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) :
    GForm (splitT rs neg ds) (SplitKey rs neg ds) := by
  rcases ok.hneg with rfl | ⟨N, rfl⟩
  · exact Or.inl ⟨rs, [], ds, [], by simp [splitT, Term.list], by simpa using ok, fun κ => by simp⟩
  · obtain rfl := nr N rfl
    exact Or.inr (Or.inl ⟨N, ds, [], by simp [splitT, Term.list], by simpa using ok, na N rfl, fun κ => by simp⟩)

/-- A split of five lists of a gradual key type as a split of the shapes. -/
theorem gform_fiveUK {Rs Os : List Term} {neg : Term} {Ds Ds' : List Term} {KP : MKey → Prop}
    (ex : neg = .atom "nil" ∨ ∃ Nn, neg = .map Nn ∧ Os = [] ∧ ASet Nn ∧
      ∀ r ∈ Rs, ∃ a, r = .atom a ∧ mapLookup Nn (.atom a) ≠ none)
    (ok : SplitOk (Rs ++ Os) neg (Ds ++ Ds')) (sk : ∀ κ, SplitKey (Rs ++ Os) neg (Ds ++ Ds') κ ↔ KP κ) :
    GForm (.tuple #[Term.list Rs, Term.list Os, neg, Term.list Ds, Term.list Ds']) KP := by
  rcases ex with rfl | ⟨Nn, rfl, rfl, aN, hRs⟩
  · exact Or.inl ⟨Rs, Os, Ds, Ds', rfl, ok, sk⟩
  · obtain ⟨A, rfl⟩ : ∃ A : List String, Rs = A.map Term.atom := by
      clear ok sk
      induction Rs with
      | nil => exact ⟨[], rfl⟩
      | cons x Rs ih =>
        obtain ⟨a, rfl, -⟩ := hRs x List.mem_cons_self
        obtain ⟨B, rfl⟩ := ih fun r mr => hRs r (List.mem_cons_of_mem _ mr)
        exact ⟨a :: B, rfl⟩
    have hA : ∀ a ∈ A, mapLookup Nn (.atom a) ≠ none := fun a ma => by
      obtain ⟨b, e, h⟩ := hRs _ (List.mem_map_of_mem ma)
      cases e; exact h
    refine Or.inr (Or.inr ⟨A, Nn, Ds, Ds', by simp [Term.list], ⟨by simp, ok.hneg, ok.hds, ok.hatom⟩, aset_hNa aN, hA,
      fun κ => Iff.trans ?_ (sk κ)⟩)
    cases κ with
    | atom s => simp [SplitKey]
    | dom k i => simp [SplitKey]

section
variable {Nd L : List Term} {N d K : Nat} (pk : GPkg Nd L N (d + 1) K)
include pk

/-- `map_split_keys_and_domains/1` on a gradual key type of a group whose atom sets hold atoms, the same at every
call depth: a split of the shapes selecting the keys of the split of its upper bound. -/
theorem key_gformUK {key : Term} (gk : GG Nd L N (d + 1) key)
    (hA : ∀ Z, (key = .map Z ∨ ∃ X, key = .map X ∧ mapLookup X (.atom "dynamic") = some (.map Z)) →
      ∀ tag S, mapLookup Z (.atom "atom") = some (.tuple #[.atom tag, .map S]) → (tag = "union" ∨ tag = "negation") →
        ASet S) :
    ∃ (s : Term) (rs' : List Term) (neg' : Term) (ds' : List Term), (∀ m, K ≤ m →
        Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) key = .ok s ∧
        Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) (upper key) =
          .ok (splitT rs' neg' ds')) ∧
      GForm s (SplitKey rs' neg' ds') ∧ SplitOk rs' neg' ds' ∧ (∀ N, neg' = .map N → rs' = []) ∧
      (∀ N, neg' = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) := by
  have stat : ∀ {a : Term} {rs : List Term} {neg : Term} {ds : List Term}, upper a = a →
      (∀ m, K ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) a = .ok (splitT rs neg ds)) →
      SplitOk rs neg ds → (∀ N, neg = .map N → rs = []) → (∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) →
      ∃ (s : Term) (rs' : List Term) (neg' : Term) (ds' : List Term), (∀ m, K ≤ m →
          Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) a = .ok s ∧
          Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) (upper a) =
            .ok (splitT rs' neg' ds')) ∧
        GForm s (SplitKey rs' neg' ds') ∧ SplitOk rs' neg' ds' ∧ (∀ N, neg' = .map N → rs' = []) ∧
        (∀ N, neg' = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) := by
    intro a rs neg ds ua run ok nr na
    exact ⟨_, rs, neg, ds, fun m hm => ⟨run m hm, by rw [ua]; exact run m hm⟩, gform_staticUK ok nr na, ok, nr, na⟩
  have naOf : ∀ {Z : List (Term × Term)}, (∀ tag S, mapLookup Z (.atom "atom") = some (.tuple #[.atom tag, .map S]) →
      (tag = "union" ∨ tag = "negation") → ASet S) → ∀ {neg : Term},
      (∀ N, neg = .map N → mapLookup Z (.atom "atom") = some (.tuple #[.atom "negation", .map N])) →
      ∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s := fun hZ neg nn N e =>
    aset_hNa (hZ "negation" N (nn N e) (Or.inr rfl))
  have naT : ∀ {T : List (Term × Term)} {neg : Term}, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) →
      (∀ N, neg = .map N → mapLookup T (.atom "atom") = some (.tuple #[.atom "negation", .map N])) →
      ∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s := by
    intro T neg term nn N e
    have := nn N e
    obtain ⟨T', term', -, tA', -, -⟩ := unfolded_term_fields
    rw [term] at term'; cases term'
    rw [tA'] at this
    simp only [Option.some.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.map.injEq] at this
    obtain ⟨-, rfl, -⟩ := this
    intro e me; simp at me
  rcases gk with ⟨tk, rfl | ⟨A, rfl, sA⟩⟩ | ⟨X, Dy, rfl, hD, tS, tD, incl, -, shD⟩
  · obtain ⟨T, rs, neg, ds, term, run, ok, nr, nn, -⟩ := split_termKG pk
    exact stat rfl run ok nr (naT term nn)
  · obtain ⟨rs, neg, ds, run, ok, nr, nn, -⟩ := split_mapKG pk tk sA
      (fun S h q hq => aset_atom (hA A (Or.inl rfl) "union" S h (Or.inl rfl)) hq)
    exact stat (upper_static sA) run ok nr (naOf (hA A (Or.inl rfl)) nn)
  · obtain ⟨Yd, Rs, Os, neg, Ds, Ds', unf, tYd, sYd, run, ex, ok, sk⟩ := gsplitXGK pk hD tS tD shD incl
      (fun tag S h ht => hA X (Or.inl rfl) tag S h ht)
      (fun Y e tag S h ht => hA Y (Or.inr ⟨X, rfl, by rw [hD, e]⟩) tag S h ht)
    rw [upper_dyn hD]
    rcases unf with ⟨rfl, ut⟩ | rfl
    · obtain ⟨T, rs, neg', ds, ut', run', ok', nr', nn', sk'⟩ := split_termKG pk
      rw [ut] at ut'
      cases ut'
      exact ⟨_, rs, neg', ds, fun m hm => ⟨run m hm, run' m hm⟩,
        gform_fiveUK ex ok fun κ => (sk κ).trans (sk' κ).symm, ok', nr', naT ut nn'⟩
    · obtain ⟨rs, neg', ds, run', ok', nr', nn', sk'⟩ := split_mapKG pk tYd sYd
        (fun S h q hq => aset_atom (hA Yd (Or.inr ⟨X, rfl, hD⟩) "union" S h (Or.inl rfl)) hq)
      exact ⟨_, rs, neg', ds, fun m hm => ⟨run m hm, run' m hm⟩,
        gform_fiveUK ex ok fun κ => (sk κ).trans (sk' κ).symm, ok', nr', naOf (hA Yd (Or.inr ⟨X, rfl, hD⟩)) nn'⟩

end

/-- The split of a key type of the laws as a split of the shapes, and the split of its upper bound, fixed from a
bound on. -/
theorem gkey_gformUK {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (d : Nat)
    {key : Term} (ck : Canonical key)
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    ∃ (Bk : Nat) (s : Term) (rs' : List Term) (neg' : Term) (ds' : List Term), (∀ m, Bk ≤ m →
        Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok s ∧
        Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) (upper key) = .ok (splitT rs' neg' ds')) ∧
      GForm s (SplitKey rs' neg' ds') ∧ SplitOk rs' neg' ds' ∧ (∀ N, neg' = .map N → rs' = []) ∧
      (∀ N, neg' = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) := by
  obtain ⟨BK, hK⟩ := hGk
  obtain ⟨Nd, L, N, mt, hx, pkL⟩ := recursive_group_pkgL cn rn [key]
  obtain ⟨Kk, plK⟩ := pkL d
  have hk₀ := hK (BK + Kk) (by omega)
  have gK := gg_of_gradual cn mt d plK.pk (m := BK + Kk) (by omega) hk₀ ck (hx _ (by simp))
  obtain ⟨s, rs', neg', ds', run, g, ok', nr', na'⟩ := key_gformUK plK.pk gK (key_asetKG cn mt d hk₀ ck (hx _ (by simp)))
  refine ⟨Kk + 1, s, rs', neg', ds', fun m hm => ?_, g, ok', nr', na'⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  exact run m' (by omega)

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The core of `map_update_gradual_upper` (`:keep`, `:reject`) and `map_delete_gradual_upper` for every recursive
group, at one call depth: the upper bound of updating a map type whose parts are static types of the group, at a key
split of the shapes, is a subtype of the static update of a static map type holding the maps of the parts, at a split
selecting more keys (`g_gupd_kr_coreUK`, `g_gupd_del_coreUK`). -/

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

omit pl mapC in
include sp sp' up tr in
/-- The values of a static map type whose only field is a map field of a class, in the class one up: maps over `Ty`
its map field holds. -/
theorem mapsDL_denUK {E : Term → Prop} (inc : ∀ {a}, E a → Ty a) {U : List (Term × Term)} {S : MW GW → Prop}
    (h : MapsDL E Ty (TDen Nd Ty) U S) (w : GW) (hw : TDen Nd Tp (.map U) w) :
    (gptW Tp Nd nodeExp w).1.1 = "map" ∧ ∃ w' : MW GW, (∀ x, MField Ty x →
      dn "map" (some x) (gptW Tp Nd nodeExp w).1.2 = denMF Ty (TDen Nd Ty) x w') ∧ S w' := by
  rw [TDen, gdw_map_iff sp'.gc] at hw
  by_cases hn : (gptW Tp Nd nodeExp w).1.1 = "map"
  · rw [hn] at hw
    cases hc : mapLookup U (.atom "map") with
    | none => rw [hc, dn_none] at hw; cases hw
    | some c =>
      rw [hc] at hw
      obtain ⟨w', hw'⟩ := pt_up sp' up tr (E := Ty) id sp.gc.ops.none (show Kp + 3 ≤ K + Kp + 3 by omega)
        (sp.gc.ops.mono (by omega)) ((⟨sp.gc.diff⟩ : ElemDiff Ty K).mono (by omega)) hn
      have fc : MField Ty c := OField.mono (fun _ h => MLit.mono (fun _ h => inc h) h) (h.2.1 c hc)
      rw [hw' c fc] at hw
      exact ⟨hn, w', hw', (h.2.2 w').mp ⟨c, hc, hw⟩⟩
  · have : mapLookup U (.atom (gptW Tp Nd nodeExp w).1.1) = none := by
      cases e : mapLookup U (.atom (gptW Tp Nd nodeExp w).1.1) with
      | none => rfl
      | some c =>
        have := h.1 _ (by rw [e]; rfl)
        simp only [Term.atom.injEq] at this
        exact absurd this hn
    rw [this, dn_none] at hw; cases hw

include pl sp sp' up tr mapC mono inF sub ops lift obT fT fN

/-- `:keep` and `:reject` at one call depth: the upper bound of updating a map type whose parts are static types of
the group, at a split related to a static split of the shapes, is a subtype of the static update of a static map type
holding the maps of the parts, at a split selecting more keys. -/
theorem g_gupd_kr_coreUK {X U : List (Term × Term)}
    (hparts : ∀ Z, (Z = .map (rmDyn X) ∨ mapLookup X (.atom "dynamic") = some Z) → TDA Nd L N (n + 1) Z ∧
      (Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none) ∧
      ∀ u, MOfUK Nd Ty Z u → ∀ bU, mapLookup U (.atom "map") = some bU → denMF Ty (TDen Nd Ty) bU u = Bool.true)
    (hU : TDA Nd L N (n + 1) (.map U)) (sU : mapLookup U (.atom "dynamic") = none)
    {A Ds : List String} {neg : Term} (hsf : SFormUK A neg Ds) {rk₂ Ds₂ : List String} {neg₂ : Term}
    (ok₂ : SplitOk (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) (nr₂ : ∀ N', neg₂ = .map N' → rk₂ = [])
    (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hKP : ∀ κ, SplitKey (A.map Term.atom) neg (Ds.map Term.atom) κ →
      SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    {v : Term} (hv : TDA Nd L N n v) (vne : ∃ x, TDen Nd Ty v x)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) (keep : Bool)
    {M' : Nat} (hM' : M' < M)
    (hMk : ∀ Z, (Z = .map (rmDyn X) ∨ mapLookup X (.atom "dynamic") = some Z) →
      ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) A.length Ds.length R.length ≤ M')
    (hMo : ∀ b R, mapLookup U (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg₂ b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk₂.length Ds₂.length R.length ≤ M)
    {s : Term} (HR : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf s (keepOp v keep) (.atom "true") st₁ =
        .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) neg (Ds.map Term.atom)) (keepOp v keep) (.atom "true") st₂ = .ok r₂ → RelB r₁ r₂)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) {keyU : Term}
    (hkU : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) keyU =
      .ok (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom))) {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (keepOp v keep) (.atom "true") =
      .ok (.tuple #[T, R, er])) {T' R' er' : Term}
    (runU : Elixir.Module.Types.Descr.«map_update/5» (D m) (.map U) keyU v (modeT keep) (.atom "true") =
      .ok (.tuple #[T', R', er'])) :
    ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) u R' = .ok (.atom "true") := by
  have obT' : OptBase Ty GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := obT.mono (by omega)
  have opsA : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => (ops S i hi).restrict id id id (by omega)
  obtain ⟨U', S', ub, mU, sS⟩ := g_gupd_upperUK obT' mono sub fT fN opsA (j := M') hM'
    (S := fun Z => KRSemUK (TDen Nd Ty) (MOfUK Nd Ty Z) (SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) v keep)
    (m := m) (by omega)
    (fun Z st T Y er f hZ h => g_type_krUK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN (hparts Z hZ).1
      (hparts Z hZ).2.1 hsf hKP hv vne sv keep hM' (hMk Z hZ) HR hm st h) run
  rcases g_update_krBW pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hU sU hv vne sv keep ok₂ nr₂ na₂ hMo hm
      hkU runU with e | ⟨er₀, e⟩ | ⟨T₀, Y, er₀, b, e, -, hb, fb, Dm₂, mDm₂, pR⟩
  · cases e
  · simp at e
  obtain ⟨-, rfl, -⟩ := tuple3_inj e
  have pR' : DPut Ty (TDen Nd Ty) _ R' := pR
  have tU : Tp (.map U') := mapC ⟨U', rfl, descrC_mapsDLUK mU sub⟩
  have incl : TSub Nd Tp (.map U') R' := by
    intro w hw
    obtain ⟨hn, w', hw', hS'⟩ := mapsDL_denUK sp sp' up tr (fun h => sub h) mU w hw
    have last : ∀ Z, (Z = .map (rmDyn X) ∨ mapLookup X (.atom "dynamic") = some Z) →
        KRSemUK (TDen Nd Ty) (MOfUK Nd Ty Z) (SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) v keep w' →
        TDen Nd Tp R' w := by
      intro Z hZ ⟨rs, Dsx, Dm, negx, okx, nrx, keysx, mDmx, hx⟩
      exact dput_mem sp' pR' hn hw' (upd_mono (fun u hu => (hparts Z hZ).2.2 u hu b hb) (fun x h => h) vne okx ok₂
        nr₂ keysx mDmx mDm₂ hx)
    rcases sS w' hS' with h | ⟨Dy, hD, h⟩
    · exact last _ (Or.inl rfl) h
    · exact last _ (Or.inr hD) h
  refine ⟨.map U', ub, ?_⟩
  rw [sub2_eq, g_sub3T sp' tU (dput_tp sp up mapC pR') (by omega), bp_true.mpr incl]
  rfl

/-- `g_gupd_kr_coreUK` for deletions. -/
theorem g_gupd_del_coreUK {X U : List (Term × Term)}
    (hparts : ∀ Z, (Z = .map (rmDyn X) ∨ mapLookup X (.atom "dynamic") = some Z) → TDA Nd L N (n + 1) Z ∧
      (Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none) ∧
      ∀ u, MOfUK Nd Ty Z u → ∀ bU, mapLookup U (.atom "map") = some bU → denMF Ty (TDen Nd Ty) bU u = Bool.true)
    (hU : TDA Nd L N (n + 1) (.map U)) (sU : mapLookup U (.atom "dynamic") = none)
    {A Ds : List String} {neg : Term} (hsf : SFormUK A neg Ds) {rk₂ Ds₂ : List String} {neg₂ : Term}
    (ok₂ : SplitOk (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) (nr₂ : ∀ N', neg₂ = .map N' → rk₂ = [])
    (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hKP : ∀ κ, SplitKey (A.map Term.atom) neg (Ds.map Term.atom) κ →
      SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    {md : String} (hmd : Mode md) {M' : Nat} (hM' : M' < M)
    (hMk : ∀ Z, (Z = .map (rmDyn X) ∨ mapLookup X (.atom "dynamic") = some Z) →
      ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) A.length Ds.length R.length ≤ M')
    (hMo : ∀ b R, mapLookup U (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg₂ b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk₂.length Ds₂.length R.length ≤ M)
    {s : Term} (HR : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf s (cOp (.map []) Bool.true md)
        (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) neg (Ds.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) {keyU : Term}
    (hkU : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) keyU =
      .ok (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom))) {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (cOp (.map []) Bool.true md)
      (.atom "true") = .ok (.tuple #[T, R, er])) {T' R' er' : Term}
    (runU : Elixir.Module.Types.Descr.«map_update/5» (D m) (.map U) keyU (.atom "delete") (.atom md) (.atom "true") =
      .ok (.tuple #[T', R', er'])) :
    ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) u R' = .ok (.atom "true") := by
  have obT' : OptBase Ty GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := obT.mono (by omega)
  have opsA : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => (ops S i hi).restrict id id id (by omega)
  obtain ⟨U', S', ub, mU, sS⟩ := g_gupd_upperUK obT' mono sub fT fN opsA (j := M') hM'
    (S := fun Z => DelSemUK (TDen Nd Ty) (MOfUK Nd Ty Z) (SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) md)
    (m := m) (by omega)
    (fun Z st T Y er f hZ h => g_type_delUK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN (hparts Z hZ).1
      (hparts Z hZ).2.1 hsf hKP hmd hM' (hMk Z hZ) HR hm st h) run
  rcases g_del_updateBW pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hU sU hmd ok₂ nr₂ na₂ hMo hm
      hkU runU with e | ⟨er₀, e⟩ | ⟨T₀, Y, er₀, b, e, -, hb, fb, Dm₂, mDm₂, pR⟩
  · cases e
  · simp at e
  obtain ⟨-, rfl, -⟩ := tuple3_inj e
  have pR' : DPut Ty (TDen Nd Ty) _ R' := pR
  have tU : Tp (.map U') := mapC ⟨U', rfl, descrC_mapsDLUK mU sub⟩
  have incl : TSub Nd Tp (.map U') R' := by
    intro w hw
    obtain ⟨hn, w', hw', hS'⟩ := mapsDL_denUK sp sp' up tr (fun h => sub h) mU w hw
    have last : ∀ Z, (Z = .map (rmDyn X) ∨ mapLookup X (.atom "dynamic") = some Z) →
        DelSemUK (TDen Nd Ty) (MOfUK Nd Ty Z) (SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) md w' →
        TDen Nd Tp R' w := by
      intro Z hZ ⟨rs, Dsx, Dm, negx, okx, nrx, keysx, mDmx, hx⟩
      exact dput_mem sp' pR' hn hw' (del_mono (fun x => gdw_none sp.gc x) (fun u hu => (hparts Z hZ).2.2 u hu b hb)
        hmd okx ok₂ nr₂ keysx mDmx mDm₂ hx)
    rcases sS w' hS' with h | ⟨Dy, hD, h⟩
    · exact last _ (Or.inl rfl) h
    · exact last _ (Or.inr hD) h
  refine ⟨.map U', ub, ?_⟩
  rw [sub2_eq, g_sub3T sp' tU (dput_tp sp up mapC pR') (by omega), bp_true.mpr incl]
  rfl

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_gradual_upper` (`:keep`, `:reject`) and `map_delete_gradual_upper` for every recursive group, on a
map type whose static part is a static type of the group and whose dynamic part, if any, is a static map type `U`
holding it: the upper bound of the update at a key split of the shapes is a subtype of the update of `U` at a split
selecting more keys, from a bound on (`g_gupd_kr_midUK`, `g_gupd_del_midUK`). -/

/-- The parts of a map type whose dynamic part, if any, is the static map type `U` holding the static part. -/
def PartsUK (X U : List (Term × Term)) : Prop :=
  (mapLookup X (.atom "dynamic") = none ∧ X = U) ∨
  (mapLookup X (.atom "dynamic") = some (.map U) ∧ (rmDyn X = [] ∨ ∃ B, ∀ m, B ≤ m →
    (Elixir.Module.Types.Descr.«bare_difference/2» (D m) (.map (rmDyn X)) (.map U)).bind
      (Elixir.Module.Types.Descr.«empty?/1» (D m)) = .ok (.atom "true")))

/-- The splits of the shapes a split relates to, for one mode, with the keys of a split of the upper bound. -/
def FormsUK (s : Term) (rk₂ Ds₂ : List String) (neg₂ : Term) (md : String) : Prop :=
  ∃ (A Ds : List String) (neg : Term), SFormUK A neg Ds ∧
    (∀ κ, SplitKey (A.map Term.atom) neg (Ds.map Term.atom) κ →
      SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ) ∧
    ∀ (m : Nat) (bdd dnf c st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf s (.tuple #[c, .atom md])
        (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) neg (Ds.map Term.atom)) (.tuple #[c, .atom md]) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂

theorem forms_ofUK {s : Term} {rk₂ Ds₂ : List String} {neg₂ : Term}
    (hs : GForm s (SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom))) (md : String) (hmd : Mode md) :
    FormsUK s rk₂ Ds₂ neg₂ md := by
  obtain ⟨s', sf, HR⟩ := dnf_gform_relB hs md hmd
  obtain ⟨A, neg, Ds, rfl, hsf, hKP⟩ := sform_of_sformUK sf
  exact ⟨A, Ds, neg, hsf, hKP, fun m bdd dnf c st₁ st₂ r₁ r₂ h₁ h₂ => HR m bdd dnf c st₁ st₂ h₁ h₂⟩

/-- The static part of a map type with parts is held by `U`. -/
theorem parts_inclUK {node : Term} {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N (n + 1) K₀)
    {X U : List (Term × Term)} (tS : TDA Nd L N (n + 1 + 1) (.map (rmDyn X))) (tU : TDA Nd L N (n + 1 + 1) (.map U))
    {B : Nat} (hI : ∀ m, B ≤ m →
      (Elixir.Module.Types.Descr.«bare_difference/2» (D m) (.map (rmDyn X)) (.map U)).bind
        (Elixir.Module.Types.Descr.«empty?/1» (D m)) = .ok (.atom "true")) :
    GSub Nd L N (n + 1 + 1) (.map (rmDyn X)) (.map U) := by
  obtain ⟨c, tc, run⟩ := pl.pk.gc.diff tS tU
  have h := hI (B + K₀) (by omega)
  rw [run (B + K₀) (by omega)] at h
  simp only [Except.bind] at h
  rw [g_empty1 pl.pk tc (show K₀ ≤ B + K₀ by omega)] at h
  have none : ∀ w, ¬GDen Nd L N (n + 1 + 1) c w := bp_true.mp (boolAtom_inj (by simpa using h))
  have sem := pl.pk.ex.1.diff tS tU (show K₀ ≤ B + K₀ by omega) (run (B + K₀) (by omega))
  exact fun w hw => Classical.byContradiction fun hn => none w ((sem w).mpr ⟨hw, hn⟩)

/-- `:keep` and `:reject` from a bound on, on a map type with parts held by `U`. -/
theorem g_gupd_kr_midUK {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (d : Nat)
    {X U : List (Term × Term)} (hP : PartsUK X U) (cS : Canonical (.map (rmDyn X))) (cU : Canonical (.map U))
    (hS : rmDyn X = [] ∨
      «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hU : «arrows_static?/2» (.map U) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    {v : Term} (cv : Canonical v) (hv : «arrows_static?/2» v (.tuple #[.integer d, node]) = .ok (.atom "true"))
    {s : Term} {rk₂ Ds₂ : List String} {neg₂ : Term}
    (ok₂ : SplitOk (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) (nr₂ : ∀ N', neg₂ = .map N' → rk₂ = [])
    (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (fk : ∀ keep, FormsUK s rk₂ Ds₂ neg₂ (modeS keep)) :
    ∃ B, ∀ m, B ≤ m → ∀ {keyU : Term},
      Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) keyU =
        .ok (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) →
      ∀ keep, Elixir.Module.Types.Descr.«empty?/1» (D m) v = .ok (.atom "false") → ∀ {T R er T' R' er' : Term},
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (keepOp v keep) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      Elixir.Module.Types.Descr.«map_update/5» (D m) (.map U) keyU v (modeT keep) (.atom "true") =
        .ok (.tuple #[T', R', er']) →
      ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) u R' = .ok (.atom "true") := by
  obtain ⟨A₁, Ds₁, neg₁, sf₁, kp₁, HR₁⟩ := fk Bool.true
  obtain ⟨A₀, Ds₀, neg₀, sf₀, kp₀, HR₀⟩ := fk Bool.false
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_put_setup cn rn [.map (rmDyn X), .map U, v]
  have tS : TDA Nd L N (d + 1 + 1) (.map (rmDyn X)) := by
    rcases hS with e | hS
    · rw [e]; exact tda_map descrC_nil hashD_none
    · exact (arrows_static_tda cn mt (d + 1) hS cS (hx _ (by simp))).1
  obtain ⟨tU, shU⟩ := arrows_static_tda cn mt (d + 1) hU cU (hx _ (by simp))
  obtain ⟨tV, sV⟩ := arrows_static_tda cn mt d hv cv (hx _ (by simp))
  have sU : mapLookup U (.atom "dynamic") = none := by
    rcases shU with e | ⟨A, e, sA⟩
    · cases e
    · cases e; exact sA
  obtain ⟨K₀, pl⟩ := pkL (d + 1)
  obtain ⟨M₁, hM₁⟩ := kr_boundBW (rmDyn X) A₁ Ds₁ neg₁
  obtain ⟨M₂, hM₂⟩ := kr_boundBW U A₁ Ds₁ neg₁
  obtain ⟨M₃, hM₃⟩ := kr_boundBW (rmDyn X) A₀ Ds₀ neg₀
  obtain ⟨M₄, hM₄⟩ := kr_boundBW U A₀ Ds₀ neg₀
  obtain ⟨M₅, hM₅⟩ := kr_boundBW U rk₂ Ds₂ neg₂
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift, obT⟩ :=
    lev (d + 1 + 1) (M₁ + M₂ + M₃ + M₄ + M₅ + 1)
  have tyV : Ty v := sub (inF (tda_mono (Nat.le_succ _) tV))
  -- The maps of the parts are maps of `U`.
  have fT' : ∀ {b}, MField (TDA Nd L N (d + 1)) b → MField Ty b := fun fb =>
    OField.mono (ok := MLit (TDA Nd L N (d + 1))) (fun _ h => MLit.mono (E := TDA Nd L N (d + 1)) (E' := Ty)
      (fun _ h => sub (inF (tda_mono (Nat.le_succ _) h))) h) fb
  have sU' : DescrT Nd L N (d + 1) U := tda_succ_fields pl.pk.gc.shape tU
  have sS' : DescrT Nd L N (d + 1) (rmDyn X) := tda_succ_fields pl.pk.gc.shape tS
  have selfU : ∀ u, MOfUK Nd Ty (.map U) u → ∀ bU, mapLookup U (.atom "map") = some bU →
      denMF Ty (TDen Nd Ty) bU u = Bool.true := by
    rintro u ⟨b, ⟨e, -⟩ | ⟨B, e, hb⟩, h⟩ bU hbU
    · cases e
    · cases e; rw [hb] at hbU; cases hbU; exact h
  have inclS : ∀ u, MOfUK Nd Ty (.map (rmDyn X)) u → ∀ bU, mapLookup U (.atom "map") = some bU →
      denMF Ty (TDen Nd Ty) bU u = Bool.true := by
    rintro u ⟨b, ⟨e, -⟩ | ⟨B, e, hb⟩, h⟩ bU hbU
    · cases e
    cases e
    rcases hP with ⟨hD, rfl⟩ | ⟨hD, e | ⟨BI, hI⟩⟩
    · rw [rmDyn_static hD] at hb; rw [hb] at hbU; cases hbU; exact h
    · rw [e] at hb; simp [mapLookup] at hb
    · have incl := parts_inclUK (node := node) pl tS tU hI
      have subM : TSub Nd Tp (.map (rmDyn X)) (.map U) := fun w hw =>
        (tr (sub (inF tU)) w).mp ((lift tU w).mp (incl w ((lift tS w).mpr ((tr (sub (inF tS)) w).mpr hw))))
      exact mfield_sub_of sp sp' up tr hb hbU (fT' (fieldC_map (sS'.fields "map" b hb)))
        (fT' (fieldC_map (sU'.fields "map" bU hbU))) subM u h
  have hparts : ∀ Z, (Z = .map (rmDyn X) ∨ mapLookup X (.atom "dynamic") = some Z) → TDA Nd L N (d + 1 + 1) Z ∧
      (Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none) ∧
      ∀ u, MOfUK Nd Ty Z u → ∀ bU, mapLookup U (.atom "map") = some bU → denMF Ty (TDen Nd Ty) bU u = Bool.true := by
    rintro Z (rfl | hZ)
    · exact ⟨tS, Or.inr ⟨_, rfl, rmDyn_staticGO X⟩, inclS⟩
    · have : Z = .map U := by
        rcases hP with ⟨hD, -⟩ | ⟨hD, -⟩
        · rw [hD] at hZ; cases hZ
        · rw [hD] at hZ; cases hZ; rfl
      subst this
      exact ⟨tU, Or.inr ⟨U, rfl, sU⟩, selfU⟩
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10, fun m hm keyU hkU keep hne T R er T' R' er' run runU => ?_⟩
  have vne : ∃ x, TDen Nd Ty v x := by
    rw [g_empty1T sp tyV (m := m) (by omega)] at hne
    by_cases h : ∀ w, ¬TDen Nd Ty v w
    · rw [bp_true.mpr h] at hne; simp [boolAtom] at hne
    · exact Classical.byContradiction fun e => h fun w hw => e ⟨w, hw⟩
  have mfS : ∀ {A Ds : List String} {neg : Term} {Mx : Nat}, (∀ b R, mapLookup (rmDyn X) (.atom "map") = some b →
        (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
        updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) A.length Ds.length R.length ≤ Mx) →
      (∀ b R, mapLookup U (.atom "map") = some b →
        (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
        updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) A.length Ds.length R.length ≤ Mx) →
      ∀ Z, (Z = .map (rmDyn X) ∨ mapLookup X (.atom "dynamic") = some Z) →
        ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
        (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
        updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) A.length Ds.length R.length ≤ Mx := by
    intro A Ds neg Mx h₁ h₂ Z hZ
    rcases hZ with rfl | hZ
    · exact h₁
    · have : Z = .map U := by
        rcases hP with ⟨hD, -⟩ | ⟨hD, -⟩
        · rw [hD] at hZ; cases hZ
        · rw [hD] at hZ; cases hZ; rfl
      subst this
      exact h₂
  cases keep
  · exact g_gupd_kr_coreUK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hparts tU sU sf₀ ok₂ nr₂ na₂ kp₀ tV
      vne sV Bool.false (M' := M₁ + M₂ + M₃ + M₄) (by omega)
      (mfS (fun b R hb hR => by have := hM₃ b R hb hR; omega) (fun b R hb hR => by have := hM₄ b R hb hR; omega))
      (fun b R hb hR => by have := hM₅ b R hb hR; omega)
      (fun m bdd dnf st₁ st₂ r₁ r₂ h₁ h₂ => HR₀ m bdd dnf _ st₁ st₂ h₁ h₂) hm hkU run runU
  · exact g_gupd_kr_coreUK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hparts tU sU sf₁ ok₂ nr₂ na₂ kp₁ tV
      vne sV Bool.true (M' := M₁ + M₂ + M₃ + M₄) (by omega)
      (mfS (fun b R hb hR => by have := hM₁ b R hb hR; omega) (fun b R hb hR => by have := hM₂ b R hb hR; omega))
      (fun b R hb hR => by have := hM₅ b R hb hR; omega)
      (fun m bdd dnf st₁ st₂ r₁ r₂ h₁ h₂ => HR₁ m bdd dnf _ st₁ st₂ h₁ h₂) hm hkU run runU

/-- Deletions from a bound on, on a map type with parts held by `U`. -/
theorem g_gupd_del_midUK {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (d : Nat)
    {X U : List (Term × Term)} (hP : PartsUK X U) (cS : Canonical (.map (rmDyn X))) (cU : Canonical (.map U))
    (hS : rmDyn X = [] ∨
      «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hU : «arrows_static?/2» (.map U) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    {s : Term} {rk₂ Ds₂ : List String} {neg₂ : Term}
    (ok₂ : SplitOk (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) (nr₂ : ∀ N', neg₂ = .map N' → rk₂ = [])
    (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (fk : ∀ md, Mode md → FormsUK s rk₂ Ds₂ neg₂ md) :
    ∃ B, ∀ m, B ≤ m → ∀ {keyU : Term},
      Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) keyU =
        .ok (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) →
      ∀ md, Mode md → ∀ {T R er T' R' er' : Term},
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (cOp (.map []) Bool.true md) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      Elixir.Module.Types.Descr.«map_update/5» (D m) (.map U) keyU (.atom "delete") (.atom md) (.atom "true") =
        .ok (.tuple #[T', R', er']) →
      ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) u R' = .ok (.atom "true") := by
  obtain ⟨A₁, Ds₁, neg₁, sf₁, kp₁, HR₁⟩ := fk "keep" (Or.inr (Or.inl rfl))
  obtain ⟨A₀, Ds₀, neg₀, sf₀, kp₀, HR₀⟩ := fk "reject" (Or.inr (Or.inr rfl))
  obtain ⟨A₂, Ds₂', neg₂', sf₂, kp₂, HR₂⟩ := fk "force" (Or.inl rfl)
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_put_setup cn rn [.map (rmDyn X), .map U]
  have tS : TDA Nd L N (d + 1 + 1) (.map (rmDyn X)) := by
    rcases hS with e | hS
    · rw [e]; exact tda_map descrC_nil hashD_none
    · exact (arrows_static_tda cn mt (d + 1) hS cS (hx _ (by simp))).1
  obtain ⟨tU, shU⟩ := arrows_static_tda cn mt (d + 1) hU cU (hx _ (by simp))
  have sU : mapLookup U (.atom "dynamic") = none := by
    rcases shU with e | ⟨A, e, sA⟩
    · cases e
    · cases e; exact sA
  obtain ⟨K₀, pl⟩ := pkL (d + 1)
  obtain ⟨M₁, hM₁⟩ := kr_boundBW (rmDyn X) A₁ Ds₁ neg₁
  obtain ⟨M₂, hM₂⟩ := kr_boundBW U A₁ Ds₁ neg₁
  obtain ⟨M₃, hM₃⟩ := kr_boundBW (rmDyn X) A₀ Ds₀ neg₀
  obtain ⟨M₄, hM₄⟩ := kr_boundBW U A₀ Ds₀ neg₀
  obtain ⟨M₅, hM₅⟩ := kr_boundBW U rk₂ Ds₂ neg₂
  obtain ⟨M₆, hM₆⟩ := kr_boundBW (rmDyn X) A₂ Ds₂' neg₂'
  obtain ⟨M₇, hM₇⟩ := kr_boundBW U A₂ Ds₂' neg₂'
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift, obT⟩ :=
    lev (d + 1 + 1) (M₁ + M₂ + M₃ + M₄ + M₆ + M₇ + M₅ + 1)
  -- The maps of the parts are maps of `U`.
  have fT' : ∀ {b}, MField (TDA Nd L N (d + 1)) b → MField Ty b := fun fb =>
    OField.mono (ok := MLit (TDA Nd L N (d + 1))) (fun _ h => MLit.mono (E := TDA Nd L N (d + 1)) (E' := Ty)
      (fun _ h => sub (inF (tda_mono (Nat.le_succ _) h))) h) fb
  have sU' : DescrT Nd L N (d + 1) U := tda_succ_fields pl.pk.gc.shape tU
  have sS' : DescrT Nd L N (d + 1) (rmDyn X) := tda_succ_fields pl.pk.gc.shape tS
  have selfU : ∀ u, MOfUK Nd Ty (.map U) u → ∀ bU, mapLookup U (.atom "map") = some bU →
      denMF Ty (TDen Nd Ty) bU u = Bool.true := by
    rintro u ⟨b, ⟨e, -⟩ | ⟨B, e, hb⟩, h⟩ bU hbU
    · cases e
    · cases e; rw [hb] at hbU; cases hbU; exact h
  have inclS : ∀ u, MOfUK Nd Ty (.map (rmDyn X)) u → ∀ bU, mapLookup U (.atom "map") = some bU →
      denMF Ty (TDen Nd Ty) bU u = Bool.true := by
    rintro u ⟨b, ⟨e, -⟩ | ⟨B, e, hb⟩, h⟩ bU hbU
    · cases e
    cases e
    rcases hP with ⟨hD, rfl⟩ | ⟨hD, e | ⟨BI, hI⟩⟩
    · rw [rmDyn_static hD] at hb; rw [hb] at hbU; cases hbU; exact h
    · rw [e] at hb; simp [mapLookup] at hb
    · have incl := parts_inclUK (node := node) pl tS tU hI
      have subM : TSub Nd Tp (.map (rmDyn X)) (.map U) := fun w hw =>
        (tr (sub (inF tU)) w).mp ((lift tU w).mp (incl w ((lift tS w).mpr ((tr (sub (inF tS)) w).mpr hw))))
      exact mfield_sub_of sp sp' up tr hb hbU (fT' (fieldC_map (sS'.fields "map" b hb)))
        (fT' (fieldC_map (sU'.fields "map" bU hbU))) subM u h
  have hparts : ∀ Z, (Z = .map (rmDyn X) ∨ mapLookup X (.atom "dynamic") = some Z) → TDA Nd L N (d + 1 + 1) Z ∧
      (Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none) ∧
      ∀ u, MOfUK Nd Ty Z u → ∀ bU, mapLookup U (.atom "map") = some bU → denMF Ty (TDen Nd Ty) bU u = Bool.true := by
    rintro Z (rfl | hZ)
    · exact ⟨tS, Or.inr ⟨_, rfl, rmDyn_staticGO X⟩, inclS⟩
    · have : Z = .map U := by
        rcases hP with ⟨hD, -⟩ | ⟨hD, -⟩
        · rw [hD] at hZ; cases hZ
        · rw [hD] at hZ; cases hZ; rfl
      subst this
      exact ⟨tU, Or.inr ⟨U, rfl, sU⟩, selfU⟩
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10, fun m hm keyU hkU md hmd T R er T' R' er' run runU => ?_⟩
  have mfS : ∀ {A Ds : List String} {neg : Term} {Mx : Nat}, (∀ b R, mapLookup (rmDyn X) (.atom "map") = some b →
        (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
        updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) A.length Ds.length R.length ≤ Mx) →
      (∀ b R, mapLookup U (.atom "map") = some b →
        (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
        updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) A.length Ds.length R.length ≤ Mx) →
      ∀ Z, (Z = .map (rmDyn X) ∨ mapLookup X (.atom "dynamic") = some Z) →
        ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
        (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
        updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) A.length Ds.length R.length ≤ Mx := by
    intro A Ds neg Mx h₁ h₂ Z hZ
    rcases hZ with rfl | hZ
    · exact h₁
    · have : Z = .map U := by
        rcases hP with ⟨hD, -⟩ | ⟨hD, -⟩
        · rw [hD] at hZ; cases hZ
        · rw [hD] at hZ; cases hZ; rfl
      subst this
      exact h₂
  rcases hmd with rfl | rfl | rfl
  · exact g_gupd_del_coreUK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hparts tU sU sf₂ ok₂ nr₂ na₂ kp₂
      (Or.inl rfl) (M' := M₁ + M₂ + M₃ + M₄ + M₆ + M₇) (by omega)
      (mfS (fun b R hb hR => by have := hM₆ b R hb hR; omega) (fun b R hb hR => by have := hM₇ b R hb hR; omega))
      (fun b R hb hR => by have := hM₅ b R hb hR; omega)
      (fun m bdd dnf st₁ st₂ r₁ r₂ h₁ h₂ => HR₂ m bdd dnf _ st₁ st₂ h₁ h₂) hm hkU run runU
  · exact g_gupd_del_coreUK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hparts tU sU sf₁ ok₂ nr₂ na₂ kp₁
      (Or.inr (Or.inl rfl)) (M' := M₁ + M₂ + M₃ + M₄ + M₆ + M₇) (by omega)
      (mfS (fun b R hb hR => by have := hM₁ b R hb hR; omega) (fun b R hb hR => by have := hM₂ b R hb hR; omega))
      (fun b R hb hR => by have := hM₅ b R hb hR; omega)
      (fun m bdd dnf st₁ st₂ r₁ r₂ h₁ h₂ => HR₁ m bdd dnf _ st₁ st₂ h₁ h₂) hm hkU run runU
  · exact g_gupd_del_coreUK pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hparts tU sU sf₀ ok₂ nr₂ na₂ kp₀
      (Or.inr (Or.inr rfl)) (M' := M₁ + M₂ + M₃ + M₄ + M₆ + M₇) (by omega)
      (mfS (fun b R hb hR => by have := hM₃ b R hb hR; omega) (fun b R hb hR => by have := hM₄ b R hb hR; omega))
      (fun b R hb hR => by have := hM₅ b R hb hR; omega)
      (fun m bdd dnf st₁ st₂ r₁ r₂ h₁ h₂ => HR₀ m bdd dnf _ st₁ st₂ h₁ h₂) hm hkU run runU

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_gradual_upper` for `:keep` and `:reject` (`g_update_gradual_upper_krUK`) and
`map_delete_gradual_upper` (`g_delete_gradual_upperUK`) for every recursive group: the upper bound of updating at a
gradual key type is a subtype of the update at the upper bounds. -/

/-- The upper bound of a type of the laws. -/
theorem ub_lawUK {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) {a : Term}
    {n : Nat} (ca : Canonical a)
    (hB : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) a (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (dd : Dispatcher) : Elixir.Module.Types.Descr.«upper_bound/1» dd a = .ok (upper a) := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨Nd, L, N, mt, hx, -⟩ := recursive_group_pkgL cn rn [a]
  exact ub_upperGK cn mt ca (hx _ (by simp)) hB dd

theorem modeT_casesUK (keep : Bool) :
    modeT keep = .atom "force" ∨ modeT keep = .atom "keep" ∨ modeT keep = .atom "reject" := by
  cases keep <;> simp [modeT]

/-- The parts of the type holding the upper bound of a map type as dynamic part. -/
theorem parts_dynGUK {X U : List (Term × Term)} (hU : upper (.map X) = .map U) : PartsUK (dynG X) U :=
  Or.inr ⟨by simpa [dynG, mapLookup, upper] using hU, Or.inl (by simp [dynG, rmDyn])⟩

/-- `map_update_gradual_upper` for `:keep` and `:reject`, for every recursive group. -/
theorem g_update_gradual_upper_krUK {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key value : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (hGv : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) value (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∀ keep, Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") →
      ∀ {T R er T' R' er' : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key value (modeT keep) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      Elixir.Module.Types.Descr.«map_update/5» (D m) (upper map) (upper key) (upper value) (modeT keep)
        (.atom "true") = .ok (.tuple #[T', R', er']) →
      ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) u R' = .ok (.atom "true") := by
  obtain ⟨Bk, s, rs', neg', ds', runK, hs, ok', nr', na'⟩ := gkey_gformUK cn rn d ck hGk
  obtain ⟨rk₂, rfl⟩ := atoms_of ok'.hrs
  obtain ⟨Ds₂, rfl, -⟩ := ds_of ok'.hds
  have nr₂ : ∀ N', neg' = .map N' → rk₂ = [] := fun N' e => by have := nr' N' e; cases rk₂ <;> simp_all
  have fk : ∀ keep, FormsUK s rk₂ Ds₂ neg' (modeS keep) := fun keep => forms_ofUK hs _ (mode_modeS keep)
  obtain ⟨BG, hG'⟩ := hG
  obtain ⟨BV, hGv'⟩ := hGv
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, -⟩ := recursive_group_pkgL cn rn [map, value, key]
  -- Updating a map type with parts held by `U`.
  have fin : ∀ {X U : List (Term × Term)} {v : Term}, PartsUK X U → Canonical (.map (rmDyn X)) →
      Canonical (.map U) → (rmDyn X = [] ∨
        «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")) →
      «arrows_static?/2» (.map U) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      Canonical v → «arrows_static?/2» v (.tuple #[.integer d, node]) = .ok (.atom "true") →
      ∃ B, ∀ m, B ≤ m → ∀ keep, Elixir.Module.Types.Descr.«empty?/1» (D m) v = .ok (.atom "false") →
        ∀ {T R er T' R' er' : Term},
        Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (keepOp v keep) (.atom "true") =
          .ok (.tuple #[T, R, er]) →
        Elixir.Module.Types.Descr.«map_update/5» (D m) (.map U) (upper key) v (modeT keep) (.atom "true") =
          .ok (.tuple #[T', R', er']) →
        ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
          Elixir.Module.Types.Descr.«subtype?/2» (D m) u R' = .ok (.atom "true") := by
    intro X U v hP cS cU hS hU cv' hv
    obtain ⟨B, h⟩ := g_gupd_kr_midUK cn rn d hP cS cU hS hU cv' hv ok' nr₂ na' fk
    exact ⟨Bk + B, fun m hm keep hne T R er T' R' er' run runU =>
      h m (by omega) (runK m (by omega)).2 keep hne run runU⟩
  -- Updating `term()` gives no tuple.
  have noTerm : ∀ {k v : Term} {s' : Term} {m : Nat},
      Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) k = .ok s' →
      (v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) → ∀ keep {T R er : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) (.atom "term") k v (modeT keep) (.atom "true") ≠
        .ok (.tuple #[T, R, er]) := by
    intro k v s' m hk sv keep T R er run
    rw [upd5_val _ hk (modeT_casesUK keep) sv] at run
    simp [Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
  rcases gradual_casesGP cn mt₀ cv (hx₀ _ (by simp)) hGv' with ⟨hvs, sv⟩ | ⟨Zv, Dv, rfl, hZ, -, cDv, -, hDv, -⟩
  · -- A static value.
    have uv : upper value = value := by
      rcases sv with rfl | ⟨Z, rfl, sZ⟩
      · rfl
      · exact upper_static sZ
    rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, hI⟩
    · rcases sm with rfl | ⟨X, rfl, sX⟩
      · exact ⟨Bk, fun m hm keep _ T R er T' R' er' run _ =>
          absurd run (noTerm (runK m hm).1 sv keep)⟩
      obtain ⟨B, h⟩ := fin (Or.inl ⟨sX, rfl⟩) (by rw [rmDyn_static sX]; exact cm) cm
        (Or.inr (by rw [rmDyn_static sX]; exact hs)) hs cv hvs
      refine ⟨Bk + B, fun m hm keep hne T R er T' R' er' run runU => ?_⟩
      rw [upd5_val _ (runK m (by omega)).1 (modeT_casesUK keep) sv] at run
      rw [upper_static sX, uv] at runU
      exact h m (by omega) keep hne (by rw [keepOp_cOp]; exact run) runU
    · have shD := (arrows_static_tda cn mt₀ (d + 1) hDy cDy (hashD_of_lookup (hx₀ _ (by simp)) hD)).2
      rcases shD with rfl | ⟨U, rfl, sU⟩
      · exact ⟨Bk, fun m hm keep _ T R er T' R' er' _ runU => by
          rw [upper_dyn hD, uv] at runU
          exact (noTerm (runK m hm).2 sv keep runU).elim⟩
      obtain ⟨B, h⟩ := fin (Or.inr ⟨hD, Or.inr ⟨BG, hI⟩⟩) cS cDy (Or.inr hS) hDy cv hvs
      refine ⟨Bk + B, fun m hm keep hne T R er T' R' er' run runU => ?_⟩
      rw [upd5_val _ (runK m (by omega)).1 (modeT_casesUK keep) sv] at run
      rw [upper_dyn hD, uv] at runU
      exact h m (by omega) keep hne (by rw [keepOp_cOp]; exact run) runU
  · -- A gradual value: its dynamic part updates the type holding the map type's upper bound as dynamic part.
    have sDv := (arrows_static_tda cn mt₀ d hDv cDv (hashD_of_lookup (hx₀ _ (by simp)) hZ)).2
    have uv : upper (.map Zv) = Dv := upper_dyn hZ
    have gmap : ∀ {X U : List (Term × Term)}, upper (.map X) = .map U → Canonical (.map U) →
        «arrows_static?/2» (.map U) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
        Canonical (.map (rmDyn X)) →
        «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
        ∃ B, ∀ m, B ≤ m → ∀ keep, Elixir.Module.Types.Descr.«empty?/1» (D m) (.map Zv) = .ok (.atom "false") →
          ∀ {T R er T' R' er' : Term},
          Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key (.map Zv) (modeT keep) (.atom "true") =
            .ok (.tuple #[T, R, er]) →
          Elixir.Module.Types.Descr.«map_update/5» (D m) (.map U) (upper key) Dv (modeT keep) (.atom "true") =
            .ok (.tuple #[T', R', er']) →
          ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
            Elixir.Module.Types.Descr.«subtype?/2» (D m) u R' = .ok (.atom "true") := by
      intro X U hU cU hUs cS hS
      obtain ⟨Nd₁, L₁, N₁, mt₁, hx₁, pkL₁⟩ := recursive_group_pkgL cn rn [.map (rmDyn X)]
      have tS := (arrows_static_tda cn mt₁ (d + 1) hS cS (hx₁ _ (by simp))).1
      obtain ⟨KJ, plJ⟩ := pkL₁ (d + 1)
      have e0 : rmDyn (dynG X) = [] := by simp [dynG, rmDyn]
      obtain ⟨B, h⟩ := fin (parts_dynGUK hU) (by rw [e0]; exact canon_nilGP) cU (Or.inl e0) hUs cDv hDv
      refine ⟨Bk + B + KJ, fun m hm keep hne T R er T' R' er' run runU => ?_⟩
      obtain ⟨b, mo⟩ := map_onlyGP plJ tS (m := m) (by omega)
      cases b
      · rw [upd5_gval_bad X (runK m (by omega)).1 (modeT_casesUK keep) hZ mo] at run; cases run
      rw [upd5_gval X (runK m (by omega)).1 (modeT_casesUK keep) hZ mo] at run
      rw [empty_gval hZ sDv m] at hne
      exact h m (by omega) keep hne (by rw [keepOp_cOp]; exact run) runU
    rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, -⟩
    · rcases sm with rfl | ⟨X, rfl, sX⟩
      · exact ⟨Bk, fun m hm keep _ T R er T' R' er' _ runU => by
          rw [uv] at runU
          exact (noTerm (runK m hm).2 sDv keep runU).elim⟩
      obtain ⟨B, h⟩ := gmap (upper_static sX) cm hs (by rw [rmDyn_static sX]; exact cm) (by rw [rmDyn_static sX]; exact hs)
      exact ⟨B, fun m hm keep hne T R er T' R' er' run runU => h m hm keep hne run
        (by rw [upper_static sX, uv] at runU; exact runU)⟩
    · have shD := (arrows_static_tda cn mt₀ (d + 1) hDy cDy (hashD_of_lookup (hx₀ _ (by simp)) hD)).2
      rcases shD with rfl | ⟨U, rfl, sU⟩
      · exact ⟨Bk, fun m hm keep _ T R er T' R' er' _ runU => by
          rw [upper_dyn hD, uv] at runU
          exact (noTerm (runK m hm).2 sDv keep runU).elim⟩
      obtain ⟨B, h⟩ := gmap (upper_dyn hD) cDy hDy cS hS
      exact ⟨B, fun m hm keep hne T R er T' R' er' run runU => h m hm keep hne run
        (by rw [upper_dyn hD, uv] at runU; exact runU)⟩

/-- `map_delete_gradual_upper` for every recursive group. -/
theorem g_delete_gradual_upperUK {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key : Term} (cm : Canonical map) (ck : Canonical key)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∀ md, Mode md → ∀ {T R er T' R' er' : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key (.atom "delete") (.atom md) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      Elixir.Module.Types.Descr.«map_update/5» (D m) (upper map) (upper key) (.atom "delete") (.atom md)
        (.atom "true") = .ok (.tuple #[T', R', er']) →
      ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) u R' = .ok (.atom "true") := by
  obtain ⟨Bk, s, rs', neg', ds', runK, hs, ok', nr', na'⟩ := gkey_gformUK cn rn d ck hGk
  obtain ⟨rk₂, rfl⟩ := atoms_of ok'.hrs
  obtain ⟨Ds₂, rfl, -⟩ := ds_of ok'.hds
  have nr₂ : ∀ N', neg' = .map N' → rk₂ = [] := fun N' e => by have := nr' N' e; cases rk₂ <;> simp_all
  have fk : ∀ md, Mode md → FormsUK s rk₂ Ds₂ neg' md := fun md hmd => forms_ofUK hs md hmd
  obtain ⟨BG, hG'⟩ := hG
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, -⟩ := recursive_group_pkgL cn rn [map, key]
  have fin : ∀ {X U : List (Term × Term)}, PartsUK X U → Canonical (.map (rmDyn X)) →
      Canonical (.map U) → (rmDyn X = [] ∨
        «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true")) →
      «arrows_static?/2» (.map U) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      ∃ B, ∀ m, B ≤ m → ∀ md, Mode md → ∀ {T R er T' R' er' : Term},
        Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key (.atom "delete") (.atom md) (.atom "true") =
          .ok (.tuple #[T, R, er]) →
        Elixir.Module.Types.Descr.«map_update/5» (D m) (.map U) (upper key) (.atom "delete") (.atom md)
          (.atom "true") = .ok (.tuple #[T', R', er']) →
        ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
          Elixir.Module.Types.Descr.«subtype?/2» (D m) u R' = .ok (.atom "true") := by
    intro X U hP cS cU hS hU
    obtain ⟨B, h⟩ := g_gupd_del_midUK cn rn d hP cS cU hS hU ok' nr₂ na' fk
    refine ⟨Bk + B, fun m hm md hmd T R er T' R' er' run runU => ?_⟩
    rw [upd5_del _ (runK m (by omega)).1 hmd] at run
    exact h m (by omega) (runK m (by omega)).2 md hmd run runU
  have noTerm : ∀ {k s' : Term} {m : Nat},
      Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) k = .ok s' → ∀ md, Mode md → ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) (.atom "term") k (.atom "delete") (.atom md) (.atom "true") ≠
        .ok (.tuple #[T, R, er]) := by
    intro k s' m hk md hmd T R er run
    rw [upd5_del _ hk hmd] at run
    simp [Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
  rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, hI⟩
  · rcases sm with rfl | ⟨X, rfl, sX⟩
    · exact ⟨Bk, fun m hm md hmd T R er T' R' er' run _ => absurd run (noTerm (runK m hm).1 md hmd)⟩
    obtain ⟨B, h⟩ := fin (Or.inl ⟨sX, rfl⟩) (by rw [rmDyn_static sX]; exact cm) cm
      (Or.inr (by rw [rmDyn_static sX]; exact hs)) hs
    exact ⟨B, fun m hm md hmd T R er T' R' er' run runU => h m hm md hmd run
      (by rw [upper_static sX] at runU; exact runU)⟩
  · have shD := (arrows_static_tda cn mt₀ (d + 1) hDy cDy (hashD_of_lookup (hx₀ _ (by simp)) hD)).2
    rcases shD with rfl | ⟨U, rfl, sU⟩
    · exact ⟨Bk, fun m hm md hmd T R er T' R' er' _ runU => by
        rw [upper_dyn hD] at runU
        exact (noTerm (runK m hm).2 md hmd runU).elim⟩
    obtain ⟨B, h⟩ := fin (Or.inr ⟨hD, Or.inr ⟨BG, hI⟩⟩) cS cDy (Or.inr hS) hDy
    exact ⟨B, fun m hm md hmd T R er T' R' er' run runU => h m hm md hmd run
      (by rw [upper_dyn hD] at runU; exact runU)⟩

end Elixir.STTDescrProofsTest.Nest
