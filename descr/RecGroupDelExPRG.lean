module

public import Erlang.program
public import RecGroupDelExPRF

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_delete_precise` on a static map type of a group at one call depth, with a static (`g_del_prec_ssPR`) or a
gradual (`g_del_prec_sgPR`) less precise map type. -/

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

/-- Deleting at the split of a gradual key type on a static map type: the run's parts, from its success. -/
theorem g_del_sviewPR {X : List (Term × Term)} (tX : TDA Nd L N (n + 1) (.map X))
    (sX : mapLookup X (.atom "dynamic") = none)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {A Df : List String} {nf : Term} (hsf : SFormUK A nf Df) {rs A' : List String}
    (hp : (nf = .atom "nil" ∧ rs = A ∧ A' = []) ∨ (∃ N, nf = .map N ∧ rs = [] ∧ A' = A))
    {md : String} (hmd : Mode md)
    (HR : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf (gsT rk Os ng Ds Do)
        (cOp (.map []) Bool.true md) (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) nf (Df.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂)
    {J : Nat} (hJ : J < M) (hB : PartBoundPR (.map X) rk Os ng Ds Do A Df nf J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m + 1)) (.map X) (gsT rk Os ng Ds Do)
      (cOp (.map []) Bool.true md) (.atom "true") = .ok (.tuple #[T, R, er])) :
    Elixir.Module.Types.Descr.«map_only?/1» (D (m + 1)) (.map X) = .ok (.atom "true") ∧ F J T ∧
      (∀ x, TDen Nd Ty T x ↔ ∃ w, MOfUK Nd Ty (.map X) w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x) ∧
      FoundG (MOfUK Nd Ty (.map X)) rk Os ng Ds Do md Bool.true ∧ (∃ u, MOfUK Nd Ty (.map X) u) ∧
      ∃ Yl, R = .map Yl ∧ MapsDL (F J) Ty (TDen Nd Ty) Yl
        (DRS (TDen Nd Ty) (MOfUK Nd Ty (.map X)) rs nf Df A' md) := by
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
  obtain ⟨r, hr, o, y⟩ := g_part_precPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tX shX gs hsf hp hmd HR hJ hB (m := m + 1) (by omega) Bool.true
  replace hr : Elixir.Module.Types.Descr.«map_update_static/5» (D (m + 1)) (.map X) (gsT rk Os ng Ds Do)
      (cOp (.map []) Bool.true md) (.atom "true") (.atom "true") = .ok r := hr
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

/-- `map_delete_precise` on static map types of a group at one call depth. -/
theorem g_del_prec_ssPR {X X₂ : List (Term × Term)}
    (tX : TDA Nd L N (n + 1) (.map X)) (sX : mapLookup X (.atom "dynamic") = none)
    (tX₂ : TDA Nd L N (n + 1) (.map X₂)) (sX₂ : mapLookup X₂ (.atom "dynamic") = none)
    (s21 : GSub Nd L N (n + 1) (.map X₂) (.map X)) (s12 : GSub Nd L N (n + 1) (.map X) (.map X₂))
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {A Df : List String} {nf : Term} (hsf : SFormUK A nf Df) {rs A' : List String}
    (hp : (nf = .atom "nil" ∧ rs = A ∧ A' = []) ∨ (∃ N, nf = .map N ∧ rs = [] ∧ A' = A))
    {md : String} (hmd : Mode md)
    (HR : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf (gsT rk Os ng Ds Do)
        (cOp (.map []) Bool.true md) (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) nf (Df.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂)
    {J : Nat} (hJ : J < M) (hB : PartBoundPR (.map X) rk Os ng Ds Do A Df nf J)
    (hB₂ : PartBoundPR (.map X₂) rk Os ng Ds Do A Df nf J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m + 1)) (.map X) (gsT rk Os ng Ds Do)
      (cOp (.map []) Bool.true md) (.atom "true") = .ok (.tuple #[T, R, er])) :
    ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m + 1)) (.map X₂) (gsT rk Os ng Ds Do)
        (cOp (.map []) Bool.true md) (.atom "true") = .ok (.tuple #[T₂, R₂, er₂]) ∧
      «precise?/2» (D (m + 1)) T T₂ = .ok (.atom "true") ∧ «precise?/2» (D (m + 1)) R R₂ = .ok (.atom "true") := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  have shX₂ : Term.map X₂ = .atom "term" ∨ ∃ B, Term.map X₂ = .map B ∧ mapLookup B (.atom "dynamic") = none :=
    Or.inr ⟨X₂, rfl, sX₂⟩
  have shX : Term.map X = .atom "term" ∨ ∃ B, Term.map X = .map B ∧ mapLookup B (.atom "dynamic") = none :=
    Or.inr ⟨X, rfl, sX⟩
  obtain ⟨okD, nrD⟩ := drs_okPR hsf hp
  have nn : ∀ x, ¬TDen Nd Ty (.map []) x := fun x => gdw_none sp.gc x
  have drsM : ∀ {M₁ M₂ : MW GW → Prop}, (∀ u, M₁ u → M₂ u) → ∀ w,
      DRS (TDen Nd Ty) M₁ rs nf Df A' md w → DRS (TDen Nd Ty) M₂ rs nf Df A' md w :=
    fun hM w h => drs_mono nn hM hmd okD okD nrD (fun κ h => h) (fun a m => Or.inl m) h
  obtain ⟨mo, hT, sT, fnd, ⟨u₀, hu₀⟩, Yl, rfl, mY⟩ := g_del_sviewPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN cg unf tX sX gs hsf hp hmd HR hJ hB hm run
  have m21 := mofPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tX₂ tX shX s21
  have m12 := mofPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tX tX₂ shX₂ s12
  have mo₂ := map_only_monoPA pl tX tX₂ s21 (m := m' + 2 + 1) (by omega) mo
  obtain ⟨bk₂, kD₂, hbk₂⟩ := descr_keyGP shX₂
  obtain ⟨b₀, hb₀, -⟩ := m12 u₀ hu₀
  have kD₂' : Elixir.Module.Types.Descr.«descr_key?/2» (.map X₂) (.atom "map") = .ok (.atom "true") := by
    rw [kD₂, hbk₂.mpr ⟨b₀, hb₀⟩]; rfl
  obtain ⟨r₂, hr₂, o₂, y₂⟩ := g_part_precPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tX₂ shX₂ gs hsf hp hmd HR hJ hB₂ (m := m' + 2 + 1) (by omega) Bool.true
  replace hr₂ : Elixir.Module.Types.Descr.«map_update_static/5» (D (m' + 2 + 1)) (.map X₂) (gsT rk Os ng Ds Do)
      (cOp (.map []) Bool.true md) (.atom "true") (.atom "true") = .ok r₂ := hr₂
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
      exact (mapsDL_iffUO sp sp' up tr (fun h => sub h) mY w).mpr (msem_monoUO (fun u h => drsM m21 u h)
        ((mapsDL_iffUO sp sp' up tr (fun h => sub h) mY₂ w).mp hw)))
    (fun w hw => by
      rw [upper_static (mapsDL_static mY)] at hw; rw [upper_static (mapsDL_static mY₂)]
      exact (mapsDL_iffUO sp sp' up tr (fun h => sub h) mY₂ w).mpr (msem_monoUO (fun u h => drsM m12 u h)
        ((mapsDL_iffUO sp sp' up tr (fun h => sub h) mY w).mp hw)))
  exact ⟨T₂, .map Yl₂, Term.list el₂, run₂, pT, pR⟩

/-- `map_delete_precise` on a static map type and a less precise gradual map type of a group at one call depth. -/
theorem g_del_prec_sgPR {X X₂ : List (Term × Term)} {Dy₂ : Term}
    (tX : TDA Nd L N (n + 1) (.map X)) (sX : mapLookup X (.atom "dynamic") = none)
    (hD₂ : mapLookup X₂ (.atom "dynamic") = some Dy₂)
    (tS₂ : TDA Nd L N (n + 1) (.map (rmDyn X₂))) (tD₂ : TDA Nd L N (n + 1) Dy₂)
    (shD₂ : Dy₂ = .atom "term" ∨ ∃ B, Dy₂ = .map B ∧ mapLookup B (.atom "dynamic") = none)
    (sLo : GSub Nd L N (n + 1) (.map (rmDyn X₂)) (.map X)) (sUp : GSub Nd L N (n + 1) (.map X) Dy₂)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {A Df : List String} {nf : Term} (hsf : SFormUK A nf Df) {rs A' : List String}
    (hp : (nf = .atom "nil" ∧ rs = A ∧ A' = []) ∨ (∃ N, nf = .map N ∧ rs = [] ∧ A' = A))
    {md : String} (hmd : Mode md)
    (HR : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf (gsT rk Os ng Ds Do)
        (cOp (.map []) Bool.true md) (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) nf (Df.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂)
    {J : Nat} (hJ : J < M) (hB : PartBoundPR (.map X) rk Os ng Ds Do A Df nf J)
    (hBS₂ : PartBoundPR (.map (rmDyn X₂)) rk Os ng Ds Do A Df nf J) (hBD₂ : PartBoundPR Dy₂ rk Os ng Ds Do A Df nf J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m + 1)) (.map X) (gsT rk Os ng Ds Do)
      (cOp (.map []) Bool.true md) (.atom "true") = .ok (.tuple #[T, R, er])) :
    ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m + 1)) (.map X₂) (gsT rk Os ng Ds Do)
        (cOp (.map []) Bool.true md) (.atom "true") = .ok (.tuple #[T₂, R₂, er₂]) ∧
      «precise?/2» (D (m + 1)) T T₂ = .ok (.atom "true") ∧ «precise?/2» (D (m + 1)) R R₂ = .ok (.atom "true") := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  have shX : Term.map X = .atom "term" ∨ ∃ B, Term.map X = .map B ∧ mapLookup B (.atom "dynamic") = none :=
    Or.inr ⟨X, rfl, sX⟩
  have shS : ∀ {X : List (Term × Term)}, Term.map (rmDyn X) = .atom "term" ∨ ∃ B, Term.map (rmDyn X) = .map B ∧
      mapLookup B (.atom "dynamic") = none := fun {X} => Or.inr ⟨_, rfl, rmDyn_staticGO X⟩
  obtain ⟨okD, nrD⟩ := drs_okPR hsf hp
  have nn : ∀ x, ¬TDen Nd Ty (.map []) x := fun x => gdw_none sp.gc x
  have drsM : ∀ {M₁ M₂ : MW GW → Prop}, (∀ u, M₁ u → M₂ u) → ∀ w,
      DRS (TDen Nd Ty) M₁ rs nf Df A' md w → DRS (TDen Nd Ty) M₂ rs nf Df A' md w :=
    fun hM w h => drs_mono nn hM hmd okD okD nrD (fun κ h => h) (fun a m => Or.inl m) h
  obtain ⟨mo, hT, sT, fnd, ⟨u₀, hu₀⟩, Yl, rfl, mY⟩ := g_del_sviewPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN cg unf tX sX gs hsf hp hmd HR hJ hB hm run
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
  have sview := fun {Z : Term} {st : Bool} {r : Term} (o : OldDelUO Nd Ty (F J) Z rk Os ng Ds Do md st r)
      (y : ∀ T Y er f, r = .tuple #[T, Y, er, f] → (∃ u, MOfUK Nd Ty Z u) →
        MapsYL (F J) Ty (TDen Nd Ty) Y (DRS (TDen Nd Ty) (MOfUK Nd Ty Z) rs nf Df A' md)) =>
    spart_viewUO sp (fN J) o
      (Rl := fun S => ∀ w, S w ↔ (∃ u, MOfUK Nd Ty Z u) ∧ DRS (TDen Nd Ty) (MOfUK Nd Ty Z) rs nf Df A' md w)
      (fun nm w => ⟨fun h => h.elim, fun ⟨⟨u, hu⟩, _⟩ => nm u hu⟩)
      (fun T Y er f e ex => by
        obtain ⟨Yl, e', mY⟩ := mapsDL_of_ylUO (y T Y er f e ex)
        exact ⟨Yl, _, e', mY, fun w => ⟨fun h => ⟨ex, h⟩, fun h => h.2⟩⟩)
  obtain ⟨rd₂, hrd₂, od₂, yd₂⟩ := g_part_precPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tD₂ shD₂ gs hsf hp hmd HR hJ hBD₂ (m := m' + 2 + 1)
    (by omega) Bool.false
  obtain ⟨rs₂, hrs₂, os₂, ys₂⟩ := g_part_precPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tS₂ shS gs hsf hp hmd HR hJ hBS₂ (m := m' + 2 + 1)
    (by omega) Bool.true
  replace hrd₂ : Elixir.Module.Types.Descr.«map_update_static/5» (D (m' + 2 + 1)) Dy₂ (gsT rk Os ng Ds Do)
      (cOp (.map []) Bool.true md) (.atom "true") (.atom "false") = .ok rd₂ := hrd₂
  replace hrs₂ : Elixir.Module.Types.Descr.«map_update_static/5» (D (m' + 2 + 1)) (.map (rmDyn X₂))
      (gsT rk Os ng Ds Do) (cOp (.map []) Bool.true md) (.atom "true") (.atom "true") = .ok rs₂ := hrs₂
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
        obtain ⟨-, h⟩ := (iS₂ u).mp h
        exact drsM mS₂₁ u h) ((loR₂ w).mp hw)))
    (fun w hw => by
      rw [upper_static (mapsDL_static mY)] at hw
      exact (upR₂ w).mpr (msem_monoUO (fun u h => Or.inr ((iD₂ u).mpr ⟨⟨u₀, mXD u₀ hu₀⟩, drsM mXD u h⟩))
        ((mapsDL_iffUO sp sp' up tr (fun h => sub h) mY w).mp hw)))
  exact ⟨T₂, R₂, Term.list (se₂ ++ el₂), run₂, pT, pR⟩

end

end Elixir.STTDescrProofsTest.Nest
