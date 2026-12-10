module

public import Erlang.program
public import RecGroupDelExPRE

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_delete_precise` on gradual map types of a group at one call depth (`g_del_prec_ggPR`): deleting at the split
of a gradual key type from a less precise gradual map type runs, and its old values and maps are less precise. -/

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
/-- The map field of a part is a field over `Ty`. -/
theorem mfield_tyPR {Z b : Term} (hZ : TDA Nd L N (n + 1) Z) (hb : MFieldOfKG Z b) : MField Ty b := by
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  rcases hb with ⟨rfl, rfl⟩ | ⟨B, rfl, hb⟩
  · exact Or.inl ⟨61102469, rfl⟩
  · have sX : DescrT Nd L N n B := tda_succ_fields pl.pk.gc.shape hZ
    exact OField.mono (ok := MLit (TDA Nd L N n)) (fun _ h => MLit.mono (E := TDA Nd L N n) (E' := Ty)
      (fun _ h => subB h) h) (fieldC_map (sX.fields "map" b hb))

omit cg unf in
/-- Inclusions of parts as inclusions over `Tp`. -/
theorem tsubPR {a b : Term} (ta : TDA Nd L N (n + 1) a) (tb : TDA Nd L N (n + 1) b)
    (h : GSub Nd L N (n + 1) a b) : TSub Nd Tp a b := fun w hw =>
  (tr (sub (inF tb)) w).mp ((lift tb w).mp (h w ((lift ta w).mpr ((tr (sub (inF ta)) w).mpr hw))))

omit cg unf in
/-- The maps of an included part are maps of the other. -/
theorem mofPR {Z₁ Z₂ : Term} (t₁ : TDA Nd L N (n + 1) Z₁) (t₂ : TDA Nd L N (n + 1) Z₂)
    (sh₂ : Z₂ = .atom "term" ∨ ∃ B, Z₂ = .map B ∧ mapLookup B (.atom "dynamic") = none)
    (h : GSub Nd L N (n + 1) Z₁ Z₂) : ∀ u, MOfUK Nd Ty Z₁ u → MOfUK Nd Ty Z₂ u := by
  intro u ⟨b₁, hb₁, hu⟩
  have ts := tsubPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN t₁ t₂ h
  have fb₁ := mfield_tyPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN t₁ hb₁
  obtain ⟨b₂, hb₂⟩ := mfield_existsPA sp sp' up tr hb₁ fb₁ ts (sh₂.imp id fun ⟨B, e, _⟩ => ⟨B, e⟩) hu
  exact ⟨b₂, hb₂, mfield_subPA sp sp' up tr hb₁ hb₂ fb₁ (mfield_tyPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN t₂ hb₂) ts u hu⟩

/-- `map_delete_precise` on gradual map types of a group at one call depth. -/
theorem g_del_prec_ggPR {X X₂ : List (Term × Term)} {Dy Dy₂ : Term}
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
    {md : String} (hmd : Mode md)
    (HR : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf (gsT rk Os ng Ds Do)
        (cOp (.map []) Bool.true md) (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) nf (Df.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂)
    {J : Nat} (hJ : J < M) (hBS : PartBoundPR (.map (rmDyn X)) rk Os ng Ds Do A Df nf J)
    (hBD : PartBoundPR Dy rk Os ng Ds Do A Df nf J) (hBS₂ : PartBoundPR (.map (rmDyn X₂)) rk Os ng Ds Do A Df nf J)
    (hBD₂ : PartBoundPR Dy₂ rk Os ng Ds Do A Df nf J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) (gsT rk Os ng Ds Do)
      (cOp (.map []) Bool.true md) (.atom "true") = .ok (.tuple #[T, R, er])) :
    ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X₂) (gsT rk Os ng Ds Do)
        (cOp (.map []) Bool.true md) (.atom "true") = .ok (.tuple #[T₂, R₂, er₂]) ∧
      «precise?/2» (D m) T T₂ = .ok (.atom "true") ∧ «precise?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have shS : ∀ {X : List (Term × Term)}, Term.map (rmDyn X) = .atom "term" ∨ ∃ B, Term.map (rmDyn X) = .map B ∧
      mapLookup B (.atom "dynamic") = none := fun {X} => Or.inr ⟨_, rfl, rmDyn_staticGO X⟩
  obtain ⟨okD, nrD⟩ := drs_okPR hsf hp
  have nn : ∀ x, ¬TDen Nd Ty (.map []) x := fun x => gdw_none sp.gc x
  have drsM : ∀ {M₁ M₂ : MW GW → Prop}, (∀ u, M₁ u → M₂ u) → ∀ w,
      DRS (TDen Nd Ty) M₁ rs nf Df A' md w → DRS (TDen Nd Ty) M₂ rs nf Df A' md w :=
    fun hM w h => drs_mono nn hM hmd okD okD nrD (fun κ h => h) (fun a m => Or.inl m) h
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
      (hB : PartBoundPR Z rk Os ng Ds Do A Df nf J) (st : Bool) =>
    g_part_precPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hZ shZ gs hsf hp hmd HR hJ hB hm st
  -- The dynamic part's update gives static maps.
  have stat : ∀ {Z : Term} {st : Bool} {r : Term}, OldDelUO Nd Ty (F J) Z rk Os ng Ds Do md st r →
      (∀ T Y er f, r = .tuple #[T, Y, er, f] → (∃ u, MOfUK Nd Ty Z u) →
        MapsYL (F J) Ty (TDen Nd Ty) Y (DRS (TDen Nd Ty) (MOfUK Nd Ty Z) rs nf Df A' md)) →
      ∀ Td Yd ed fd, r = .tuple #[Td, Yd, ed, fd] → ∃ Y', Yd = .map Y' ∧ mapLookup Y' (.atom "dynamic") = none := by
    intro Z st r o y Td Yd ed fd e
    rcases o with ⟨h | h, -⟩ | ⟨T', Y', el, f, e', ex, -⟩
    · rw [e] at h; cases h
    · rw [e] at h
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at h
      exact ⟨[], h.2.1, rfl⟩
    · obtain ⟨Yl, eY, mY⟩ := mapsDL_of_ylUO (y _ _ _ _ e ex)
      exact ⟨Yl, eY, mapsDL_static mY⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨rd, hrd, od, yd⟩ := part tD shD hBD Bool.false
  obtain ⟨rs₁, hrs, os, ys⟩ := part tS shS hBS Bool.true
  replace hrd : Elixir.Module.Types.Descr.«map_update_static/5» (D (k' + 1 + 1)) Dy (gsT rk Os ng Ds Do)
      (cOp (.map []) Bool.true md) (.atom "true") (.atom "false") = .ok rd := hrd
  replace hrs : Elixir.Module.Types.Descr.«map_update_static/5» (D (k' + 1 + 1)) (.map (rmDyn X)) (gsT rk Os ng Ds Do)
      (cOp (.map []) Bool.true md) (.atom "true") (.atom "true") = .ok rs₁ := hrs
  have hdyn : ∀ Td Yd ed fd, Elixir.Module.Types.Descr.«map_update_static/5» (D (k' + 1 + 1)) Dy (gsT rk Os ng Ds Do)
      (cOp (.map []) Bool.true md) (.atom "true") (.atom "false") = .ok (.tuple #[Td, Yd, ed, fd]) →
      ∃ Y', Yd = .map Y' ∧ mapLookup Y' (.atom "dynamic") = none := fun Td Yd ed fd h =>
    stat od yd Td Yd ed fd (Except.ok.inj (hrd.symm.trans h))
  obtain ⟨Yd₀, res, sd₀, ⟨Td₀, ed₀, fd₀, hdy⟩, -, hres, -, -⟩ := grad_upd_inv hD hdyn run
  rw [hrd] at hdy; cases hdy
  rw [hrs] at hres; cases hres
  -- The exact maps of a static part.
  have sview := fun {Z : Term} {st : Bool} {r : Term} (o : OldDelUO Nd Ty (F J) Z rk Os ng Ds Do md st r)
      (y : ∀ T Y er f, r = .tuple #[T, Y, er, f] → (∃ u, MOfUK Nd Ty Z u) →
        MapsYL (F J) Ty (TDen Nd Ty) Y (DRS (TDen Nd Ty) (MOfUK Nd Ty Z) rs nf Df A' md)) =>
    spart_viewUO sp (fN J) o
      (Rl := fun S => ∀ w, S w ↔ (∃ u, MOfUK Nd Ty Z u) ∧ DRS (TDen Nd Ty) (MOfUK Nd Ty Z) rs nf Df A' md w)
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
  obtain ⟨rd₂, hrd₂, od₂, yd₂⟩ := part tD₂ shD₂ hBD₂ Bool.false
  obtain ⟨rs₂, hrs₂, os₂, ys₂⟩ := part tS₂ shS hBS₂ Bool.true
  replace hrd₂ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k' + 1 + 1)) Dy₂ (gsT rk Os ng Ds Do)
      (cOp (.map []) Bool.true md) (.atom "true") (.atom "false") = .ok rd₂ := hrd₂
  replace hrs₂ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k' + 1 + 1)) (.map (rmDyn X₂))
      (gsT rk Os ng Ds Do) (cOp (.map []) Bool.true md) (.atom "true") (.atom "true") = .ok rs₂ := hrs₂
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
    exact (iS u).mpr ⟨⟨v, mS₂₁ v hv⟩, drsM mS₂₁ u h⟩) ((loR₂ w).mp hw))
  have uR : TSub Nd Tp (upper R) (upper R₂) := fun w hw => (upR₂ w).mpr (msem_monoUO (fun u h => by
    refine Or.inr ((iD₂ u).mpr ⟨⟨u₀, mD₁₂ u₀ hu₀⟩, ?_⟩)
    rcases h with h | h
    · obtain ⟨-, h⟩ := (iS u).mp h
      exact drsM (fun v h => mD₁₂ v (mSD v h)) u h
    · obtain ⟨-, h⟩ := (iD u).mp h
      exact drsM mD₁₂ u h) ((upR w).mp hw))
  exact ⟨T₂, R₂, Term.list (se₂ ++ el₂), run₂, ggT_precise_true sp gT gT₂ (by omega) lT uT,
    ggT_precise_true sp' gR gR₂ (by omega) lR uR⟩
end

end Elixir.STTDescrProofsTest.Nest
