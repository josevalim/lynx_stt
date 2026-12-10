module

public import Erlang.program
public import RecGroupDelExPRD
public import RecGroupGPrecPD
public import RecGroupInsPrecise

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Deleting at the split of a gradual key type on a part of a map type of a group, at one call depth
(`g_part_precPR`): the run exists, its old values and flag are those `OldDelUO` gives, and its maps, when the part has
maps, exactly those `DRS` gives. -/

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

/-- Deleting at the split of a gradual key type on a part of a map type: the run, its old values and flag, and its
maps. -/
theorem g_part_precPR {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
    (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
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
    {J : Nat} (hJ : J < M) (hB : PartBoundPR Z rk Os ng Ds Do A Df nf J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Bool) :
    ∃ r, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z (gsT rk Os ng Ds Do) (cOp (.map []) Bool.true md)
        (.atom "true") (boolAtom st) = .ok r ∧
      OldDelUO Nd Ty (F J) Z rk Os ng Ds Do md st r ∧
      ∀ T Y er f, r = .tuple #[T, Y, er, f] → (∃ u, MOfUK Nd Ty Z u) →
        MapsYL (F J) Ty (TDen Nd Ty) Y (DRS (TDen Nd Ty) (MOfUK Nd Ty Z) rs nf Df A' md) := by
  have opsJ : ∀ S i, i < J → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S :=
    fun S i hi => ops S i (by omega)
  obtain ⟨r, hr⟩ := g_type_gs_exPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hZ shZ gs hmd hJ (fun b R hb hR => (hB b R hb).2.1 hR) hm st
  refine ⟨r, hr, g_type_old_delUO pl sp sp' up tr mapC mono inF sub opsJ lift obT fT fN hZ shZ gs hmd st
      (fun b R hb hR => (hB b R hb).2.2 hR) hm hr, fun T Y er f e ex => ?_⟩
  subst e
  exact g_type_drsPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hZ shZ hsf hp hmd hJ (fun b R hb hR => (hB b R hb).1 hR) HR hm (boolAtom st) hr ex

end

end Elixir.STTDescrProofsTest.Nest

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

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_delete_precise` for every recursive group (`g_delete_precisePR`): deleting a gradual key type of the laws from
a less precise map type that keeps the dynamic part runs, and its old values and maps are less precise. -/

/-- The `DRS` parameters of a static split of the shapes. -/
theorem drs_paramsPR {A Df : List String} {nf : Term} (hsf : SFormUK A nf Df) :
    ∃ rs A' : List String, (nf = .atom "nil" ∧ rs = A ∧ A' = []) ∨ (∃ N, nf = .map N ∧ rs = [] ∧ A' = A) := by
  rcases hsf with ⟨rfl, -⟩ | ⟨N, rfl, -⟩
  · exact ⟨A, [], Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨[], A, Or.inr ⟨N, rfl, rfl, rfl⟩⟩

/-- `map_delete_precise` for every recursive group, for one mode. -/
theorem g_delete_precise_mdPR {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key map2 : Term} (cm : Canonical map) (ck : Canonical key) (cm₂ : Canonical map2)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (hG₂ : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map2 (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (pr : ∃ B, ∀ m, B ≤ m → «precise?/2» (D m) map map2 = .ok (.atom "true"))
    (kd : ∀ X, map = .map X → mapLookup X (.atom "dynamic") ≠ none →
      ∃ X₂, map2 = .map X₂ ∧ mapLookup X₂ (.atom "dynamic") ≠ none)
    {md : String} (hmd : Mode md) :
    ∃ B, ∀ m, B ≤ m → ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key (.atom "delete") (.atom md) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update/5» (D m) map2 key (.atom "delete") (.atom md)
          (.atom "true") = .ok (.tuple #[T₂, R₂, er₂]) ∧
        «precise?/2» (D m) T T₂ = .ok (.atom "true") ∧ «precise?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨Bk, s, rs', neg', ds', runK, hs, ok', nr', na'⟩ := gkey_gformUK cn rn d ck hGk
  obtain ⟨rk₂, rfl⟩ := atoms_of ok'.hrs
  obtain ⟨Ds₂, rfl, -⟩ := ds_of ok'.hds
  obtain ⟨A, Df, nf, hsf, -, HR⟩ := forms_ofUK hs md hmd
  obtain ⟨rk, Os, ng, Ds, Do, rfl, gs, -⟩ := gform_strs hs
  obtain ⟨rs, A', hp⟩ := drs_paramsPR hsf
  have HR' : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf (gsT rk Os ng Ds Do)
        (cOp (.map []) Bool.true md) (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) nf (Df.map Term.atom)) (cOp (.map []) Bool.true md) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂ := fun m bdd dnf st₁ st₂ r₁ r₂ h₁ h₂ => HR m bdd dnf _ st₁ st₂ h₁ h₂
  obtain ⟨sLo, sUp⟩ := prec_suballPA cn rn cm cm₂ hG hG₂ pr
  obtain ⟨BG, hG'⟩ := hG
  obtain ⟨BG₂, hG₂'⟩ := hG₂
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, -⟩ := recursive_group_pkgL cn rn [map, map2]
  -- A run on the top type is `:badmap`.
  have noTerm : ∀ m, Bk ≤ m → ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) (.atom "term") key (.atom "delete") (.atom md) (.atom "true") ≠
        .ok (.tuple #[T, R, er]) := fun m hm T R er run => by
    rw [upd5_del _ (runK m hm).1 hmd] at run
    simp [Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
  rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hsS, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, hI⟩
  · rcases sm with rfl | ⟨X, rfl, sX⟩
    · exact ⟨Bk, fun m hm T R er run => absurd run (noTerm m hm)⟩
    rcases gradual_casesGP cn mt₀ cm₂ (hx₀ _ (by simp)) hG₂' with ⟨hsS₂, sm₂⟩ |
      ⟨X₂, Dy₂, rfl, hD₂, cS₂, cDy₂, hS₂, hDy₂, hI₂⟩
    · rcases sm₂ with rfl | ⟨X₂, rfl, sX₂⟩
      · -- A less precise top type: the map type holds maps only, a contradiction.
        obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_put_setupUO cn rn [.map X]
        obtain ⟨tX, -⟩ := arrows_static_tda cn mt (d + 1) hsS cm (hx _ (by simp))
        obtain ⟨K₀, pl⟩ := pkL (d + 1)
        obtain ⟨J, hB⟩ := part_boundPR (.map X) rk Os ng Ds Do A Df nf
        obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, cg, ops, lift, obT⟩ :=
          lev (d + 1 + 1) (J + 1)
        refine ⟨Bk + K₀ + K₀ + 3 + Kp + Kl + K + Kb + 11, fun m hm T R er run => ?_⟩
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [upd5_del _ (runK _ (by omega)).1 hmd] at run
        obtain ⟨mo, -⟩ := g_del_sviewPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN cg
          (fun h u => unf h u) tX sX gs hsf hp hmd HR' (J := J) (by omega) hB (m := m') (by omega) run
        have sT : GSub Nd L N (d + 1 + 1) (.atom "term") (.map X) := by
          have h := sLo
          rw [show lower (.map X) = .map X from lower_static sX] at h
          exact h _ _ _ _ _ pl.pk (tda_term _) tX
        exact (map_only_termPA pl tX sT (m := m' + 1) (by omega) mo).elim
      · -- Static map types.
        obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_put_setupUO cn rn [.map X, .map X₂]
        obtain ⟨tX, -⟩ := arrows_static_tda cn mt (d + 1) hsS cm (hx _ (by simp))
        obtain ⟨tX₂, -⟩ := arrows_static_tda cn mt (d + 1) hsS₂ cm₂ (hx _ (by simp))
        obtain ⟨K₀, pl⟩ := pkL (d + 1)
        obtain ⟨J₁, hB₁⟩ := part_boundPR (.map X) rk Os ng Ds Do A Df nf
        obtain ⟨J₂, hB₂⟩ := part_boundPR (.map X₂) rk Os ng Ds Do A Df nf
        obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, cg, ops, lift, obT⟩ :=
          lev (d + 1 + 1) (J₁ + J₂ + 1)
        have s21 : GSub Nd L N (d + 1 + 1) (.map X₂) (.map X) := by
          have h := sLo
          rw [lower_static sX, lower_static sX₂] at h
          exact h _ _ _ _ _ pl.pk tX₂ tX
        have s12 : GSub Nd L N (d + 1 + 1) (.map X) (.map X₂) := by
          have h := sUp
          rw [upper_static sX, upper_static sX₂] at h
          exact h _ _ _ _ _ pl.pk tX tX₂
        refine ⟨Bk + K₀ + K₀ + 3 + Kp + Kl + K + Kb + 11, fun m hm T R er run => ?_⟩
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hk := runK _ (show Bk ≤ m' + 1 by omega)
        rw [upd5_del _ hk.1 hmd] at run
        obtain ⟨T₂, R₂, er₂, run₂, pT, pR⟩ := g_del_prec_ssPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN cg
          (fun h u => unf h u) tX sX tX₂ sX₂ s21 s12 gs hsf hp hmd HR' (J := J₁ + J₂) (by omega)
          (part_bound_monoPR (by omega) hB₁) (part_bound_monoPR (by omega) hB₂) (m := m') (by omega) run
        exact ⟨T₂, R₂, er₂, by rw [upd5_del _ hk.1 hmd]; exact run₂, pT, pR⟩
    · -- A static map type and a less precise gradual one.
      obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_put_setupUO cn rn [.map X, .map (rmDyn X₂), Dy₂]
      obtain ⟨tX, -⟩ := arrows_static_tda cn mt (d + 1) hsS cm (hx _ (by simp))
      obtain ⟨tS₂, -⟩ := arrows_static_tda cn mt (d + 1) hS₂ cS₂ (hx _ (by simp))
      obtain ⟨tD₂, shD₂⟩ := arrows_static_tda cn mt (d + 1) hDy₂ cDy₂ (hx _ (by simp))
      obtain ⟨K₀, pl⟩ := pkL (d + 1)
      obtain ⟨J₁, hB₁⟩ := part_boundPR (.map X) rk Os ng Ds Do A Df nf
      obtain ⟨J₂, hB₂⟩ := part_boundPR (.map (rmDyn X₂)) rk Os ng Ds Do A Df nf
      obtain ⟨J₃, hB₃⟩ := part_boundPR Dy₂ rk Os ng Ds Do A Df nf
      obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, cg, ops, lift, obT⟩ :=
        lev (d + 1 + 1) (J₁ + J₂ + J₃ + 1)
      have s21 : GSub Nd L N (d + 1 + 1) (.map (rmDyn X₂)) (.map X) := by
        have h := sLo
        rw [lower_static sX] at h
        exact h _ _ _ _ _ pl.pk tS₂ tX
      have s12 : GSub Nd L N (d + 1 + 1) (.map X) Dy₂ := by
        have h := sUp
        rw [upper_static sX, upper_dyn hD₂] at h
        exact h _ _ _ _ _ pl.pk tX tD₂
      refine ⟨Bk + K₀ + K₀ + 3 + Kp + Kl + K + Kb + 11, fun m hm T R er run => ?_⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hk := runK _ (show Bk ≤ m' + 1 by omega)
      rw [upd5_del _ hk.1 hmd] at run
      obtain ⟨T₂, R₂, er₂, run₂, pT, pR⟩ := g_del_prec_sgPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN cg
        (fun h u => unf h u) tX sX hD₂ tS₂ tD₂ shD₂ s21 s12 gs hsf hp hmd HR' (J := J₁ + J₂ + J₃) (by omega)
        (part_bound_monoPR (by omega) hB₁) (part_bound_monoPR (by omega) hB₂) (part_bound_monoPR (by omega) hB₃)
        (m := m') (by omega) run
      exact ⟨T₂, R₂, er₂, by rw [upd5_del _ hk.1 hmd]; exact run₂, pT, pR⟩
  · -- Gradual map types.
    obtain ⟨X₂, rfl, hD₂'⟩ := kd X rfl (by rw [hD]; simp)
    rcases gradual_casesGP cn mt₀ cm₂ (hx₀ _ (by simp)) hG₂' with ⟨-, sm₂⟩ |
      ⟨X₂', Dy₂, e₂, hD₂, cS₂, cDy₂, hS₂, hDy₂, -⟩
    · exfalso
      rcases sm₂ with e | ⟨B, e, sB⟩
      · cases e
      · cases e; exact hD₂' sB
    cases e₂
    obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ :=
      group_put_setupUO cn rn [.map (rmDyn X), Dy, .map (rmDyn X₂), Dy₂]
    obtain ⟨tS, -⟩ := arrows_static_tda cn mt (d + 1) hS cS (hx _ (by simp))
    obtain ⟨tD, shD⟩ := arrows_static_tda cn mt (d + 1) hDy cDy (hx _ (by simp))
    obtain ⟨tS₂, -⟩ := arrows_static_tda cn mt (d + 1) hS₂ cS₂ (hx _ (by simp))
    obtain ⟨tD₂, shD₂⟩ := arrows_static_tda cn mt (d + 1) hDy₂ cDy₂ (hx _ (by simp))
    obtain ⟨K₀, pl⟩ := pkL (d + 1)
    obtain ⟨J₁, hB₁⟩ := part_boundPR (.map (rmDyn X)) rk Os ng Ds Do A Df nf
    obtain ⟨J₂, hB₂⟩ := part_boundPR Dy rk Os ng Ds Do A Df nf
    obtain ⟨J₃, hB₃⟩ := part_boundPR (.map (rmDyn X₂)) rk Os ng Ds Do A Df nf
    obtain ⟨J₄, hB₄⟩ := part_boundPR Dy₂ rk Os ng Ds Do A Df nf
    obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, cg, ops, lift, obT⟩ :=
      lev (d + 1 + 1) (J₁ + J₂ + J₃ + J₄ + 1)
    have sSD : GSub Nd L N (d + 1 + 1) (.map (rmDyn X)) Dy :=
      suball_of_diffPA ⟨BG, hI⟩ _ _ _ _ _ pl.pk tS tD
    have s21 : GSub Nd L N (d + 1 + 1) (.map (rmDyn X₂)) (.map (rmDyn X)) := sLo _ _ _ _ _ pl.pk tS₂ tS
    have s12 : GSub Nd L N (d + 1 + 1) Dy Dy₂ := by
      have h := sUp
      rw [upper_dyn hD, upper_dyn hD₂] at h
      exact h _ _ _ _ _ pl.pk tD tD₂
    refine ⟨Bk + K₀ + K₀ + 3 + Kp + Kl + K + Kb + 11, fun m hm T R er run => ?_⟩
    have hk := runK _ (show Bk ≤ m by omega)
    rw [upd5_del _ hk.1 hmd] at run
    obtain ⟨T₂, R₂, er₂, run₂, pT, pR⟩ := g_del_prec_ggPR pl sp sp' up tr mapC mono inF sub ops lift obT fT fN cg
      (fun h u => unf h u) hD hD₂ tS tD shD tS₂ tD₂ shD₂ sSD s21 s12 gs hsf hp hmd HR' (J := J₁ + J₂ + J₃ + J₄)
      (by omega) (part_bound_monoPR (by omega) hB₁) (part_bound_monoPR (by omega) hB₂)
      (part_bound_monoPR (by omega) hB₃) (part_bound_monoPR (by omega) hB₄) (m := m) (by omega) run
    exact ⟨T₂, R₂, er₂, by rw [upd5_del _ hk.1 hmd]; exact run₂, pT, pR⟩

/-- `map_delete_precise` for every recursive group. -/
theorem g_delete_precisePR {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key map2 : Term} (cm : Canonical map) (ck : Canonical key) (cm₂ : Canonical map2)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (hG₂ : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map2 (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (pr : ∃ B, ∀ m, B ≤ m → «precise?/2» (D m) map map2 = .ok (.atom "true"))
    (kd : ∀ X, map = .map X → mapLookup X (.atom "dynamic") ≠ none →
      ∃ X₂, map2 = .map X₂ ∧ mapLookup X₂ (.atom "dynamic") ≠ none) :
    ∃ B, ∀ m, B ≤ m → ∀ md, Mode md → ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key (.atom "delete") (.atom md) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update/5» (D m) map2 key (.atom "delete") (.atom md)
          (.atom "true") = .ok (.tuple #[T₂, R₂, er₂]) ∧
        «precise?/2» (D m) T T₂ = .ok (.atom "true") ∧ «precise?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨B₁, h₁⟩ := g_delete_precise_mdPR cn rn d cm ck cm₂ hG hGk hG₂ pr kd (md := "force") (Or.inl rfl)
  obtain ⟨B₂, h₂⟩ := g_delete_precise_mdPR cn rn d cm ck cm₂ hG hGk hG₂ pr kd (md := "keep") (Or.inr (Or.inl rfl))
  obtain ⟨B₃, h₃⟩ := g_delete_precise_mdPR cn rn d cm ck cm₂ hG hGk hG₂ pr kd (md := "reject") (Or.inr (Or.inr rfl))
  refine ⟨B₁ + B₂ + B₃, fun m hm md hmd T R er run => ?_⟩
  rcases hmd with rfl | rfl | rfl
  · exact h₁ m (by omega) run
  · exact h₂ m (by omega) run
  · exact h₃ m (by omega) run

end Elixir.STTDescrProofsTest.Nest
