module

public import Erlang.program
public import RecGroupGOldUOF

@[expose] public section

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
      ∃ A S, Y = .map A ∧ MapsDL E Ty (TDen Nd Ty) A S ∧ Rl S) :
    ∃ (sv sd : Term) (se : List Term) (A : List (Term × Term)) (S : MW GW → Prop),
      ((r = .atom "badmap" ∧ sv = .map [] ∧ sd = .map [] ∧ se = []) ∨ ∃ fs, r = .tuple #[sv, sd, Term.list se, fs]) ∧
      E sv ∧ sd = .map A ∧ MapsDL E Ty (TDen Nd Ty) A S ∧ Rl S ∧
      ∀ x, TDen Nd Ty sv x ↔ ∃ w, MOfUK Nd Ty Z w ∧ ∃ κ, GKey rk Os ng Ds Do κ ∧ w κ = some x := by
  rcases o with ⟨rfl | rfl, nm⟩ | ⟨T, Y, el, f, rfl, ex, hT, sT, -⟩
  · exact ⟨.map [], .map [], [], [], fun _ => False, Or.inl ⟨rfl, rfl, rfl, rfl⟩, eN, rfl, mapsDL_nil fun _ h => h,
      rF nm, fun x => ⟨fun h => absurd h (gdw_none sp.gc x), fun ⟨w, hw, _⟩ => absurd hw (nm w)⟩⟩
  · exact ⟨.map [], .map [], [], [], fun _ => False, Or.inr ⟨.atom "false", by simp [Term.list]⟩, eN, rfl,
      mapsDL_nil fun _ h => h, rF nm, fun x => ⟨fun h => absurd h (gdw_none sp.gc x), fun ⟨w, hw, _⟩ => absurd hw (nm w)⟩⟩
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
    obtain ⟨Yl, S', rfl, mY, -⟩ := mapsDL_of_ylsUK (y _ _ _ _ rfl)
    exact ⟨Yl, rfl, mapsDL_static mY⟩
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
      obtain ⟨Yl, S', e', mY, sY⟩ := mapsDL_of_ylsUK (ys T Y er f e)
      exact ⟨Yl, S', e', mY, fun w h => ⟨ex, sY w h⟩⟩)
  -- The static part at the upper bound's split.
  obtain ⟨sv₂, sd₂, se₂, Sa₂, S₁₂, sS₂, hsv₂, rfl, mS₂, iS₂, vS₂⟩ := spart_viewUO sp (fN J) os₂
    (Rl := fun S => (∃ u, MOfUK Nd Ty (.map (rmDyn X)) u) → ∀ w, DelSemUK (TDen Nd Ty) (MOfUK Nd Ty (.map (rmDyn X)))
      (SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) md w → S w) (fun nm ex => absurd ex fun ⟨u, hu⟩ => nm u hu)
    (fun T Y er f e ex => by
      obtain ⟨Yl, e', mY⟩ := mapsDL_of_ylUO (ys₂ T Y er f e ex)
      exact ⟨Yl, _, e', mY, fun _ w h => h⟩)
  -- The dynamic part at the key's split.
  rcases old_viewUO sp (fN J) od with ⟨e, -⟩ | ⟨Td, Yd', el, fd, e, hTd, sTd, fF, -, fM⟩
  · cases e
  simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  obtain ⟨Ydl, S₂, eY, mD, iD⟩ := mapsDL_of_ylsUK (yd _ _ _ _ rfl)
  simp only [Term.map.injEq] at eY
  subst eY
  -- The run from the parts.
  obtain ⟨dT, T', shT, rT, gT, loT, upT⟩ := g_old_unionUO pl.pk sp mono fT fN inF sub cg ops lift unf hJ hsv hTd
    (m := k' + 1 + 1) (by omega)
  obtain ⟨R', rR, gR, loR, upR⟩ := g_map_unionUO sp sp' up tr mapC mono sub fT fN opsW obW hJ mS mD
    (m := k' + 1 + 1) (by omega)
  have run' := gupd_runUO hD kD' mo' hres sS hdy (mapsDL_static mD) shT rT rR
  rw [run] at run'
  have ft : fd = Bool.true := by cases fd <;> simp_all
  subst ft
  simp only [↓reduceIte, Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at run'
  obtain ⟨rfl, rfl, -⟩ := run'
  -- The flag of the dynamic part carries to the upper bound's split.
  obtain ⟨rk', Ds', -, gs₂, hk₂, -, erk, eDs⟩ := splitT_strs ok₂ (fun N' e => by rw [nr₂ N' e]; rfl) na₂
    (fun κ => Iff.rfl)
  obtain rfl : rk₂ = rk' := map_atom_injUO erk
  obtain rfl : Ds₂ = Ds' := map_atom_injUO eDs
  have fnd₂ := foundG_key gs gs₂ (fun κ h => (hk₂ κ).mpr ((hkey κ).mp h)) rfl nr₂ (fF rfl)
  have exD := fM rfl
  rcases old_viewUO sp (fN J) od₂ with ⟨rfl, nm⟩ | ⟨Td₂, Yd₂, el₂, fd₂, rfl, hTd₂, sTd₂, -, fF₂, -⟩
  · obtain ⟨u, hu⟩ := exD; exact absurd hu (nm u)
  obtain rfl := fF₂ exD fnd₂
  obtain ⟨Ydl₂, rfl, mD₂⟩ := mapsDL_of_ylUO (yd₂ _ _ _ _ rfl exD)
  obtain ⟨dT₂, T₂, shT₂, rT₂, gT₂, loT₂, upT₂⟩ := g_old_unionUO pl.pk sp mono fT fN inF sub cg ops lift unf hJ hsv₂
    hTd₂ (m := k' + 1 + 1) (by omega)
  obtain ⟨R₂, rR₂, gR₂, loR₂, upR₂⟩ := g_map_unionUO sp sp' up tr mapC mono sub fT fN opsW obW hJ mS₂ mD₂
    (m := k' + 1 + 1) (by omega)
  have run₂ := gupd_runUO hD kD' mo' rr₂s sS₂ rr₂d (mapsDL_static mD₂) shT₂ rT₂ rR₂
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
