module

public import Erlang.program
public import RecGroupKrUPC

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The upper-key law of `:keep` and `:reject` of a static value on a gradual or static map type of a group at one call
depth (`g_kr_grad_coreUP`, `g_kr_static_coreUP`): the parts' updates (`g_part_krUP`) into the generic cores. -/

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

/-- `:keep` and `:reject` at the upper bound of a gradual key type, on a gradual map type of a group at one call
depth. -/
theorem g_kr_grad_coreUP {X : List (Term × Term)} {Dy : Term} (hD : mapLookup X (.atom "dynamic") = some Dy)
    (tS : TDA Nd L N (n + 1) (.map (rmDyn X))) (tD : TDA Nd L N (n + 1) Dy)
    (shD : Dy = .atom "term" ∨ ∃ B, Dy = .map B ∧ mapLookup B (.atom "dynamic") = none)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {rk₂ Ds₂ : List String} {neg₂ : Term} (ok₂ : SplitOk (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom))
    (nr₂ : ∀ N', neg₂ = .map N' → rk₂ = []) (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hkey : ∀ κ, GKey rk Os ng Ds Do κ ↔ SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    {A Df : List String} {nf : Term} (hsf : SFormUK A nf Df)
    (hKP : ∀ κ, SplitKey (A.map Term.atom) nf (Df.map Term.atom) κ →
      SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    {v : Term} (hv : TDA Nd L N n v) (vne : ∃ x, TDen Nd Ty v x)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) (keep : Bool)
    (HR : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf (gsT rk Os ng Ds Do)
        (keepOp v keep) (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) nf (Df.map Term.atom)) (keepOp v keep) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂)
    {J : Nat} (hJ : J < M) (hBS : PartBoundUO (.map (rmDyn X)) rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂ J)
    (hBD : PartBoundUO Dy rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂ J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) (gsT rk Os ng Ds Do)
      (keepOp v keep) (.atom "true") = .ok (.tuple #[T, R, er])) :
    ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
        (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) (keepOp v keep) (.atom "true") =
        .ok (.tuple #[T₂, R₂, er₂]) ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) T T₂ = .ok (.atom "true") ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have shS : Term.map (rmDyn X) = .atom "term" ∨ ∃ B, Term.map (rmDyn X) = .map B ∧
      mapLookup B (.atom "dynamic") = none := Or.inr ⟨_, rfl, rmDyn_staticGO X⟩
  obtain ⟨bS, mo⟩ := map_onlyGP pl tS (m := k + 2) (by omega)
  obtain ⟨bk, kD, hbk⟩ := descr_keyGP shD
  have good : bS = Bool.true ∧ bk = Bool.true := by
    by_cases bad : bS = Bool.false ∨ bk = Bool.false
    · rw [gupd_badUO hD mo kD bad] at run; cases run
    · cases bS <;> cases bk <;> simp_all
  obtain ⟨rfl, rfl⟩ := good
  have opsW : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) (Kl + Kb) S :=
    fun S i hi => (ops S i hi).restrict id id id (by omega)
  have obW : OptBase Ty GW (gdw Ty Nd nodeExp) (Kl + Kb) := obT.mono (by omega)
  have part := fun {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
      (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
      (hB : PartBoundUO Z rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂ J) (st : Bool) {r₁ : Term}
      (h₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) Z (gsT rk Os ng Ds Do)
        (keepOp v keep) (.atom "true") (boolAtom st) = .ok r₁) =>
    g_part_krUP pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hZ shZ gs ok₂ nr₂ na₂ hsf hKP hv vne sv keep HR
      hJ hB hm st h₁
  have exact₂ := fun {Z : Term} (hZ : TDA Nd L N (n + 1) Z)
      (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B ∧ mapLookup B (.atom "dynamic") = none)
      (hB : PartBoundUO Z rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂ J) (st : Bool) =>
    g_type_kr_exactUP pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hZ shZ ok₂ nr₂ na₂ hv vne sv keep hJ
      (fun b R hb hR => (hB b R hb).2.1 hR) hm st
  refine g_upd_grad_coreUP pl.pk sp mono inF sub ops lift fT fN cg unf hD gs ok₂ nr₂ na₂ hkey (md := modeS keep) hJ
    (k := k) (by omega) mo kD (fun r₁ h => ?_) (fun r₁ h => ?_) ?_ (hbk.mp rfl) ?_ run
  · obtain ⟨o, -, r₂, rr, o₂, -⟩ := part tS shS hBS Bool.true h
    exact ⟨o, r₂, rr, o₂⟩
  · obtain ⟨o, -, r₂, rr, o₂, -⟩ := part tD shD hBD Bool.false h
    exact ⟨o, r₂, rr, o₂⟩
  · intro s r T Y er f h e hs
    rcases hs with rfl | rfl
    · obtain ⟨-, ys, -⟩ := part tD shD hBD Bool.false h
      obtain ⟨Yl, S', rfl, mY, -⟩ := mapsDL_of_ylsUK (ys T Y er f e)
      exact ⟨Yl, rfl, mapsDL_static mY⟩
    · obtain ⟨r', rr, hr⟩ := exact₂ tD shD hBD Bool.false
      obtain rfl : r' = r := Except.ok.inj (rr.symm.trans h)
      rcases hr with ⟨rfl | rfl, -⟩ | ⟨T', Y', er', f', e', -, hY⟩
      · cases e
      · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e
        obtain ⟨-, rfl, -⟩ := e
        exact ⟨[], rfl, rfl⟩
      · rw [e] at e'
        simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e'
        obtain ⟨-, rfl, -⟩ := e'
        obtain ⟨Yl, rfl, mY⟩ := mapsDL_of_ylUO hY
        exact ⟨Yl, rfl, mapsDL_static mY⟩
  · intro rS₁ rS₂ rd₁ rd₂ sd sd₂ R Yd Yd₂ _ hS₁ hS₂ hd₁ hd₂ y₁ y₂ y₃ y₄ hR
    obtain ⟨oS, yS, rS₂', rrS, oS₂, yS₂⟩ := part tS shS hBS Bool.true hS₁
    obtain rfl : rS₂' = rS₂ := Except.ok.inj (rrS.symm.trans hS₂)
    obtain ⟨oD, yD, rd₂', rrD, oD₂, yD₂⟩ := part tD shD hBD Bool.false hd₁
    obtain rfl : rd₂' = rd₂ := Except.ok.inj (rrD.symm.trans hd₂)
    obtain ⟨Yl, S₁, rfl, mS, iS⟩ := kr_view₁UP oS yS y₁
    obtain ⟨Yl₂, S₁₂, rfl, mS₂, iS₂⟩ := kr_view₂UP oS₂ yS₂ y₂
    obtain ⟨Ydl, S₂, eD, mD, iD⟩ := kr_view₁UP oD yD (Or.inr y₃)
    obtain ⟨Ydl₂, S₂₂, eD₂, mD₂, iD₂⟩ := kr_view₂UP oD₂ yD₂ (Or.inr y₄)
    simp only [Term.map.injEq] at eD eD₂
    subst eD eD₂
    obtain ⟨R', rR', gR, loR, upR⟩ := g_map_unionUO sp sp' up tr mapC mono sub fT fN opsW obW hJ mS mD
      (m := k + 2) (by omega)
    rw [hR] at rR'; cases rR'
    obtain ⟨R₂, rR₂, gR₂, loR₂, upR₂⟩ := g_map_unionUO sp sp' up tr mapC mono sub fT fN opsW obW hJ mS₂ mD₂
      (m := k + 2) (by omega)
    have s₁ : ∀ w, S₁ w → S₁₂ w := fun w h => let ⟨ex, d⟩ := iS w h; iS₂ ex w d
    have s₂ : ∀ w, S₂ w → S₂₂ w := fun w h => let ⟨ex, d⟩ := iD w h; iD₂ ex w d
    have lR : TSub Nd Tp (lower R) (lower R₂) := fun w hw => (loR₂ w).mpr (msem_monoUO s₁ ((loR w).mp hw))
    have uR : TSub Nd Tp (upper R) (upper R₂) := fun w hw =>
      (upR₂ w).mpr (msem_monoUO (fun u h => h.imp (s₁ u) (s₂ u)) ((upR w).mp hw))
    exact ⟨R₂, rR₂, by rw [gg_subT sp' gR gR₂ (m := k + 2) (by omega), bp_true.mpr ⟨lR, uR⟩]; rfl⟩

omit cg unf in
/-- `:keep` and `:reject` at the upper bound of a gradual key type, on a static map type of a group at one call
depth. -/
theorem g_kr_static_coreUP {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sX : mapLookup X (.atom "dynamic") = none)
    {rk Os : List String} {ng : Term} {Ds Do : List String} (gs : GSplit rk Os ng Ds Do)
    {rk₂ Ds₂ : List String} {neg₂ : Term} (ok₂ : SplitOk (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom))
    (nr₂ : ∀ N', neg₂ = .map N' → rk₂ = []) (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hkey : ∀ κ, GKey rk Os ng Ds Do κ ↔ SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    {A Df : List String} {nf : Term} (hsf : SFormUK A nf Df)
    (hKP : ∀ κ, SplitKey (A.map Term.atom) nf (Df.map Term.atom) κ →
      SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom) κ)
    {v : Term} (hv : TDA Nd L N n v) (vne : ∃ x, TDen Nd Ty v x)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) (keep : Bool)
    (HR : ∀ (m : Nat) (bdd dnf st₁ st₂ : Term) {r₁ r₂ : Term},
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf (gsT rk Os ng Ds Do)
        (keepOp v keep) (.atom "true") st₁ = .ok r₁ →
      Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (m + 2)) bdd dnf
        (splitT (A.map Term.atom) nf (Df.map Term.atom)) (keepOp v keep) (.atom "true") st₂ = .ok r₂ →
        RelB r₁ r₂)
    {J : Nat} (hJ : J < M) (hB : PartBoundUO (.map X) rk Os ng Ds Do A Df nf rk₂ Ds₂ neg₂ J)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) {T R er : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) (gsT rk Os ng Ds Do)
      (keepOp v keep) (.atom "true") = .ok (.tuple #[T, R, er])) :
    ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
        (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) (keepOp v keep) (.atom "true") =
        .ok (.tuple #[T₂, R₂, er₂]) ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) T T₂ = .ok (.atom "true") ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have shX : Term.map X = .atom "term" ∨ ∃ B, Term.map X = .map B ∧ mapLookup B (.atom "dynamic") = none :=
    Or.inr ⟨X, rfl, sX⟩
  obtain ⟨bS, mo⟩ := map_onlyGP pl hX (m := k + 2) (by omega)
  obtain ⟨bk, kD, -⟩ := descr_keyGP shX
  have good : bS = Bool.true ∧ bk = Bool.true := by
    by_cases bad : bS = Bool.false ∨ bk = Bool.false
    · rw [supd_badUO sX mo kD bad] at run; cases run
    · cases bS <;> cases bk <;> simp_all
  obtain ⟨rfl, rfl⟩ := good
  have part := fun {r₁ : Term}
      (h₁ : Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 2)) (.map X) (gsT rk Os ng Ds Do)
        (keepOp v keep) (.atom "true") (boolAtom Bool.true) = .ok r₁) =>
    g_part_krUP pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hX shX gs ok₂ nr₂ na₂ hsf hKP hv vne sv keep HR
      hJ hB hm Bool.true h₁
  refine g_upd_static_coreUP sp sub fT fN sX gs ok₂ nr₂ na₂ hkey (md := modeS keep) (J := J) (k := k) (by omega) mo kD
    (fun r₁ h => ?_) ?_ run
  · obtain ⟨o, -, r₂, rr, o₂, -⟩ := part h
    exact ⟨o, r₂, rr, o₂⟩
  · intro T Y er f T₂ Y₂ er₂ f₂ h h₂
    obtain ⟨o, ys, r₂, rr, o₂, ys₂⟩ := part h
    obtain rfl : r₂ = _ := Except.ok.inj (rr.symm.trans h₂)
    obtain ⟨Yl, S, rfl, mS, iS⟩ := kr_view₁UP o ys (Or.inr ⟨_, _, _, rfl⟩)
    obtain ⟨Yl₂, S₂, rfl, mS₂, iS₂⟩ := kr_view₂UP o₂ ys₂ (Or.inr ⟨_, _, _, rfl⟩)
    have tU : Tp (.map Yl) := mapC ⟨Yl, rfl, descrC_mapsDLUK mS sub⟩
    have tU₂ : Tp (.map Yl₂) := mapC ⟨Yl₂, rfl, descrC_mapsDLUK mS₂ sub⟩
    rw [sub2_eq, g_sub3T sp' tU tU₂ (by omega), bp_true.mpr (show TSub Nd Tp (.map Yl) (.map Yl₂) from fun w hw => by
      refine (mapsDL_iffUO sp sp' up tr (fun h => sub h) mS₂ w).mpr ?_
      exact msem_monoUO (fun u h => let ⟨ex, d⟩ := iS u h; iS₂ ex u d)
        ((mapsDL_iffUO sp sp' up tr (fun h => sub h) mS w).mp hw))]
    rfl

end

end Elixir.STTDescrProofsTest.Nest
