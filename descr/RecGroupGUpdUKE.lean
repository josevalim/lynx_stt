module

public import Erlang.program
public import RecGroupGUpdUKD

@[expose] public section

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
