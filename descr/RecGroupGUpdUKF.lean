module

public import Erlang.program
public import RecGroupGUpdUKE

@[expose] public section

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
