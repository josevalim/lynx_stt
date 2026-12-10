module

public import Erlang.program
public import RecGroupFoUPC

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_upper_key` for every recursive group (`g_update_upper_keyUP`): updating at the upper bound of a gradual
key type runs, and its old values and maps hold those of updating at the key type, for every mode (`:keep`/`:reject`
by `g_kr_mapUP`, `:force` by `g_force_mapUP`), static values and gradual ones (whose dynamic part updates the map type
made dynamic, `upd5_gval`). -/

/-- The upper-key law for a static value of the laws on a map type of the laws, for every mode. -/
theorem g_upd_mapUP {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (d : Nat)
    {X : List (Term × Term)} (hP : MPartsUP node d X)
    (hI : ∀ Dy, mapLookup X (.atom "dynamic") = some Dy → rmDyn X = [] ∨ ∃ B, ∀ m, B ≤ m →
      (Elixir.Module.Types.Descr.«bare_difference/2» (D m) (.map (rmDyn X)) Dy).bind
        (Elixir.Module.Types.Descr.«empty?/1» (D m)) = .ok (.atom "true"))
    {v : Term} (cv : Canonical v)
    (hv : «arrows_static?/2» v (.tuple #[.integer d, node]) = .ok (.atom "true"))
    {s : Term} {rk₂ Ds₂ : List String} {neg₂ : Term}
    (hs : GForm s (SplitKey (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)))
    (ok₂ : SplitOk (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) (nr₂ : ∀ N', neg₂ = .map N' → rk₂ = [])
    (na₂ : ∀ N', neg₂ = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    {neg : Term} {r : Nat} {P₁ : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (g : GDnf s neg r P₁) (na : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    {r₂ : Nat} {P₂ : ∀ {V : Type}, (Term → V → Prop) → (MW V → Prop) → Term → MW V → Prop}
    (g' : GDnf (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) neg₂ r₂ P₂)
    (hPm₁ : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
      P₁ den M₁ v w → P₁ den M₂ v w)
    (hPm₂ : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
      P₂ den M₁ v w → P₂ den M₂ v w)
    (hmono : ∀ {V : Type} (den : Term → V → Prop) M v w, P₁ den M v w → P₂ den M v w) :
    ∃ B, ∀ m, B ≤ m → ∀ md, Mode md → Elixir.Module.Types.Descr.«empty?/1» (D m) v = .ok (.atom "false") →
      ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (cOp v Bool.false md) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
          (splitT (rk₂.map Term.atom) neg₂ (Ds₂.map Term.atom)) (cOp v Bool.false md) (.atom "true") =
          .ok (.tuple #[T₂, R₂, er₂]) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) T T₂ = .ok (.atom "true") ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨B₁, h₁⟩ := g_kr_mapUP cn rn d hP cv hv hs ok₂ nr₂ na₂ Bool.true
  obtain ⟨B₂, h₂⟩ := g_kr_mapUP cn rn d hP cv hv hs ok₂ nr₂ na₂ Bool.false
  obtain ⟨B₃, h₃⟩ := g_force_mapUP cn rn d hP hI cv hv hs ok₂ nr₂ na₂ g na g' hPm₁ hPm₂ hmono
  refine ⟨B₁ + B₂ + B₃, fun m hm md hmd hne T R er run => ?_⟩
  rcases hmd with rfl | rfl | rfl
  · exact h₃ m (by omega) run
  · have := h₁ m (by omega) hne (T := T) (R := R) (er := er) (by rw [keepOp_cOp]; exact run)
    rw [keepOp_cOp] at this; exact this
  · have := h₂ m (by omega) hne (T := T) (R := R) (er := er) (by rw [keepOp_cOp]; exact run)
    rw [keepOp_cOp] at this; exact this

/-- `map_update_upper_key` for every recursive group. -/
theorem g_update_upper_keyUP {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key value : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (hGv : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) value (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∀ md, Mode md → Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") →
      ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key value (.atom md) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update/5» (D m) map (upper key) value (.atom md)
          (.atom "true") = .ok (.tuple #[T₂, R₂, er₂]) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) T T₂ = .ok (.atom "true") ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) R R₂ = .ok (.atom "true") := by
  obtain ⟨Bk, s, rs', neg', ds', runK, hs, ok', nr', na'⟩ := gkey_gformUK cn rn d ck hGk
  obtain ⟨Bk', s', neg, Ss, r, rs'', neg'', ds'', runK', g, na, g', na'', hPm, hPm', hmono⟩ := gkey_pairGK cn rn d ck hGk
  have e₁ : s' = s := Except.ok.inj ((runK' (Bk + Bk') (by omega)).1.symm.trans (runK (Bk + Bk') (by omega)).1)
  have e₂ : splitT rs'' neg'' ds'' = splitT rs' neg' ds' :=
    Except.ok.inj ((runK' (Bk + Bk') (by omega)).2.symm.trans (runK (Bk + Bk') (by omega)).2)
  subst s'
  simp only [splitT, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e₂
  obtain ⟨e₃, -, e₅, e₄⟩ := e₂
  have e₆ := list_inj e₃
  have e₇ := list_inj e₄
  subst neg'' rs'' ds''
  obtain ⟨rk₂, rfl⟩ := atoms_of ok'.hrs
  obtain ⟨Ds₂, rfl, -⟩ := ds_of ok'.hds
  have nr₂ : ∀ N', neg' = .map N' → rk₂ = [] := fun N' e => by have := nr' N' e; cases rk₂ <;> simp_all
  have hmode : ∀ md, Mode md → Term.atom md = .atom "force" ∨ Term.atom md = .atom "keep" ∨
      Term.atom md = .atom "reject" := fun md h => by rcases h with rfl | rfl | rfl <;> simp
  obtain ⟨BG, hG'⟩ := hG
  obtain ⟨BV, hGv'⟩ := hGv
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, -⟩ := recursive_group_pkgL cn rn [map, value, key]
  -- The core on a map type of the laws.
  have core := fun {X : List (Term × Term)} (hP : MPartsUP node d X) hI {v : Term} (cv : Canonical v)
      (hv : «arrows_static?/2» v (.tuple #[.integer d, node]) = .ok (.atom "true")) =>
    g_upd_mapUP cn rn d (X := X) hP hI cv hv hs ok' nr₂ na' g na g' hPm hPm' hmono
  -- Updating `term()` with a static value gives no tuple.
  have noTerm : ∀ {k v : Term} {s' : Term} {m : Nat} {md : String}, Mode md →
      Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) k = .ok s' →
      (v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) → ∀ {T R er : Term},
      Elixir.Module.Types.Descr.«map_update/5» (D m) (.atom "term") k v (.atom md) (.atom "true") ≠
        .ok (.tuple #[T, R, er]) := by
    intro k v s' m md hmd hk sv T R er run
    rw [upd5_val _ hk (hmode md hmd) sv] at run
    simp [Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
  -- The parts of a map type of the laws.
  have parts : ∀ {X : List (Term × Term)}, map = .map X → MPartsUP node d X ∧
      (∀ Dy, mapLookup X (.atom "dynamic") = some Dy → rmDyn X = [] ∨ ∃ B, ∀ m, B ≤ m →
        (Elixir.Module.Types.Descr.«bare_difference/2» (D m) (.map (rmDyn X)) Dy).bind
          (Elixir.Module.Types.Descr.«empty?/1» (D m)) = .ok (.atom "true")) := by
    intro X e
    subst e
    rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X', Dy, e, hD, cS, cDy, hS, hDy, hI⟩
    · rcases sm with e | ⟨X', e, sX⟩
      · cases e
      · cases e
        exact ⟨Or.inl ⟨sX, cm, hs⟩, fun Dy h => by rw [sX] at h; cases h⟩
    · cases e
      exact ⟨Or.inr ⟨Dy, hD, cS, Or.inr hS, cDy, hDy⟩, fun Dy' h => by
        rw [hD] at h; cases h; exact Or.inr ⟨BG, hI⟩⟩
  rcases gradual_casesGP cn mt₀ cv (hx₀ _ (by simp)) hGv' with ⟨hvs, sv⟩ | ⟨Zv, Dv, rfl, hZ, -, cDv, -, hDv, -⟩
  · -- A static value.
    rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨-, sm⟩ | ⟨X, Dy, rfl, -⟩
    · rcases sm with rfl | ⟨X, rfl, -⟩
      · exact ⟨Bk, fun m hm md hmd _ T R er run => absurd run (noTerm hmd (runK m hm).1 sv)⟩
      obtain ⟨hP, hI⟩ := parts rfl
      obtain ⟨B, h⟩ := core hP hI cv hvs
      refine ⟨Bk + B, fun m hm md hmd hne T R er run => ?_⟩
      rw [upd5_val _ (runK m (by omega)).1 (hmode md hmd) sv] at run
      rw [upd5_val _ (runK m (by omega)).2 (hmode md hmd) sv]
      exact h m (by omega) md hmd hne run
    · obtain ⟨hP, hI⟩ := parts rfl
      obtain ⟨B, h⟩ := core hP hI cv hvs
      refine ⟨Bk + B, fun m hm md hmd hne T R er run => ?_⟩
      rw [upd5_val _ (runK m (by omega)).1 (hmode md hmd) sv] at run
      rw [upd5_val _ (runK m (by omega)).2 (hmode md hmd) sv]
      exact h m (by omega) md hmd hne run
  · -- A gradual value: its dynamic part updates the map type made dynamic.
    have sDv := (arrows_static_tda cn mt₀ d hDv cDv (hashD_of_lookup (hx₀ _ (by simp)) hZ)).2
    have gmap : ∀ {X : List (Term × Term)}, map = .map X →
        ∃ B, ∀ m, B ≤ m → ∀ md, Mode md → Elixir.Module.Types.Descr.«empty?/1» (D m) (.map Zv) =
          .ok (.atom "false") → ∀ {T R er : Term},
          Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) key (.map Zv) (.atom md) (.atom "true") =
            .ok (.tuple #[T, R, er]) →
          ∃ T₂ R₂ er₂, Elixir.Module.Types.Descr.«map_update/5» (D m) (.map X) (upper key) (.map Zv) (.atom md)
              (.atom "true") = .ok (.tuple #[T₂, R₂, er₂]) ∧
            Elixir.Module.Types.Descr.«subtype?/2» (D m) T T₂ = .ok (.atom "true") ∧
            Elixir.Module.Types.Descr.«subtype?/2» (D m) R R₂ = .ok (.atom "true") := by
      intro X eX
      obtain ⟨hP, -⟩ := parts eX
      -- The map type made dynamic, and its static part.
      obtain ⟨cU, hU, cR, hR⟩ : Canonical (upper (.map X)) ∧
          «arrows_static?/2» (upper (.map X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") ∧
          Canonical (.map (rmDyn X)) ∧ (rmDyn X = [] ∨
            «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
              .ok (.atom "true")) := by
        rcases hP with ⟨sX, cX, hXs⟩ | ⟨Dy, hD, cS, hS, cDy, hDy⟩
        · rw [upper_static sX, rmDyn_static sX]; exact ⟨cX, hXs, cX, Or.inr hXs⟩
        · rw [upper_dyn hD]; exact ⟨cDy, hDy, cS, hS⟩
      have hD' : mapLookup (dynG X) (.atom "dynamic") = some (upper (.map X)) := by simp [dynG, mapLookup, upper]
      have e0 : rmDyn (dynG X) = [] := by simp [dynG, rmDyn]
      have hP' : MPartsUP node d (dynG X) :=
        Or.inr ⟨_, hD', by rw [e0]; exact canon_nilGP, Or.inl e0, cU, hU⟩
      obtain ⟨B, h⟩ := core hP' (fun _ _ => Or.inl e0) cDv hDv
      obtain ⟨Nd₁, L₁, N₁, mt₁, hx₁, pkL₁⟩ := recursive_group_pkgL cn rn [.map (rmDyn X)]
      obtain ⟨KJ, plJ⟩ := pkL₁ (d + 1)
      have tS : TDA Nd₁ L₁ N₁ (d + 1 + 1) (.map (rmDyn X)) := by
        rcases hR with e | hR
        · rw [e]; exact tda_map descrC_nil hashD_none
        · exact (arrows_static_tda cn mt₁ (d + 1) hR cR (hx₁ _ (by simp))).1
      refine ⟨Bk + B + KJ, fun m hm md hmd hne T R er run => ?_⟩
      obtain ⟨b, mo⟩ := map_onlyGP plJ tS (m := m) (by omega)
      cases b
      · rw [upd5_gval_bad X (runK m (by omega)).1 (hmode md hmd) hZ mo] at run; cases run
      rw [upd5_gval X (runK m (by omega)).1 (hmode md hmd) hZ mo] at run
      rw [upd5_gval X (runK m (by omega)).2 (hmode md hmd) hZ mo]
      rw [empty_gval hZ sDv m] at hne
      exact h m (by omega) md hmd hne run
    rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨-, sm⟩ | ⟨X, Dy, rfl, -⟩
    · rcases sm with rfl | ⟨X, rfl, -⟩
      · refine ⟨Bk, fun m hm md hmd _ T R er run => ?_⟩
        exfalso
        have rk' : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok s := (runK m hm).1
        unfold Elixir.Module.Types.Descr.«map_update/5» at run
        rw [Elixir.Module.Types.Descr.«map_gradual/1».eq_def] at run
        rcases hmd with rfl | rfl | rfl <;>
          simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», Lynx.Term.getMapKeys_single,
            hZ, Elixir.Module.Types.Descr.«map_update_unchecked/4», rk'] at run
      · exact gmap rfl
    · exact gmap rfl

end Elixir.STTDescrProofsTest.Nest
