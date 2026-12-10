module

public import Erlang.program
public import RecGroupGAtomPA

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_put_gradual_atom` for every recursive group (`g_put_gradual_atomPA`): putting at an atom of the upper bound
of a gradual key type into the upper bound of a map type is a subtype of the upper bound of the put at the key type. -/

/-- The upper bound of a gradual type of the laws. -/
theorem ub_gradPA {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) {a : Term}
    {n : Nat} (ca : Canonical a)
    (hB : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) a (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (dd : Dispatcher) : Elixir.Module.Types.Descr.«upper_bound/1» dd a = .ok (upper a) := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨Nd, L, N, mt, hx, -⟩ := recursive_group_pkgL cn rn [a]
  exact ub_upperGK cn mt ca (hx _ (by simp)) hB dd

/-- The upper bound of a gradual key type of the laws: a static type of the group whose atom sets hold atoms. -/
theorem upper_keyPA {node : Term} (cn : Canonical node) {Nd L : List Term} {N : Nat} (mt : node ∈ Nd) (d : Nat)
    {key : Term} (ck : Canonical key) (hx : HashD N (· ∈ L) key) {B : Nat}
    (hK : ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true")) :
    TDA Nd L N (d + 1) (upper key) ∧
      (upper key = .atom "term" ∨ ∃ Y, upper key = .map Y ∧ mapLookup Y (.atom "dynamic") = none) ∧
      ∀ Y, upper key = .map Y → ∀ tag S, mapLookup Y (.atom "atom") = some (.tuple #[.atom tag, .map S]) →
        (tag = "union" ∨ tag = "negation") → ASet S := by
  have hA := key_asetKG cn mt d (hK B (Nat.le_refl _)) ck hx
  rcases gradual_casesGP cn mt ck hx hK with ⟨hs, sk⟩ | ⟨X, Dy, rfl, hD, -, cDy, -, hDy, -⟩
  · obtain ⟨tk, -⟩ := arrows_static_tda cn mt d hs ck hx
    rw [upper_svPA sk]
    refine ⟨tk, sk, fun Y e => ?_⟩
    subst e
    exact hA Y (Or.inl rfl)
  · obtain ⟨tD, sD⟩ := arrows_static_tda cn mt d hDy cDy (hashD_of_lookup hx hD)
    rw [upper_dyn hD]
    refine ⟨tD, sD, fun Y e => ?_⟩
    subst e
    exact hA Y (Or.inr ⟨X, rfl, hD⟩)

/-- The split of a gradual key type of the laws, fixed from a bound on, as static splits whose puts its runs give,
one of which selects an atom its upper bound holds. -/
theorem gkey_atomPA {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (d : Nat)
    {key : Term} (ck : Canonical key)
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    {s : String} (hin : AtomInPA (upper key) s) :
    ∃ (Bk : Nat) (sk neg : Term) (Ss : List (List Term × Term × List Term)) (r : Nat),
      (∀ m, Bk ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok sk) ∧
      GDnf sk neg r (PutAny Ss) ∧ (∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧
      (∀ sp ∈ Ss, SplitOk sp.1 sp.2.1 sp.2.2 ∧ ∀ N, sp.2.1 = .map N → sp.1 = []) ∧
      ∃ sp ∈ Ss, SplitKey sp.1 sp.2.1 sp.2.2 (.atom s) := by
  obtain ⟨BK, hK⟩ := hGk
  obtain ⟨Nd, L, N, mt, hx, pkL⟩ := recursive_group_pkgL cn rn [key]
  obtain ⟨Kk, plK⟩ := pkL d
  have hk₀ := hK (BK + Kk) (by omega)
  have gK := gg_of_gradual cn mt d plK.pk (m := BK + Kk) (by omega) hk₀ ck (hx _ (by simp))
  obtain ⟨sk, neg, Ss, r, rs', neg', ds', run, g, na, oks, -, -, -, skS⟩ :=
    key_splitGK plK.pk gK (key_asetKG cn mt d hk₀ ck (hx _ (by simp)))
  -- The split of the upper bound selects the atoms it holds.
  obtain ⟨tU, sU, aU⟩ := upper_keyPA cn mt d ck (hx _ (by simp)) (fun m hm => hK m hm)
  obtain ⟨rs₀, neg₀, ds₀, run₀, -, -, -, sk₀⟩ := g_key_splitD plK.pk tU sU aU
  have e := (run Kk (Nat.le_refl _)).2
  rw [run₀ Kk (Nat.le_refl _)] at e
  simp only [splitT, Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
  have key₀ : SplitKey rs₀ neg₀ ds₀ (.atom s) := by
    refine (sk₀ _).mpr ?_
    show GDen Nd L N (d + 1) (upper key) ⟨.atm (.atom s), wf_atm _⟩
    rcases hin with e | ⟨Y, e, h⟩
    · rw [e]; exact (tyBase plK.pk.gc).den_term _
    · rw [e]; exact (gden_atmKG plK.pk (.atom s)).mpr h
  have key' : SplitKey rs' neg' ds' (.atom s) := by
    rw [← list_inj e.1, ← e.2.2.1, ← list_inj e.2.2.2]; exact key₀
  obtain ⟨sp, msp, ksp⟩ := (skS _).mpr key'
  refine ⟨Kk + 1, sk, neg, Ss, r, fun m hm => ?_, g, na, oks, sp, msp, ksp⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  exact (run m' (by omega)).1

/-- An atom whose type is a subtype of the upper bound of a gradual key type of the laws is held by it. -/
theorem atom_inPA {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (d : Nat)
    {key : Term} (ck : Canonical key)
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    {s : String}
    (hsub : ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«subtype?/2» (D m) (atomT s) (upper key) =
      .ok (.atom "true")) : AtomInPA (upper key) s := by
  obtain ⟨BK, hK⟩ := hGk
  obtain ⟨Bs, hs⟩ := hsub
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_put_setup cn rn [key, atomT s]
  obtain ⟨K₀, pl⟩ := pkL d
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, -, -, -, -, -, -, -, inF, sub, -, lift, -⟩ := lev (d + 1) 0
  obtain ⟨tU, sU, -⟩ := upper_keyPA cn mt d ck (hx _ (by simp)) (fun m hm => hK m hm)
  have hA : HashD N (· ∈ L) (atomT s) := hx _ (by simp)
  have tA : TDA Nd L N (d + 1) (atomT s) :=
    single_tdaT (j := d) (Or.inr (Or.inl ⟨rfl, ⟨Bool.true, _, rfl, by simp [Lynx.Sets.elements?]⟩, .atom s,
      by simp [amemV, mapLookup]⟩)) (by unfold atomT at hA; cases hA with | map _ h₁ h₂ _ => exact h₂ (.atom "atom", .tuple #[.atom "union", .map [(.atom s, .nil)]]) (by simp))
  have h := hs (Bs + K) (by omega)
  rw [sub2_eq, g_sub3T sp (sub (inF tA)) (sub (inF tU)) (by omega)] at h
  have subA := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj h))
  have inA : TDen Nd Ty (atomT s) ⟨.atm (.atom s), wf_atm _⟩ :=
    (lift tA _).mp ((gden_atmKG pl.pk (.atom s)).mpr (by simp [amemV, mapLookup]))
  have inU := (lift tU _).mpr (subA _ inA)
  rcases sU with e | ⟨Y, e, -⟩
  · exact Or.inl e
  · rw [e] at inU
    exact Or.inr ⟨Y, e, (gden_atmKG pl.pk (.atom s)).mp inU⟩

/-- On gradual types of a group, putting at an atom of the upper bound of a key type into the upper bound of a map
type is a subtype of the upper bound of putting at the key type. -/
theorem g_put_gradual_atomPA {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {map key value : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (hG : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) map (.tuple #[.integer ((d + 1 : Nat) : Int), node]) =
      .ok (.atom "true"))
    (hGk : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) key (.tuple #[.integer d, node]) = .ok (.atom "true"))
    (hGv : ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) value (.tuple #[.integer d, node]) = .ok (.atom "true"))
    {s : String}
    (hsub : ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«subtype?/2» (D m) (atomT s) (upper key) =
      .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∀ R₁ R,
      Elixir.Module.Types.Descr.«map_put_key/3» (D m) (upper map) (.atom s) (upper value) =
        .ok (.tuple #[.atom "ok", R₁]) →
      Elixir.Module.Types.Descr.«map_put/3» (D m) map key value = .ok (.tuple #[.atom "ok", R]) →
      ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) R₁ u = .ok (.atom "true") := by
  have hin := atom_inPA cn rn d ck hGk hsub
  obtain ⟨Bk, sk, neg, Ss, r, runK, g, na, oks, sp₀, msp₀, ksp₀⟩ := gkey_atomPA cn rn d ck hGk hin
  obtain ⟨BG, hG'⟩ := hG
  obtain ⟨BV, hGv'⟩ := hGv
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, -⟩ := recursive_group_pkgL cn rn [map, value, key]
  -- The split of the one atom, whose puts are puts at the key type.
  have okA : SplitOk [Term.atom s] (.atom "nil") [] := ⟨by simp, Or.inl rfl, by simp, by simp⟩
  have gA : GDnf (splitT [.atom s] (.atom "nil") []) (.atom "nil") [Term.atom s].length
      (PutAny [([.atom s], .atom "nil", [])]) :=
    gdnf_iff (gdnf_split okA fun N e => nomatch e) fun den M v w =>
      (putAny_single (sp := ([.atom s], .atom "nil", [])) den M v w).symm
  have naA : ∀ N', Term.atom "nil" = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s := fun N' e => nomatch e
  have oksA : ∀ sp ∈ [([Term.atom s], Term.atom "nil", ([] : List Term))],
      SplitOk sp.1 sp.2.1 sp.2.2 ∧ ∀ N, sp.2.1 = .map N → sp.1 = [] := by
    intro sp msp; simp only [List.mem_singleton] at msp; subst msp; exact ⟨okA, fun N e => nomatch e⟩
  have keys : ∀ κ, SplitKey [Term.atom s] (.atom "nil") [] κ → SplitKey sp₀.1 sp₀.2.1 sp₀.2.2 κ := by
    intro κ h
    cases κ with
    | atom s' =>
      rcases h with h | ⟨N, e, -⟩
      · simp at h; subst h; exact ksp₀
      · cases e
    | dom k i => simp [SplitKey] at h
  have hPmA : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
      PutAny [([Term.atom s], Term.atom "nil", ([] : List Term))] den M₁ v w →
      PutAny [([Term.atom s], Term.atom "nil", ([] : List Term))] den M₂ v w :=
    fun den M₁ M₂ v w h p => putAny_monoGK oksA den M₁ M₂ v w h p
  have hPm : ∀ {V : Type} (den : Term → V → Prop) (M₁ M₂ : MW V → Prop) v w, (∀ u, M₁ u → M₂ u) →
      PutAny Ss den M₁ v w → PutAny Ss den M₂ v w :=
    fun den M₁ M₂ v w h p => putAny_monoGK oks den M₁ M₂ v w h p
  have hmono : ∀ {V : Type} (den : Term → V → Prop) M v w,
      PutAny [([Term.atom s], Term.atom "nil", ([] : List Term))] den M v w → PutAny Ss den M v w := by
    intro V den M v w p
    obtain ⟨sp, msp, hp⟩ := p
    simp only [List.mem_singleton] at msp
    subst msp
    exact ⟨sp₀, msp₀, put_mono (fun u h => h) (fun x h => h) okA (oks sp₀ msp₀).1 (oks sp₀ msp₀).2 keys hp⟩
  -- The put at the atom from the update at its split.
  have fin : ∀ {M map : Term} {m : Nat} {R₁ R : Term} {r₁ res : Term},
      Elixir.Module.Types.Descr.«map_put_key/3» (D m) M (.atom s) (upper value) = putRes r₁ →
      Elixir.Module.Types.Descr.«map_put/3» (D m) map key value = putRes res →
      (r₁ = .atom "badmap" ∨ res = .atom "badmap" ∨ ∃ Y₁ Y u, putRes r₁ = .ok (.tuple #[.atom "ok", Y₁]) ∧
        putRes res = .ok (.tuple #[.atom "ok", Y]) ∧ Elixir.Module.Types.Descr.«upper_bound/1» (D m) Y = .ok u ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) Y₁ u = .ok (.atom "true")) →
      Elixir.Module.Types.Descr.«map_put_key/3» (D m) M (.atom s) (upper value) = .ok (.tuple #[.atom "ok", R₁]) →
      Elixir.Module.Types.Descr.«map_put/3» (D m) map key value = .ok (.tuple #[.atom "ok", R]) →
      ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) R₁ u = .ok (.atom "true") := by
    intro M mp m R₁ R r₁ res f₁ f₂ h p₁ p₂
    rw [f₁] at p₁
    rw [f₂] at p₂
    rcases h with rfl | rfl | ⟨Y₁, Y, u, h₁, h₂, hu, sb⟩
    · simp [putRes, pure, Except.pure] at p₁
    · simp [putRes, pure, Except.pure] at p₂
    · rw [h₁] at p₁
      rw [h₂] at p₂
      simp only [Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, true_and, and_true] at p₁ p₂
      subst p₁ p₂
      exact ⟨u, hu, sb⟩
  rcases gradual_casesGP cn mt₀ cv (hx₀ _ (by simp)) hGv' with ⟨hvs, sv⟩ |
    ⟨Zv, Dv, rfl, hZ, -, cDv, -, hDv, -⟩
  · have uv : upper value = value := upper_svPA sv
    rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, hI⟩
    · rcases sm with rfl | ⟨X, rfl, sX⟩
      · exact ⟨0, fun m _ R₁ R _ run => by simp [Elixir.Module.Types.Descr.«map_put/3»] at run⟩
      -- A static map type and a static value: both puts are static.
      have uX : upper (.map X) = .map X := upper_static sX
      obtain ⟨Bd, run⟩ := g_supd_sub2s_runPA cn rn d cm hs cv hvs gA naA g na hPmA hPm hmono
      refine ⟨Bk + Bd, fun m hm R₁ R p₁ p₂ => ?_⟩
      obtain ⟨r₁, r₂, rr₁, rr₂, h⟩ := run m (by omega)
      rw [uX, uv] at p₁
      refine fin (M := .map X) (by rw [uv, put_key_staticPA sv, rr₁]; rfl)
        (by rw [put_static_value_g (X := X) (runK m (by omega)) sv, rr₂]; rfl) ?_ (by rw [uv]; exact p₁) p₂
      rcases h with h | ⟨Y₁, Y, p₁', p₂', ub, sb⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨Y₁, Y, Y, p₁', p₂', ub _, sb⟩)
    · -- A gradual map type and a static value: the upper bound of the map type is its dynamic part.
      have uX : upper (.map X) = Dy := upper_dyn hD
      have shD := (arrows_static_tda cn mt₀ (d + 1) hDy cDy (hashD_of_lookup (hx₀ _ (by simp)) hD)).2
      obtain ⟨B, run⟩ := g_gput_rev2_runPA cn rn d hD cS cDy cv (Or.inr hS) hDy (Or.inr ⟨BG, hI⟩) hvs gA naA g na
        hPmA hPm hmono [] (by simp) (by simp)
      refine ⟨Bk + B, fun m hm R₁ R p₁ p₂ => ?_⟩
      rw [uX] at p₁
      rcases shD with rfl | ⟨Bm, rfl, sB⟩
      · rw [put_key_termPA] at p₁; cases p₁
      obtain ⟨-, res, rres, hres⟩ := run m (by omega)
      rcases hres with rfl | ⟨Y, u, hY, hu, stat⟩
      · rw [put_static_value_g (X := X) (runK m (by omega)) sv, rres] at p₂; simp [putRes, pure, Except.pure] at p₂
      obtain ⟨r₁, rr₁, h₁⟩ := stat Bm rfl
      refine fin (M := .map Bm) (by rw [uv, put_key_staticPA sv, rr₁]; rfl)
        (by rw [put_static_value_g (X := X) (runK m (by omega)) sv, rres]; rfl) ?_ p₁ p₂
      rcases h₁ with h | ⟨Y₁, p₁', sb⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨Y₁, Y, u, p₁', hY, hu, sb⟩)
  -- A gradual value: its dynamic part is put into the type holding the map type's upper bound as dynamic part.
  have uV : upper (.map Zv) = Dv := upper_dyn hZ
  have svD := (arrows_static_tda cn mt₀ d hDv cDv (hashD_of_lookup (hx₀ _ (by simp)) hZ)).2
  have main : ∀ {X : List (Term × Term)}, Canonical (.map (rmDyn X)) →
      «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      Canonical (upper (.map X)) →
      «arrows_static?/2» (upper (.map X)) (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      (upper (.map X) = .atom "term" ∨ ∃ B, upper (.map X) = .map B ∧ mapLookup B (.atom "dynamic") = none) →
      ∃ B, ∀ m, B ≤ m → ∀ R₁ R,
        Elixir.Module.Types.Descr.«map_put_key/3» (D m) (upper (.map X)) (.atom s) (upper (.map Zv)) =
          .ok (.tuple #[.atom "ok", R₁]) →
        Elixir.Module.Types.Descr.«map_put/3» (D m) (.map X) key (.map Zv) = .ok (.tuple #[.atom "ok", R]) →
        ∃ u, Elixir.Module.Types.Descr.«upper_bound/1» (D m) R = .ok u ∧
          Elixir.Module.Types.Descr.«subtype?/2» (D m) R₁ u = .ok (.atom "true") := by
    intro X cS hS cY hY shY
    have hD' : mapLookup (dynG X) (.atom "dynamic") = some (upper (.map X)) := by simp [dynG, mapLookup, upper]
    have e0 : rmDyn (dynG X) = [] := by simp [dynG, rmDyn]
    have cS' : Canonical (.map (rmDyn (dynG X))) := by rw [e0]; exact canon_nilGP
    obtain ⟨B, run⟩ := g_gput_rev2_runPA cn rn d hD' cS' cY cDv (Or.inl e0) hY (Or.inl e0) hDv gA naA g na
      hPmA hPm hmono [rmDyn X] (by simpa using cS) (by simpa using hS)
    refine ⟨Bk + B, fun m hm R₁ R p₁ p₂ => ?_⟩
    rw [uV] at p₁
    rcases shY with e | ⟨Bm, e, sB⟩
    · rw [e, put_key_termPA] at p₁; cases p₁
    obtain ⟨mos, res, rres, hres⟩ := run m (by omega)
    obtain ⟨b, mo⟩ := mos (rmDyn X) (by simp)
    have hk := runK m (by omega)
    cases b
    · rw [put_gradual_value_bad hk hZ mo] at p₂; cases p₂
    have pv := put_gradual_value_g hk hZ mo
    rcases hres with rfl | ⟨Y, u, hY, hu, stat⟩
    · rw [pv, rres] at p₂; simp [putRes, pure, Except.pure] at p₂
    obtain ⟨r₁, rr₁, h₁⟩ := stat Bm e
    rw [e] at p₁
    refine fin (M := .map Bm) (by rw [uV, put_key_staticPA svD, rr₁]; rfl) (by rw [pv, rres]; rfl) ?_
      (by rw [uV]; exact p₁) p₂
    rcases h₁ with h | ⟨Y₁, p₁', sb⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨Y₁, Y, u, p₁', hY, hu, sb⟩)
  rcases gradual_casesGP cn mt₀ cm (hx₀ _ (by simp)) hG' with ⟨hs, sm⟩ | ⟨X, Dy, rfl, hD, cS, cDy, hS, hDy, -⟩
  · rcases sm with rfl | ⟨X, rfl, sX⟩
    · exact ⟨0, fun m _ R₁ R _ run => by simp [Elixir.Module.Types.Descr.«map_put/3»] at run⟩
    have uX : upper (.map X) = .map X := upper_static sX
    have rX : rmDyn X = X := rmDyn_static sX
    exact main (by rw [rX]; exact cm) (by rw [rX]; exact hs) (by rw [uX]; exact cm) (by rw [uX]; exact hs)
      (by rw [uX]; exact Or.inr ⟨X, rfl, sX⟩)
  · have uX : upper (.map X) = Dy := upper_dyn hD
    have shD := (arrows_static_tda cn mt₀ (d + 1) hDy cDy (hashD_of_lookup (hx₀ _ (by simp)) hD)).2
    exact main cS hS (by rw [uX]; exact cDy) (by rw [uX]; exact hDy) (by rw [uX]; exact shD)

end Elixir.STTDescrProofsTest.Nest
