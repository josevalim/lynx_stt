module

public import Erlang.program
public import RecGroupDelLawsBW
public import RecGroupGradDel
public import RecGroupUpdLawsBW

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The laws `map_update_lower_static` and `map_delete_lower_static` for every recursive group: `map_update_static/5`
with a static value or deleting gives, for either flag, maps with a single map field of the class (`g_static_shGU`),
so the union of the update of the static part with the dynamic update of the dynamic part has the update of the static
part as lower bound. -/

/-- Results of `map_update_static/5` whose maps are the empty map or a single map field of `E`. -/
def UpdShGU (E : Term → Prop) (r : Term) : Prop :=
  r = .atom "badmap" ∨ ∃ T Y e f, r = .tuple #[T, Y, e, f] ∧
    (Y = .map [] ∨ ∃ r', Y = .map [(.atom "map", r')] ∧ MField E r')

/-- The list of fields `map_update_static/5` reads on a map type: its own, or the top map's for `term()`. -/
def fieldsGU (Z : Term) : List (Term × Term) :=
  match Z with
  | .map B => B
  | _ => [(.atom "map", .tuple #[.integer 61102469, .atom "open", .nil])]

/-- The operations of the lower laws: forcing or keeping a static value of the class, or deleting. -/
def GOpGU (E : Term → Prop) (den : Term → GW → Prop) (op : Term) : Prop :=
  (∃ v, E v ∧ (v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) ∧
    (op = forceOp v ∨ ((∃ x, den v x) ∧ ∃ keep, op = keepOp v keep))) ∨
  ∃ md, Mode md ∧ op = cOp (.map []) Bool.true md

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

/-- `map_update_static/5` forcing, keeping or deleting at a static split, on a map whose map field is a field of the
group, for either flag: `:badmap` or maps with a single map field of the class. -/
theorem g_static_shGU {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b)
    (fb : MField (TDA Nd L N n) b) {rk Ds : List String} {neg : Term}
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N', neg = .map N' → rk = [])
    (hNa : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s) {op : Term}
    (hop : GOpGU (TDA Nd L N n) (TDen Nd Ty) op)
    (hMb : dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk.length ≤ M)
    (hMo : ∀ R, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 + Ds.length + rk.length + R.length ≤ M)
    (hMk : ∀ R, (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk.length Ds.length R.length ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Term) {r : Term}
    (h : Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map X)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) op (.atom "true") st = .ok r) :
    UpdShGU Ty r := by
  obtain ⟨ob, -, -, -, -⟩ := fetch_base pl sp sp' up tr mapC inF sub (fun i hi => ops [] i hi) lift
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
      fun he v => lift_down lift he v) (tda_term n) cI cD).mono (by omega)
  have jsem : ElemDisjSem (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) GW (TDen Nd Ty) (· = []) :=
    ElemDisjSem.mono (ElemDisjSem.congrDen (ElemDisjSem.restrict pl.pk.ex.2.1 fun h => tda_mono (Nat.le_succ n) h)
      fun he v => lift_down lift he v) (by omega)
  have jops : ElemDisj (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := pl.gc.jops.mono (by omega)
  have ob' : OptBase (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := ob.mono (by omega)
  have obT' : OptBase Ty GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := obT.mono (by omega)
  have cv : ∀ {x}, MField (TDA Nd L N n) x → ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) x w = denMF Ty (TDen Nd Ty) x w :=
    fun fx w => denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N n) K₀).mono (by omega)) fx w
  have opsA : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => (ops S i hi).restrict id id id (by omega)
  have subcB : ∀ {a b}, TDA Nd L N n a → TDA Nd L N n b → (∀ v, TDen Nd Ty a v → TDen Nd Ty b v) →
      ∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kb ≤ m →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true") := by
    intro a b ha hb incl m hm
    rw [sub2_eq, g_sub3T sp (subB ha) (subB hb) (by omega), bp_true.mpr (show TSub Nd Ty a b from incl)]
    rfl
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
  obtain ⟨R₀, rR₀, -, -⟩ := neg_keys_split (den := TDen Nd Ty) ob fb ok
  have kkR : ∀ kk : Nat, (neg = .atom "nil" → kk = 0) → (∀ N', neg = .map N' → ∀ R : List Term,
      Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (k + 4 + 6)) (.map N') b = .ok (Term.list R) →
        kk = R.length) → kk = R₀.length := by
    intro kk h0 hR
    rcases ok.hneg with e | ⟨N', e⟩
    · subst e; rw [h0 rfl]
      have := rR₀ 0
      simp [Elixir.Module.Types.Descr.«map_keys_from_negated_set/2»] at this
      cases R₀ with
      | nil => rfl
      | cons _ _ => simp [Term.list] at this
    · subst e; exact hR N' rfl R₀ (rR₀ (k + 9))
  -- A run asking for the static flag, with the shape.
  have main : ∃ r', Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 10)) (.map X)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) op (.atom "true") (.atom "true") = .ok r' ∧
      UpdShGU Ty r' := by
    rcases hop with ⟨v, hv, sv, rfl | ⟨vne, keep, rfl⟩⟩ | ⟨md, hmd, rfl⟩
    · have sv' : v = .atom "term" ∨ ∃ Z, v = .map Z := sv.imp id fun ⟨Z, e, _⟩ => ⟨Z, e⟩
      have nr' : ∀ N', neg = .map N' → rk.map Term.atom = [] := fun N' e => by rw [nr N' e]; rfl
      obtain ⟨res, run, hres⟩ := dput_update_staticL ob' esem jops jsem (Ty := Ty)
        (P := fun Ms w => PutSem (TDen Nd Ty) Ms (rk.map Term.atom) neg (Ds.map Term.atom) v w) hNa (v := v) hb fb
        (fun lines hl hne hc hneg => dnf_put ob' mz obT' mono sub fT fN opsA inB subcB cv b
          lines hl hne hv sv' ok nr' hneg
          (Nat.le_trans (dputLvl_le (fun Ln mL => (hl Ln mL).1) hc _) (by simpa using hMb)))
      have run := run (k + 4) (by omega)
      rcases hres with ⟨rfl, emp⟩ | ⟨Y, f, rfl, ⟨w₀, hw₀⟩, -, hY⟩
      · rcases upd_old_staticUG ob' mz obT' mono sub fT fN opsA inB cv esem jops jsem (n := k + 4) (by omega) hv ok nr
          hb fb (fun R hR => hMo R hR) run (Or.inl ⟨rfl, emp⟩) with ⟨-, run'⟩ | ⟨Y, f, e, -⟩
        · exact ⟨_, run', Or.inl rfl⟩
        · cases e
      · rcases upd_old_staticUG ob' mz obT' mono sub fT fN opsA inB cv esem jops jsem (n := k + 4) (by omega) hv ok nr
          hb fb (fun R hR => hMo R hR) run (Or.inr ⟨Y, f, rfl, w₀, hw₀⟩) with
          ⟨e, -⟩ | ⟨Y', f', e, T, er, run', -⟩
        · cases e
        · obtain ⟨rfl, rfl⟩ : Y = Y' ∧ f = f' := by simp at e; exact ⟨e.1, e.2⟩
          refine ⟨_, run', Or.inr ⟨T, Y, er, f, rfl, ?_⟩⟩
          rcases hY with ⟨rfl, -⟩ | ⟨r', rfl, fr, -⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨r', rfl, fr⟩
    · have sv' : v = .atom "term" ∨ ∃ Z, v = .map Z := sv.imp id fun ⟨Z, e, _⟩ => ⟨Z, e⟩
      obtain ⟨res', rs', hres⟩ := upd_staticGBW ob' esem jops jsem
          (Q := fun _ Y => Y = .map [] ∨ ∃ r', Y = .map [(.atom "map", r')] ∧ MField Ty r')
          (s := splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (op := keepOp v keep) (f₁ := .atom "true")
          (f₂ := .atom "true") hNa (n := k + 4) (by omega) hb fb (fun lines hl hne hc inB' hneg => by
            obtain ⟨T, Y, er, f, run, _, -, hY⟩ := upd_dnf_krBW ob' mz obT' mono sub fT fN opsA inB cv subcB
              (n := k + 4) (by omega) hv sv' vne keep b fb lines hl hne (fun w => by rw [← cv fb w]; exact inB' w) ok nr
              hneg (fun kk h0 hR => by
                refine Nat.le_trans (updLvlBW_le (fun Ln mL => (hl Ln mL).1) hc _ _ _) (Nat.le_trans ?_ (hMk R₀ rR₀))
                rw [kkR kk h0 hR]; unfold updBoundBW; omega)
            refine ⟨T, Y, er, f, run, ?_⟩
            rcases hY.toMapsY sub with ⟨rfl, -⟩ | ⟨r', rfl, fr, -⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨r', rfl, fr⟩)
      refine ⟨res', rs', ?_⟩
      rcases hres with ⟨rfl, -⟩ | ⟨T, Y, er, f, rfl, -, hQ⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨T, Y, er, f, rfl, hQ⟩
    · obtain ⟨res', rs', hres⟩ := upd_staticGBW ob' esem jops jsem
          (Q := fun _ Y => Y = .map [] ∨ ∃ r', Y = .map [(.atom "map", r')] ∧ MField Ty r')
          (s := splitT (rk.map Term.atom) neg (Ds.map Term.atom)) (op := cOp (.map []) Bool.true md)
          (f₁ := .atom "true") (f₂ := boolAtom Bool.true) hNa (n := k + 4) (by omega) hb fb
          (fun lines hl hne hc inB' hneg => by
            obtain ⟨T, Y, er, f, run, _, -, hY⟩ := upd_dnf_delBW ob' mz obT' mono sub fT fN opsA inB cv subcB
              (n := k + 4) (by omega) hmd Bool.true b fb lines hl hne (fun w => by rw [← cv fb w]; exact inB' w) ok nr
              hneg (fun kk h0 hR => by
                refine Nat.le_trans (updLvlBW_le (fun Ln mL => (hl Ln mL).1) hc _ _ _) (Nat.le_trans ?_ (hMk R₀ rR₀))
                rw [kkR kk h0 hR]; unfold updBoundBW; omega)
            refine ⟨T, Y, er, f, run, ?_⟩
            rcases hY.toMapsY sub with ⟨rfl, -⟩ | ⟨r', rfl, fr, -⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨r', rfl, fr⟩)
      simp only [boolAtom, ↓reduceIte] at rs'
      refine ⟨res', rs', ?_⟩
      rcases hres with ⟨rfl, -⟩ | ⟨T, Y, er, f, rfl, -, hQ⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨T, Y, er, f, rfl, hQ⟩
  obtain ⟨r', run', sh⟩ := main
  rcases static_rel (k + 9) _ _ _ _ _ _ h run' with rfl | ⟨v, bd, e₁, f₁, e₂, f₂, rfl, rfl⟩
  · exact sh
  · rcases sh with e | ⟨T, Y, e, f, e', hY⟩
    · cases e
    · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e'
      obtain ⟨rfl, rfl, -⟩ := e'
      exact Or.inr ⟨_, _, _, _, rfl, hY⟩

/-- `map_update_static/5` forcing, keeping or deleting at a static split, on a static type of the group that is the
top type or a map, for either flag: `:badmap` or maps with a single map field of the class. -/
theorem g_type_shGU {Z : Term} (hZ : TDA Nd L N (n + 1) Z) (shZ : Z = .atom "term" ∨ ∃ B, Z = .map B)
    {rk Ds : List String} {neg : Term}
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N', neg = .map N' → rk = [])
    (hNa : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s) {op : Term}
    (hop : GOpGU (TDA Nd L N n) (TDen Nd Ty) op)
    (hMb : ∀ b, mapLookup (fieldsGU Z) (.atom "map") = some b →
      dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk.length ≤ M)
    (hMo : ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 + Ds.length + rk.length + R.length ≤ M)
    (hMk : ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk.length Ds.length R.length ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) (st : Term) {r : Term}
    (h : Elixir.Module.Types.Descr.«map_update_static/5» (D m) Z
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) op (.atom "true") st = .ok r) :
    UpdShGU Ty r := by
  rcases shZ with rfl | ⟨B, rfl⟩
  · rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at h
    have gk : getMapKeys [Term.atom "map"] (.atom "term") = [] := by simp [getMapKeys]
    simp only [gk] at h
    have hb : mapLookup [(Term.atom "map", Term.tuple #[.integer 61102469, .atom "open", .nil])] (.atom "map") =
        some (.tuple #[.integer 61102469, .atom "open", .nil]) := by simp [mapLookup]
    exact g_static_shGU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb (Or.inl ⟨61102469, rfl⟩) ok nr hNa
      hop (hMb _ hb) (fun R hR => hMo _ R hb hR) (fun R hR => hMk _ R hb hR) hm st h
  · have sX : DescrT Nd L N n B := tda_succ_fields pl.pk.gc.shape hZ
    cases hb : mapLookup B (.atom "map") with
    | some b =>
      exact g_static_shGU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN hb (fieldC_map (sX.fields "map" b hb))
        ok nr hNa hop (hMb _ hb) (fun R hR => hMo _ R hb hR) (fun R hR => hMk _ R hb hR) hm st h
    | none =>
      rw [Elixir.Module.Types.Descr.«map_update_static/5».eq_def] at h
      simp [getMapKeys_single, hb] at h
      subst h
      exact Or.inr ⟨_, _, _, _, rfl, Or.inl rfl⟩

end

/-- `opt_union/2` of a static map and a map with only a dynamic part: a map whose static part looks up as the static
map. -/
theorem opt_union_dyn_lookGU (d : Dispatcher) {Yl : List (Term × Term)}
    (sY : mapLookup Yl (.atom "dynamic") = none) (z : Term) {R : Term}
    (run : Elixir.Module.Types.Descr.«opt_union/2» d (.map Yl) (.map [(.atom "dynamic", z)]) = .ok R) :
    ∃ U, R = .map U ∧ ∀ q, mapLookup (rmDyn U) q = mapLookup Yl q := by
  rw [show Elixir.Module.Types.Descr.«opt_union/2» d (.map Yl) (.map [(.atom "dynamic", z)]) =
    Elixir.Module.Types.Descr.«opt_union/3» d (.map Yl) (.map [(.atom "dynamic", z)]) (.map []) from rfl] at run
  by_cases nY : Yl = []
  · subst nY
    rw [opt_union_nil_l] at run
    cases run
    refine ⟨_, rfl, fun q => ?_⟩
    rw [show rmDyn [(Term.atom "dynamic", z)] = [] by simp [rmDyn]]
  · have nB : [(Term.atom "dynamic", z)] ≠ [] := by simp
    rw [opt_union_run_grad d _ nY nB (Or.inr (by simp [mapLookup]))] at run
    have aB : alignT [(Term.atom "dynamic", z)] = [(Term.atom "dynamic", z)] := by simp [alignT, mapLookup]
    rw [aB] at run
    have keys : ∀ q, (mapLookup [(Term.atom "dynamic", z)] q).isSome → ∃ n, q = .atom n := by
      intro q h
      by_cases e : compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") = .eq
      · exact ⟨"dynamic", (compareExact_eq_atom q _).mp e⟩
      · simp [mapLookup, equalExact_eq_decide, e] at h
    have calls := merge_callsGO run keys
    obtain ⟨U, rU, lU⟩ := merge_gen d "Elixir.Module.Types.Descr" "-opt_union/3-anonymous-0-" #[.map []]
      (fun q x y => d.pure (.function false "Elixir.Module.Types.Descr" "-opt_union/3-anonymous-0-" 3 #[.map []])
        #[q, x, y]) (fun q x y => rfl) _ _ keys calls
    rw [rU] at run
    cases run
    refine ⟨U, rfl, fun q => ?_⟩
    rw [lookup_rmDyn]
    split
    · rename_i e
      rw [(compareExact_eq_atom q _).mp e, sY]
    · rename_i ne
      have hn : mapLookup [(Term.atom "dynamic", z)] q = none := by
        simp [mapLookup, equalExact_eq_decide, ne]
      rw [(lU q).1 hn, align_lookup _ ne, lookup_rmDyn]
      simp [ne]

section
variable {Nd : List Term} {Fn Ty Tp : Term → Prop} {Kp : Nat} (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x)
include sp' mapC

/-- `equal?/2` of two static maps over the class one up looking up the same fields. -/
theorem equal_lookGU {Yl A : List (Term × Term)} (dY : DescrC Fn (TField Ty) (LF Ty) (MField Ty) Yl)
    (look : ∀ q, mapLookup A q = mapLookup Yl q) {m : Nat} (hm : Kp ≤ m) :
    Elixir.Module.Types.Descr.«equal?/2» (D m) (.map A) (.map Yl) = .ok (.atom "true") := by
  have dA : DescrC Fn (TField Ty) (LF Ty) (MField Ty) A :=
    ⟨fun q h => dY.keys q (by rw [← look]; exact h), fun name x h => dY.fields name x (by rw [← look]; exact h)⟩
  have sY := dY.static
  have sA := dA.static
  have gY : GGT Nd Tp (.map Yl) := Or.inl ⟨mapC ⟨_, rfl, dY⟩, Or.inr ⟨Yl, rfl, sY⟩⟩
  have gA : GGT Nd Tp (.map A) := Or.inl ⟨mapC ⟨_, rfl, dA⟩, Or.inr ⟨A, rfl, sA⟩⟩
  have e : ∀ w, TDen Nd Tp (.map A) w ↔ TDen Nd Tp (.map Yl) w := fun w => gdw_lookup_congr sp'.gc look w
  rw [gg_equalT sp' gA gY hm, lower_static sA, upper_static sA, lower_static sY, upper_static sY,
    bp_true.mpr ⟨fun w => (e w).mp, fun w => (e w).mp⟩, bp_true.mpr ⟨fun w => (e w).mpr, fun w => (e w).mpr⟩]
  rfl

end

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

/-- Updating a gradual map type of a group with a static operation at a static split gives, as lower bound, the
update of its lower bound. -/
theorem g_lower_coreGU {X : List (Term × Term)} (gX : GG Nd L N (n + 1) (.map X)) {rk Ds : List String} {neg : Term}
    (ok : SplitOk (rk.map Term.atom) neg (Ds.map Term.atom)) (nr : ∀ N', neg = .map N' → rk = [])
    (hNa : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s) {op : Term}
    (hop : GOpGU (TDA Nd L N n) (TDen Nd Ty) op)
    (hMb : ∀ Z, (Z = .map (rmDyn X) ∨ mapLookup X (.atom "dynamic") = some Z) →
      ∀ b, mapLookup (fieldsGU Z) (.atom "map") = some b →
      dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk.length ≤ M)
    (hMo : ∀ Z, (Z = .map (rmDyn X) ∨ mapLookup X (.atom "dynamic") = some Z) →
      ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 + Ds.length + rk.length + R.length ≤ M)
    (hMk : ∀ Z, (Z = .map (rmDyn X) ∨ mapLookup X (.atom "dynamic") = some Z) →
      ∀ b R, mapLookup (fieldsGU Z) (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) neg b = .ok (Term.list R)) →
      updBoundBW (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rk.length Ds.length R.length ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m) {T R er T' Y er' : Term}
    (run : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) op (.atom "true") = .ok (.tuple #[T, R, er]))
    (runL : Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map (rmDyn X))
      (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) op (.atom "true") = .ok (.tuple #[T', Y, er'])) :
    ∃ R₀, Elixir.Module.Types.Descr.«lower_bound/1» (D m) R = .ok R₀ ∧
      Elixir.Module.Types.Descr.«equal?/2» (D m) R₀ Y = .ok (.atom "true") := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨tS, dyn⟩ := gg_parts pl gX
  have sS : mapLookup (rmDyn X) (.atom "dynamic") = none := rmDyn_staticGO X
  obtain ⟨fL, hL⟩ := static_upd_inv sS runL
  have shL := g_type_shGU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tS (Or.inr ⟨_, rfl⟩) ok nr hNa hop
    (hMb _ (Or.inl rfl)) (hMo _ (Or.inl rfl)) (hMk _ (Or.inl rfl)) hm _ hL
  obtain ⟨Yl, rfl, dY⟩ : ∃ Yl, Y = .map Yl ∧ DescrC Fn (TField Ty) (LF Ty) (MField Ty) Yl := by
    rcases shL with e | ⟨T₀, YY, e₀, f₀, eL, hYY⟩
    · cases e
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at eL
    obtain ⟨-, rfl, -⟩ := eL
    rcases hYY with rfl | ⟨r', rfl, fr⟩
    · exact ⟨[], rfl, descrC_nil⟩
    · exact ⟨_, rfl, descrC_single_map fr⟩
  have fin : ∀ U : List (Term × Term), (∀ q, mapLookup (rmDyn U) q = mapLookup Yl q) →
      ∃ R₀, Elixir.Module.Types.Descr.«lower_bound/1» (D (k + 1)) (.map U) = .ok R₀ ∧
        Elixir.Module.Types.Descr.«equal?/2» (D (k + 1)) R₀ (.map Yl) = .ok (.atom "true") := fun U look =>
    ⟨_, lower_bound_run (Or.inr ⟨U, rfl⟩), equal_lookGU sp' mapC dY look (by omega)⟩
  cases hD : mapLookup X (.atom "dynamic") with
  | none =>
    rw [rmDyn_static hD] at runL
    rw [runL] at run
    simp only [Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at run
    obtain ⟨-, rfl, -⟩ := run
    refine fin Yl fun q => ?_
    rw [lookup_rmDyn]
    split
    · rename_i e
      rw [(compareExact_eq_atom q _).mp e, dY.static]
    · rfl
  | some Dy =>
    obtain ⟨tD, shD⟩ := dyn Dy hD
    have hdyn : ∀ Td Yd ed fd, Elixir.Module.Types.Descr.«map_update_static/5» (D (k + 1)) Dy
        (splitT (rk.map Term.atom) neg (Ds.map Term.atom)) op (.atom "true") (.atom "false") =
          .ok (.tuple #[Td, Yd, ed, fd]) → ∃ Y', Yd = .map Y' ∧ mapLookup Y' (.atom "dynamic") = none := by
      intro Td Yd ed fd h
      rcases g_type_shGU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tD shD ok nr hNa hop
        (hMb _ (Or.inr hD)) (hMo _ (Or.inr hD)) (hMk _ (Or.inr hD)) hm _ h with e | ⟨_, Y', _, _, e, hY'⟩
      · cases e
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e
      obtain ⟨-, rfl, -⟩ := e
      rcases hY' with rfl | ⟨r', rfl, -⟩
      · exact ⟨[], rfl, by simp [mapLookup]⟩
      · exact ⟨_, rfl, by simp [mapLookup]⟩
    obtain ⟨Yd, res, sd, -, -, hres, hsd, hR⟩ := grad_upd_inv hD hdyn run
    rw [hL] at hres
    cases hres
    rcases hsd with ⟨e, -⟩ | ⟨a, e, f, e'⟩
    · cases e
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e'
    obtain ⟨-, rfl, -⟩ := e'
    obtain ⟨U, rfl, look⟩ := opt_union_dyn_lookGU _ dY.static _ hR
    exact fin U look

end

/-- `map_update_lower_static` for any recursive node: updating a gradual map type with a static value at a static key
type, for `:force`, `:keep` or `:reject`, gives as lower bound the update of its lower bound. -/
theorem g_update_lowerGU {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map key value : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (hk : «arrows_static?/2» key (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m →
      «arrows_gradual?/2» (D m) map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      ∀ mode, (mode = .atom "force" ∨ mode = .atom "keep" ∨ mode = .atom "reject") →
      Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") → ∀ T R er l T' Y er',
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key value mode (.atom "true") = .ok (.tuple #[T, R, er]) →
      Elixir.Module.Types.Descr.«lower_bound/1» (D m) map = .ok l →
      Elixir.Module.Types.Descr.«map_update/5» (D m) l key value mode (.atom "true") = .ok (.tuple #[T', Y, er']) →
      ∃ R₀, Elixir.Module.Types.Descr.«lower_bound/1» (D m) R = .ok R₀ ∧
        Elixir.Module.Types.Descr.«equal?/2» (D m) R₀ Y = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_put_setup cn rn [map, key, value]
  obtain ⟨tK, stK⟩ := arrows_static_tda cn mt n hk ck (hx _ (by simp))
  obtain ⟨tV, svV⟩ := arrows_static_tda cn mt n hv cv (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  obtain ⟨rs, neg, ds, rk, ok, nr, na, -⟩ := g_key_splitD pl.pk (tda_mono (Nat.le_succ _) tK) stK
    (fun Y e => by subst e; exact static_atom_set hk)
  obtain ⟨A, rfl⟩ := atoms_of ok.hrs
  obtain ⟨Ds, rfl⟩ := atoms_of fun d md => let ⟨s, _, e⟩ := ok.hds d md; ⟨s, e⟩
  have nr' : ∀ N', neg = .map N' → A = [] := fun N' e => by have := nr N' e; cases A <;> simp_all
  rcases gg_or cn mt pkL (n + 1) cm (hx _ (by simp)) with ⟨B, nb⟩ | gT
  · exact ⟨B, fun m hm h => absurd h (nb m hm)⟩
  rcases gT.shape with rfl | ⟨X, rfl⟩
  · refine ⟨K₀ + 1, fun m hm _ mode hmode _ T R er l T' Y er' run => ?_⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [upd5_val _ (rk m' (by omega)) hmode svV] at run
    simp [Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
  obtain ⟨Dfl, eD⟩ : ∃ Dfl : List (Term × Term), ∀ Z, mapLookup X (.atom "dynamic") = some Z → fieldsGU Z = Dfl := by
    cases h : mapLookup X (.atom "dynamic") with
    | none => exact ⟨[], fun Z e => by cases e⟩
    | some Dy => exact ⟨fieldsGU Dy, fun Z e => by cases e; rfl⟩
  obtain ⟨M₁, hM₁⟩ := dput_bound (rmDyn X) A.length
  obtain ⟨M₂, hM₂⟩ := old_boundUG (rmDyn X) A Ds neg
  obtain ⟨M₃, hM₃⟩ := kr_boundBW (rmDyn X) A Ds neg
  obtain ⟨M₄, hM₄⟩ := dput_bound Dfl A.length
  obtain ⟨M₅, hM₅⟩ := old_boundUG Dfl A Ds neg
  obtain ⟨M₆, hM₆⟩ := kr_boundBW Dfl A Ds neg
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift, obT⟩ :=
    lev (n + 1 + 1) (M₁ + M₂ + M₃ + M₄ + M₅ + M₆)
  have tyV : Ty value := sub (inF (tda_mono (Nat.le_succ _) tV))
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 + K₀ + 1,
    fun m hm _ mode hmode hne T R er l T' Y er' run hl runL => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [lower_bound_run (Or.inr ⟨X, rfl⟩)] at hl
  cases hl
  have vne : ∃ x, TDen Nd Ty value x := by
    rw [g_empty1T sp tyV (m := m' + 1) (by omega)] at hne
    by_cases h : ∀ w, ¬TDen Nd Ty value w
    · rw [bp_true.mpr h] at hne; simp [boolAtom] at hne
    · exact Classical.byContradiction fun e => h fun w hw => e ⟨w, hw⟩
  rw [upd5_val _ (rk m' (by omega)) hmode svV] at run runL
  have hop : GOpGU (TDA Nd L N (n + 1)) (TDen Nd Ty)
      (.tuple #[.tuple #[.atom "constant", .tuple #[value, .atom "false"]], mode]) := by
    rcases hmode with rfl | rfl | rfl
    · exact Or.inl ⟨value, tV, svV, Or.inl rfl⟩
    · exact Or.inl ⟨value, tV, svV, Or.inr ⟨vne, Bool.true, rfl⟩⟩
    · exact Or.inl ⟨value, tV, svV, Or.inr ⟨vne, Bool.false, rfl⟩⟩
  exact g_lower_coreGU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN gT ok nr' na hop
    (fun Z hZ b hb => by
      rcases hZ with rfl | hZ
      · have := hM₁ b hb; omega
      · rw [eD Z hZ] at hb; have := hM₄ b hb; omega)
    (fun Z hZ b R hb hR => by
      rcases hZ with rfl | hZ
      · have := hM₂ b R hb hR; omega
      · rw [eD Z hZ] at hb; have := hM₅ b R hb hR; omega)
    (fun Z hZ b R hb hR => by
      rcases hZ with rfl | hZ
      · have := hM₃ b R hb hR; omega
      · rw [eD Z hZ] at hb; have := hM₆ b R hb hR; omega)
    (m := m' + 1) (by omega) run runL

/-- `map_delete_lower_static` for any recursive node: deleting a static key type from a gradual map type, for `:force`,
`:keep` or `:reject`, gives as lower bound the deletion from its lower bound. -/
theorem g_delete_lowerGU {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map key : Term} (cm : Canonical map) (ck : Canonical key)
    (hk : «arrows_static?/2» key (.tuple #[.integer n, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m →
      «arrows_gradual?/2» (D m) map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      ∀ md, Mode md → ∀ T R er l T' Y er',
      Elixir.Module.Types.Descr.«map_update/5» (D m) map key (.atom "delete") (.atom md) (.atom "true") =
        .ok (.tuple #[T, R, er]) →
      Elixir.Module.Types.Descr.«lower_bound/1» (D m) map = .ok l →
      Elixir.Module.Types.Descr.«map_update/5» (D m) l key (.atom "delete") (.atom md) (.atom "true") =
        .ok (.tuple #[T', Y, er']) →
      ∃ R₀, Elixir.Module.Types.Descr.«lower_bound/1» (D m) R = .ok R₀ ∧
        Elixir.Module.Types.Descr.«equal?/2» (D m) R₀ Y = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_put_setup cn rn [map, key]
  obtain ⟨tK, stK⟩ := arrows_static_tda cn mt n hk ck (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  obtain ⟨rs, neg, ds, rk, ok, nr, na, -⟩ := g_key_splitD pl.pk (tda_mono (Nat.le_succ _) tK) stK
    (fun Y e => by subst e; exact static_atom_set hk)
  obtain ⟨A, rfl⟩ := atoms_of ok.hrs
  obtain ⟨Ds, rfl⟩ := atoms_of fun d md => let ⟨s, _, e⟩ := ok.hds d md; ⟨s, e⟩
  have nr' : ∀ N', neg = .map N' → A = [] := fun N' e => by have := nr N' e; cases A <;> simp_all
  rcases gg_or cn mt pkL (n + 1) cm (hx _ (by simp)) with ⟨B, nb⟩ | gT
  · exact ⟨B, fun m hm h => absurd h (nb m hm)⟩
  rcases gT.shape with rfl | ⟨X, rfl⟩
  · refine ⟨K₀ + 1, fun m hm _ md hmd T R er l T' Y er' run => ?_⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [upd5_del _ (rk m' (by omega)) hmd] at run
    simp [Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
  obtain ⟨Dfl, eD⟩ : ∃ Dfl : List (Term × Term), ∀ Z, mapLookup X (.atom "dynamic") = some Z → fieldsGU Z = Dfl := by
    cases h : mapLookup X (.atom "dynamic") with
    | none => exact ⟨[], fun Z e => by cases e⟩
    | some Dy => exact ⟨fieldsGU Dy, fun Z e => by cases e; rfl⟩
  obtain ⟨M₁, hM₁⟩ := dput_bound (rmDyn X) A.length
  obtain ⟨M₂, hM₂⟩ := old_boundUG (rmDyn X) A Ds neg
  obtain ⟨M₃, hM₃⟩ := kr_boundBW (rmDyn X) A Ds neg
  obtain ⟨M₄, hM₄⟩ := dput_bound Dfl A.length
  obtain ⟨M₅, hM₅⟩ := old_boundUG Dfl A Ds neg
  obtain ⟨M₆, hM₆⟩ := kr_boundBW Dfl A Ds neg
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift, obT⟩ :=
    lev (n + 1 + 1) (M₁ + M₂ + M₃ + M₄ + M₅ + M₆)
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 + K₀ + 1, fun m hm _ md hmd T R er l T' Y er' run hl runL => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [lower_bound_run (Or.inr ⟨X, rfl⟩)] at hl
  cases hl
  rw [upd5_del _ (rk m' (by omega)) hmd] at run runL
  exact g_lower_coreGU pl sp sp' up tr mapC mono inF sub ops lift obT fT fN gT ok nr' na (Or.inr ⟨md, hmd, rfl⟩)
    (fun Z hZ b hb => by
      rcases hZ with rfl | hZ
      · have := hM₁ b hb; omega
      · rw [eD Z hZ] at hb; have := hM₄ b hb; omega)
    (fun Z hZ b R hb hR => by
      rcases hZ with rfl | hZ
      · have := hM₂ b R hb hR; omega
      · rw [eD Z hZ] at hb; have := hM₅ b R hb hR; omega)
    (fun Z hZ b R hb hR => by
      rcases hZ with rfl | hZ
      · have := hM₃ b R hb hR; omega
      · rw [eD Z hZ] at hb; have := hM₆ b R hb hR; omega)
    (m := m' + 1) (by omega) run runL

end Elixir.STTDescrProofsTest.Nest
