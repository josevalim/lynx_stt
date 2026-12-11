module

public import Erlang.program
public import RecGroupFold
public import RecGroupApplyG
public import MapPutGradualKeys

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `tuple_values/1` and `tuple_fetch/2` on the gradual types of a group, for any recursive node. The dynamic part is
unfolded (`unfold/1` turns the top type into the unfolded top type), its tuple field is checked non-empty, its values or
fetched elements become a type with only a dynamic part (`dynamic/1`, unfolding nodes: `g_dyn_canonGT`), and that type
is united with the values or elements of the static part by `opt_union/2` (`g_dyn_unionGT` over `ggR_opt_union`, one
level up of the fold; a node on the right unfolds and aligns, `opt_union_dyn_node`). The bounds of the result are then
the operation on the bounds of the input.

* Setup: `group_fold_setup` (lookup-congruent levels and `unfA`); the levels are chosen once
  the inputs are known gradual types of the group (`gg_of_gradual` at some call depth), from the literals of both parts
  (`vals_levels`, `fetch_levels`).
* Static parts: `g_proc_vals` (`process_tuples_values/1`), `g_fetch_static` (`tuple_fetch_static/2` on the top type or
  any static map, `static_fetch_anyL` for empty fields), `g_static_bounds` (bounds of static results, nodes unfolded).
* Gradual inputs: `g_vals_grad`/`g_fetch_grad` (the result and its bounds), `g_vals_run`/`g_fetch_run` (when the result
  is `:badtuple` or an element), `g_values_any`.
* Laws: `g_values_upper`, `g_values_lower`, `g_values_precise`, `g_fetch_upper`, `g_fetch_lower`, `g_fetch_precise`. -/

/-! Optimized unions of a gradual map with a node: the node unfolds, and is aligned as a static map. -/

/-- `opt_union/3` of a map with a dynamic part and a node unfolding to a static map `A`: the union with `A` aligned. -/
theorem opt_union_dyn_node (d : Dispatcher) {Xa A : List (Term × Term)} {c : Term}
    (hXa : mapLookup Xa (.atom "dynamic") = some c) (sA : mapLookup A (.atom "dynamic") = none) {e : Term}
    (tr : IsTriple e) (uA : Unf d e A) (S : Term) :
    Elixir.Module.Types.Descr.«opt_union/3» d (.map Xa) e S =
      Elixir.Module.Types.Descr.«opt_union/3» d (.map Xa) (.map (alignT A)) S := by
  have nXa : Xa ≠ [] := by intro h; subst h; simp [mapLookup] at hXa
  have nA : alignT A ≠ [] := by simp [alignT, sA]
  rw [opt_union_run_grad d S nXa nA (Or.inl (by rw [hXa]; rfl))]
  have aX : alignT Xa = Xa := by simp [alignT, hXa]
  have aA : alignT (alignT A) = alignT A := by
    rw [alignT.eq_1 (alignT A), align_dyn A]
  rw [aX, aA]
  obtain ⟨x, y, z, rfl⟩ := tr
  have cm : Term.compare (Term.fuel (.tuple #[x, y, z]) (.map [])) (.tuple #[x, y, z]) (.map []) ≠ .eq := by
    rw [Term.compare_step]; simp [Compare.compareStep]
  have gt : getMapKeys [Term.atom "dynamic"] (.tuple #[x, y, z]) = [] := by simp [getMapKeys]
  rcases uA with ⟨e, -⟩ | e | ⟨-, r, rr, ⟨rfl, ta⟩ | rfl⟩
  · cases e
  · cases e
  · unfold Elixir.Module.Types.Descr.«opt_union/3»
    simp [getMapKeys_single, Erlang.erlang.«==/2», hXa, sA, rr, unfold_term, ta, Erlang.maps.«put/3», alignT, cm,
      mapPut_of_lookup_none sA, nXa]
  · unfold Elixir.Module.Types.Descr.«opt_union/3»
    simp [getMapKeys_single, Erlang.erlang.«==/2», hXa, sA, rr, unfold_map, Erlang.maps.«put/3», alignT, cm,
      mapPut_of_lookup_none sA, nXa]

/-! `process_tuples_values/1` on a tuple field of a group. -/

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty : Term → Prop} {K Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ i, i < M → OptUAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [])
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
include pl sp mono fT fN inF sub ops lift

/-- `process_tuples_values/1` on a tuple field of a group: the values in its tuples, in a level of the fold, once the
levels cover its literals. -/
theorem g_proc_vals {b : Term} (fb : TField (TDA Nd L N n) b)
    (hM : ∀ P, (∀ m, K₀ + K₀ + 13 ≤ m → Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_no_negations/1» (D m) b =
      .ok (Term.list P)) → vcost P ≤ M)
    {m : Nat} (hm : K₀ + K₀ + K + Kl + 17 ≤ m) :
    ∃ r, F M r ∧ Elixir.Module.Types.Descr.«process_tuples_values/1» (D m) b = .ok r ∧
      ∀ y, TDen Nd Ty r y ↔ ∃ u, denTF (TDA Nd L N n) (GDen Nd L N (n + 1)) b u = Bool.true ∧ y ∈ u := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  have pk := pl.pk
  obtain ⟨P, rP, tP, sP⟩ := g_pieces pl fb
  have cP := hM P rP
  have tdaE : ∀ {e}, TDA Nd L N n e → TDA Nd L N (n + 1) e := fun h => tda_mono (Nat.le_succ n) h
  have ops' : ∀ i, i < M → OptUAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) (K + Kl) [] :=
    fun i hi => ⟨fun ha hb => (let ⟨c, hc, run, sem⟩ := (ops i hi).opt_unionU ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩)⟩
  obtain ⟨r, hr, rr, sr⟩ := values_piecesL (F := F) (M := M) (E := TDA Nd L N n) mono ops'
    (fun h => inF (tdaE h)) fN fT (fun w h => by rw [gdw_map_iff sp.gc] at h; simp [mapLookup, dn_none] at h)
    (fun w => (tyBase sp.gc).den_term w)
    (fun {a} ha => ⟨_, fun m hm => g_empty1T sp (sub (inF (tdaE ha))) (by omega),
      by simp only [bp_true]⟩)
    (n := k + 2) (by omega) P tP cP
  refine ⟨r, lvl_le mono cP hr, ?_, fun y => ?_⟩
  · simp [Elixir.Module.Types.Descr.«process_tuples_values/1», rP (k + 4) (by omega), rr]
  · refine (sr y).trans ?_
    refine (exists_congr fun p => and_congr_right fun mp =>
      (pieceVal_congr (tP p mp) (fun e he w => (lift (tdaE he) w).symm) y)).trans ?_
    exact piece_vals tP sP y

end

/-! The tuple fields `tuple_values/1` and `tuple_fetch/2` read from the parts of a gradual type. -/

/-- The tuple field of a static map, or the empty BDD. -/
def tupFG (X : List (Term × Term)) : Term := (mapLookup X (.atom "tuple")).getD (.atom "bdd_bot")

/-- The tuple field of an unfolded dynamic part: the top tuple literal for the top type. -/
def dynTupF : Term → Term
  | .map B => tupFG B
  | _ => .tuple #[.integer 61102469, .atom "open", .nil]


/-! Static types of the fold levels, their bounds, and the literal bounds of the fold. -/

section
variable {Nd L : List Term} {N n K₀ : Nat} (pk : GPkg Nd L N (n + 1) K₀)
  {Fn Ty : Term → Prop} {K : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  (unf : ∀ {a} {A : List (Term × Term)}, TDA Nd L N (n + 1) a → (∀ m, 3 ≤ m → Unf (D m) a A) →
    TDA Nd L N (n + 1) (.map A))
  (tyA : ∀ {x}, TDA Nd L N (n + 1) x → Ty x)
include pk sp lift unf tyA

/-- The bounds of a static type of the class: itself, or the unfolding of a node, a type of the class with the same
values. -/
theorem g_static_bounds {e : Term} (he : Ty e) (m : Nat) :
    ∃ c, Ty c ∧ (∀ w, TDen Nd Ty c w ↔ TDen Nd Ty e w) ∧ (c = .atom "term" ∨ ∃ C, c = .map C ∧
      mapLookup C (.atom "dynamic") = none) ∧
      Elixir.Module.Types.Descr.«upper_bound/1» (D (m + 3)) e = .ok c ∧
      Elixir.Module.Types.Descr.«lower_bound/1» (D (m + 3)) e = .ok c := by
  rcases sp.gc.cases he with rfl | mn | ⟨R, rfl, -⟩
  · exact ⟨_, he, fun _ => Iff.rfl, Or.inl rfl, upper_bound_run (Or.inl rfl), lower_bound_run (Or.inl rfl)⟩
  · have tn : TDA Nd L N (n + 1) e := pk.gc.node _ mn
    obtain ⟨q₁, q₂, q₃, rfl⟩ := sp.gc.shape _ mn
    obtain ⟨A, uA, -, sem⟩ := eld_unf pk.gc tn (by intro h; cases h)
    have tA := unf tn uA
    have sA := (g_descr pk tA).static
    obtain ⟨ub, lb, -⟩ := bounds_node (D (m + 3)) ⟨_, _, _, rfl⟩ (uA _ (by omega)) sA
    exact ⟨_, tyA tA, fun w => by rw [← lift tA, ← lift tn]; exact (sem w).symm, Or.inr ⟨A, rfl, sA⟩, ub, lb⟩
  · have sR := g_staticT sp he R rfl
    exact ⟨_, he, fun _ => Iff.rfl, Or.inr ⟨R, rfl, sR⟩, by rw [upper_bound_run (Or.inr ⟨R, rfl, fun Dy h => by
      rw [sR] at h; cases h⟩), upper_static sR], by rw [lower_bound_run (Or.inr ⟨R, rfl⟩), lower_static sR]⟩

end

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
include pl

/-- The literals without negations of a tuple field bound the levels its values climb. -/
theorem pieces_bound {b : Term} (fb : TField (TDA Nd L N n) b) :
    ∃ M, ∀ P, (∀ m, K₀ + K₀ + 13 ≤ m →
      Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_no_negations/1» (D m) b = .ok (Term.list P)) → vcost P ≤ M := by
  obtain ⟨P₀, r₀, -, -⟩ := g_pieces pl fb
  refine ⟨vcost P₀, fun P r => ?_⟩
  have e := (r₀ (K₀ + K₀ + 13) (Nat.le_refl _)).symm.trans (r (K₀ + K₀ + 13) (Nat.le_refl _))
  rw [list_inj (Except.ok.inj e)]
  exact Nat.le_refl _

/-- The tuple field of a static map of a group. -/
theorem tupFG_field {Y : List (Term × Term)} (hY : TDA Nd L N (n + 1) (.map Y)) : TField (TDA Nd L N n) (tupFG Y) := by
  have sY : DescrT Nd L N n Y := tda_succ_fields pl.pk.gc.shape hY
  cases hb : mapLookup Y (.atom "tuple") with
  | none => simp only [tupFG, hb, Option.getD_none]; exact Or.inr Bdd.bot
  | some b => simpa [tupFG, hb] using fieldC_tuple (sY.fields "tuple" b hb)

/-- The tuple field of an unfolded dynamic part of a group. -/
theorem dynTupF_field {Dy : Term} (hD : TDA Nd L N (n + 1) Dy) (sh : Dy = .atom "term" ∨ ∃ B, Dy = .map B) :
    TField (TDA Nd L N n) (dynTupF Dy) := by
  rcases sh with rfl | ⟨B, rfl⟩
  · exact Or.inl ⟨_, rfl⟩
  · exact tupFG_field pl hD

/-- The parts of a gradual map type of a group. -/
theorem gg_parts {X : List (Term × Term)} (gX : GG Nd L N (n + 1) (.map X)) :
    TDA Nd L N (n + 1) (.map (rmDyn X)) ∧ ∀ Dy, mapLookup X (.atom "dynamic") = some Dy →
      TDA Nd L N (n + 1) Dy ∧ (Dy = .atom "term" ∨ ∃ B, Dy = .map B) := by
  rcases gX with ⟨h, -⟩ | ⟨X', Dy', e, hD', tS, tD, -, -, sh⟩
  · have sX := (g_descr pl.pk h).static
    rw [rmDyn_static sX]
    exact ⟨h, fun Dy e => by rw [sX] at e; cases e⟩
  · cases e
    exact ⟨tS, fun Dy e => by rw [hD'] at e; cases e; exact ⟨tD, sh⟩⟩

end

/-! Optimized unions of gradual types over a class give one type at every call depth from a bound on: the calls on the
static keys are those of the union of the static parts, and the call on the dynamic key those of the union of the
upper bounds, each fixed from a bound on (`opt_unionU`), so the merges agree (`merge_detGO`). -/

/-- Optimized unions of maps with a dynamic part give the same map at two call depths whose calls on the shared keys of
the aligned maps agree. -/
theorem opt_union_grad_congrU {X Y : List (Term × Term)} (nX : X ≠ []) (nY : Y ≠ [])
    (g : (mapLookup X (.atom "dynamic")).isSome ∨ (mapLookup Y (.atom "dynamic")).isSome) {k k' : Nat}
    (h : ∀ q x y, mapLookup (alignT X) q = some x → mapLookup (alignT Y) q = some y →
      Elixir.Module.Types.Descr.«opt_union/4» (D k) q x y (.map []) =
        Elixir.Module.Types.Descr.«opt_union/4» (D k') q x y (.map [])) :
    Elixir.Module.Types.Descr.«opt_union/3» (D (k + 1)) (.map X) (.map Y) (.map []) =
      Elixir.Module.Types.Descr.«opt_union/3» (D (k' + 1)) (.map X) (.map Y) (.map []) := by
  rw [opt_union_run_grad _ _ nX nY g, opt_union_run_grad _ _ nX nY g]
  refine merge_detGO ⟨_, _, _, _, rfl⟩ ⟨_, _, _, _, rfl⟩ fun e me v hv => ?_
  rw [show (Term.function false "Elixir.Module.Types.Descr" "-opt_union/3-anonymous-0-" 3 #[.map []]) =
    ouFGO (.map []) from rfl, ouF_callGO, ouF_callGO]
  exact h e.1 v e.2 hv (mapLookup_of_mem_mapEntries me)

/-- Unions of the dynamic parts of two maps give the same map at two call depths whose calls on the shared keys
agree. -/
theorem dyn_union_congrU {X Y : List (Term × Term)} {k k' : Nat}
    (h : ∀ q x y, mapLookup X q = some x → mapLookup Y q = some y →
      Elixir.Module.Types.Descr.«opt_union/4» (D k) q x y (.map []) =
        Elixir.Module.Types.Descr.«opt_union/4» (D k') q x y (.map [])) :
    Elixir.Module.Types.Descr.«dynamic_union/3» (D (k + 1)) (.map X) (.map Y) (ouDGO (.map [])) =
      Elixir.Module.Types.Descr.«dynamic_union/3» (D (k' + 1)) (.map X) (.map Y) (ouDGO (.map [])) := by
  rw [dyn_union_maps, dyn_union_maps]
  refine merge_detGO ⟨_, _, _, _, rfl⟩ ⟨_, _, _, _, rfl⟩ fun e me v hv => ?_
  rw [ouD_callGO, ouD_callGO]
  exact h e.1 v e.2 hv (mapLookup_of_mem_mapEntries me)

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
  {E R : Term → Prop} {Ke : Nat} (eR : ∀ {a}, E a → R a) (rT : ∀ {a}, R a → Ty a)
  (oa : OptAt E E R GW (gdw Ty Nd nodeExp) Ke [])
  (rcong : ∀ {A B : List (Term × Term)}, R (.map B) → (∀ q, mapLookup A q = mapLookup B q) → R (.map A))
  (rt : R (.atom "term"))
include sp eR rT oa

/-- The calls of `opt_union/4` on the shared keys of static maps of `E` give one value from a bound on: the value the
union of the maps holds there. -/
theorem static_callsU {A B : List (Term × Term)} (hA : E (.map A)) (hB : E (.map B))
    (sA : mapLookup A (.atom "dynamic") = none) (sB : mapLookup B (.atom "dynamic") = none)
    {q x y : Term} (hx : mapLookup A q = some x) (hy : mapLookup B q = some y) :
    ∃ u, ∀ k, Ke ≤ k + 1 → Elixir.Module.Types.Descr.«opt_union/4» (D k) q x y (.map []) = .ok u := by
  have nA : A ≠ [] := by rintro rfl; simp [mapLookup] at hx
  have nB : B ≠ [] := by rintro rfl; simp [mapLookup] at hy
  obtain ⟨c, -, run, -⟩ := oa.opt_unionU hA hB
  have at_k : ∀ k, Ke ≤ k + 1 → ∃ u, Elixir.Module.Types.Descr.«opt_union/4» (D k) q x y (.map []) = .ok u ∧
      ∃ U, c = .map U ∧ mapLookup U q = some u := by
    intro k hk
    obtain ⟨Us, -, -, -, calls⟩ := static_unionT sp eR rT oa.toU hA hB sA sB hk
    obtain ⟨u, ru⟩ := calls q x y hx hy
    obtain ⟨U, rU, lU⟩ := merge_gen (D (k + 1)) "Elixir.Module.Types.Descr" "-opt_union/3-anonymous-0-" #[.map []]
      (fun q x y => Elixir.Module.Types.Descr.«opt_union/4» (D k) q x y (.map [])) (fun q x y => ouF_callGO k _ q x y)
      A B (keysT sp (rT <| eR hB)) calls
    have r := run (k + 1) hk
    rw [opt_union_static_runGO _ _ nA nB sA sB] at r
    exact ⟨u, ru, U, Except.ok.inj (r.symm.trans rU), (lU q).2.2 x y u hx hy ru⟩
  obtain ⟨u₀, -, U₀, e₀, l₀⟩ := at_k Ke (by omega)
  refine ⟨u₀, fun k hk => ?_⟩
  obtain ⟨u, r, U, e, l⟩ := at_k k hk
  rw [e₀] at e; cases e
  rw [l₀] at l; cases l
  exact r

/-- Optimized unions of gradual types over a class give the same result at every call depth from `Ke + 2` on. -/
theorem ggR_opt_union_same {a b : Term} (ga : GGT Nd Ty a) (gb : GGT Nd Ty b) (ela : E (lower a))
    (eua : E (upper a)) (elb : E (lower b)) (eub : E (upper b)) {m : Nat} (hm : Ke + 2 ≤ m) :
    Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map []) =
      Elixir.Module.Types.Descr.«opt_union/3» (D (Ke + 2)) a b (.map []) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rcases ga.shape with rfl | ⟨X, rfl⟩
  · rw [opt_union_term_left, opt_union_term_left]
  rcases gb.shape with rfl | ⟨Y, rfl⟩
  · rw [opt_union_term_r, opt_union_term_r]
  by_cases nX : X = []
  · subst nX; rw [opt_union_nil_l, opt_union_nil_l]
  by_cases nY : Y = []
  · subst nY; rw [opt_union_nil_r, opt_union_nil_r]
  by_cases st : mapLookup X (.atom "dynamic") = none ∧ mapLookup Y (.atom "dynamic") = none
  · have eX : E (.map X) := by rw [← lower_static st.1]; exact ela
    have eY : E (.map Y) := by rw [← lower_static st.2]; exact elb
    obtain ⟨c, -, run, -⟩ := oa.opt_unionU eX eY
    rw [run _ (by omega), run _ (by omega)]
  have g : (mapLookup X (.atom "dynamic")).isSome ∨ (mapLookup Y (.atom "dynamic")).isSome := by
    cases hX : mapLookup X (.atom "dynamic") <;> cases hY : mapLookup Y (.atom "dynamic") <;> simp_all
  have hlX : E (.map (rmDyn X)) := ela
  have hlY : E (.map (rmDyn Y)) := elb
  rw [show Ke + 2 = (Ke + 1) + 1 from rfl]
  refine opt_union_grad_congrU nX nY g fun q x y hx hy => ?_
  by_cases e : compareExact (fuel q (.atom "dynamic")) q (.atom "dynamic") = .eq
  · obtain rfl := (compareExact_eq_atom q _).mp e
    rw [align_dyn] at hx hy; cases hx; cases hy
    rw [opt_union_dyn, opt_union_dyn]
    rcases GGT.up_shape ga with hu | ⟨X', hu⟩
    · rw [hu, dyn_union_term_l, dyn_union_term_l]
    rcases GGT.up_shape gb with hv | ⟨Y', hv⟩
    · rw [hu, hv, dyn_union_term_r, dyn_union_term_r]
    rw [hu] at eua ⊢
    rw [hv] at eub ⊢
    have sX := g_staticT sp (rT <| eR eua) X' rfl
    have sY := g_staticT sp (rT <| eR eub) Y' rfl
    obtain ⟨k₁, rfl⟩ : ∃ k₁, k = k₁ + 1 := ⟨k - 1, by omega⟩
    rw [show Ke + 1 = Ke + 1 from rfl]
    obtain ⟨j, hj⟩ : ∃ j, Ke + 1 = j + 1 := ⟨Ke, rfl⟩
    rw [hj]
    refine dyn_union_congrU fun q x y hx hy => ?_
    obtain ⟨u, hu⟩ := static_callsU sp eR rT oa eua eub sX sY hx hy
    rw [hu k₁ (by omega), hu j (by omega)]
  · rw [align_lookup X e] at hx
    rw [align_lookup Y e] at hy
    obtain ⟨u, hu⟩ := static_callsU sp eR rT oa hlX hlY (rmDyn_staticGO X) (rmDyn_staticGO Y) hx hy
    rw [hu k (by omega), hu (Ke + 1) (by omega)]

include rcong rt in
/-- Optimized unions of gradual types over a class unite both bounds, one result at every call depth from `Ke + 2`
on. -/
theorem ggR_opt_unionU {a b : Term} (ga : GGT Nd Ty a) (gb : GGT Nd Ty b) (ela : E (lower a)) (eua : E (upper a))
    (elb : E (lower b)) (eub : E (upper b)) :
    ∃ c, (∀ m, Ke + 2 ≤ m → Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map []) = .ok c) ∧ GGT Nd Ty c ∧
      (R (lower c) ∧ R (upper c)) ∧
      (∀ w, TDen Nd Ty (lower c) w ↔ TDen Nd Ty (lower a) w ∨ TDen Nd Ty (lower b) w) ∧
      (∀ w, TDen Nd Ty (upper c) w ↔ TDen Nd Ty (upper a) w ∨ TDen Nd Ty (upper b) w) := by
  obtain ⟨c, rc, gc, rr, lo, up⟩ := ggR_opt_union sp eR rT oa.toU rcong rt ga gb ela eua elb eub (m := Ke + 2)
    (Nat.le_refl _)
  exact ⟨c, fun m hm => (ggR_opt_union_same sp eR rT oa ga gb ela eua elb eub hm).trans rc, gc, rr, lo, up⟩

end

/-! Results with only a dynamic part, united with a static one. -/

section
variable {Nd L : List Term} {N n K₀ : Nat} (pk : GPkg Nd L N (n + 1) K₀)
  {Fn Ty : Term → Prop} {K Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (cg : ∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A))
  (ops : ∀ i, i < M + 1 → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [])
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  (unf : ∀ {a} {A : List (Term × Term)}, TDA Nd L N (n + 1) a → (∀ m, 3 ≤ m → Unf (D m) a A) →
    TDA Nd L N (n + 1) (.map A))
include pk sp mono inF sub lift unf

/-- A type of a level of the fold holds the values of the top type or a static map of the same level: itself, or the
unfolding of a node. -/
theorem g_dyn_canonGT {e : Term} (he : F M e) :
    ∃ c, F M c ∧ (∀ y, TDen Nd Ty c y ↔ TDen Nd Ty e y) ∧
      (c = .atom "term" ∨ ∃ C, c = .map C ∧ mapLookup C (.atom "dynamic") = none) ∧
      (e = c ∨ ∃ x y z A, e = .tuple #[x, y, z] ∧ c = .map A ∧ mapLookup A (.atom "dynamic") = none ∧
        ∀ m, 3 ≤ m → Unf (D m) e A) := by
  rcases sp.gc.cases (sub he) with e | mn | ⟨R, e, -⟩
  · subst e; exact ⟨_, he, fun _ => Iff.rfl, Or.inl rfl, Or.inl rfl⟩
  · have tn : TDA Nd L N (n + 1) e := pk.gc.node _ mn
    obtain ⟨q₁, q₂, q₃, rfl⟩ := sp.gc.shape _ mn
    obtain ⟨A, uA, -, sem⟩ := eld_unf pk.gc tn (by intro h; cases h)
    have tA := unf tn uA
    have sA := (g_descr pk tA).static
    exact ⟨.map A, lvl_le mono (Nat.zero_le M) (inF tA), fun y => by rw [← lift tA, ← lift tn]; exact (sem y).symm,
      Or.inr ⟨A, rfl, sA⟩, Or.inr ⟨_, _, _, A, rfl, rfl, sA, uA⟩⟩
  · subst e
    exact ⟨_, he, fun _ => Iff.rfl, Or.inr ⟨R, rfl, g_staticT sp (sub he) R rfl⟩, Or.inl rfl⟩

include fT fN cg ops

/-- `opt_union/2` of a type with only a dynamic part `c₁` and a static type `r₂` of the top level of the fold: a
gradual type one level up, with `r₂` as lower bound and both as upper bound, one result at every call depth from a
bound on. -/
theorem g_dyn_unionGT {c₁ r₂ : Term} (hc₁ : F M c₁)
    (shc₁ : c₁ = .atom "term" ∨ ∃ C, c₁ = .map C ∧ mapLookup C (.atom "dynamic") = none) (hr₂ : F M r₂) :
    ∃ c, (∀ m, Kl + 3 ≤ m →
        Elixir.Module.Types.Descr.«opt_union/2» (D m) (.map [(.atom "dynamic", c₁)]) r₂ = .ok c) ∧ GGT Nd Ty c ∧
      F (M + 1) (lower c) ∧ F (M + 1) (upper c) ∧ (∀ y, TDen Nd Ty (lower c) y ↔ TDen Nd Ty r₂ y) ∧
      ∀ y, TDen Nd Ty (upper c) y ↔ TDen Nd Ty c₁ y ∨ TDen Nd Ty r₂ y := by
  have ga : GGT Nd Ty (.map [(.atom "dynamic", c₁)]) := by
    refine Or.inr ⟨_, c₁, rfl, by simp [mapLookup], ?_, sub hc₁, fun w h => ?_,
      shc₁.imp id fun ⟨C, e, _⟩ => ⟨C, e⟩⟩
    · rw [show rmDyn [(Term.atom "dynamic", c₁)] = [] by simp [rmDyn]]; exact sp.gc.ops.none
    · rw [show rmDyn [(Term.atom "dynamic", c₁)] = [] by simp [rmDyn]] at h; exact absurd h (gdw_none sp.gc w)
  have loA : lower (.map [(.atom "dynamic", c₁)]) = .map [] := by simp [lower, rmDyn]
  have upA : upper (.map [(.atom "dynamic", c₁)]) = c₁ := by simp [upper, mapLookup]
  obtain ⟨b₂, gb, lb, ub, elb, eub, eq⟩ : ∃ b₂, GGT Nd Ty b₂ ∧ (∀ y, TDen Nd Ty (lower b₂) y ↔ TDen Nd Ty r₂ y) ∧
      (∀ y, TDen Nd Ty (upper b₂) y ↔ TDen Nd Ty r₂ y) ∧ F M (lower b₂) ∧ F M (upper b₂) ∧ ∀ m, 3 ≤ m →
      Elixir.Module.Types.Descr.«opt_union/2» (D m) (.map [(.atom "dynamic", c₁)]) r₂ =
        Elixir.Module.Types.Descr.«opt_union/2» (D m) (.map [(.atom "dynamic", c₁)]) b₂ := by
    obtain ⟨c, hc, sc, shc, cases⟩ := g_dyn_canonGT pk sp mono inF sub lift unf hr₂
    rcases cases with rfl | ⟨x, y, z, A, rfl, rfl, sA, uA⟩
    · rcases shc with rfl | ⟨C, rfl, sC⟩
      · exact ⟨_, ggT_term sp, fun _ => Iff.rfl, fun _ => Iff.rfl, hc, hc, fun _ _ => rfl⟩
      · exact ⟨_, Or.inl ⟨sub hc, Or.inr ⟨C, rfl, sC⟩⟩, by rw [lower_static sC]; exact fun _ => Iff.rfl,
          by rw [upper_static sC]; exact fun _ => Iff.rfl, by rw [lower_static sC]; exact hc,
          by rw [upper_static sC]; exact hc, fun _ _ => rfl⟩
    · have eA : lower (.map (alignT A)) = .map A ∧ upper (.map (alignT A)) = .map A := by
        refine ⟨by simp only [lower, rmDyn_alignT, rmDyn_static sA], ?_⟩
        rw [upper_dyn (align_dyn A), upper_static sA]
      refine ⟨.map (alignT A), Or.inr ⟨_, .map A, rfl, by rw [align_dyn A, upper_static sA], ?_, sub hc,
        fun w h => ?_, Or.inr ⟨A, rfl⟩⟩, by rw [eA.1]; exact sc, by rw [eA.2]; exact sc,
        by rw [eA.1]; exact hc, by rw [eA.2]; exact hc, fun m hm => ?_⟩
      · rw [rmDyn_alignT, rmDyn_static sA]; exact sub hc
      · rwa [rmDyn_alignT, rmDyn_static sA] at h
      · simp only [Elixir.Module.Types.Descr.«opt_union/2»]
        exact opt_union_dyn_node (D m) (c := c₁) (by simp [mapLookup]) sA ⟨_, _, _, rfl⟩ (uA m hm) _
  obtain ⟨c, rc, gc, ⟨lc, uc⟩, lo, up⟩ := ggR_opt_unionU sp mono sub (ops M (by omega)) (cg (M + 1)) (fT (M + 1))
    ga gb (by rw [loA]; exact fN M) (by rw [upA]; exact hc₁) elb eub
  refine ⟨c, fun m hm => by rw [eq m (by omega)]; simpa [Elixir.Module.Types.Descr.«opt_union/2»] using rc m (by omega),
    gc, lc, uc, fun y => ?_, fun y => ?_⟩
  · rw [lo y, loA, lb y]
    exact ⟨fun h => h.resolve_left (gdw_none sp.gc y), Or.inr⟩
  · rw [up y, upA, ub y]

end

/-! `tuple_values/1` on the gradual types of a group. -/

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty : Term → Prop} {K Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (cg : ∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A))
  (ops : ∀ i, i < M + 1 → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [])
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  (unf : ∀ {a} {A : List (Term × Term)}, TDA Nd L N (n + 1) a → (∀ m, 3 ≤ m → Unf (D m) a A) →
    TDA Nd L N (n + 1) (.map A))
include pl sp mono fT fN inF sub cg ops lift unf

/-- `tuple_values/1` on a gradual type of a group, when it gives a type: a gradual type over the class whose bounds
are one level up of the fold, its lower bound holding the values in the tuples of the static part, and its upper bound
those in the tuples of the dynamic part. -/
theorem g_vals_grad {X : List (Term × Term)} (gX : GG Nd L N (n + 1) (.map X)) {Dy : Term}
    (hD : mapLookup X (.atom "dynamic") = some Dy)
    (hM : ∀ b ∈ [tupFG (rmDyn X), dynTupF Dy], ∀ P, (∀ m, K₀ + K₀ + 13 ≤ m →
      Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_no_negations/1» (D m) b = .ok (Term.list P)) → vcost P ≤ M)
    {m : Nat} (hm : K₀ + K₀ + K + Kl + 20 ≤ m) {r : Term}
    (run : Elixir.Module.Types.Descr.«tuple_values/1» (D m) (.map X) = .ok r) (nb : r ≠ .atom "badtuple") :
    GGT Nd Ty r ∧ F (M + 1) (lower r) ∧ F (M + 1) (upper r) ∧
      (∀ y, TDen Nd Ty (lower r) y ↔ ∃ u, GDen Nd L N (n + 1) (.map (rmDyn X)) (gwTup u) ∧ y ∈ u) ∧
      ∀ y, TDen Nd Ty (upper r) y ↔ ∃ u, GDen Nd L N (n + 1) Dy (gwTup u) ∧ y ∈ u := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have pk := pl.pk
  obtain ⟨tS, tDy, inc, shD⟩ : TDA Nd L N (n + 1) (.map (rmDyn X)) ∧ TDA Nd L N (n + 1) Dy ∧
      GSub Nd L N (n + 1) (.map (rmDyn X)) Dy ∧ (Dy = .atom "term" ∨ ∃ B, Dy = .map B) := by
    rcases gX with ⟨-, h | ⟨A, e, sA⟩⟩ | ⟨X', Dy', e, hD', tS, tD, inc, -, sh⟩
    · cases h
    · cases e; rw [sA] at hD; cases hD
    · cases e; rw [hD] at hD'; cases hD'; exact ⟨tS, tD, inc, sh⟩
  have sS : DescrT Nd L N n (rmDyn X) := tda_succ_fields pk.gc.shape tS
  have hS := tda_hashD tS
  have tR : TDA Nd L N (n + 1) (.map (rmT (rmDyn X))) := tda_map (descrC_rmT sS) (hashD_rmT hS)
  have rto := g_empty1 pk tR (m := k + 3) (by omega)
  -- The values of the static part.
  obtain ⟨get₂, fb₂, sb₂⟩ : Elixir.Map.«get/3» (.map (rmDyn X)) (.atom "tuple") (.atom "bdd_bot") =
        .ok (tupFG (rmDyn X)) ∧ TField (TDA Nd L N n) (tupFG (rmDyn X)) ∧
      ∀ u, GDen Nd L N (n + 1) (.map (rmDyn X)) (gwTup u) ↔
        denTF (TDA Nd L N n) (GDen Nd L N (n + 1)) (tupFG (rmDyn X)) u = Bool.true := by
    cases hb : mapLookup (rmDyn X) (.atom "tuple") with
    | none =>
      refine ⟨by simp [Elixir.Map.«get/3», getMapKeys_single, hb, tupFG, pure, Except.pure], ?_, fun u => ?_⟩
      · simp only [tupFG, hb, Option.getD_none]; exact Or.inr Bdd.bot
      · simp only [tupFG, hb, Option.getD_none]
        rw [denTF_bdd Bdd.bot u]
        exact ⟨fun h => absurd h (gden_tup_none pl hb u), fun h => by simp at h⟩
    | some b₂ =>
      have fb : TField (TDA Nd L N n) b₂ := fieldC_tuple (sS.fields "tuple" b₂ hb)
      refine ⟨by simp [Elixir.Map.«get/3», getMapKeys_single, hb, tupFG, pure, Except.pure], by simpa [tupFG, hb] using fb,
        fun u => by simpa [tupFG, hb] using gden_tup pk hb fb u⟩
  obtain ⟨r₂, hr₂, rr₂, sr₂⟩ := g_proc_vals pl sp mono fT fN inF sub (fun i hi => (ops i (by omega)).toU) lift fb₂
    (hM _ (by simp)) (m := k + 3) (by omega)
  have ne : Erlang.erlang.«==/2» (.map X) (.map []) = .ok (.atom "false") := by
    have : X ≠ [] := by intro h; subst h; simp [mapLookup] at hD
    simp [Erlang.erlang.«==/2»]; intro h; exact this (by cases X <;> simp_all)
  rw [Elixir.Module.Types.Descr.«tuple_values/1».eq_def] at run
  simp [ne, Erlang.maps.«take/2», hD, Elixir.Module.Types.Descr.«tuple_only?/1», Erlang.maps.«remove/2»] at run
  simp only [filter_tdyn, filter_dyn, rto] at run
  by_cases to : ∀ w, ¬GDen Nd L N (n + 1) (.map (rmT (rmDyn X))) w
  rotate_left
  · rw [bp_false.mpr to] at run
    simp [boolAtom, Lynx.Except.andAlso, Elixir.Module.Types.Descr.«-tuple_values/1-fun-0-/1», pure, Except.pure] at run
    exact absurd run.symm nb
  rw [bp_true.mpr to] at run
  simp only [get₂, rr₂, Lynx.Except.ok_bind] at run
  have hMd := hM (dynTupF Dy) (by simp)
  -- The tuple field of the dynamic part.
  rcases shD with rfl | ⟨B, rfl⟩
  case' inl =>
    obtain ⟨T, hT, hTt⟩ : ∃ T, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) ∧
        mapLookup T (.atom "tuple") = some (.tuple #[.integer 61102469, .atom "open", .nil]) :=
      ⟨_, rfl, by simp [mapLookup]⟩
    have tT := pk.tyT T hT
    have fb : TField (TDA Nd L N n) (.tuple #[.integer 61102469, .atom "open", .nil]) := Or.inl ⟨_, rfl⟩
    have sb : ∀ u, GDen Nd L N (n + 1) (.atom "term") (gwTup u) ↔
        denTF (TDA Nd L N n) (GDen Nd L N (n + 1)) (.tuple #[.integer 61102469, .atom "open", .nil]) u = Bool.true :=
      fun u => by rw [denTF_top]; simp only [iff_true]; exact (tyBase pk.gc).den_term _
    have tB : TDA Nd L N (n + 1) (.map [(.atom "tuple", .tuple #[.integer 61102469, .atom "open", .nil])]) :=
      tda_map (descrC_put descrC_nil fb) (hashD_single_tuple (tda_hashD tT) hTt)
    have hMb := hMd
    simp only [dynTupF] at hMb
    simp [boolAtom, Lynx.Except.andAlso, Elixir.Module.Types.Descr.«descr_key?/2», hT, getMapKeys_single, hTt] at run
    generalize (Term.tuple #[.integer 61102469, .atom "open", .nil]) = b at run fb sb hMb tB
  case' inr =>
    obtain ⟨b, hk⟩ : ∃ b, mapLookup B (.atom "tuple") = some b := by
      cases hk : mapLookup B (.atom "tuple") with
      | none =>
        simp [boolAtom, Lynx.Except.andAlso, Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2»,
          any_key, hk, Elixir.Module.Types.Descr.«-tuple_values/1-fun-0-/1», pure, Except.pure] at run
        exact absurd run.symm nb
      | some b => exact ⟨b, rfl⟩
    have sB : DescrT Nd L N n B := tda_succ_fields pk.gc.shape tDy
    have fb : TField (TDA Nd L N n) b := fieldC_tuple (sB.fields "tuple" b hk)
    have sb : ∀ u, GDen Nd L N (n + 1) (.map B) (gwTup u) ↔
        denTF (TDA Nd L N n) (GDen Nd L N (n + 1)) b u = Bool.true := fun u => gden_tup pk hk fb u
    have hMb : ∀ P, (∀ m, K₀ + K₀ + 13 ≤ m →
        Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_no_negations/1» (D m) b = .ok (Term.list P)) → vcost P ≤ M := by
      simpa [dynTupF, tupFG, hk] using hMd
    have tB : TDA Nd L N (n + 1) (.map [(.atom "tuple", b)]) :=
      tda_map (descrC_put descrC_nil fb) (hashD_single_tuple (tda_hashD tDy) hk)
    simp [boolAtom, Lynx.Except.andAlso, Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2»,
      any_key, hk, getMapKeys_single] at run
  all_goals
    obtain ⟨eb, reb⟩ : ∃ eb : Bool, Elixir.Module.Types.Descr.«tuple_empty?/2» (D (k + 3)) b (.map []) =
        .ok (boolAtom eb) :=
      ⟨_, tuple_empty_of_single (by rw [← empty_map_seen]; exact g_empty1 pk tB (m := k + 3) (by omega))⟩
    simp only [reb, Lynx.Except.ok_bind] at run
    cases eb
    case true =>
      simp [boolAtom, Elixir.Module.Types.Descr.«-tuple_values/1-fun-0-/1», pure, Except.pure] at run
      exact absurd run.symm nb
    obtain ⟨r₁, hr₁, rr₁, sr₁⟩ := g_proc_vals pl sp mono fT fN inF sub (fun i hi => (ops i (by omega)).toU) lift fb
      hMb (m := k + 3) (by omega)
    simp only [boolAtom, Bool.false_eq_true, ite_false, rr₁, Lynx.Except.ok_bind] at run
    -- The values of the dynamic part, as a type with only a dynamic part, united with those of the static part.
    obtain ⟨c₁, hc₁, sc₁, shc₁, cases₁⟩ := g_dyn_canonGT pk sp mono inF sub lift unf hr₁
    obtain ⟨c, rc, gc, lc, uc, lo, up⟩ := g_dyn_unionGT pk sp mono fT fN inF sub cg ops lift unf hc₁ shc₁ hr₂

    have rc := rc (k + 3) (by omega)
    have e : (Except.ok c : Except Exception Term) = Except.ok r := by
      rcases cases₁ with rfl | ⟨x, y, z, A, rfl, rfl, sA, uA⟩
      · rcases shc₁ with rfl | ⟨Z, rfl, sZ⟩
        · simpa [getMapKeys, rc] using run
        · simpa [getMapKeys_single, sZ, rc] using run
      · have gt : getMapKeys [Term.atom "dynamic"] (.tuple #[x, y, z]) = [] := by simp [getMapKeys]
        have dY : Elixir.Module.Types.Descr.«dynamic/1» (D (k + 3)) (.map A) =
            .ok (.map [(.atom "dynamic", .map A)]) := by
          unfold Elixir.Module.Types.Descr.«dynamic/1»; simp [getMapKeys_single, sA]
        rcases uA (k + 3) (by omega) with ⟨e, -⟩ | e | ⟨-, r', rr, ⟨rfl, ta⟩ | rfl⟩
        · cases e
        · cases e
        · simpa [gt, rr, unfold_term, ta, dY, rc] using run
        · simpa [gt, rr, unfold_map, dY, rc] using run
    cases e
    refine ⟨gc, lc, uc, fun y => ?_, fun y => ?_⟩
    · rw [lo y, sr₂ y]
      exact exists_congr fun u => and_congr_left fun _ => (sb₂ u).symm
    · rw [up y, sc₁ y, sr₁ y, sr₂ y]
      constructor
      · rintro (⟨u, hu, my⟩ | ⟨u, hu, my⟩)
        · exact ⟨u, (sb u).mpr hu, my⟩
        · exact ⟨u, inc _ ((sb₂ u).mpr hu), my⟩
      · rintro ⟨u, hu, my⟩; exact Or.inl ⟨u, (sb u).mp hu, my⟩

end

/-! The gradual laws of `tuple_values/1`, for any recursive node. -/

/-- The literal bound of a static map of a group, as `g_values` takes it. -/
theorem values_hP {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀) {X : List (Term × Term)} {M : Nat}
    (hX : TDA Nd L N (n + 1) (.map X))
    (hM : ∀ P, (∀ m, K₀ + K₀ + 13 ≤ m →
      Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_no_negations/1» (D m) (tupFG X) = .ok (Term.list P)) → vcost P ≤ M) :
    ∀ b, mapLookup X (.atom "tuple") = some b → ∃ P,
      (∀ m, K₀ + K₀ + 13 ≤ m → Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_no_negations/1» (D m) b =
        .ok (Term.list P)) ∧ (∀ p ∈ P, Piece (TDA Nd L N n) p) ∧
      (∀ u, (∃ p ∈ P, PieceIn (GDen Nd L N (n + 1)) p u) ↔
        denTF (TDA Nd L N n) (GDen Nd L N (n + 1)) b u = Bool.true) ∧ vcost P ≤ M := by
  intro b hb
  have fb := tupFG_field pl hX
  simp only [tupFG, hb, Option.getD_some] at fb hM
  obtain ⟨P, rP, tP, sP⟩ := g_pieces pl fb
  exact ⟨P, rP, tP, sP, hM P rP⟩

/-- The bound of the levels the values of both parts of a gradual map type of a group climb. -/
theorem vals_levels {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀) {X : List (Term × Term)}
    (gX : GG Nd L N (n + 1) (.map X)) :
    ∃ M, (∀ P, (∀ m, K₀ + K₀ + 13 ≤ m →
      Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_no_negations/1» (D m) (tupFG (rmDyn X)) = .ok (Term.list P)) →
        vcost P ≤ M) ∧
      ∀ Dy, mapLookup X (.atom "dynamic") = some Dy → ∀ P, (∀ m, K₀ + K₀ + 13 ≤ m →
        Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_no_negations/1» (D m) (dynTupF Dy) = .ok (Term.list P)) →
          vcost P ≤ M := by
  obtain ⟨tS, tD⟩ := gg_parts pl gX
  obtain ⟨Ms, hMs⟩ := pieces_bound pl (tupFG_field pl tS)
  cases hD : mapLookup X (.atom "dynamic") with
  | none => exact ⟨Ms, hMs, fun Dy h => by cases h⟩
  | some Dy =>
    obtain ⟨Md, hMd⟩ := pieces_bound pl (dynTupF_field pl (tD Dy hD).1 (tD Dy hD).2)
    refine ⟨Ms + Md, fun P r => by have := hMs P r; omega, fun Dy' e P r => ?_⟩
    cases e
    have := hMd P r; omega

/-- On a gradual type of tuples of a group, the upper bound of the values is the values of the upper bound. -/
theorem g_values_upper {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple : Term} (ct : Canonical tuple) :
    ∃ B, ∀ m, B ≤ m →
      «arrows_gradual?/2» (D m) tuple (.tuple #[.integer n, node]) = .ok (.atom "true") →
      (∃ r, Elixir.Module.Types.Descr.«tuple_values/1» (D m) tuple = .ok r ∧ r ≠ .atom "badtuple") →
      (∃ u r₂, Elixir.Module.Types.Descr.«upper_bound/1» (D m) tuple = .ok u ∧
        Elixir.Module.Types.Descr.«tuple_values/1» (D m) u = .ok r₂ ∧ r₂ ≠ .atom "badtuple") →
      ∃ r ur u r₂, Elixir.Module.Types.Descr.«tuple_values/1» (D m) tuple = .ok r ∧
        Elixir.Module.Types.Descr.«upper_bound/1» (D m) r = .ok ur ∧
        Elixir.Module.Types.Descr.«upper_bound/1» (D m) tuple = .ok u ∧
        Elixir.Module.Types.Descr.«tuple_values/1» (D m) u = .ok r₂ ∧
        Elixir.Module.Types.Descr.«equal?/2» (D m) ur r₂ = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_fold_setup cn rn [tuple]
  obtain ⟨K₀, pl⟩ := pkL n
  have pk := pl.pk
  by_cases ex : ∃ m₀, K₀ ≤ m₀ ∧ «arrows_gradual?/2» (D m₀) tuple (.tuple #[.integer n, node]) = .ok (.atom "true")
  rotate_left
  · exact ⟨K₀, fun m hm h => absurd ⟨m, hm, h⟩ ex⟩
  obtain ⟨m₀, hm₀, h₀⟩ := ex
  have gT := gg_of_gradual cn mt n pk hm₀ h₀ ct (hx _ (by simp))
  rcases gT.shape with rfl | ⟨X, rfl⟩
  · refine ⟨0, fun m _ _ ⟨r, run, nb⟩ => absurd ?_ nb⟩
    simp [Elixir.Module.Types.Descr.«tuple_values/1», pure, Except.pure] at run
    exact run.symm
  obtain ⟨tS, tD⟩ := gg_parts pl gT
  obtain ⟨M, hMs, hMd⟩ := vals_levels pl gT
  obtain ⟨K, -, Kl, Fn, Ty, -, F, sp, -, -, -, -, mono, fT, fN, inF, sub, cg, ops, lift⟩ := lev (n + 1) (M + 1)
  have tyA : ∀ {x}, TDA Nd L N (n + 1) x → Ty x := fun h => sub (inF h)
  have opsU : ∀ i, i < M → OptUAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [] :=
    fun i hi => (ops i (by omega)).toU
  refine ⟨K₀ + K₀ + K + Kl + 20, fun m hm _ ⟨r, run, nb⟩ ⟨u, r₂, ru, run₂, nb₂⟩ => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  obtain ⟨gX, -, -⟩ := gg_liftGO (fun h => ⟨tyA h, lift h⟩) gT
  have ubX := GGT.ubGN gX
  rw [upper_bound_run ubX] at ru
  cases ru
  cases hD : mapLookup X (.atom "dynamic") with
  | none =>
    have uX : upper (.map X) = .map X := upper_static hD
    rw [uX, run] at run₂
    cases run₂
    have tX : TDA Nd L N (n + 1) (.map X) := by rw [← rmDyn_static hD]; exact tS
    obtain ⟨res, run', ⟨rfl, -⟩ | ⟨-, hres, -⟩⟩ := g_values pl sp mono fT fN inF sub opsU lift tX hD
      (values_hP pl tX (by rw [← rmDyn_static hD]; exact hMs)) (m := k + 3) (by omega)
    · rw [run] at run'; cases run'; exact absurd rfl nb
    rw [run] at run'; cases run'
    obtain ⟨c, tc, sc, -, ub, -⟩ := g_static_bounds pk sp lift unf tyA (sub hres) k
    exact ⟨_, c, _, _, run, ub, by rw [upper_bound_run ubX, uX], by simpa [uX] using run,
      gT_eq_true sp tc (sub hres) (by omega) sc⟩
  | some Dy =>
    obtain ⟨gR, -, uR, -, sU⟩ := g_vals_grad pl sp mono fT fN inF sub cg ops lift unf gT hD
      (fun b mb => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at mb
        rcases mb with rfl | rfl
        · exact hMs
        · exact hMd Dy hD) (m := k + 3) (by omega) run nb
    have eU : upper (.map X) = Dy := upper_dyn hD
    rw [eU] at run₂
    obtain ⟨tDy, shDy⟩ := tD Dy hD
    rcases shDy with rfl | ⟨B, rfl⟩
    · simp [Elixir.Module.Types.Descr.«tuple_values/1», pure, Except.pure] at run₂
      exact absurd run₂.symm nb₂
    have sB := (g_descr pk tDy).static
    obtain ⟨res, run', ⟨rfl, -⟩ | ⟨-, hres, P, tP, sP, sr⟩⟩ := g_values pl sp mono fT fN inF sub opsU lift tDy sB
      (values_hP pl tDy (by simpa [dynTupF] using hMd _ hD)) (m := k + 3) (by omega)
    · rw [run₂] at run'; cases run'; exact absurd rfl nb₂
    rw [run₂] at run'; cases run'
    refine ⟨_, _, _, _, run, upper_bound_run (GGT.ubGN gR), by rw [upper_bound_run ubX, eU], run₂,
      gT_eq_true sp (sub uR) (sub hres) (by omega) fun y => (sU y).trans ?_⟩
    exact ((sr y).trans (piece_vals tP sP y)).symm

/-- On a gradual type of tuples of a group, the lower bound of the values is the values of the lower bound. -/
theorem g_values_lower {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple : Term} (ct : Canonical tuple) :
    ∃ B, ∀ m, B ≤ m →
      «arrows_gradual?/2» (D m) tuple (.tuple #[.integer n, node]) = .ok (.atom "true") →
      (∃ r, Elixir.Module.Types.Descr.«tuple_values/1» (D m) tuple = .ok r ∧ r ≠ .atom "badtuple") →
      (∃ u r₂, Elixir.Module.Types.Descr.«lower_bound/1» (D m) tuple = .ok u ∧
        Elixir.Module.Types.Descr.«tuple_values/1» (D m) u = .ok r₂ ∧ r₂ ≠ .atom "badtuple") →
      ∃ r lr u r₂, Elixir.Module.Types.Descr.«tuple_values/1» (D m) tuple = .ok r ∧
        Elixir.Module.Types.Descr.«lower_bound/1» (D m) r = .ok lr ∧
        Elixir.Module.Types.Descr.«lower_bound/1» (D m) tuple = .ok u ∧
        Elixir.Module.Types.Descr.«tuple_values/1» (D m) u = .ok r₂ ∧
        Elixir.Module.Types.Descr.«equal?/2» (D m) lr r₂ = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_fold_setup cn rn [tuple]
  obtain ⟨K₀, pl⟩ := pkL n
  have pk := pl.pk
  by_cases ex : ∃ m₀, K₀ ≤ m₀ ∧ «arrows_gradual?/2» (D m₀) tuple (.tuple #[.integer n, node]) = .ok (.atom "true")
  rotate_left
  · exact ⟨K₀, fun m hm h => absurd ⟨m, hm, h⟩ ex⟩
  obtain ⟨m₀, hm₀, h₀⟩ := ex
  have gT := gg_of_gradual cn mt n pk hm₀ h₀ ct (hx _ (by simp))
  rcases gT.shape with rfl | ⟨X, rfl⟩
  · refine ⟨0, fun m _ _ ⟨r, run, nb⟩ => absurd ?_ nb⟩
    simp [Elixir.Module.Types.Descr.«tuple_values/1», pure, Except.pure] at run
    exact run.symm
  obtain ⟨tS, tD⟩ := gg_parts pl gT
  obtain ⟨M, hMs, hMd⟩ := vals_levels pl gT
  obtain ⟨K, -, Kl, Fn, Ty, -, F, sp, -, -, -, -, mono, fT, fN, inF, sub, cg, ops, lift⟩ := lev (n + 1) (M + 1)
  have tyA : ∀ {x}, TDA Nd L N (n + 1) x → Ty x := fun h => sub (inF h)
  have opsU : ∀ i, i < M → OptUAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [] :=
    fun i hi => (ops i (by omega)).toU
  refine ⟨K₀ + K₀ + K + Kl + 20, fun m hm _ ⟨r, run, nb⟩ ⟨u, r₂, ru, run₂, nb₂⟩ => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  rw [lower_bound_run (Or.inr ⟨X, rfl⟩)] at ru
  cases ru
  simp only [lower] at run₂
  obtain ⟨res, run', ⟨rfl, -⟩ | ⟨-, hres, P, tP, sP, sr⟩⟩ := g_values pl sp mono fT fN inF sub opsU lift tS
    (rmDyn_staticGO X) (values_hP pl tS hMs) (m := k + 3) (by omega)
  · rw [run₂] at run'; cases run'; exact absurd rfl nb₂
  rw [run₂] at run'; cases run'
  cases hD : mapLookup X (.atom "dynamic") with
  | none =>
    rw [rmDyn_static hD, run] at run₂
    cases run₂
    obtain ⟨c, tc, sc, -, -, lb⟩ := g_static_bounds pk sp lift unf tyA (sub hres) k
    exact ⟨_, c, _, _, run, lb, by rw [lower_bound_run (Or.inr ⟨X, rfl⟩), lower, rmDyn_static hD],
      by simpa [rmDyn_static hD] using run, gT_eq_true sp tc (sub hres) (by omega) sc⟩
  | some Dy =>
    obtain ⟨gR, lR, -, sL, -⟩ := g_vals_grad pl sp mono fT fN inF sub cg ops lift unf gT hD
      (fun b mb => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at mb
        rcases mb with rfl | rfl
        · exact hMs
        · exact hMd Dy hD) (m := k + 3) (by omega) run nb
    refine ⟨_, _, _, _, run, lower_bound_run gR.shape, lower_bound_run (Or.inr ⟨X, rfl⟩), run₂,
      gT_eq_true sp (sub lR) (sub hres) (by omega) fun y => (sL y).trans ?_⟩
    exact ((sr y).trans (piece_vals tP sP y)).symm

/-! `tuple_fetch_static/2` on the static types of a group, empty or not. -/

section
variable {B : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (tz : TupEx B V den (K + 1))
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a) (fN : ∀ i, F i (.map []))
  (dN : ∀ v, ¬den (.map []) v)
  (ops : ∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K [])
  (emp : ∀ {i a}, F i a → ∃ b : Bool, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) a = .ok (boolAtom b)) ∧
    (b = Bool.true ↔ ∀ v, ¬den a v))
  (resp : ∀ {i j e e' v}, F i e → F j e' → compare (fuel e e') e e' = .eq → den e' v → den e v)
include ob tz mono inB fN dN ops emp resp

/-- `tuple_fetch_static/2` on a static type with a tuple field, empty or not (as `static_fetchL`). -/
theorem static_fetch_anyL {n : Nat} (hn : K + 1 ≤ n) {X : List (Term × Term)} {b : Term}
    (hb : mapLookup X (.atom "tuple") = some b) (fb : TField B b) (i : Nat)
    (hM : Bdd (TLit B) b → ∀ lines, (∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_with_negations/1» (D m) b =
      .ok (Term.list lines)) → fcost lines ≤ M) :
    ∃ e o, Elixir.Module.Types.Descr.«tuple_fetch_static/2» (D (n + 2)) (.map X) (.integer i) =
        .ok (.tuple #[e, boolAtom o]) ∧ F M e ∧
      (∀ v₁ y v₂, List.length v₁ = i → denTF B den b (v₁ ++ y :: v₂) = Bool.true → den e y) ∧
      (o = Bool.true ↔ ∃ v, denTF B den b v = Bool.true ∧ List.length v ≤ i) ∧
      (∀ y, den e y → ∃ v₁ v₂, List.length v₁ = i ∧ denTF B den b (v₁ ++ y :: v₂) = Bool.true) := by
  by_cases ne : ∃ v, denTF B den b v = Bool.true
  · exact static_fetchL ob tz mono inB ops emp resp hn hb fb ne i hM
  by_cases three : ∃ k x y, b = .tuple #[k, x, y]
  · obtain ⟨k₀, x₀, y₀, e₀⟩ := three
    obtain ⟨k, tag, l, rfl, g, hl⟩ := tfield_three fb e₀
    have sem : ∀ v, denTF B den (.tuple #[.integer k, .atom tag, Term.list l]) v = Bool.true ↔
        InT den (tag == "closed") l v := fun v => by rw [denTF_leaf ob g hl, vT_lit ob g hl]
    -- The literal holds no tuples, so one of its elements is empty.
    obtain ⟨c, check, full, -⟩ := elements_exact ob.opsU ob.msemZ rfl l hl
    have c_true : c = Bool.true := by
      cases c
      · exfalso
        have each : ∀ e ∈ l, ∃ y, den e y := fun e me => full_witness ob.msemZ rfl (full rfl e me)
        rcases g with rfl | rfl
        · obtain ⟨w, hw, -⟩ := inT_witness_open (Classical.choice ob.inhabited) each 0
          exact ne ⟨w, (sem w).mpr (by simpa using hw)⟩
        · obtain ⟨w, hw⟩ := inT_exists_closed each
          exact ne ⟨w, (sem w).mpr (by simpa using hw)⟩
      · rfl
    subst c_true
    refine ⟨.map [], Bool.false, ?_, fN M, fun v₁ y v₂ _ h => absurd ⟨_, h⟩ ne,
      ⟨fun h => (by cases h), fun ⟨v, hv, _⟩ => absurd ⟨v, hv⟩ ne⟩, fun y hy => absurd hy (dN y)⟩
    unfold Elixir.Module.Types.Descr.«tuple_fetch_static/2»
    simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«tuple_fetch_leaf/3», check (n + 2) (by omega), boolAtom]
  · have wb : Bdd (TLit B) b := by
      rcases fb with ⟨k, rfl⟩ | wb
      · exact absurd ⟨_, _, _, rfl⟩ three
      · exact wb
    obtain ⟨e, o, run, he, s₁, s₂, s₃⟩ := bdd_fetchL ob tz mono inB ops emp resp hn wb i (hM wb)
    refine ⟨e, o, ?_, he, s₁, s₂, s₃⟩
    unfold Elixir.Module.Types.Descr.«tuple_fetch_static/2»
    rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h, lit, c, u, d, rfl⟩
    · simp [getMapKeys_single, hb, run]
    · simp [getMapKeys_single, hb, run]
    · exact absurd ⟨_, _, _, rfl⟩ three
    · simp [getMapKeys_single, hb, run]

end

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [])
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
include pl sp sp' up tr mapC mono fT fN inF sub ops lift

/-- `tuple_fetch_static/2` on the top type or a static map type of a group: the values at the index of its tuples, and
whether one is not longer than the index, in the top level of the fold once the levels cover the lines of its tuple
field. -/
theorem g_fetch_static {Y : Term} (hY : TDA Nd L N (n + 1) Y) (sY : Y = .atom "term" ∨ ∃ B, Y = .map B) (i : Nat)
    (hM : ∀ B b, Y = .map B → mapLookup B (.atom "tuple") = some b → Bdd (TLit (TDA Nd L N n)) b → ∀ lines,
      (∀ m, K₀ + K₀ + 3 + Kp + Kl + K + 2 ≤ m →
        Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_with_negations/1» (D m) b = .ok (Term.list lines)) →
      fcost lines ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + 4 ≤ m) :
    ∃ e o, Elixir.Module.Types.Descr.«tuple_fetch_static/2» (D m) Y (.integer i) = .ok (.tuple #[e, boolAtom o]) ∧
      FetchSem (F M) (TDen Nd Ty) (fun v => GDen Nd L N (n + 1) Y (gwTup v)) i e o := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have pk := pl.pk
  obtain ⟨ob, tz, ops', emp, resp⟩ := fetch_base pl sp sp' up tr mapC inF sub ops lift
  rcases sY with rfl | ⟨B, rfl⟩
  · refine ⟨.atom "term", Bool.true, ?_, fT M, fun _ y _ _ _ => (tyBase sp.gc).den_term y,
      ⟨fun _ => ⟨[], (tyBase pk.gc).den_term _, by simp⟩, fun _ => rfl⟩,
      fun y _ => ⟨List.replicate i y, [], by simp, (tyBase pk.gc).den_term _⟩⟩
    unfold Elixir.Module.Types.Descr.«tuple_fetch_static/2»; rfl
  have sB : DescrT Nd L N n B := tda_succ_fields pk.gc.shape hY
  cases hb : mapLookup B (.atom "tuple") with
  | none =>
    refine ⟨.map [], Bool.false, ?_, fN M, fun v₁ y v₂ _ h => absurd h (gden_tup_none pl hb _),
      ⟨fun h => (by cases h), fun ⟨v, hv, _⟩ => absurd hv (gden_tup_none pl hb _)⟩,
      fun y hy => absurd hy (gdw_none sp.gc y)⟩
    unfold Elixir.Module.Types.Descr.«tuple_fetch_static/2»
    simp [getMapKeys_single, hb, boolAtom]
  | some b =>
    have fb : TField (TDA Nd L N n) b := fieldC_tuple (sB.fields "tuple" b hb)
    have tt : ∀ u, GDen Nd L N (n + 1) (.map B) (gwTup u) ↔ denTF (TDA Nd L N n) (TDen Nd Ty) b u = Bool.true :=
      fun u => by rw [gden_tup pk hb fb u, denTF_congrE (fun e he w => lift_down lift he w)]
    obtain ⟨e, o, run, he, s₁, s₂, s₃⟩ := static_fetch_anyL ob tz mono (fun h => inF (tda_mono (Nat.le_succ n) h))
      fN (fun v => gdw_none sp.gc v) ops' emp resp (n := k) (by omega) hb fb i (hM B b rfl hb)
    refine ⟨e, o, run, he, fun v₁ y v₂ len h => s₁ v₁ y v₂ len ((tt _).mp h), ?_, fun y hy => ?_⟩
    · rw [s₂]; simp only [tt]
    · obtain ⟨v₁, v₂, len, h⟩ := s₃ y hy
      exact ⟨v₁, v₂, len, (tt _).mpr h⟩

end

/-! `tuple_fetch/2` on the gradual types of a group. -/

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (cg : ∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A))
  (ops : ∀ i, i < M + 1 → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [])
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  (unf : ∀ {a} {A : List (Term × Term)}, TDA Nd L N (n + 1) a → (∀ m, 3 ≤ m → Unf (D m) a A) →
    TDA Nd L N (n + 1) (.map A))
include pl sp sp' up tr mapC mono fT fN inF sub cg ops lift unf

/-- `tuple_fetch/2` on a gradual type of a group, when it gives a type: the fetch from the static part, with the fetch
from the dynamic part in its upper bound, optional when either is, a gradual type over the class one level up of the
fold. -/
theorem g_fetch_grad {X : List (Term × Term)} (gX : GG Nd L N (n + 1) (.map X)) {Dy : Term}
    (hD : mapLookup X (.atom "dynamic") = some Dy) (i : Nat)
    (hM : ∀ Y ∈ [Term.map (rmDyn X), Dy], ∀ B b, Y = .map B → mapLookup B (.atom "tuple") = some b →
      Bdd (TLit (TDA Nd L N n)) b → ∀ lines, (∀ m, K₀ + K₀ + 3 + Kp + Kl + K + 2 ≤ m →
        Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_with_negations/1» (D m) b = .ok (Term.list lines)) →
      fcost lines ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + 6 ≤ m) {fl ty : Term}
    (run : Elixir.Module.Types.Descr.«tuple_fetch/2» (D m) (.map X) (.integer i) = .ok (.tuple #[fl, ty])) :
    ∃ dt dO st sO, FetchSem (F M) (TDen Nd Ty) (fun v => GDen Nd L N (n + 1) Dy (gwTup v)) i dt dO ∧
      FetchSem (F M) (TDen Nd Ty) (fun v => GDen Nd L N (n + 1) (.map (rmDyn X)) (gwTup v)) i st sO ∧
      (∃ y, TDen Nd Ty dt y) ∧ fl = boolAtom (sO || dO) ∧ GGT Nd Ty ty ∧ F (M + 1) (lower ty) ∧
      F (M + 1) (upper ty) ∧ (∀ y, TDen Nd Ty (lower ty) y ↔ TDen Nd Ty st y) ∧
      ∀ y, TDen Nd Ty (upper ty) y ↔ TDen Nd Ty dt y ∨ TDen Nd Ty st y := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have pk := pl.pk
  obtain ⟨tS, tD⟩ := gg_parts pl gX
  obtain ⟨tDy, shD⟩ := tD Dy hD
  have sS : DescrT Nd L N n (rmDyn X) := tda_succ_fields pk.gc.shape tS
  have tR : TDA Nd L N (n + 1) (.map (rmT (rmDyn X))) := tda_map (descrC_rmT sS) (hashD_rmT (tda_hashD tS))
  have rto := g_empty1 pk tR (m := k + 3) (by omega)
  have opsM : ∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [] := fun i hi => ops i (by omega)
  obtain ⟨dt, dO, rdt, sdt⟩ := g_fetch_static pl sp sp' up tr mapC mono fT fN inF sub opsM lift tDy shD i
    (hM Dy (by simp)) (m := k + 3) (by omega)
  obtain ⟨st, sO, rst, sst⟩ := g_fetch_static pl sp sp' up tr mapC mono fT fN inF sub opsM lift tS
    (Or.inr ⟨_, rfl⟩) i (hM _ (by simp)) (m := k + 3) (by omega)
  have reb := g_empty1T sp (sub sdt.1) (m := k + 3) (by omega)
  obtain ⟨kd, rkd⟩ : ∃ kd : Bool, Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "tuple") = .ok (boolAtom kd) := by
    rcases shD with rfl | ⟨DX, rfl⟩
    · exact ⟨Bool.true, rfl⟩
    · refine ⟨(mapLookup DX (.atom "tuple")).isSome, ?_⟩
      cases h : (mapLookup DX (.atom "tuple")).isSome <;>
        simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, boolAtom, h]
  rw [Elixir.Module.Types.Descr.«tuple_fetch/2».eq_def] at run
  simp [Erlang.erlang.«</2», Int.compare_eq_lt, Erlang.maps.«take/2», hD, Elixir.Module.Types.Descr.«tuple_only?/1»,
    Erlang.maps.«remove/2»] at run
  simp only [filter_tdyn, filter_dyn, rto, rkd, rdt, rst] at run
  refine ⟨dt, dO, st, sO, sdt, sst, ?_⟩
  by_cases to : ∀ w, ¬GDen Nd L N (n + 1) (.map (rmT (rmDyn X))) w
  rotate_left
  · rw [bp_false.mpr to] at run
    cases kd <;> simp [boolAtom, Lynx.Except.andAlso] at run
  rw [bp_true.mpr to] at run
  cases kd
  · simp [boolAtom, Lynx.Except.andAlso] at run
  simp only [boolAtom, Lynx.Except.andAlso] at run
  simp only [reb, Lynx.Except.ok_bind] at run
  by_cases emp : ∀ w, ¬TDen Nd Ty dt w
  · rw [bp_true.mpr emp] at run
    simp [boolAtom] at run
  rw [bp_false.mpr emp] at run
  refine ⟨Classical.not_forall_not.mp emp, ?_⟩
  obtain ⟨c₁, hc₁, sc₁, shc₁, cases₁⟩ := g_dyn_canonGT pk sp mono inF sub lift unf sdt.1
  obtain ⟨R, rR, gR, lR, uR, sl, su⟩ := g_dyn_unionGT pk sp mono fT fN inF sub cg ops lift unf hc₁ shc₁ sst.1

  have rR := rR (k + 3) (by omega)
  have ok : boolAtom (sO || dO) = fl ∧ R = ty := by
    rcases cases₁ with rfl | ⟨x, y, z, A, rfl, rfl, sA, uA⟩
    · rcases shc₁ with rfl | ⟨Z, rfl, sZ⟩
      · cases sO <;> cases dO <;> simpa [boolAtom, Lynx.Term.isMember, Lynx.Except.orElse, getMapKeys, rR] using run
      · cases sO <;> cases dO <;>
          simpa [boolAtom, Lynx.Term.isMember, Lynx.Except.orElse, getMapKeys_single, sZ, rR] using run
    · have gt : getMapKeys [Term.atom "dynamic"] (.tuple #[x, y, z]) = [] := by simp [getMapKeys]
      have dY : Elixir.Module.Types.Descr.«dynamic/1» (D (k + 3)) (.map A) =
          .ok (.map [(.atom "dynamic", .map A)]) := by
        unfold Elixir.Module.Types.Descr.«dynamic/1»; simp [getMapKeys_single, sA]
      rcases uA (k + 3) (by omega) with ⟨e, -⟩ | e | ⟨-, r', rr, ⟨rfl, ta⟩ | rfl⟩
      · cases e
      · cases e
      · cases sO <;> cases dO <;>
          simpa [boolAtom, Lynx.Term.isMember, Lynx.Except.orElse, gt, rr, unfold_term, ta, dY, rR] using run
      · cases sO <;> cases dO <;>
          simpa [boolAtom, Lynx.Term.isMember, Lynx.Except.orElse, gt, rr, unfold_map, dY, rR] using run
  obtain ⟨e₁, rfl⟩ := ok
  exact ⟨e₁.symm, gR, lR, uR, sl, fun y => (su y).trans (or_congr_left (sc₁ y))⟩

end

/-! The gradual laws of `tuple_fetch/2`, for any recursive node. -/

/-- The bound of the levels the fetches of both parts of a map type of a group climb. -/
theorem fetch_levels {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀) (X : List (Term × Term)) :
    ∃ M, ∀ Y, (Y = .map (rmDyn X) ∨ mapLookup X (.atom "dynamic") = some Y) → ∀ B b, Y = .map B →
      mapLookup B (.atom "tuple") = some b → Bdd (TLit (TDA Nd L N n)) b → ∀ K' lines,
        (∀ m, K' ≤ m → Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_with_negations/1» (D m) b =
          .ok (Term.list lines)) → fcost lines ≤ M := by
  obtain ⟨Ms, hMs⟩ := fetch_bound pl (rmDyn X)
  obtain ⟨Md, hMd⟩ : ∃ Md, ∀ B, mapLookup X (.atom "dynamic") = some (.map B) → ∀ b,
      mapLookup B (.atom "tuple") = some b → Bdd (TLit (TDA Nd L N n)) b → ∀ K' lines,
        (∀ m, K' ≤ m → Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_with_negations/1» (D m) b =
          .ok (Term.list lines)) → fcost lines ≤ Md := by
    cases hD : mapLookup X (.atom "dynamic") with
    | none => exact ⟨0, fun B h => by cases h⟩
    | some Dy =>
      cases Dy with
      | map B =>
        obtain ⟨Md, h⟩ := fetch_bound pl B
        exact ⟨Md, fun B' e => by cases e; exact h⟩
      | _ => exact ⟨0, fun B h => by cases h⟩
  refine ⟨Ms + Md, fun Y hY B b e hb wb K' lines r => ?_⟩
  subst e
  rcases hY with e | e
  · cases e; have := hMs b hb wb K' lines r; omega
  · have := hMd B e b hb wb K' lines r; omega

/-- On a gradual type of tuples of a group, the fetched element's upper bound is the element fetched from the upper
bound, optional when it is. -/
theorem g_fetch_upper {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple : Term} (ct : Canonical tuple) (i : Nat) :
    ∃ B, ∀ m, B ≤ m →
      «arrows_gradual?/2» (D m) tuple (.tuple #[.integer n, node]) = .ok (.atom "true") →
      (∃ fl ty, Elixir.Module.Types.Descr.«tuple_fetch/2» (D m) tuple (.integer i) = .ok (.tuple #[fl, ty])) →
      (∃ u fl₂ ty₂, Elixir.Module.Types.Descr.«upper_bound/1» (D m) tuple = .ok u ∧
        Elixir.Module.Types.Descr.«tuple_fetch/2» (D m) u (.integer i) = .ok (.tuple #[fl₂, ty₂])) →
      ∃ ty u ty₂ uty, Elixir.Module.Types.Descr.«tuple_fetch/2» (D m) tuple (.integer i) =
          .ok (.tuple #[.atom "false", ty]) ∧
        Elixir.Module.Types.Descr.«upper_bound/1» (D m) tuple = .ok u ∧
        Elixir.Module.Types.Descr.«tuple_fetch/2» (D m) u (.integer i) = .ok (.tuple #[.atom "false", ty₂]) ∧
        Elixir.Module.Types.Descr.«upper_bound/1» (D m) ty = .ok uty ∧
        Elixir.Module.Types.Descr.«equal?/2» (D m) uty ty₂ = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_fold_setup cn rn [tuple]
  obtain ⟨K₀, pl⟩ := pkL n
  have pk := pl.pk
  by_cases ex : ∃ m₀, K₀ ≤ m₀ ∧ «arrows_gradual?/2» (D m₀) tuple (.tuple #[.integer n, node]) = .ok (.atom "true")
  rotate_left
  · exact ⟨K₀, fun m hm h => absurd ⟨m, hm, h⟩ ex⟩
  obtain ⟨m₀, hm₀, h₀⟩ := ex
  have gT := gg_of_gradual cn mt n pk hm₀ h₀ ct (hx _ (by simp))
  rcases gT.shape with rfl | ⟨X, rfl⟩
  · exact ⟨0, fun m _ _ ⟨fl, ty, run⟩ => by simp [fetch_term] at run⟩
  obtain ⟨tS, tD⟩ := gg_parts pl gT
  obtain ⟨M, hM⟩ := fetch_levels pl X
  obtain ⟨K, Kp, Kl, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, cg, ops, lift⟩ :=
    lev (n + 1) (M + 1)
  have tyA : ∀ {x}, TDA Nd L N (n + 1) x → Ty x := fun h => sub (inF h)
  have opsM : ∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [] := fun i hi => ops i (by omega)
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + 6, fun m hm _ ⟨fl, ty, run⟩ ⟨u, fl₂, ty₂, ru, run₂⟩ => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have ubX := gT.ub
  rw [upper_bound_run ubX] at ru
  cases ru
  cases hD : mapLookup X (.atom "dynamic") with
  | none =>
    have uX : upper (.map X) = .map X := upper_static hD
    rw [uX, run] at run₂
    simp only [Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at run₂
    obtain ⟨rfl, rfl⟩ := run₂
    have tX : TDA Nd L N (n + 1) (.map X) := by rw [← rmDyn_static hD]; exact tS
    obtain ⟨res, run', ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨e, rfl, he, -⟩⟩ := g_fetch pl sp sp' up tr mapC mono inF sub opsM lift
      tX hD i (fun b hb wb lines r => hM _ (Or.inl (by rw [rmDyn_static hD])) X b rfl hb wb _ lines r)
      (m := k + 3) (by omega)
    · rw [run] at run'; cases run'
    · rw [run] at run'; cases run'
    rw [run] at run'
    simp only [Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at run'
    obtain ⟨rfl, rfl⟩ := run'
    obtain ⟨c, tc, sc, -, ub, -⟩ := g_static_bounds pk sp lift unf tyA (sub he) k
    exact ⟨_, _, _, c, run, by rw [upper_bound_run ubX, uX], by simpa [uX] using run, ub,
      gT_eq_true sp tc (sub he) (by omega) sc⟩
  | some Dy =>
    have eU : upper (.map X) = Dy := upper_dyn hD
    rw [eU] at run₂
    obtain ⟨tDy, shDy⟩ := tD Dy hD
    rcases shDy with rfl | ⟨U, rfl⟩
    · simp [fetch_term] at run₂
    have sU := (g_descr pk tDy).static
    obtain ⟨dt, dO, st, sO, ⟨-, sd₁, sd₂, sd₃⟩, ⟨-, ss₁, ss₂, ss₃⟩, -, rfl, gR, -, uR, -, sR⟩ :=
      g_fetch_grad pl sp sp' up tr mapC mono fT fN inF sub cg ops lift unf gT hD i
        (fun Y mY B b e hb wb lines r => by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at mY
          rcases mY with rfl | rfl
          · exact hM _ (Or.inl rfl) B b e hb wb _ lines r
          · exact hM _ (Or.inr hD) B b e hb wb _ lines r) (m := k + 3) (by omega) run
    obtain ⟨res, run', ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨e, rfl, he, -, long, sE, bE⟩⟩ := g_fetch pl sp sp' up tr mapC mono inF
      sub opsM lift tDy sU i (fun b hb wb lines r => hM _ (Or.inr hD) U b rfl hb wb _ lines r)
      (m := k + 3) (by omega)
    · rw [run₂] at run'; cases run'
    · rw [run₂] at run'; cases run'
    rw [run₂] at run'
    simp only [Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at run'
    obtain ⟨rfl, hty⟩ := run'
    subst ty₂
    -- Tuples of the static part are tuples of the upper bound.
    have inU : ∀ u, GDen Nd L N (n + 1) (.map (rmDyn X)) (gwTup u) → GDen Nd L N (n + 1) (.map U) (gwTup u) :=
      fun u h => by
        have := gT.inv _ (show GDen Nd L N (n + 1) (lower (.map X)) (gwTup u) from h)
        rwa [eU] at this
    have dO_f : dO = Bool.false := by
      cases dO
      · rfl
      · obtain ⟨v, hv, len⟩ := sd₂.mp rfl
        have := long v hv; omega
    have sO_f : sO = Bool.false := by
      cases sO
      · rfl
      · obtain ⟨v, hv, len⟩ := ss₂.mp rfl
        have := long v (inU v hv); omega
    subst dO_f sO_f
    have same : ∀ y, TDen Nd Ty (upper ty) y ↔ TDen Nd Ty e y := by
      intro y
      refine (sR y).trans ⟨?_, ?_⟩
      · rintro (h | h)
        · obtain ⟨v₁, v₂, len, h⟩ := sd₃ y h
          exact sE v₁ y v₂ len h
        · obtain ⟨v₁, v₂, len, h⟩ := ss₃ y h
          exact sE v₁ y v₂ len (inU _ h)
      · intro h
        obtain ⟨v₁, v₂, len, h⟩ := bE y h
        exact Or.inl (sd₁ v₁ y v₂ len h)
    exact ⟨_, _, _, _, by simpa [boolAtom] using run, by rw [upper_bound_run ubX, eU], run₂,
      upper_bound_run (GGT.ubGN gR), gT_eq_true sp (sub uR) (sub he) (by omega) same⟩

/-- On a gradual type of tuples of a group, the fetched element's lower bound is the element fetched from the lower
bound. -/
theorem g_fetch_lower {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple : Term} (ct : Canonical tuple) (i : Nat) :
    ∃ B, ∀ m, B ≤ m →
      «arrows_gradual?/2» (D m) tuple (.tuple #[.integer n, node]) = .ok (.atom "true") →
      (∃ fl ty, Elixir.Module.Types.Descr.«tuple_fetch/2» (D m) tuple (.integer i) = .ok (.tuple #[fl, ty])) →
      (∃ u fl₂ ty₂, Elixir.Module.Types.Descr.«lower_bound/1» (D m) tuple = .ok u ∧
        Elixir.Module.Types.Descr.«tuple_fetch/2» (D m) u (.integer i) = .ok (.tuple #[fl₂, ty₂])) →
      ∃ o : Bool, ∃ ty u ty₂ lty, Elixir.Module.Types.Descr.«tuple_fetch/2» (D m) tuple (.integer i) =
          .ok (.tuple #[boolAtom o, ty]) ∧
        Elixir.Module.Types.Descr.«lower_bound/1» (D m) tuple = .ok u ∧
        Elixir.Module.Types.Descr.«tuple_fetch/2» (D m) u (.integer i) = .ok (.tuple #[.atom "false", ty₂]) ∧
        Elixir.Module.Types.Descr.«lower_bound/1» (D m) ty = .ok lty ∧
        Elixir.Module.Types.Descr.«equal?/2» (D m) lty ty₂ = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_fold_setup cn rn [tuple]
  obtain ⟨K₀, pl⟩ := pkL n
  have pk := pl.pk
  by_cases ex : ∃ m₀, K₀ ≤ m₀ ∧ «arrows_gradual?/2» (D m₀) tuple (.tuple #[.integer n, node]) = .ok (.atom "true")
  rotate_left
  · exact ⟨K₀, fun m hm h => absurd ⟨m, hm, h⟩ ex⟩
  obtain ⟨m₀, hm₀, h₀⟩ := ex
  have gT := gg_of_gradual cn mt n pk hm₀ h₀ ct (hx _ (by simp))
  rcases gT.shape with rfl | ⟨X, rfl⟩
  · exact ⟨0, fun m _ _ ⟨fl, ty, run⟩ => by simp [fetch_term] at run⟩
  obtain ⟨tS, tD⟩ := gg_parts pl gT
  obtain ⟨M, hM⟩ := fetch_levels pl X
  obtain ⟨K, Kp, Kl, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, cg, ops, lift⟩ :=
    lev (n + 1) (M + 1)
  have tyA : ∀ {x}, TDA Nd L N (n + 1) x → Ty x := fun h => sub (inF h)
  have opsM : ∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [] := fun i hi => ops i (by omega)
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + 6, fun m hm _ ⟨fl, ty, run⟩ ⟨u, fl₂, ty₂, ru, run₂⟩ => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  rw [lower_bound_run (Or.inr ⟨X, rfl⟩)] at ru
  cases ru
  simp only [lower] at run₂
  obtain ⟨res, run', ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨e, rfl, he, -, long, sE, bE⟩⟩ := g_fetch pl sp sp' up tr mapC mono inF
    sub opsM lift tS (rmDyn_staticGO X) i (fun b hb wb lines r => hM _ (Or.inl rfl) _ b rfl hb wb _ lines r)
    (m := k + 3) (by omega)
  · rw [run₂] at run'; cases run'
  · rw [run₂] at run'; cases run'
  rw [run₂] at run'
  simp only [Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at run'
  obtain ⟨rfl, hty⟩ := run'
  subst ty₂
  cases hD : mapLookup X (.atom "dynamic") with
  | none =>
    rw [rmDyn_static hD, run] at run₂
    simp only [Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at run₂
    obtain ⟨rfl, rfl⟩ := run₂
    obtain ⟨c, tc, sc, -, -, lb⟩ := g_static_bounds pk sp lift unf tyA (sub he) k
    exact ⟨Bool.false, _, _, _, c, by simpa [boolAtom] using run, lower_bound_run (Or.inr ⟨X, rfl⟩),
      by simpa [lower, rmDyn_static hD] using run, lb, gT_eq_true sp tc (sub he) (by omega) sc⟩
  | some Dy =>
    obtain ⟨dt, dO, st, sO, -, ⟨-, ss₁, ss₂, ss₃⟩, -, rfl, gR, lR, -, sL, -⟩ :=
      g_fetch_grad pl sp sp' up tr mapC mono fT fN inF sub cg ops lift unf gT hD i
        (fun Y mY B b e hb wb lines r => by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at mY
          rcases mY with rfl | rfl
          · exact hM _ (Or.inl rfl) B b e hb wb _ lines r
          · exact hM _ (Or.inr hD) B b e hb wb _ lines r) (m := k + 3) (by omega) run
    have sO_f : sO = Bool.false := by
      cases sO
      · rfl
      · obtain ⟨v, hv, len⟩ := ss₂.mp rfl
        have := long v hv; omega
    subst sO_f
    have same : ∀ y, TDen Nd Ty (lower ty) y ↔ TDen Nd Ty e y := by
      intro y
      refine (sL y).trans ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨v₁, v₂, len, h⟩ := ss₃ y h
        exact sE v₁ y v₂ len h
      · obtain ⟨v₁, v₂, len, h⟩ := bE y h
        exact ss₁ v₁ y v₂ len h
    exact ⟨_, _, _, _, _, run, lower_bound_run (Or.inr ⟨X, rfl⟩), by simpa [lower] using run₂,
      lower_bound_run gR.shape, gT_eq_true sp (sub lR) (sub he) (by omega) same⟩

/-! When `tuple_values/1` gives `:badtuple` on a gradual type of a group. -/

/-- The values of the types of a group are well defined on types whose lower bound holds only tuples, and whose upper
bound holds some. -/
def ValsOkG (Nd L : List Term) (N d : Nat) (a : Term) : Prop :=
  (∀ w, GDen Nd L N d (lower a) w → ∃ u, w = gwTup u) ∧ ∃ u, GDen Nd L N d (upper a) (gwTup u)

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty : Term → Prop} {K Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (cg : ∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A))
  (ops : ∀ i, i < M + 1 → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [])
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  (unf : ∀ {a} {A : List (Term × Term)}, TDA Nd L N (n + 1) a → (∀ m, 3 ≤ m → Unf (D m) a A) →
    TDA Nd L N (n + 1) (.map A))
include pl sp mono fT fN inF sub cg ops lift unf

/-- `tuple_values/1` runs on a gradual map type of a group, and gives `:badtuple` exactly when its lower bound holds a
value that is not a tuple, or its upper bound holds no tuple. -/
theorem g_vals_run {X : List (Term × Term)} (gX : GG Nd L N (n + 1) (.map X)) {Dy : Term}
    (hD : mapLookup X (.atom "dynamic") = some Dy)
    (hM : ∀ b ∈ [tupFG (rmDyn X), dynTupF Dy], ∀ P, (∀ m, K₀ + K₀ + 13 ≤ m →
      Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_no_negations/1» (D m) b = .ok (Term.list P)) → vcost P ≤ M)
    {m : Nat} (hm : K₀ + K₀ + K + Kl + 20 ≤ m) :
    ∃ r, Elixir.Module.Types.Descr.«tuple_values/1» (D m) (.map X) = .ok r ∧
      (r = .atom "badtuple" ↔ ¬ValsOkG Nd L N (n + 1) (.map X)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have pk := pl.pk
  obtain ⟨tS, tDy, shD⟩ : TDA Nd L N (n + 1) (.map (rmDyn X)) ∧ TDA Nd L N (n + 1) Dy ∧
      (Dy = .atom "term" ∨ ∃ B, Dy = .map B) := by
    rcases gX with ⟨-, h | ⟨A, e, sA⟩⟩ | ⟨X', Dy', e, hD', tS, tD, -, -, sh⟩
    · cases h
    · cases e; rw [sA] at hD; cases hD
    · cases e; rw [hD] at hD'; cases hD'; exact ⟨tS, tD, sh⟩
  have eU : upper (.map X) = Dy := upper_dyn hD
  have okIff : ValsOkG Nd L N (n + 1) (.map X) ↔ (∀ w, GDen Nd L N (n + 1) (.map (rmDyn X)) w → ∃ u, w = gwTup u) ∧
      ∃ u, GDen Nd L N (n + 1) Dy (gwTup u) := by
    simp only [ValsOkG, lower, eU]
  rw [okIff]
  have sS : DescrT Nd L N n (rmDyn X) := tda_succ_fields pk.gc.shape tS
  have hS := tda_hashD tS
  have tR : TDA Nd L N (n + 1) (.map (rmT (rmDyn X))) := tda_map (descrC_rmT sS) (hashD_rmT hS)
  have rto := g_empty1 pk tR (m := k + 3) (by omega)
  have fb₂ := tupFG_field pl tS
  have get₂ : Elixir.Map.«get/3» (.map (rmDyn X)) (.atom "tuple") (.atom "bdd_bot") = .ok (tupFG (rmDyn X)) := by
    cases hb : mapLookup (rmDyn X) (.atom "tuple") <;>
      simp [Elixir.Map.«get/3», getMapKeys_single, hb, tupFG, pure, Except.pure]
  obtain ⟨r₂, hr₂, rr₂, -⟩ := g_proc_vals pl sp mono fT fN inF sub (fun i hi => (ops i (by omega)).toU) lift fb₂
    (hM _ (by simp)) (m := k + 3) (by omega)
  have ne : Erlang.erlang.«==/2» (.map X) (.map []) = .ok (.atom "false") := by
    have : X ≠ [] := by intro h; subst h; simp [mapLookup] at hD
    simp [Erlang.erlang.«==/2»]; intro h; exact this (by cases X <;> simp_all)
  generalize hrun : Elixir.Module.Types.Descr.«tuple_values/1» (D (k + 3)) (.map X) = R
  rw [Elixir.Module.Types.Descr.«tuple_values/1».eq_def] at hrun
  simp [ne, Erlang.maps.«take/2», hD, Elixir.Module.Types.Descr.«tuple_only?/1», Erlang.maps.«remove/2»] at hrun
  simp only [filter_tdyn, filter_dyn, rto] at hrun
  by_cases to : ∀ w, ¬GDen Nd L N (n + 1) (.map (rmT (rmDyn X))) w
  rotate_left
  · rw [bp_false.mpr to] at hrun
    simp [boolAtom, Lynx.Except.andAlso, Elixir.Module.Types.Descr.«-tuple_values/1-fun-0-/1», pure,
      Except.pure] at hrun
    refine ⟨.atom "badtuple", hrun.symm, ?_⟩
    simp only [true_iff]
    rintro ⟨only, -⟩
    apply to
    intro w hw
    obtain ⟨hw', nt⟩ := (gden_rmT pk _ w).mp hw
    obtain ⟨u, rfl⟩ := only w hw'
    exact nt (by rw [gptW_tup])
  rw [bp_true.mpr to] at hrun
  have only : ∀ w, GDen Nd L N (n + 1) (.map (rmDyn X)) w → ∃ u, w = gwTup u := fun w hw => by
    by_cases ht : (gptW (TDA Nd L N (n + 1)) Nd nodeExp w).1.1 = "tuple"
    · exact gw_tuple ht
    · exact absurd ((gden_rmT pk _ w).mpr ⟨hw, ht⟩) (to w)
  simp only [get₂, rr₂, Lynx.Except.ok_bind] at hrun
  have hMd := hM (dynTupF Dy) (by simp)
  rcases shD with rfl | ⟨B, rfl⟩
  case' inl =>
    obtain ⟨T, hT, hTt⟩ : ∃ T, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) ∧
        mapLookup T (.atom "tuple") = some (.tuple #[.integer 61102469, .atom "open", .nil]) :=
      ⟨_, rfl, by simp [mapLookup]⟩
    have tT := pk.tyT T hT
    have fb : TField (TDA Nd L N n) (.tuple #[.integer 61102469, .atom "open", .nil]) := Or.inl ⟨_, rfl⟩
    have sb : ∀ u, GDen Nd L N (n + 1) (.atom "term") (gwTup u) ↔
        denTF (TDA Nd L N n) (GDen Nd L N (n + 1)) (.tuple #[.integer 61102469, .atom "open", .nil]) u = Bool.true :=
      fun u => by rw [denTF_top]; simp only [iff_true]; exact (tyBase pk.gc).den_term _
    have tB : TDA Nd L N (n + 1) (.map [(.atom "tuple", .tuple #[.integer 61102469, .atom "open", .nil])]) :=
      tda_map (descrC_put descrC_nil fb) (hashD_single_tuple (tda_hashD tT) hTt)
    have hMb := hMd
    simp only [dynTupF] at hMb
    simp [boolAtom, Lynx.Except.andAlso, Elixir.Module.Types.Descr.«descr_key?/2», hT, getMapKeys_single, hTt] at hrun
    generalize (Term.tuple #[.integer 61102469, .atom "open", .nil]) = b at hrun fb sb hMb tB
  case' inr =>
    cases hk : mapLookup B (.atom "tuple")
    case none =>
      simp [boolAtom, Lynx.Except.andAlso, Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2»,
        any_key, hk, Elixir.Module.Types.Descr.«-tuple_values/1-fun-0-/1», pure, Except.pure] at hrun
      refine ⟨.atom "badtuple", hrun.symm, ?_⟩
      simp only [true_iff]
      rintro ⟨-, u, hu⟩
      exact gden_tup_none pl hk u hu
    rename_i b
    have sB : DescrT Nd L N n B := tda_succ_fields pk.gc.shape tDy
    have fb : TField (TDA Nd L N n) b := fieldC_tuple (sB.fields "tuple" b hk)
    have sb : ∀ u, GDen Nd L N (n + 1) (.map B) (gwTup u) ↔
        denTF (TDA Nd L N n) (GDen Nd L N (n + 1)) b u = Bool.true := fun u => gden_tup pk hk fb u
    have hMb : ∀ P, (∀ m, K₀ + K₀ + 13 ≤ m →
        Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_no_negations/1» (D m) b = .ok (Term.list P)) → vcost P ≤ M := by
      simpa [dynTupF, tupFG, hk] using hMd
    have tB : TDA Nd L N (n + 1) (.map [(.atom "tuple", b)]) :=
      tda_map (descrC_put descrC_nil fb) (hashD_single_tuple (tda_hashD tDy) hk)
    simp [boolAtom, Lynx.Except.andAlso, Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2»,
      any_key, hk, getMapKeys_single] at hrun
  all_goals
    have single : ∀ u, GDen Nd L N (n + 1) (.map [(.atom "tuple", b)]) (gwTup u) ↔
        denTF (TDA Nd L N n) (GDen Nd L N (n + 1)) b u = Bool.true :=
      fun u => gden_tup pk (by simp [mapLookup]) fb u
    have reb := tuple_empty_of_single (by rw [← empty_map_seen]; exact g_empty1 pk tB (m := k + 3) (by omega))
    simp only [reb, Lynx.Except.ok_bind] at hrun
    by_cases emp : ∀ w, ¬GDen Nd L N (n + 1) (.map [(.atom "tuple", b)]) w
    · rw [bp_true.mpr emp] at hrun
      simp [boolAtom, Elixir.Module.Types.Descr.«-tuple_values/1-fun-0-/1», pure, Except.pure] at hrun
      refine ⟨.atom "badtuple", hrun.symm, ?_⟩
      simp only [true_iff]
      rintro ⟨-, u, hu⟩
      exact emp _ ((single u).mpr ((sb u).mp hu))
    rw [bp_false.mpr emp] at hrun
    have some : ∃ u, denTF (TDA Nd L N n) (GDen Nd L N (n + 1)) b u = Bool.true := by
      obtain ⟨w, hw⟩ := Classical.not_forall_not.mp emp
      have ht : (gptW (TDA Nd L N (n + 1)) Nd nodeExp w).1.1 = "tuple" := by
        refine Classical.byContradiction fun ht => ?_
        rw [GDen, gdw_map_iff pk.gc] at hw
        simp [mapLookup, ht, dn_none] at hw
      obtain ⟨u, rfl⟩ := gw_tuple ht
      exact ⟨u, (single u).mp hw⟩
    obtain ⟨r₁, hr₁, rr₁, -⟩ := g_proc_vals pl sp mono fT fN inF sub (fun i hi => (ops i (by omega)).toU) lift fb
      hMb (m := k + 3) (by omega)
    simp only [boolAtom, Bool.false_eq_true, ite_false, rr₁, Lynx.Except.ok_bind] at hrun
    obtain ⟨c₁, hc₁, -, shc₁, cases₁⟩ := g_dyn_canonGT pk sp mono inF sub lift unf hr₁
    obtain ⟨c, rc, gc, -⟩ := g_dyn_unionGT pk sp mono fT fN inF sub cg ops lift unf hc₁ shc₁ hr₂

    have rc := rc (k + 3) (by omega)
    have nb : c ≠ .atom "badtuple" := by
      rcases gc.shape with h | ⟨C, h⟩ <;> rw [h] <;> simp
    have eR : Except.ok c = R := by
      rcases cases₁ with rfl | ⟨x, y, z, A, rfl, rfl, sA, uA⟩
      · rcases shc₁ with rfl | ⟨Z, rfl, sZ⟩
        · simpa [getMapKeys, rc] using hrun
        · simpa [getMapKeys_single, sZ, rc] using hrun
      · have gt : getMapKeys [Term.atom "dynamic"] (.tuple #[x, y, z]) = [] := by simp [getMapKeys]
        have dY : Elixir.Module.Types.Descr.«dynamic/1» (D (k + 3)) (.map A) =
            .ok (.map [(.atom "dynamic", .map A)]) := by
          unfold Elixir.Module.Types.Descr.«dynamic/1»; simp [getMapKeys_single, sA]
        rcases uA (k + 3) (by omega) with ⟨e, -⟩ | e | ⟨-, r', rr, ⟨rfl, ta⟩ | rfl⟩
        · cases e
        · cases e
        · simpa [gt, rr, unfold_term, ta, dY, rc] using hrun
        · simpa [gt, rr, unfold_map, dY, rc] using hrun
    obtain ⟨u, hu⟩ := some
    exact ⟨c, eR.symm, iff_of_false nb (fun h => h ⟨only, u, (sb u).mpr hu⟩)⟩

end

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty : Term → Prop} {K Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (cg : ∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A))
  (ops : ∀ i, i < M + 1 → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [])
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  (unf : ∀ {a} {A : List (Term × Term)}, TDA Nd L N (n + 1) a → (∀ m, 3 ≤ m → Unf (D m) a A) →
    TDA Nd L N (n + 1) (.map A))
include pl sp mono fT fN inF sub cg ops lift unf

/-- `tuple_values/1` on any gradual type of a group: `:badtuple` exactly when its lower bound holds a value that is
not a tuple or its upper bound holds no tuple, and otherwise a type whose bounds, types of the class, hold the values in
the tuples of the bounds of the input. -/
theorem g_values_any {a : Term} (ga : GG Nd L N (n + 1) a)
    (hM : ∀ X, a = .map X → (∀ P, (∀ m, K₀ + K₀ + 13 ≤ m →
      Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_no_negations/1» (D m) (tupFG (rmDyn X)) = .ok (Term.list P)) →
        vcost P ≤ M) ∧
      ∀ Dy, mapLookup X (.atom "dynamic") = some Dy → ∀ P, (∀ m, K₀ + K₀ + 13 ≤ m →
        Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_no_negations/1» (D m) (dynTupF Dy) = .ok (Term.list P)) →
          vcost P ≤ M)
    {m : Nat} (hm : K₀ + K₀ + K + Kl + 20 ≤ m) :
    ∃ r, Elixir.Module.Types.Descr.«tuple_values/1» (D m) a = .ok r ∧
      (r = .atom "badtuple" ↔ ¬ValsOkG Nd L N (n + 1) a) ∧
      (r ≠ .atom "badtuple" → ∃ lr ur, Elixir.Module.Types.Descr.«lower_bound/1» (D m) r = .ok lr ∧
        Elixir.Module.Types.Descr.«upper_bound/1» (D m) r = .ok ur ∧ Ty lr ∧ Ty ur ∧
        (∀ y, TDen Nd Ty lr y ↔ ∃ u, GDen Nd L N (n + 1) (lower a) (gwTup u) ∧ y ∈ u) ∧
        ∀ y, TDen Nd Ty ur y ↔ ∃ u, GDen Nd L N (n + 1) (upper a) (gwTup u) ∧ y ∈ u) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have pk := pl.pk
  have tyA : ∀ {x}, TDA Nd L N (n + 1) x → Ty x := fun h => sub (inF h)
  have opsU : ∀ i, i < M → OptUAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [] :=
    fun i hi => (ops i (by omega)).toU
  rcases ga.shape with rfl | ⟨X, rfl⟩
  · refine ⟨.atom "badtuple", by simp [Elixir.Module.Types.Descr.«tuple_values/1», pure, Except.pure],
      iff_of_true rfl fun ⟨only, _⟩ => ?_, fun h => absurd rfl h⟩
    obtain ⟨u, hu⟩ := only ⟨.atm .nil, wf_atm _⟩ ((tyBase pk.gc).den_term _)
    have := congrArg Subtype.val hu
    simp [gwTup] at this
  obtain ⟨hMs, hMd⟩ := hM X rfl
  obtain ⟨tS, tD⟩ := gg_parts pl ga
  cases hD : mapLookup X (.atom "dynamic") with
  | none =>
    have tX : TDA Nd L N (n + 1) (.map X) := by rw [← rmDyn_static hD]; exact tS
    have lX : lower (.map X) = .map X := lower_static hD
    have uX : upper (.map X) = .map X := upper_static hD
    have okIff : ValsOkG Nd L N (n + 1) (.map X) ↔ TOnlyG Nd L N (n + 1) X := by
      simp only [ValsOkG, lX, uX, TOnlyG]
    rw [okIff, lX, uX]
    obtain ⟨res, run, ⟨rfl, nonly⟩ | ⟨only, hres, P, tP, sP, sr⟩⟩ := g_values pl sp mono fT fN inF sub opsU lift tX hD
      (values_hP pl tX (by rw [← rmDyn_static hD]; exact hMs)) (m := k + 3) (by omega)
    · exact ⟨_, run, iff_of_true rfl nonly, fun h => absurd rfl h⟩
    have nb : res ≠ .atom "badtuple" := fun e => by
      subst e
      rcases sp.gc.cases (sub hres) with h | h | ⟨M', h, -⟩
      · simp at h
      · obtain ⟨_, _, _, h'⟩ := sp.gc.shape _ h; cases h'
      · cases h
    obtain ⟨c, tc, sc, -, ub, lb⟩ := g_static_bounds pk sp lift unf tyA (sub hres) k
    have sem : ∀ y, TDen Nd Ty c y ↔ ∃ u, GDen Nd L N (n + 1) (.map X) (gwTup u) ∧ y ∈ u :=
      fun y => (sc y).trans ((sr y).trans (piece_vals tP sP y))
    exact ⟨res, run, iff_of_false nb fun h => h only, fun _ => ⟨c, c, lb, ub, tc, tc, sem, sem⟩⟩
  | some Dy =>
    have hMb : ∀ b ∈ [tupFG (rmDyn X), dynTupF Dy], ∀ P, (∀ m, K₀ + K₀ + 13 ≤ m →
        Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_no_negations/1» (D m) b = .ok (Term.list P)) → vcost P ≤ M := by
      intro b mb
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at mb
      rcases mb with rfl | rfl
      · exact hMs
      · exact hMd Dy hD
    obtain ⟨r, run, iff⟩ := g_vals_run pl sp mono fT fN inF sub cg ops lift unf ga hD hMb (m := k + 3) (by omega)
    refine ⟨r, run, iff, fun nb => ?_⟩
    obtain ⟨gR, lR, uR, sL, sU⟩ := g_vals_grad pl sp mono fT fN inF sub cg ops lift unf ga hD hMb (m := k + 3)
      (by omega) run nb
    refine ⟨_, _, lower_bound_run gR.shape, upper_bound_run (GGT.ubGN gR), sub lR, sub uR, fun y => ?_, fun y => ?_⟩
    · rw [sL y]; rfl
    · rw [sU y, upper_dyn hD]

end

/-- The literal bounds of a gradual type of a group, for `tuple_values/1`. -/
theorem vals_levels_any {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀) {a : Term}
    (ga : GG Nd L N (n + 1) a) :
    ∃ M, ∀ X, a = .map X → (∀ P, (∀ m, K₀ + K₀ + 13 ≤ m →
      Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_no_negations/1» (D m) (tupFG (rmDyn X)) = .ok (Term.list P)) →
        vcost P ≤ M) ∧
      ∀ Dy, mapLookup X (.atom "dynamic") = some Dy → ∀ P, (∀ m, K₀ + K₀ + 13 ≤ m →
        Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_no_negations/1» (D m) (dynTupF Dy) = .ok (Term.list P)) →
          vcost P ≤ M := by
  rcases ga.shape with rfl | ⟨X, rfl⟩
  · exact ⟨0, fun X e => by cases e⟩
  obtain ⟨M, h₁, h₂⟩ := vals_levels pl ga
  exact ⟨M, fun X' e => by cases e; exact ⟨h₁, h₂⟩⟩

/-- The values of less precise gradual tuples of a group are less precise. -/
theorem g_values_precise {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple tuple₂ : Term} (ct : Canonical tuple) (ct₂ : Canonical tuple₂) :
    ∃ B, ∀ m, B ≤ m →
      «arrows_gradual?/2» (D m) tuple (.tuple #[.integer n, node]) = .ok (.atom "true") →
      «arrows_gradual?/2» (D m) tuple₂ (.tuple #[.integer n, node]) = .ok (.atom "true") →
      «precise?/2» (D m) tuple tuple₂ = .ok (.atom "true") →
      (∃ r, Elixir.Module.Types.Descr.«tuple_values/1» (D m) tuple = .ok r ∧ r ≠ .atom "badtuple") →
      ∃ r r₂, Elixir.Module.Types.Descr.«tuple_values/1» (D m) tuple = .ok r ∧
        Elixir.Module.Types.Descr.«tuple_values/1» (D m) tuple₂ = .ok r₂ ∧ r₂ ≠ .atom "badtuple" ∧
        «precise?/2» (D m) r r₂ = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_fold_setup cn rn [tuple, tuple₂]
  obtain ⟨K₀, pl⟩ := pkL n
  have pk := pl.pk
  by_cases ex : ∃ m₀, K₀ ≤ m₀ ∧
      «arrows_gradual?/2» (D m₀) tuple (.tuple #[.integer n, node]) = .ok (.atom "true") ∧
      «arrows_gradual?/2» (D m₀) tuple₂ (.tuple #[.integer n, node]) = .ok (.atom "true")
  rotate_left
  · exact ⟨K₀, fun m hm h h₂ => absurd ⟨m, hm, h, h₂⟩ ex⟩
  obtain ⟨m₀, hm₀, h₀, h₀'⟩ := ex
  have gT := gg_of_gradual cn mt n pk hm₀ h₀ ct (hx _ (by simp))
  have gT₂ := gg_of_gradual cn mt n pk hm₀ h₀' ct₂ (hx _ (by simp))
  obtain ⟨M₁, hM₁⟩ := vals_levels_any pl gT
  obtain ⟨M₂, hM₂⟩ := vals_levels_any pl gT₂
  obtain ⟨K, -, Kl, Fn, Ty, -, F, sp, -, -, -, -, mono, fT, fN, inF, sub, cg, ops, lift⟩ :=
    lev (n + 1) (M₁ + M₂ + 1)
  refine ⟨K₀ + K₀ + K + Kl + 20, fun m hm _ _ pr ⟨r₀, run₀, nb₀⟩ => ?_⟩
  obtain ⟨lo, up⟩ := gg_precise_ok pk gT gT₂ (by omega) pr
  obtain ⟨r, run, iff, bnd⟩ := g_values_any pl sp mono fT fN inF sub cg ops lift unf gT
    (fun X e => let ⟨h₁, h₂⟩ := hM₁ X e
      ⟨fun P r => by have := h₁ P r; omega, fun Dy hD P r => by have := h₂ Dy hD P r; omega⟩) (m := m) (by omega)
  obtain ⟨r₂, run₂, iff₂, bnd₂⟩ := g_values_any pl sp mono fT fN inF sub cg ops lift unf gT₂
    (fun X e => let ⟨h₁, h₂⟩ := hM₂ X e
      ⟨fun P r => by have := h₁ P r; omega, fun Dy hD P r => by have := h₂ Dy hD P r; omega⟩) (m := m) (by omega)
  rw [run₀] at run
  cases run
  have ok : ValsOkG Nd L N (n + 1) tuple := Classical.byContradiction fun h => nb₀ (iff.mpr h)
  have ok₂ : ValsOkG Nd L N (n + 1) tuple₂ :=
    ⟨fun w hw => ok.1 w (lo w hw), let ⟨u, hu⟩ := ok.2; ⟨u, up _ hu⟩⟩
  have nb₂ : r₂ ≠ .atom "badtuple" := fun e => (iff₂.mp e) ok₂
  obtain ⟨lr, ur, rlr, rur, tlr, tur, slr, sur⟩ := bnd nb₀
  obtain ⟨lr₂, ur₂, rlr₂, rur₂, tlr₂, tur₂, slr₂, sur₂⟩ := bnd₂ nb₂
  refine ⟨_, _, run₀, run₂, nb₂, ?_⟩
  have s₁ : Elixir.Module.Types.Descr.«subtype?/2» (D m) lr₂ lr = .ok (.atom "true") := by
    rw [sub2_eq, g_sub3T sp tlr₂ tlr (by omega), bp_true.mpr (show TSub Nd Ty lr₂ lr from fun y h => by
      obtain ⟨u, hu, my⟩ := (slr₂ y).mp h
      exact (slr y).mpr ⟨u, lo _ hu, my⟩)]
    rfl
  have s₂ : Elixir.Module.Types.Descr.«subtype?/2» (D m) ur ur₂ = .ok (.atom "true") := by
    rw [sub2_eq, g_sub3T sp tur tur₂ (by omega), bp_true.mpr (show TSub Nd Ty ur ur₂ from fun y h => by
      obtain ⟨u, hu, my⟩ := (sur y).mp h
      exact (sur₂ y).mpr ⟨u, up _ hu, my⟩)]
    rfl
  unfold «precise?/2»
  simp [rlr, rur, rlr₂, rur₂, s₁, s₂, Lynx.Except.andAlso]

/-! When `tuple_fetch/2` gives an element on a gradual type of a group. -/

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (cg : ∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A))
  (ops : ∀ i, i < M + 1 → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [])
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  (unf : ∀ {a} {A : List (Term × Term)}, TDA Nd L N (n + 1) a → (∀ m, 3 ≤ m → Unf (D m) a A) →
    TDA Nd L N (n + 1) (.map A))
include pl sp sp' up tr mapC mono fT fN inF sub cg ops lift unf

/-- `tuple_fetch/2` runs on a gradual map type of a group, and gives an element exactly when its static part holds only
tuples and its dynamic part holds a tuple with a value at the index. -/
theorem g_fetch_run {X : List (Term × Term)} (gX : GG Nd L N (n + 1) (.map X)) {Dy : Term}
    (hD : mapLookup X (.atom "dynamic") = some Dy) (i : Nat)
    (hM : ∀ Y ∈ [Term.map (rmDyn X), Dy], ∀ B b, Y = .map B → mapLookup B (.atom "tuple") = some b →
      Bdd (TLit (TDA Nd L N n)) b → ∀ lines, (∀ m, K₀ + K₀ + 3 + Kp + Kl + K + 2 ≤ m →
        Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_with_negations/1» (D m) b = .ok (Term.list lines)) →
      fcost lines ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + 6 ≤ m) :
    ∃ res, Elixir.Module.Types.Descr.«tuple_fetch/2» (D m) (.map X) (.integer i) = .ok res ∧
      ((∃ fl ty, res = .tuple #[fl, ty]) ↔
        (∀ w, GDen Nd L N (n + 1) (.map (rmDyn X)) w → ∃ u, w = gwTup u) ∧
          ∃ v₁ y v₂, List.length v₁ = i ∧ GDen Nd L N (n + 1) Dy (gwTup (v₁ ++ y :: v₂))) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have pk := pl.pk
  obtain ⟨tS, tD⟩ := gg_parts pl gX
  obtain ⟨tDy, shD⟩ := tD Dy hD
  have sS : DescrT Nd L N n (rmDyn X) := tda_succ_fields pk.gc.shape tS
  have tR : TDA Nd L N (n + 1) (.map (rmT (rmDyn X))) := tda_map (descrC_rmT sS) (hashD_rmT (tda_hashD tS))
  have rto := g_empty1 pk tR (m := k + 3) (by omega)
  have opsM : ∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [] := fun i hi => ops i (by omega)
  obtain ⟨dt, dO, rdt, sdt⟩ := g_fetch_static pl sp sp' up tr mapC mono fT fN inF sub opsM lift tDy shD i
    (hM Dy (by simp)) (m := k + 3) (by omega)
  obtain ⟨st, sO, rst, sst⟩ := g_fetch_static pl sp sp' up tr mapC mono fT fN inF sub opsM lift tS
    (Or.inr ⟨_, rfl⟩) i (hM _ (by simp)) (m := k + 3) (by omega)
  have reb := g_empty1T sp (sub sdt.1) (m := k + 3) (by omega)
  -- The dynamic part holds a tuple with a value at the index exactly when the element fetched from it is not empty.
  have neIff : (∃ y, TDen Nd Ty dt y) ↔ ∃ v₁ y v₂, List.length v₁ = i ∧ GDen Nd L N (n + 1) Dy (gwTup (v₁ ++ y :: v₂)) :=
    ⟨fun ⟨y, hy⟩ => let ⟨v₁, v₂, len, h⟩ := sdt.2.2.2 y hy; ⟨v₁, y, v₂, len, h⟩,
      fun ⟨v₁, y, v₂, len, h⟩ => ⟨y, sdt.2.1 v₁ y v₂ len h⟩⟩
  obtain ⟨kd, rkd, skd⟩ : ∃ kd : Bool, Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "tuple") = .ok (boolAtom kd) ∧
      (kd = Bool.false → ∀ u, ¬GDen Nd L N (n + 1) Dy (gwTup u)) := by
    rcases shD with rfl | ⟨DX, rfl⟩
    · exact ⟨Bool.true, rfl, fun h => by cases h⟩
    · refine ⟨(mapLookup DX (.atom "tuple")).isSome, ?_, fun h u hu => ?_⟩
      · cases h : (mapLookup DX (.atom "tuple")).isSome <;>
          simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, boolAtom, h]
      · cases hk : mapLookup DX (.atom "tuple") with
        | none => exact gden_tup_none pl hk u hu
        | some b => rw [hk] at h; cases h
  generalize hrun : Elixir.Module.Types.Descr.«tuple_fetch/2» (D (k + 3)) (.map X) (.integer i) = R
  rw [Elixir.Module.Types.Descr.«tuple_fetch/2».eq_def] at hrun
  simp [Erlang.erlang.«</2», Int.compare_eq_lt, Erlang.maps.«take/2», hD, Elixir.Module.Types.Descr.«tuple_only?/1»,
    Erlang.maps.«remove/2»] at hrun
  simp only [filter_tdyn, filter_dyn, rto, rkd, rdt, rst] at hrun
  by_cases to : ∀ w, ¬GDen Nd L N (n + 1) (.map (rmT (rmDyn X))) w
  rotate_left
  · rw [bp_false.mpr to] at hrun
    have e : Except.ok (Term.atom "badtuple") = R := by
      cases kd <;> simpa [boolAtom, Lynx.Except.andAlso] using hrun
    refine ⟨_, e.symm, iff_of_false (fun ⟨_, _, h⟩ => by cases h) fun ⟨only, _⟩ => to fun w hw => ?_⟩
    obtain ⟨hw', nt⟩ := (gden_rmT pk _ w).mp hw
    obtain ⟨u, rfl⟩ := only w hw'
    exact nt (by rw [gptW_tup])
  rw [bp_true.mpr to] at hrun
  have only : ∀ w, GDen Nd L N (n + 1) (.map (rmDyn X)) w → ∃ u, w = gwTup u := fun w hw => by
    by_cases ht : (gptW (TDA Nd L N (n + 1)) Nd nodeExp w).1.1 = "tuple"
    · exact gw_tuple ht
    · exact absurd ((gden_rmT pk _ w).mpr ⟨hw, ht⟩) (to w)
  cases kd
  · have e : Except.ok (Term.atom "badtuple") = R := by simpa [boolAtom, Lynx.Except.andAlso] using hrun
    refine ⟨_, e.symm, iff_of_false (fun ⟨_, _, h⟩ => by cases h) fun ⟨_, v₁, y, v₂, _, h⟩ => skd rfl _ h⟩
  simp only [boolAtom, Lynx.Except.andAlso] at hrun
  simp only [reb, Lynx.Except.ok_bind] at hrun
  by_cases emp : ∀ w, ¬TDen Nd Ty dt w
  · rw [bp_true.mpr emp] at hrun
    have e : Except.ok (Term.atom "badindex") = R := by simpa [boolAtom] using hrun
    refine ⟨_, e.symm, iff_of_false (fun ⟨_, _, h⟩ => by cases h) fun ⟨_, h⟩ => ?_⟩
    obtain ⟨y, hy⟩ := neIff.mpr h
    exact emp y hy
  rw [bp_false.mpr emp] at hrun
  obtain ⟨c₁, hc₁, -, shc₁, cases₁⟩ := g_dyn_canonGT pk sp mono inF sub lift unf sdt.1
  obtain ⟨c, rc, -⟩ := g_dyn_unionGT pk sp mono fT fN inF sub cg ops lift unf hc₁ shc₁ sst.1

  have rc := rc (k + 3) (by omega)
  have ok : Except.ok (Term.tuple #[boolAtom (sO || dO), c]) = R := by
    rcases cases₁ with rfl | ⟨x, y, z, A, rfl, rfl, sA, uA⟩
    · rcases shc₁ with rfl | ⟨Z, rfl, sZ⟩
      · cases sO <;> cases dO <;> simpa [boolAtom, Lynx.Term.isMember, Lynx.Except.orElse, getMapKeys, rc] using hrun
      · cases sO <;> cases dO <;>
          simpa [boolAtom, Lynx.Term.isMember, Lynx.Except.orElse, getMapKeys_single, sZ, rc] using hrun
    · have gt : getMapKeys [Term.atom "dynamic"] (.tuple #[x, y, z]) = [] := by simp [getMapKeys]
      have dY : Elixir.Module.Types.Descr.«dynamic/1» (D (k + 3)) (.map A) =
          .ok (.map [(.atom "dynamic", .map A)]) := by
        unfold Elixir.Module.Types.Descr.«dynamic/1»; simp [getMapKeys_single, sA]
      rcases uA (k + 3) (by omega) with ⟨e, -⟩ | e | ⟨-, r', rr, ⟨rfl, ta⟩ | rfl⟩
      · cases e
      · cases e
      · cases sO <;> cases dO <;>
          simpa [boolAtom, Lynx.Term.isMember, Lynx.Except.orElse, gt, rr, unfold_term, ta, dY, rc] using hrun
      · cases sO <;> cases dO <;>
          simpa [boolAtom, Lynx.Term.isMember, Lynx.Except.orElse, gt, rr, unfold_map, dY, rc] using hrun
  exact ⟨_, ok.symm, iff_of_true ⟨_, _, rfl⟩ ⟨only, neIff.mp (Classical.not_forall_not.mp emp)⟩⟩

end

/-! The precision law of `tuple_fetch/2`, for any recursive node. -/

/-- `precise?/2` holds of types whose bounds are types of a class with exact checks, the lower bound of the second
included in that of the first, and the upper bound of the first in that of the second. -/
theorem g_prec_bounds {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
    {m : Nat} (hm : K ≤ m) {a b la ua lb ub : Term}
    (rla : Elixir.Module.Types.Descr.«lower_bound/1» (D m) a = .ok la)
    (rua : Elixir.Module.Types.Descr.«upper_bound/1» (D m) a = .ok ua)
    (rlb : Elixir.Module.Types.Descr.«lower_bound/1» (D m) b = .ok lb)
    (rub : Elixir.Module.Types.Descr.«upper_bound/1» (D m) b = .ok ub)
    (tla : Ty la) (tua : Ty ua) (tlb : Ty lb) (tub : Ty ub) (lo : TSub Nd Ty lb la) (up : TSub Nd Ty ua ub) :
    «precise?/2» (D m) a b = .ok (.atom "true") := by
  have s₁ : Elixir.Module.Types.Descr.«subtype?/2» (D m) lb la = .ok (.atom "true") := by
    rw [sub2_eq, g_sub3T sp tlb tla hm, bp_true.mpr lo]; rfl
  have s₂ : Elixir.Module.Types.Descr.«subtype?/2» (D m) ua ub = .ok (.atom "true") := by
    rw [sub2_eq, g_sub3T sp tua tub hm, bp_true.mpr up]; rfl
  unfold «precise?/2»
  simp [rla, rua, rlb, rub, s₁, s₂, Lynx.Except.andAlso]

/-- The literal bounds of a gradual type of a group, for `tuple_fetch/2`. -/
theorem fetch_levels_any {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀) {a : Term}
    (ga : GG Nd L N (n + 1) a) :
    ∃ M, ∀ X, a = .map X → ∀ Y, (Y = .map (rmDyn X) ∨ mapLookup X (.atom "dynamic") = some Y) → ∀ B b, Y = .map B →
      mapLookup B (.atom "tuple") = some b → Bdd (TLit (TDA Nd L N n)) b → ∀ K' lines,
        (∀ m, K' ≤ m → Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_with_negations/1» (D m) b =
          .ok (Term.list lines)) → fcost lines ≤ M := by
  rcases ga.shape with rfl | ⟨X, rfl⟩
  · exact ⟨0, fun X e => by cases e⟩
  obtain ⟨M, h⟩ := fetch_levels pl X
  exact ⟨M, fun X' e => by cases e; exact h⟩

/-- The fetches from less precise gradual tuples of a group that keep the dynamic part are less precise, and optional
when the precise one is. -/
theorem g_fetch_precise {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple tuple₂ : Term} (ct : Canonical tuple) (ct₂ : Canonical tuple₂) (i : Nat) :
    ∃ B, ∀ m, B ≤ m →
      «arrows_gradual?/2» (D m) tuple (.tuple #[.integer n, node]) = .ok (.atom "true") →
      «arrows_gradual?/2» (D m) tuple₂ (.tuple #[.integer n, node]) = .ok (.atom "true") →
      «precise?/2» (D m) tuple tuple₂ = .ok (.atom "true") →
      (∀ X, tuple = .map X → mapLookup X (.atom "dynamic") ≠ none →
        ∃ X₂, tuple₂ = .map X₂ ∧ mapLookup X₂ (.atom "dynamic") ≠ none) →
      (∃ fl ty, Elixir.Module.Types.Descr.«tuple_fetch/2» (D m) tuple (.integer i) = .ok (.tuple #[fl, ty])) →
      ∃ fl ty fl₂ ty₂, Elixir.Module.Types.Descr.«tuple_fetch/2» (D m) tuple (.integer i) = .ok (.tuple #[fl, ty]) ∧
        Elixir.Module.Types.Descr.«tuple_fetch/2» (D m) tuple₂ (.integer i) = .ok (.tuple #[fl₂, ty₂]) ∧
        (fl = .atom "true" ∨ fl = .atom "false") ∧ (fl₂ = .atom "true" ∨ fl₂ = .atom "false") ∧
        (fl = .atom "true" → fl₂ = .atom "true") ∧ «precise?/2» (D m) ty ty₂ = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_fold_setup cn rn [tuple, tuple₂]
  obtain ⟨K₀, pl⟩ := pkL n
  have pk := pl.pk
  by_cases ex : ∃ m₀, K₀ ≤ m₀ ∧
      «arrows_gradual?/2» (D m₀) tuple (.tuple #[.integer n, node]) = .ok (.atom "true") ∧
      «arrows_gradual?/2» (D m₀) tuple₂ (.tuple #[.integer n, node]) = .ok (.atom "true")
  rotate_left
  · exact ⟨K₀, fun m hm h h₂ => absurd ⟨m, hm, h, h₂⟩ ex⟩
  obtain ⟨m₀, hm₀, h₀, h₀'⟩ := ex
  have gT := gg_of_gradual cn mt n pk hm₀ h₀ ct (hx _ (by simp))
  have gT₂ := gg_of_gradual cn mt n pk hm₀ h₀' ct₂ (hx _ (by simp))
  obtain ⟨M₁, hM₁⟩ := fetch_levels_any pl gT
  obtain ⟨M₂, hM₂⟩ := fetch_levels_any pl gT₂
  obtain ⟨K, Kp, Kl, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, cg, ops, lift⟩ :=
    lev (n + 1) (M₁ + M₂ + 1)
  have tyA : ∀ {x}, TDA Nd L N (n + 1) x → Ty x := fun h => sub (inF h)
  have opsM : ∀ i, i < M₁ + M₂ → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [] :=
    fun i hi => ops i (by omega)
  -- The bounds of the levels, for both inputs.
  have bnd₁ : ∀ X, tuple = .map X → ∀ Y ∈ [Term.map (rmDyn X)] ++ (match mapLookup X (.atom "dynamic") with
      | some Dy => [Dy] | none => []), ∀ B b, Y = .map B → mapLookup B (.atom "tuple") = some b →
      Bdd (TLit (TDA Nd L N n)) b → ∀ lines, (∀ m, K₀ + K₀ + 3 + Kp + Kl + K + 2 ≤ m →
        Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_with_negations/1» (D m) b = .ok (Term.list lines)) →
      fcost lines ≤ M₁ + M₂ := by
    intro X e Y mY B b eY hb wb lines r
    have : Y = .map (rmDyn X) ∨ mapLookup X (.atom "dynamic") = some Y := by
      rcases List.mem_append.mp mY with h | h
      · exact Or.inl (by simpa using h)
      · cases hD : mapLookup X (.atom "dynamic") with
        | none => rw [hD] at h; cases h
        | some Dy => rw [hD] at h; simp at h; exact Or.inr (by rw [h])
    have := hM₁ X e Y this B b eY hb wb _ lines r; omega
  have bnd₂ : ∀ X, tuple₂ = .map X → ∀ Y ∈ [Term.map (rmDyn X)] ++ (match mapLookup X (.atom "dynamic") with
      | some Dy => [Dy] | none => []), ∀ B b, Y = .map B → mapLookup B (.atom "tuple") = some b →
      Bdd (TLit (TDA Nd L N n)) b → ∀ lines, (∀ m, K₀ + K₀ + 3 + Kp + Kl + K + 2 ≤ m →
        Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_with_negations/1» (D m) b = .ok (Term.list lines)) →
      fcost lines ≤ M₁ + M₂ := by
    intro X e Y mY B b eY hb wb lines r
    have : Y = .map (rmDyn X) ∨ mapLookup X (.atom "dynamic") = some Y := by
      rcases List.mem_append.mp mY with h | h
      · exact Or.inl (by simpa using h)
      · cases hD : mapLookup X (.atom "dynamic") with
        | none => rw [hD] at h; cases h
        | some Dy => rw [hD] at h; simp at h; exact Or.inr (by rw [h])
    have := hM₂ X e Y this B b eY hb wb _ lines r; omega
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + 6, fun m hm _ _ pr kd ⟨fl, ty, run⟩ => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  obtain ⟨lo, upI⟩ := gg_precise_ok pk gT gT₂ (by omega) pr
  rcases gT.shape with rfl | ⟨X, rfl⟩
  · simp [fetch_term] at run
  obtain ⟨tS, tD⟩ := gg_parts pl gT
  -- The bounds of a static result.
  have stat : ∀ {e : Term} {j : Nat}, F j e → ∃ c, Ty c ∧ (∀ w, TDen Nd Ty c w ↔ TDen Nd Ty e w) ∧
      Elixir.Module.Types.Descr.«upper_bound/1» (D (k + 3)) e = .ok c ∧
      Elixir.Module.Types.Descr.«lower_bound/1» (D (k + 3)) e = .ok c := fun he =>
    let ⟨c, tc, sc, _, ub, lb⟩ := g_static_bounds pk sp lift unf tyA (sub he) k
    ⟨c, tc, sc, ub, lb⟩
  cases hD : mapLookup X (.atom "dynamic") with
  | none =>
    -- A static precise type: its tuples are all long enough.
    have tX : TDA Nd L N (n + 1) (.map X) := by rw [← rmDyn_static hD]; exact tS
    have lX : lower (.map X) = .map X := lower_static hD
    have uX : upper (.map X) = .map X := upper_static hD
    rw [lX] at lo
    rw [uX] at upI
    obtain ⟨res, run', ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨e, rfl, he, only, long, sE, bE⟩⟩ := g_fetch pl sp sp' up tr mapC mono inF
      sub opsM lift tX hD i (fun b hb wb lines r => bnd₁ X rfl (.map (rmDyn X)) (by simp) (rmDyn X) b rfl
        (by rw [rmDyn_static hD]; exact hb) wb lines r)
      (m := k + 3) (by omega)
    · rw [run] at run'; cases run'
    · rw [run] at run'; cases run'
    rw [run] at run'
    simp only [Except.ok.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at run'
    obtain ⟨rfl, hty⟩ := run'
    subst ty
    obtain ⟨c, tc, sc, ubc, lbc⟩ := stat he
    rcases gT₂.shape with rfl | ⟨X₂, rfl⟩
    · exfalso
      obtain ⟨u, hu⟩ := only.1 ⟨.atm .nil, wf_atm _⟩ (lo _ ((tyBase pk.gc).den_term _))
      have := congrArg Subtype.val hu
      simp [gwTup] at this
    obtain ⟨tS₂, tD₂⟩ := gg_parts pl gT₂
    cases hD₂ : mapLookup X₂ (.atom "dynamic") with
    | none =>
      have tX₂ : TDA Nd L N (n + 1) (.map X₂) := by rw [← rmDyn_static hD₂]; exact tS₂
      rw [lower_static hD₂] at lo
      rw [upper_static hD₂] at upI
      obtain ⟨res, run₂, ⟨rfl, nonly⟩ | ⟨rfl, -, u, hu, len⟩ | ⟨e₂, rfl, he₂, -, -, sE₂, bE₂⟩⟩ := g_fetch pl sp sp' up tr
        mapC mono inF sub opsM lift tX₂ hD₂ i
        (fun b hb wb lines r => bnd₂ X₂ rfl (.map (rmDyn X₂)) (by simp) (rmDyn X₂) b rfl
          (by rw [rmDyn_static hD₂]; exact hb) wb lines r)
        (m := k + 3) (by omega)
      · exfalso
        obtain ⟨u, hu⟩ := only.2
        exact nonly ⟨fun w hw => only.1 w (lo w hw), u, upI _ hu⟩
      · exact absurd (long u (lo _ hu)) (by omega)
      obtain ⟨c₂, tc₂, sc₂, ubc₂, lbc₂⟩ := stat he₂
      refine ⟨.atom "false", e, .atom "false", e₂, run, run₂, Or.inr rfl, Or.inr rfl, fun h => absurd h (by simp), ?_⟩
      refine g_prec_bounds sp (by omega) lbc ubc lbc₂ ubc₂ tc tc tc₂ tc₂ (fun y h => ?_) (fun y h => ?_)
      · obtain ⟨v₁, v₂, len, h⟩ := bE₂ y ((sc₂ y).mp h)
        exact (sc y).mpr (sE v₁ y v₂ len (lo _ h))
      · obtain ⟨v₁, v₂, len, h⟩ := bE y ((sc y).mp h)
        exact (sc₂ y).mpr (sE₂ v₁ y v₂ len (upI _ h))
    | some Dy₂ =>
      have eU₂ : upper (.map X₂) = Dy₂ := upper_dyn hD₂
      rw [eU₂] at upI
      simp only [lower] at lo
      have hb₂ := bnd₂ X₂ rfl
      simp only [hD₂, List.singleton_append] at hb₂
      obtain ⟨res, run₂, iff⟩ := g_fetch_run pl sp sp' up tr mapC mono fT fN inF sub cg ops lift unf gT₂ hD₂ i
        (fun Y mY => hb₂ Y (by simpa using mY)) (m := k + 3) (by omega)
      have pair : ∃ fl ty, res = .tuple #[fl, ty] := by
        refine iff.mpr ⟨fun w hw => only.1 w (lo w hw), ?_⟩
        obtain ⟨u, hu⟩ := only.2
        have lu := long u hu
        refine ⟨u.take i, u[i], u.drop (i + 1), by simp; omega, upI _ ?_⟩
        rwa [show u.take i ++ u[i] :: u.drop (i + 1) = u by simp]
      obtain ⟨fl₂, ty₂, rfl⟩ := pair
      obtain ⟨dt, dO, st, sO, ⟨-, sd₁, -, -⟩, ⟨-, -, -, ss₃⟩, -, rfl, gR, lR, uR, sl, su⟩ :=
        g_fetch_grad pl sp sp' up tr mapC mono fT fN inF sub cg ops lift unf gT₂ hD₂ i
          (fun Y mY => hb₂ Y (by simpa using mY)) (m := k + 3) (by omega) run₂
      refine ⟨.atom "false", e, _, ty₂, run, run₂, Or.inr rfl, by cases sO <;> cases dO <;> simp [boolAtom],
        fun h => absurd h (by simp),
        g_prec_bounds sp (by omega) lbc ubc (lower_bound_run gR.shape) (upper_bound_run (GGT.ubGN gR)) tc tc
          (sub lR) (sub uR) (fun y h => ?_) (fun y h => ?_)⟩
      · obtain ⟨v₁, v₂, len, h⟩ := ss₃ y ((sl y).mp h)
        exact (sc y).mpr (sE v₁ y v₂ len (lo _ h))
      · obtain ⟨v₁, v₂, len, h⟩ := bE y ((sc y).mp h)
        exact (su y).mpr (Or.inl (sd₁ v₁ y v₂ len (upI _ h)))
  | some Dy =>
    -- A gradual precise type: the less precise one keeps a dynamic part.
    obtain ⟨X₂, rfl, hD₂'⟩ := kd X rfl (by rw [hD]; simp)
    obtain ⟨Dy₂, hD₂⟩ := Option.ne_none_iff_exists'.mp hD₂'
    have eU : upper (.map X) = Dy := upper_dyn hD
    have eU₂ : upper (.map X₂) = Dy₂ := upper_dyn hD₂
    rw [eU, eU₂] at upI
    simp only [lower] at lo
    have inv : ∀ w, GDen Nd L N (n + 1) (.map (rmDyn X)) w → GDen Nd L N (n + 1) Dy w := fun w h => by
      have := gT.inv w (show GDen Nd L N (n + 1) (lower (.map X)) w from h)
      rwa [eU] at this
    have hb₁ := bnd₁ X rfl
    simp only [hD, List.singleton_append] at hb₁
    have hb₂ := bnd₂ X₂ rfl
    simp only [hD₂, List.singleton_append] at hb₂
    obtain ⟨res, run', iff⟩ := g_fetch_run pl sp sp' up tr mapC mono fT fN inF sub cg ops lift unf gT hD i
      (fun Y mY => hb₁ Y (by simpa using mY)) (m := k + 3) (by omega)
    rw [run] at run'
    cases run'
    obtain ⟨only, v₁₀, y₀, v₂₀, len₀, h₀⟩ := iff.mp ⟨_, _, rfl⟩
    obtain ⟨dt, dO, st, sO, ⟨-, sd₁, sd₂, sd₃⟩, ⟨-, ss₁, ss₂, ss₃⟩, -, rfl, gR, lR, uR, sl, su⟩ :=
      g_fetch_grad pl sp sp' up tr mapC mono fT fN inF sub cg ops lift unf gT hD i
        (fun Y mY => hb₁ Y (by simpa using mY)) (m := k + 3) (by omega) run
    obtain ⟨res, run₂, iff₂⟩ := g_fetch_run pl sp sp' up tr mapC mono fT fN inF sub cg ops lift unf gT₂ hD₂ i
      (fun Y mY => hb₂ Y (by simpa using mY)) (m := k + 3) (by omega)
    obtain ⟨fl₂, ty₂, rfl⟩ := iff₂.mpr ⟨fun w hw => only w (lo w hw), v₁₀, y₀, v₂₀, len₀, upI _ h₀⟩
    obtain ⟨dt₂, dO₂, st₂, sO₂, ⟨-, sd₁', sd₂', -⟩, ⟨-, -, -, ss₃'⟩, -, rfl, gR₂, lR₂, uR₂, sl₂, su₂⟩ :=
      g_fetch_grad pl sp sp' up tr mapC mono fT fN inF sub cg ops lift unf gT₂ hD₂ i
        (fun Y mY => hb₂ Y (by simpa using mY)) (m := k + 3) (by omega) run₂
    refine ⟨_, _, _, _, run, run₂, by cases sO <;> cases dO <;> simp [boolAtom],
      by cases sO₂ <;> cases dO₂ <;> simp [boolAtom], fun h => ?_,
      g_prec_bounds sp (by omega) (lower_bound_run gR.shape) (upper_bound_run (GGT.ubGN gR))
        (lower_bound_run gR₂.shape) (upper_bound_run (GGT.ubGN gR₂)) (sub lR) (sub uR) (sub lR₂) (sub uR₂)
        (fun y h => ?_) (fun y h => ?_)⟩
    · -- A short tuple of the precise type is a short tuple of the dynamic part of the less precise one.
      have dO₂t : dO₂ = Bool.true := by
        have short : ∃ v, GDen Nd L N (n + 1) Dy (gwTup v) ∧ List.length v ≤ i := by
          cases sO <;> cases dO <;> simp [boolAtom] at h
          · exact sd₂.mp rfl
          · obtain ⟨v, hv, len⟩ := ss₂.mp rfl; exact ⟨v, inv _ hv, len⟩
          · exact sd₂.mp rfl
        obtain ⟨v, hv, len⟩ := short
        exact sd₂'.mpr ⟨v, upI _ hv, len⟩
      subst dO₂t
      cases sO₂ <;> rfl
    · obtain ⟨v₁, v₂, len, h⟩ := ss₃' y ((sl₂ y).mp h)
      exact (sl y).mpr (ss₁ v₁ y v₂ len (lo _ h))
    · rcases (su y).mp h with h | h
      · obtain ⟨v₁, v₂, len, h⟩ := sd₃ y h
        exact (su₂ y).mpr (Or.inl (sd₁' v₁ y v₂ len (upI _ h)))
      · obtain ⟨v₁, v₂, len, h⟩ := ss₃ y h
        exact (su₂ y).mpr (Or.inl (sd₁' v₁ y v₂ len (upI _ (inv _ h))))

end Elixir.STTDescrProofsTest.Nest
