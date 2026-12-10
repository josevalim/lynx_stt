module

public import Erlang.program
public import RecGroupGradIns

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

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
    obtain ⟨Us, -, -, -, calls⟩ := static_unionT sp eR rT oa hA hB sA sB hk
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
  obtain ⟨c, rc, gc, rr, lo, up⟩ := ggR_opt_union sp eR rT oa rcong rt ga gb ela eua elb eub (m := Ke + 2)
    (Nat.le_refl _)
  exact ⟨c, fun m hm => (ggR_opt_union_same sp eR rT oa ga gb ela eua elb eub hm).trans rc, gc, rr, lo, up⟩

end

/-! `opt_union/2` of a type with only a dynamic part and a static type of the top level of a fold, uniform. -/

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
include pk sp mono fT fN inF sub cg ops lift unf

/-- `g_dyn_unionGT`, one result at every call depth from a bound on. -/
theorem g_dyn_unionGTU {c₁ r₂ : Term} (hc₁ : F M c₁)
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

end Elixir.STTDescrProofsTest.Nest
