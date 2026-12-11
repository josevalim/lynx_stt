module

public import Erlang.program
public import RecGroupLaws
public import FunctionApply

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Static function application on the types with arrows of a recursive group: functions of depth `j + 1`, whose
arrows are between types of depth `j`, applied to static arguments of depth `j`. The values are the well-formed values
of the group, with the semantics of depth `j + 1`. -/

/-- What static applications need of a group at a depth `j`: the package of depth `j + 1`, the types of depth `j`
as element types and their domains for the function checks with no seen set, and domains of arrows under the deep
invariant. -/
structure GAPkg (Nd L : List Term) (N j K : Nat) : Prop where
  pk : GPkg Nd L N (j + 1) K
  pk0 : GPkg Nd L N j K
  fe : FunElem (TDA Nd L N j) (GDen Nd L N (j + 1)) K (.map [])
  fd : FunDom (fun t => TDA Nd L N (j + 1) t ∧ TupOnly t) (TDA Nd L N j) (GDen Nd L N (j + 1))
    (fun t x => GDen Nd L N (j + 1) t (gwTup x)) K (.map []) (DomH N L)
  dc : DomClosed N L
  unf0 : ∀ {a : Term} {A : List (Term × Term)}, TDA Nd L N j a → (∀ m, 3 ≤ m → Unf (D m) a A) →
    TDA Nd L N j (.map A)

/-- The nodes `recursive_node?/1` accepts have groups whose packages of static application exist at every depth,
under a deep invariant covering the terms `extra`. -/
theorem recursive_group_apkg {e : Term} (ce : Canonical e) (h : «recursive_node?/1» e = .ok Term.true)
    (extra : List Term) :
    ∃ (Nd L : List Term) (N : Nat), e ∈ Nd ∧ (∀ t ∈ extra, HashD N (· ∈ L) t) ∧ ∀ j, ∃ K, GAPkg Nd L N j K := by
  obtain ⟨k, n, S, A, rfl, env, hn, dis⟩ := recursive_node_spec ce h
  obtain ⟨L₀, N, g₀, hx⟩ := group_ok_ext (k := k) env hn extra
  obtain ⟨g, dc⟩ := group_dom g₀
  have no := nodesOk_of env hn dis g
  refine ⟨groupNodes k S A n, L₀ ++ domLits L₀, N, root_mem,
    fun t mt => closed_mono (fun x m => List.mem_append_left _ m) (Nat.le_refl _) (hx t mt), fun j => ?_⟩
  obtain ⟨K, ex⟩ := claim_all (d' := j + 1) g no dc (j + 1) (Nat.le_refl _)
  obtain ⟨K0, ex0⟩ := claim_all (d' := j) g no dc j (Nat.le_refl _)
  obtain ⟨K', gcs⟩ := gclassA_uniform g no (j + 1)
  obtain ⟨Ke, fe⟩ := funElemA g no (d' := j + 1) (j := j) (by omega) (claim_all g no dc j (by omega))
  obtain ⟨Kd, fd⟩ := domA g no (d' := j + 1) (j := j) (Nat.le_refl _)
    (fun i hi => claim_all g no dc i (by omega))
  refine ⟨K + K0 + K' + Ke + Kd, ⟨(gcs (j + 1) (Nat.le_refl _)).monoK (by omega),
    (ex [] (invA_nil (j + 1))).mono (by omega),
    fun T t => tda_mono (Nat.zero_le _) (tda_zero (td_tyT g no 0 T t)), g.hN, g.leaf⟩,
    ⟨(gcs j (by omega)).monoK (by omega), (ex0 [] (invA_nil j)).mono (by omega),
    fun T t => tda_mono (Nat.zero_le _) (tda_zero (td_tyT g no 0 T t)), g.hN, g.leaf⟩,
    (fe (invA_nil j)).mono (by omega), (fd (invA_nil j) fun e me => by simp at me).mono (by omega), dc,
    fun ha uA => unfA g no ha uA⟩

section
variable {Nd L : List Term} {N j K : Nat} (ap : GAPkg Nd L N j K)
include ap

theorem GAPkg.shape : ∀ n ∈ Nd, IsNode n := ap.pk.gc.shape

omit ap in
theorem tda_up {a : Term} (h : TDA Nd L N j a) : TDA Nd L N (j + 1) a := tda_mono (Nat.le_succ j) h

theorem GAPkg.cg : DenCongr (TDA Nd L N (j + 1)) (GDen Nd L N (j + 1)) := gdw_cg ap.pk.gc

theorem GAPkg.static {a : Term} (ha : TDA Nd L N (j + 1) a) : Static a := by
  rcases ap.pk.gc.cases ha with rfl | mn | ⟨M, rfl, sM⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (ap.pk.gc.shape a mn))
  · exact Or.inr (Or.inl ⟨M, rfl, sM.static⟩)

end

/-! Function points of the values of a group. -/

/-- The name of the point of a value. -/
noncomputable abbrev gname (Nd L : List Term) (N j : Nat) (w : GW) : String :=
  (gptW (TDA Nd L N (j + 1)) Nd nodeExp w).1.1

/-- Functions of arity `a`, as rows of values, in the function field of a map. -/
def FunInG (Nd L : List Term) (N j : Nat) (X : List (Term × Term)) (a : Nat) (g : List (FunSem.Row GW)) : Prop :=
  ∃ F, mapLookup X (.atom "fun") = some F ∧
    arityOf F (.integer a) (valF (TDA Nd L N (j + 1)) (GDen Nd L N (j + 1)) g) = Bool.true

section
variable {Nd L : List Term} {N j K : Nat} (ap : GAPkg Nd L N j K)
include ap

theorem gden_fn {X : List (Term × Term)} (a : Nat) (g : List (FunSem.Row GW)) (vg : ∀ r ∈ g, FunSem.ValidRow a r) :
    GDen Nd L N (j + 1) (.map X) (gwFn' a g vg) ↔ FunInG Nd L N j X a g := by
  dsimp only [GDen]
  rw [gdw_map_iff ap.pk.gc, gptW_fn']
  simp only [FunInG]
  cases h : mapLookup X (.atom "fun") with
  | none => simp [dn_none]
  | some F => simp [dn_fun]

theorem gw_fun_pt (w : GW) (h : gname Nd L N j w = "fun") : ∃ (a : Nat) (g : List (FunSem.Row GW)),
    (∀ r ∈ g, FunSem.ValidRow a r) ∧ ∀ X : List (Term × Term), (GDen Nd L N (j + 1) (.map X) w ↔ FunInG Nd L N j X a g) := by
  have e := gdw_map_iff ap.pk.gc (X := []) w
  have key : ∀ X : List (Term × Term), GDen Nd L N (j + 1) (.map X) w ↔
      dn (gptW (TDA Nd L N (j + 1)) Nd nodeExp w).1.1
        (mapLookup X (.atom (gptW (TDA Nd L N (j + 1)) Nd nodeExp w).1.1))
        (gptW (TDA Nd L N (j + 1)) Nd nodeExp w).1.2 = Bool.true := fun X => gdw_map_iff ap.pk.gc w
  clear e
  simp only [gname] at h
  generalize gptW (TDA Nd L N (j + 1)) Nd nodeExp w = q at key h
  obtain ⟨⟨name, p⟩, mem, ok⟩ := q
  simp only at h key
  subst h
  obtain ⟨a, g, ea, vg, eρ⟩ := ok.2.2.2.2.2 rfl
  refine ⟨a, g, vg, fun X => ?_⟩
  rw [key]
  simp only [FunInG]
  cases hl : mapLookup X (.atom "fun") with
  | none => simp [dn_none]
  | some F => simp only at ea eρ; simp [dn_fun, ea, eρ]

/-- Inclusion of maps over their function values and their other values. -/
theorem gsub_funs {X Y : List (Term × Term)} :
    GSub Nd L N (j + 1) (.map X) (.map Y) ↔
      (∀ w, gname Nd L N j w ≠ "fun" → GDen Nd L N (j + 1) (.map X) w → GDen Nd L N (j + 1) (.map Y) w) ∧
      ∀ (a : Nat) g, (∀ r ∈ g, FunSem.ValidRow a r) → FunInG Nd L N j X a g → FunInG Nd L N j Y a g := by
  constructor
  · intro h
    exact ⟨fun w _ hw => h w hw, fun a g vg hx => (gden_fn ap a g vg).mp (h _ ((gden_fn ap a g vg).mpr hx))⟩
  · rintro ⟨h₁, h₂⟩ w hw
    by_cases f : gname Nd L N j w = "fun"
    · obtain ⟨a, g, vg, e⟩ := gw_fun_pt ap w f
      rw [e] at hw ⊢
      exact h₂ a g vg hw
    · exact h₁ w f hw

end

/-! The maps of the static applications. -/

theorem hashD_filter {N : Nat} {Lf : Term → Prop} {X : List (Term × Term)} (p : Term × Term → Bool)
    (h : HashD N Lf (.map X)) : HashD N Lf (.map (X.filter p)) := by
  cases h with
  | map _ h₁ h₂ h₃ =>
    exact .map _ (fun e me => h₁ e (List.mem_filter.mp me).1) (fun e me => h₂ e (List.mem_filter.mp me).1)
      (fun e me => h₃ e (List.mem_filter.mp me).1)

section
variable {Nd L : List Term} {N j K : Nat} (ap : GAPkg Nd L N j K)
include ap

/-- Maps with arrows of depth `j + 1` are static maps over the types of depth `j`. -/
theorem ga_fields {X : List (Term × Term)} (hX : TDA Nd L N (j + 1) (.map X)) : DescrT Nd L N j X :=
  tda_succ_fields ap.shape hX

/-- `fun_only?/1` checks that a map holds no value of other kinds than functions. -/
theorem ga_fun_only {X : List (Term × Term)} (hX : TDA Nd L N (j + 1) (.map X)) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«fun_only?/1» (D m) (.map X) =
      .ok (boolAtom (bp (∀ w, gname Nd L N j w ≠ "fun" → ¬GDen Nd L N (j + 1) (.map X) w))) := by
  classical
  have sX := ga_fields ap hX
  let Y := X.filter fun e => !decide (Term.compareExact (Term.fuel (.atom "fun") e.1) (.atom "fun") e.1 = .eq)
  have sY : DescrT Nd L N j Y := by
    refine ⟨fun q h => ?_, fun name x h => ?_⟩
    · rw [lookup_drop_fun] at h
      split at h
      · cases h
      · exact sX.keys q h
    · rw [lookup_drop_fun] at h
      split at h
      · cases h
      · exact sX.fields name x h
  have tY : TDA Nd L N (j + 1) (.map Y) := tda_map sY (hashD_filter _ (tda_hashD hX))
  have eY : ∀ w, GDen Nd L N (j + 1) (.map Y) w ↔ gname Nd L N j w ≠ "fun" ∧ GDen Nd L N (j + 1) (.map X) w := by
    intro w
    dsimp only [GDen]
    rw [gdw_map_iff ap.pk.gc, gdw_map_iff ap.pk.gc, lookup_drop_fun]
    by_cases f : gname Nd L N j w = "fun"
    · simp only [gname] at f
      rw [ite_eq_left (by rw [f])]; simp [f, dn_none]
    · simp only [gname] at f
      rw [ite_eq_right (by simp [f])]; simp [f]
  simp only [Elixir.Module.Types.Descr.«fun_only?/1», Erlang.maps.«remove/2», Lynx.Except.ok_bind, equalExact_eq_decide]
  rw [g_empty1 ap.pk tY hm]
  congr 2
  exact bp_congr ⟨fun h w f d => h w ((eY w).mpr ⟨f, d⟩), fun h w d => h w ((eY w).mp d).1 ((eY w).mp d).2⟩

omit ap in
/-- The arrow from arguments to a return, as a map of the group one depth up, when hashed. -/
theorem ga_arrow (args : List Term) (hargs : ∀ a ∈ args, TDA Nd L N j a) {ret : Term} (hret : TDA Nd L N j ret)
    (k : Int)
    (hh : HashD N (· ∈ L) (.map [(.atom "fun", .tuple #[.atom "union",
      .map [(.integer args.length, .tuple #[.integer k, Term.list args, ret])]])])) :
    TDA Nd L N (j + 1) (.map [(.atom "fun", .tuple #[.atom "union",
      .map [(.integer args.length, .tuple #[.integer k, Term.list args, ret])]])]) := by
  refine tda_map ⟨fun q h => ?_, fun name x h => ?_⟩ hh
  · by_cases e : compareExact (fuel q (.atom "fun")) q (.atom "fun") = .eq
    · exact ⟨"fun", by simp [names], (compareExact_eq_atom _ _).mp e⟩
    · simp [mapLookup, e] at h
  · by_cases e : name = "fun"
    · subst e
      simp [mapLookup] at h
      subst h
      refine Or.inr (Or.inr (Or.inl ⟨rfl, Bool.true, _, rfl, by simp, fun q v hv => ?_, fun q hq => ?_⟩))
      · by_cases eq : compareExact (fuel q (.integer args.length)) q (.integer args.length) = .eq
        · simp [mapLookup, eq] at hv
          subst hv
          rw [compareExact_eq_integer] at eq
          subst eq
          exact Bdd.leaf_iff.mpr ⟨args.length, rfl, k, args, ret, rfl, rfl, hargs, hret⟩
        · simp [mapLookup, eq] at hv
      · by_cases eq : compareExact (fuel q (.integer args.length)) q (.integer args.length) = .eq
        · exact ⟨args.length, (compareExact_eq_integer _ _).mp eq⟩
        · simp [mapLookup, eq] at hq
    · simp [mapLookup, e] at h

theorem ga_funIn_arrow (args : List Term) (hargs : ∀ a ∈ args, TDA Nd L N j a) {ret : Term}
    (hret : TDA Nd L N j ret) (k : Int) (a : Nat) (g : List (FunSem.Row GW)) :
    FunInG Nd L N j [(.atom "fun", .tuple #[.atom "union", .map [(.integer args.length,
      .tuple #[.integer k, Term.list args, ret])]])] a g ↔
      a = args.length ∧ ∀ r ∈ g, FunSem.Allows (args.map (GDen Nd L N (j + 1)), GDen Nd L N (j + 1) ret) r := by
  simp only [FunInG, mapLookup, List.find?_cons, compareExact_eq_atom, decide_true, Option.map_some,
    Option.some.injEq, exists_eq_left', arityOf, equalExact_eq_decide]
  by_cases e : a = args.length
  · subst e
    simp [valF_iff ap.cg g (fun x mx => tda_up (hargs x mx)) (tda_up hret)]
  · have : decide ((a : Int) = (args.length : Int)) = Bool.false := by simp; omega
    simp [this, e]

omit ap in
theorem ga_funIn_top (a b : Nat) (g : List (FunSem.Row GW)) :
    FunInG Nd L N j [(.atom "fun", .tuple #[.atom "union", .map [(.integer b, .atom "bdd_top")]])] a g ↔ a = b := by
  by_cases e : a = b
  · subst e; simp [FunInG, mapLookup, arityOf]
  · have : decide ((a : Int) = (b : Int)) = Bool.false := by simp; omega
    simp [FunInG, mapLookup, arityOf, this, e]

omit ap in
/-- The top function of an arity, as a map of the group one depth up, when hashed. -/
theorem ga_top (b : Nat)
    (hh : HashD N (· ∈ L) (.map [(.atom "fun", .tuple #[.atom "union", .map [(.integer b, .atom "bdd_top")]])])) :
    TDA Nd L N (j + 1) (.map [(.atom "fun", .tuple #[.atom "union", .map [(.integer b, .atom "bdd_top")]])]) := by
  refine tda_map ⟨fun q h => ?_, fun name x h => ?_⟩ hh
  · by_cases e : compareExact (fuel q (.atom "fun")) q (.atom "fun") = .eq
    · exact ⟨"fun", by simp [names], (compareExact_eq_atom _ _).mp e⟩
    · simp [mapLookup, e] at h
  · by_cases e : name = "fun"
    · subst e
      simp [mapLookup] at h
      subst h
      refine Or.inr (Or.inr (Or.inl ⟨rfl, Bool.true, _, rfl, by simp, fun q v hv => ?_, fun q hq => ?_⟩))
      · by_cases eq : compareExact (fuel q (.integer b)) q (.integer b) = .eq
        · simp [mapLookup, eq] at hv
          subst hv
          simp [Bdd]
        · simp [mapLookup, eq] at hv
      · by_cases eq : compareExact (fuel q (.integer b)) q (.integer b) = .eq
        · exact ⟨b, (compareExact_eq_integer _ _).mp eq⟩
        · simp [mapLookup, eq] at hq
    · simp [mapLookup, e] at h

omit ap in
/-- The top function type, as a map of the group one depth up, when hashed. -/
theorem ga_funTop (hh : HashD N (· ∈ L) (.map [(.atom "fun", funTopT)])) :
    TDA Nd L N (j + 1) (.map [(.atom "fun", funTopT)]) := by
  refine tda_map ⟨fun q h => ?_, fun name x h => ?_⟩ hh
  · by_cases e : compareExact (fuel q (.atom "fun")) q (.atom "fun") = .eq
    · exact ⟨"fun", by simp [names], (compareExact_eq_atom _ _).mp e⟩
    · simp [mapLookup, e] at h
  · by_cases e : name = "fun"
    · subst e
      simp [mapLookup] at h
      subst h
      exact Or.inr (Or.inr (Or.inl ⟨rfl, funA_top⟩))
    · simp [mapLookup, e] at h

theorem ga_den_funTop (w : GW) :
    GDen Nd L N (j + 1) (.map [(.atom "fun", funTopT)]) w ↔ gname Nd L N j w = "fun" := by
  dsimp only [GDen]
  rw [gdw_map_iff ap.pk.gc]
  by_cases e : gname Nd L N j w = "fun"
  · simp only [gname] at e; simp [mapLookup, e, dn_funTop]
  · simp only [gname] at e; simp [mapLookup, e, dn_none]

/-- Subtyping of static types of the group one depth up is exact. -/
theorem ga_sub {a b : Term} (ha : TDA Nd L N (j + 1) a) (hb : TDA Nd L N (j + 1) b) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (boolAtom (bp (GSub Nd L N (j + 1) a b))) := by
  rw [sub2_eq, g_sub3 ap.pk ha hb hm]

/-- Subtyping of domains compares the lists of values they hold. -/
theorem ga_dom_sub {a b : Term} (ha : TDA Nd L N (j + 1) a ∧ TupOnly a) (hb : TDA Nd L N (j + 1) b ∧ TupOnly b)
    {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (boolAtom (bp (∀ x,
      GDen Nd L N (j + 1) a (gwTup x) → GDen Nd L N (j + 1) b (gwTup x)))) := by
  rw [ga_sub ap ha.1 hb.1 hm]
  unfold GSub GDen
  rw [bp_congr (tupOnly_sub ap.pk.gc ha.2)]

omit ap in
theorem tupOnly_static {a : Term} (h : TupOnly a) : ∃ X, a = .map X ∧ mapLookup X (.atom "dynamic") = none := by
  obtain ⟨X, rfl, keys⟩ := h
  refine ⟨X, rfl, ?_⟩
  cases e : mapLookup X (.atom "dynamic") with
  | none => rfl
  | some _ => have := keys _ (by rw [e]; rfl); simp at this

/-- Emptiness of types with arrows of depth `j` is exact. -/
theorem ga_empty1 {a : Term} (ha : TDA Nd L N j a) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«empty?/1» (D m) a = .ok (boolAtom (bp (∀ w, ¬GDen Nd L N (j + 1) a w))) :=
  g_empty1 ap.pk (tda_up ha) hm

end

/-! Successful static applications. -/

/-- Arguments of static applications in a group: types with arrows of depth `j`, the top type or static maps. -/
def GArg (Nd L : List Term) (N j : Nat) (a : Term) : Prop :=
  TDA Nd L N j a ∧ (a = .atom "term" ∨ ∃ Y, a = .map Y ∧ mapLookup Y (.atom "dynamic") = none)

section
variable {Nd L : List Term} {N j K : Nat} (ap : GAPkg Nd L N j K) {s : Term}
include ap

/-- Function fields of the maps of the group one depth up are BDDs of arrows whose domains are under the deep
invariant. -/
theorem ga_arityBdds {X R : List (Term × Term)} (hX : TDA Nd L N (j + 1) (.map X))
    (hF : mapLookup X (.atom "fun") = some (.tuple #[.atom "union", .map R]))
    (bR : AllBddP (FunArityN (TDA Nd L N j)) R) (kR : NatKeys R) : ArityBdds (TDA Nd L N j) R (DomH N L) := by
  intro q v hv
  obtain ⟨a, ha⟩ := kR q (by rw [hv]; rfl)
  have hF' := hashD_of_lookup (tda_hashD hX) hF
  have hR : HashD N (· ∈ L) (.map R) := (hashD_tuple.mp hF').1 _ (by simp)
  exact ⟨a, ha, FunLitA (TDA Nd L N j) (DomH N L) a, fun t ht => ⟨ht.1, ht.2⟩,
    funLitA_of ap.dc (fun h => tdh_static ap.pk.gc (tda_up h)) (bR q v hv) (hashD_of_lookup hR hv) ha⟩

/-- What a successful static application of a static map of functions establishes, for a result fixed in advance:
the map holds no other value, its functions have the arity of the arguments, and the arrow from the arguments to the
result holds them. -/
theorem ga_apply_ok {X : List (Term × Term)} (hX : TDA Nd L N (j + 1) (.map X)) {args : List Term}
    (hargs : ∀ a ∈ args, GArg Nd L N j a) (hA : DomH N L args)
    (hT : DomH N L (List.replicate args.length (.map []))) :
    ∃ r₀, ∀ m, K + 30 ≤ m → ∀ r, Elixir.Module.Types.Descr.«fun_apply/3» (D m) (.map X) (Term.list args) s =
      .ok (.tuple #[.atom "ok", r]) → r = r₀ ∧ TDA Nd L N j r₀ ∧ Static r₀ ∧
      (∀ w, gname Nd L N j w ≠ "fun" → ¬GDen Nd L N (j + 1) (.map X) w) ∧
      ∀ (a : Nat) g, (∀ row ∈ g, FunSem.ValidRow a row) → FunInG Nd L N j X a g →
        a = args.length ∧ ∀ row ∈ g, FunSem.Allows (args.map (GDen Nd L N (j + 1)), GDen Nd L N (j + 1) r₀) row := by
  classical
  have sX := ga_fields ap hX
  have fe := ap.fe
  have fd := ap.fd
  have hE : ∀ a, TDA Nd L N j a → TDA Nd L N (j + 1) a := fun a h => tda_up h
  have cg : DenCongr (TDA Nd L N (j + 1)) (GDen Nd L N (j + 1)) := ap.cg
  have argE : ∀ a ∈ args, TDA Nd L N j a := fun a ma => (hargs a ma).1
  have none_ok : (∀ m, K + 30 ≤ m → ∀ r, Elixir.Module.Types.Descr.«fun_apply/3» (D m) (.map X) (Term.list args) s =
      .ok (.tuple #[.atom "ok", r]) → False) → ∃ r₀, ∀ m, K + 30 ≤ m → ∀ r,
      Elixir.Module.Types.Descr.«fun_apply/3» (D m) (.map X) (Term.list args) s = .ok (.tuple #[.atom "ok", r]) →
      r = r₀ ∧ TDA Nd L N j r₀ ∧ Static r₀ ∧
      (∀ w, gname Nd L N j w ≠ "fun" → ¬GDen Nd L N (j + 1) (.map X) w) ∧
      ∀ (a : Nat) g, (∀ row ∈ g, FunSem.ValidRow a row) → FunInG Nd L N j X a g →
        a = args.length ∧ ∀ row ∈ g, FunSem.Allows (args.map (GDen Nd L N (j + 1)), GDen Nd L N (j + 1) r₀) row :=
    fun h => ⟨.nil, fun m hm r run => (h m hm r run).elim⟩
  -- Only functions.
  by_cases only : ∀ w, gname Nd L N j w ≠ "fun" → ¬GDen Nd L N (j + 1) (.map X) w
  rotate_left
  · refine none_ok fun m hm r run => ?_
    rw [apply_head sX.static _ (ga_fun_only ap hX (m := m) (by omega)), bp_false.mpr only] at run
    simp at run
  have headRun : ∀ m, K + 30 ≤ m → Elixir.Module.Types.Descr.«fun_apply/3» (D m) (.map X) (Term.list args) s =
      Elixir.Module.Types.Descr.«fun_apply_with_strategy/4» (D m) (.map X) (.atom "nil") (Term.list args) s := by
    intro m hm
    rw [apply_head sX.static _ (ga_fun_only ap hX (m := m) (by omega)), bp_true.mpr only]
    rfl
  -- Non-empty arguments.
  have anyE : ∀ m', K ≤ m' → Erlang.lists.«any/2» (D (m' + 1))
      (.function false "Elixir.Module.Types.Descr" "empty?" 1 #[]) (Term.list args) =
      .ok (boolAtom (args.any (isEmpty (GDen Nd L N (j + 1))))) := fun m' hm' =>
    any_list _ _ _ _ _ _ fun a ma => by
      rw [Erlang.program.«Elixir.Module.Types.Descr:empty?/1».pure]
      exact fe.empty1 (argE a ma) m' hm'
  cases hAny : args.any (isEmpty (GDen Nd L N (j + 1)))
  case true =>
    refine none_ok fun m hm r run => ?_
    rw [headRun m hm] at run
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    unfold Elixir.Module.Types.Descr.«fun_apply_with_strategy/4» at run
    simp [anyE m' (by omega), hAny, boolAtom] at run
  have ne : ∀ a ∈ args, ∃ v, GDen Nd L N (j + 1) a v := fun a ma => by
    have := List.any_eq_false.mp hAny a ma
    simp only [Bool.not_eq_true, isEmpty, decide_eq_false_iff_not, Classical.not_forall, Classical.not_not] at this
    exact this
  have anyF : ∀ m', K ≤ m' → Erlang.lists.«any/2» (D (m' + 1))
      (.function false "Elixir.Module.Types.Descr" "empty?" 1 #[]) (Term.list args) = .ok (.atom "false") :=
    fun m' hm' => by rw [anyE m' hm', hAny]; rfl
  -- Results of `fun_normalize_both/3` that are not `{:ok, _}` or `{:ok, _, _, _}` are returned.
  have failsAt : ∀ m', K ≤ m' → ∀ r nb, Elixir.Module.Types.Descr.«fun_apply_with_strategy/4» (D (m' + 1)) (.map X)
      (.atom "nil") (Term.list args) s = .ok (.tuple #[.atom "ok", r]) →
      Elixir.Module.Types.Descr.«fun_normalize_both/3» (D (m' + 1)) (.map X) (.atom "nil")
        (.integer args.length) = .ok nb → (∀ x, nb ≠ .tuple #[.atom "ok", x]) →
      (∀ a b c, nb ≠ .tuple #[.atom "ok", a, b, c]) → False := fun m' hm' r nb strat hnb n2 n4 => by
    rw [strategy_fail (anyF m' hm') hnb n4] at strat
    exact n2 r (Except.ok.inj strat)
  cases hF : mapLookup X (.atom "fun") with
  | none =>
    refine none_ok fun m hm r run => ?_
    rw [headRun m hm] at run
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    refine failsAt m' (by omega) r (.atom "badfun") run ?_ (fun x e => by cases e) (fun a b c e => by cases e)
    have hn : Elixir.Module.Types.Descr.«fun_normalize/2» (D (m' + 1)) (.map X) (.integer args.length) =
        .ok (.atom "badfun") := by
      rw [Elixir.Module.Types.Descr.«fun_normalize/2».eq_def]
      simp [getMapKeys_single, hF]
    rw [Elixir.Module.Types.Descr.«fun_normalize_both/3».eq_def]
    simp [getMapKeys_single, hF, hn]
  | some F =>
    rcases sX.fields "fun" F hF with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, fF⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> try (simp at e; done)
    obtain ⟨pos, R, rfl, -, bR, kR⟩ := fF
    cases pos
    case false =>
      simp only [Bool.false_eq_true, ite_false] at hF
      refine none_ok fun m hm r strat => ?_
      rw [headRun m hm] at strat
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      cases hnb : Elixir.Module.Types.Descr.«fun_normalize_both/3» (D (m' + 1)) (.map X) (.atom "nil")
          (.integer args.length) with
      | error e =>
        unfold Elixir.Module.Types.Descr.«fun_apply_with_strategy/4» at strat
        simp [anyF m' (by omega), length_list, hnb] at strat
      | ok nb =>
        have n4 := normalize_both_neg hF hnb
        rw [Elixir.Module.Types.Descr.«fun_normalize_both/3».eq_def] at hnb
        simp [getMapKeys_single, hF] at hnb
        cases hz : Elixir.Module.Types.Descr.«fun_negation_arities/1» (D (m' + 1)) (.map X) with
        | error e => simp [hz] at hnb
        | ok z =>
          simp only [hz, Lynx.Except.ok_bind, Except.ok.injEq] at hnb
          subst hnb
          refine failsAt m' (by omega) r _ strat ?_ (fun x e => by simp at e) n4
          rw [Elixir.Module.Types.Descr.«fun_normalize_both/3».eq_def]
          simp [getMapKeys_single, hF, hz]
    simp only [ite_true] at hF
    have hR := ga_arityBdds ap hX hF bR kR
    obtain ⟨nb, rnb, cs⟩ := normalize_both_union fe fd cg hE hF hR args.length hT
    rcases cs with ⟨b, dom, Q, hb, nQ, neQ, hdom, sdom, others, rfl⟩ | ⟨n2, n4, -, -⟩
    case inr =>
      exact none_ok fun m hm r run => by
        rw [headRun m hm] at run
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        exact failsAt m' (by omega) r nb run (rnb (m' + 1) (by omega)) n2 n4
    -- The domain of the arguments.
    obtain ⟨td, htd, rtd, std⟩ := fd.dom args hA argE
    obtain ⟨T, rfl⟩ := fd.isMap htd
    obtain ⟨Y, rfl⟩ := fd.isMap hdom
    have stat : ∀ {Z : List (Term × Term)}, TDA Nd L N (j + 1) (.map Z) ∧ TupOnly (.map Z) →
        mapLookup Z (.atom "dynamic") = none := by
      intro Z hZ
      obtain ⟨Z', e, sZ⟩ := tupOnly_static hZ.2
      simp only [Term.map.injEq] at e
      subst e
      exact sZ
    have hall : ∀ m', Erlang.lists.«all/2» (D (m' + 1))
        (.function false "Elixir.Module.Types.Descr" "-fun_apply_with_strategy/4-fun-0-" 1 #[]) (Term.list args) =
        .ok (.atom "true") := by
      intro m'
      have := all_list (D (m' + 1)) _ _ _ (fun _ => Bool.true) args fun a ma => by
        rw [Erlang.program.«Elixir.Module.Types.Descr:-fun_apply_with_strategy/4-fun-0-/1».pure]
        rcases (hargs a ma).2 with rfl | ⟨Z, rfl, sZ⟩
        · rfl
        · have nd : ¬∃ x, (Term.atom "dynamic", x) ∈ Z := by
            rintro ⟨x, hx⟩
            have := (mapLookup_isSome Z (.atom "dynamic")).mpr ⟨_, hx, by simp⟩
            rw [sZ] at this; cases this
          simp [Elixir.Module.Types.Descr.«-fun_apply_with_strategy/4-fun-0-/1», unfold_map,
            Erlang.erlang.«is_map_key/2», nd, Erlang.erlang.«not/1», boolAtom]
      simpa [boolAtom] using this
    obtain ⟨r', hr', rr', sr'⟩ := apply_static_lines fe args.length args argE ne rfl Q.reverse
      (fun q mq => nQ.pos q (List.mem_reverse.mp mq))
    refine ⟨r', fun m hm r strat => ?_⟩
    rw [headRun m hm] at strat
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨sub, stat'⟩ := strategy_ok (anyF m' (by omega)) (rnb (m' + 1) (by omega)) rtd (stat htd) rfl
      (stat hdom) (hall m') strat
    have incl : ∀ x, GDen Nd L N (j + 1) (.map T) (gwTup x) → GDen Nd L N (j + 1) (.map Y) (gwTup x) := by
      have := (ga_dom_sub ap htd hdom (m := m' + 1) (by omega)).symm.trans sub
      exact bp_true.mp (by simpa [boolAtom] using this)
    have er : r = r' := Except.ok.inj (stat'.symm.trans (rr' (m' + 1) (by omega)))
    subst er
    refine ⟨rfl, hr', ap.static (tda_up hr'), only, fun a g vg hin => ?_⟩
    obtain ⟨F', hF', ar⟩ := hin
    rw [hF] at hF'
    cases hF'
    have ev : evalR R (.integer a) (valF (TDA Nd L N (j + 1)) (GDen Nd L N (j + 1)) g) = Bool.true := by
      simpa [arityOf, evalR] using ar
    by_cases ha : a = args.length
    · subst ha
      refine ⟨rfl, ?_⟩
      have eb : eval (valF (TDA Nd L N (j + 1)) (GDen Nd L N (j + 1)) g) b = Bool.true := by
        simpa [evalR, hb] using ev
      obtain ⟨q, mq, allP⟩ := nQ.cover g vg eb
      obtain ⟨w, hw⟩ := inDomR_exists (args.map (GDen Nd L N (j + 1))) fun u mu => by
        obtain ⟨a, ma, rfl⟩ := List.mem_map.mp mu
        exact ne a ma
      refine fun row mrow => app_allows args rfl ⟨w, hw⟩ q (nQ.pos q mq) (fun x hx => ?_) _ (fun v hv => ?_) row
        (vg row mrow) (fun p mp => allP p mp row mrow)
      · exact (sdom x).mp (incl x ((std x).mpr hx)) q mq
      · exact (sr' v).mpr ⟨q, List.mem_reverse.mpr mq, hv⟩
    · have := others a g vg ha
      rw [this] at ev
      cases ev

end

/-! Failing and successful static applications. -/

section
variable {Nd L : List Term} {N j K : Nat} (ap : GAPkg Nd L N j K) {s : Term}
include ap

theorem ga_inhabited {m : Nat} (hm : K ≤ m) : ∀ (l : List Term), (∀ a ∈ l, TDA Nd L N j a) →
    «inhabited?/1» (D m) (Term.list l) = .ok (.atom "true") → ∀ a ∈ l, ∃ w, GDen Nd L N (j + 1) a w
  | [], _, _ => by simp
  | a :: l, hl, h => by
    unfold «inhabited?/1» at h
    rw [ga_empty1 ap (hl a List.mem_cons_self) hm] at h
    by_cases e : ∀ w, ¬GDen Nd L N (j + 1) a w
    · rw [bp_true.mpr e] at h; simp [boolAtom] at h
    · rw [bp_false.mpr e] at h
      simp only [boolAtom, Bool.false_eq_true, ite_false, Lynx.Except.ok_bind] at h
      have rest := ga_inhabited hm l (fun x mx => hl x (List.mem_cons_of_mem _ mx)) h
      intro x mx
      rcases List.mem_cons.mp mx with rfl | mx
      · exact Classical.byContradiction fun ne => e fun v hv => ne ⟨v, hv⟩
      · exact rest x mx

/-- Static application of empty functions, or of types with other values than functions, to non-empty arguments
is `:badfun`. -/
theorem ga_apply_badfun {fn : Term} (hX : TDA Nd L N (j + 1) fn)
    (sf : fn = .atom "term" ∨ ∃ X, fn = .map X)
    {args : List Term} (hargs : ∀ a ∈ args, GArg Nd L N j a)
    (hT : DomH N L (List.replicate args.length (.map [])))
    (inh : ∀ a ∈ args, ∃ v, GDen Nd L N (j + 1) a v)
    (bad : (∀ w, ¬GDen Nd L N (j + 1) fn w) ∨ ¬∀ w, GDen Nd L N (j + 1) fn w → gname Nd L N j w = "fun") {m : Nat}
    (hm : K + 30 ≤ m) :
    Elixir.Module.Types.Descr.«fun_apply/3» (D m) fn (Term.list args) s = .ok (.atom "badfun") := by
  rcases sf with rfl | ⟨X, rfl⟩
  · rw [Elixir.Module.Types.Descr.«fun_apply/3».eq_def]
    rfl
  have sX := ga_fields ap hX
  have fe := ap.fe
  have fd := ap.fd
  have hE : ∀ a, TDA Nd L N j a → TDA Nd L N (j + 1) a := fun a h => tda_up h
  have cg : DenCongr (TDA Nd L N (j + 1)) (GDen Nd L N (j + 1)) := ap.cg
  rw [apply_head sX.static _ (ga_fun_only ap hX (m := m) (by omega))]
  split
  case isFalse => rfl
  rename_i only
  have only : ∀ w, gname Nd L N j w ≠ "fun" → ¬GDen Nd L N (j + 1) (.map X) w := bp_true.mp only
  have empty : ∀ w, ¬GDen Nd L N (j + 1) (.map X) w := by
    rcases bad with h | h
    · exact h
    · exact absurd (fun v hv => Classical.byContradiction fun f => only v f hv) h
  have noFun : ∀ (a : Nat) g, (∀ r ∈ g, FunSem.ValidRow a r) → ¬FunInG Nd L N j X a g := fun a g vg h =>
    empty _ ((gden_fn ap a g vg).mpr h)
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have anyF : Erlang.lists.«any/2» (D (m' + 1)) (.function false "Elixir.Module.Types.Descr" "empty?" 1 #[])
      (Term.list args) = .ok (.atom "false") := by
    rw [any_list _ _ _ _ (isEmpty (GDen Nd L N (j + 1))) _ fun a ma => by
      rw [Erlang.program.«Elixir.Module.Types.Descr:empty?/1».pure]
      exact fe.empty1 (hargs a ma).1 m' (by omega)]
    have : args.any (isEmpty (GDen Nd L N (j + 1))) = Bool.false := List.any_eq_false.mpr fun a ma h => by
      obtain ⟨v, hv⟩ := inh a ma
      exact (isEmpty_iff _ a).mp h v hv
    rw [this]; rfl
  cases hF : mapLookup X (.atom "fun") with
  | none =>
    have hn : Elixir.Module.Types.Descr.«fun_normalize/2» (D (m' + 1)) (.map X) (.integer args.length) =
        .ok (.atom "badfun") := by
      rw [Elixir.Module.Types.Descr.«fun_normalize/2».eq_def]
      simp [getMapKeys_single, hF]
    refine strategy_fail anyF ?_ (fun a b c e => by cases e)
    rw [Elixir.Module.Types.Descr.«fun_normalize_both/3».eq_def]
    simp [getMapKeys_single, hF, hn]
  | some F =>
    rcases sX.fields "fun" F hF with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, fF⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> try (simp at e; done)
    obtain ⟨pos, R, rfl, -, bR, kR⟩ := fF
    cases pos
    case false =>
      exfalso
      obtain ⟨a, ha⟩ := fresh_arities R
      exact noFun a [] (by simp) ⟨_, hF, by simp [arityOf, ha a (Nat.le_refl _)]⟩
    simp only [ite_true] at hF
    have hR := ga_arityBdds ap hX hF bR kR
    obtain ⟨nb, rnb, cs⟩ := normalize_both_union fe fd cg hE hF hR args.length hT
    rcases cs with ⟨b, dom, Q, hb, nQ, neQ, -, -, -, -⟩ | ⟨n2, n4, bf, -⟩
    · exfalso
      obtain ⟨g, vg, hg⟩ := normOk_live nQ neQ
      exact noFun _ g vg ⟨_, hF, by simp [arityOf, hb, hg]⟩
    · have : nb = .atom "badfun" := bf.mpr fun a g vg => by
        cases h : evalR R (.integer a) (valF (TDA Nd L N (j + 1)) (GDen Nd L N (j + 1)) g)
        · rfl
        · exact (noFun a g vg ⟨_, hF, by simpa [arityOf, evalR] using h⟩).elim
      rw [← this]
      exact strategy_fail anyF (rnb (m' + 1) (by omega)) n4

/-- Static application of a non-empty static map of functions in the arrow from non-empty arguments to `term()`
succeeds. -/
theorem ga_apply_domain {X : List (Term × Term)} (hX : TDA Nd L N (j + 1) (.map X))
    {args : List Term} (hargs : ∀ a ∈ args, GArg Nd L N j a) (hA : DomH N L args)
    (hT : DomH N L (List.replicate args.length (.map [])))
    (inh : ∀ a ∈ args, ∃ v, GDen Nd L N (j + 1) a v) (ne : ∃ w, GDen Nd L N (j + 1) (.map X) w)
    (only : ∀ w, gname Nd L N j w ≠ "fun" → ¬GDen Nd L N (j + 1) (.map X) w)
    (arrow : ∀ (a : Nat) g, (∀ r ∈ g, FunSem.ValidRow a r) → FunInG Nd L N j X a g →
      a = args.length ∧ ∀ row ∈ g, FunSem.Allows (args.map (GDen Nd L N (j + 1)),
        GDen Nd L N (j + 1) (.atom "term")) row)
    {m : Nat} (hm : K + 30 ≤ m) :
    ∃ r, Elixir.Module.Types.Descr.«fun_apply/3» (D m) (.map X) (Term.list args) s = .ok (.tuple #[.atom "ok", r]) := by
  have sX := ga_fields ap hX
  have fe := ap.fe
  have fd := ap.fd
  have hE : ∀ a, TDA Nd L N j a → TDA Nd L N (j + 1) a := fun a h => tda_up h
  have cg : DenCongr (TDA Nd L N (j + 1)) (GDen Nd L N (j + 1)) := ap.cg
  have argE : ∀ a ∈ args, TDA Nd L N j a := fun a ma => (hargs a ma).1
  rw [apply_head sX.static _ (ga_fun_only ap hX (m := m) (by omega))]
  simp only [bp_true.mpr only, ite_true]
  -- Some function of the map, of the arity of the arguments.
  obtain ⟨a₀, g₀, vg₀, in₀⟩ : ∃ (a : Nat) (g : List (FunSem.Row GW)),
      (∀ r ∈ g, FunSem.ValidRow a r) ∧ FunInG Nd L N j X a g := by
    obtain ⟨v, hv⟩ := ne
    by_cases f : gname Nd L N j v = "fun"
    · obtain ⟨a, g, vg, e⟩ := gw_fun_pt ap v f
      exact ⟨a, g, vg, (e X).mp hv⟩
    · exact absurd hv (only v f)
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have anyF : Erlang.lists.«any/2» (D (m' + 1)) (.function false "Elixir.Module.Types.Descr" "empty?" 1 #[])
      (Term.list args) = .ok (.atom "false") := by
    rw [any_list _ _ _ _ (isEmpty (GDen Nd L N (j + 1))) _ fun a ma => by
      rw [Erlang.program.«Elixir.Module.Types.Descr:empty?/1».pure]
      exact fe.empty1 (argE a ma) m' (by omega)]
    have : args.any (isEmpty (GDen Nd L N (j + 1))) = Bool.false := List.any_eq_false.mpr fun a ma h => by
      obtain ⟨v, hv⟩ := inh a ma
      exact (isEmpty_iff _ a).mp h v hv
    rw [this]; rfl
  obtain ⟨F, hF, ar₀⟩ := in₀
  rcases sX.fields "fun" F hF with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, fF⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> try (simp at e; done)
  obtain ⟨pos, R, rfl, -, bR, kR⟩ := fF
  cases pos
  case false =>
    exfalso
    obtain ⟨a, ha⟩ := fresh_arities R
    have := (arrow (max a (args.length + 1)) [] (by simp)
      ⟨_, hF, by simp [arityOf, ha (max a (args.length + 1)) (by omega)]⟩).1
    omega
  simp only [ite_true] at hF
  have hR := ga_arityBdds ap hX hF bR kR
  have arityIn : ∀ (a : Nat) g, (∀ r ∈ g, FunSem.ValidRow a r) →
      evalR R (.integer a) (valF (TDA Nd L N (j + 1)) (GDen Nd L N (j + 1)) g) = Bool.true →
      a = args.length ∧ ∀ row ∈ g, FunSem.Allows (args.map (GDen Nd L N (j + 1)),
        GDen Nd L N (j + 1) (.atom "term")) row :=
    fun a g vg h => arrow a g vg ⟨_, hF, by simpa [arityOf, evalR] using h⟩
  obtain ⟨nb, rnb, cs⟩ := normalize_both_union fe fd cg hE hF hR args.length hT
  rcases cs with ⟨b, dom, Q, hb, nQ, neQ, hdom, sdom, -, rfl⟩ | ⟨-, -, -, dead | ⟨a, g, vg, ha, h⟩⟩
  rotate_left
  · exfalso
    have ev : evalR R (.integer a₀) (valF (TDA Nd L N (j + 1)) (GDen Nd L N (j + 1)) g₀) = Bool.true := by
      simpa [arityOf, evalR] using ar₀
    obtain rfl := (arityIn a₀ g₀ vg₀ ev).1
    rw [dead g₀ vg₀] at ev
    cases ev
  · exact absurd (arityIn a g vg h).1 ha
  have hnb := rnb (m' + 1) (by omega)
  obtain ⟨td, htd, rtd, std⟩ := fd.dom args hA argE
  obtain ⟨T, rfl⟩ := fd.isMap htd
  obtain ⟨Y, rfl⟩ := fd.isMap hdom
  have stat : ∀ {Z : List (Term × Term)}, TDA Nd L N (j + 1) (.map Z) ∧ TupOnly (.map Z) →
      mapLookup Z (.atom "dynamic") = none := by
    intro Z hZ
    obtain ⟨Z', e, sZ⟩ := tupOnly_static hZ.2
    simp only [Term.map.injEq] at e
    subst e
    exact sZ
  have hall : Erlang.lists.«all/2» (D (m' + 1))
      (.function false "Elixir.Module.Types.Descr" "-fun_apply_with_strategy/4-fun-0-" 1 #[]) (Term.list args) =
      .ok (.atom "true") := by
    have := all_list (D (m' + 1)) _ _ _ (fun _ => Bool.true) args fun a ma => by
      rw [Erlang.program.«Elixir.Module.Types.Descr:-fun_apply_with_strategy/4-fun-0-/1».pure]
      rcases (hargs a ma).2 with rfl | ⟨Z, rfl, sZ⟩
      · rfl
      · have nd : ¬∃ x, (Term.atom "dynamic", x) ∈ Z := by
          rintro ⟨x, hx⟩
          have := (mapLookup_isSome Z (.atom "dynamic")).mpr ⟨_, hx, by simp⟩
          rw [sZ] at this; cases this
        simp [Elixir.Module.Types.Descr.«-fun_apply_with_strategy/4-fun-0-/1», unfold_map,
          Erlang.erlang.«is_map_key/2», nd, Erlang.erlang.«not/1», boolAtom]
    simpa [boolAtom] using this
  -- Arguments outside the domain of a line: a function of the line that fails on them is in the map, and not in
  -- the arrow to `term()`.
  have cover : ∀ x, FunSem.InDomR (args.map (GDen Nd L N (j + 1))) x → ∀ q ∈ Q,
      ∃ p ∈ semP (GDen Nd L N (j + 1)) q, FunSem.InDomR p.1 x := by
    intro x hx q mq
    refine Classical.byContradiction fun none => ?_
    obtain ⟨N', -, lv, sat⟩ := nQ.live q mq
    rw [lineEmpty_iff_none] at lv
    obtain ⟨g, hg⟩ := Classical.not_forall.mp lv
    obtain ⟨vg, hab⟩ := Classical.not_imp.mp hg
    obtain ⟨allP, noN⟩ := Classical.not_not.mp hab
    have lx : x.length = args.length := by have := FunSem.inDomR_length hx; simpa using this
    obtain ⟨v, x', rfl⟩ : ∃ v x', x = v :: x' := by
      cases x with
      | cons v x' => exact ⟨v, x', rfl⟩
      | nil =>
        exfalso
        obtain ⟨p, mp⟩ := List.exists_mem_of_ne_nil q (nQ.nonempty q mq)
        have lp : p.2.1.length = 0 := by rw [(nQ.pos q mq p mp).2.2]; simp at lx; omega
        exact none ⟨_, List.mem_map.mpr ⟨p, mp, rfl⟩, by simp [List.length_eq_zero_iff.mp lp, FunSem.InDomR]⟩
    let row : FunSem.Row GW := ((v :: x').map some, Option.none)
    have vrow : FunSem.ValidRow args.length row := by
      refine ⟨by simp only [row, List.length_map]; exact lx, fun h => ?_⟩
      have e := h.1
      simp only [row] at e
      rw [← lx] at e
      simp [List.replicate_succ] at e
    have allP' : ∀ p ∈ semP (GDen Nd L N (j + 1)) q, ∀ r ∈ row :: g, FunSem.Allows p r := by
      intro p mp r mr
      rcases List.mem_cons.mp mr with rfl | mr
      · intro hd; exact absurd ⟨p, mp, (FunSem.inDom_real p.1 _).mp hd⟩ none
      · exact allP p mp r mr
    have noN' : ∀ q' ∈ semP (GDen Nd L N (j + 1)) N', ¬∀ r ∈ row :: g, FunSem.Allows q' r := fun q' mq' h =>
      noN q' mq' fun r mr => h r (List.mem_cons_of_mem _ mr)
    have ev := sat (row :: g) allP' noN'
    have vg' : ∀ r ∈ row :: g, FunSem.ValidRow args.length r := fun r mr => by
      rcases List.mem_cons.mp mr with rfl | mr
      · exact vrow
      · exact vg r mr
    obtain ⟨y, e, -⟩ := (arityIn args.length (row :: g) vg' (by simp [evalR, hb, ev])).2 row List.mem_cons_self
      ((FunSem.inDom_real _ _).mpr hx)
    cases e
  have incl : ∀ x, GDen Nd L N (j + 1) (.map T) (gwTup x) → GDen Nd L N (j + 1) (.map Y) (gwTup x) :=
    fun x hx => (sdom x).mpr (cover x ((std x).mp hx))
  have sub : Elixir.Module.Types.Descr.«subtype?/2» (D (m' + 1)) (.map T) (.map Y) = .ok (.atom "true") := by
    rw [ga_dom_sub ap htd hdom (by omega), bp_true.mpr incl]; rfl
  obtain ⟨r, -, rr, -⟩ := apply_static_lines fe args.length args argE inh rfl Q.reverse
    (fun q mq => nQ.pos q (List.mem_reverse.mp mq))
  exact ⟨r, strategy_run anyF hnb rtd (stat htd) (stat hdom) hall sub (rr _ (by omega))⟩

end

/-! The static application laws with a recursive node. -/

/-- The domain `args_to_domain/1` gives a list of arguments, or `nil`. -/
noncomputable def domTerm (l : List Term) : Term :=
  match Elixir.Module.Types.Descr.«args_to_domain/1» (Term.list l) with
  | .ok T => T
  | .error _ => .nil

theorem domH_of {N : Nat} {L l : List Term} (h : HashD N (· ∈ L) (domTerm l)) : DomH N L l := by
  intro T run
  simp only [domTerm, run] at h
  exact h

/-- The inputs of the static application laws with a recursive node: the function is a type with arrows of the
group of depth `d + 2`, the top type or a map, and the arguments static types with arrows of depth `d + 1`, whose
domains are under the deep invariant, which also covers the terms `extra`. -/
theorem group_apply_setup {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (d : Nat) {fn : Term} (cf : Canonical fn)
    (hf : «arrows_static?/2» fn (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    {l : List Term} (cl : ∀ a ∈ l, Canonical a)
    (hl : ∀ a ∈ l, «arrows_static?/2» a (.tuple #[.integer (d : Int), node]) = .ok (.atom "true"))
    (extra : List Term) :
    ∃ (Nd L : List Term) (N K : Nat), GAPkg Nd L N (d + 1) K ∧ TDA Nd L N (d + 1 + 1) fn ∧
      (fn = .atom "term" ∨ ∃ X, fn = .map X) ∧ (∀ a ∈ l, GArg Nd L N (d + 1) a) ∧ DomH N L l ∧
      DomH N L (List.replicate l.length (.map [])) ∧ ∀ t ∈ extra, HashD N (· ∈ L) t := by
  obtain ⟨Nd, L, N, mt, hx, pk⟩ := recursive_group_apkg cn rn
    (fn :: Term.list l :: domTerm l :: domTerm (List.replicate l.length (.map [])) :: extra)
  obtain ⟨K, ap⟩ := pk (d + 1)
  obtain ⟨tf, sf⟩ := arrows_static_tda cn mt (d + 1) hf cf (hx fn (by simp))
  refine ⟨Nd, L, N, K, ap, tf, sf.imp id fun ⟨X, e, _⟩ => ⟨X, e⟩, fun a ma => ?_, domH_of (hx _ (by simp)),
    domH_of (hx _ (by simp)), fun t mt => hx t (by simp [mt])⟩
  exact arrows_static_tda cn mt d (hl a ma) (cl a ma) (hashD_list_mem (hx _ (by simp)) a ma)

theorem apply_term_fails (m : Nat) (args s r : Term) :
    Elixir.Module.Types.Descr.«fun_apply/3» (D m) (.atom "term") args s ≠ .ok (.tuple #[.atom "ok", r]) := by
  intro run
  rw [Elixir.Module.Types.Descr.«fun_apply/3».eq_def] at run
  simp at run

section
variable {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true) (d : Nat)
  {fn : Term} (cf : Canonical fn)
  (hf : «arrows_static?/2» fn (.tuple #[.integer ((d + 1 : Nat) : Int), node]) = .ok (.atom "true"))
  {l : List Term} (cl : ∀ a ∈ l, Canonical a)
  (hl : ∀ a ∈ l, «arrows_static?/2» a (.tuple #[.integer (d : Int), node]) = .ok (.atom "true")) (s : Term)
include cn rn cf hf cl hl

/-- A successful static application: the function is in the top function of the arity of the arguments. -/
theorem group_apply_arity_law : ∃ B, ∀ m, B ≤ m → ∀ r,
    Elixir.Module.Types.Descr.«fun_apply/3» (D m) fn (Term.list l) s = .ok (.tuple #[.atom "ok", r]) →
    Elixir.Module.Types.Descr.«subtype?/2» (D m) fn
      (.map [(.atom "fun", .tuple #[.atom "union", .map [(.integer l.length, .atom "bdd_top")]])]) =
      .ok (.atom "true") := by
  obtain ⟨Nd, L, N, K, ap, tf, sf, args, hA, hT, hx⟩ := group_apply_setup cn rn d cf hf cl hl
    [.map [(.atom "fun", .tuple #[.atom "union", .map [(.integer l.length, .atom "bdd_top")]])]]
  rcases sf with rfl | ⟨X, rfl⟩
  · exact ⟨0, fun m _ r run => absurd run (apply_term_fails m _ s r)⟩
  obtain ⟨r₀, H⟩ := ga_apply_ok (s := s) ap tf args hA hT
  refine ⟨K + 30, fun m hm r run => ?_⟩
  obtain ⟨-, -, -, only, facts⟩ := H m hm r run
  rw [ga_sub ap tf (ga_top l.length (hx _ (by simp))) (by omega),
    bp_true.mpr ((gsub_funs ap).mpr ⟨fun w f hw => absurd hw (only w f),
      fun a g vg hin => (ga_funIn_top a l.length g).mpr (facts a g vg hin).1⟩)]
  rfl

/-- A successful static application: the function is in the arrow from the arguments to the result. -/
theorem group_apply_subtype_law : ∃ B, ∀ m, B ≤ m → ∀ r,
    Elixir.Module.Types.Descr.«fun_apply/3» (D m) fn (Term.list l) s = .ok (.tuple #[.atom "ok", r]) →
    ∃ F, Elixir.Module.Types.Descr.«fun/2» (D m) (Term.list l) r = .ok F ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) fn F = .ok (.atom "true") := by
  classical
  obtain ⟨Nd₁, L₁, N₁, K₁, ap₁, tf₁, sf, args₁, hA₁, hT₁, -⟩ := group_apply_setup cn rn d cf hf cl hl []
  rcases sf with rfl | ⟨X, rfl⟩
  · exact ⟨0, fun m _ r run => absurd run (apply_term_fails m _ s r)⟩
  obtain ⟨r₀, H₁⟩ := ga_apply_ok (s := s) ap₁ tf₁ args₁ hA₁ hT₁
  by_cases ex : ∃ m, K₁ + 30 ≤ m ∧ ∃ r,
      Elixir.Module.Types.Descr.«fun_apply/3» (D m) (.map X) (Term.list l) s = .ok (.tuple #[.atom "ok", r])
  rotate_left
  · exact ⟨K₁ + 30, fun m hm r run => absurd ⟨m, hm, r, run⟩ ex⟩
  obtain ⟨m₀, hm₀, r', run₀⟩ := ex
  obtain ⟨-, -, st₀, -⟩ := H₁ m₀ hm₀ r' run₀
  have stl : ∀ a ∈ l, Static a := fun a ma => ap₁.static (tda_up (args₁ a ma).1)
  obtain ⟨k, -, fr⟩ := fun2_run l stl st₀
  obtain ⟨Nd, L, N, K, ap, tf, -, args, hA, hT, hx⟩ := group_apply_setup cn rn d cf hf cl hl
    [.map [(.atom "fun", .tuple #[.atom "union", .map [(.integer l.length, .tuple #[.integer k, Term.list l, r₀])]])]]
  obtain ⟨r₂, H₂⟩ := ga_apply_ok (s := s) ap tf args hA hT
  refine ⟨K₁ + K + 30, fun m hm r run => ?_⟩
  obtain ⟨rfl, -⟩ := H₁ m (by omega) r run
  obtain ⟨e₂, tr, -, only, facts⟩ := H₂ m (by omega) r run
  subst e₂
  refine ⟨_, fr m (by omega), ?_⟩
  rw [ga_sub ap tf (ga_arrow l (fun a ma => (args a ma).1) tr k (hx _ (by simp))) (by omega),
    bp_true.mpr ((gsub_funs ap).mpr ⟨fun w f hw => absurd hw (only w f),
      fun a g vg hin => (ga_funIn_arrow ap l (fun a ma => (args a ma).1) tr k a g).mpr (facts a g vg hin)⟩)]
  rfl

/-- Static application of non-empty functions in the arrow from inhabited arguments to `term()` succeeds. -/
theorem group_apply_domain_law : ∃ B, ∀ m, B ≤ m →
    «inhabited?/1» (D m) (Term.list l) = .ok (.atom "true") →
    (do
      let e ← Elixir.Module.Types.Descr.«empty?/1» (D m) fn
      Erlang.erlang.«not/1» e) = .ok (.atom "true") →
    (do
      let tm ← Elixir.Module.Types.Descr.«term/0»
      let F ← Elixir.Module.Types.Descr.«fun/2» (D m) (Term.list l) tm
      Elixir.Module.Types.Descr.«subtype?/2» (D m) fn F) = .ok (.atom "true") →
    ∃ r, Elixir.Module.Types.Descr.«fun_apply/3» (D m) fn (Term.list l) s = .ok (.tuple #[.atom "ok", r]) := by
  have stl : ∀ a ∈ l, Static a := fun a ma => by
    obtain ⟨Nd, L, N, K, ap, -, -, args, -⟩ := group_apply_setup cn rn d cf hf cl hl []
    exact ap.static (tda_up (args a ma).1)
  obtain ⟨k, -, fr⟩ := fun2_run l stl (Or.inl rfl)
  obtain ⟨Nd, L, N, K, ap, tf, sf, args, hA, hT, hx⟩ := group_apply_setup cn rn d cf hf cl hl
    [.map [(.atom "fun", .tuple #[.atom "union",
      .map [(.integer l.length, .tuple #[.integer k, Term.list l, .atom "term"])]])]]
  have ta := ga_arrow l (fun a ma => (args a ma).1) (tda_term (d + 1)) k (hx _ (by simp))
  refine ⟨K + 30, fun m hm inh ne sub => ?_⟩
  simp only [Elixir.Module.Types.Descr.«term/0», pure, Except.pure, Lynx.Except.ok_bind, fr m (by omega),
    ga_sub ap tf ta (m := m) (by omega)] at sub
  have sub : GSub Nd L N (d + 1 + 1) fn _ := bp_true.mp (by simpa [boolAtom] using sub)
  simp only [g_empty1 ap.pk tf (m := m) (by omega), Lynx.Except.ok_bind] at ne
  have ne : ∃ w, GDen Nd L N (d + 1 + 1) fn w := by
    refine Classical.byContradiction fun none => ?_
    rw [bp_true.mpr fun v hv => none ⟨v, hv⟩] at ne
    simp [boolAtom, Erlang.erlang.«not/1»] at ne
  have inh := ga_inhabited ap (m := m) (by omega) l (fun a ma => (args a ma).1) inh
  rcases sf with rfl | ⟨X, rfl⟩
  · -- The top type holds tuples, which no arrow holds.
    have := sub (gwTup []) ((tyBase ap.pk.gc).den_term _)
    rw [GDen, single_gdw ap.pk.gc, gptW_tup] at this
    simp at this
  obtain ⟨only, funs⟩ := (gsub_funs ap).mp sub
  exact ga_apply_domain ap tf args hA hT inh ne
    (fun w f hw => by
      have := only w f hw
      rw [GDen, single_gdw ap.pk.gc] at this
      exact f this.1)
    (fun a g vg hin => (ga_funIn_arrow ap l (fun a ma => (args a ma).1) (tda_term (d + 1)) k a g).mp
      (funs a g vg hin))
    hm

/-- Static application of empty functions, or of types with other values than functions, to inhabited arguments
is `:badfun`. -/
theorem group_apply_badfun_law : ∃ B, ∀ m, B ≤ m →
    «inhabited?/1» (D m) (Term.list l) = .ok (.atom "true") →
    Lynx.Except.orElse (Elixir.Module.Types.Descr.«empty?/1» (D m) fn)
      (do
        let f ← Elixir.Module.Types.Descr.«fun/0»
        let s ← Elixir.Module.Types.Descr.«subtype?/2» (D m) fn f
        Erlang.erlang.«not/1» s) true = .ok (.atom "true") →
    Elixir.Module.Types.Descr.«fun_apply/3» (D m) fn (Term.list l) s = .ok (.atom "badfun") := by
  obtain ⟨Nd, L, N, K, ap, tf, sf, args, hA, hT, hx⟩ := group_apply_setup cn rn d cf hf cl hl
    [.map [(.atom "fun", funTopT)]]
  have tt := ga_funTop (Nd := Nd) (j := d + 1) (hx _ (by simp))
  refine ⟨K + 30, fun m hm inh bad => ?_⟩
  have inh := ga_inhabited ap (m := m) (by omega) l (fun a ma => (args a ma).1) inh
  have sub := ga_sub ap tf tt (m := m) (by omega)
  simp only [Elixir.Module.Types.Descr.«fun/0», g_empty1 ap.pk tf (m := m) (by omega), funTopT] at bad sub
  simp only [pure, Except.pure, Lynx.Except.ok_bind, sub] at bad
  have bad' : (∀ w, ¬GDen Nd L N (d + 1 + 1) fn w) ∨
      ¬∀ w, GDen Nd L N (d + 1 + 1) fn w → gname Nd L N (d + 1) w = "fun" := by
    by_cases e : ∀ w, ¬GDen Nd L N (d + 1 + 1) fn w
    · exact Or.inl e
    · refine Or.inr fun h => ?_
      have s' : GSub Nd L N (d + 1 + 1) fn (.map [(.atom "fun", .tuple #[.atom "negation", .map []])]) :=
        fun w hw => (ga_den_funTop ap w).mpr (h w hw)
      rw [bp_false.mpr e, bp_true.mpr s'] at bad
      simp [Lynx.Except.orElse, boolAtom, Erlang.erlang.«not/1»] at bad
  exact ga_apply_badfun ap tf sf args hT inh bad' hm

end

end Elixir.STTDescrProofsTest.Nest
