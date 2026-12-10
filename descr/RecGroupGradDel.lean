module

public import Erlang.program
public import RecGroupGradTuple
public import RecGroupReplaceFetch

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `tuple_delete_at/2` on the gradual types of a group, for any recursive node. The dynamic part is intersected with
the tuples long enough (`opt_intersection/2`, one level up of a fold), the static deletion runs on that intersection and
on the static part, and the dynamic wrapper of the first is united with the second (`g_dyn_unionGT`). Each step runs
on the result of the one before, fixed at every call depth from a bound on, so three nested deep invariants cover the
intersection, the deletions, and the inputs of the union; the semantics are computed under the last one. -/

/-- The levels of the deletion over a group, with lookup-congruent fold levels, and the maps over the top union level
types of the group of any large enough depth. -/
def DLevC (Nd L : List Term) (N : Nat) : Prop :=
  ∀ d M U, ∃ (K Kp Kl Kg Kz : Nat) (Fn Ty Tp Tz : Term → Prop)
    (F G : Nat → Term → Prop),
    SPkg Fn Nd Ty nodeExp K ∧ SPkg Fn Nd Tp nodeExp Kp ∧ (∀ {x}, Ty x → Tp x) ∧
    (∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w) ∧ (∀ {x}, MapC Fn Ty x → Tp x) ∧
    (∀ {i a}, F i a → F (i + 1) a) ∧ (∀ i, F i (.atom "term")) ∧ (∀ i, F i (.map [])) ∧
    (∀ {a}, TDA Nd L N d a → F 0 a) ∧ (∀ {i a}, F i a → Ty a) ∧
    (∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A)) ∧
    (∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl []) ∧
    (∀ {x}, TDA Nd L N d x → ∀ w, GDen Nd L N d x w ↔ TDen Nd Ty x w) ∧
    (∀ {j a}, G j a → G (j + 1) a) ∧ (∀ {a}, Ty a → G 0 a) ∧
    (∀ j, j ≤ U → OptBase (G j) GW (TDen Nd (G U)) Kg) ∧
    (∀ j, j < U → FuseAt (G j) (G (j + 1)) GW (TDen Nd (G U)) Kg) ∧
    (∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd (G U) x w) ∧
    SPkg Fn Nd Tz nodeExp Kz ∧ (∀ {x}, G U x → Tz x) ∧ (∀ {x}, MapC Fn (G U) x → Tz x) ∧
    (∀ {x}, G U x → ∀ w, TDen Nd (G U) x w ↔ TDen Nd Tz x w) ∧
    ∃ Bz, ∀ {x}, Tz x → HashD N (· ∈ L) x → ∀ j, Bz ≤ j → TDA Nd L N j x ∧
      ∀ w, TDen Nd Tz x w ↔ GDen Nd L N j x w

/-- The levels of `group_del_setup`, and hashed maps over the top union level are types of the group of any large
enough depth, with the same values. -/
theorem group_del_setupXC {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (ins : List Term) :
    ∃ (Nd L : List Term) (N : Nat), node ∈ Nd ∧ (∀ a ∈ ins, HashD N (· ∈ L) a) ∧
      (∀ d, ∃ K, GPkgL Nd L N d K) ∧
      (∀ {j a} {A : List (Term × Term)}, TDA Nd L N j a → (∀ m, 3 ≤ m → Unf (D m) a A) → TDA Nd L N j (.map A)) ∧
      DLevC Nd L N := by
  obtain ⟨k, v, S, A, rfl, env, hn, dis⟩ := recursive_node_spec cn rn
  obtain ⟨L, N, G, hx⟩ := grp_covers (k := k) env hn dis ins
  refine ⟨_, L, N, root_mem, hx, gpkgL_of G, fun ha uA => unfA G.g G.no ha uA, fun d M U => ?_⟩
  obtain ⟨C, K, Kl, F, sp, mono, fT, fN, inF, sub, cg, ops⟩ := env_levelsFAC env hn dis G.g G.no d M
  have acov := acov_env (k := k) env hn dis
  have fo := fnOk_FA G.g G.no acov d
  obtain ⟨Kp, sp'⟩ := spkg_FA G.g G.no acov d (C + 1)
  have e : d + 1 + (C + 1) = d + 1 + C + 1 := by omega
  rw [e] at sp'
  -- The union levels, `d + 2` depths apart, the gap of the element fusions.
  let dep : Nat → Nat := fun j => C + j * (d + 2)
  let Gl : Nat → Term → Prop := fun j => TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + dep j)
  have spG : ∀ j, ∃ K, SPkg (FA (groupNodes k S A v) L N d) (groupNodes k S A v) (Gl j) nodeExp K :=
    fun j => spkg_FA G.g G.no acov d (dep j)
  have gmono : ∀ {j a}, Gl j a → Gl (j + 1) a := fun {j a} h =>
    td_monoNA (show d + 1 + dep j ≤ d + 1 + dep (j + 1) by simp only [dep, Nat.succ_mul]; omega) h
  have gle : ∀ {j j' a}, j ≤ j' → Gl j a → Gl j' a := fun le h => lvl_le (F := Gl) gmono le h
  have gTy : ∀ {a}, TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C) a → Gl 0 a :=
    fun h => td_monoNA (show d + 1 + C ≤ d + 1 + dep 0 by simp [dep]) h
  obtain ⟨KU, spU⟩ := spG U
  have each : ∀ j, ∃ Kj, (j ≤ U → OptBase (Gl j) GW (TDen (groupNodes k S A v) (Gl U)) Kj) ∧
      (j < U → FuseAt (Gl j) (Gl (j + 1)) GW (TDen (groupNodes k S A v) (Gl U)) Kj) := by
    intro j
    obtain ⟨Kj, spj⟩ := spG j
    obtain ⟨Kj', spj'⟩ := spG (j + 1)
    have ob := fo.base spj.gc (fun h => h) (fun h => td_monoNA (by simp only [dep]; omega) h) spj.tyT
    obtain ⟨Ke, fu⟩ := td_fuseAt G.g G.no fo (d + 1 + dep j) (d + 1 + dep j + (d + 1)) (by omega)
    have e : d + 1 + dep j + (d + 1) + 1 = d + 1 + dep (j + 1) := by simp only [dep, Nat.succ_mul]; omega
    rw [e] at fu
    refine ⟨Kj + 15 + Ke, fun hj => ?_, fun hj => ?_⟩
    · exact (ob.transferD fun x hx w => gdw_transferFA spj.gc spU.gc (gle hj) hx w).mono (by omega)
    · refine (fu.transferD (fun x hx w => gdw_transferFA spj'.gc spU.gc (gle hj) (gmono hx) w)
        (fun x hx w => gdw_transferFA spj'.gc spU.gc (gle hj) hx w)).restrict id (by omega)
  obtain ⟨Kg, hg⟩ := bound_upto (fun j Kj => (j ≤ U → OptBase (Gl j) GW (TDen (groupNodes k S A v) (Gl U)) Kj) ∧
      (j < U → FuseAt (Gl j) (Gl (j + 1)) GW (TDen (groupNodes k S A v) (Gl U)) Kj))
    (fun le ⟨h₁, h₂⟩ => ⟨fun hj => (h₁ hj).mono le, fun hj => (h₂ hj).restrict id le⟩) each U
  -- The maps over the top level.
  obtain ⟨Kz, spZ⟩ := spkg_FA G.g G.no acov d (dep U + 1)
  have zU : ∀ {x}, Gl U x → TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + (dep U + 1)) x :=
    fun h => Or.inl h
  refine ⟨K, Kp, Kl, Kg, Kz, _, _, _, _, F, Gl, sp, sp',
    fun h => td_monoNA (Nat.le_succ _) h, fun hx w => gdw_transferFA sp.gc sp'.gc (fun h => td_monoNA (Nat.le_succ _) h) hx w,
    fun h => Or.inr h, mono, fT, fN, inF, sub, cg, fun i hi => ?_,
    fun hx w => (tda_liftFA G.g G.no sp.gc hx).2 w, gmono, gTy, fun j hj => (hg j hj).1 hj,
    fun j hj => (hg j (by omega)).2 hj, fun hx w => gdw_transferFA sp.gc spU.gc (fun h => gle (Nat.zero_le _) (gTy h)) hx w,
    spZ, zU, fun h => Or.inr h, fun hx w => gdw_transferFA spU.gc spZ.gc zU hx w,
    d + 1 + (d + 1 + (dep U + 1)), fun {x} hz hh j hj => ?_⟩
  · obtain ⟨od, oi, ou⟩ := ops [] i hi
    exact OptAt.mk3 ou oi od
  · -- Hashed maps over the top level are types of the group of a larger depth, with the same values: both classes
    -- lie in a class of nested types whose arrows are those of that depth.
    have hA : TDA (groupNodes k S A v) L N j x := tda_mono (by omega) (tdFA_tda hz hh)
    obtain ⟨KA, gcA, -⟩ := gclassA G.g G.no (exp := nodeExp) j
    obtain ⟨KB, spB⟩ := spkg_FA G.g G.no acov j (d + 1 + (dep U + 1))
    have subA : ∀ {y}, TDA (groupNodes k S A v) L N j y →
        TD (FA (groupNodes k S A v) L N j) (groupNodes k S A v) L N (j + 1 + (d + 1 + (dep U + 1))) y :=
      fun h => td_monoNA (by omega) (tda_tdFA (Nat.le_succ j) h)
    have subZ : ∀ {y}, TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + (dep U + 1)) y →
        TD (FA (groupNodes k S A v) L N j) (groupNodes k S A v) L N (j + 1 + (d + 1 + (dep U + 1))) y :=
      fun h => td_monoNA (by omega) (td_monoFA (fun f => FunA.mono (fun e he => tda_mono (by omega) he) f) h)
    exact ⟨hA, fun w => (gdw_transferFA spZ.gc spB.gc subZ hz w).trans (gdw_transferFA gcA spB.gc subA hA w).symm⟩

/-! The tuples long enough, and the intersections with them. -/

/-- The map of the open tuple literal of `j` elements of the top type. -/
def tszG (k : Int) (j : Nat) : Term :=
  .map [(.atom "tuple", .tuple #[.integer k, .atom "open", Term.list (List.replicate j (.atom "term"))])]

/-- `tuple_of_size_at_least/1`: the map of an open tuple literal. -/
theorem tszG_run (j : Nat) : ∃ k : Int,
    Elixir.Module.Types.Descr.«tuple_of_size_at_least/1» (.integer j) = .ok (tszG k j) ∧
      KeyOk (.tuple #[.integer k, .atom "open", Term.list (List.replicate j (.atom "term"))]) := by
  obtain ⟨k, run, key⟩ := leaf_new_key "open" (Or.inl rfl) (List.replicate j (.atom "term"))
  refine ⟨k, ?_, key⟩
  have ge : (Ord.compare (j : Int) 0).isGE = Bool.true := by
    rw [Ordering.isGE_iff_ne_lt]; intro h; rw [Int.compare_eq_lt] at h; omega
  simp [Elixir.Module.Types.Descr.«tuple_of_size_at_least/1», Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2»,
    dup_nat, Elixir.Module.Types.Descr.«tuple_new/2», run, Lynx.Except.andAlso, ge, tszG]

section
variable {Nd L : List Term} {N n K₀ : Nat} (pk : GPkg Nd L N (n + 1) K₀)
include pk

/-- The open tuple literal of a group, once hashed: a type of the group holding the tuples long enough. -/
theorem tszG_tda {k : Int} {j : Nat}
    (key : KeyOk (.tuple #[.integer k, .atom "open", Term.list (List.replicate j (.atom "term"))]))
    (hh : HashD N (· ∈ L) (tszG k j)) :
    TDA Nd L N (n + 1) (tszG k j) ∧ ∀ w, GDen Nd L N (n + 1) (tszG k j) w ↔ ∃ u, w = gwTup u ∧ j ≤ u.length := by
  have hl : ∀ x ∈ List.replicate j (.atom "term"), TDA Nd L N n x := fun x mx => by
    rw [List.eq_of_mem_replicate mx]; exact tda_term n
  refine ⟨tda_map (descrC_leaf (Fn := FunA (TDA Nd L N n)) (Or.inl rfl) hl key) hh, fun w => ?_⟩
  by_cases ht : (gptW (TDA Nd L N (n + 1)) Nd nodeExp w).1.1 = "tuple"
  · obtain ⟨u, rfl⟩ := gw_tuple ht
    rw [show GDen Nd L N (n + 1) (tszG k j) (gwTup u) ↔ _ from
      (tden_lit pk.gc (Or.inl rfl) (fun x mx => tda_mono (Nat.le_succ n) (hl x mx)) u).trans
        (by simp only [show ("open" == "closed") = Bool.false from rfl]; exact Iff.rfl)]
    rw [inT_terms_iff (fun y => (tyBase pk.gc).den_term y) j u]
    exact ⟨fun h => ⟨u, rfl, h⟩, fun ⟨u', e, h⟩ => by rw [gwTup_inj e]; exact h⟩
  · refine ⟨fun hw => ?_, fun ⟨u, e, _⟩ => absurd (by rw [e, gptW_tup]) ht⟩
    rw [GDen, tszG, gdw_map_iff pk.gc] at hw
    simp [mapLookup, ht, dn_none] at hw

end

/-- `maps:filter/2` on a map gives a map. -/
theorem filter_map_out {d : Dispatcher} {p : Term} {es : List (Term × Term)} {r : Term}
    (e : (Erlang.maps.«filter/2» d p (.map es) : Except Exception Term) = .ok r) : ∃ es', r = .map es' := by
  unfold Erlang.maps.«filter/2» at e
  split at e
  · dsimp only at e
    obtain ⟨ks, -, e⟩ := bind_ok_inv e
    cases e; exact ⟨_, rfl⟩
  all_goals cases e

/-- `opt_intersection/2` of the top type or a static map with a static map gives a map. -/
theorem opt_inter_map_out (d : Dispatcher) {a : Term}
    (ha : a = .atom "term" ∨ ∃ A, a = .map A ∧ mapLookup A (.atom "dynamic") = none) {Y : List (Term × Term)}
    (sY : mapLookup Y (.atom "dynamic") = none) {c : Term}
    (e : Elixir.Module.Types.Descr.«opt_intersection/2» d a (.map Y) = .ok c) : ∃ C, c = .map C := by
  simp only [Elixir.Module.Types.Descr.«opt_intersection/2»] at e
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · rw [opt_inter_term_l] at e; cases e; exact ⟨_, rfl⟩
  · rw [opt_inter_static_runGO d _ sA sY] at e
    unfold Elixir.Module.Types.Descr.«symmetrical_intersection/3» at e
    simp only [pure_bind] at e
    obtain ⟨x, hx, e⟩ := bind_ok_inv e
    obtain ⟨es, rfl⟩ := intersectWith_map hx
    exact filter_map_out e

/-! The static deletion on a static map type of a group whose tuples are all long enough. -/

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [])
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  {U Kg Kz : Nat} {G : Nat → Term → Prop} {Tz : Term → Prop} (gmono : ∀ {j a}, G j a → G (j + 1) a)
  (gTy : ∀ {a}, Ty a → G 0 a)
  (gob : ∀ j, j ≤ U → OptBase (G j) GW (TDen Nd (G U)) Kg)
  (gfu : ∀ j, j < U → FuseAt (G j) (G (j + 1)) GW (TDen Nd (G U)) Kg)
  (tG : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd (G U) x w)
  (spZ : SPkg Fn Nd Tz nodeExp Kz) (zU : ∀ {x}, G U x → Tz x) (mapZ : ∀ {x}, MapC Fn (G U) x → Tz x)
  (trZ : ∀ {x}, G U x → ∀ w, TDen Nd (G U) x w ↔ TDen Nd Tz x w)
include pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG spZ zU mapZ trZ

omit gmono gTy gob gfu tG spZ zU mapZ trZ in
/-- `tuple_of_size_at_least_static?/2` on a static map type of a group checks that its tuples are long enough. -/
theorem g_size1 {Y : List (Term × Term)} (hY : TDA Nd L N (n + 1) (.map Y)) (j : Nat) (hj : 1 ≤ j) {m : Nat}
    (hm : K₀ + K₀ + 3 + Kp + Kl + K + 1 ≤ m) :
    ∃ sz : Bool, Elixir.Module.Types.Descr.«tuple_of_size_at_least_static?/2» (D m) (.map Y) (.integer j) =
      .ok (boolAtom sz) ∧ (sz = Bool.true ↔ ∀ u, GDen Nd L N (n + 1) (.map Y) (gwTup u) → j ≤ u.length) := by
  have pk := pl.pk
  have sY : DescrT Nd L N n Y := tda_succ_fields pk.gc.shape hY
  obtain ⟨ob, tz, -, -, -⟩ := fetch_base pl sp sp' up tr mapC mono inF sub ops lift
  cases hb : mapLookup Y (.atom "tuple") with
  | none =>
    refine ⟨Bool.true, ?_, ⟨fun _ u hu => absurd hu (gden_tup_none pl hb u), fun _ => rfl⟩⟩
    unfold Elixir.Module.Types.Descr.«tuple_of_size_at_least_static?/2»
    simp [getMapKeys_single, hb, boolAtom]
  | some b =>
    have fb : TField (TDA Nd L N n) b := fieldC_tuple (sY.fields "tuple" b hb)
    have tt : ∀ u, GDen Nd L N (n + 1) (.map Y) (gwTup u) ↔ denTF (TDA Nd L N n) (TDen Nd Ty) b u = Bool.true :=
      fun u => by rw [gden_tup pk hb fb u, denTF_congrE (fun e he w => lift_down pl lift he w)]
    obtain ⟨sz, rs, ss⟩ := size_at_leastO ob tz (m := m) (by omega) fb j hj
    refine ⟨sz, by rw [size_map _ hb]; exact rs, ss.trans ⟨fun h u hu => h u ((tt u).mp hu),
      fun h u hu => h u ((tt u).mpr hu)⟩⟩

/-- `tuple_delete_static/2` on a static map type of a group whose tuples are all longer than the index: one map at
every call depth from a bound on, over the top union level, holding the tuples without the element at the index. -/
theorem g_del_static {Y : List (Term × Term)} (hY : TDA Nd L N (n + 1) (.map Y)) (i : Nat)
    (long : ∀ u, GDen Nd L N (n + 1) (.map Y) (gwTup u) → i < u.length)
    (hM : ∀ b, mapLookup Y (.atom "tuple") = some b → Bdd (TLit (TDA Nd L N n)) b → ∀ lines,
      (∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kg + 2 ≤ m →
        Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_with_negations/1» (D m) b = .ok (Term.list lines)) →
      fcost lines ≤ M ∧ dsum lines ≤ U) :
    ∃ s, (∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kg + 5 ≤ m →
        Elixir.Module.Types.Descr.«tuple_delete_static/2» (D m) (.map Y) (.integer i) = .ok s) ∧ Tz s ∧
      (∀ w, TDen Nd Tz s w → ∃ u, w = gwTup u) ∧ (∃ S, s = .map S ∧ mapLookup S (.atom "dynamic") = none) ∧
      ∀ u, TDen Nd Tz s (gwTup u) ↔ ∃ v₁ y v₂, u = v₁ ++ v₂ ∧ List.length v₁ = i ∧
        GDen Nd L N (n + 1) (.map Y) (gwTup (v₁ ++ y :: v₂)) := by
  have pk := pl.pk
  have sY : DescrT Nd L N n Y := tda_succ_fields pk.gc.shape hY
  obtain ⟨ob, tz, ops', emp, resp⟩ := fetch_base pl sp sp' up tr mapC mono inF sub ops lift
  have inB : ∀ {a}, TDA Nd L N n a → F 0 a := fun h => inF (tda_mono (Nat.le_succ n) h)
  cases hb : mapLookup Y (.atom "tuple") with
  | none =>
    refine ⟨.map [], fun m hm => ?_, mapZ ⟨[], rfl, descrC_nil⟩, fun w hw => absurd hw (gdw_none spZ.gc w),
      ⟨[], rfl, by simp [mapLookup]⟩, fun u => ⟨fun h => absurd h (gdw_none spZ.gc _), ?_⟩⟩
    · unfold Elixir.Module.Types.Descr.«tuple_delete_static/2»
      simp [getMapKeys_single, hb]
    · rintro ⟨v₁, y, v₂, -, -, h⟩
      exact absurd h (gden_tup_none pl hb _)
  | some b =>
    have fb : TField (TDA Nd L N n) b := fieldC_tuple (sY.fields "tuple" b hb)
    have tt : ∀ u, GDen Nd L N (n + 1) (.map Y) (gwTup u) ↔ denTF (TDA Nd L N n) (TDen Nd Ty) b u = Bool.true :=
      fun u => by rw [gden_tup pk hb fb u, denTF_congrE (fun e he w => lift_down pl lift he w)]
    have long' : ∀ u, denTF (TDA Nd L N n) (TDen Nd Ty) b u = Bool.true → i < List.length u := fun u hu =>
      long u ((tt u).mpr hu)
    have wb : Bdd (TLit (TDA Nd L N n)) b := by
      rcases fb with ⟨k', rfl⟩ | wb
      · have := long' [] (denTF_top _ _); simp at this
      · exact wb
    obtain ⟨r, rr, tr', sr⟩ := delete_staticLU (K := K₀ + K₀ + 3 + Kp + Kl + K + Kg) (U := U) (M := M)
      (den' := TDen Nd (G U)) (ob.mono (by omega)) (tz.mono (by omega)) mono inB
      (fun j hj => ⟨fun ha hb => (let ⟨c, hc, run, sem⟩ := (ops' j hj).opt_unionU ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩),
        fun ha hb => (let ⟨c, hc, run, sem⟩ := (ops' j hj).opt_interU ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩), fun ha hb => (let ⟨c, hc, run, sem⟩ := (ops' j hj).opt_diffU ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩)⟩)
      (fun ha => let ⟨e, re, se⟩ := emp ha; ⟨e, fun m hm => re m (by omega), se⟩) resp gmono
      (fun h => gTy (sub (inB h))) (fun j hj => (gob j hj).mono (by omega))
      (fun j hj => (gfu j hj).restrict id (by omega)) (fun e he w => tG (sub (inB he)) w)
      hb wb i long' (fun lines r => hM b hb wb lines fun m hm => r m (by omega))
    have zR : Tz (.map [(.atom "tuple", r)]) := mapZ ⟨_, rfl, descrC_put descrC_nil tr'⟩
    refine ⟨.map [(.atom "tuple", r)], fun m hm => ?_, zR,
      fun w hw => tden_single_tuple spZ hw, ⟨_, rfl, by simp [mapLookup]⟩, fun u => ?_⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      exact rr k (by omega)
    · rw [tden_field spZ mapZ zU trZ (E := G U) id tr' u, sr]
      simp only [tt]

end

/-! The static insertion into a static map type of a group holding only tuples. -/

/-- `tuple_insert_static/3` on a static map type of a group holding only tuples: one map at every call depth from a
bound on, which, once hashed, is a type of the group of the same depth holding the tuples with a value inserted. -/
theorem g_ins_static {Nd L : List Term} {N j K₀ : Nat} (pl : GPkgL Nd L N j K₀) {Y : List (Term × Term)}
    (hY : TDA Nd L N (j + 1) (.map Y)) (sY : mapLookup Y (.atom "dynamic") = none) {x : Term}
    (hx : TDA Nd L N j x) (i : Nat) :
    ∃ s, (∀ m, K₀ + K₀ + 6 ≤ m →
        Elixir.Module.Types.Descr.«tuple_insert_static/3» (D m) (.map Y) (.integer i) x = .ok s) ∧
      (∃ Z, s = .map Z ∧ mapLookup Z (.atom "dynamic") = none) ∧
      (HashD N (· ∈ L) s → TDA Nd L N (j + 1) s ∧ ((∀ w, GDen Nd L N (j + 1) (.map Y) w → ∃ u, w = gwTup u) →
        ∀ w, GDen Nd L N (j + 1) s w ↔ ∃ u, w = gwTup u ∧
          Ins (fun v => GDen Nd L N (j + 1) (.map Y) (gwTup v)) i (GDen Nd L N (j + 1) x) u)) := by
  have pk := pl.pk
  have sYd : DescrT Nd L N j Y := tda_succ_fields pk.gc.shape hY
  cases hb : mapLookup Y (.atom "tuple") with
  | none =>
    refine ⟨.map [], fun m hm => ?_, ⟨[], rfl, by simp [mapLookup]⟩, fun hh => ⟨tda_map descrC_nil hh,
      fun _ w => ?_⟩⟩
    · unfold Elixir.Module.Types.Descr.«tuple_insert_static/3»
      simp [getMapKeys_single, hb]
    · refine ⟨fun h => absurd h (gdw_none pk.gc w), ?_⟩
      rintro ⟨u, -, w₁, y, w₂, -, -, -, h⟩
      exact absurd h (gden_tup_none pl hb _)
  | some b =>
    have fb : TField (TDA Nd L N j) b := fieldC_tuple (sYd.fields "tuple" b hb)
    obtain ⟨res, run⟩ := insert_static_okU (den := gdw (TDA Nd L N (j + 1)) Nd nodeExp) pl.obE hb fb hx i
    obtain ⟨b', e, tb', sb'⟩ := insert_static (den := gdw (TDA Nd L N (j + 1)) Nd nodeExp) pl.obE
      (n := K₀ + K₀ + 3) (Nat.le_refl _) hb fb hx i (run _ (Nat.le_refl _))
    subst e
    refine ⟨_, fun m hm => ?_, ⟨_, rfl, by rw [lookup_put]; simpa using sY⟩, fun hh =>
      ⟨tda_map (descrC_put sYd tb') hh, fun onlyY w => ?_⟩⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      exact run k (by omega)
    · rw [gden_put pk tb' w]
      constructor
      · rintro (⟨hw, ne⟩ | ⟨u, rfl, hu⟩)
        · obtain ⟨u, rfl⟩ := onlyY w hw
          exact absurd (by rw [gptW_tup]) ne
        · exact ⟨u, rfl, (sb' u).mp hu |> (ins_congr fun v => (gden_tup pk hb fb v).symm).mp⟩
      · rintro ⟨u, rfl, hu⟩
        exact Or.inr ⟨u, rfl, (sb' u).mpr ((ins_congr fun v => (gden_tup pk hb fb v).symm).mpr hu)⟩

/-! `tuple_insert_at_checked/3` on a gradual type of a group, under a deep invariant covering the intermediate results:
the dynamic part is intersected with the tuples long enough, the static insertion runs on that and on the static part,
and the results are united; the union is left to the caller, which picks the levels where it runs. -/

theorem ins_iff {V : Type} {P P' : List V → Prop} {i : Nat} {Q Q' : V → Prop} {w : List V} (hP : ∀ u, P u ↔ P' u)
    (hQ : ∀ y, Q y ↔ Q' y) : Ins P i Q w ↔ Ins P' i Q' w := by
  simp only [Ins, hP, hQ]

theorem ins_long {V : Type} {P : List V → Prop} {i : Nat} {Q : V → Prop} {w : List V} :
    Ins (fun v => P v ∧ i ≤ v.length) i Q w ↔ Ins P i Q w := by
  constructor
  · rintro ⟨w₁, y, w₂, e, l, hy, h, -⟩; exact ⟨w₁, y, w₂, e, l, hy, h⟩
  · rintro ⟨w₁, y, w₂, e, l, hy, h⟩; exact ⟨w₁, y, w₂, e, l, hy, h, by simp; omega⟩

/-- `tuple_insert_at_checked/3` of a static value of a group into a gradual map type of a group, under a deep invariant
covering the open tuple literal, the intersection of the dynamic part with it, and the insertions into that and into
the static part (each fixed at every call depth from a bound on): from a bound on, a map result is the union of the
dynamic wrapper of the first insertion with the second, maps that are types of the group of every depth from `Jn` on,
holding the tuples of the dynamic part and of the static part with a value inserted. -/
theorem g_ins_grad_pre {Nd L : List Term} {N : Nat} (pkL : ∀ d, ∃ K, GPkgL Nd L N d K) (lev : DLevC Nd L N) {n : Nat}
    {X : List (Term × Term)} (gX : GG Nd L N (n + 1) (.map X)) {Dy : Term}
    (hD : mapLookup X (.atom "dynamic") = some Dy) {x : Term} (hx : TDA Nd L N n x) (i : Nat) {k : Int}
    (rk : Elixir.Module.Types.Descr.«tuple_of_size_at_least/1» (.integer i) = .ok (tszG k i))
    (key : KeyOk (.tuple #[.integer k, .atom "open", Term.list (List.replicate i (.atom "term"))]))
    (hT : HashD N (· ∈ L) (tszG k i))
    (h₁ : ∀ c, (∃ B, ∀ m, B ≤ m →
      Elixir.Module.Types.Descr.«opt_intersection/2» (D m) Dy (tszG k i) = .ok c) → HashD N (· ∈ L) c)
    (h₂ : ∀ c s, (∃ B, ∀ m, B ≤ m →
      Elixir.Module.Types.Descr.«opt_intersection/2» (D m) Dy (tszG k i) = .ok c) →
      (∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«tuple_insert_static/3» (D m) c (.integer i) x = .ok s) →
      HashD N (· ∈ L) s)
    (h₃ : ∀ s, (∃ B, ∀ m, B ≤ m →
      Elixir.Module.Types.Descr.«tuple_insert_static/3» (D m) (.map (rmDyn X)) (.integer i) x = .ok s) →
      HashD N (· ∈ L) s) :
    ∃ B Jn C₂ SR, mapLookup C₂ (.atom "dynamic") = none ∧ mapLookup SR (.atom "dynamic") = none ∧
      (∀ J, Jn ≤ J → TDA Nd L N J (.map C₂) ∧ TDA Nd L N J (.map SR) ∧
        (∀ w, GDen Nd L N J (.map C₂) w ↔ ∃ u, w = gwTup u ∧
          Ins (fun v => GDen Nd L N (n + 1) Dy (gwTup v)) i (GDen Nd L N (n + 1) x) u) ∧
        ((∀ w, GDen Nd L N (n + 1) (.map (rmDyn X)) w → ∃ u, w = gwTup u) →
          ∀ w, GDen Nd L N J (.map SR) w ↔ ∃ u, w = gwTup u ∧
            Ins (fun v => GDen Nd L N (n + 1) (.map (rmDyn X)) (gwTup v)) i (GDen Nd L N (n + 1) x) u)) ∧
      ∀ m, B ≤ m → ∀ r,
        Elixir.Module.Types.Descr.«tuple_insert_at_checked/3» (D m) (.map X) (.integer i) x = .ok r →
        r = .atom "badindex" ∨ r = .atom "badtuple" ∨
        ((∀ w, GDen Nd L N (n + 1) (.map (rmDyn X)) w → ∃ u, w = gwTup u) ∧
          Elixir.Module.Types.Descr.«opt_union/2» (D m) (.map [(.atom "dynamic", .map C₂)]) (.map SR) = .ok r) := by
  obtain ⟨K₀, pl₀⟩ := pkL n
  have pk₀ := pl₀.pk
  obtain ⟨tS, tD⟩ := gg_parts pl₀ gX
  obtain ⟨tDy, shD⟩ := tD Dy hD
  have sS : mapLookup (rmDyn X) (.atom "dynamic") = none := (g_descr pk₀ tS).static
  have shD' : Dy = .atom "term" ∨ ∃ B, Dy = .map B ∧ mapLookup B (.atom "dynamic") = none := by
    rcases shD with rfl | ⟨B, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨B, rfl, (g_descr pk₀ tDy).static⟩
  obtain ⟨tT, sT⟩ := tszG_tda pk₀ key hT
  obtain ⟨K, Kp, Kl, Kg, Kz, Fn, Ty, Tp, Tz, F, G, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, cg, ops, lift,
    gmono, gTy, gob, gfu, tG, spZ, zU, mapZ, trZ, Bz, hBz⟩ := lev (n + 1) 1 0
  have gOf : ∀ {j a}, F j a → G 0 a := fun h => lvl_le gmono (Nat.zero_le 0) (gTy (sub h))
  -- The intersection of the dynamic part with the tuples long enough.
  obtain ⟨c₁, hc₁, rc₁, sc₁⟩ := (ops 0 (by omega)).opt_interU (inF tDy) (inF tT)
  have rc₁' : ∀ m, Kl ≤ m →
      Elixir.Module.Types.Descr.«opt_intersection/2» (D m) Dy (tszG k i) = .ok c₁ := fun m hm => by
    simpa [Elixir.Module.Types.Descr.«opt_intersection/2»] using rc₁ m hm
  obtain ⟨C, rfl⟩ := opt_inter_map_out (D Kl) shD' (Y := [(.atom "tuple", .tuple #[.integer k, .atom "open",
    Term.list (List.replicate i (.atom "term"))])]) (by simp [mapLookup]) (rc₁' Kl (Nat.le_refl _))
  obtain ⟨tC, sC⟩ := hBz (zU (gOf hc₁)) (h₁ _ ⟨Kl, rc₁'⟩) (Bz + n + 1) (by omega)
  have semC : ∀ w, GDen Nd L N (Bz + n + 1) (.map C) w ↔
      GDen Nd L N (n + 1) Dy w ∧ GDen Nd L N (n + 1) (tszG k i) w := fun w => by
    rw [← sC w, ← trZ (gOf hc₁) w, ← tG (sub hc₁) w, lift tDy, lift tT]
    exact sc₁ w
  have onlyC : ∀ w, GDen Nd L N (Bz + n + 1) (.map C) w → ∃ u, w = gwTup u := fun w hw => by
    obtain ⟨u, rfl, -⟩ := (sT w).mp ((semC w).mp hw).2
    exact ⟨u, rfl⟩
  have upx : ∀ y, GDen Nd L N (Bz + n + 1) x y ↔ GDen Nd L N (n + 1) x y := fun y =>
    (gden_up pkL (show n + 1 ≤ Bz + n + 1 by omega) (tda_mono (Nat.le_succ n) hx) y).symm
  -- The insertion into the intersection, at depth `Bz + n + 1`.
  obtain ⟨K₁, pl₁⟩ := pkL (Bz + n)
  obtain ⟨c₂, rc₂, ⟨C₂, rfl, sC₂⟩, tc₂⟩ := g_ins_static pl₁ tC (g_descr pl₁.pk tC).static
    (tda_mono (show n ≤ Bz + n by omega) hx) i
  obtain ⟨tC₂, semC₂⟩ := tc₂ (h₂ _ _ ⟨Kl, rc₁'⟩ ⟨_, rc₂⟩)
  -- The insertion into the static part.
  obtain ⟨sr, rsr, ⟨SR, rfl, sSR⟩, tsr⟩ := g_ins_static pl₀ tS sS hx i
  obtain ⟨tSR, semSR⟩ := tsr (h₃ _ ⟨_, rsr⟩)
  refine ⟨K₀ + K₀ + 6 + (K₁ + K₁ + 6) + Kl + K + Kp, Bz + n + 1, C₂, SR, sC₂, sSR,
    fun J hJ => ⟨tda_mono (by omega) tC₂, tda_mono (by omega) tSR, fun w => ?_, fun onlyS w => ?_⟩,
    fun m hm r run => ?_⟩
  · rw [← gden_up pkL hJ tC₂ w, semC₂ onlyC w]
    refine exists_congr fun u => and_congr_right fun _ => (ins_iff (fun v => semC _) upx).trans ?_
    refine (ins_iff (fun v => and_congr_right fun _ => (sT _).trans ⟨fun ⟨u', e, h⟩ => ?_,
      fun h => ⟨v, rfl, h⟩⟩) (fun _ => Iff.rfl)).trans ins_long
    rw [gwTup_inj e]; exact h
  · rw [← gden_up pkL (show n + 1 ≤ J by omega) tSR w, semSR onlyS w]
  · have sS' : DescrT Nd L N n (rmDyn X) := tda_succ_fields pk₀.gc.shape tS
    have tR : TDA Nd L N (n + 1) (.map (rmT (rmDyn X))) := tda_map (descrC_rmT sS') (hashD_rmT (tda_hashD tS))
    obtain ⟨kd, rkd⟩ : ∃ kd : Bool, Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "tuple") =
        .ok (boolAtom kd) := by
      rcases shD with rfl | ⟨DX, rfl⟩
      · exact ⟨Bool.true, rfl⟩
      · refine ⟨(mapLookup DX (.atom "tuple")).isSome, ?_⟩
        cases h : (mapLookup DX (.atom "tuple")).isSome <;>
          simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, boolAtom, h]
    obtain ⟨sz, rsz⟩ : ∃ sz : Bool, Lynx.Except.orElse (Erlang.erlang.«==/2» (.integer i) (.integer 0))
        (Elixir.Module.Types.Descr.«tuple_of_size_at_least_static?/2» (D m) (.map (rmDyn X)) (.integer i)) =
        .ok (boolAtom sz) := by
      by_cases z : i = 0
      · subst z
        exact ⟨Bool.true, by simp [Lynx.Except.orElse, Erlang.erlang.«==/2», boolAtom]⟩
      · have eq0 : Erlang.erlang.«==/2» (.integer (i : Int)) (.integer 0) = .ok (.atom "false") := by
          simp [Erlang.erlang.«==/2»]; omega
        obtain ⟨sz, rs, -⟩ := g_size1 pl₀ sp sp' up tr mapC mono inF sub ops lift tS i (by omega) (m := m)
          (by omega)
        exact ⟨sz, by rw [eq0]; simpa [Lynx.Except.orElse] using rs⟩
    have wrap : getMapKeys [.atom "dynamic"] (.map C₂) = [] := by simp [getMapKeys_single, sC₂]
    unfold Elixir.Module.Types.Descr.«tuple_insert_at_checked/3» at run
    simp only [Erlang.maps.«take/2», hD, Elixir.Module.Types.Descr.«tuple_only?/1», Erlang.maps.«remove/2»,
      equalExact_eq_decide] at run
    simp only [filter_dyn, filter_t, rkd, g_empty1 pk₀ tR (show K₀ ≤ m by omega), rsz, rsr m (by omega), rk,
      Elixir.Module.Types.Descr.«opt_intersection/2», rc₁ m (by omega), g_empty1 pl₁.pk tC (show K₁ ≤ m by omega),
      g_empty1 pk₀ tS (show K₀ ≤ m by omega), rc₂ m (by omega), wrap, Lynx.Except.ok_bind] at run
    generalize e₁ : bp (∀ w, ¬GDen Nd L N (n + 1) (.map (rmT (rmDyn X))) w) = b₁ at run
    generalize bp (∀ w, ¬GDen Nd L N (Bz + n + 1) (.map C) w) = b₂ at run
    generalize bp (∀ w, ¬GDen Nd L N (n + 1) (.map (rmDyn X)) w) = b₃ at run
    have onlyS : b₁ = Bool.true → ∀ w, GDen Nd L N (n + 1) (.map (rmDyn X)) w → ∃ u, w = gwTup u := by
      intro h w hw
      subst h
      have none := bp_true.mp e₁
      by_cases ht : (gptW (TDA Nd L N (n + 1)) Nd nodeExp w).1.1 = "tuple"
      · exact gw_tuple ht
      · exact absurd ((gden_rmT pk₀ (rmDyn X) w).mpr ⟨hw, ht⟩) (none w)
    cases kd <;> cases b₁ <;> cases sz <;> cases b₂ <;> cases b₃ <;>
      simp [boolAtom, Lynx.Except.andAlso, Erlang.erlang.«/=/2», Lynx.Term.isMember] at run <;>
      first
      | exact Or.inl run.symm | exact Or.inl run | exact Or.inr (Or.inl run.symm) | exact Or.inr (Or.inl run)
      | exact Or.inr (Or.inr ⟨onlyS rfl, run⟩)

/-! `tuple_delete_at/2` on a gradual type of a group, under a deep invariant covering the intermediate results. -/

/-- The values of a map of tuples only, as tuples. -/
theorem tup_iff {Nd : List Term} {Ty : Term → Prop} {s : Term} {P : List GW → Prop}
    (tup : ∀ w, TDen Nd Ty s w → ∃ u, w = gwTup u) (sem : ∀ u, TDen Nd Ty s (gwTup u) ↔ P u) (w : GW) :
    TDen Nd Ty s w ↔ ∃ u, w = gwTup u ∧ P u := by
  constructor
  · intro h
    obtain ⟨u, rfl⟩ := tup w h
    exact ⟨u, rfl, (sem u).mp h⟩
  · rintro ⟨u, rfl, h⟩
    exact (sem u).mpr h

/-- `tuple_delete_at/2` on a gradual map type of a group, under a deep invariant covering the open tuple literal, the
intersection of the dynamic part with it, the deletion from that, and the deletion from the static part (each fixed
at every call depth from a bound on): from a bound on, a map result is a gradual type over a class holding the types of
the group of some depth from `Jmin` on, whose lower bound holds the tuples of the static part without the element at
the index, and whose upper bound those and the tuples of the dynamic part without it. -/
theorem g_del_grad_core {Nd L : List Term} {N : Nat} (pkL : ∀ d, ∃ K, GPkgL Nd L N d K)
    (unf : ∀ {j a} {A : List (Term × Term)}, TDA Nd L N j a → (∀ m, 3 ≤ m → Unf (D m) a A) →
      TDA Nd L N j (.map A))
    (lev : DLevC Nd L N) {n : Nat} {X : List (Term × Term)} (gX : GG Nd L N (n + 1) (.map X)) {Dy : Term}
    (hD : mapLookup X (.atom "dynamic") = some Dy) (i : Nat) {k : Int}
    (rk : Elixir.Module.Types.Descr.«tuple_of_size_at_least/1» (.integer ((i : Int) + 1)) = .ok (tszG k (i + 1)))
    (key : KeyOk (.tuple #[.integer k, .atom "open", Term.list (List.replicate (i + 1) (.atom "term"))]))
    (hT : HashD N (· ∈ L) (tszG k (i + 1)))
    (h₁ : ∀ c, (∃ B, ∀ m, B ≤ m →
      Elixir.Module.Types.Descr.«opt_intersection/2» (D m) Dy (tszG k (i + 1)) = .ok c) → HashD N (· ∈ L) c)
    (h₂ : ∀ c s, (∃ B, ∀ m, B ≤ m →
      Elixir.Module.Types.Descr.«opt_intersection/2» (D m) Dy (tszG k (i + 1)) = .ok c) →
      (∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«tuple_delete_static/2» (D m) c (.integer i) = .ok s) →
      HashD N (· ∈ L) s)
    (h₃ : ∀ s, (∃ B, ∀ m, B ≤ m →
      Elixir.Module.Types.Descr.«tuple_delete_static/2» (D m) (.map (rmDyn X)) (.integer i) = .ok s) →
      HashD N (· ∈ L) s)
    (Jmin : Nat) :
    ∃ B J Fn Ty K, Jmin ≤ J ∧ SPkg Fn Nd Ty nodeExp K ∧
      (∀ {x}, TDA Nd L N J x → Ty x ∧ ∀ w, GDen Nd L N J x w ↔ TDen Nd Ty x w) ∧
      ∀ m, B ≤ m → ∀ R, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map X) (.integer i) = .ok (.map R) →
        GGT Nd Ty (.map R) ∧ Ty (lower (.map R)) ∧ Ty (upper (.map R)) ∧
        (∀ w, TDen Nd Ty (lower (.map R)) w ↔ ∃ u, w = gwTup u ∧ ∃ v₁ y v₂, u = v₁ ++ v₂ ∧ v₁.length = i ∧
          GDen Nd L N (n + 1) (.map (rmDyn X)) (gwTup (v₁ ++ y :: v₂))) ∧
        ∀ w, TDen Nd Ty (upper (.map R)) w ↔ ∃ u, w = gwTup u ∧ ∃ v₁ y v₂, u = v₁ ++ v₂ ∧ v₁.length = i ∧
          (GDen Nd L N (n + 1) Dy (gwTup (v₁ ++ y :: v₂)) ∨
            GDen Nd L N (n + 1) (.map (rmDyn X)) (gwTup (v₁ ++ y :: v₂))) := by
  obtain ⟨K₀, pl₀⟩ := pkL n
  have pk₀ := pl₀.pk
  obtain ⟨tS, tD⟩ := gg_parts pl₀ gX
  obtain ⟨tDy, shD⟩ := tD Dy hD
  have sS : mapLookup (rmDyn X) (.atom "dynamic") = none := (g_descr pk₀ tS).static
  have shD' : Dy = .atom "term" ∨ ∃ B, Dy = .map B ∧ mapLookup B (.atom "dynamic") = none := by
    rcases shD with rfl | ⟨B, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨B, rfl, (g_descr pk₀ tDy).static⟩
  obtain ⟨tT, sT⟩ := tszG_tda pk₀ key hT
  -- The levels of depth `n + 1`.
  obtain ⟨MS, US, hMS⟩ := del_bound pl₀ (rmDyn X)
  obtain ⟨K, Kp, Kl, Kg, Kz, Fn, Ty, Tp, Tz, F, G, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, cg, ops, lift,
    gmono, gTy, gob, gfu, tG, spZ, zU, mapZ, trZ, Bz, hBz⟩ := lev (n + 1) (MS + 1) US
  have gOf : ∀ {j a}, F j a → G US a := fun h => lvl_le gmono (Nat.zero_le US) (gTy (sub h))
  -- The intersection of the dynamic part with the tuples long enough.
  obtain ⟨c₁, hc₁, rc₁, sc₁⟩ := (ops 0 (by omega)).opt_interU (inF tDy) (inF tT)
  have rc₁' : ∀ m, Kl ≤ m →
      Elixir.Module.Types.Descr.«opt_intersection/2» (D m) Dy (tszG k (i + 1)) = .ok c₁ := fun m hm => by
    simpa [Elixir.Module.Types.Descr.«opt_intersection/2»] using rc₁ m hm
  obtain ⟨C, rfl⟩ := opt_inter_map_out (D Kl) shD' (Y := [(.atom "tuple", .tuple #[.integer k, .atom "open",
    Term.list (List.replicate (i + 1) (.atom "term"))])]) (by simp [mapLookup]) (rc₁' Kl (Nat.le_refl _))
  obtain ⟨tC, sC⟩ := hBz (zU (gOf hc₁)) (h₁ _ ⟨Kl, rc₁'⟩) (Bz + n + 1) (by omega)
  have semC : ∀ w, GDen Nd L N (Bz + n + 1) (.map C) w ↔
      GDen Nd L N (n + 1) Dy w ∧ GDen Nd L N (n + 1) (tszG k (i + 1)) w := fun w => by
    rw [← sC w, ← trZ (gOf hc₁) w, ← tG (sub hc₁) w, lift tDy, lift tT]
    exact sc₁ w
  have longC : ∀ u, GDen Nd L N (Bz + n + 1) (.map C) (gwTup u) → i < u.length := fun u hu => by
    obtain ⟨u', e, h⟩ := (sT _).mp ((semC _).mp hu).2
    rw [← gwTup_inj e] at h; omega
  -- The deletion from the intersection, at depth `Bz + n + 1`.
  obtain ⟨K₁, pl₁⟩ := pkL (Bz + n)
  obtain ⟨M₁, U₁, hM₁⟩ := del_bound pl₁ C
  obtain ⟨K', Kp', Kl', Kg', Kz', Fn', Ty', Tp', Tz', F', G', sp₁, sp₁', up₁, tr₁, mapC₁, mono₁, -, -, inF₁, sub₁,
    -, ops₁, lift₁, gmono₁, gTy₁, gob₁, gfu₁, tG₁, spZ₁, zU₁, mapZ₁, trZ₁, Bz₁, hBz₁⟩ := lev (Bz + n + 1) M₁ U₁
  obtain ⟨c₂, rc₂, zc₂, tup₂, ⟨C₂, rfl, sC₂⟩, sc₂⟩ := g_del_static pl₁ sp₁ sp₁' up₁ tr₁ mapC₁ mono₁ inF₁ sub₁ ops₁
    lift₁ gmono₁ gTy₁ gob₁ gfu₁ tG₁ spZ₁ zU₁ mapZ₁ trZ₁ tC i longC (fun b hb wb lines r => hM₁ b hb wb _ lines r)
  -- The final depth, where the union runs.
  obtain ⟨tC₂, sC₂'⟩ := hBz₁ zc₂ (h₂ _ _ ⟨Kl, rc₁'⟩ ⟨_, rc₂⟩) (Bz₁ + Bz + n + Jmin + 1) (by omega)
  obtain ⟨K₂, pl₂⟩ := pkL (Bz₁ + Bz + n + Jmin)
  obtain ⟨K'', -, Kl'', -, -, Fn₂, Ty₂, -, -, F₂, -, sp₂, -, -, -, -, mono₂, fT₂, fN₂, inF₂, sub₂, cg₂, ops₂, lift₂,
    -⟩ := lev (Bz₁ + Bz + n + Jmin + 1) 1 0
  have tyJ : ∀ {x}, TDA Nd L N (Bz₁ + Bz + n + Jmin + 1) x → Ty₂ x ∧
      ∀ w, GDen Nd L N (Bz₁ + Bz + n + Jmin + 1) x w ↔ TDen Nd Ty₂ x w := fun h => ⟨sub₂ (inF₂ h), lift₂ h⟩
  -- The values of the deletion from the intersection.
  have semC₂ : ∀ w, TDen Nd Ty₂ (.map C₂) w ↔ ∃ u, w = gwTup u ∧ ∃ v₁ y v₂, u = v₁ ++ v₂ ∧ v₁.length = i ∧
      GDen Nd L N (n + 1) Dy (gwTup (v₁ ++ y :: v₂)) := fun w => by
    rw [← lift₂ tC₂ w, ← sC₂' w]
    refine tup_iff tup₂ (fun u => (sc₂ u).trans ?_) w
    refine exists_congr fun v₁ => exists_congr fun y => exists_congr fun v₂ => and_congr_right fun _ =>
      and_congr_right fun l₁ => (semC _).trans ⟨fun h => h.1, fun h => ⟨h, (sT _).mpr ⟨_, rfl, ?_⟩⟩⟩
    simp; omega
  -- The checks of the gradual branch.
  have sS' : DescrT Nd L N n (rmDyn X) := tda_succ_fields pk₀.gc.shape tS
  have tR : TDA Nd L N (n + 1) (.map (rmT (rmDyn X))) := tda_map (descrC_rmT sS') (hashD_rmT (tda_hashD tS))
  obtain ⟨kd, rkd⟩ : ∃ kd : Bool, Elixir.Module.Types.Descr.«descr_key?/2» Dy (.atom "tuple") = .ok (boolAtom kd) := by
    rcases shD with rfl | ⟨DX, rfl⟩
    · exact ⟨Bool.true, rfl⟩
    · refine ⟨(mapLookup DX (.atom "tuple")).isSome, ?_⟩
      cases h : (mapLookup DX (.atom "tuple")).isSome <;>
        simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, boolAtom, h]
  by_cases longS : ∀ u, GDen Nd L N (n + 1) (.map (rmDyn X)) (gwTup u) → i < u.length
  rotate_left
  · -- Some tuple of the static part is too short: no map.
    refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + 1, _, Fn₂, Ty₂, K'', by omega, sp₂, tyJ, fun m hm R run => ?_⟩
    obtain ⟨sz, rsz, ssz⟩ := g_size1 pl₀ sp sp' up tr mapC mono inF sub ops lift tS (i + 1) (by omega) hm
    have sz_f : sz = Bool.false := by
      cases sz
      · rfl
      · exact absurd (fun u hu => ssz.mp rfl u hu) longS
    subst sz_f
    rw [Elixir.Module.Types.Descr.«tuple_delete_at/2».eq_def] at run
    simp [Lynx.Except.andAlso, Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2», Int.isGE_compare,
      Erlang.maps.«take/2», hD, Elixir.Module.Types.Descr.«tuple_only?/1», Erlang.maps.«remove/2»] at run
    simp only [filter_dyn, filter_tdyn, rkd, g_empty1 pk₀ tR (show K₀ ≤ m by omega)] at run
    have rsz' : Elixir.Module.Types.Descr.«tuple_of_size_at_least_static?/2» (D m) (.map (rmDyn X))
        (.integer ((i : Int) + 1)) = .ok (boolAtom Bool.false) := by simpa using rsz
    simp only [rsz'] at run
    generalize bp (∀ w, ¬GDen Nd L N (n + 1) (.map (rmT (rmDyn X))) w) = b at run
    cases kd <;> cases b <;> simp [boolAtom, Erlang.erlang.«/=/2»] at run
  -- The deletion from the static part.
  obtain ⟨sr, rsr, zsr, tupr, ⟨SR, rfl, sSR⟩, ssr⟩ := g_del_static pl₀ sp sp' up tr mapC mono inF sub ops lift
    gmono gTy gob gfu tG spZ zU mapZ trZ tS i longS
    (fun b hb wb lines r => let ⟨a, c⟩ := hMS b hb wb _ lines r; ⟨by omega, c⟩)
  obtain ⟨tSR, sSR'⟩ := hBz zsr (h₃ _ ⟨_, rsr⟩) (Bz₁ + Bz + n + Jmin + 1) (by omega)
  have semSR : ∀ w, TDen Nd Ty₂ (.map SR) w ↔ ∃ u, w = gwTup u ∧ ∃ v₁ y v₂, u = v₁ ++ v₂ ∧ v₁.length = i ∧
      GDen Nd L N (n + 1) (.map (rmDyn X)) (gwTup (v₁ ++ y :: v₂)) := fun w => by
    rw [← lift₂ tSR w, ← sSR' w]; exact tup_iff tupr ssr w
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kg + 5 + (K₁ + K₁ + 3 + Kp' + Kl' + K' + Kg' + 5) + Kl'' + 3, _, Fn₂, Ty₂,
    K'', by omega, sp₂, tyJ, fun m hm R run => ?_⟩
  obtain ⟨sz, rsz, ssz⟩ := g_size1 pl₀ sp sp' up tr mapC mono inF sub ops lift tS (i + 1) (by omega) (m := m)
    (by omega)
  have sz_t : sz = Bool.true := ssz.mpr fun u hu => longS u hu
  subst sz_t
  have rsz' : Elixir.Module.Types.Descr.«tuple_of_size_at_least_static?/2» (D m) (.map (rmDyn X))
      (.integer ((i : Int) + 1)) = .ok (boolAtom Bool.true) := by simpa using rsz
  obtain ⟨R', rR, gR, lR, uR, slR, suR⟩ := g_dyn_unionGT pl₂.pk sp₂ mono₂ fT₂ fN₂ inF₂ sub₂ cg₂ ops₂ lift₂ unf (M := 0)
    (inF₂ tC₂) (Or.inr ⟨C₂, rfl, sC₂⟩) (inF₂ tSR) (m := m) (by omega)
  have wrap : getMapKeys [.atom "dynamic"] (.map C₂) = [] := by simp [getMapKeys_single, sC₂]
  rw [Elixir.Module.Types.Descr.«tuple_delete_at/2».eq_def] at run
  simp [Lynx.Except.andAlso, Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2», Int.isGE_compare,
    Erlang.maps.«take/2», hD, Elixir.Module.Types.Descr.«tuple_only?/1», Erlang.maps.«remove/2»] at run
  simp only [filter_dyn, filter_tdyn, rkd, g_empty1 pk₀ tR (show K₀ ≤ m by omega), rsz', rsr m (by omega), rk,
    rc₁' m (by omega), g_empty1 pl₁.pk tC (show K₁ ≤ m by omega), g_empty1 pk₀ tS (show K₀ ≤ m by omega),
    rc₂ m (by omega), wrap, rR, Lynx.Except.ok_bind] at run
  have eR : R' = .map R := by
    generalize bp (∀ w, ¬GDen Nd L N (n + 1) (.map (rmT (rmDyn X))) w) = b₁ at run
    generalize bp (∀ w, ¬GDen Nd L N (Bz + n + 1) (.map C) w) = b₂ at run
    generalize bp (∀ w, ¬GDen Nd L N (n + 1) (.map (rmDyn X)) w) = b₃ at run
    cases kd <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> simp [boolAtom, Erlang.erlang.«/=/2»] at run <;> exact run
  subst eR
  refine ⟨gR, sub₂ lR, sub₂ uR, fun w => (slR w).trans (semSR w), fun w => (suR w).trans ?_⟩
  rw [semC₂, semSR]
  constructor
  · rintro (⟨u, rfl, v₁, y, v₂, rfl, l, h⟩ | ⟨u, rfl, v₁, y, v₂, rfl, l, h⟩)
    · exact ⟨_, rfl, v₁, y, v₂, rfl, l, Or.inl h⟩
    · exact ⟨_, rfl, v₁, y, v₂, rfl, l, Or.inr h⟩
  · rintro ⟨u, rfl, v₁, y, v₂, rfl, l, h | h⟩
    · exact Or.inl ⟨_, rfl, v₁, y, v₂, rfl, l, h⟩
    · exact Or.inr ⟨_, rfl, v₁, y, v₂, rfl, l, h⟩

/-! The deep invariant covering the intermediate results. The results fixed at every call depth from a bound on are
named before the invariant is chosen (`unifv`), so one invariant covers them all. -/

/-- The result a computation gives at every call depth from a bound on, if any. -/
noncomputable def unifv (f : Nat → Except Exception Term) : Term := by
  classical
  exact if h : ∃ s B, ∀ m, B ≤ m → f m = .ok s then Classical.choose h else .atom "nil"

theorem unifv_eq {f : Nat → Except Exception Term} {s : Term} (h : ∃ B, ∀ m, B ≤ m → f m = .ok s) : unifv f = s := by
  have ex : ∃ s B, ∀ m, B ≤ m → f m = .ok s := ⟨s, h⟩
  rw [unifv]
  split
  rotate_left
  · contradiction
  rename_i ex'
  obtain ⟨B, hB⟩ := Classical.choose_spec ex'
  obtain ⟨B', hB'⟩ := h
  exact Except.ok.inj ((hB (B + B') (by omega)).symm.trans (hB' (B + B') (by omega)))

/-- The gradual types of a group under a deep invariant, or no type holding values from a bound on. -/
theorem gg_or {Nd L : List Term} {N : Nat} {node : Term} (cn : Canonical node) (mt : node ∈ Nd)
    (pkL : ∀ d, ∃ K, GPkgL Nd L N d K) (n : Nat) {a : Term} (ca : Canonical a) (ha : HashD N (· ∈ L) a) :
    (∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) a (.tuple #[.integer n, node]) ≠ .ok (.atom "true")) ∨
      GG Nd L N (n + 1) a := by
  obtain ⟨K₀, pl⟩ := pkL n
  by_cases ex : ∃ m₀, K₀ ≤ m₀ ∧ «arrows_gradual?/2» (D m₀) a (.tuple #[.integer n, node]) = .ok (.atom "true")
  · obtain ⟨m₀, hm₀, h₀⟩ := ex
    exact Or.inr (gg_of_gradual cn mt n pl.pk hm₀ h₀ ca ha)
  · exact Or.inl ⟨K₀, fun m hm h => ex ⟨m, hm, h⟩⟩

/-- `tuple_delete_at/2` on a static map type of a group, whose result at every call depth from a bound on is hashed:
from a bound on, a map result is a type of the group of every large enough depth, holding the tuples of the type
without the element at the index. -/
theorem g_del_stat {Nd L : List Term} {N : Nat} (pkL : ∀ d, ∃ K, GPkgL Nd L N d K) (lev : DLevC Nd L N) {n : Nat}
    {Y : List (Term × Term)} (hY : TDA Nd L N (n + 1) (.map Y)) (sY : mapLookup Y (.atom "dynamic") = none) (i : Nat)
    (hh : ∀ r, (∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map Y) (.integer i) = .ok r) →
      HashD N (· ∈ L) r) :
    ∃ B Bj, ∀ m, B ≤ m → ∀ R, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map Y) (.integer i) = .ok (.map R) →
      ∀ j, Bj ≤ j → TDA Nd L N j (.map R) ∧ ∀ w, GDen Nd L N j (.map R) w ↔ ∃ u, w = gwTup u ∧
        ∃ v₁ y v₂, u = v₁ ++ v₂ ∧ v₁.length = i ∧ GDen Nd L N (n + 1) (.map Y) (gwTup (v₁ ++ y :: v₂)) := by
  obtain ⟨K₀, pl⟩ := pkL n
  obtain ⟨M, U, hM⟩ := del_bound pl Y
  obtain ⟨K, Kp, Kl, Kg, Kz, Fn, Ty, Tp, Tz, F, G, sp, sp', up, tr, mapC, mono, -, -, inF, sub, -, ops, lift,
    gmono, gTy, gob, gfu, tG, spZ, zU, mapZ, trZ, Bz, hBz⟩ := lev (n + 1) M U
  obtain ⟨dres, rd, -⟩ := g_deleteU pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG hY sY i
    (fun b hb wb lines r => hM b hb wb _ lines r)
  have hd := hh _ ⟨_, rd⟩
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kg + 5, Bz, fun m hm R run j hj => ?_⟩
  obtain ⟨res, run', ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, -, r, rfl, tr', sr⟩⟩ :=
    g_delete pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG hY sY i
      (fun b hb wb lines r => hM b hb wb _ lines r) (m := m) hm
  · rw [run] at run'; cases run'
  · rw [run] at run'; cases run'
  rw [run] at run'
  cases run'
  have e := Except.ok.inj ((rd m hm).symm.trans run)
  subst e
  have zR : Tz (.map [(.atom "tuple", r)]) := mapZ ⟨_, rfl, descrC_put descrC_nil tr'⟩
  obtain ⟨tR, sR⟩ := hBz zR hd j hj
  refine ⟨tR, fun w => (sR w).symm.trans (tup_iff (fun w hw => tden_single_tuple spZ hw) (fun u => ?_) w)⟩
  rw [tden_field spZ mapZ zU trZ (E := G U) id tr' u, sr]

/-- What `tuple_delete_at/2` gives on a gradual map type of a group, under a deep invariant covering its intermediate
results and the deletions from its bounds: from a bound `B` on, a map result is a gradual type over a class holding
the types of the group of depth `J`, whose bounds hold the tuples of the bounds of the input without the element at
the index, as do the map results of the deletions from the bounds, types of depth `J`. -/
structure DelGrad (Nd L : List Term) (N n : Nat) (X : List (Term × Term)) (Dy : Term) (i B J : Nat)
    (Fn Ty : Term → Prop) (K : Nat) : Prop where
  sp : SPkg Fn Nd Ty nodeExp K
  tyJ : ∀ {x}, TDA Nd L N J x → Ty x ∧ ∀ w, GDen Nd L N J x w ↔ TDen Nd Ty x w
  gX : GG Nd L N (n + 1) (.map X)
  hD : mapLookup X (.atom "dynamic") = some Dy
  run : ∀ m, B ≤ m → ∀ R, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map X) (.integer i) = .ok (.map R) →
    GGT Nd Ty (.map R) ∧ Ty (lower (.map R)) ∧ Ty (upper (.map R)) ∧
    (∀ w, TDen Nd Ty (lower (.map R)) w ↔ ∃ u, w = gwTup u ∧ ∃ v₁ y v₂, u = v₁ ++ v₂ ∧ v₁.length = i ∧
      GDen Nd L N (n + 1) (.map (rmDyn X)) (gwTup (v₁ ++ y :: v₂))) ∧
    ∀ w, TDen Nd Ty (upper (.map R)) w ↔ ∃ u, w = gwTup u ∧ ∃ v₁ y v₂, u = v₁ ++ v₂ ∧ v₁.length = i ∧
      (GDen Nd L N (n + 1) Dy (gwTup (v₁ ++ y :: v₂)) ∨
        GDen Nd L N (n + 1) (.map (rmDyn X)) (gwTup (v₁ ++ y :: v₂)))
  stat : ∀ Y, (Y = rmDyn X ∨ Dy = .map Y) → ∀ m, B ≤ m → ∀ R,
    Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map Y) (.integer i) = .ok (.map R) →
    TDA Nd L N J (.map R) ∧ ∀ w, GDen Nd L N J (.map R) w ↔ ∃ u, w = gwTup u ∧
      ∃ v₁ y v₂, u = v₁ ++ v₂ ∧ v₁.length = i ∧ GDen Nd L N (n + 1) (.map Y) (gwTup (v₁ ++ y :: v₂))

/-- The deletion from a type with arrows of a group of depth `n + 1`, from a bound on: no gradual input giving a map,
a static map giving a static map, or a gradual map as `DelGrad` says. -/
theorem g_del_chain {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple : Term} (ct : Canonical tuple) (i : Nat) :
    ∃ B, (∀ m, B ≤ m → «arrows_gradual?/2» (D m) tuple (.tuple #[.integer n, node]) = .ok (.atom "true") →
        ∀ R, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) tuple (.integer i) ≠ .ok (.map R)) ∨
      (∃ X, tuple = .map X ∧ mapLookup X (.atom "dynamic") = none ∧ ∀ m, B ≤ m → ∀ R,
        Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) tuple (.integer i) = .ok (.map R) →
        mapLookup R (.atom "dynamic") = none) ∨
      ∃ Nd L N X Dy J Fn Ty K, tuple = .map X ∧ DelGrad Nd L N n X Dy i B J Fn Ty K := by
  obtain ⟨k, rk, key⟩ := tszG_run (i + 1)
  have rk' : Elixir.Module.Types.Descr.«tuple_of_size_at_least/1» (.integer ((i : Int) + 1)) =
      .ok (tszG k (i + 1)) := by simpa using rk
  -- The intermediate results, named before the invariant.
  let X₀ : List (Term × Term) := match tuple with | .map X => X | _ => []
  let Dy₀ : Term := (mapLookup X₀ (.atom "dynamic")).getD (.atom "term")
  let Y₀ : List (Term × Term) := match Dy₀ with | .map B => B | _ => []
  let c₁ := unifv fun m => Elixir.Module.Types.Descr.«opt_intersection/2» (D m) Dy₀ (tszG k (i + 1))
  let c₂ := unifv fun m => Elixir.Module.Types.Descr.«tuple_delete_static/2» (D m) c₁ (.integer i)
  let sr := unifv fun m => Elixir.Module.Types.Descr.«tuple_delete_static/2» (D m) (.map (rmDyn X₀)) (.integer i)
  let dS := unifv fun m => Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map (rmDyn X₀)) (.integer i)
  let dD := unifv fun m => Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map Y₀) (.integer i)
  let dX := unifv fun m => Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map X₀) (.integer i)
  obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_del_setupXC cn rn [tuple, tszG k (i + 1), c₁, c₂, sr, dS, dD, dX]
  rcases gg_or cn mt pkL n ct (hx _ (by simp)) with ⟨B, nb⟩ | gT
  · exact ⟨B, Or.inl fun m hm h => absurd h (nb m hm)⟩
  rcases gT.shape with rfl | ⟨X, rfl⟩
  · refine ⟨0, Or.inl fun m _ _ R h => ?_⟩
    rw [Elixir.Module.Types.Descr.«tuple_delete_at/2».eq_def] at h
    simp at h
  obtain ⟨K₀, pl₀⟩ := pkL n
  obtain ⟨tS, tD⟩ := gg_parts pl₀ gT
  cases hD : mapLookup X (.atom "dynamic") with
  | none =>
    -- A static map gives a static map.
    have tX : TDA Nd L N (n + 1) (.map X) := by rw [← rmDyn_static hD]; exact tS
    obtain ⟨M, U, hM⟩ := del_bound pl₀ X
    obtain ⟨K, Kp, Kl, Kg, Kz, Fn, Ty, Tp, Tz, F, G, sp, sp', up, tr, mapC, mono, -, -, inF, sub, -, ops, lift,
      gmono, gTy, gob, gfu, tG, -⟩ := lev (n + 1) M U
    refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kg + 5, Or.inr (Or.inl ⟨X, rfl, hD, fun m hm R run => ?_⟩)⟩
    obtain ⟨res, run', ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, -, r, rfl, -⟩⟩ :=
      g_delete pl₀ sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG tX hD i
        (fun b hb wb lines r => hM b hb wb _ lines r) (m := m) hm
    · rw [run] at run'; cases run'
    · rw [run] at run'; cases run'
    rw [run] at run'
    cases run'
    simp [mapLookup]
  | some Dy =>
    obtain ⟨tDy, shD⟩ := tD Dy hD
    have eX₀ : X₀ = X := rfl
    have eDy₀ : Dy₀ = Dy := by simp [Dy₀, eX₀, hD]
    have sS : mapLookup (rmDyn X) (.atom "dynamic") = none := (g_descr pl₀.pk tS).static
    have hT : HashD N (· ∈ L) (tszG k (i + 1)) := hx _ (by simp)
    -- The deletions from the bounds.
    obtain ⟨BS, BjS, stS⟩ := g_del_stat pkL lev tS sS i fun r hr => by
      have e : dS = r := unifv_eq hr
      rw [← e]; exact hx _ (by simp)
    obtain ⟨BD, BjD, stD⟩ : ∃ BD BjD, ∀ Y, Dy = .map Y → ∀ m, BD ≤ m → ∀ R,
        Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map Y) (.integer i) = .ok (.map R) →
        ∀ j, BjD ≤ j → TDA Nd L N j (.map R) ∧ ∀ w, GDen Nd L N j (.map R) w ↔ ∃ u, w = gwTup u ∧
          ∃ v₁ y v₂, u = v₁ ++ v₂ ∧ v₁.length = i ∧ GDen Nd L N (n + 1) (.map Y) (gwTup (v₁ ++ y :: v₂)) := by
      rcases shD with rfl | ⟨YB, rfl⟩
      · exact ⟨0, 0, fun Y e => by cases e⟩
      have eY₀ : Y₀ = YB := by simp [Y₀, eDy₀]
      obtain ⟨BD, BjD, st⟩ := g_del_stat pkL lev tDy (g_descr pl₀.pk tDy).static i fun r hr => by
        have e : dD = r := by simp only [dD, eY₀]; exact unifv_eq hr
        rw [← e]; exact hx _ (by simp)
      exact ⟨BD, BjD, fun Y e => by cases e; exact st⟩
    -- The deletion from the gradual type.
    obtain ⟨Bc, J, Fn, Ty, K, hJ, sp, tyJ, core⟩ := g_del_grad_core pkL unf lev gT hD i rk' key hT
      (fun c hc => by
        have e : c₁ = c := by simp only [c₁, eDy₀]; exact unifv_eq hc
        rw [← e]; exact hx _ (by simp))
      (fun c s hc hs => by
        have e : c₁ = c := by simp only [c₁, eDy₀]; exact unifv_eq hc
        have e' : c₂ = s := by simp only [c₂, e]; exact unifv_eq hs
        rw [← e']; exact hx _ (by simp))
      (fun s hs => by
        have e : sr = s := unifv_eq hs
        rw [← e]; exact hx _ (by simp)) (BjS + BjD)
    refine ⟨Bc + BS + BD, Or.inr (Or.inr ⟨Nd, L, N, X, Dy, J, Fn, Ty, K, rfl, ⟨sp, tyJ, gT, hD,
      fun m hm => core m (by omega), fun Y hY m hm R run => ?_⟩⟩)⟩
    rcases hY with rfl | hY
    · exact stS m (by omega) R run J (by omega)
    · exact stD Y hY m (by omega) R run J (by omega)

/-! The gradual laws of `tuple_delete_at/2`, for any recursive node. -/

/-- On a gradual type of tuples of a group, the upper bound of the deletion is the deletion from the upper bound. -/
theorem g_delete_upper {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple : Term} (ct : Canonical tuple) (i : Nat) :
    ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) tuple (.tuple #[.integer n, node]) = .ok (.atom "true") →
      ∀ R, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) tuple (.integer i) = .ok (.map R) →
      ∀ u R₂, Elixir.Module.Types.Descr.«upper_bound/1» (D m) tuple = .ok u →
        Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) u (.integer i) = .ok (.map R₂) →
        ∃ uR, Elixir.Module.Types.Descr.«upper_bound/1» (D m) (.map R) = .ok uR ∧
          Elixir.Module.Types.Descr.«equal?/2» (D m) uR (.map R₂) = .ok (.atom "true") := by
  obtain ⟨B, none | ⟨X, rfl, sX, stat⟩ | ⟨Nd, L, N, X, Dy, J, Fn, Ty, K, rfl, dg⟩⟩ := g_del_chain cn rn n ct i
  · exact ⟨B, fun m hm h R run => absurd run (none m hm h R)⟩
  · refine ⟨B + 100, fun m hm _ R run u R₂ ru run₂ => ?_⟩
    rw [upper_bound_run (Or.inr ⟨X, rfl, fun Dy h => by rw [sX] at h; cases h⟩), upper_static sX] at ru
    cases ru
    rw [run] at run₂; cases run₂
    have sR := stat m (by omega) R run
    refine ⟨.map R, by rw [upper_bound_run (Or.inr ⟨R, rfl, fun Dy h => by rw [sR] at h; cases h⟩),
      upper_static sR], ?_⟩
    obtain ⟨δ, rfl⟩ : ∃ δ, m = δ + 100 := ⟨m - 100, by omega⟩
    exact equal_self δ _
  refine ⟨B + K, fun m hm _ R run u R₂ ru run₂ => ?_⟩
  obtain ⟨gR, -, uR, -, suR⟩ := dg.run m (by omega) R run
  rw [upper_bound_run dg.gX.ub, upper_dyn dg.hD] at ru
  cases ru
  obtain ⟨inc, shD⟩ : GSub Nd L N (n + 1) (.map (rmDyn X)) Dy ∧ (Dy = .atom "term" ∨ ∃ Y, Dy = .map Y) := by
    rcases dg.gX with ⟨-, h | ⟨A, e, sA⟩⟩ | ⟨X', Dy', e, hD', -, -, inc, -, sh⟩
    · cases h
    · cases e; have := dg.hD; rw [sA] at this; cases this
    · cases e; rw [dg.hD] at hD'; cases hD'; exact ⟨inc, sh⟩
  rcases shD with rfl | ⟨Y, rfl⟩
  · rw [Elixir.Module.Types.Descr.«tuple_delete_at/2».eq_def] at run₂; simp at run₂
  obtain ⟨tR₂, sR₂⟩ := dg.stat Y (Or.inr rfl) m (by omega) R₂ run₂
  obtain ⟨yR₂, lR₂⟩ := dg.tyJ tR₂
  refine ⟨_, upper_bound_run (GGT.ubGN gR), gT_eq_true dg.sp uR yR₂ (by omega) fun w => ?_⟩
  rw [suR, ← lR₂, sR₂]
  refine exists_congr fun u => and_congr_right fun _ => exists_congr fun v₁ => exists_congr fun y =>
    exists_congr fun v₂ => and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => h.elim id (inc _), Or.inl⟩

/-- On a gradual type of tuples of a group, the lower bound of the deletion is the deletion from the lower bound. -/
theorem g_delete_lower {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple : Term} (ct : Canonical tuple) (i : Nat) :
    ∃ B, ∀ m, B ≤ m → «arrows_gradual?/2» (D m) tuple (.tuple #[.integer n, node]) = .ok (.atom "true") →
      ∀ R, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) tuple (.integer i) = .ok (.map R) →
      ∀ l R₂, Elixir.Module.Types.Descr.«lower_bound/1» (D m) tuple = .ok l →
        Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) l (.integer i) = .ok (.map R₂) →
        ∃ lR, Elixir.Module.Types.Descr.«lower_bound/1» (D m) (.map R) = .ok lR ∧
          Elixir.Module.Types.Descr.«equal?/2» (D m) lR (.map R₂) = .ok (.atom "true") := by
  obtain ⟨B, none | ⟨X, rfl, sX, stat⟩ | ⟨Nd, L, N, X, Dy, J, Fn, Ty, K, rfl, dg⟩⟩ := g_del_chain cn rn n ct i
  · exact ⟨B, fun m hm h R run => absurd run (none m hm h R)⟩
  · refine ⟨B + 100, fun m hm _ R run l R₂ rl run₂ => ?_⟩
    rw [lower_bound_run (Or.inr ⟨X, rfl⟩), lower_static sX] at rl
    cases rl
    rw [run] at run₂; cases run₂
    have sR := stat m (by omega) R run
    refine ⟨.map R, by rw [lower_bound_run (Or.inr ⟨R, rfl⟩), lower_static sR], ?_⟩
    obtain ⟨δ, rfl⟩ : ∃ δ, m = δ + 100 := ⟨m - 100, by omega⟩
    exact equal_self δ _
  refine ⟨B + K, fun m hm _ R run l R₂ rl run₂ => ?_⟩
  obtain ⟨gR, lR, -, slR, -⟩ := dg.run m (by omega) R run
  rw [lower_bound_run (Or.inr ⟨X, rfl⟩)] at rl
  cases rl
  obtain ⟨tR₂, sR₂⟩ := dg.stat (rmDyn X) (Or.inl rfl) m (by omega) R₂ run₂
  obtain ⟨yR₂, lR₂⟩ := dg.tyJ tR₂
  refine ⟨_, lower_bound_run (Or.inr ⟨R, rfl⟩), gT_eq_true dg.sp lR yR₂ (by omega) fun w => ?_⟩
  rw [slR, ← lR₂, sR₂]

/-! The gradual laws of `tuple_insert_at/3` with a static value, for any recursive node. -/

/-- On a gradual type of tuples of a group, inserting a static value: the lower bound of the insertion is the insertion
into the lower bound. -/
theorem g_insert_lower {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple value : Term} (ct : Canonical tuple) (cv : Canonical value)
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (i : Nat) :
    ∃ B, ∀ m, B ≤ m →
      «arrows_gradual?/2» (D m) tuple (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true") →
      ∀ R, Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) tuple (.integer i) value = .ok (.map R) →
      ∀ l R₂, Elixir.Module.Types.Descr.«lower_bound/1» (D m) tuple = .ok l →
        Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) l (.integer i) value = .ok (.map R₂) →
        ∃ lR, Elixir.Module.Types.Descr.«lower_bound/1» (D m) (.map R) = .ok lR ∧
          Elixir.Module.Types.Descr.«equal?/2» (D m) lR (.map R₂) = .ok (.atom "true") := by
  obtain ⟨k, rk, key⟩ := tszG_run i
  -- The intermediate results, named before the invariant.
  let X₀ : List (Term × Term) := match tuple with | .map X => X | _ => []
  let Dy₀ : Term := (mapLookup X₀ (.atom "dynamic")).getD (.atom "term")
  let c₁ := unifv fun m => Elixir.Module.Types.Descr.«opt_intersection/2» (D m) Dy₀ (tszG k i)
  let c₂ := unifv fun m => Elixir.Module.Types.Descr.«tuple_insert_static/3» (D m) c₁ (.integer i) value
  let sr := unifv fun m =>
    Elixir.Module.Types.Descr.«tuple_insert_static/3» (D m) (.map (rmDyn X₀)) (.integer i) value
  obtain ⟨Nd, L, N, mt, hx, pkL, unf, lev⟩ := group_del_setupXC cn rn [tuple, value, tszG k i, c₁, c₂, sr]
  obtain ⟨tV, sV⟩ := arrows_static_tda cn mt n hv cv (hx _ (by simp))
  rcases gg_or cn mt pkL (n + 1) ct (hx _ (by simp)) with ⟨B, nb⟩ | gT
  · exact ⟨B, fun m hm h => absurd h (nb m hm)⟩
  rcases gT.shape with rfl | ⟨X, rfl⟩
  · exact ⟨0, fun m _ _ R h => by rw [insert_at_term] at h; cases h⟩
  obtain ⟨K₀, pl₀⟩ := pkL (n + 1)
  obtain ⟨tS, tD⟩ := gg_parts pl₀ gT
  have sS : mapLookup (rmDyn X) (.atom "dynamic") = none := (g_descr pl₀.pk tS).static
  -- The insertion into the static part, the lower bound.
  obtain ⟨s, rs, -, ts⟩ := g_ins_static pl₀ tS sS tV i
  obtain ⟨tsS, semS⟩ := ts (by
    have e : sr = s := unifv_eq ⟨_, rs⟩
    rw [← e]; exact hx _ (by simp))
  have lowerIns : ∀ m, K₀ + K₀ + 6 ≤ m → ∀ R₂,
      Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) (.map (rmDyn X)) (.integer i) value = .ok (.map R₂) →
      s = .map R₂ ∧ ∀ w, GDen Nd L N (n + 1 + 1) (.map (rmDyn X)) w → ∃ u, w = gwTup u := by
    intro m hm R₂ run₂
    rw [insert_at_static _ _ _ sV] at run₂
    obtain ⟨-, onlyS, srun, -⟩ := g_insert_tuple pl₀ tS sS tV i hm run₂
    exact ⟨Except.ok.inj ((rs m hm).symm.trans srun), onlyS⟩
  cases hD : mapLookup X (.atom "dynamic") with
  | none =>
    -- A static map: both sides are the same static map.
    refine ⟨K₀ + K₀ + 6 + 100, fun m hm _ R run l R₂ rl run₂ => ?_⟩
    rw [lower_bound_run (Or.inr ⟨X, rfl⟩), show lower (.map X) = .map (rmDyn X) from rfl,
      rmDyn_static hD] at rl
    cases rl
    rw [run] at run₂; cases run₂
    have tX : TDA Nd L N (n + 1 + 1) (.map X) := by rw [← rmDyn_static hD]; exact tS
    rw [insert_at_static _ _ _ sV] at run
    obtain ⟨-, -, -, b', e, -, -⟩ := g_insert_tuple pl₀ tX hD tV i (by omega) run
    have sR : mapLookup R (.atom "dynamic") = none := by rw [e, lookup_put]; simpa using hD
    refine ⟨.map R, by rw [lower_bound_run (Or.inr ⟨R, rfl⟩), lower_static sR], ?_⟩
    obtain ⟨δ, rfl⟩ : ∃ δ, m = δ + 100 := ⟨m - 100, by omega⟩
    exact equal_self δ _
  | some Dy =>
    have eDy₀ : Dy₀ = Dy := by simp [Dy₀, X₀, hD]
    have hT : HashD N (· ∈ L) (tszG k i) := hx _ (by simp)
    obtain ⟨Bp, Jn, C₂, SR, sC₂, sSR, facts, runEq⟩ := g_ins_grad_pre pkL lev gT hD tV i rk key hT
      (fun c hc => by
        have e : c₁ = c := by simp only [c₁, eDy₀]; exact unifv_eq hc
        rw [← e]; exact hx _ (by simp))
      (fun c s hc hs => by
        have e : c₁ = c := by simp only [c₁, eDy₀]; exact unifv_eq hc
        have e' : c₂ = s := by simp only [c₂, e]; exact unifv_eq hs
        rw [← e']; exact hx _ (by simp))
      (fun s hs => by
        have e : sr = s := unifv_eq hs
        rw [← e]; exact hx _ (by simp))
    -- The union runs at depth `Jn + n + 2`.
    obtain ⟨tC₂, tSR, -, semSR⟩ := facts (Jn + n + 1 + 1) (by omega)
    obtain ⟨K₂, pl₂⟩ := pkL (Jn + n + 1)
    obtain ⟨K, -, Kl, -, -, Fn, Ty, -, -, F, -, sp, -, -, -, -, mono, fT, fN, inF, sub, cg, ops, lift, -⟩ :=
      lev (Jn + n + 1 + 1) 1 0
    refine ⟨Bp + K₀ + K₀ + 6 + K + Kl + 3, fun m hm _ R run l R₂ rl run₂ => ?_⟩
    rw [lower_bound_run (Or.inr ⟨X, rfl⟩)] at rl
    cases rl
    obtain ⟨eR₂, -⟩ := lowerIns m (by omega) R₂ run₂
    subst eR₂
    rw [insert_at_static _ _ _ sV] at run
    obtain ⟨onlyS, ru⟩ : _ ∧ _ := by
      rcases runEq m (by omega) _ run with h | h | h
      · cases h
      · cases h
      · exact h
    obtain ⟨R', rR', gR', lR', -, slR', -⟩ := g_dyn_unionGT pl₂.pk sp mono fT fN inF sub cg ops lift unf (M := 0)
      (inF tC₂) (Or.inr ⟨C₂, rfl, sC₂⟩) (inF tSR) (m := m) (by omega)
    have eR := Except.ok.inj (rR'.symm.trans ru)
    subst eR
    have tR₂ : TDA Nd L N (Jn + n + 1 + 1) (.map R₂) := tda_mono (by omega) tsS
    refine ⟨_, lower_bound_run (Or.inr ⟨R, rfl⟩), gT_eq_true sp (sub lR') (sub (inF tR₂)) (by omega) fun w => ?_⟩
    rw [slR', ← lift tSR, ← lift tR₂, semSR onlyS, ← gden_up pkL (show n + 1 + 1 ≤ Jn + n + 1 + 1 by omega) tsS,
      semS onlyS]

end Elixir.STTDescrProofsTest.Nest
