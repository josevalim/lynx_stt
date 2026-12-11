module

public import Erlang.program
public import RecGroupDeleteLaws

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Laws reading the results of `tuple_delete_at/2` and `tuple_replace_at/3` for any recursive node. The results are
fixed at every call depth from a bound on (`g_delete`, `g_replace`), so a second deep invariant covers them; there
they are hashed maps over the top union level of the deletion, so types of the group of a larger depth
(`tdFA_tda`), with the same values (`group_del_setupX`), where `tuple_fetch/2` and the operations run. -/

section
variable {Nd L : List Term} {N : Nat}

/-- Hashed nested types whose arrows are between types of a depth are types of the group of a larger depth. -/
theorem tdFA_tda {a : Nat} : ∀ {k : Nat} {x : Term}, TD (FA Nd L N a) Nd L N k x → HashD N (· ∈ L) x →
    TDA Nd L N (a + 1 + k) x
  | 0, x, h, hx => by
    rcases h.2 with rfl | mn | ⟨M, rfl, sM⟩
    · exact tda_term _
    · exact tda_mono (Nat.zero_le _) (tda_zero ⟨h.1, Or.inr (Or.inl mn)⟩)
    · exact tda_map (d := a) (sM.mono_el fun e he => tda_mono (Nat.zero_le a) (tda_zero (e0_eld he))) hx
  | k + 1, x, Or.inl h, hx => tda_mono (by omega) (tdFA_tda h hx)
  | k + 1, x, Or.inr h, hx => by
    obtain ⟨M, e, sM⟩ := h
    subst e
    have s2 := descrC_hashD sM hx
    exact tda_map (d := a + 1 + k) ((s2.mono_el fun e he => tdFA_tda he.1 he.2).mono_fun
      fun f => FunA.mono (fun e he => tda_mono (by omega) he) f) hx

/-- The values of a type of a group do not depend on the depth giving the semantics. -/
theorem gden_up (pkL : ∀ d, ∃ K, GPkgL Nd L N d K) {d d' : Nat} (le : d ≤ d') {x : Term} (hx : TDA Nd L N d x)
    (w : GW) : GDen Nd L N d x w ↔ GDen Nd L N d' x w := by
  obtain ⟨K, pl⟩ := pkL d
  obtain ⟨K', pl'⟩ := pkL d'
  exact gdw_transferA pl.gc pl'.gc (fun h => tda_mono le h) hx w

end

/-- The levels of `group_del_setup`, and hashed maps over the top union level are types of the group of any large
enough depth, with the same values. -/
theorem group_del_setupX {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (ins : List Term) :
    ∃ (Nd L : List Term) (N : Nat), node ∈ Nd ∧ (∀ a ∈ ins, HashD N (· ∈ L) a) ∧
      (∀ d, ∃ K, GPkgL Nd L N d K) ∧ ∀ d M U, ∃ (K Kp Kl Kg Kz : Nat) (Fn Ty Tp Tz : Term → Prop)
        (F G : Nat → Term → Prop),
        SPkg Fn Nd Ty nodeExp K ∧ SPkg Fn Nd Tp nodeExp Kp ∧ (∀ {x}, Ty x → Tp x) ∧
        (∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w) ∧ (∀ {x}, MapC Fn Ty x → Tp x) ∧
        (∀ {i a}, F i a → F (i + 1) a) ∧ (∀ i, F i (.atom "term")) ∧ (∀ i, F i (.map [])) ∧
        (∀ {a}, TDA Nd L N d a → F 0 a) ∧ (∀ {i a}, F i a → Ty a) ∧
        (∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl []) ∧
        (∀ {x}, TDA Nd L N d x → ∀ w, GDen Nd L N d x w ↔ TDen Nd Ty x w) ∧
        (∀ {j a}, G j a → G (j + 1) a) ∧ (∀ {a}, Ty a → G 0 a) ∧
        (∀ j, j ≤ U → OptBase (G j) GW (TDen Nd (G U)) Kg) ∧
        (∀ j, j < U → FuseAt (G j) (G (j + 1)) GW (TDen Nd (G U)) Kg) ∧
        (∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd (G U) x w) ∧
        SPkg Fn Nd Tz nodeExp Kz ∧ (∀ {x}, G U x → Tz x) ∧ (∀ {x}, MapC Fn (G U) x → Tz x) ∧
        (∀ {x}, G U x → ∀ w, TDen Nd (G U) x w ↔ TDen Nd Tz x w) ∧
        ∃ Bz, ∀ {x}, Tz x → HashD N (· ∈ L) x → ∀ j, Bz ≤ j → TDA Nd L N j x ∧
          ∀ w, TDen Nd Tz x w ↔ GDen Nd L N j x w := by
  obtain ⟨k, v, S, A, rfl, env, hn, dis⟩ := recursive_node_spec cn rn
  obtain ⟨L, N, G, hx⟩ := grp_covers (k := k) env hn dis ins
  refine ⟨_, L, N, root_mem, hx, gpkgL_of G, fun d M U => ?_⟩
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
    · exact (ob.transferD fun x hx w => gdw_transferA spj.gc spU.gc (gle hj) hx w).mono (by omega)
    · refine (fu.transferD (fun x hx w => gdw_transferA spj'.gc spU.gc (gle hj) (gmono hx) w)
        (fun x hx w => gdw_transferA spj'.gc spU.gc (gle hj) hx w)).restrict id (by omega)
  obtain ⟨Kg, hg⟩ := bound_upto (fun j Kj => (j ≤ U → OptBase (Gl j) GW (TDen (groupNodes k S A v) (Gl U)) Kj) ∧
      (j < U → FuseAt (Gl j) (Gl (j + 1)) GW (TDen (groupNodes k S A v) (Gl U)) Kj))
    (fun le ⟨h₁, h₂⟩ => ⟨fun hj => (h₁ hj).mono le, fun hj => (h₂ hj).restrict id le⟩) each U
  -- The maps over the top level.
  obtain ⟨Kz, spZ⟩ := spkg_FA G.g G.no acov d (dep U + 1)
  have zU : ∀ {x}, Gl U x → TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + (dep U + 1)) x :=
    fun h => Or.inl h
  refine ⟨K, Kp, Kl, Kg, Kz, _, _, _, _, F, Gl, sp, sp',
    fun h => td_monoNA (Nat.le_succ _) h, fun hx w => gdw_transferA sp.gc sp'.gc (fun h => td_monoNA (Nat.le_succ _) h) hx w,
    fun h => Or.inr h, mono, fT, fN, inF, sub, fun i hi => ?_,
    fun hx w => (tda_liftFA G.g G.no sp.gc hx).2 w, gmono, gTy, fun j hj => (hg j hj).1 hj,
    fun j hj => (hg j (by omega)).2 hj, fun hx w => gdw_transferA sp.gc spU.gc (fun h => gle (Nat.zero_le _) (gTy h)) hx w,
    spZ, zU, fun h => Or.inr h, fun hx w => gdw_transferA spU.gc spZ.gc zU hx w,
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
    exact ⟨hA, fun w => (gdw_transferA spZ.gc spB.gc subZ hz w).trans (gdw_transferA gcA spB.gc subA hA w).symm⟩




/-! Fetching from the result of a deletion. -/

/-- Deleting an index from the tuples of a static type of a group and fetching another index gives what fetching the
tuples at the corresponding index gives. -/
theorem g_delete_fetch {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple : Term} (ct : Canonical tuple)
    (ht : «arrows_static?/2» tuple (.tuple #[.integer n, node]) = .ok (.atom "true")) (i o : Nat) :
    ∃ B, ∀ m, B ≤ m → (∃ Z, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) tuple (.integer i) = .ok (.map Z)) →
      ∃ Z a b, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) tuple (.integer i) = .ok (.map Z) ∧
        Elixir.Module.Types.Descr.«tuple_fetch/2» (D m) (.map Z) (.integer o) = .ok a ∧
        Elixir.Module.Types.Descr.«tuple_fetch/2» (D m) tuple
          (.integer ((if o < i then o else o + 1 : Nat) : Int)) = .ok b ∧
        «same_fetch?/2» (D m) a b = .ok (.atom "true") := by
  -- The deletion, fixed at every call depth by a first deep invariant.
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, pkL₀, lev₀⟩ := group_del_setup cn rn [tuple]
  obtain ⟨tT₀, st₀⟩ := arrows_static_tda cn mt₀ n ht ct (hx₀ _ (by simp))
  rcases st₀ with rfl | ⟨X, rfl, sD⟩
  · refine ⟨0, fun m _ ⟨Z, hZ⟩ => ?_⟩
    rw [Elixir.Module.Types.Descr.«tuple_delete_at/2».eq_def] at hZ
    simp at hZ
  obtain ⟨K₀', pl₀⟩ := pkL₀ n
  obtain ⟨M₀, U₀, hM₀⟩ := del_bound pl₀ X
  obtain ⟨K', Kp', Kl', Kg', Kz', Fn', Ty', Tp', Tz', F', G', sp₀, sp₀', up₀, tr₀, mapC₀, mono₀, -, -, inF₀, sub₀,
    ops₀, lift₀, gmono₀, gTy₀, gob₀, gfu₀, tG₀, -, -, -, -⟩ := lev₀ (n + 1) M₀ U₀
  obtain ⟨dres, rd, -⟩ := g_delete pl₀ sp₀ sp₀' up₀ tr₀ mapC₀ mono₀ inF₀ sub₀ ops₀ lift₀ gmono₀ gTy₀ gob₀ gfu₀ tG₀
    tT₀ sD i (fun b hb wb lines r => hM₀ b hb wb _ lines r)
  by_cases hres : ∃ Z₀, dres = .map Z₀
  rotate_left
  · refine ⟨K₀' + K₀' + 3 + Kp' + Kl' + K' + Kg' + 5, fun m hm ⟨Z, hZ⟩ => ?_⟩
    exact absurd ⟨Z, Except.ok.inj ((rd m hm).symm.trans hZ)⟩ hres
  obtain ⟨Z₀, rfl⟩ := hres
  -- A second deep invariant covering the deleted map, and the levels of the deletion.
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_del_setupX cn rn [.map X, .map Z₀]
  have tX := (arrows_static_tda cn mt n ht ct (hx _ (by simp))).1
  obtain ⟨K₁, pl⟩ := pkL n
  obtain ⟨M, U, hM⟩ := del_bound pl X
  obtain ⟨K, Kp, Kl, Kg, Kz, Fn, Ty, Tp, Tz, F, G, sp, sp', up, tr, mapC, mono, -, -, inF, sub, ops, lift,
    gmono, gTy, gob, gfu, tG, spZ, zU, mapZ, trZ, Bz, hBz⟩ := lev (n + 1) M U
  -- The deletion at one call depth gives the deleted map's tuples.
  obtain ⟨res, run, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨onlyX, short, r, rfl, tr', sr⟩⟩ :=
    exU_at (g_delete pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG tX sD i
      (fun b hb wb lines r => hM b hb wb _ lines r))
      (m := K₀' + K₀' + 3 + Kp' + Kl' + K' + Kg' + 5 + (K₁ + K₁ + 3 + Kp + Kl + K + Kg + 5)) (by omega)
  · rw [rd _ (by omega)] at run; cases run
  · rw [rd _ (by omega)] at run; cases run
  have eZ := Except.ok.inj ((rd _ (by omega)).symm.trans run)
  cases eZ
  -- The deleted map is a type of the group of a larger depth `n' + 1`, as is the type.
  have zZ : Tz (.map [(.atom "tuple", r)]) := mapZ ⟨_, rfl, descrC_put descrC_nil tr'⟩
  obtain ⟨tZ, sZ⟩ := hBz zZ (hx _ (by simp)) (Bz + n + 1) (by omega)
  have tXj : TDA Nd L N (Bz + n + 1) (.map X) := tda_mono (by omega) tX
  have sDZ : mapLookup [(.atom "tuple", r)] (.atom "dynamic") = none := by simp [mapLookup]
  have upX : ∀ w, GDen Nd L N (n + 1) (.map X) w ↔ GDen Nd L N (Bz + n + 1) (.map X) w :=
    gden_up pkL (by omega) tX
  -- The tuples of the deleted map.
  have tz : ∀ u, GDen Nd L N (Bz + n + 1) (.map [(.atom "tuple", r)]) (gwTup u) ↔
      ∃ x, GDen Nd L N (Bz + n + 1) (.map X) (gwTup x) ∧ i < x.length ∧ u = x.eraseIdx i := fun u => by
    rw [← sZ, tden_field spZ zU trZ (E := G U) id tr' u, sr,
      split_erase (P := fun v => GDen Nd L N (n + 1) (.map X) (gwTup v))]
    simp only [upX]
  have longX : ∀ x, GDen Nd L N (Bz + n + 1) (.map X) (gwTup x) → i < x.length := fun x hx' =>
    Classical.byContradiction fun h' => short ⟨x, (upX _).mpr hx', by omega⟩
  have onlyX' : TOnlyG Nd L N (Bz + n + 1) X :=
    ⟨fun w hw => onlyX.1 w ((upX w).mpr hw), let ⟨u, hu⟩ := onlyX.2; ⟨u, (upX _).mp hu⟩⟩
  have onlyZ : TOnlyG Nd L N (Bz + n + 1) [(.atom "tuple", r)] := by
    refine ⟨fun w hw => tden_single_tuple spZ ((sZ w).mpr hw), ?_⟩
    obtain ⟨u, hu⟩ := onlyX'.2
    exact ⟨_, (tz _).mpr ⟨u, hu, longX u hu, rfl⟩⟩
  have shortE : ShortG Nd L N (Bz + n + 1) [(.atom "tuple", r)] o ↔
      ShortG Nd L N (Bz + n + 1) X (if o < i then o else o + 1) := by
    constructor
    · rintro ⟨w, hw, lw⟩
      obtain ⟨x, hx', lx, rfl⟩ := (tz w).mp hw
      rw [List.length_eraseIdx, ite_eq_left lx] at lw
      refine ⟨x, hx', ?_⟩
      split <;> omega
    · rintro ⟨x, hx', lx⟩
      have := longX x hx'
      refine ⟨_, (tz _).mpr ⟨x, hx', this, rfl⟩, ?_⟩
      rw [List.length_eraseIdx, ite_eq_left this]
      split at lx <;> omega
  have el : ∀ y, ElG Nd L N (Bz + n + 1) [(.atom "tuple", r)] o y ↔
      ElG Nd L N (Bz + n + 1) X (if o < i then o else o + 1) y := by
    intro y
    refine (split_getElem (P := fun w => GDen Nd L N (Bz + n + 1) (.map [(.atom "tuple", r)]) (gwTup w)) (i := o)
      (y := y)).trans (Iff.trans ?_ (split_getElem (P := fun w => GDen Nd L N (Bz + n + 1) (.map X) (gwTup w))
        (i := if o < i then o else o + 1) (y := y)).symm)
    constructor
    · rintro ⟨w, hw, hy⟩
      obtain ⟨x, hx', -, rfl⟩ := (tz w).mp hw
      refine ⟨x, hx', ?_⟩
      rw [List.getElem?_eraseIdx] at hy
      by_cases hoi : o < i <;> simpa [hoi] using hy
    · rintro ⟨x, hx', hy⟩
      refine ⟨_, (tz _).mpr ⟨x, hx', longX x hx', rfl⟩, ?_⟩
      rw [List.getElem?_eraseIdx]
      by_cases hoi : o < i <;> simpa [hoi] using hy
  -- Both fetches climb the levels of the larger depth.
  obtain ⟨Kf₀, plf⟩ := pkL (Bz + n)
  obtain ⟨M₁, hM₁⟩ := fetch_bound plf X
  obtain ⟨M₂, hM₂⟩ := fetch_bound plf [(.atom "tuple", r)]
  obtain ⟨Kf, Kpf, Klf, -, -, Fnf, Tyf, Tpf, -, Ff, -, spf, spf', upf, trf, mapCf, monof, -, -, inFf, subf, opsf, liftf,
    -⟩ := lev (Bz + n + 1) (M₁ + M₂) 0
  refine ⟨K₀' + K₀' + 3 + Kp' + Kl' + K' + Kg' + 5 + (Kf₀ + Kf₀ + 3 + Kpf + Klf + Kf + 4), fun m hm _ => ?_⟩
  obtain ⟨a, b, ra, rb, same⟩ := g_same_fetch plf spf spf' upf trf mapCf monof inFf subf opsf liftf tZ sDZ tXj sD
    (fun b hb wb lines r => Nat.le_trans (hM₂ b hb wb _ lines r) (Nat.le_add_left _ _))
    (fun b hb wb lines r => Nat.le_trans (hM₁ b hb wb _ lines r) (Nat.le_add_right _ _))
    o (if o < i then o else o + 1) (m := m) (by omega) ⟨fun _ => onlyX', fun _ => onlyZ⟩ (fun _ => shortE)
    (fun _ _ y => el y)
  exact ⟨_, a, b, rd m (by omega), ra, rb, same⟩

end Elixir.STTDescrProofsTest.Nest
