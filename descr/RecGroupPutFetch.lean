module

public import Erlang.program
public import RecGroupPutU
public import RecGroupDeleteFetch

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Laws reading the results of `map_put_key/3` for any recursive node. The put is fixed at every call depth from a
bound on (`g_put_mapU`), so a second deep invariant covers its result; there the result is a hashed map over the
class one up of the levels, so a type of the group of a larger depth (`tdFA_tda`), where `map_fetch_key/2` and
`map_put_key/3` run again. The values of map fields over different classes are compared in a class above both
(`denMF_bridge`). -/

/-- The levels of `group_put_setup`, and above them: hashed maps over the class one up are types of the group of any
large enough depth, and that class and the types of the group of such a depth lie in a class with the same values. -/
theorem group_put_setupX {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (ins : List Term) :
    ∃ (Nd L : List Term) (N : Nat), node ∈ Nd ∧ (∀ a ∈ ins, HashD N (· ∈ L) a) ∧
      (∀ d, ∃ K, GPkgL Nd L N d K) ∧ ∀ d M, ∃ (K Kp Kl Kb : Nat) (Fn Ty Tp : Term → Prop) (F : Nat → Term → Prop),
        SPkg Fn Nd Ty nodeExp K ∧ SPkg Fn Nd Tp nodeExp Kp ∧ (∀ {x}, Ty x → Tp x) ∧
        (∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w) ∧ (∀ {x}, MapC Fn Ty x → Tp x) ∧
        (∀ {i a}, F i a → F (i + 1) a) ∧ (∀ i, F i (.atom "term")) ∧ (∀ i, F i (.map [])) ∧
        (∀ {a}, TDA Nd L N d a → F 0 a) ∧ (∀ {i a}, F i a → Ty a) ∧
        (∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S) ∧
        (∀ {x}, TDA Nd L N d x → ∀ w, GDen Nd L N d x w ↔ TDen Nd Ty x w) ∧
        OptBase Ty GW (gdw Ty Nd nodeExp) Kb ∧
        ∃ Bz, ∀ j, Bz ≤ j → (∀ {x}, Tp x → HashD N (· ∈ L) x → TDA Nd L N j x) ∧
          ∃ (Fj T : Term → Prop) (KT : Nat), SPkg Fj Nd T nodeExp KT ∧ (∀ {x}, Tp x → T x) ∧
            (∀ {x}, TDA Nd L N j x → T x) ∧ (∀ {x}, Tp x → ∀ w, TDen Nd Tp x w ↔ TDen Nd T x w) ∧
            ∀ {x}, TDA Nd L N j x → ∀ w, GDen Nd L N j x w ↔ TDen Nd T x w := by
  obtain ⟨k, v, S, A, rfl, env, hn, dis⟩ := recursive_node_spec cn rn
  obtain ⟨L, N, G, hx⟩ := grp_covers (k := k) env hn dis ins
  refine ⟨_, L, N, root_mem, hx, gpkgL_of G, fun d M => ?_⟩
  obtain ⟨C, K, Kl, F, sp, mono, fT, fN, inF, sub, cg, ops⟩ := env_levelsFAC env hn dis G.g G.no d M
  have acov := acov_env (k := k) env hn dis
  have fo := fnOk_FA G.g G.no acov d
  obtain ⟨Kp, sp'⟩ := spkg_FA G.g G.no acov d (C + 1)
  have e : d + 1 + (C + 1) = d + 1 + C + 1 := by omega
  rw [e] at sp'
  have up : ∀ {x}, TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C) x →
      TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C + 1) x :=
    fun h => td_monoNA (Nat.le_succ _) h
  have ob := fo.base sp.gc (fun h => h) (fun h => td_monoNA (by omega) h) sp.tyT
  refine ⟨K, Kp, Kl, _, _, _, _, F, sp, sp', up, fun hx w => gdw_transferFA sp.gc sp'.gc up hx w,
    fun h => Or.inr h, mono, fT, fN, inF, sub, fun S' i hi => ?_, fun hx w => (tda_liftFA G.g G.no sp.gc hx).2 w, ob,
    d + 1 + (d + 1 + C + 1), fun j hj => ⟨fun {x} hz hh => tda_mono (by omega) (tdFA_tda hz hh), ?_⟩⟩
  · obtain ⟨od, oi, ou⟩ := ops S' i hi
    exact OptAt.mk3 ou oi od
  · -- The class one up and the types of the group of depth `j` lie in a class of nested types whose arrows are those
    -- of that depth.
    obtain ⟨KA, gcA, -⟩ := gclassA G.g G.no (exp := nodeExp) j
    obtain ⟨KB, spB⟩ := spkg_FA G.g G.no acov j (d + 1 + C + 1)
    have subA : ∀ {y}, TDA (groupNodes k S A v) L N j y →
        TD (FA (groupNodes k S A v) L N j) (groupNodes k S A v) L N (j + 1 + (d + 1 + C + 1)) y :=
      fun h => td_monoNA (by omega) (tda_tdFA (Nat.le_succ j) h)
    have subZ : ∀ {y}, TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C + 1) y →
        TD (FA (groupNodes k S A v) L N j) (groupNodes k S A v) L N (j + 1 + (d + 1 + C + 1)) y :=
      fun h => td_monoNA (by omega) (td_monoFA (fun f => FunA.mono (fun e he => tda_mono (by omega) he) f) h)
    exact ⟨_, _, KB, spB, subZ, subA, fun hz w => gdw_transferFA sp'.gc spB.gc subZ hz w,
      fun hA w => gdw_transferFA gcA spB.gc subA hA w⟩

/-- The kind of a value does not depend on the class giving the semantics. -/
theorem gptW_kind {E E' : Term → Prop} {Nd : List Term} {exp : Term → Term} (w : GW) :
    (gptW E Nd exp w).1.1 = (gptW E' Nd exp w).1.1 := by
  obtain ⟨v, hv⟩ := w
  cases v <;> rfl

/-- Map types of the same values hold only maps, and some, in either class. -/
theorem monly_transfer {Nd : List Term} {T₁ T₂ : Term → Prop} {X : List (Term × Term)}
    (h : ∀ w, TDen Nd T₁ (.map X) w ↔ TDen Nd T₂ (.map X) w) (o : MOnlyT Nd T₁ X) : MOnlyT Nd T₂ X :=
  ⟨fun w hw => by rw [gptW_kind (E' := T₁)]; exact o.1 w ((h w).mpr hw),
    let ⟨w, hw⟩ := o.2; ⟨w, (h w).mp hw⟩⟩

/-- Map fields over two classes, each with the values of a semantic class above both, hold the same maps of
values. -/
theorem denMF_bridge {Fn T : Term → Prop} {Nd : List Term} {KT : Nat} (gc : GClass Fn Nd T nodeExp KT)
    {A : Term → Prop} {KA : Nat} (opsA : ElemOk A KA) (dopsA : ElemDiff A KA) (hKA : KT + 3 ≤ KA)
    (subA : ∀ {x}, A x → T x) {denA : Term → GW → Prop} (trA : ∀ {x}, A x → ∀ w, denA x w ↔ TDen Nd T x w)
    {x : Term} (fx : MField A x) (w : MW GW) : denMF A denA x w = denMF T (TDen Nd T) x w := by
  rw [← denMF_subC gc subA hKA opsA dopsA fx w]
  simp only [denMF]
  congr 1
  funext t
  exact valM_congrOn opsA.none (fun e he y => trA he y) w t

/-- The maps of values a map type of the group holds, through its map field over the types of one depth less. -/
def MapsG (Nd L : List Term) (N j : Nat) (X : List (Term × Term)) (w : MW GW) : Prop :=
  ∃ b, mapLookup X (.atom "map") = some b ∧ denMF (TDA Nd L N j) (GDen Nd L N (j + 1)) b w = Bool.true

/-- What a put gives under a second deep invariant covering its result: the packages and levels of the group, the
map type `X`, the put `Y` and the value as types of the group of depth `J + 1`, and the maps of `Y`. -/
structure PutOut (Nd L : List Term) (N : Nat) (X Y : List (Term × Term)) (value : Term) (a : String) (J : Nat) :
    Prop where
  pkL : ∀ d, ∃ K, GPkgL Nd L N d K
  lev : ∀ d M, ∃ (K Kp Kl Kb : Nat) (Fn Ty Tp : Term → Prop) (F : Nat → Term → Prop),
    SPkg Fn Nd Ty nodeExp K ∧ SPkg Fn Nd Tp nodeExp Kp ∧ (∀ {x}, Ty x → Tp x) ∧
    (∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w) ∧ (∀ {x}, MapC Fn Ty x → Tp x) ∧
    (∀ {i a}, F i a → F (i + 1) a) ∧ (∀ i, F i (.atom "term")) ∧ (∀ i, F i (.map [])) ∧
    (∀ {a}, TDA Nd L N d a → F 0 a) ∧ (∀ {i a}, F i a → Ty a) ∧
    (∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S) ∧
    (∀ {x}, TDA Nd L N d x → ∀ w, GDen Nd L N d x w ↔ TDen Nd Ty x w) ∧
    OptBase Ty GW (gdw Ty Nd nodeExp) Kb
  tX : TDA Nd L N (J + 1) (.map X)
  sDX : mapLookup X (.atom "dynamic") = none
  tY : TDA Nd L N (J + 1) (.map Y)
  sDY : mapLookup Y (.atom "dynamic") = none
  tV : TDA Nd L N J value
  sV : value = .atom "term" ∨ ∃ Z, value = .map Z ∧ mapLookup Z (.atom "dynamic") = none
  onlyX : MOnlyT Nd (TDA Nd L N (J + 1)) X
  kY : ∀ w, GDen Nd L N (J + 1) (.map Y) w → (gptW (TDA Nd L N (J + 1)) Nd nodeExp w).1.1 = "map"
  sem : ∀ w, MapsG Nd L N J Y w ↔ (∃ x, w (.atom a) = some x ∧ GDen Nd L N (J + 1) value x) ∧
    ∃ o, MapsG Nd L N J X (setK a o w)

theorem mfield_up {E E' : Term → Prop} (h : ∀ {x}, E x → E' x) {b : Term} (fb : MField E b) : MField E' b :=
  OField.mono (ok := MLit E) (fun _ h' => MLit.mono (E := E) (E' := E') (fun _ hx => h hx) h') fb

/-- Putting an atom key of a static map type of a group to a static type: from a bound on, either no call depth gives
a put, or every call depth gives the same map type, which a second deep invariant covers. -/
theorem g_put_setup {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map value : Term} (ct : Canonical map) (cv : Canonical value)
    (h : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (a : String) :
    ∃ B₀, (∀ m, B₀ ≤ m → Elixir.Module.Types.Descr.«map_put_key/3» (D m) map (.atom a) value =
        .ok (.atom "badmap")) ∨
      ∃ (Nd L : List Term) (N J : Nat) (X Y : List (Term × Term)), map = .map X ∧
        (∀ m, B₀ ≤ m → Elixir.Module.Types.Descr.«map_put_key/3» (D m) map (.atom a) value =
          .ok (.tuple #[.atom "ok", .map Y])) ∧ PutOut Nd L N X Y value a J := by
  -- The put, fixed at every call depth by a first deep invariant.
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, pkL₀, lev₀⟩ := group_put_setup cn rn [map, value]
  obtain ⟨tT₀, st₀⟩ := arrows_static_tda cn mt₀ (n + 1) h ct (hx₀ _ (by simp))
  obtain ⟨tV₀, sV⟩ := arrows_static_tda cn mt₀ n hv cv (hx₀ _ (by simp))
  rcases st₀ with rfl | ⟨X, rfl, sD⟩
  · exact ⟨0, Or.inl fun m _ => by simp [Elixir.Module.Types.Descr.«map_put_key/3»]⟩
  obtain ⟨K₀', pl₀⟩ := pkL₀ (n + 1)
  obtain ⟨M₀, hM₀⟩ := put_bound X
  obtain ⟨K', Kp', Kl', Kb', Fn', Ty', Tp', F', sp₀, sp₀', up₀, tr₀, mapC₀, mono₀, -, -, inF₀, sub₀, ops₀, lift₀,
    obT₀⟩ := lev₀ (n + 1 + 1) M₀
  have tyV₀ : Ty' value := sub₀ (inF₀ (tda_mono (Nat.le_succ _) tV₀))
  obtain ⟨res₀, rr, ⟨rfl, -⟩ | ⟨Y', b₀, rfl, -, -, -, pY₀⟩⟩ :=
    g_put_mapU pl₀ sp₀ sp₀' up₀ tr₀ mapC₀ mono₀ inF₀ sub₀ ops₀ lift₀ obT₀ tT₀ sD a tyV₀ sV hM₀
  · exact ⟨_, Or.inl rr⟩
  obtain ⟨Y₀, rfl⟩ : ∃ Y₀, Y' = .map Y₀ := by
    obtain ⟨r, -, e, -⟩ := pY₀
    rcases e with rfl | ⟨rfl, -⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  -- A second deep invariant covering the put, and the levels of the put.
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_put_setupX cn rn [.map X, value, .map Y₀]
  have tX := (arrows_static_tda cn mt (n + 1) h ct (hx _ (by simp))).1
  have tV := (arrows_static_tda cn mt n hv cv (hx _ (by simp))).1
  obtain ⟨K₁, pl⟩ := pkL (n + 1)
  obtain ⟨M, hM⟩ := put_bound X
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, -, -, inF, sub, ops, lift, obT, Bz, top⟩ :=
    lev (n + 1 + 1) M
  have tyV : Ty value := sub (inF (tda_mono (Nat.le_succ _) tV))
  obtain ⟨res, run, ⟨rfl, -⟩ | ⟨Y, b, rfl, onlyX, hb, fb, pY⟩⟩ := g_put_map pl sp sp' up tr mapC mono inF sub ops lift obT
    tX sD a tyV sV hM (m := K₀' + K₀' + 3 + Kp' + Kl' + K' + Kb' + 8 + (K₁ + K₁ + 3 + Kp + Kl + K + Kb + 8)) (by omega)
  · rw [rr _ (by omega)] at run; cases run
  have eY := Except.ok.inj ((rr _ (by omega)).symm.trans run)
  cases eY
  -- The put is a type of the group of depth `J + 1`, and the classes meet in a class above them at depth `J`.
  have tpY : Tp (.map Y₀) := putField_tp sp up mapC pY
  have tY : TDA Nd L N (Bz + n + 1 + 1) (.map Y₀) := (top _ (by omega)).1 tpY (hx _ (by simp))
  obtain ⟨-, Fj, T, KT, spT, subTp, subA, trTp, trA⟩ := top (Bz + n + 1) (by omega)
  obtain ⟨KJ, plJ⟩ := pkL (Bz + n + 1)
  obtain ⟨KJ', plJ'⟩ := pkL (Bz + n + 1 + 1)
  have bTy : ∀ {x}, MField Ty x → ∀ w, denMF Ty (TDen Nd Ty) x w = denMF T (TDen Nd T) x w := fun fx w =>
    denMF_bridge spT.gc (sp.gc.ops.mono (show K ≤ K + KT + 3 by omega))
      ((⟨sp.gc.diff⟩ : ElemDiff Ty K).mono (show K ≤ K + KT + 3 by omega)) (by omega) (fun h => subTp (up h))
      (fun h w => (tr h w).trans (trTp (up h) w)) fx w
  have bA : ∀ {x}, MField (TDA Nd L N (Bz + n + 1)) x → ∀ w,
      denMF (TDA Nd L N (Bz + n + 1)) (GDen Nd L N (Bz + n + 1 + 1)) x w = denMF T (TDen Nd T) x w := fun fx w =>
    denMF_bridge spT.gc (plJ.gc.ops.mono (show KJ ≤ KJ + KT + 3 by omega))
      ((⟨plJ.gc.diff⟩ : ElemDiff (TDA Nd L N (Bz + n + 1)) KJ).mono (show KJ ≤ KJ + KT + 3 by omega)) (by omega)
      subA (fun he w => (gden_up pkL (Nat.le_succ _) he w).symm.trans (trA he w)) fx w
  have fbJ : MField (TDA Nd L N (Bz + n + 1)) b := mfield_up (fun hx => tda_mono (by omega) hx) fb
  have fbT : MField Ty b := mfield_up (fun hx => sub (inF (tda_mono (Nat.le_succ _) hx))) fb
  have vals : ∀ x, TDen Nd Ty value x ↔ GDen Nd L N (Bz + n + 1 + 1) value x := fun x =>
    (lift (tda_mono (Nat.le_succ _) tV) x).symm.trans (gden_up pkL (by omega) (tda_mono (Nat.le_succ _) tV) x)
  have mX : ∀ w, MapsG Nd L N (Bz + n + 1) X w ↔ denMF Ty (TDen Nd Ty) b w = Bool.true := fun w => by
    rw [bTy fbT, ← bA fbJ]
    exact ⟨fun ⟨b', hb', h⟩ => by rw [hb] at hb'; cases hb'; exact h, fun h => ⟨b, hb, h⟩⟩
  have sY : ∀ {r}, MField Ty r → (∀ w, denMF Ty (TDen Nd Ty) r w = Bool.true ↔
      PutAt (TDen Nd Ty) value a w ∧ ∃ o, denMF Ty (TDen Nd Ty) b (setK a o w) = Bool.true) → ∀ w,
      denMF Ty (TDen Nd Ty) r w = Bool.true ↔ (∃ x, w (.atom a) = some x ∧ GDen Nd L N (Bz + n + 1 + 1) value x) ∧
        ∃ o, MapsG Nd L N (Bz + n + 1) X (setK a o w) := fun {r} fr sr w => by
    rw [sr]
    simp only [PutAt, vals, mX]
  obtain ⟨r, fr, hY, sr⟩ := pY
  refine ⟨_, Or.inr ⟨Nd, L, N, Bz + n + 1, X, Y₀, rfl, rr, ⟨pkL, fun d M => by
      obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, -⟩ := lev d M
      exact ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩, tda_mono (by omega) tX, sD, tY, ?_, tda_mono (by omega) tV, sV,
    monly_transfer (fun w => (tr (sub (inF tX)) w).symm.trans ((lift tX w).symm.trans
      (gden_up pkL (by omega) tX w))) onlyX, ?_, ?_⟩⟩⟩
  · rcases hY with hY | ⟨hY, -⟩ <;> cases hY <;> simp [mapLookup]
  · intro w hw
    rcases hY with hY | ⟨hY, -⟩ <;> cases hY
    · exact ((single_gdw plJ'.gc w).mp hw).1
    · rw [GDen, gdw_map_iff plJ'.gc] at hw
      simp [mapLookup, dn_none] at hw
  · intro w
    rcases hY with hY | ⟨hY, emp⟩ <;> cases hY
    · have frJ : MField (TDA Nd L N (Bz + n + 1)) r :=
        fieldC_map ((tda_succ_fields plJ.pk.gc.shape tY).fields "map" r (by simp [mapLookup]))
      rw [← sY fr sr w, bTy fr, ← bA frJ]
      exact ⟨fun ⟨b', hb', h⟩ => by simp [mapLookup] at hb'; subst hb'; exact h, fun h => ⟨r, by simp [mapLookup], h⟩⟩
    · rw [← sY fr sr w, emp w]
      simp [MapsG, mapLookup]

/-! The maps of map types of the group through the levels of a depth. -/

section
variable {Nd L : List Term} {N J K₀ : Nat} (pl : GPkgL Nd L N J K₀)
  {Fn Ty Tp : Term → Prop} {K Kp : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (subB : ∀ {a}, TDA Nd L N (J + 1) a → Ty a)
  (lift : ∀ {x}, TDA Nd L N (J + 1) x → ∀ w, GDen Nd L N (J + 1) x w ↔ TDen Nd Ty x w)
include pl sp sp' up tr subB lift

omit sp sp' up tr subB in
theorem mapsG_den {b : Term} (w : MW GW) :
    denMF (TDA Nd L N J) (GDen Nd L N (J + 1)) b w = denMF (TDA Nd L N J) (TDen Nd Ty) b w := by
  simp only [denMF]
  congr 1
  funext t
  exact valM_congrOn pl.gc.ops.none (fun e he y => lift (tda_mono (Nat.le_succ J) he) y) w t

omit sp sp' up tr subB in
theorem mapsG_iff {Y : List (Term × Term)} {b : Term} (hb : mapLookup Y (.atom "map") = some b) (w : MW GW) :
    MapsG Nd L N J Y w ↔ denMF (TDA Nd L N J) (TDen Nd Ty) b w = Bool.true := by
  rw [← mapsG_den pl lift]
  exact ⟨fun ⟨b', hb', h⟩ => by rw [hb] at hb'; cases hb'; exact h, fun h => ⟨b, hb, h⟩⟩

/-- A map type of the group holding maps only, and some, holds them in the class one up. -/
theorem monly_of_maps {Y : List (Term × Term)} (tY : TDA Nd L N (J + 1) (.map Y))
    (kY : ∀ w, GDen Nd L N (J + 1) (.map Y) w → (gptW (TDA Nd L N (J + 1)) Nd nodeExp w).1.1 = "map")
    (ne : ∃ w, MapsG Nd L N J Y w) : MOnlyT Nd Tp Y := by
  refine ⟨fun gw hw => ?_, ?_⟩
  · rw [gptW_kind (E' := TDA Nd L N (J + 1))]
    exact kY gw ((lift tY gw).mpr ((tr (subB tY) gw).mpr hw))
  · obtain ⟨w, b, hb, hw⟩ := ne
    have fb : MField (TDA Nd L N J) b := fieldC_map ((tda_succ_fields pl.pk.gc.shape tY).fields "map" b hb)
    rw [mapsG_den pl lift] at hw
    obtain ⟨fs, hfs⟩ := fin_up sp' up tr (E := TDA Nd L N J) (fun h => subB (tda_mono (Nat.le_succ J) h))
      pl.gc.ops.none (show Kp + 3 ≤ K₀ + Kp + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N J) K₀).mono (by omega)) w [b] (by simpa using fb)
    refine ⟨gwMp fs, ?_⟩
    have hn : (gptW Tp Nd nodeExp (gwMp fs)).1.1 = "map" := by rw [gptW_mp]
    rw [TDen, gdw_map_iff sp'.gc, hn, hb, hfs b (by simp)]
    exact hw

/-- A map type of the group holding maps only, and some, holds a map of values through its map field. -/
theorem maps_of_monly {X : List (Term × Term)} (tX : TDA Nd L N (J + 1) (.map X))
    (o : MOnlyT Nd (TDA Nd L N (J + 1)) X) : ∃ w, MapsG Nd L N J X w := by
  obtain ⟨gw, hgw⟩ := o.2
  have hw : TDen Nd Tp (.map X) gw := (tr (subB tX) gw).mp ((lift tX gw).mp hgw)
  have hn : (gptW Tp Nd nodeExp gw).1.1 = "map" := by
    rw [gptW_kind (E' := TDA Nd L N (J + 1))]; exact o.1 gw hgw
  obtain ⟨w', hw'⟩ := pt_up sp' up tr (E := TDA Nd L N J) (fun h => subB (tda_mono (Nat.le_succ J) h))
    pl.gc.ops.none (show Kp + 3 ≤ K₀ + Kp + 3 by omega) (pl.gc.ops.mono (by omega))
    ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N J) K₀).mono (by omega)) hn
  rw [TDen, gdw_map_iff sp'.gc, hn] at hw
  cases hb : mapLookup X (.atom "map") with
  | none => rw [hb, dn_none] at hw; cases hw
  | some b =>
    have fb : MField (TDA Nd L N J) b := fieldC_map ((tda_succ_fields pl.pk.gc.shape tX).fields "map" b hb)
    rw [hb, hw' b fb] at hw
    exact ⟨w', (mapsG_iff pl lift hb w').mpr hw⟩

end

theorem setK_back {V : Type} (a : String) (o : Option V) (w : MW V) : setK a (w (.atom a)) (setK a o w) = w := by
  funext k; by_cases h : k = .atom a <;> simp [setK, h]

namespace PutOut
variable {Nd L : List Term} {N : Nat} {X Y : List (Term × Term)} {value : Term} {a : String} {J : Nat}
  (po : PutOut Nd L N X Y value a J)
include po

/-- The put holds the maps of the type with the key set to a value of the value type. -/
theorem inY {w₀ : MW GW} (hw₀ : MapsG Nd L N J X w₀) {y : GW} (hy : GDen Nd L N (J + 1) value y) :
    MapsG Nd L N J Y (setK a (some y) w₀) :=
  (po.sem _).mpr ⟨⟨y, by simp [setK], hy⟩, w₀ (.atom a), by rw [setK_back]; exact hw₀⟩

/-- The value has values, when `empty?/1` says so. -/
theorem value_ne {m : Nat} {Kf : Nat} (pk : GPkg Nd L N (J + 1) Kf) (hm : Kf ≤ m)
    (hne : Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false")) :
    ∃ y, GDen Nd L N (J + 1) value y := by
  rw [g_empty1 pk (tda_mono (Nat.le_succ _) po.tV) hm] at hne
  have ne := bp_false.mp (boolAtom_inj (q := Bool.false) (Except.ok.inj hne))
  exact Classical.not_forall_not.mp ne

end PutOut

/-- Putting an atom key of a static map type of a group to a non-empty static type and fetching the key gives the
type. -/
theorem g_put_fetch {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map value : Term} (ct : Canonical map) (cv : Canonical value)
    (h : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (a : String) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") →
      ∃ res, Elixir.Module.Types.Descr.«map_put_key/3» (D m) map (.atom a) value = .ok res ∧
        (res = .atom "badmap" ∨ ∃ Y e, res = .tuple #[.atom "ok", Y] ∧
          Elixir.Module.Types.Descr.«map_fetch_key/2» (D m) Y (.atom a) = .ok (.tuple #[.atom "false", e]) ∧
          Elixir.Module.Types.Descr.«equal?/2» (D m) e value = .ok (.atom "true")) := by
  obtain ⟨B₀, none | ⟨Nd, L, N, J, X, Y, rfl, rr, po⟩⟩ := g_put_setup cn rn n ct cv h hv a
  · exact ⟨B₀, fun m hm _ => ⟨_, none m hm, Or.inl rfl⟩⟩
  obtain ⟨Kf₀, plf⟩ := po.pkL J
  obtain ⟨M, hM⟩ := fetch_key_bound Y
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, -, -, inF, sub, ops, lift, -⟩ := po.lev (J + 1) M
  have subB : ∀ {x}, TDA Nd L N (J + 1) x → Ty x := fun h => sub (inF h)
  have tV : TDA Nd L N (J + 1) value := tda_mono (Nat.le_succ _) po.tV
  refine ⟨B₀ + Kf₀ + Kf₀ + 3 + Kp + Kl + K + 7, fun m hm hne => ?_⟩
  obtain ⟨y₀, hy₀⟩ := po.value_ne plf.pk (m := m) (by have := plf.pk.gc.hK; omega) hne
  obtain ⟨w₀, hw₀⟩ := maps_of_monly plf sp sp' up tr subB lift po.tX po.onlyX
  have onlyY := monly_of_maps plf sp sp' up tr subB lift po.tY po.kY ⟨_, po.inY hw₀ hy₀⟩
  obtain ⟨res, run, ⟨rfl, nonly⟩ | ⟨rfl, -, b, hb, w, hw, wa⟩ | ⟨e, b, rfl, he, -, hb, s₁, s₂⟩⟩ :=
    g_fetch_key plf sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift po.tY po.sDY a hM
      (m := m) (by omega)
  · exact absurd onlyY nonly
  · obtain ⟨⟨x, wx, -⟩, -⟩ := (po.sem w).mp ((mapsG_iff plf lift hb w).mpr hw)
    rw [wa] at wx; cases wx
  refine ⟨_, rr m (by omega), Or.inr ⟨.map Y, e, rfl, run, gT_eq_true sp (sub he) (subB tV) (by omega) fun y => ?_⟩⟩
  constructor
  · intro hy
    obtain ⟨w, hw, wa⟩ := s₂ y hy
    obtain ⟨⟨x, wx, hx⟩, -⟩ := (po.sem w).mp ((mapsG_iff plf lift hb w).mpr hw)
    rw [wa] at wx; cases wx
    exact (lift tV y).mp hx
  · intro hy
    obtain ⟨x, wx, hx⟩ := s₁ _ ((mapsG_iff plf lift hb _).mp (po.inY hw₀ ((lift tV y).mpr hy)))
    simp [setK] at wx; subst wx; exact hx

/-- Putting an atom key of a static map type of a group to a non-empty static type and fetching another atom key gives
what fetching the type there gives. -/
theorem g_put_other {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map value : Term} (ct : Canonical map) (cv : Canonical value)
    (h : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (a c : String) (ac : a ≠ c) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") →
      ∃ res, Elixir.Module.Types.Descr.«map_put_key/3» (D m) map (.atom a) value = .ok res ∧
        (res = .atom "badmap" ∨ ∃ Y rX rY, res = .tuple #[.atom "ok", Y] ∧
          Elixir.Module.Types.Descr.«map_fetch_key/2» (D m) map (.atom c) = .ok rX ∧
          Elixir.Module.Types.Descr.«map_fetch_key/2» (D m) Y (.atom c) = .ok rY ∧
          ((rX = .atom "badkey" ∧ rY = .atom "badkey") ∨ ∃ eX eY, rX = .tuple #[.atom "false", eX] ∧
            rY = .tuple #[.atom "false", eY] ∧ Elixir.Module.Types.Descr.«equal?/2» (D m) eY eX = .ok (.atom "true"))) := by
  obtain ⟨B₀, none | ⟨Nd, L, N, J, X, Y, rfl, rr, po⟩⟩ := g_put_setup cn rn n ct cv h hv a
  · exact ⟨B₀, fun m hm _ => ⟨_, none m hm, Or.inl rfl⟩⟩
  obtain ⟨Kf₀, plf⟩ := po.pkL J
  obtain ⟨M₁, hM₁⟩ := fetch_key_bound X
  obtain ⟨M₂, hM₂⟩ := fetch_key_bound Y
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, -, -, inF, sub, ops, lift, -⟩ :=
    po.lev (J + 1) (M₁ + M₂)
  have subB : ∀ {x}, TDA Nd L N (J + 1) x → Ty x := fun h => sub (inF h)
  refine ⟨B₀ + Kf₀ + Kf₀ + 3 + Kp + Kl + K + 7, fun m hm hne => ?_⟩
  obtain ⟨y₀, hy₀⟩ := po.value_ne plf.pk (m := m) (by have := plf.pk.gc.hK; omega) hne
  obtain ⟨w₀, hw₀⟩ := maps_of_monly plf sp sp' up tr subB lift po.tX po.onlyX
  have onlyY := monly_of_maps plf sp sp' up tr subB lift po.tY po.kY ⟨_, po.inY hw₀ hy₀⟩
  have onlyX := monly_of_maps plf sp sp' up tr subB lift po.tX po.onlyX.1 ⟨_, hw₀⟩
  have ka : (MKey.atom c) ≠ .atom a := fun h => ac (MKey.atom.inj h).symm
  have toX : ∀ w, MapsG Nd L N J Y w → ∃ w', MapsG Nd L N J X w' ∧ w' (.atom c) = w (.atom c) := by
    intro w hw
    obtain ⟨-, o, ho⟩ := (po.sem w).mp hw
    exact ⟨_, ho, by simp [setK, ka]⟩
  have toY : ∀ w', MapsG Nd L N J X w' → ∃ w, MapsG Nd L N J Y w ∧ w (.atom c) = w' (.atom c) :=
    fun w' hw' => ⟨_, po.inY hw' hy₀, by simp [setK, ka]⟩
  have fX := g_fetch_key plf sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift po.tX po.sDX c
    (fun b hb => Nat.le_trans (hM₁ b hb) (Nat.le_add_right _ _)) (m := m) (by omega)
  have fY := g_fetch_key plf sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift po.tY po.sDY c
    (fun b hb => Nat.le_trans (hM₂ b hb) (Nat.le_add_left _ _)) (m := m) (by omega)
  obtain ⟨rX, runX, ⟨rfl, nX⟩ | ⟨rfl, -, bX, hbX, u, hu, ua⟩ | ⟨eX, bX, rfl, heX, -, hbX, sX₁, sX₂⟩⟩ := fX
  · exact absurd onlyX nX
  · obtain ⟨rY, runY, ⟨rfl, nY⟩ | ⟨rfl, -⟩ | ⟨eY, bY, rfl, -, -, hbY, sY₁, -⟩⟩ := fY
    · exact absurd onlyY nY
    · exact ⟨_, rr m (by omega), Or.inr ⟨.map Y, _, _, rfl, runX, runY, Or.inl ⟨rfl, rfl⟩⟩⟩
    · obtain ⟨w, hw, wc⟩ := toY u ((mapsG_iff plf lift hbX u).mpr hu)
      obtain ⟨x, wx, -⟩ := sY₁ w ((mapsG_iff plf lift hbY w).mp hw)
      rw [wc, ua] at wx; cases wx
  · obtain ⟨rY, runY, ⟨rfl, nY⟩ | ⟨rfl, -, bY, hbY, u, hu, ua⟩ | ⟨eY, bY, rfl, heY, -, hbY, sY₁, sY₂⟩⟩ := fY
    · exact absurd onlyY nY
    · obtain ⟨w, hw, wc⟩ := toX u ((mapsG_iff plf lift hbY u).mpr hu)
      obtain ⟨x, wx, -⟩ := sX₁ w ((mapsG_iff plf lift hbX w).mp hw)
      rw [wc, ua] at wx; cases wx
    refine ⟨_, rr m (by omega), Or.inr ⟨.map Y, _, _, rfl, runX, runY, Or.inr ⟨eX, eY, rfl, rfl,
      gT_eq_true sp (sub heY) (sub heX) (by omega) fun y => ?_⟩⟩⟩
    constructor
    · intro hy
      obtain ⟨w, hw, wc⟩ := sY₂ y hy
      obtain ⟨w', hw', wc'⟩ := toX w ((mapsG_iff plf lift hbY w).mpr hw)
      obtain ⟨x, wx, hx⟩ := sX₁ w' ((mapsG_iff plf lift hbX w').mp hw')
      rw [wc', wc] at wx; cases wx; exact hx
    · intro hy
      obtain ⟨w, hw, wc⟩ := sX₂ y hy
      obtain ⟨w', hw', wc'⟩ := toY w ((mapsG_iff plf lift hbX w).mpr hw)
      obtain ⟨x, wx, hx⟩ := sY₁ w' ((mapsG_iff plf lift hbY w').mp hw')
      rw [wc', wc] at wx; cases wx; exact hx

/-- Putting an atom key of a static map type of a group to a non-empty static type twice gives the type of the first
put. -/
theorem g_put_idempotent {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map value : Term} (ct : Canonical map) (cv : Canonical value)
    (h : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (a : String) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") →
      ∃ res, Elixir.Module.Types.Descr.«map_put_key/3» (D m) map (.atom a) value = .ok res ∧
        (res = .atom "badmap" ∨ ∃ Y Y₂, res = .tuple #[.atom "ok", Y] ∧
          Elixir.Module.Types.Descr.«map_put_key/3» (D m) Y (.atom a) value = .ok (.tuple #[.atom "ok", Y₂]) ∧
          Elixir.Module.Types.Descr.«equal?/2» (D m) Y₂ Y = .ok (.atom "true")) := by
  obtain ⟨B₀, none | ⟨Nd, L, N, J, X, Y, rfl, rr, po⟩⟩ := g_put_setup cn rn n ct cv h hv a
  · exact ⟨B₀, fun m hm _ => ⟨_, none m hm, Or.inl rfl⟩⟩
  obtain ⟨K₀, pl⟩ := po.pkL J
  obtain ⟨M, hM⟩ := put_bound Y
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, -, -, inF, sub, ops, lift, obT⟩ :=
    po.lev (J + 1) M
  have subB : ∀ {x}, TDA Nd L N (J + 1) x → Ty x := fun h => sub (inF h)
  have tV : TDA Nd L N (J + 1) value := tda_mono (Nat.le_succ _) po.tV
  refine ⟨B₀ + K₀ + K₀ + 3 + Kp + Kl + K + Kb + 8, fun m hm hne => ?_⟩
  obtain ⟨y₀, hy₀⟩ := po.value_ne pl.pk (m := m) (by have := pl.pk.gc.hK; omega) hne
  obtain ⟨w₀, hw₀⟩ := maps_of_monly pl sp sp' up tr subB lift po.tX po.onlyX
  have onlyY := monly_of_maps pl sp sp' up tr subB lift po.tY po.kY ⟨_, po.inY hw₀ hy₀⟩
  obtain ⟨res, run, ⟨rfl, nonly⟩ | ⟨Y₂, b, rfl, -, hb, fb, pY⟩⟩ := g_put_map pl sp sp' up tr mapC mono inF sub ops lift
    obT po.tY po.sDY a (subB tV) po.sV hM (m := m) (by omega)
  · exact absurd onlyY nonly
  have fbT : MField Ty b := mfield_up (fun h => subB (tda_mono (Nat.le_succ J) h)) fb
  have mY : ∀ w, MapsG Nd L N J Y w ↔ denMF Ty (TDen Nd Ty) b w = Bool.true := fun w => by
    rw [mapsG_iff pl lift hb w, denMF_subC sp.gc (fun h => subB (tda_mono (Nat.le_succ J) h))
      (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N J) K₀).mono (by omega)) fb w]
  have vals : ∀ w, PutAt (TDen Nd Ty) value a w ↔ ∃ x, w (.atom a) = some x ∧ GDen Nd L N (J + 1) value x :=
    fun w => by simp only [PutAt, lift tV]
  refine ⟨_, rr m (by omega), Or.inr ⟨.map Y, Y₂, rfl, run, gT_eq_true sp' (putField_tp sp up mapC pY)
    (up (subB po.tY)) (by omega) fun gw => ?_⟩⟩
  constructor
  · intro hw
    obtain ⟨w', hw', hp, o, ho⟩ := putField_den sp sp' up tr pY gw hw
    have hn : (gptW Tp Nd nodeExp gw).1.1 = "map" := by
      obtain ⟨r, -, e, -⟩ := pY
      rcases e with rfl | ⟨rfl, -⟩
      · exact ((single_gdw sp'.gc gw).mp hw).1
      · rw [TDen, gdw_map_iff sp'.gc] at hw
        simp [mapLookup, dn_none] at hw
    obtain ⟨-, o', ho'⟩ := (po.sem _).mp ((mY _).mpr ho)
    have inY : MapsG Nd L N J Y w' := (po.sem w').mpr ⟨(vals w').mp hp, o', by
      have e : setK a o' (setK a o w') = setK a o' w' := by
        funext k; by_cases hk : k = .atom a <;> simp [setK, hk]
      rw [← e]; exact ho'⟩
    rw [TDen, gdw_map_iff sp'.gc, hn, hb, hw' b fbT]
    exact (mY w').mp inY
  · intro hw
    have hn : (gptW Tp Nd nodeExp gw).1.1 = "map" := by
      rw [gptW_kind (E' := TDA Nd L N (J + 1))]
      exact po.kY gw ((lift po.tY gw).mpr ((tr (subB po.tY) gw).mpr hw))
    obtain ⟨w', hw'⟩ := pt_up sp' up tr (E := Ty) id sp.gc.ops.none (show Kp + 3 ≤ K + Kp + 3 by omega)
      (sp.gc.ops.mono (by omega)) ((⟨sp.gc.diff⟩ : ElemDiff Ty K).mono (by omega)) hn
    rw [TDen, gdw_map_iff sp'.gc, hn, hb, hw' b fbT] at hw
    obtain ⟨hp, -⟩ := (po.sem w').mp ((mY w').mpr hw)
    exact putField_mem sp' pY hn hw' ((vals w').mpr hp) ⟨w' (.atom a), by
      have e : setK a (w' (.atom a)) w' = w' := by
        funext k; by_cases hk : k = .atom a <;> simp [setK, hk]
      rw [e]; exact hw⟩

/-! Deleting an atom key, over an `OptBase`. -/

section
variable {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

theorem delField_semO (ob : OptBase E V den K) (o : Option V) :
    FieldSem den (.tuple #[.map [], .atom "true"]) o ↔ o = none := by
  rw [show (Term.atom "true") = boolAtom Bool.true from rfl, fieldSem_mk]
  constructor
  · rintro (⟨h, -⟩ | ⟨x, rfl, hx⟩)
    · exact h
    · exact absurd (by rw [show (Term.atom "false") = boolAtom Bool.false from rfl, fieldSem_mk]; exact Or.inr ⟨x, rfl, hx⟩)
        ((none_fieldO (den := den) ob).2 (some x))
  · intro h; exact Or.inl ⟨h, rfl⟩

/-- Deletions remove the key: closed literals already lack it, others store an absent field. -/
theorem leafPut_delO (ob : OptBase E V den K) (a : String) :
    LeafPut E den a (.map []) (.atom "true") (fun w => w (.atom a) = none) where
  leaf := by
    intro lit hl la
    obtain ⟨⟨k, tag, l, rfl, g, sl⟩, ntop, key⟩ := hl
    have lka := la k tag l rfl
    have hd : FieldValue E (.tuple #[.map [], .atom "true"]) := ⟨.map [], Bool.true, rfl, ob.none⟩
    by_cases closed : tag = .atom "closed"
    · subst closed
      refine ⟨_, ?_, ⟨⟨k, _, l, rfl, g, sl⟩, ntop, key⟩, ⟨k, _, _, rfl⟩, fun w => ?_⟩
      · unfold Elixir.Module.Types.Descr.«map_put_key_leaf/4»
        simp [Erlang.erlang.«==/2»]
      · apply Bool.eq_iff_iff.mpr
        rw [Bool.and_eq_true, valM_leaf ob sl g, valM_leaf ob sl g, bp_true, msem_split_absent ob g lka,
          fieldSem_tagV ob.mopsE ob.mdopsE ob.semR.sound g, tagSem_atom, ← msemExcept_erase lka]
        simp
    · obtain ⟨k', l', runS, leaf, ml', sem⟩ := store_leaf (den := den) ob g sl a hd
      refine ⟨_, ?_, ml', ⟨k', tag, fieldsTerm l', rfl⟩, fun w => ?_⟩
      · unfold Elixir.Module.Types.Descr.«map_put_key_leaf/4»
        rcases g with rfl | rfl | ⟨dl, rfl, -⟩
        · simp [runS, leaf]
        · exact absurd rfl closed
        · have ne := fieldsTerm_ne_atom dl "closed"
          generalize fieldsTerm dl = T at ne runS leaf ⊢
          split
          · rename_i h₁ _; exact absurd (tuple3_inj h₁).2.1 ne
          · simp [runS, leaf]
      · apply Bool.eq_iff_iff.mpr
        rw [sem w, Bool.and_eq_true, valM_leaf ob sl g, bp_true, delField_semO ob, ← msemExcept_erase lka]
  top := by
    intro k
    have sl : FieldsV E [] := ⟨by simp, by simp⟩
    have hd : FieldValue E (.tuple #[.map [], .atom "true"]) := ⟨.map [], Bool.true, rfl, ob.none⟩
    obtain ⟨k', l', runS, leaf, ml', sem⟩ := store_leaf (den := den) ob (Or.inl rfl) sl a hd
    refine ⟨_, ?_, ml', ⟨k', .atom "open", fieldsTerm l', rfl⟩, fun w => ?_⟩
    · unfold Elixir.Module.Types.Descr.«map_put_key_leaf/4»
      have e : fieldsTerm ([] : List (Term × Term)) = .nil := rfl
      rw [e] at runS
      simp [runS, leaf]
    · apply Bool.eq_iff_iff.mpr
      rw [sem w, bp_true, delField_semO ob]
      exact ⟨fun h => h.2, fun h => ⟨⟨fun s _ => Or.inl rfl, fun k i => Or.inl rfl⟩, h⟩⟩

end

/-- The result of a put holds only maps. -/
theorem putField_kind {Fn : Term → Prop} {Nd : List Term} {Tp : Term → Prop} {Kp : Nat}
    (gc : GClass Fn Nd Tp nodeExp Kp) {E : Term → Prop} {den : Term → GW → Prop} {a : String} {P : MW GW → Prop}
    {b Y : Term} (h : PutField E den a P b Y) {w : GW} (hw : TDen Nd Tp Y w) : (gptW Tp Nd nodeExp w).1.1 = "map" := by
  obtain ⟨r, -, e, -⟩ := h
  rcases e with rfl | ⟨rfl, -⟩
  · exact ((single_gdw gc w).mp hw).1
  · rw [TDen, gdw_map_iff gc] at hw
    simp [mapLookup, dn_none] at hw

/-- `map_update/5` deleting a single atom key forces an absent field at the key. -/
theorem update_delete_eq (a : String) (Z : Term) (k : Nat) :
    Elixir.Module.Types.Descr.«map_update/5» (D (k + 1)) Z (atomT a) (.atom "delete") (.atom "force") (.atom "false") =
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (k + 1)) Z
        (.tuple #[Term.list [.atom a], .nil, .atom "nil", .nil, .nil])
        (.tuple #[.tuple #[.atom "constant", .tuple #[.map [], .atom "true"]], .atom "force"]) (.atom "false") := by
  unfold Elixir.Module.Types.Descr.«map_update/5»
  simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2», split_one]

/-- Putting an atom key of a static map type of a group to a non-empty static type and deleting the key gives what
deleting it from the type gives. -/
theorem g_put_delete {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map value : Term} (ct : Canonical map) (cv : Canonical value)
    (h : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (a : String) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") →
      ∃ res, Elixir.Module.Types.Descr.«map_put_key/3» (D m) map (.atom a) value = .ok res ∧
        (res = .atom "badmap" ∨ ∃ Y Y₁ Y₂, res = .tuple #[.atom "ok", Y] ∧
          Elixir.Module.Types.Descr.«map_update/5» (D m) Y (atomT a) (.atom "delete") (.atom "force") (.atom "false") =
            .ok (.tuple #[.map [], Y₁, .nil]) ∧
          Elixir.Module.Types.Descr.«map_update/5» (D m) map (atomT a) (.atom "delete") (.atom "force")
            (.atom "false") = .ok (.tuple #[.map [], Y₂, .nil]) ∧
          Elixir.Module.Types.Descr.«equal?/2» (D m) Y₁ Y₂ = .ok (.atom "true")) := by
  obtain ⟨B₀, none | ⟨Nd, L, N, J, X, Y, rfl, rr, po⟩⟩ := g_put_setup cn rn n ct cv h hv a
  · exact ⟨B₀, fun m hm _ => ⟨_, none m hm, Or.inl rfl⟩⟩
  obtain ⟨K₀, pl⟩ := po.pkL J
  obtain ⟨M₁, hM₁⟩ := put_bound X
  obtain ⟨M₂, hM₂⟩ := put_bound Y
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, -, -, inF, sub, ops, lift, obT⟩ :=
    po.lev (J + 1) (M₁ + M₂)
  have subB : ∀ {x}, TDA Nd L N (J + 1) x → Ty x := fun h => sub (inF h)
  refine ⟨B₀ + K₀ + K₀ + 3 + Kp + Kl + K + Kb + 8, fun m hm hne => ?_⟩
  obtain ⟨y₀, hy₀⟩ := po.value_ne pl.pk (m := m) (by have := pl.pk.gc.hK; omega) hne
  obtain ⟨w₀, hw₀⟩ := maps_of_monly pl sp sp' up tr subB lift po.tX po.onlyX
  have onlyY := monly_of_maps pl sp sp' up tr subB lift po.tY po.kY ⟨_, po.inY hw₀ hy₀⟩
  have onlyX := monly_of_maps pl sp sp' up tr subB lift po.tX po.onlyX.1 ⟨_, hw₀⟩
  obtain ⟨r₁, run₁, ⟨rfl, n₁⟩ | ⟨Y₁, bY, rfl, -, hbY, fbY, p₁⟩⟩ := g_update_map pl sp sp' up tr mapC mono inF sub ops
    lift obT po.tY po.sDY a (leafPut_delO obT a) (fun b hb => Nat.le_trans (hM₂ b hb) (by omega)) (m := m) (by omega)
  · exact absurd onlyY n₁
  obtain ⟨r₂, run₂, ⟨rfl, n₂⟩ | ⟨Y₂, bX, rfl, -, hbX, fbX, p₂⟩⟩ := g_update_map pl sp sp' up tr mapC mono inF sub ops
    lift obT po.tX po.sDX a (leafPut_delO obT a) (fun b hb => Nat.le_trans (hM₁ b hb) (by omega)) (m := m) (by omega)
  · exact absurd onlyX n₂
  have mG : ∀ {Z : List (Term × Term)} {b : Term}, mapLookup Z (.atom "map") = some b → MField (TDA Nd L N J) b →
      ∀ w, MapsG Nd L N J Z w ↔ denMF Ty (TDen Nd Ty) b w = Bool.true := fun hb fb w => by
    rw [mapsG_iff pl lift hb w, denMF_subC sp.gc (fun h => subB (tda_mono (Nat.le_succ J) h))
      (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N J) K₀).mono (by omega)) fb w]
  have twice : ∀ (o o' : Option GW) (w : MW GW), setK a o' (setK a o w) = setK a o' w := fun o o' w => by
    funext k; by_cases hk : k = .atom a <;> simp [setK, hk]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine ⟨_, rr _ (by omega), Or.inr ⟨.map Y, Y₁, Y₂, rfl, by rw [update_delete_eq]; exact run₁,
    by rw [update_delete_eq]; exact run₂, gT_eq_true sp' (putField_tp sp up mapC p₁)
    (putField_tp sp up mapC p₂) (by omega) fun gw => ?_⟩⟩
  constructor
  · intro hw
    obtain ⟨w', hw', hp, o, ho⟩ := putField_den sp sp' up tr p₁ gw hw
    obtain ⟨-, o', ho'⟩ := (po.sem _).mp ((mG hbY fbY _).mpr ho)
    rw [twice] at ho'
    exact putField_mem sp' p₂ (putField_kind sp'.gc p₁ hw) hw' hp ⟨o', (mG hbX fbX _).mp ho'⟩
  · intro hw
    obtain ⟨w', hw', hp, o, ho⟩ := putField_den sp sp' up tr p₂ gw hw
    have inY := po.inY ((mG hbX fbX _).mpr ho) hy₀
    rw [twice] at inY
    exact putField_mem sp' p₁ (putField_kind sp'.gc p₂ hw) hw' hp ⟨some y₀, (mG hbY fbY _).mp inY⟩

end Elixir.STTDescrProofsTest.Nest
