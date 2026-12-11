module

public import Erlang.program
public import RecGroupDPutE
public import RecGroupPutFetch
public import RecGroupDPutLaws
public import RecGroupToList

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Laws reading the results of `map_put/3` at any static key type, for any recursive node. The put is fixed at every
call depth from a bound on (`g_dputS`), so a second deep invariant covers its result, a map type of the group of a
larger depth where `map_get/2` runs (`g_get`). -/

theorem putSem_denPK {V : Type} {den₁ den₂ : Term → V → Prop} {M : MW V → Prop} {rs ds : List Term} {neg v : Term}
    {w : MW V} (h : den₁ v = den₂ v) : PutSem den₁ M rs neg ds v w ↔ PutSem den₂ M rs neg ds v w := by
  simp only [PutSem, UnionS, DomC, BoxP, BoxD, UnsetD, OutV, PutAt, Agree, h]

/-- What a put at a split of keys gives under a second deep invariant covering its result. -/
structure DPutOut (Nd L : List Term) (N : Nat) (X Y : List (Term × Term)) (value : Term) (rs : List Term) (neg : Term)
    (ds : List Term) (J : Nat) : Prop where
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
  onlyX : MOnlyT Nd (TDA Nd L N (J + 1)) X
  kY : ∀ w, GDen Nd L N (J + 1) (.map Y) w → (gptW (TDA Nd L N (J + 1)) Nd nodeExp w).1.1 = "map"
  sem : ∀ w, MapsG Nd L N J Y w ↔ PutSem (GDen Nd L N (J + 1)) (MapsG Nd L N J X) rs neg ds value w

/-- `group_put_setupX`, whose classes also hold the key types of the kinds other than atoms. -/
theorem group_put_setupXPB {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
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
        (∀ (kk : Fin 11) (Y : List (Term × Term)), (∀ q, mapLookup Y q = mapLookup (dkdFieldsTL kk) q) →
          Ty (.map Y)) ∧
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
  refine ⟨K, Kp, Kl, _, _, _, _, F, sp, sp', up, fun hx w => gdw_transferA sp.gc sp'.gc up hx w,
    fun h => Or.inr h, mono, fT, fN, inF, sub, fun S' i hi => ?_, fun hx w => (tda_liftFA G.g G.no sp.gc hx).2 w, ob,
    fun kk Y hY => ?_, d + 1 + (d + 1 + C + 1), fun j hj => ⟨fun {x} hz hh => tda_mono (by omega) (tdFA_tda hz hh), ?_⟩⟩
  · obtain ⟨od, oi, ou⟩ := ops S' i hi
    exact OptAt.mk3 ou oi od
  · obtain ⟨C', eC, sC⟩ := dkdT_mapC (Fn := FA (groupNodes k S A v) L N d)
      (E := TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N 0) funA_top (td_termFA 0) (domKind_mem kk)
    rw [dkdT_tabTL, dkdTabTL_map] at eC
    cases eC
    exact td_monoNA (show 1 ≤ d + 1 + C by omega) (Or.inr ⟨Y, rfl, sC.congr hY⟩)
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
    exact ⟨_, _, KB, spB, subZ, subA, fun hz w => gdw_transferA sp'.gc spB.gc subZ hz w,
      fun hA w => gdw_transferA gcA spB.gc subA hA w⟩

/-- The levels of the group, whose classes also hold the key types of the kinds other than atoms. -/
def LevKPB (Nd L : List Term) (N : Nat) : Prop :=
  ∀ d M, ∃ (K Kp Kl Kb : Nat) (Fn Ty Tp : Term → Prop) (F : Nat → Term → Prop),
    SPkg Fn Nd Ty nodeExp K ∧ SPkg Fn Nd Tp nodeExp Kp ∧ (∀ {x}, Ty x → Tp x) ∧
    (∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w) ∧ (∀ {x}, MapC Fn Ty x → Tp x) ∧
    (∀ {i a}, F i a → F (i + 1) a) ∧ (∀ i, F i (.atom "term")) ∧ (∀ i, F i (.map [])) ∧
    (∀ {a}, TDA Nd L N d a → F 0 a) ∧ (∀ {i a}, F i a → Ty a) ∧
    (∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S) ∧
    (∀ {x}, TDA Nd L N d x → ∀ w, GDen Nd L N d x w ↔ TDen Nd Ty x w) ∧
    OptBase Ty GW (gdw Ty Nd nodeExp) Kb ∧
    (∀ (kk : Fin 11) (Y : List (Term × Term)), (∀ q, mapLookup Y q = mapLookup (dkdFieldsTL kk) q) → Ty (.map Y))

/-- Putting at a static key type of a static map type of a group a static type: from a bound on, the key splits the
same way at every call depth, and either no call depth gives a put, or every call depth gives the same map type, which
a second deep invariant covers, as it covers the key type: there the split selects the keys the key type holds at the
depth of the put's values. -/
theorem g_dput_setupPK {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map key value : Term} (ct : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (h : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hk : «arrows_static?/2» key (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) :
    ∃ (B₀ : Nat) (rs : List Term) (neg : Term) (ds : List Term), SplitOk rs neg ds ∧ (∀ N', neg = .map N' → rs = []) ∧
      (∀ m, B₀ ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok (splitT rs neg ds)) ∧
      ((∀ m, B₀ ≤ m → Elixir.Module.Types.Descr.«map_put/3» (D m) map key value = .ok (.atom "badmap")) ∨
        ∃ (Nd L : List Term) (N J : Nat) (X Y : List (Term × Term)), map = .map X ∧
          (∀ m, B₀ ≤ m → Elixir.Module.Types.Descr.«map_put/3» (D m) map key value =
            .ok (.tuple #[.atom "ok", .map Y])) ∧ DPutOut Nd L N X Y value rs neg ds J ∧ LevKPB Nd L N ∧
          TDA Nd L N (J + 1) key ∧ ∀ κ, SplitKey rs neg ds κ ↔ GKeyD Nd L N (J + 1) key κ) := by
  -- The put, fixed at every call depth by a first deep invariant.
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, pkL₀, -, lev₀⟩ := group_put_setup cn rn [map, key, value]
  obtain ⟨tT₀, st₀⟩ := arrows_static_tda cn mt₀ (n + 1) h ct (hx₀ _ (by simp))
  obtain ⟨tK₀, stK₀⟩ := arrows_static_tda cn mt₀ n hk ck (hx₀ _ (by simp))
  obtain ⟨tV₀, sV⟩ := arrows_static_tda cn mt₀ n hv cv (hx₀ _ (by simp))
  obtain ⟨K₀', pl₀⟩ := pkL₀ (n + 1)
  obtain ⟨rs, neg, ds, rk, ok, nr, na, -⟩ := g_key_splitD pl₀.pk (tda_mono (Nat.le_succ _) tK₀) stK₀
    (fun Y e => by subst e; exact static_atom_set hk)
  have rk' : ∀ m, K₀' + 1 ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key =
      .ok (splitT rs neg ds) := fun m hm => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact rk m' (by omega)
  rcases st₀ with rfl | ⟨X, rfl, sD⟩
  · exact ⟨K₀' + 1, rs, neg, ds, ok, nr, rk', Or.inl fun m _ => by simp [Elixir.Module.Types.Descr.«map_put/3»]⟩
  obtain ⟨M₀, hM₀⟩ := dput_bound X rs.length
  obtain ⟨K', Kp', Kl', Kb', Fn', Ty', Tp', F', sp₀, sp₀', up₀, tr₀, mapC₀, mono₀, fT₀, fN₀, inF₀, sub₀, -, ops₀, lift₀,
    obT₀⟩ := lev₀ (n + 1 + 1) M₀
  obtain ⟨res₀, rr, ⟨rfl, -⟩ | ⟨Y', b₀, rfl, -, -, -, pY₀⟩⟩ := g_dputS pl₀ sp₀ sp₀' up₀ tr₀ mapC₀ mono₀ inF₀ sub₀ ops₀
    lift₀ obT₀ fT₀ fN₀ tT₀ sD tV₀ sV ok nr na hM₀ (Nat.le_refl _) (fun m hm => rk' m (by omega))
  · exact ⟨_, rs, neg, ds, ok, nr, fun m hm => rk' m (by omega), Or.inl fun m hm => rr m hm⟩
  obtain ⟨Y₀, rfl⟩ : ∃ Y₀, Y' = .map Y₀ := by
    rcases pY₀ with ⟨rfl, -⟩ | ⟨r, rfl, -⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  -- A second deep invariant covering the put, and the levels of the put.
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_put_setupXPB cn rn [.map X, value, .map Y₀, key]
  have tX := (arrows_static_tda cn mt (n + 1) h ct (hx _ (by simp))).1
  have tV := (arrows_static_tda cn mt n hv cv (hx _ (by simp))).1
  obtain ⟨K₁, pl⟩ := pkL (n + 1)
  obtain ⟨M, hM⟩ := dput_bound X rs.length
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift, obT, -, Bz, top⟩ :=
    lev (n + 1 + 1) M
  obtain ⟨res, run, ⟨rfl, -⟩ | ⟨Y, b, rfl, onlyX, hb, fb, pY⟩⟩ := g_dputS pl sp sp' up tr mapC mono inF sub ops lift obT
    fT fN tX sD tV sV ok nr na hM
    (B := K₀' + 1 + (K₀' + K₀' + 3 + Kp' + Kl' + K' + Kb' + 10) + (K₁ + K₁ + 3 + Kp + Kl + K + Kb + 10)) (by omega)
    (fun m hm => rk' m (by omega))
  · have run := run _ (Nat.le_refl _)
    rw [rr _ (by omega)] at run; cases run
  have run := run _ (Nat.le_refl _)
  have eY := Except.ok.inj ((rr _ (by omega)).symm.trans run)
  cases eY
  -- The put is a type of the group of depth `J + 1`, and the classes meet in a class above them at depth `J`.
  have tpY : Tp (.map Y₀) := dput_tp sp up mapC pY
  have tY : TDA Nd L N (Bz + n + 1 + 1) (.map Y₀) := (top _ (by omega)).1 tpY (hx _ (by simp))
  obtain ⟨-, Fj, T, KT, spT, subTp, subA, trTp, trA⟩ := top (Bz + n + 1) (by omega)
  obtain ⟨KJ, plJ⟩ := pkL (Bz + n + 1)
  obtain ⟨KJ', plJ'⟩ := pkL (Bz + n + 1 + 1)
  -- The key type at the depth of the put's values, where the split selects the keys it holds.
  have tK : TDA Nd L N (Bz + n + 1 + 1) key :=
    tda_mono (by omega) (arrows_static_tda cn mt n hk ck (hx _ (by simp))).1
  obtain ⟨rs', neg', ds', rk₂, -, -, -, sk⟩ := g_key_splitD plJ.pk tK stK₀
    (fun Y e => by subst e; exact static_atom_set hk)
  obtain ⟨e₁, e₂, e₃⟩ := splitT_eq (Except.ok.inj ((rk' (K₀' + KJ + 1) (by omega)).symm.trans
    (rk₂ (K₀' + KJ) (by omega))))
  subst e₁ e₂ e₃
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
  have sP : ∀ w, PutSem (TDen Nd Ty) (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) rs neg ds value w ↔
      PutSem (GDen Nd L N (Bz + n + 1 + 1)) (MapsG Nd L N (Bz + n + 1) X) rs neg ds value w := fun w =>
    (putSem_denPK (funext fun x => propext (vals x))).trans
      ⟨put_mono (fun u h => (mX u).mpr h) (fun x h => h) ok ok nr (fun _ h => h),
        put_mono (fun u h => (mX u).mp h) (fun x h => h) ok ok nr (fun _ h => h)⟩
  refine ⟨K₀' + 1 + (K₀' + K₀' + 3 + Kp' + Kl' + K' + Kb' + 10), rs, neg, ds, ok, nr, fun m hm => rk' m (by omega), Or.inr ⟨Nd, L, N, Bz + n + 1, X, Y₀, rfl,
    fun m hm => rr m (by omega), ⟨pkL, fun d M => by
      obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, -, -⟩ := lev d M
      exact ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩,
    tda_mono (by omega) tX, sD, tY, ?_, tda_mono (by omega) tV,
    monly_transfer (fun w => (tr (sub (inF tX)) w).symm.trans ((lift tX w).symm.trans
      (gden_up pkL (by omega) tX w))) onlyX, ?_, ?_⟩, fun d M => by
      obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, -⟩ := lev d M
      exact ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩, tK, sk⟩⟩
  · rcases pY with ⟨hY, -⟩ | ⟨r, hY, -⟩ <;> cases hY <;> simp [mapLookup]
  · intro w hw
    rcases pY with ⟨hY, -⟩ | ⟨r, hY, -⟩ <;> cases hY
    · rw [GDen, gdw_map_iff plJ'.gc] at hw
      simp [mapLookup, dn_none] at hw
    · exact ((single_gdw plJ'.gc w).mp hw).1
  · intro w
    rcases pY with ⟨hY, emp⟩ | ⟨r, hY, fr, sr⟩ <;> cases hY
    · simp only [MapsG, mapLookup, List.find?_nil, Option.map_none, reduceCtorEq, false_and, exists_false,
        false_iff, equalExact_eq_decide]
      exact fun h => emp w ((sP w).mpr h)
    · have frJ : MField (TDA Nd L N (Bz + n + 1)) r :=
        fieldC_map ((tda_succ_fields plJ.pk.gc.shape tY).fields "map" r (by simp [mapLookup]))
      rw [← sP w, ← sr w, bTy fr, ← bA frJ]
      exact ⟨fun ⟨b', hb', h⟩ => by simp [mapLookup] at hb'; subst hb'; exact h, fun h => ⟨r, by simp [mapLookup], h⟩⟩

/-- Putting values of a non-empty static type at a static key type of a static map type of a group: when the put holds
a map, getting the key type from it gives a supertype of the values put, and a subtype of their union with what the
map type held at the keys. -/
theorem g_dput_getPK {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map key value : Term} (ct : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (h : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hk : «arrows_static?/2» key (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") →
      ∃ res, Elixir.Module.Types.Descr.«map_put/3» (D m) map key value = .ok res ∧ (res = .atom "badmap" ∨
      ∃ Y, res = .tuple #[.atom "ok", Y] ∧ (Elixir.Module.Types.Descr.«empty?/1» (D m) Y = .ok (.atom "false") →
      ∃ T resX T₀ c, Elixir.Module.Types.Descr.«map_get/2» (D m) Y key = .ok (.tuple #[.atom "ok", T]) ∧
        Elixir.Module.Types.Descr.«map_get/2» (D m) map key = .ok resX ∧
        ((resX = .atom "error" ∧ T₀ = .map []) ∨ resX = .tuple #[.atom "ok", T₀]) ∧
        Elixir.Module.Types.Descr.«bare_union/2» (D m) value T₀ = .ok c ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) value T = .ok (.atom "true") ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) T c = .ok (.atom "true"))) := by
  obtain ⟨B₀, rs, neg, ds, ok, nr, rk, none | ⟨Nd, L, N, J, X, Y₀, rfl, rr, po, -⟩⟩ :=
    g_dput_setupPK cn rn n ct ck cv h hk hv
  · exact ⟨B₀, fun m hm _ => ⟨_, none m hm, Or.inl rfl⟩⟩
  obtain ⟨Kf₀, plf⟩ := po.pkL J
  obtain ⟨M₁, hM₁⟩ := get_bound X rs ds neg
  obtain ⟨M₂, hM₂⟩ := get_bound Y₀ rs ds neg
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, -, -, inF, sub, ops, lift, obT⟩ :=
    po.lev (J + 1) (M₁ + M₂)
  have subB : ∀ {x}, TDA Nd L N (J + 1) x → Ty x := fun h => sub (inF h)
  have tV : TDA Nd L N (J + 1) value := tda_mono (Nat.le_succ _) po.tV
  have opsM : ∀ i, i < M₁ + M₂ → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [] := fun i hi => ops [] i hi
  refine ⟨B₀ + Kf₀ + Kf₀ + 3 + Kp + Kl + K + Kb + 8, fun m hm hnv => ⟨_, rr m (by omega), Or.inr ⟨_, rfl, fun hne => ?_⟩⟩⟩
  -- The value and the put hold values.
  obtain ⟨y₀, hy₀⟩ : ∃ y, GDen Nd L N (J + 1) value y := by
    rw [g_empty1 plf.pk tV (m := m) (by have := plf.pk.gc.hK; omega)] at hnv
    exact Classical.not_forall_not.mp (bp_false.mp (boolAtom_inj (q := Bool.false) (Except.ok.inj hnv)))
  obtain ⟨g₀, hg₀⟩ : ∃ w, GDen Nd L N (J + 1) (.map Y₀) w := by
    rw [g_empty1 plf.pk po.tY (m := m) (by have := plf.pk.gc.hK; omega)] at hne
    exact Classical.not_forall_not.mp (bp_false.mp (boolAtom_inj (q := Bool.false) (Except.ok.inj hne)))
  obtain ⟨w₀, hw₀⟩ := maps_of_monly plf sp' up tr subB lift po.tY ⟨po.kY, g₀, hg₀⟩
  have onlyY := monly_of_maps plf sp' up tr subB lift po.tY po.kY ⟨w₀, hw₀⟩
  obtain ⟨u₀, hu₀⟩ := maps_of_monly plf sp' up tr subB lift po.tX po.onlyX
  have onlyX := monly_of_maps plf sp' up tr subB lift po.tX po.onlyX.1 ⟨u₀, hu₀⟩
  obtain ⟨κ₀, hκ₀⟩ := put_selects ((po.sem w₀).mp hw₀)
  have wit : ∀ x, GDen Nd L N (J + 1) value x → MapsG Nd L N J Y₀ (updK κ₀ x u₀) := fun x hx =>
    (po.sem _).mpr (put_witness ok nr hu₀ hκ₀ hx)
  have hk' := rk m (by omega)
  obtain ⟨resY, runY, ⟨rfl, nY⟩ | ⟨rfl, -, bY, hbY, eY⟩ | ⟨T, bY, rfl, hT, -, hbY, -, sT⟩⟩ :=
    g_get plf sp sp' up tr mapC mono inF sub opsM lift po.tY po.sDY ok
      (fun b R hb hR => Nat.le_trans (hM₂ b R hb hR) (Nat.le_add_left _ _)) (m := m) (by omega) hk'
  · exact absurd onlyY nY
  · have := eY _ ((mapsG_iff plf lift hbY _).mp (wit y₀ hy₀)) κ₀ hκ₀
    rw [updK_same] at this; cases this
  have vals : ∀ x, TDen Nd Ty value x ↔ GDen Nd L N (J + 1) value x := fun x => (lift tV x).symm
  have incl₁ : TSub Nd Ty value T := fun x hx => (sT x).mpr
    ⟨_, (mapsG_iff plf lift hbY _).mp (wit x ((vals x).mp hx)), κ₀, hκ₀, updK_same _ _ _⟩
  have sub₁ : Elixir.Module.Types.Descr.«subtype?/2» (D m) value T = .ok (.atom "true") := by
    rw [sub2_eq, g_sub3T sp (subB tV) (sub hT) (by omega), bp_true.mpr incl₁]; rfl
  -- The values at the keys of the put: values put, or values the map type held there.
  have upper : ∀ x, TDen Nd Ty T x → TDen Nd Ty value x ∨
      ∃ u κ, MapsG Nd L N J X u ∧ SplitKey rs neg ds κ ∧ u κ = some x := fun x hx => by
    obtain ⟨w, hw, κ, hκ, e⟩ := (sT x).mp hx
    rcases put_upper ((po.sem w).mp ((mapsG_iff plf lift hbY w).mpr hw)) hκ e with h | h
    · exact Or.inl ((vals x).mpr h)
    · exact Or.inr h
  obtain ⟨resX, runX, ⟨rfl, nX⟩ | ⟨rfl, -, bX, hbX, eX⟩ | ⟨T₀, bX, rfl, hT₀, -, hbX, -, sT₀⟩⟩ :=
    g_get plf sp sp' up tr mapC mono inF sub opsM lift po.tX po.sDX ok
      (fun b R hb hR => Nat.le_trans (hM₁ b R hb hR) (Nat.le_add_right _ _)) (m := m) (by omega) hk'
  · exact absurd onlyX nX
  · obtain ⟨c, hc, rc, sc⟩ := obT.union (subB tV) sp.gc.ops.none
    refine ⟨T, _, .map [], c, runY, runX, Or.inl ⟨rfl, rfl⟩, rc m (by omega), sub₁, ?_⟩
    rw [sub2_eq, g_sub3T sp (sub hT) hc (by omega), bp_true.mpr (show TSub Nd Ty T c from fun x hx => by
      rcases upper x hx with h | ⟨u, κ, hu, hκ, e⟩
      · exact (sc x).mpr (Or.inl h)
      · have := eX u ((mapsG_iff plf lift hbX u).mp hu) κ hκ
        rw [this] at e; cases e)]
    rfl
  · obtain ⟨c, hc, rc, sc⟩ := obT.union (subB tV) (sub hT₀)
    refine ⟨T, _, T₀, c, runY, runX, Or.inr rfl, rc m (by omega), sub₁, ?_⟩
    rw [sub2_eq, g_sub3T sp (sub hT) hc (by omega), bp_true.mpr (show TSub Nd Ty T c from fun x hx => by
      rcases upper x hx with h | ⟨u, κ, hu, hκ, e⟩
      · exact (sc x).mpr (Or.inl h)
      · exact (sc x).mpr (Or.inr ((sT₀ x).mpr ⟨u, (mapsG_iff plf lift hbX u).mp hu, κ, hκ, e⟩)))]
    rfl

end Elixir.STTDescrProofsTest.Nest
