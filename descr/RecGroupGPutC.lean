module

public import Erlang.program
public import RecGroupGPutB

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The setup of the gradual put laws: putting a static value at a static key type of a gradual map type of a group
runs `map_update_static/5` on both parts with results fixed at every call depth from a bound on (`g_dupd_partGP` under
a first deep invariant), so a second deep invariant covers them; there they are types of the group of a larger depth,
the static put holds values of the dynamic put, and a put flagged as holding nothing holds no value
(`g_gput_setupGP`). -/

/-- The levels of the group, with classes closed under maps of the same fields, and above them hashed maps over the
class one up are types of the group of any large enough depth. -/
def LevGP (Nd L : List Term) (N : Nat) : Prop :=
  ∀ d M, ∃ (K Kp Kl Kb : Nat) (Fn Ty Tp : Term → Prop) (F : Nat → Term → Prop),
    SPkg Fn Nd Ty nodeExp K ∧ SPkg Fn Nd Tp nodeExp Kp ∧ (∀ {x}, Ty x → Tp x) ∧
    (∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w) ∧ (∀ {x}, MapC Fn Ty x → Tp x) ∧
    (∀ {i a}, F i a → F (i + 1) a) ∧ (∀ i, F i (.atom "term")) ∧ (∀ i, F i (.map [])) ∧
    (∀ {a}, TDA Nd L N d a → F 0 a) ∧ (∀ {i a}, F i a → Ty a) ∧
    (∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A)) ∧
    (∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S) ∧
    (∀ {x}, TDA Nd L N d x → ∀ w, GDen Nd L N d x w ↔ TDen Nd Ty x w) ∧
    OptBase Ty GW (gdw Ty Nd nodeExp) Kb ∧
    ∃ Bz, ∀ j, Bz ≤ j → (∀ {x}, Tp x → HashD N (· ∈ L) x → TDA Nd L N j x) ∧
      ∃ (Fj T : Term → Prop) (KT : Nat), SPkg Fj Nd T nodeExp KT ∧ (∀ {x}, Tp x → T x) ∧
        (∀ {x}, TDA Nd L N j x → T x) ∧ (∀ {x}, Tp x → ∀ w, TDen Nd Tp x w ↔ TDen Nd T x w) ∧
        ∀ {x}, TDA Nd L N j x → ∀ w, GDen Nd L N j x w ↔ TDen Nd T x w

/-- `group_put_setupX`, whose levels are closed under maps of the same fields. -/
theorem group_put_setupXGP {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (ins : List Term) :
    ∃ (Nd L : List Term) (N : Nat), node ∈ Nd ∧ (∀ a ∈ ins, HashD N (· ∈ L) a) ∧
      (∀ d, ∃ K, GPkgL Nd L N d K) ∧ LevGP Nd L N := by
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
    fun h => Or.inr h, mono, fT, fN, inF, sub, cg, fun S' i hi => ?_, fun hx w => (tda_liftFA G.g G.no sp.gc hx).2 w, ob,
    d + 1 + (d + 1 + C + 1), fun j hj => ⟨fun {x} hz hh => tda_mono (by omega) (tdFA_tda hz hh), ?_⟩⟩
  · obtain ⟨od, oi, ou⟩ := ops S' i hi
    exact OptAt.mk3 ou oi od
  · obtain ⟨KA, gcA, -⟩ := gclassA G.g G.no (exp := nodeExp) j
    obtain ⟨KB, spB⟩ := spkg_FA G.g G.no acov j (d + 1 + C + 1)
    have subA : ∀ {y}, TDA (groupNodes k S A v) L N j y →
        TD (FA (groupNodes k S A v) L N j) (groupNodes k S A v) L N (j + 1 + (d + 1 + C + 1)) y :=
      fun h => td_monoNA (by omega) (tda_tdFA (Nat.le_succ j) h)
    have subZ : ∀ {y}, TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C + 1) y →
        TD (FA (groupNodes k S A v) L N j) (groupNodes k S A v) L N (j + 1 + (d + 1 + C + 1)) y :=
      fun h => td_monoNA (by omega) (td_monoFA (fun f => FunA.mono (fun e he => tda_mono (by omega) he) f) h)
    exact ⟨_, _, KB, spB, subZ, subA, fun hz w => gdw_transferFA sp'.gc spB.gc subZ hz w,
      fun hA w => gdw_transferFA gcA spB.gc subA hA w⟩

/-- The second component of a result of `map_update_static/5`. -/
def r2GP : Term → Term
  | .tuple ⟨[_, y, _, _]⟩ => y
  | _ => .map []

/-- The levels of the puts on the top type or a static map type, for a split with `r` atoms, are bounded. -/
theorem dput_boundGP (Z : Term) (r : Nat) :
    ∃ M, ∀ b, MFieldOfKG Z b → dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) r ≤ M := by
  cases Z with
  | map B =>
    obtain ⟨M, hM⟩ := dput_bound B r
    exact ⟨M, fun b h => by
      rcases h with ⟨e, -⟩ | ⟨B', e, hb⟩
      · cases e
      · cases e; exact hM b hb⟩
  | atom a =>
    refine ⟨dputBound (sizeOf (Term.tuple #[.integer 61102469, .atom "open", .nil]) *
      (sizeOf (Term.tuple #[.integer 61102469, .atom "open", .nil]) +
        2 ^ sizeOf (Term.tuple #[.integer 61102469, .atom "open", .nil]) + 1) + 2) r, fun b h => ?_⟩
    rcases h with ⟨-, rfl⟩ | ⟨B', e, -⟩
    · exact Nat.le_refl _
    · cases e
  | _ => exact ⟨0, fun b h => by rcases h with ⟨e, -⟩ | ⟨B', e, -⟩ <;> cases e⟩

/-- What the second deep invariant gives of a gradual put: the parts of the map type, the value and both updates as
types of the group of depth `J + 1`, the static update holding values of the dynamic one, and updates flagged as
holding no put holding no value. -/
structure GPutSemGP (Nd L : List Term) (N J : Nat) (X : List (Term × Term)) (Dy value rS Sd fs rd : Term) : Prop where
  pkL : ∀ d, ∃ K, GPkgL Nd L N d K
  lev : LevGP Nd L N
  tS : TDA Nd L N (J + 1) (.map (rmDyn X))
  tD : TDA Nd L N (J + 1) Dy
  shD : Dy = .atom "term" ∨ ∃ B, Dy = .map B ∧ mapLookup B (.atom "dynamic") = none
  tV : TDA Nd L N J value
  eS : StatGP rS Sd fs
  tSd : TDA Nd L N (J + 1) Sd
  sSd : ∃ S, Sd = .map S ∧ mapLookup S (.atom "dynamic") = none
  eSd : (fs = .atom "false" ∨ fs = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) Sd w
  nS : (∀ b, ¬MFieldOfKG (.map (rmDyn X)) b) → fs = .atom "false"
  dd : rd = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG Dy b) ∨ ∃ Yd fd, rd = .tuple #[.map [], .map Yd, .nil, fd] ∧
    TDA Nd L N (J + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
    ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (J + 1) (.map Yd) w) ∧
    ∀ w, GDen Nd L N (J + 1) Sd w → GDen Nd L N (J + 1) (.map Yd) w

/-- The result of a put is a map without dynamic part. -/
theorem dput_shapeGP {Ty : Term → Prop} {den : Term → GW → Prop} {P : MW GW → Prop} {Y : Term}
    (h : DPut Ty den P Y) : ∃ Yd, Y = .map Yd ∧ mapLookup Yd (.atom "dynamic") = none := by
  rcases h with ⟨rfl, -⟩ | ⟨r, rfl, -⟩
  · exact ⟨[], rfl, rfl⟩
  · exact ⟨_, rfl, by simp [mapLookup]⟩

/-- Putting a static value at a static key type of a gradual map type of a group: the key splits, and both parts
update, the same way at every call depth from a bound on, and a second deep invariant covers the updates. -/
theorem g_gput_setupGP {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {X : List (Term × Term)} {Dy key value : Term} (cS : Canonical (.map (rmDyn X))) (cDy : Canonical Dy)
    (ck : Canonical key) (cv : Canonical value)
    (hS : rmDyn X = [] ∨
      «arrows_static?/2» (.map (rmDyn X)) (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hDy : «arrows_static?/2» Dy (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hI : rmDyn X = [] ∨ ∃ B, ∀ m, B ≤ m → (Elixir.Module.Types.Descr.«bare_difference/2» (D m) (.map (rmDyn X)) Dy).bind
      (Elixir.Module.Types.Descr.«empty?/1» (D m)) = .ok (.atom "true"))
    (hk : «arrows_static?/2» key (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (extra : List Term) :
    ∃ (B₀ : Nat) (rs : List Term) (neg : Term) (ds : List Term) (rS rd : Term),
      SplitOk rs neg ds ∧ (∀ N', neg = .map N' → rs = []) ∧
      (∀ m, B₀ ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok (splitT rs neg ds)) ∧
      (∀ m, B₀ ≤ m → ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map (rmDyn X))
        (splitT rs neg ds) (forceOp value) (.atom "false") (boolAtom st) = .ok rS) ∧
      (∀ m, B₀ ≤ m → ∀ st, Elixir.Module.Types.Descr.«map_update_static/5» (D m) Dy
        (splitT rs neg ds) (forceOp value) (.atom "false") (boolAtom st) = .ok rd) ∧
      ∃ (Nd L : List Term) (N J : Nat) (Sd fs : Term), n + 1 ≤ J ∧ node ∈ Nd ∧ (∀ a ∈ extra, HashD N (· ∈ L) a) ∧
        GPutSemGP Nd L N J X Dy value rS Sd fs rd := by
  -- A first deep invariant fixing the updates.
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, pkL₀, lev₀⟩ := group_put_setup cn rn [.map (rmDyn X), Dy, key, value]
  -- The static part, possibly empty.
  have tSany : ∀ {Nd L : List Term} {N : Nat}, node ∈ Nd → HashD N (· ∈ L) (.map (rmDyn X)) →
      TDA Nd L N (n + 1 + 1) (.map (rmDyn X)) ∧ (Term.map (rmDyn X) = .atom "term" ∨
        ∃ A, Term.map (rmDyn X) = .map A ∧ mapLookup A (.atom "dynamic") = none) := fun mt hh => by
    rcases hS with e | hS
    · rw [e]; exact ⟨tda_map descrC_nil hashD_none, Or.inr ⟨[], rfl, rfl⟩⟩
    · exact arrows_static_tda cn mt (n + 1) hS cS hh
  have tS₀ := tSany mt₀ (hx₀ _ (by simp))
  have tD₀ := arrows_static_tda cn mt₀ (n + 1) hDy cDy (hx₀ _ (by simp))
  obtain ⟨tK₀, stK₀⟩ := arrows_static_tda cn mt₀ n hk ck (hx₀ _ (by simp))
  obtain ⟨tV₀, sV⟩ := arrows_static_tda cn mt₀ n hv cv (hx₀ _ (by simp))
  obtain ⟨K₀', pl₀⟩ := pkL₀ (n + 1)
  obtain ⟨rs, neg, ds, rk, ok, nr, na, -⟩ := g_key_splitD pl₀.pk (tda_mono (Nat.le_succ _) tK₀) stK₀
    (fun Y e => by subst e; exact static_atom_set hk)
  have rk' : ∀ m, K₀' + 1 ≤ m → Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key =
      .ok (splitT rs neg ds) := fun m hm => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact rk m' (by omega)
  obtain ⟨MS, hMS⟩ := dput_boundGP (.map (rmDyn X)) rs.length
  obtain ⟨MD, hMD⟩ := dput_boundGP Dy rs.length
  obtain ⟨K', Kp', Kl', Kb', Fn', Ty', Tp', F', sp₀, sp₀', up₀, tr₀, mapC₀, mono₀, fT₀, fN₀, inF₀, sub₀, ops₀, lift₀,
    obT₀⟩ := lev₀ (n + 1 + 1) (MS + MD)
  obtain ⟨rS, runS₀, -⟩ := g_dupd_partGP pl₀ sp₀ sp₀' up₀ tr₀ mapC₀ mono₀ inF₀ sub₀ ops₀ lift₀ obT₀ fT₀ fN₀ tS₀.1 tS₀.2
    tV₀ sV ok nr na (fun b hb => Nat.le_trans (hMS b hb) (Nat.le_add_right _ _))
  obtain ⟨rd, runD₀, -⟩ := g_dupd_partGP pl₀ sp₀ sp₀' up₀ tr₀ mapC₀ mono₀ inF₀ sub₀ ops₀ lift₀ obT₀ fT₀ fN₀ tD₀.1 tD₀.2
    tV₀ sV ok nr na (fun b hb => Nat.le_trans (hMD b hb) (Nat.le_add_left _ _))
  -- A second deep invariant covering the updates.
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_put_setupXGP cn rn ([.map (rmDyn X), Dy, key, value, r2GP rS, r2GP rd] ++ extra)
  have tS := (tSany mt (hx _ (by simp))).1
  have tD := (arrows_static_tda cn mt (n + 1) hDy cDy (hx _ (by simp))).1
  have tV := (arrows_static_tda cn mt n hv cv (hx _ (by simp))).1
  obtain ⟨K₁, pl⟩ := pkL (n + 1)
  have incl : GSub Nd L N (n + 1 + 1) (.map (rmDyn X)) Dy := by
    rcases hI with e | ⟨BI, hI⟩
    · intro w hw
      rw [e] at hw
      exact absurd hw (gdw_none pl.pk.gc w)
    obtain ⟨c, tc, run⟩ := pl.pk.gc.diff tS tD
    have h := hI (BI + K₁) (by omega)
    rw [run (BI + K₁) (by omega)] at h
    simp only [Except.bind] at h
    rw [g_empty1 pl.pk tc (show K₁ ≤ BI + K₁ by omega)] at h
    have none : ∀ w, ¬GDen Nd L N (n + 1 + 1) c w := bp_true.mp (boolAtom_inj (by simpa using h))
    have sem := pl.pk.ex.1.diff tS tD (show K₁ ≤ BI + K₁ by omega) (run (BI + K₁) (by omega))
    exact fun w hw => Classical.byContradiction fun hn => none w ((sem w).mpr ⟨hw, hn⟩)
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift, obT, Bz, top⟩ :=
    lev (n + 1 + 1) (MS + MD)
  obtain ⟨rS', runS, infoS⟩ := g_dupd_partGP pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tS
    (tSany mt (hx _ (by simp))).2
    tV sV ok nr na (fun b hb => Nat.le_trans (hMS b hb) (Nat.le_add_right _ _))
  obtain ⟨rd', runD, infoD⟩ := g_dupd_partGP pl sp sp' up tr mapC mono inF sub ops lift obT fT fN tD
    (arrows_static_tda cn mt (n + 1) hDy cDy (hx _ (by simp))).2
    tV sV ok nr na (fun b hb => Nat.le_trans (hMD b hb) (Nat.le_add_left _ _))
  have eS : rS' = rS := Except.ok.inj ((runS _ (Nat.le_add_left _ (K₀' + K₀' + 3 + Kp' + Kl' + K' + Kb' + 11))
    Bool.true).symm.trans (runS₀ _ (Nat.le_add_right _ _) Bool.true))
  have eD : rd' = rd := Except.ok.inj ((runD _ (Nat.le_add_left _ (K₀' + K₀' + 3 + Kp' + Kl' + K' + Kb' + 11))
    Bool.true).symm.trans (runD₀ _ (Nat.le_add_right _ _) Bool.true))
  subst eS eD
  -- The depth of the group covering the updates.
  obtain ⟨hTp, Fj, T, KT, spT, subTp, subA, trTp, trA⟩ := top (Bz + n + 1 + 1) (by omega)
  obtain ⟨KJ', plJ'⟩ := pkL (Bz + n + 1 + 1)
  have br : ∀ {x}, Tp x → TDA Nd L N (Bz + n + 1 + 1) x → ∀ w, GDen Nd L N (Bz + n + 1 + 1) x w ↔ TDen Nd Tp x w :=
    fun tp ta w => (trA ta w).trans (trTp tp w).symm
  have subB : ∀ {x}, TDA Nd L N (n + 1) x → Ty x := fun h => sub (inF (tda_mono (Nat.le_succ _) h))
  have fT' : ∀ {b}, MField (TDA Nd L N (n + 1)) b → MField Ty b := fun fb =>
    OField.mono (ok := MLit (TDA Nd L N (n + 1))) (fun _ h => MLit.mono (E := TDA Nd L N (n + 1)) (E' := Ty)
      (fun _ h => subB h) h) fb
  have tNone : TDA Nd L N (Bz + n + 1 + 1) (.map []) := tda_map descrC_nil hashD_none
  have nNone : ∀ w, ¬GDen Nd L N (Bz + n + 1 + 1) (.map []) w := fun w => gdw_none plJ'.gc w
  -- The static update.
  obtain ⟨Sd, fs, eSt, tSd, sSd, eSd, puS, nS⟩ : ∃ Sd fs, StatGP rS' Sd fs ∧ TDA Nd L N (Bz + n + 1 + 1) Sd ∧
      (∃ S, Sd = .map S ∧ mapLookup S (.atom "dynamic") = none) ∧
      ((fs = .atom "false" ∨ fs = .atom "nil") → ∀ w, ¬GDen Nd L N (Bz + n + 1 + 1) Sd w) ∧
      (Sd = .map [] ∨ ∃ b, MFieldOfKG (.map (rmDyn X)) b ∧ MField (TDA Nd L N (n + 1)) b ∧
        Tp Sd ∧ DPut Ty (TDen Nd Ty) (PutGP Nd Ty b rs neg ds value) Sd) ∧
      ((∀ b, ¬MFieldOfKG (.map (rmDyn X)) b) → fs = .atom "false") := by
    rcases infoS with ⟨rfl, -⟩ | ⟨b, mb, fb, ⟨rfl, -⟩ | ⟨Y, f, rfl, -, hf, pY⟩⟩
    · exact ⟨.map [], .atom "false", Or.inr rfl, tNone, ⟨[], rfl, rfl⟩, fun _ w => nNone w, Or.inl rfl, fun _ => rfl⟩
    · exact ⟨.map [], .atom "false", Or.inl ⟨rfl, rfl, rfl⟩, tNone, ⟨[], rfl, rfl⟩, fun _ w => nNone w, Or.inl rfl, fun _ => rfl⟩
    · have tpY : Tp Y := dput_tp sp up mapC pY
      have tY : TDA Nd L N (Bz + n + 1 + 1) Y := hTp tpY (hx _ (by simp [r2GP]))
      refine ⟨Y, f, Or.inr rfl, tY, dput_shapeGP pY, fun fe w hw => ?_, Or.inr ⟨b, mb, fb, tpY, pY⟩, fun h => absurd mb (h b)⟩
      obtain ⟨-, w', -, hp⟩ := dput_den sp sp' up tr pY w ((br tpY tY w).mp hw)
      rcases hf with rfl | h
      · rcases fe with e | e <;> simp at e
      · exact h w' hp
  -- The dynamic update.
  have dd : rd' = .atom "badmap" ∨ (∀ b, ¬MFieldOfKG Dy b) ∨ ∃ Yd fd, rd' = .tuple #[.map [], .map Yd, .nil, fd] ∧
      TDA Nd L N (Bz + n + 1 + 1) (.map Yd) ∧ mapLookup Yd (.atom "dynamic") = none ∧
      ((fd = .atom "false" ∨ fd = .atom "nil") → ∀ w, ¬GDen Nd L N (Bz + n + 1 + 1) (.map Yd) w) ∧
      ∀ w, GDen Nd L N (Bz + n + 1 + 1) Sd w → GDen Nd L N (Bz + n + 1 + 1) (.map Yd) w := by
    rcases infoD with ⟨-, nb⟩ | ⟨bD, mbD, fbD, ⟨rfl, -⟩ | ⟨Y, f, rfl, -, hf, pY⟩⟩
    · exact Or.inr (Or.inl nb)
    · exact Or.inl rfl
    obtain ⟨Yd, rfl, sYd⟩ := dput_shapeGP pY
    have tpY : Tp (.map Yd) := dput_tp sp up mapC pY
    have tY : TDA Nd L N (Bz + n + 1 + 1) (.map Yd) := hTp tpY (hx _ (by simp [r2GP]))
    refine Or.inr (Or.inr ⟨Yd, f, rfl, tY, sYd, fun fe w hw => ?_, fun w hw => ?_⟩)
    · obtain ⟨-, w', -, hp⟩ := dput_den sp sp' up tr pY w ((br tpY tY w).mp hw)
      rcases hf with rfl | h
      · rcases fe with e | e <;> simp at e
      · exact h w' hp
    · rcases puS with rfl | ⟨bS, mbS, fbS, tpS, pS⟩
      · exact absurd hw (nNone w)
      obtain ⟨hn, w', hw', hp⟩ := dput_den sp sp' up tr pS w ((br tpS tSd w).mp hw)
      have maps : ∀ u, denMF Ty (TDen Nd Ty) bS u = Bool.true → denMF Ty (TDen Nd Ty) bD u = Bool.true := by
        intro u hu
        rcases mbD with ⟨rfl, rfl⟩ | ⟨B, rfl, hbD⟩
        · exact denMF_top _ u
        · rcases mbS with ⟨e, -⟩ | ⟨S', e, hbS⟩
          · cases e
          · cases e
            have subM : TSub Nd Tp (.map (rmDyn X)) (.map B) := fun w hw =>
              (tr (sub (inF tD)) w).mp ((lift tD w).mp (incl w ((lift tS w).mpr
                ((tr (sub (inF tS)) w).mpr hw))))
            exact mfield_sub_of sp sp' up tr hbS hbD (fT' fbS) (fT' fbD) subM u hu
      exact (br tpY tY w).mpr (dput_mem sp' pY hn hw' (put_mono maps (fun _ h => h) ok ok nr (fun _ h => h) hp))
  refine ⟨K₀' + 1 + (K₀' + K₀' + 3 + Kp' + Kl' + K' + Kb' + 11), rs, neg, ds, rS', rd', ok, nr,
    fun m hm => rk' m (by omega), fun m hm => runS₀ m (by omega), fun m hm => runD₀ m (by omega),
    Nd, L, N, Bz + n + 1, Sd, fs, by omega, mt, fun a ma => hx a (List.mem_append_right _ ma), ⟨pkL, lev, tda_mono (by omega) tS, tda_mono (by omega) tD,
      (arrows_static_tda cn mt (n + 1) hDy cDy (hx _ (by simp))).2, tda_mono (by omega) tV,
      eSt, tSd, sSd, eSd, nS, dd⟩⟩

end Elixir.STTDescrProofsTest.Nest
