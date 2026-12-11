module

public import Erlang.program
public import RecGroupDPutGet

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_put/3` at a static key type leaves alone the keys the key type does not hold, for any recursive node: the
second deep invariant also covers the key type, where the split selects exactly the keys the key type holds
(`g_dput_setupPK`); fetching an atom the key type does not hold (`g_dput_other_atomPB`) or getting a kind it does not
hold (`g_dput_other_kindPB`) gives the same as before the put. -/

/-- The atom type is a type of the group at every depth above the first. -/
theorem atomT_tdaPB {Nd L : List Term} {N : Nat} (j : Nat) (s : String) : TDA Nd L N (j + 1) (atomT s) := by
  have hA : HashD N (· ∈ L) (atomT s) := by
    unfold atomT
    refine .map _ (fun e me => ?_) (fun e me => ?_) (fun e me i hi => ?_)
    · simp at me; subst me; exact .atom _
    · simp at me; subst me
      refine .tuple _ (fun x mx => ?_) (fun h a b c d e => by simp at e) (fun k x y e => by simp at e)
      simp at mx
      rcases mx with rfl | rfl
      · exact .atom _
      · exact .map _ (fun e me => by simp at me; subst me; exact .atom _)
          (fun e me => by simp at me; subst me; exact .nil) (fun e me i hi => by simp at me; subst me; cases hi)
    · simp at me; subst me; cases hi
  exact single_tdaT (j := j) (Or.inr (Or.inl ⟨rfl, ⟨Bool.true, _, rfl, by simp [Lynx.Sets.elements?]⟩, .atom s,
    by simp [amemV, mapLookup]⟩)) (by unfold atomT at hA; cases hA with | map _ h₁ h₂ _ => exact h₂ (.atom "atom", .tuple #[.atom "union", .map [(.atom s, .nil)]]) (by simp))

/-- Putting at a static key type of a static map type of a group a static type, when the key type does not hold an
atom: if the put holds a map, fetching the atom from it gives what fetching it from the map type gives. -/
theorem g_dput_other_atomPB {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map key value : Term} (ct : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (h : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hk : «arrows_static?/2» key (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (s : String) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«disjoint?/2» (D m) (atomT s) key = .ok (.atom "true") →
      ∃ res, Elixir.Module.Types.Descr.«map_put/3» (D m) map key value = .ok res ∧ (res = .atom "badmap" ∨
      ∃ Y, res = .tuple #[.atom "ok", Y] ∧ (Elixir.Module.Types.Descr.«empty?/1» (D m) Y = .ok (.atom "false") →
      ∃ rX rY, Elixir.Module.Types.Descr.«map_fetch_key/2» (D m) map (.atom s) = .ok rX ∧
        Elixir.Module.Types.Descr.«map_fetch_key/2» (D m) Y (.atom s) = .ok rY ∧
        ((rX = .atom "badkey" ∧ rY = .atom "badkey") ∨ ∃ eX eY, rX = .tuple #[.atom "false", eX] ∧
          rY = .tuple #[.atom "false", eY] ∧ Elixir.Module.Types.Descr.«equal?/2» (D m) eY eX = .ok (.atom "true")))) := by
  obtain ⟨B₀, rs, neg, ds, ok, nr, rk, none | ⟨Nd, L, N, J, X, Y₀, rfl, rr, po, -, tK, sk⟩⟩ :=
    g_dput_setupPK cn rn n ct ck cv h hk hv
  · exact ⟨B₀, fun m hm _ => ⟨_, none m hm, Or.inl rfl⟩⟩
  obtain ⟨Kf₀, plf⟩ := po.pkL J
  obtain ⟨M₁, hM₁⟩ := fetch_key_bound X
  obtain ⟨M₂, hM₂⟩ := fetch_key_bound Y₀
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, -, -, inF, sub, ops, lift, -⟩ :=
    po.lev (J + 1) (M₁ + M₂)
  have subB : ∀ {x}, TDA Nd L N (J + 1) x → Ty x := fun h => sub (inF h)
  refine ⟨B₀ + Kf₀ + Kf₀ + 3 + Kp + Kl + K + 7, fun m hm hdis => ⟨_, rr m (by omega), Or.inr ⟨_, rfl, fun hne => ?_⟩⟩⟩
  -- The atom is not a selected key.
  rw [g_disj2 plf.pk (atomT_tdaPB J s) tK (m := m) (by have := plf.pk.gc.hK; omega)] at hdis
  have disA := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hdis))
  have notA : ¬SplitKey rs neg ds (.atom s) := fun h' =>
    disA _ ((gden_atmKG plf.pk (.atom s)).mpr (by simp [amemV, mapLookup])) ((sk _).mp h')
  -- The put holds maps, and so does the map type.
  obtain ⟨g₀, hg₀⟩ : ∃ w, GDen Nd L N (J + 1) (.map Y₀) w := by
    rw [g_empty1 plf.pk po.tY (m := m) (by have := plf.pk.gc.hK; omega)] at hne
    exact Classical.not_forall_not.mp (bp_false.mp (boolAtom_inj (q := Bool.false) (Except.ok.inj hne)))
  obtain ⟨w₀, hw₀⟩ := maps_of_monly plf sp' up tr subB lift po.tY ⟨po.kY, g₀, hg₀⟩
  have onlyY := monly_of_maps plf sp' up tr subB lift po.tY po.kY ⟨w₀, hw₀⟩
  obtain ⟨u₀, hu₀⟩ := maps_of_monly plf sp' up tr subB lift po.tX po.onlyX
  have onlyX := monly_of_maps plf sp' up tr subB lift po.tX po.onlyX.1 ⟨u₀, hu₀⟩
  obtain ⟨κ₀, hκ₀⟩ := put_selects ((po.sem w₀).mp hw₀)
  obtain ⟨x₀, hx₀⟩ := put_value ((po.sem w₀).mp hw₀)
  have neA : κ₀ ≠ .atom s := fun e => notA (e ▸ hκ₀)
  have toX : ∀ w, MapsG Nd L N J Y₀ w → ∃ w', MapsG Nd L N J X w' ∧ w' (.atom s) = w (.atom s) :=
    fun w hw => put_other_atom ((po.sem w).mp hw) notA
  have toY : ∀ w', MapsG Nd L N J X w' → ∃ w, MapsG Nd L N J Y₀ w ∧ w (.atom s) = w' (.atom s) :=
    fun w' hw' => ⟨_, (po.sem _).mpr (put_witness ok nr hw' hκ₀ hx₀), updK_other (Ne.symm neA) _ _⟩
  have fX := g_fetch_key plf sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift po.tX po.sDX s
    (fun b hb => Nat.le_trans (hM₁ b hb) (Nat.le_add_right _ _)) (m := m) (by omega)
  have fY := g_fetch_key plf sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift po.tY po.sDY s
    (fun b hb => Nat.le_trans (hM₂ b hb) (Nat.le_add_left _ _)) (m := m) (by omega)
  obtain ⟨rX, runX, ⟨rfl, nX⟩ | ⟨rfl, -, bX, hbX, u, hu, ua⟩ | ⟨eX, bX, rfl, heX, -, hbX, sX₁, sX₂⟩⟩ := fX
  · exact absurd onlyX nX
  · obtain ⟨rY, runY, ⟨rfl, nY⟩ | ⟨rfl, -⟩ | ⟨eY, bY, rfl, -, -, hbY, sY₁, -⟩⟩ := fY
    · exact absurd onlyY nY
    · exact ⟨_, _, runX, runY, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨w, hw, wc⟩ := toY u ((mapsG_iff plf lift hbX u).mpr hu)
      obtain ⟨x, wx, -⟩ := sY₁ w ((mapsG_iff plf lift hbY w).mp hw)
      rw [wc, ua] at wx; cases wx
  · obtain ⟨rY, runY, ⟨rfl, nY⟩ | ⟨rfl, -, bY, hbY, u, hu, ua⟩ | ⟨eY, bY, rfl, heY, -, hbY, sY₁, sY₂⟩⟩ := fY
    · exact absurd onlyY nY
    · obtain ⟨w, hw, wc⟩ := toX u ((mapsG_iff plf lift hbY u).mpr hu)
      obtain ⟨x, wx, -⟩ := sX₁ w ((mapsG_iff plf lift hbX w).mp hw)
      rw [wc, ua] at wx; cases wx
    refine ⟨_, _, runX, runY, Or.inr ⟨eX, eY, rfl, rfl,
      gT_eq_true sp (sub heY) (sub heX) (by omega) fun y => ?_⟩⟩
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

/-- The key type of the atom kind: the type of all atoms. -/
theorem key_type_atomPB (d : Dispatcher) :
    Elixir.STTDescrProofsTest.«key_type/2» d .nil (Term.list [.atom "atom"]) =
      .ok (.map [(.atom "atom", .tuple #[.atom "negation", .map []])]) := by
  simp [Elixir.STTDescrProofsTest.«key_type/2», Elixir.STTDescrProofsTest.«kinds_type/2»,
    Elixir.STTDescrProofsTest.«kind_type/1», Elixir.Module.Types.Descr.«atom/0», Elixir.Module.Types.Descr.«none/0»,
    pure, Except.pure,
    union_none_r _ (show Term.map [(.atom "atom", .tuple #[.atom "negation", .map []])] ≠ .atom "term" by simp)
      (map_ne_none (by simp))]

theorem domainKinds_casesPB {s : String} (ms : s ∈ domainKinds) : s = "atom" ∨ ∃ kk : Fin 11, domKind kk = s := by
  simp only [domainKinds, List.mem_cons, List.not_mem_nil, or_false] at ms
  rcases ms with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inr ⟨2, rfl⟩
  · exact Or.inr ⟨3, rfl⟩
  · exact Or.inr ⟨4, rfl⟩
  · exact Or.inr ⟨5, rfl⟩
  · exact Or.inr ⟨6, rfl⟩
  · exact Or.inr ⟨7, rfl⟩
  · exact Or.inr ⟨8, rfl⟩
  · exact Or.inr ⟨9, rfl⟩
  · exact Or.inr ⟨10, rfl⟩

/-- Putting at a static key type of a static map type of a group a static type, when the key type holds no key of a
kind: if the put holds a map, getting the key type of the kind from it gives what getting it from the map type gives. -/
theorem g_dput_other_kindPB {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map key value : Term} (ct : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (h : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hk : «arrows_static?/2» key (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (s : String)
    (ms : s ∈ domainKinds) :
    ∃ B KY, (∀ m, B ≤ m → Elixir.STTDescrProofsTest.«key_type/2» (D m) .nil (Term.list [.atom s]) = .ok KY) ∧
      ∀ m, B ≤ m → Elixir.Module.Types.Descr.«disjoint?/2» (D m) KY key = .ok (.atom "true") →
      ∃ res, Elixir.Module.Types.Descr.«map_put/3» (D m) map key value = .ok res ∧ (res = .atom "badmap" ∨
      ∃ Y, res = .tuple #[.atom "ok", Y] ∧ (Elixir.Module.Types.Descr.«empty?/1» (D m) Y = .ok (.atom "false") →
      ∃ rX rY, Elixir.Module.Types.Descr.«map_get/2» (D m) map KY = .ok rX ∧
        Elixir.Module.Types.Descr.«map_get/2» (D m) Y KY = .ok rY ∧
        ((rX = .atom "error" ∧ rY = .atom "error") ∨ ∃ TX TY, rX = .tuple #[.atom "ok", TX] ∧
          rY = .tuple #[.atom "ok", TY] ∧ Elixir.Module.Types.Descr.«equal?/2» (D m) TY TX = .ok (.atom "true")))) := by
  -- The key type of the kind, and its split, the same at every call depth from a bound on.
  obtain ⟨KYl, rsK, negK, dsK, Bk, rK, okK, skK⟩ := key_split_unif [] [.atom s] (by simp)
    (fun d hd => ⟨s, ms, by simpa using hd⟩)
  have rKt : ∀ m, Bk ≤ m → Elixir.STTDescrProofsTest.«key_type/2» (D m) .nil (Term.list [.atom s]) = .ok (.map KYl) :=
    fun m hm => (rK m hm).1
  obtain ⟨B₀, rs, neg, ds, ok, nr, rk, none | ⟨Nd, L, N, J, X, Y₀, rfl, rr, po, levK, tK, sk⟩⟩ :=
    g_dput_setupPK cn rn n ct ck cv h hk hv
  · exact ⟨B₀ + Bk, _, fun m hm => rKt m (by omega), fun m hm _ => ⟨_, none m (by omega), Or.inl rfl⟩⟩
  obtain ⟨Kf₀, plf⟩ := po.pkL J
  obtain ⟨M₁, hM₁⟩ := get_bound X rsK dsK negK
  obtain ⟨M₂, hM₂⟩ := get_bound Y₀ rsK dsK negK
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, -, -, inF, sub, ops, lift, obT, kY⟩ :=
    levK (J + 1) (M₁ + M₂)
  have subB : ∀ {x}, TDA Nd L N (J + 1) x → Ty x := fun h => sub (inF h)
  have opsM : ∀ i, i < M₁ + M₂ → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [] := fun i hi => ops [] i hi
  -- The disjointness check, exact on the class.
  obtain ⟨sd, rsd, semd⟩ := obT.disj (b := key) (a := .map KYl) (by
      rcases domainKinds_casesPB ms with rfl | ⟨kk, rfl⟩
      · have e := (rKt (Bk + 1) (by omega)).symm.trans (key_type_atomPB _)
        simp only [Except.ok.injEq, Term.map.injEq] at e
        subst e
        have hAx : HashD N (· ∈ L) (.tuple #[.atom "negation", .map []]) := by
          refine .tuple _ (fun x mx => ?_) (fun h a b c d e => by simp at e) (fun k x y e => by simp at e)
          simp at mx
          rcases mx with rfl | rfl
          · exact .atom _
          · exact .map _ (fun e me => by simp at me) (fun e me => by simp at me) (fun e me i hi => by simp at me)
        exact subB (single_tdaT (j := J) (Or.inr (Or.inl ⟨rfl, ⟨Bool.false, [], rfl, by simp [Lynx.Sets.elements?]⟩,
          .atom "a", by simp [amemV, mapLookup]⟩)) hAx)
      · obtain ⟨Y', rY', lY⟩ := kind_key_runTL kk Bk
        have e := (rKt (Bk + 1) (by omega)).symm.trans rY'
        simp only [Except.ok.injEq, Term.map.injEq] at e
        subst e
        exact kY kk _ lY) (subB tK)
  -- No key of the kind is selected by the key type.
  have selK : ∀ m, Kb ≤ m → Elixir.Module.Types.Descr.«disjoint?/2» (D m) (.map KYl) key = .ok (.atom "true") →
      ∀ κ, SplitKey rsK negK dsK κ → ¬GKeyD Nd L N (J + 1) key κ := by
    intro m hm hdis κ hκ hg
    have e := (rsd m hm).symm.trans hdis
    have dj := semd (by cases sd <;> simp_all [boolAtom])
    rw [skK] at hκ
    rcases domainKinds_casesPB ms with rfl | ⟨kk, rfl⟩
    · have e := (rKt (Bk + 1) (by omega)).symm.trans (key_type_atomPB _)
      simp only [Except.ok.injEq, Term.map.injEq] at e
      subst e
      cases κ with
      | atom a =>
        refine dj ⟨.atm (.atom a), wf_atm _⟩ ?_ ((lift tK _).mp hg)
        rw [gdw_map_iff sp.gc]
        simp [gptW, gpoint, mapLookup, dn_atom, amemV]
      | dom k i =>
        simp only [KeysOf, List.mem_singleton, Term.atom.injEq] at hκ
        exact domKind_ne_atom k hκ
    · obtain ⟨Y', rY', lY⟩ := kind_key_runTL kk Bk
      have e := (rKt (Bk + 1) (by omega)).symm.trans rY'
      simp only [Except.ok.injEq, Term.map.injEq] at e
      subst e
      cases κ with
      | atom a =>
        simp only [KeysOf, List.not_mem_nil, false_or, List.mem_singleton, Term.atom.injEq] at hκ
        exact domKind_ne_atom kk hκ.symm
      | dom k i =>
        simp only [KeysOf, List.mem_singleton, Term.atom.injEq] at hκ
        obtain ⟨w, hw, hkw⟩ := hg
        refine dj w ?_ ((lift tK w).mp hw)
        have := dkdT_kindG sp.gc kk w (hkw.trans hκ)
        rw [dkdT_tabTL, dkdTabTL_map] at this
        exact (gdw_lookup_congr sp.gc lY w).mpr this
  refine ⟨B₀ + Bk + Kf₀ + Kf₀ + 3 + Kp + Kl + K + Kb + 8, _, fun m hm => rKt m (by omega),
    fun m hm hdis => ⟨_, rr m (by omega), Or.inr ⟨_, rfl, fun hne => ?_⟩⟩⟩
  have notSel : ∀ κ, SplitKey rsK negK dsK κ → ¬SplitKey rs neg ds κ := fun κ hκ h' =>
    selK m (by omega) hdis κ hκ ((sk κ).mp h')
  -- The put holds maps, and so does the map type.
  obtain ⟨g₀, hg₀⟩ : ∃ w, GDen Nd L N (J + 1) (.map Y₀) w := by
    rw [g_empty1 plf.pk po.tY (m := m) (by have := plf.pk.gc.hK; omega)] at hne
    exact Classical.not_forall_not.mp (bp_false.mp (boolAtom_inj (q := Bool.false) (Except.ok.inj hne)))
  obtain ⟨w₀, hw₀⟩ := maps_of_monly plf sp' up tr subB lift po.tY ⟨po.kY, g₀, hg₀⟩
  have onlyY := monly_of_maps plf sp' up tr subB lift po.tY po.kY ⟨w₀, hw₀⟩
  obtain ⟨u₀, hu₀⟩ := maps_of_monly plf sp' up tr subB lift po.tX po.onlyX
  have onlyX := monly_of_maps plf sp' up tr subB lift po.tX po.onlyX.1 ⟨u₀, hu₀⟩
  obtain ⟨κ₀, hκ₀⟩ := put_selects ((po.sem w₀).mp hw₀)
  obtain ⟨x₀, hx₀⟩ := put_value ((po.sem w₀).mp hw₀)
  -- The values of the kind before and after the put agree.
  have fwd : ∀ w, MapsG Nd L N J Y₀ w → ∀ κ x, SplitKey rsK negK dsK κ → w κ = some x →
      ∃ u κ', MapsG Nd L N J X u ∧ SplitKey rsK negK dsK κ' ∧ u κ' = some x := by
    intro w hw κ x hκ e
    cases κ with
    | atom a =>
      obtain ⟨u, hu, eu⟩ := put_other_atom ((po.sem w).mp hw) (notSel _ hκ)
      exact ⟨u, _, hu, hκ, eu.trans e⟩
    | dom k i =>
      obtain ⟨u, j, hu, eu⟩ := put_other_dom ((po.sem w).mp hw) (notSel _ hκ) e
      exact ⟨u, _, hu, splitKey_dom.mp hκ, eu⟩
  have bwd : ∀ u, MapsG Nd L N J X u → ∀ κ x, SplitKey rsK negK dsK κ → u κ = some x →
      ∃ w κ', MapsG Nd L N J Y₀ w ∧ SplitKey rsK negK dsK κ' ∧ w κ' = some x := by
    intro u hu κ x hκ e
    have ne : κ ≠ κ₀ := fun h => notSel _ hκ (h ▸ hκ₀)
    exact ⟨_, κ, (po.sem _).mpr (put_witness ok nr hu hκ₀ hx₀), hκ, by rw [updK_other ne]; exact e⟩
  have hkK := (rK m (by omega)).2
  obtain ⟨rY, runY, ⟨rfl, nY⟩ | ⟨rfl, -, bY, hbY, eY⟩ | ⟨TY, bY, rfl, hTY, -, hbY, neY, sTY⟩⟩ :=
    g_get plf sp sp' up tr mapC mono inF sub opsM lift po.tY po.sDY okK
      (fun b R hb hR => Nat.le_trans (hM₂ b R hb hR) (Nat.le_add_left _ _)) (m := m) (by omega) hkK
  · exact absurd onlyY nY
  · obtain ⟨rX, runX, ⟨rfl, nX⟩ | ⟨rfl, -, -⟩ | ⟨TX, bX, rfl, -, -, hbX, ⟨x, hx⟩, sTX⟩⟩ :=
      g_get plf sp sp' up tr mapC mono inF sub opsM lift po.tX po.sDX okK
        (fun b R hb hR => Nat.le_trans (hM₁ b R hb hR) (Nat.le_add_right _ _)) (m := m) (by omega) hkK
    · exact absurd onlyX nX
    · exact ⟨_, _, runX, runY, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨u, hu, κ, hκ, e⟩ := (sTX x).mp hx
      obtain ⟨w, κ', hw, hκ', e'⟩ := bwd u ((mapsG_iff plf lift hbX u).mpr hu) κ x hκ e
      rw [eY w ((mapsG_iff plf lift hbY w).mp hw) κ' hκ'] at e'; cases e'
  · obtain ⟨rX, runX, ⟨rfl, nX⟩ | ⟨rfl, -, bX, hbX, eX⟩ | ⟨TX, bX, rfl, hTX, -, hbX, -, sTX⟩⟩ :=
      g_get plf sp sp' up tr mapC mono inF sub opsM lift po.tX po.sDX okK
        (fun b R hb hR => Nat.le_trans (hM₁ b R hb hR) (Nat.le_add_right _ _)) (m := m) (by omega) hkK
    · exact absurd onlyX nX
    · obtain ⟨x, hx⟩ := neY
      obtain ⟨w, hw, κ, hκ, e⟩ := (sTY x).mp hx
      obtain ⟨u, κ', hu, hκ', e'⟩ := fwd w ((mapsG_iff plf lift hbY w).mpr hw) κ x hκ e
      rw [eX u ((mapsG_iff plf lift hbX u).mp hu) κ' hκ'] at e'; cases e'
    · refine ⟨_, _, runX, runY, Or.inr ⟨TX, TY, rfl, rfl, gT_eq_true sp (sub hTY) (sub hTX) (by omega) fun y => ?_⟩⟩
      rw [sTY, sTX]
      constructor
      · rintro ⟨w, hw, κ, hκ, e⟩
        obtain ⟨u, κ', hu, hκ', e'⟩ := fwd w ((mapsG_iff plf lift hbY w).mpr hw) κ y hκ e
        exact ⟨u, (mapsG_iff plf lift hbX u).mp hu, κ', hκ', e'⟩
      · rintro ⟨u, hu, κ, hκ, e⟩
        obtain ⟨w, κ', hw, hκ', e'⟩ := bwd u ((mapsG_iff plf lift hbX u).mpr hu) κ y hκ e
        exact ⟨w, (mapsG_iff plf lift hbY w).mp hw, κ', hκ', e'⟩

end Elixir.STTDescrProofsTest.Nest
