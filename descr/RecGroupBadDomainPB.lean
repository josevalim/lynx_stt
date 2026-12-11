module

public import Erlang.program
public import RecGroupUpdFound
public import RecGroupDelFound
public import RecGroupUpdOld
public import RecGroupDPutOtherPB

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `baddomains?/4` on the errors of `map_update/5` and of deletions, on the static types of a recursive group. The
types of the keys of the kinds other than atoms (`kind_type/1`) are the same at every call depth from a bound on
(`kinds_allPB`); a deep invariant covering them and the types `domain_key_to_descr/1` gives makes them types of the
group holding the values of their kind, so disjointness, `has_baddomain?/2` (`g_bd_misPB`) and `map_get/2`
(`g_get_kindPB`) decide what the errors of missing domains say (`g_bdPB`). -/

/-- A bound for each of the eleven kinds other than atoms bounds them all. -/
theorem fin11_boundPB {P : Fin 11 → Nat → Prop} (h : ∀ kk, ∃ M, P kk M)
    (mono : ∀ kk M M', M ≤ M' → P kk M → P kk M') : ∃ M, ∀ kk, P kk M := by
  obtain ⟨M0, h0⟩ := h 0
  obtain ⟨M1, h1⟩ := h 1
  obtain ⟨M2, h2⟩ := h 2
  obtain ⟨M3, h3⟩ := h 3
  obtain ⟨M4, h4⟩ := h 4
  obtain ⟨M5, h5⟩ := h 5
  obtain ⟨M6, h6⟩ := h 6
  obtain ⟨M7, h7⟩ := h 7
  obtain ⟨M8, h8⟩ := h 8
  obtain ⟨M9, h9⟩ := h 9
  obtain ⟨M10, h10⟩ := h 10
  refine ⟨M0 + M1 + M2 + M3 + M4 + M5 + M6 + M7 + M8 + M9 + M10, fun kk => ?_⟩
  match kk with
  | 0 => exact mono _ _ _ (by omega) h0
  | 1 => exact mono _ _ _ (by omega) h1
  | 2 => exact mono _ _ _ (by omega) h2
  | 3 => exact mono _ _ _ (by omega) h3
  | 4 => exact mono _ _ _ (by omega) h4
  | 5 => exact mono _ _ _ (by omega) h5
  | 6 => exact mono _ _ _ (by omega) h6
  | 7 => exact mono _ _ _ (by omega) h7
  | 8 => exact mono _ _ _ (by omega) h8
  | 9 => exact mono _ _ _ (by omega) h9
  | 10 => exact mono _ _ _ (by omega) h10

/-! The types of the keys of the kinds. -/

theorem kind_type_plainPB (kk : Fin 11) (h5 : kk ≠ 5) (m : Nat) :
    Elixir.STTDescrProofsTest.«kind_type/1» (D (m + 1)) (.atom (domKind kk)) = .ok (.map (dkdFieldsTL kk)) := by
  match kk, h5 with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, h => exact absurd rfl h
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl

theorem kind_type_listPB (m : Nat) : ∃ U,
    Elixir.STTDescrProofsTest.«kind_type/1» (D (m + 1)) (.atom "list") = .ok (.map U) ∧
      ∀ q, mapLookup U q = mapLookup (dkdFieldsTL 5) q := by
  obtain ⟨U, rU, sU⟩ := union_any m [(.atom "bitmap", .integer 4)]
    [(.atom "list", .tuple #[.integer 46675407, .atom "term", .atom "term"])] (by simp [mapLookup])
    (by simp [mapLookup])
    (fun q h => by
      simp only [mapLookup, List.find?_cons, List.find?_nil, equalExact_eq_decide] at h
      by_cases e : compareExact (fuel q (.atom "list")) q (.atom "list") = .eq
      · exact ⟨"list", (compareExact_eq_atom _ _).mp e⟩
      · simp [e] at h)
    (fun q x y hx hy => by
      exfalso
      simp only [mapLookup, List.find?_cons, List.find?_nil, equalExact_eq_decide] at hx hy
      by_cases e : compareExact (fuel q (.atom "list")) q (.atom "list") = .eq
      · have := (compareExact_eq_atom _ _).mp e
        subst this
        simp at hx
      · simp [e] at hy)
  have lk : ∀ q, mapLookup U q = mapLookup (dkdFieldsTL 5) q := by
    intro q
    obtain ⟨s₁, s₂, -⟩ := sU q
    by_cases e : compareExact (fuel q (.atom "list")) q (.atom "list") = .eq
    · have := (compareExact_eq_atom _ _).mp e
      subst this
      rw [s₂ (.tuple #[.integer 46675407, .atom "term", .atom "term"]) (by simp [mapLookup]) (by simp [mapLookup])]
      simp [dkdFieldsTL, dkdTabTL, mapLookup]
    · have hR : mapLookup [(Term.atom "list", Term.tuple #[.integer 46675407, .atom "term", .atom "term"])] q = none := by
        simp [mapLookup, equalExact_eq_decide, e]
      rw [s₁ hR]
      by_cases e' : compareExact (fuel q (.atom "bitmap")) q (.atom "bitmap") = .eq <;>
        simp [dkdFieldsTL, dkdTabTL, mapLookup, equalExact_eq_decide, e, e']
  refine ⟨U, ?_, lk⟩
  simp [Elixir.STTDescrProofsTest.«kind_type/1», Elixir.Module.Types.Descr.«empty_list/0»,
    Elixir.Module.Types.Descr.«term/0», non_empty_list_top, rU]

theorem dkdFields_nePB (kk : Fin 11) {T : List (Term × Term)}
    (lT : ∀ q, mapLookup T q = mapLookup (dkdFieldsTL kk) q) : T ≠ [] := by
  rintro rfl
  match kk with
  | 0 | 1 | 2 | 4 | 7 | 8 | 9 =>
    have := lT (.atom "bitmap"); simp [dkdFieldsTL, dkdTabTL, mapLookup] at this
  | 3 => have := lT (.atom "fun"); simp [dkdFieldsTL, dkdTabTL, mapLookup] at this
  | 5 => have := lT (.atom "list"); simp [dkdFieldsTL, dkdTabTL, mapLookup] at this
  | 6 => have := lT (.atom "map"); simp [dkdFieldsTL, dkdTabTL, mapLookup] at this
  | 10 => have := lT (.atom "tuple"); simp [dkdFieldsTL, dkdTabTL, mapLookup] at this

theorem key_of_kindPB (d : Dispatcher) (k : String) {T : List (Term × Term)}
    (rT : Elixir.STTDescrProofsTest.«kind_type/1» d (.atom k) = .ok (.map T)) (ne : T ≠ []) :
    Elixir.STTDescrProofsTest.«key_type/2» d .nil (Term.list [.atom k]) = .ok (.map T) := by
  simp [Elixir.STTDescrProofsTest.«key_type/2», Elixir.STTDescrProofsTest.«kinds_type/2»,
    Elixir.Module.Types.Descr.«none/0», rT,
    union_none_r _ (show Term.map T ≠ .atom "term" by simp) (map_ne_none ne)]

/-- The type of the keys of a kind other than atoms, and its split, the same at every call depth from a bound on. -/
theorem kind_unifPB (kk : Fin 11) : ∃ (Y : List (Term × Term)) (rsK : List Term) (negK : Term) (dsK : List Term) (B : Nat),
    (∀ m, B ≤ m → Elixir.STTDescrProofsTest.«kind_type/1» (D m) (.atom (domKind kk)) = .ok (.map Y) ∧
      Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) (.map Y) = .ok (splitT rsK negK dsK)) ∧
    SplitOk rsK negK dsK ∧ (∀ κ, SplitKey rsK negK dsK κ ↔ ∃ k' i, κ = .dom k' i ∧ domKind k' = domKind kk) ∧
    (∀ q, mapLookup Y q = mapLookup (dkdFieldsTL kk) q) ∧ (kk ≠ 5 → Y = dkdFieldsTL kk) := by
  obtain ⟨Y, rs, neg, ds, Bk, rK, ok, sk⟩ := key_split_unif [] [.atom (domKind kk)] (by simp)
    (fun d hd => ⟨domKind kk, domKind_mem kk, by simpa using hd⟩)
  have kt : ∀ m, ∃ T, Elixir.STTDescrProofsTest.«kind_type/1» (D (m + 1)) (.atom (domKind kk)) = .ok (.map T) ∧
      (∀ q, mapLookup T q = mapLookup (dkdFieldsTL kk) q) ∧ (kk ≠ 5 → T = dkdFieldsTL kk) := by
    intro m
    by_cases h5 : kk = 5
    · subst h5
      obtain ⟨U, rU, lU⟩ := kind_type_listPB m
      exact ⟨U, rU, lU, fun h => absurd rfl h⟩
    · exact ⟨_, kind_type_plainPB kk h5 m, fun _ => rfl, fun _ => rfl⟩
  have eqY : ∀ m, Bk ≤ m → ∀ T, Elixir.STTDescrProofsTest.«kind_type/1» (D (m + 1)) (.atom (domKind kk)) =
      .ok (.map T) → (∀ q, mapLookup T q = mapLookup (dkdFieldsTL kk) q) → T = Y := by
    intro m hm T rT lT
    have e := (key_of_kindPB _ _ rT (dkdFields_nePB kk lT)).symm.trans (rK (m + 1) (by omega)).1
    simpa using e
  obtain ⟨T₀, rT₀, lT₀, eT₀⟩ := kt Bk
  obtain rfl := eqY Bk (Nat.le_refl _) T₀ rT₀ lT₀
  refine ⟨T₀, rs, neg, ds, Bk + 1, fun m hm => ?_, ok, fun κ => ?_, lT₀, eT₀⟩
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨T, rT, lT, -⟩ := kt m'
    obtain rfl := eqY m' (by omega) T rT lT
    exact ⟨rT, (rK _ (by omega)).2⟩
  · rw [sk]
    cases κ with
    | atom s => simp [KeysOf, Ne.symm (domKind_ne_atom kk)]
    | dom k i => simp [KeysOf]

/-- The types of the keys of all kinds other than atoms, from one bound on: all are the types `domain_key_to_descr/1`
gives, but the list kind's, a type with the same fields. -/
theorem kinds_allPB : ∃ (Yl : List (Term × Term)) (B : Nat), ∀ kk : Fin 11,
    ∃ (Y : List (Term × Term)) (rsK : List Term) (negK : Term) (dsK : List Term),
      (∀ m, B ≤ m → Elixir.STTDescrProofsTest.«kind_type/1» (D m) (.atom (domKind kk)) = .ok (.map Y) ∧
        Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) (.map Y) = .ok (splitT rsK negK dsK)) ∧
      SplitOk rsK negK dsK ∧ (∀ κ, SplitKey rsK negK dsK κ ↔ ∃ k' i, κ = .dom k' i ∧ domKind k' = domKind kk) ∧
      (∀ q, mapLookup Y q = mapLookup (dkdFieldsTL kk) q) ∧ (.map Y = dkdT (domKind kk) ∨ Y = Yl) := by
  obtain ⟨Yl, rsl, negl, dsl, Bl, rl, okl, skl, ll, -⟩ := kind_unifPB 5
  obtain ⟨B, hB⟩ := fin11_boundPB (P := fun kk B => ∃ (Y : List (Term × Term)) (rsK : List Term) (negK : Term)
      (dsK : List Term),
      (∀ m, B ≤ m → Elixir.STTDescrProofsTest.«kind_type/1» (D m) (.atom (domKind kk)) = .ok (.map Y) ∧
        Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) (.map Y) = .ok (splitT rsK negK dsK)) ∧
      SplitOk rsK negK dsK ∧ (∀ κ, SplitKey rsK negK dsK κ ↔ ∃ k' i, κ = .dom k' i ∧ domKind k' = domKind kk) ∧
      (∀ q, mapLookup Y q = mapLookup (dkdFieldsTL kk) q) ∧ (.map Y = dkdT (domKind kk) ∨ Y = Yl))
    (fun kk => by
      by_cases h5 : kk = 5
      · subst h5
        exact ⟨Bl, Yl, rsl, negl, dsl, rl, okl, skl, ll, Or.inr rfl⟩
      · obtain ⟨Y, rsK, negK, dsK, Bk, rK, okK, skK, lK, eK⟩ := kind_unifPB kk
        refine ⟨Bk, Y, rsK, negK, dsK, rK, okK, skK, lK, Or.inl ?_⟩
        rw [eK h5, dkdT_tabTL, dkdTabTL_map])
    (fun kk M M' le ⟨Y, rsK, negK, dsK, r, h⟩ => ⟨Y, rsK, negK, dsK, fun m hm => r m (by omega), h⟩)
  exact ⟨Yl, B, hB⟩

theorem domDescr_dkdTPB {s : String} (hs : s ∈ domainKinds) : domDescr s = dkdT s := by
  obtain ⟨run, -⟩ := dkdT_run (t := .nil) (n := 0) hs
  simp [domDescr, run]

theorem dkdT_atomPB : dkdT "atom" = .map [(.atom "atom", .tuple #[.atom "negation", .map []])] := by
  simp [dkdT, Elixir.Module.Types.Descr.«domain_key_to_descr/1», Elixir.Module.Types.Descr.«atom/0»]

section
variable {Nd L : List Term} {N : Nat}

/-- The types of the keys of a kind are types of the group, under a deep invariant covering them. -/
theorem dkdT_tdaPB (j : Nat) {s : String} (hs : s ∈ domainKinds) (hh : HashD N (· ∈ L) (dkdT s)) :
    TDA Nd L N (j + 1) (dkdT s) :=
  Or.inr ⟨dkdT_mapC funA_top (tda_term j) hs, hh⟩

theorem kindY_tdaPB (j : Nat) (kk : Fin 11) {Y : List (Term × Term)}
    (lY : ∀ q, mapLookup Y q = mapLookup (dkdFieldsTL kk) q) (hh : HashD N (· ∈ L) (.map Y)) :
    TDA Nd L N (j + 1) (.map Y) := by
  obtain ⟨C', eC, sC⟩ := dkdT_mapC (Fn := FunA (TDA Nd L N j)) (E := TDA Nd L N j) funA_top (tda_term j)
    (domKind_mem kk)
  rw [dkdT_tabTL, dkdTabTL_map] at eC
  cases eC
  exact Or.inr ⟨⟨Y, rfl, sC.congr lY⟩, hh⟩

end

/-- `has_baddomain?/2` over the errors of missing domains finds the domain of a kind exactly when it is missing, on the
types of a group. -/
theorem g_bd_misPB {Nd L : List Term} {N d K₀ : Nat} (pk : GPkg Nd L N d K₀) {k : String}
    {Y : List (Term × Term)} (tY : TDA Nd L N d (.map Y)) (sY : ∀ w, GDen Nd L N d (.map Y) w ↔ gvKindKG w.1 = k)
    (tD : ∀ s ∈ domainKinds, TDA Nd L N d (dkdT s))
    (wD : ∀ s ∈ domainKinds, ∃ w, gvKindKG w.1 = s ∧ GDen Nd L N d (dkdT s) w)
    (sDk : ∀ w, GDen Nd L N d (dkdT k) w ↔ gvKindKG w.1 = k) {m : Nat} (hm : K₀ ≤ m) :
    ∀ mis : List Term, (∀ d ∈ mis, ∃ s ∈ domainKinds, d = .atom s) →
      ∃ b : Bool, Elixir.STTDescrProofsTest.«has_baddomain?/2» (D m) (Term.list (mis.map bdErr)) (.map Y) =
        .ok (boolAtom b) ∧ (b = Bool.true ↔ .atom k ∈ mis)
  | [], _ => ⟨Bool.false, by simp [Term.list, Elixir.STTDescrProofsTest.«has_baddomain?/2», boolAtom], by simp⟩
  | d :: mis, h => by
    obtain ⟨b, rb, sb⟩ := g_bd_misPB pk tY sY tD wD sDk hm mis fun d md => h d (List.mem_cons_of_mem _ md)
    obtain ⟨s, hs, rfl⟩ := h d List.mem_cons_self
    have eD := domDescr_dkdTPB hs
    obtain ⟨w, pw, hw⟩ := wD s hs
    by_cases e : s = k
    · subst e
      have s₁ : GSub Nd L N d (dkdT s) (.map Y) := fun v hv => (sY v).mpr ((sDk v).mp hv)
      have s₂ : GSub Nd L N d (.map Y) (dkdT s) := fun v hv => (sDk v).mpr ((sY v).mp hv)
      refine ⟨Bool.true, ?_, by simp⟩
      simp [Term.list, bdErr, eD, Elixir.STTDescrProofsTest.«has_baddomain?/2», g_sub2 pk (tD s hs) tY hm,
        bp_true.mpr s₁, g_sub2 pk tY (tD s hs) hm, bp_true.mpr s₂, boolAtom]
    · have s₁ : ¬GSub Nd L N d (dkdT s) (.map Y) := fun h' => e (pw.symm.trans ((sY w).mp (h' w hw)))
      refine ⟨b, ?_, ?_⟩
      · simp [Term.list, bdErr, eD, Elixir.STTDescrProofsTest.«has_baddomain?/2», g_sub2 pk (tD s hs) tY hm,
          bp_false.mpr s₁, boolAtom] at rb ⊢
        exact rb
      · rw [sb]; simp [Ne.symm e]

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [])
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
include pl sp sp' up tr mapC mono inF sub ops lift

/-- `map_get/2` at the type of the keys of a kind other than atoms, on a static map type of a group holding only maps,
finds nothing exactly when no map holds a key of that kind. -/
theorem g_get_kindPB {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sDX : mapLookup X (.atom "dynamic") = none) (only : MOnlyT Nd Tp X) {b : Term}
    (hb : mapLookup X (.atom "map") = some b) {k : String} {Y : List (Term × Term)} {rsK : List Term} {negK : Term}
    {dsK : List Term} (okK : SplitOk rsK negK dsK)
    (skK : ∀ κ, SplitKey rsK negK dsK κ ↔ ∃ k' i, κ = .dom k' i ∧ domKind k' = k)
    (hM : ∀ b R, mapLookup X (.atom "map") = some b →
      (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) negK b = .ok (Term.list R)) →
      getCost rsK dsK R b ≤ M)
    (fN : ∀ i, F i (.map [])) (nN : ∀ w, ¬TDen Nd Ty (.map []) w)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + 8 ≤ m)
    (rk : Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) (.map Y) = .ok (splitT rsK negK dsK)) :
    ∃ (r g : Term) (e : Bool), Elixir.Module.Types.Descr.«map_get/2» (D m) (.map X) (.map Y) = .ok r ∧
      Elixir.STTDescrProofsTest.«got/1» r = .ok g ∧ Elixir.Module.Types.Descr.«empty?/1» (D m) g = .ok (boolAtom e) ∧
      (e = Bool.true ↔ ¬∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧ HasKind w k) := by
  obtain ⟨r, run, ⟨rfl, nX⟩ | ⟨rfl, -, b', hb', eX⟩ | ⟨T, b', rfl, hT, -, hb', ⟨x₀, hx₀⟩, sT⟩⟩ :=
    g_get pl sp sp' up tr mapC mono inF sub ops lift hX sDX okK hM hm rk
  · exact absurd only nX
  · rw [hb] at hb'
    cases hb'
    have e0 := g_empty1T sp (sub (fN 0)) (m := m) (by omega)
    rw [bp_true.mpr nN] at e0
    refine ⟨_, _, Bool.true, run, by simp [Elixir.STTDescrProofsTest.«got/1», Elixir.Module.Types.Descr.«none/0»],
      e0, ?_⟩
    simp only [true_iff]
    rintro ⟨w, hw, k', i, ek, hi⟩
    exact hi (eX w hw _ ((skK _).mpr ⟨k', i, rfl, ek⟩))
  · rw [hb] at hb'
    cases hb'
    have e1 := g_empty1T sp (sub hT) (m := m) (by omega)
    rw [bp_false.mpr (fun h => h x₀ hx₀)] at e1
    refine ⟨_, _, Bool.false, run, by simp [Elixir.STTDescrProofsTest.«got/1», pure, Except.pure], e1, ?_⟩
    obtain ⟨w, hw, κ, hκ, e⟩ := (sT x₀).mp hx₀
    obtain ⟨k', i, rfl, ek⟩ := (skK _).mp hκ
    exact ⟨fun h => (by cases h), fun h => absurd ⟨w, hw, k', i, ek, by rw [e]; simp⟩ h⟩

/-- `baddomains?/4` holds on errors of missing domains that are the kinds of the key type no map holds, over kinds other
than atoms, on a static map type of a group. -/
theorem g_bdPB {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sDX : mapLookup X (.atom "dynamic") = none) (only : MOnlyT Nd Tp X) {b : Term}
    (hb : mapLookup X (.atom "map") = some b) {key : Term} (tk : TDA Nd L N (n + 1) key) {rs : List Term} {neg : Term}
    {ds : List Term} (ok : SplitOk rs neg ds) (sk : ∀ κ, SplitKey rs neg ds κ ↔ GKeyD Nd L N (n + 1) key κ)
    {extra mis : List Term} (hx : ∀ e ∈ extra, ∃ a, e = .tuple #[.atom "badkey", .atom a])
    (hmisD : ∀ d ∈ mis, d ∈ ds)
    (hmk : ∀ s, Term.atom s ∈ ds → s ≠ "atom" →
      (.atom s ∈ mis ↔ ¬∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧ HasKind w s))
    (fN : ∀ i, F i (.map [])) (nN : ∀ w, ¬TDen Nd Ty (.map []) w)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + 8 ≤ m)
    (kinds : ∀ kk : Fin 11, ∃ (Y : List (Term × Term)) (rsK : List Term) (negK : Term) (dsK : List Term),
      Elixir.STTDescrProofsTest.«kind_type/1» (D m) (.atom (domKind kk)) = .ok (.map Y) ∧
      Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) (.map Y) = .ok (splitT rsK negK dsK) ∧
      SplitOk rsK negK dsK ∧ (∀ κ, SplitKey rsK negK dsK κ ↔ ∃ k' i, κ = .dom k' i ∧ domKind k' = domKind kk) ∧
      TDA Nd L N (n + 1) (.map Y) ∧ (∀ w, GDen Nd L N (n + 1) (.map Y) w ↔ gvKindKG w.1 = domKind kk) ∧
      ∀ b R, mapLookup X (.atom "map") = some b →
        (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) negK b = .ok (Term.list R)) →
        getCost rsK dsK R b ≤ M)
    (tD : ∀ s ∈ domainKinds, TDA Nd L N (n + 1) (dkdT s))
    (wD : ∀ s ∈ domainKinds, ∃ w, gvKindKG w.1 = s ∧ GDen Nd L N (n + 1) (dkdT s) w)
    (sDk : ∀ kk : Fin 11, ∀ w, GDen Nd L N (n + 1) (dkdT (domKind kk)) w ↔ gvKindKG w.1 = domKind kk) :
    ∀ Ls : List String, (∀ k ∈ Ls, k ∈ domainKinds ∧ k ≠ "atom") →
      Elixir.STTDescrProofsTest.«baddomains?/4» (D m) (.map X) key (Term.list (extra ++ mis.map bdErr))
        (Term.list (Ls.map Term.atom)) = .ok (.atom "true")
  | [], _ => by simp [Term.list, Elixir.STTDescrProofsTest.«baddomains?/4»]
  | k :: Ls, hL => by
    have hK := pl.pk.gc.hK
    obtain ⟨hk, ka⟩ := hL k List.mem_cons_self
    have ih := g_bdPB hX sDX only hb tk ok sk hx hmisD hmk fN nN hm kinds tD wD sDk Ls
      fun k' mk => hL k' (List.mem_cons_of_mem _ mk)
    obtain ⟨kk, rfl⟩ := domKind_of hk ka
    obtain ⟨Y, rsK, negK, dsK, rT, rS, okK, skK, tY, sY, hMk⟩ := kinds kk
    obtain ⟨r, g, b₂, rg, gg, eg, sb₂⟩ := g_get_kindPB pl sp sp' up tr mapC mono inF sub ops lift hX sDX only hb okK
      skK hMk fN nN hm rS
    obtain ⟨b₁, rb₁, sb₁⟩ := g_bd_misPB pl.pk tY sY tD wD (sDk kk) (m := m) (by omega) mis fun d md => by
      obtain ⟨s, hs, e⟩ := ok.hds d (hmisD d md); exact ⟨s, hs, e⟩
    rw [← has_bd_keys m (.map Y) extra (mis.map bdErr) hx] at rb₁
    simp only [Term.list, List.map] at ih ⊢
    rw [Elixir.STTDescrProofsTest.«baddomains?/4».eq_def]
    simp only [rT, Lynx.Except.ok_bind, g_disj2 pl.pk tY tk (m := m) (by omega)]
    by_cases dj : ∀ w, GDen Nd L N (n + 1) (.map Y) w → GDen Nd L N (n + 1) key w → False
    · rw [bp_true.mpr dj]; simp [boolAtom, ih]
    · -- The kind is a domain of the key type.
      obtain ⟨w, hwY, hwk⟩ : ∃ w, GDen Nd L N (n + 1) (.map Y) w ∧ GDen Nd L N (n + 1) key w :=
        Classical.byContradiction fun h => dj fun w a b => h ⟨w, a, b⟩
      have kD : Term.atom (domKind kk) ∈ ds := (sk (.dom kk 0)).mpr ⟨w, hwk, (sY w).mp hwY⟩
      have h1 := hmk _ kD (domKind_ne_atom kk)
      have eb : b₁ = b₂ := by
        cases b₁ <;> cases b₂ <;> first | rfl | (exfalso; simp_all)
      subst eb
      rw [bp_false.mpr dj]
      simp [boolAtom, rb₁, rg, gg, eg, Erlang.erlang.«==/2», ih]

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
include pl sp sp' up tr mapC mono inF sub ops lift obT

/-- The named keys of forcing a value, on the lines of a static map type of a group. -/
theorem g_hkL_forcePB {v : Term} (hv : TDA Nd L N n v) (k : Nat) (hk : K₀ + K₀ + 3 + Kp + Kl + K + Kb ≤ k) :
    HkLUG Nd L N n Ty F M k (.tuple #[v, .atom "false"]) "force" := by
  obtain ⟨ob, -, -, -, -⟩ := fetch_base pl sp sp' up tr mapC inF sub (fun i hi => ops [] i hi) lift
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have inB : ∀ {a}, TDA Nd L N n a → F 0 a := fun h => inF (tda_mono (Nat.le_succ n) h)
  have hKB : Kp + 3 ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 := by omega
  have opsB := ob.mopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have dopsB := ob.mdopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have mz : MapEx (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb + 4) := fun fx =>
    let ⟨b, r, e⟩ := mapEx_up sp' up tr subB ob.none hKB opsB dopsB mapC fx
    ⟨b, fun m hm => r m (by omega), e⟩
  have ob' : OptBase (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := ob.mono (by omega)
  have obT' : OptBase Ty GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := obT.mono (by omega)
  have cv : ∀ {x}, MField (TDA Nd L N n) x → ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) x w = denMF Ty (TDen Nd Ty) x w :=
    fun fx w => denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N n) K₀).mono (by omega)) fx w
  have opsA : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => (ops S i hi).restrict id id id (by omega)
  intro lines hl hc bd a
  exact hk_forceUG ob' mz obT' mono sub opsA inB cv (n := k + 6) (by omega) hv lines hl hc bd a

end

/-- The facts on the types of the keys of the kinds `g_bdPB` needs, under a deep invariant covering them. -/
theorem kinds_factsPB {Nd L : List Term} {N n K₀ : Nat} (pk : GPkg Nd L N (n + 1 + 1) K₀)
    {Fn Ty : Term → Prop} {K : Nat} (sp : SPkg Fn Nd Ty nodeExp K)
    (lift : ∀ {x}, TDA Nd L N (n + 1 + 1) x → ∀ w, GDen Nd L N (n + 1 + 1) x w ↔ TDen Nd Ty x w)
    {Yl : List (Term × Term)} (hYl : HashD N (· ∈ L) (.map Yl))
    (hD : ∀ s ∈ domainKinds, HashD N (· ∈ L) (dkdT s)) :
    (∀ s ∈ domainKinds, TDA Nd L N (n + 1 + 1) (dkdT s)) ∧
    (∀ kk : Fin 11, ∀ w, GDen Nd L N (n + 1 + 1) (dkdT (domKind kk)) w ↔ gvKindKG w.1 = domKind kk) ∧
    (∀ s ∈ domainKinds, ∃ w, gvKindKG w.1 = s ∧ GDen Nd L N (n + 1 + 1) (dkdT s) w) ∧
    ∀ (kk : Fin 11) (Y : List (Term × Term)), (∀ q, mapLookup Y q = mapLookup (dkdFieldsTL kk) q) →
      (.map Y = dkdT (domKind kk) ∨ Y = Yl) →
      TDA Nd L N (n + 1 + 1) (.map Y) ∧ ∀ w, GDen Nd L N (n + 1 + 1) (.map Y) w ↔ gvKindKG w.1 = domKind kk := by
  have tD : ∀ s ∈ domainKinds, TDA Nd L N (n + 1 + 1) (dkdT s) := fun s hs => dkdT_tdaPB (n + 1) hs (hD s hs)
  have sDk : ∀ kk : Fin 11, ∀ w, GDen Nd L N (n + 1 + 1) (dkdT (domKind kk)) w ↔ gvKindKG w.1 = domKind kk :=
    fun kk w => by
      rw [lift (tD _ (domKind_mem kk)) w]
      exact ⟨dkdT_kind_invG sp.gc kk w, dkdT_kindG sp.gc kk w⟩
  refine ⟨tD, sDk, fun s hs => ?_, fun kk Y lY eY => ?_⟩
  · rcases domainKinds_casesPB hs with rfl | ⟨kk, rfl⟩
    · refine ⟨⟨.atm (.atom "a"), wf_atm _⟩, rfl, ?_⟩
      rw [dkdT_atomPB]
      exact (gden_atmKG pk (.atom "a")).mpr (by simp [amemV, mapLookup])
    · obtain ⟨w, hw⟩ := kind_witKG kk
      exact ⟨w, hw, (sDk kk w).mpr hw⟩
  · have tY : TDA Nd L N (n + 1 + 1) (.map Y) := by
      rcases eY with e | rfl
      · rw [e]; exact tD _ (domKind_mem kk)
      · exact kindY_tdaPB (n + 1) kk lY hYl
    refine ⟨tY, fun w => ?_⟩
    have e : dkdT (domKind kk) = .map (dkdFieldsTL kk) := by rw [dkdT_tabTL, dkdTabTL_map]
    rw [lift tY w]
    refine Iff.trans ?_ ⟨dkdT_kind_invG sp.gc kk w, dkdT_kindG sp.gc kk w⟩
    rw [e]
    exact gdw_lookup_congr sp.gc lY w

/-- The levels of the get of each kind's keys on a map type are bounded together. -/
theorem kinds_boundPB {Yl : List (Term × Term)} {Bk : Nat}
    (kd : ∀ kk : Fin 11, ∃ (Y : List (Term × Term)) (rsK : List Term) (negK : Term) (dsK : List Term),
      (∀ m, Bk ≤ m → Elixir.STTDescrProofsTest.«kind_type/1» (D m) (.atom (domKind kk)) = .ok (.map Y) ∧
        Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) (.map Y) = .ok (splitT rsK negK dsK)) ∧
      SplitOk rsK negK dsK ∧ (∀ κ, SplitKey rsK negK dsK κ ↔ ∃ k' i, κ = .dom k' i ∧ domKind k' = domKind kk) ∧
      (∀ q, mapLookup Y q = mapLookup (dkdFieldsTL kk) q) ∧ (.map Y = dkdT (domKind kk) ∨ Y = Yl))
    (X : List (Term × Term)) :
    ∃ M, ∀ (kk : Fin 11) (Y : List (Term × Term)) (rsK : List Term) (negK : Term) (dsK : List Term) (B' : Nat),
      (∀ m, B' ≤ m → Elixir.STTDescrProofsTest.«kind_type/1» (D m) (.atom (domKind kk)) = .ok (.map Y) ∧
        Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) (.map Y) = .ok (splitT rsK negK dsK)) →
      ∀ b R, mapLookup X (.atom "map") = some b →
        (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) negK b = .ok (Term.list R)) →
        getCost rsK dsK R b ≤ M :=
  fin11_boundPB (P := fun kk M => ∀ (Y : List (Term × Term)) (rsK : List Term) (negK : Term) (dsK : List Term)
      (B' : Nat),
      (∀ m, B' ≤ m → Elixir.STTDescrProofsTest.«kind_type/1» (D m) (.atom (domKind kk)) = .ok (.map Y) ∧
        Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) (.map Y) = .ok (splitT rsK negK dsK)) →
      ∀ b R, mapLookup X (.atom "map") = some b →
        (∀ m, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) negK b = .ok (Term.list R)) →
        getCost rsK dsK R b ≤ M)
    (fun kk => by
      obtain ⟨Y₀, rs₀, neg₀, ds₀, r₀, -⟩ := kd kk
      obtain ⟨M, hM⟩ := get_bound X rs₀ ds₀ neg₀
      refine ⟨M, fun Y rsK negK dsK B' r b R hb hR => ?_⟩
      have e₁ := (r₀ (Bk + B') (by omega)).1.symm.trans (r (Bk + B') (by omega)).1
      simp only [Except.ok.injEq, Term.map.injEq] at e₁
      subst e₁
      obtain ⟨rfl, rfl, rfl⟩ :=
        splitT_eq (Except.ok.inj ((r₀ (Bk + B') (by omega)).2.symm.trans (r (Bk + B') (by omega)).2))
      exact hM b R hb hR)
    (fun kk M M' le h Y rsK negK dsK B' r b R hb hR => Nat.le_trans (h Y rsK negK dsK B' r b R hb hR) le)

/-- `map_update/5` of a constant at a static key type, on static types with arrows of a group: when it gives maps,
its errors of missing domains are the kinds of the key type no map holds, as `baddomains?/4` checks. -/
theorem g_update_baddomainPB {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map key value : Term} (cm : Canonical map) (ck : Canonical key) (cv : Canonical value)
    (hmp : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hk : «arrows_static?/2» key (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∀ md, Mode md → Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") →
      ∀ T Y e, Elixir.Module.Types.Descr.«map_update/5» (D m) map key value (.atom md) (.atom "true") =
        .ok (.tuple #[T, Y, e]) →
      ∀ Ls : List String, (∀ k ∈ Ls, k ∈ domainKinds ∧ k ≠ "atom") →
        Elixir.STTDescrProofsTest.«baddomains?/4» (D m) map key e (Term.list (Ls.map Term.atom)) =
          .ok (.atom "true") := by
  obtain ⟨Yl, Bk, kd⟩ := kinds_allPB
  obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_put_setup cn rn ([map, key, value, .map Yl] ++ domainKinds.map dkdT)
  obtain ⟨tM, stM⟩ := arrows_static_tda cn mt (n + 1) hmp cm (hx _ (by simp))
  obtain ⟨tK, stK⟩ := arrows_static_tda cn mt n hk ck (hx _ (by simp))
  obtain ⟨tV, svV⟩ := arrows_static_tda cn mt n hv cv (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  obtain ⟨rs, neg, ds, rk, ok, nr, -, sk⟩ := g_key_splitD pl.pk (tda_mono (Nat.le_succ _) tK) stK
    (fun Y e => by subst e; exact static_atom_set hk)
  obtain ⟨rk', rfl⟩ := atoms_of ok.hrs
  obtain ⟨Ds', rfl⟩ := atoms_of fun d md => let ⟨s, _, e⟩ := ok.hds d md; ⟨s, e⟩
  have nr' : ∀ N', neg = .map N' → rk' = [] := fun N' e => by have := nr N' e; cases rk' <;> simp_all
  rcases stM with rfl | ⟨X, rfl, sD⟩
  · refine ⟨K₀ + 1, fun m hm md hmd _ T Y e run => ?_⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hk := rk m' (by omega)
    exfalso
    rcases svV with rfl | ⟨Z, rfl, sZ⟩
    · rcases hmd with rfl | rfl | rfl <;>
        simp [Elixir.Module.Types.Descr.«map_update/5», Lynx.Term.isMember, Erlang.erlang.«is_boolean/1»,
          Erlang.erlang.«=:=/2», hk, Lynx.Term.getMapKeys, Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
    · rcases hmd with rfl | rfl | rfl <;>
        simp [Elixir.Module.Types.Descr.«map_update/5», Lynx.Term.isMember, Erlang.erlang.«is_boolean/1»,
          Erlang.erlang.«=:=/2», hk, getMapKeys_single, sZ, Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
  obtain ⟨M₂, hM₂⟩ := old_boundUG X rk' Ds' neg
  obtain ⟨M₃, hM₃⟩ := kinds_boundPB kd X
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift, obT⟩ :=
    lev (n + 1 + 1) (M₂ + M₃ + 1)
  obtain ⟨tD, sDk, wD, kY⟩ := kinds_factsPB pl.pk sp lift (Yl := Yl) (hx _ (by simp))
    (fun s hs => hx _ (List.mem_append_right _ (List.mem_map_of_mem hs)))
  have tyV : Ty value := sub (inF (tda_mono (Nat.le_succ _) tV))
  refine ⟨Bk + K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 + K₀ + 1, fun m hm md hmd hne T Y e run Ls hLs => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hk' := rk m' (by omega)
  -- The value has values.
  have vne : ∃ x, TDen Nd Ty value x := by
    rw [g_empty1T sp tyV (m := m' + 1) (by omega)] at hne
    by_cases h : ∀ w, ¬TDen Nd Ty value w
    · rw [bp_true.mpr h] at hne; simp [boolAtom] at hne
    · exact Classical.byContradiction fun e => h fun w hw => e ⟨w, hw⟩
  have upd : Elixir.Module.Types.Descr.«map_update/5» (D (m' + 1)) (.map X) key value (.atom md) (.atom "true") =
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D (m' + 1)) (.map X)
        (splitT (rk'.map Term.atom) neg (Ds'.map Term.atom))
        (.tuple #[.tuple #[.atom "constant", .tuple #[value, .atom "false"]], .atom md]) (.atom "true") := by
    unfold Elixir.Module.Types.Descr.«map_update/5»
    rcases svV with rfl | ⟨Z, rfl, sZ⟩
    · rcases hmd with rfl | rfl | rfl <;> simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2»,
        hk', Lynx.Term.getMapKeys]
    · rcases hmd with rfl | rfl | rfl <;> simp [Lynx.Term.isMember, Erlang.erlang.«is_boolean/1», Erlang.erlang.«=:=/2»,
        hk', getMapKeys_single, sZ]
  have hkL : ∀ k, k + 10 = m' + 1 → HkLUG Nd L N (n + 1) Ty F (M₂ + M₃ + 1) k (.tuple #[value, .atom "false"]) md := by
    intro k ek
    rcases hmd with rfl | rfl | rfl
    · exact g_hkL_forcePB pl sp sp' up tr mapC mono inF sub ops lift obT tV k (by omega)
    · exact g_hkL_valUG pl sp sp' up tr mapC mono inF sub ops lift obT tV vne true k (by omega)
    · exact g_hkL_valUG pl sp sp' up tr mapC mono inF sub ops lift obT tV vne false k (by omega)
  rcases g_flag_updateUG pl sp sp' up tr mapC mono inF sub ops lift obT tM sD ok nr' _ hmd
      (fun b R hb hR => by have := hM₂ b R hb hR; omega) (m := m' + 1) (by omega) upd hkL run with
    e₀ | ⟨er, extra, mis, f, b, only, hb, rfl, hres, hx', hmisD, hmk, -⟩
  · cases e₀
  obtain rfl : e = Term.list (extra ++ mis.map bdErr) := by
    rcases hres with ⟨-, e'⟩ | ⟨-, T', Y', e'⟩
    · cases e'
    · simp only [Lynx.Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e'; exact e'.2.2
  refine g_bdPB pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift tM sD only hb
    (tda_mono (Nat.le_succ _) tK) ok sk hx'
    (fun d md => by obtain ⟨s, ms, rfl⟩ := hmisD d md; exact List.mem_map_of_mem ms)
    (fun s hs ha => hmk s (by obtain ⟨s', ms', e⟩ := List.mem_map.mp hs; cases e; exact ms') ha)
    fN (fun w h => obT.den_none w h) (m := m' + 1) (by omega) (fun kk => ?_) tD wD sDk Ls hLs
  obtain ⟨Y, rsK, negK, dsK, r, okK, skK, lK, eK⟩ := kd kk
  obtain ⟨tY, sY⟩ := kY kk Y lK eK
  exact ⟨Y, rsK, negK, dsK, (r _ (by omega)).1, (r _ (by omega)).2, okK, skK, tY, sY,
    fun b R hb hR => by have := hM₃ kk Y rsK negK dsK Bk r b R hb hR; omega⟩

/-- Deleting a static key type from a static type with arrows of a group: when it gives maps, its errors of missing
domains are the kinds of the key type no map holds, as `baddomains?/4` checks. -/
theorem g_delete_baddomainPB {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map key : Term} (cm : Canonical map) (ck : Canonical key)
    (hmp : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hk : «arrows_static?/2» key (.tuple #[.integer n, node]) = .ok (.atom "true")) :
    ∃ B, ∀ m, B ≤ m → ∀ md, Mode md →
      ∀ T Y e, Elixir.Module.Types.Descr.«map_update/5» (D m) map key (.atom "delete") (.atom md) (.atom "true") =
        .ok (.tuple #[T, Y, e]) →
      ∀ Ls : List String, (∀ k ∈ Ls, k ∈ domainKinds ∧ k ≠ "atom") →
        Elixir.STTDescrProofsTest.«baddomains?/4» (D m) map key e (Term.list (Ls.map Term.atom)) =
          .ok (.atom "true") := by
  obtain ⟨Yl, Bk, kd⟩ := kinds_allPB
  obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_put_setup cn rn ([map, key, .map Yl] ++ domainKinds.map dkdT)
  obtain ⟨tM, stM⟩ := arrows_static_tda cn mt (n + 1) hmp cm (hx _ (by simp))
  obtain ⟨tK, stK⟩ := arrows_static_tda cn mt n hk ck (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  obtain ⟨rs, neg, ds, rk, ok, nr, -, sk⟩ := g_key_splitD pl.pk (tda_mono (Nat.le_succ _) tK) stK
    (fun Y e => by subst e; exact static_atom_set hk)
  rcases stM with rfl | ⟨X, rfl, sD⟩
  · refine ⟨K₀ + 1, fun m hm md hmd T Y e run => ?_⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exfalso
    rcases hmd with rfl | rfl | rfl <;>
      simp [Elixir.Module.Types.Descr.«map_update/5», Lynx.Term.isMember, Erlang.erlang.«is_boolean/1»,
        Erlang.erlang.«=:=/2», rk m' (by omega), Elixir.Module.Types.Descr.«map_update_unchecked/4»] at run
  obtain ⟨Md, hMd⟩ := del_boundDG X rs ds neg
  obtain ⟨M₃, hM₃⟩ := kinds_boundPB kd X
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift, obT⟩ :=
    lev (n + 1 + 1) (M₃ + 2 * Md + 1)
  obtain ⟨tD, sDk, wD, kY⟩ := kinds_factsPB pl.pk sp lift (Yl := Yl) (hx _ (by simp))
    (fun s hs => hx _ (List.mem_append_right _ (List.mem_map_of_mem hs)))
  refine ⟨Bk + K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 + K₀ + 1, fun m hm md hmd T Y e run Ls hLs => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hk' := rk m' (by omega)
  rcases g_flagDG pl sp sp' up tr mapC mono inF sub ops lift obT (M := M₃ + 2 * Md + 1) tM sD ok nr hmd
    (fun b R hb hR => by
      have := hMd b R hb hR
      have : sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 ≤ delCostDG rs ds R b := by
        simp only [delCostDG]; omega
      omega) (m := m' + 1) (by omega) hk' run with
    e₀ | ⟨er, extra, mis, f, b, only, hb, rfl, hres, hx', hmisD, hmk, -⟩
  · cases e₀
  obtain rfl : e = Term.list (extra ++ mis.map bdErr) := by
    rcases hres with ⟨-, e'⟩ | ⟨-, T', Y', e'⟩
    · cases e'
    · simp only [Lynx.Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e'; exact e'.2.2
  refine g_bdPB pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift tM sD only hb
    (tda_mono (Nat.le_succ _) tK) ok sk hx' hmisD hmk
    fN (fun w h => obT.den_none w h) (m := m' + 1) (by omega) (fun kk => ?_) tD wD sDk Ls hLs
  obtain ⟨Y, rsK, negK, dsK, r, okK, skK, lK, eK⟩ := kd kk
  obtain ⟨tY, sY⟩ := kY kk Y lK eK
  exact ⟨Y, rsK, negK, dsK, (r _ (by omega)).1, (r _ (by omega)).2, okK, skK, tY, sY,
    fun b R hb hR => by have := hM₃ kk Y rsK negK dsK Bk r b R hb hR; omega⟩

end Elixir.STTDescrProofsTest.Nest
