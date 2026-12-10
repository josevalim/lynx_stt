module

public import Erlang.program
public import RecGroupDelete

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The laws of `tuple_delete_at/2` and `tuple_replace_at/3` for any recursive node, over the union levels of
`RecGroupDelete`: the results are maps over the top union level, compared in the class `Tz` of those maps. -/

/-- `tuple_delete_at/2` gives no map on a static type of a group at a negative index. -/
theorem g_delete_neg {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple : Term} (ct : Canonical tuple)
    (h : «arrows_static?/2» tuple (.tuple #[.integer n, node]) = .ok (.atom "true")) {z : Int} (neg : z < 0)
    (d : Dispatcher) : ¬∃ Z, Elixir.Module.Types.Descr.«tuple_delete_at/2» d tuple (.integer z) = .ok (.map Z) := by
  obtain ⟨Nd, L, N, mt, hx, -⟩ := recursive_group_pkgL cn rn [tuple]
  have : ¬0 ≤ z := by omega
  rintro ⟨Z, hZ⟩
  rcases (arrows_static_tda cn mt n h ct (hx _ (by simp))).2 with rfl | ⟨X, rfl, -⟩
  · rw [Elixir.Module.Types.Descr.«tuple_delete_at/2».eq_def] at hZ
    simp at hZ
  · rw [Elixir.Module.Types.Descr.«tuple_delete_at/2».eq_def] at hZ
    simp [Lynx.Except.andAlso, Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2», Int.isGE_compare, this] at hZ

/-! Replacing elements of the tuples of the static types of a group. -/

/-- Maps of a tuple field only hold only tuples. -/
theorem tden_single_tuple {Fn : Term → Prop} {Nd : List Term} {Tz : Term → Prop} {Kz : Nat}
    (spZ : SPkg Fn Nd Tz nodeExp Kz) {x : Term} {w : GW}
    (hw : TDen Nd Tz (.map [(.atom "tuple", x)]) w) : ∃ u, w = gwTup u := by
  by_cases ht : (gptW Tz Nd nodeExp w).1.1 = "tuple"
  · exact gw_tuple ht
  · rw [TDen, gdw_map_iff spZ.gc] at hw
    simp [mapLookup, ht, dn_none] at hw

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

omit sp' up tr mapC ops gob gfu spZ zU mapZ trZ in
/-- The types of a group one depth down lie in the top union level, with the same values. -/
theorem g_top_down {e : Term} (he : TDA Nd L N n e) :
    G U e ∧ ∀ y, GDen Nd L N (n + 1) e y ↔ TDen Nd (G U) e y := by
  have te : Ty e := sub (inF (tda_mono (Nat.le_succ n) he))
  exact ⟨lvl_le gmono (Nat.zero_le _) (gTy te), fun y => (lift_down pl lift he y).trans (tG te y)⟩

omit sp' up tr mapC ops gob gfu spZ mapZ in
/-- The types of a group lie in the class of the maps over the top union level, with the same values. -/
theorem g_top {e : Term} (he : TDA Nd L N (n + 1) e) :
    Tz e ∧ ∀ y, GDen Nd L N (n + 1) e y ↔ TDen Nd Tz e y := by
  have te : Ty e := sub (inF he)
  have ge : G U e := lvl_le gmono (Nat.zero_le _) (gTy te)
  exact ⟨zU ge, fun y => (lift he y).trans ((tG te y).trans (trZ ge y))⟩

/-- `tuple_replace_at/3` on a static map type of a group: `:badtuple` on types not only of tuples, `:badindex` on types
holding a tuple too short, and otherwise the map of the tuples with the element at the index set to a value of the
type, over the top union level. -/
theorem g_replace {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) (i : Nat) {x : Term} (hx : TDA Nd L N n x)
    (sx : x = .atom "term" ∨ ∃ Z, x = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (hM : ∀ b, mapLookup X (.atom "tuple") = some b → Bdd (TLit (TDA Nd L N n)) b → ∀ lines,
      (∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kg + 2 ≤ m →
        Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_with_negations/1» (D m) b = .ok (Term.list lines)) →
      fcost lines ≤ M ∧ dsum lines ≤ U)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kg + Kz + 5 ≤ m) :
    ∃ res, Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) (.map X) (.integer i) x = .ok res ∧
      ((res = .atom "badtuple" ∧ ¬TOnlyG Nd L N (n + 1) X) ∨
        (res = .atom "badindex" ∧ TOnlyG Nd L N (n + 1) X ∧ ShortG Nd L N (n + 1) X i) ∨
        (TOnlyG Nd L N (n + 1) X ∧ ¬ShortG Nd L N (n + 1) X i ∧ ∃ r, res = .map [(.atom "tuple", r)] ∧
          TField (G U) r ∧ ∀ u, denTF (G U) (TDen Nd (G U)) r u = Bool.true ↔
            ∃ x' y, GDen Nd L N (n + 1) (.map X) (gwTup x') ∧ i < x'.length ∧ GDen Nd L N (n + 1) x y ∧
              u = x'.set i y)) := by
  obtain ⟨res, run, ⟨rfl, nonly⟩ | ⟨rfl, onlyX, short⟩ | ⟨onlyX, short, r, rfl, tr', sr⟩⟩ :=
    g_delete pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG hX sD i hM (m := m) (by omega)
  · refine ⟨_, ?_, Or.inl ⟨rfl, nonly⟩⟩
    simp [Elixir.Module.Types.Descr.«tuple_replace_at/3», Lynx.Except.andAlso, Erlang.erlang.«is_integer/1»,
      Erlang.erlang.«>=/2», Int.isGE_compare, run, Lynx.Except.orElse, Erlang.erlang.«is_map/1»,
      Erlang.erlang.«==/2», pure, Except.pure]
  · refine ⟨_, ?_, Or.inr (Or.inl ⟨rfl, onlyX, short⟩)⟩
    simp [Elixir.Module.Types.Descr.«tuple_replace_at/3», Lynx.Except.andAlso, Erlang.erlang.«is_integer/1»,
      Erlang.erlang.«>=/2», Int.isGE_compare, run, Lynx.Except.orElse, Erlang.erlang.«is_map/1»,
      Erlang.erlang.«==/2», pure, Except.pure]
  have long : ∀ u, GDen Nd L N (n + 1) (.map X) (gwTup u) → i < u.length := fun u hu =>
    Classical.byContradiction fun h' => short ⟨u, hu, by omega⟩
  obtain ⟨u₀, hu₀⟩ := onlyX.2
  have ne : ∃ w, denTF (G U) (TDen Nd (G U)) r w = Bool.true :=
    ⟨u₀.take i ++ u₀.drop (i + 1), (sr _).mpr ⟨u₀.take i, u₀[i]'(long u₀ hu₀), u₀.drop (i + 1), rfl,
      by simp; have := long u₀ hu₀; omega, by simpa using hu₀⟩⟩
  have obU : OptBase (G U) GW (TDen Nd (G U)) (Kg + Kz) := (gob U (Nat.le_refl _)).mono (by omega)
  have tzU : TupEx (G U) GW (TDen Nd (G U)) (Kg + Kz + 1) :=
    TupEx.mono (tupEx_up spZ mapZ zU trZ (E := G U) id) (by omega)
  obtain ⟨gx, sxU⟩ := g_top_down pl sp mono inF sub lift gmono gTy tG hx
  obtain ⟨r', rI, tr'', sr'⟩ := insert_single obU tzU tr' ne gx i (fun w hw => by
    obtain ⟨v₁, y, v₂, rfl, l₁, -⟩ := (sr w).mp hw
    simp; omega) (m := m) (by omega)
  refine ⟨_, ?_, Or.inr (Or.inr ⟨onlyX, short, r', rfl, tr'', fun u => ?_⟩)⟩
  · simp [Elixir.Module.Types.Descr.«tuple_replace_at/3», Lynx.Except.andAlso, Erlang.erlang.«is_integer/1»,
      Erlang.erlang.«>=/2», Int.isGE_compare, run, Lynx.Except.orElse, Erlang.erlang.«is_map/1»,
      insert_at_static _ _ _ sx, rI]
  have se := fun w => (sr w).trans (split_erase (P := fun v => GDen Nd L N (n + 1) (.map X) (gwTup v)) (i := i) (w := w))
  rw [sr', ins_insert]
  constructor
  · rintro ⟨w, y, hw, lw, hy, rfl⟩
    obtain ⟨x', hx', lx', rfl⟩ := (se w).mp hw
    exact ⟨x', y, hx', lx', (sxU y).mpr hy, erase_insert lx' y⟩
  · rintro ⟨x', y, hx', lx', hy, rfl⟩
    refine ⟨x'.eraseIdx i, y, (se _).mpr ⟨x', hx', lx', rfl⟩, ?_, (sxU y).mp hy, (erase_insert lx' y).symm⟩
    rw [List.length_eraseIdx]; split <;> omega

end

/-- Deleting an index from the tuples of static types of a group is monotone. -/
theorem g_delete_subtype {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {left right : Term} (cl : Canonical left) (cr : Canonical right)
    (hl : «arrows_static?/2» left (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hr : «arrows_static?/2» right (.tuple #[.integer n, node]) = .ok (.atom "true")) (i : Nat) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«subtype?/2» (D m) left right = .ok (.atom "true") →
      (∃ Z, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) left (.integer i) = .ok (.map Z)) →
      (∃ Z, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) right (.integer i) = .ok (.map Z)) →
      ∃ ZL ZR, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) left (.integer i) = .ok (.map ZL) ∧
        Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) right (.integer i) = .ok (.map ZR) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) (.map ZL) (.map ZR) = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_del_setup cn rn [left, right]
  obtain ⟨tL, stL⟩ := arrows_static_tda cn mt n hl cl (hx _ (by simp))
  obtain ⟨tR, stR⟩ := arrows_static_tda cn mt n hr cr (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL n
  have pk := pl.pk
  rcases stL with rfl | ⟨XL, rfl, sDL⟩
  · refine ⟨0, fun m _ _ ⟨Z, hZ⟩ => ?_⟩
    rw [Elixir.Module.Types.Descr.«tuple_delete_at/2».eq_def] at hZ
    simp at hZ
  rcases stR with rfl | ⟨XR, rfl, sDR⟩
  · refine ⟨0, fun m _ _ _ ⟨Z, hZ⟩ => ?_⟩
    rw [Elixir.Module.Types.Descr.«tuple_delete_at/2».eq_def] at hZ
    simp at hZ
  obtain ⟨ML, UL, hML⟩ := del_bound pl XL
  obtain ⟨MR, UR, hMR⟩ := del_bound pl XR
  obtain ⟨K, Kp, Kl, Kg, Kz, Fn, Ty, Tp, Tz, F, G, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift,
    gmono, gTy, gob, gfu, tG, spZ, zU, mapZ, trZ⟩ := lev (n + 1) (ML + MR) (UL + UR)
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kg + Kz + 5, fun m hm hs ⟨ZL₀, hZL⟩ ⟨ZR₀, hZR⟩ => ?_⟩
  obtain ⟨resL, runL, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨onlyL, shortL, rL, rfl, tL', sL⟩⟩ :=
    g_delete pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG tL sDL i
      (fun b hb wb lines r => let ⟨h₁, h₂⟩ := hML b hb wb _ lines r; ⟨by omega, by omega⟩) (m := m) (by omega)
  · rw [runL] at hZL; cases hZL
  · rw [runL] at hZL; cases hZL
  obtain ⟨resR, runR, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, -, rR, rfl, tR', sR⟩⟩ :=
    g_delete pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG tR sDR i
      (fun b hb wb lines r => let ⟨h₁, h₂⟩ := hMR b hb wb _ lines r; ⟨by omega, by omega⟩) (m := m) (by omega)
  · rw [runR] at hZR; cases hZR
  · rw [runR] at hZR; cases hZR
  rw [g_sub2 pk tL tR (by omega)] at hs
  have hs := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hs))
  have zL : Tz (.map [(.atom "tuple", rL)]) := mapZ ⟨_, rfl, descrC_put descrC_nil tL'⟩
  have zR : Tz (.map [(.atom "tuple", rR)]) := mapZ ⟨_, rfl, descrC_put descrC_nil tR'⟩
  have incl : TSub Nd Tz (.map [(.atom "tuple", rL)]) (.map [(.atom "tuple", rR)]) := by
    intro w hw
    obtain ⟨u, rfl⟩ := tden_single_tuple spZ hw
    rw [tden_field spZ mapZ zU trZ (E := G _) id tL' u, sL] at hw
    rw [tden_field spZ mapZ zU trZ (E := G _) id tR' u, sR]
    obtain ⟨v₁, y, v₂, e, l₁, h⟩ := hw
    exact ⟨v₁, y, v₂, e, l₁, hs _ h⟩
  refine ⟨_, _, runL, runR, ?_⟩
  rw [sub2_eq, g_sub3T spZ zL zR (by omega), bp_true.mpr incl]
  rfl

/-- On a non-empty static type of tuples of a group, deleting an index gives `:badindex` exactly when some tuple is
too short. -/
theorem g_delete_badindex {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple : Term} (ct : Canonical tuple)
    (h : «arrows_static?/2» tuple (.tuple #[.integer n, node]) = .ok (.atom "true")) (i : Nat) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«subtype?/2» (D m) tuple tupTop = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«empty?/1» (D m) tuple = .ok (.atom "false") →
      ∃ (res O : Term) (s : Bool), Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) tuple (.integer i) = .ok res ∧
        Elixir.Module.Types.Descr.«open_tuple/1» (Term.list (List.replicate (i + 1) (.atom "term"))) = .ok O ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) tuple O = .ok (boolAtom s) ∧
        ((res = .atom "badindex" ∧ s = Bool.false) ∨ (s = Bool.true ∧ ∃ Z, res = .map Z)) := by
  obtain ⟨k₁, rot₁, key₁⟩ := open_tuple_run (List.replicate (i + 1) (.atom "term"))
    fun x mx => by rw [List.eq_of_mem_replicate mx]; exact Or.inl rfl
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_del_setup cn rn [tuple, tupTop,
    .map [(.atom "tuple", .tuple #[.integer k₁, .atom "open", Term.list (List.replicate (i + 1) (.atom "term"))])]]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt n h ct (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL n
  have pk := pl.pk
  have tTop : TDA Nd L N (n + 1) tupTop := tda_tupTop (hx _ (by simp))
  have hl₁ : ∀ x ∈ List.replicate (i + 1) (.atom "term"), TDA Nd L N n x := fun x mx => by
    rw [List.eq_of_mem_replicate mx]; exact tda_term n
  have tO₁ := tda_map (descrC_leaf (Fn := FunA (TDA Nd L N n)) (Or.inl rfl) hl₁ key₁) (hx _ (by simp))
  rcases st with rfl | ⟨X, rfl, sD⟩
  · refine ⟨K₀, fun m hm hT _ => ?_⟩
    rw [g_sub2 pk tT tTop hm, bp_false.mpr (not_gsub_term_tupTop pk)] at hT
    simp [boolAtom] at hT
  obtain ⟨M, U, hM⟩ := del_bound pl X
  obtain ⟨K, Kp, Kl, Kg, Kz, Fn, Ty, Tp, Tz, F, G, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift,
    gmono, gTy, gob, gfu, tG, spZ, zU, mapZ, trZ⟩ := lev (n + 1) M U
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kg + 5, fun m hm hT hE => ?_⟩
  rw [g_sub2 pk tT tTop (by omega)] at hT
  have onlyT := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hT))
  rw [g_empty1 pk tT (by omega)] at hE
  have ne := bp_false.mp (boolAtom_inj (q := Bool.false) (Except.ok.inj hE))
  have only : TOnlyG Nd L N (n + 1) X := by
    refine ⟨fun w hw => gw_tuple ((gden_tupTop pk w).mp (onlyT w hw)), ?_⟩
    obtain ⟨w, hw⟩ := Classical.not_forall_not.mp ne
    obtain ⟨u, rfl⟩ := gw_tuple ((gden_tupTop pk w).mp (onlyT w hw))
    exact ⟨u, hw⟩
  have subIff : GSub Nd L N (n + 1) (.map X)
      (.map [(.atom "tuple", .tuple #[.integer k₁, .atom "open", Term.list (List.replicate (i + 1) (.atom "term"))])]) ↔
      ∀ u, GDen Nd L N (n + 1) (.map X) (gwTup u) → i + 1 ≤ u.length := by
    have sem : ∀ u, GDen Nd L N (n + 1) (.map [(.atom "tuple", .tuple #[.integer k₁, .atom "open",
        Term.list (List.replicate (i + 1) (.atom "term"))])]) (gwTup u) ↔ i + 1 ≤ u.length := fun u =>
      ((tden_lit pk.gc (Or.inl rfl) (fun x mx => tda_mono (Nat.le_succ n) (hl₁ x mx)) u).trans
        (by simp only [show ("open" == "closed") = Bool.false from rfl])).trans
        (inT_terms_iff (fun y => (tyBase pk.gc).den_term y) (i + 1) u)
    constructor
    · intro hs u hu; exact (sem u).mp (hs _ hu)
    · intro hs w hw
      obtain ⟨u, rfl⟩ := only.1 w hw
      exact (sem u).mpr (hs u hw)
  have rs := g_sub2 pk tT tO₁ (m := m) (by omega)
  obtain ⟨res, run, ⟨rfl, nonly⟩ | ⟨rfl, -, u, hu, len⟩ | ⟨-, short, r, rfl, -⟩⟩ :=
    g_delete pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG tT sD i
      (fun b hb wb lines r => hM b hb wb _ lines r) (m := m) (by omega)
  · exact absurd only nonly
  · refine ⟨_, _, _, run, rot₁, rs, Or.inl ⟨rfl, bp_false.mpr fun h => ?_⟩⟩
    have := (subIff.mp h) u hu
    omega
  · exact ⟨_, _, _, run, rot₁, rs, Or.inr ⟨bp_true.mpr (subIff.mpr fun u hu =>
      Classical.byContradiction fun h' => short ⟨u, hu, by omega⟩), _, rfl⟩⟩

/-! The laws of `tuple_replace_at/3`, for any recursive node. -/

/-- Replacing an index of the tuples of static types of a group is monotone in the tuples and the values. -/
theorem g_replace_subtype {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {left right small large : Term} (cl : Canonical left) (cr : Canonical right) (cs : Canonical small)
    (cg : Canonical large)
    (hl : «arrows_static?/2» left (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hr : «arrows_static?/2» right (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hs : «arrows_static?/2» small (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hg : «arrows_static?/2» large (.tuple #[.integer n, node]) = .ok (.atom "true")) (i : Nat) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«subtype?/2» (D m) left right = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) small large = .ok (.atom "true") →
      (∃ Y, Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) left (.integer i) small = .ok (.map Y)) →
      (∃ Y, Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) right (.integer i) large = .ok (.map Y)) →
      ∃ YL YR, Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) left (.integer i) small = .ok (.map YL) ∧
        Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) right (.integer i) large = .ok (.map YR) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) (.map YL) (.map YR) = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_del_setup cn rn [left, right, small, large]
  obtain ⟨tL, stL⟩ := arrows_static_tda cn mt (n + 1) hl cl (hx _ (by simp))
  obtain ⟨tR, stR⟩ := arrows_static_tda cn mt (n + 1) hr cr (hx _ (by simp))
  obtain ⟨tS, sS⟩ := arrows_static_tda cn mt n hs cs (hx _ (by simp))
  obtain ⟨tG', sG⟩ := arrows_static_tda cn mt n hg cg (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  have pk := pl.pk
  rcases stL with rfl | ⟨XL, rfl, sDL⟩
  · refine ⟨0, fun m _ _ _ ⟨Y, hY⟩ => ?_⟩
    rw [replace_term] at hY; cases hY
  rcases stR with rfl | ⟨XR, rfl, sDR⟩
  · refine ⟨0, fun m _ _ _ _ ⟨Y, hY⟩ => ?_⟩
    rw [replace_term] at hY; cases hY
  obtain ⟨ML, UL, hML⟩ := del_bound pl XL
  obtain ⟨MR, UR, hMR⟩ := del_bound pl XR
  obtain ⟨K, Kp, Kl, Kg, Kz, Fn, Ty, Tp, Tz, F, G, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift,
    gmono, gTy, gob, gfu, tG, spZ, zU, mapZ, trZ⟩ := lev (n + 1 + 1) (ML + MR) (UL + UR)
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kg + Kz + 5, fun m hm hsub hsv ⟨YL₀, hYL⟩ ⟨YR₀, hYR⟩ => ?_⟩
  obtain ⟨resL, runL, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, -, rL, rfl, tL', sL⟩⟩ :=
    g_replace pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG spZ zU mapZ trZ tL sDL i tS sS
      (fun b hb wb lines r => let ⟨h₁, h₂⟩ := hML b hb wb _ lines r; ⟨by omega, by omega⟩) (m := m) (by omega)
  · rw [runL] at hYL; cases hYL
  · rw [runL] at hYL; cases hYL
  obtain ⟨resR, runR, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, -, rR, rfl, tR', sR⟩⟩ :=
    g_replace pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG spZ zU mapZ trZ tR sDR i tG' sG
      (fun b hb wb lines r => let ⟨h₁, h₂⟩ := hMR b hb wb _ lines r; ⟨by omega, by omega⟩) (m := m) (by omega)
  · rw [runR] at hYR; cases hYR
  · rw [runR] at hYR; cases hYR
  rw [g_sub2 pk tL tR (by omega)] at hsub
  have hsub := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hsub))
  rw [g_sub2 pk (tda_mono (Nat.le_succ _) tS) (tda_mono (Nat.le_succ _) tG') (by omega)] at hsv
  have hsv := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hsv))
  have zL : Tz (.map [(.atom "tuple", rL)]) := mapZ ⟨_, rfl, descrC_put descrC_nil tL'⟩
  have zR : Tz (.map [(.atom "tuple", rR)]) := mapZ ⟨_, rfl, descrC_put descrC_nil tR'⟩
  have incl : TSub Nd Tz (.map [(.atom "tuple", rL)]) (.map [(.atom "tuple", rR)]) := by
    intro w hw
    obtain ⟨u, rfl⟩ := tden_single_tuple spZ hw
    rw [tden_field spZ mapZ zU trZ (E := G _) id tL' u, sL] at hw
    rw [tden_field spZ mapZ zU trZ (E := G _) id tR' u, sR]
    obtain ⟨x', y, hx', lx', hy, e⟩ := hw
    exact ⟨x', y, hsub _ hx', lx', hsv _ hy, e⟩
  refine ⟨_, _, runL, runR, ?_⟩
  rw [sub2_eq, g_sub3T spZ zL zR (by omega), bp_true.mpr incl]
  rfl

/-- On a non-empty static type of tuples of a group, replacing an index gives `:badindex` exactly when some tuple is
too short. -/
theorem g_replace_badindex {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple value : Term} (ct : Canonical tuple) (cv : Canonical value)
    (h : «arrows_static?/2» tuple (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (i : Nat) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«subtype?/2» (D m) tuple tupTop = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«empty?/1» (D m) tuple = .ok (.atom "false") →
      ∃ (res O : Term) (s : Bool), Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) tuple (.integer i) value =
          .ok res ∧
        Elixir.Module.Types.Descr.«open_tuple/1» (Term.list (List.replicate (i + 1) (.atom "term"))) = .ok O ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) tuple O = .ok (boolAtom s) ∧
        ((res = .atom "badindex" ∧ s = Bool.false) ∨ (s = Bool.true ∧ ∃ Z, res = .map Z)) := by
  obtain ⟨k₁, rot₁, key₁⟩ := open_tuple_run (List.replicate (i + 1) (.atom "term"))
    fun x mx => by rw [List.eq_of_mem_replicate mx]; exact Or.inl rfl
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_del_setup cn rn [tuple, value, tupTop,
    .map [(.atom "tuple", .tuple #[.integer k₁, .atom "open", Term.list (List.replicate (i + 1) (.atom "term"))])]]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt (n + 1) h ct (hx _ (by simp))
  obtain ⟨tV, sV⟩ := arrows_static_tda cn mt n hv cv (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  have pk := pl.pk
  have tTop : TDA Nd L N (n + 1 + 1) tupTop := tda_tupTop (hx _ (by simp))
  have hl₁ : ∀ x ∈ List.replicate (i + 1) (.atom "term"), TDA Nd L N (n + 1) x := fun x mx => by
    rw [List.eq_of_mem_replicate mx]; exact tda_term _
  have tO₁ := tda_map (descrC_leaf (Fn := FunA (TDA Nd L N (n + 1))) (Or.inl rfl) hl₁ key₁) (hx _ (by simp))
  rcases st with rfl | ⟨X, rfl, sD⟩
  · refine ⟨K₀, fun m hm hT _ => ?_⟩
    rw [g_sub2 pk tT tTop hm, bp_false.mpr (not_gsub_term_tupTop pk)] at hT
    simp [boolAtom] at hT
  obtain ⟨M, U, hM⟩ := del_bound pl X
  obtain ⟨K, Kp, Kl, Kg, Kz, Fn, Ty, Tp, Tz, F, G, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift,
    gmono, gTy, gob, gfu, tG, spZ, zU, mapZ, trZ⟩ := lev (n + 1 + 1) M U
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kg + Kz + 5, fun m hm hT hE => ?_⟩
  rw [g_sub2 pk tT tTop (by omega)] at hT
  have onlyT := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hT))
  rw [g_empty1 pk tT (by omega)] at hE
  have ne := bp_false.mp (boolAtom_inj (q := Bool.false) (Except.ok.inj hE))
  have only : TOnlyG Nd L N (n + 1 + 1) X := by
    refine ⟨fun w hw => gw_tuple ((gden_tupTop pk w).mp (onlyT w hw)), ?_⟩
    obtain ⟨w, hw⟩ := Classical.not_forall_not.mp ne
    obtain ⟨u, rfl⟩ := gw_tuple ((gden_tupTop pk w).mp (onlyT w hw))
    exact ⟨u, hw⟩
  have subIff : GSub Nd L N (n + 1 + 1) (.map X)
      (.map [(.atom "tuple", .tuple #[.integer k₁, .atom "open", Term.list (List.replicate (i + 1) (.atom "term"))])]) ↔
      ∀ u, GDen Nd L N (n + 1 + 1) (.map X) (gwTup u) → i + 1 ≤ u.length := by
    have sem : ∀ u, GDen Nd L N (n + 1 + 1) (.map [(.atom "tuple", .tuple #[.integer k₁, .atom "open",
        Term.list (List.replicate (i + 1) (.atom "term"))])]) (gwTup u) ↔ i + 1 ≤ u.length := fun u =>
      ((tden_lit pk.gc (Or.inl rfl) (fun x mx => tda_mono (Nat.le_succ _) (hl₁ x mx)) u).trans
        (by simp only [show ("open" == "closed") = Bool.false from rfl])).trans
        (inT_terms_iff (fun y => (tyBase pk.gc).den_term y) (i + 1) u)
    constructor
    · intro hs u hu; exact (sem u).mp (hs _ hu)
    · intro hs w hw
      obtain ⟨u, rfl⟩ := only.1 w hw
      exact (sem u).mpr (hs u hw)
  have rs := g_sub2 pk tT tO₁ (m := m) (by omega)
  obtain ⟨res, run, ⟨rfl, nonly⟩ | ⟨rfl, -, u, hu, len⟩ | ⟨-, short, r, rfl, -⟩⟩ :=
    g_replace pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG spZ zU mapZ trZ tT sD i tV sV
      (fun b hb wb lines r => hM b hb wb _ lines r) (m := m) (by omega)
  · exact absurd only nonly
  · refine ⟨_, _, _, run, rot₁, rs, Or.inl ⟨rfl, bp_false.mpr fun h => ?_⟩⟩
    have := (subIff.mp h) u hu
    omega
  · exact ⟨_, _, _, run, rot₁, rs, Or.inr ⟨bp_true.mpr (subIff.mpr fun u hu =>
      Classical.byContradiction fun h' => short ⟨u, hu, by omega⟩), _, rfl⟩⟩

/-- On a static type of tuples of a group, replacing an index by a value keeps the tuples holding such a value
there. -/
theorem g_replace_hold {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple value : Term} (ct : Canonical tuple) (cv : Canonical value)
    (h : «arrows_static?/2» tuple (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (i : Nat) :
    ∃ B, ∀ m, B ≤ m → (∃ Y, Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) tuple (.integer i) value =
        .ok (.map Y)) →
      ∃ Y O I, Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) tuple (.integer i) value = .ok (.map Y) ∧
        Elixir.Module.Types.Descr.«open_tuple/1» (Term.list (List.replicate i (.atom "term") ++ [value])) = .ok O ∧
        Elixir.Module.Types.Descr.«opt_intersection/2» (D m) tuple O = .ok I ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) I (.map Y) = .ok (.atom "true") := by
  -- The open tuple, fixed by a first hash invariant giving the value's static form.
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, -⟩ := recursive_group_pkgL cn rn [value]
  have sV₀ := (arrows_static_tda cn mt₀ n hv cv (hx₀ _ (by simp))).2
  obtain ⟨k₁, rot₁, key₁⟩ := open_tuple_run (List.replicate i (.atom "term") ++ [value]) fun x mx => by
    rcases List.mem_append.mp mx with mx | mx
    · rw [List.eq_of_mem_replicate mx]; exact Or.inl rfl
    · simp at mx; subst mx
      rcases sV₀ with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_del_setup cn rn [tuple, value,
    .map [(.atom "tuple", .tuple #[.integer k₁, .atom "open", Term.list (List.replicate i (.atom "term") ++ [value])])]]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt (n + 1) h ct (hx _ (by simp))
  obtain ⟨tV, sV⟩ := arrows_static_tda cn mt n hv cv (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  have pk := pl.pk
  have hl₁ : ∀ x ∈ List.replicate i (.atom "term") ++ [value], TDA Nd L N (n + 1) x := fun x mx => by
    rcases List.mem_append.mp mx with mx | mx
    · rw [List.eq_of_mem_replicate mx]; exact tda_term _
    · simp at mx; subst mx; exact tV
  have tO := tda_map (descrC_leaf (Fn := FunA (TDA Nd L N (n + 1))) (Or.inl rfl) hl₁ key₁) (hx _ (by simp))
  rcases st with rfl | ⟨X, rfl, sD⟩
  · refine ⟨0, fun m _ ⟨Y, hY⟩ => ?_⟩
    rw [replace_term] at hY; cases hY
  obtain ⟨M, U, hM⟩ := del_bound pl X
  obtain ⟨K, Kp, Kl, Kg, Kz, Fn, Ty, Tp, Tz, F, G, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift,
    gmono, gTy, gob, gfu, tG, spZ, zU, mapZ, trZ⟩ := lev (n + 1 + 1) (M + 1) U
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kg + Kz + 5, fun m hm ⟨Y₀, hY₀⟩ => ?_⟩
  obtain ⟨res, run, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨only, short, r, rfl, tr', sr⟩⟩ :=
    g_replace pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG spZ zU mapZ trZ tT sD i tV sV
      (fun b hb wb lines r => let ⟨h₁, h₂⟩ := hM b hb wb _ lines r; ⟨by omega, h₂⟩) (m := m) (by omega)
  · rw [run] at hY₀; cases hY₀
  · rw [run] at hY₀; cases hY₀
  have long : ∀ u, GDen Nd L N (n + 1 + 1) (.map X) (gwTup u) → i < u.length := fun u hu =>
    Classical.byContradiction fun h' => short ⟨u, hu, by omega⟩
  -- The intersection with the open tuple.
  obtain ⟨I, hI, rI, sI⟩ := (ops 0 (by omega)).opt_inter (inF tT) (inF tO) (show Kl ≤ m by omega)
  have tyI : Ty I := sub hI
  have zI : Tz I := zU (lvl_le gmono (Nat.zero_le _) (gTy tyI))
  have zY : Tz (.map [(.atom "tuple", r)]) := mapZ ⟨_, rfl, descrC_put descrC_nil tr'⟩
  have incl : TSub Nd Tz I (.map [(.atom "tuple", r)]) := by
    intro w hw
    have hw' : TDen Nd Ty I w := (tG tyI w).mpr ((trZ (lvl_le gmono (Nat.zero_le _) (gTy tyI)) w).mpr hw)
    obtain ⟨hX, hO⟩ := (sI w).mp hw'
    have hX := (lift tT w).mpr hX
    have hO := (lift tO w).mpr hO
    obtain ⟨u, rfl⟩ := only.1 _ hX
    replace hO := (tden_lit pk.gc (Or.inl rfl) (fun x mx => tda_mono (Nat.le_succ _) (hl₁ x mx)) u).mp hO
    rw [show ("open" == "closed") = Bool.false from rfl] at hO
    obtain ⟨v₁, y, v₂, rfl, l₁, hy⟩ := (inT_open_at (fun y => (tyBase pk.gc).den_term y) value i _).mp hO
    rw [tden_field spZ mapZ zU trZ (E := G U) id tr' _, sr]
    refine ⟨v₁ ++ y :: v₂, y, hX, long _ hX, hy, ?_⟩
    rw [← l₁, List.set_append_right _ _ (Nat.le_refl _)]
    simp
  refine ⟨_, _, I, run, rot₁, by simpa [Elixir.Module.Types.Descr.«opt_intersection/2»] using rI, ?_⟩
  rw [sub2_eq, g_sub3T spZ zI zY (by omega), bp_true.mpr incl]
  rfl

/-! Deleting after inserting, for any recursive node. -/

/-- Inserting a non-empty type at an index of the tuples of a static type of a group and deleting that index gives the
type back. -/
theorem g_insert_delete {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple value : Term} (ct : Canonical tuple) (cv : Canonical value)
    (ht : «arrows_static?/2» tuple (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (z : Int) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") →
      (∃ Y, Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) tuple (.integer z) value = .ok (.map Y)) →
      ∃ Y Z, Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) tuple (.integer z) value = .ok (.map Y) ∧
        Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map Y) (.integer z) = .ok (.map Z) ∧
        Elixir.Module.Types.Descr.«equal?/2» (D m) (.map Z) tuple = .ok (.atom "true") := by
  -- The inserted map, fixed at every call depth by a first hash invariant.
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, pk₀⟩ := recursive_group_pkgL cn rn [tuple, value]
  obtain ⟨K₀, pl₀⟩ := pk₀ (n + 1)
  have tl₀ := arrows_static_tda cn mt₀ (n + 1) ht ct (hx₀ _ (by simp))
  have tv₀ := arrows_static_tda cn mt₀ n hv cv (hx₀ _ (by simp))
  rcases tl₀.2 with rfl | ⟨X, rfl, sD⟩
  · refine ⟨0, fun m _ _ ⟨Y, h⟩ => ?_⟩
    rw [insert_at_term] at h; cases h
  by_cases neg : z < 0
  · refine ⟨0, fun m _ _ ⟨Y, h⟩ => ?_⟩
    rw [insert_at_neg _ _ _ neg] at h; cases h
  obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := ⟨z.toNat, by omega⟩
  cases hb : mapLookup X (.atom "tuple") with
  | none =>
    refine ⟨K₀ + K₀ + 6, fun m hm _ ⟨Y, h⟩ => ?_⟩
    rw [insert_at_static _ _ _ tv₀.2] at h
    have := (g_insert_tuple pl₀ tl₀.1 sD tv₀.1 i hm h).1
    rw [hb] at this; cases this
  | some b =>
  have fb : TField (TDA Nd₀ L₀ N₀ (n + 1)) b :=
    fieldC_tuple ((tda_succ_fields pl₀.pk.gc.shape tl₀.1).fields "tuple" b hb)
  obtain ⟨res, rres⟩ := insert_static_okU (den := gdw (TDA Nd₀ L₀ N₀ (n + 1 + 1)) Nd₀ nodeExp) pl₀.obE hb fb tv₀.1 i
  by_cases hres : ∃ Y₀, res = .map Y₀
  rotate_left
  · refine ⟨K₀ + K₀ + 6, fun m hm _ ⟨Y, h⟩ => ?_⟩
    rw [insert_at_static _ _ _ tv₀.2] at h
    obtain ⟨-, -, srun, -⟩ := g_insert_tuple pl₀ tl₀.1 sD tv₀.1 i (by omega) h
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    exact absurd ⟨Y, Except.ok.inj ((rres k (by omega)).symm.trans srun)⟩ hres
  obtain ⟨Y₀, rfl⟩ := hres
  -- A second hash invariant covering the inserted map, and the levels of its deletion.
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_del_setup cn rn [.map X, value, .map Y₀]
  obtain ⟨K₁, pl⟩ := pkL (n + 1)
  have pk := pl.pk
  have tX := (arrows_static_tda cn mt (n + 1) ht ct (hx _ (by simp))).1
  have tV := (arrows_static_tda cn mt n hv cv (hx _ (by simp))).1
  obtain ⟨M, U, hM⟩ := del_bound pl Y₀
  obtain ⟨K, Kp, Kl, Kg, Kz, Fn, Ty, Tp, Tz, F, G, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift,
    gmono, gTy, gob, gfu, tG, spZ, zU, mapZ, trZ⟩ := lev (n + 1 + 1) M U
  have tV' : TDA Nd L N (n + 1 + 1) value := tda_mono (Nat.le_succ _) tV
  refine ⟨K₀ + K₀ + 6 + K₁ + K₁ + 6 + Kp + Kl + K + Kg + Kz + 5, fun m hm hne ⟨Y, h⟩ => ?_⟩
  have h₀ := h
  rw [insert_at_static _ _ _ tv₀.2] at h
  obtain ⟨onlyX, longX⟩ := g_insert_long pl sp sp' up tr mapC mono inF sub ops lift tX sD i (m := m) (by omega) h
  obtain ⟨-, -, srun, b', eY, tb', sb'⟩ := g_insert_tuple pl tX sD tV i (by omega) h
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have eq := Except.ok.inj ((rres k (by omega)).symm.trans srun)
  have eq' : Y = Y₀ := by cases eq; rfl
  subst eq'
  have tY : TDA Nd L N (n + 1 + 1) (.map Y) := by
    have hY := hx (.map Y) (by simp)
    rw [eY] at hY ⊢
    exact tda_map (descrC_put (tda_succ_fields pk.gc.shape tX) tb') hY
  have sDY : mapLookup Y (.atom "dynamic") = none := by
    rw [eY, lookup_put]; simp [sD]
  -- The tuples of the inserted map.
  have ttY : ∀ u, GDen Nd L N (n + 1 + 1) (.map Y) (gwTup u) ↔
      Ins (fun v => GDen Nd L N (n + 1 + 1) (.map X) (gwTup v)) i (GDen Nd L N (n + 1 + 1) value) u := fun u => by
    rw [eY, gden_tup pk (by rw [lookup_put]; simp) tb' u]
    exact sb' u
  -- The value has values.
  rw [g_empty1 pk tV' (by omega)] at hne
  have ne := bp_false.mp (boolAtom_inj (q := Bool.false) (Except.ok.inj hne))
  obtain ⟨y₀, hy₀⟩ := Classical.not_forall_not.mp ne
  obtain ⟨u₀, hu₀⟩ := onlyX.2
  have inY : ∀ u y, GDen Nd L N (n + 1 + 1) (.map X) (gwTup u) → GDen Nd L N (n + 1 + 1) value y →
      GDen Nd L N (n + 1 + 1) (.map Y) (gwTup (u.take i ++ y :: u.drop i)) := fun u y hu hy =>
    (ttY _).mpr ⟨u.take i, y, u.drop i, rfl, by simp; have := longX u hu; omega, hy, by simpa using hu⟩
  have onlyY : TOnlyG Nd L N (n + 1 + 1) Y := by
    refine ⟨fun w hw => ?_, ⟨_, inY u₀ y₀ hu₀ hy₀⟩⟩
    rw [eY, gden_put pk tb'] at hw
    rcases hw with ⟨hX, ne⟩ | ⟨u, rfl, -⟩
    · obtain ⟨u, rfl⟩ := onlyX.1 _ hX
      exact absurd (by rw [gptW_tup]) ne
    · exact ⟨u, rfl⟩
  obtain ⟨res, run, ⟨rfl, nonly⟩ | ⟨rfl, -, u, hu, len⟩ | ⟨-, -, r, rfl, tr', sr⟩⟩ :=
    g_delete pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG tY sDY i
      (fun b hb wb lines r => hM b hb wb _ lines r) (m := k + 3) (by omega)
  · exact absurd onlyY nonly
  · obtain ⟨w₁, y, w₂, rfl, l₁, -, -⟩ := (ttY u).mp hu
    simp at len; omega
  obtain ⟨zX, sX⟩ := g_top pl sp mono inF sub lift gmono gTy tG zU trZ tX
  have zZ : Tz (.map [(.atom "tuple", r)]) := mapZ ⟨_, rfl, descrC_put descrC_nil tr'⟩
  refine ⟨Y, _, h₀, run, gT_eq_true spZ zZ zX (by omega) fun w => ?_⟩
  constructor
  · intro hw
    obtain ⟨u, rfl⟩ := tden_single_tuple spZ hw
    rw [tden_field spZ mapZ zU trZ (E := G U) id tr' u, sr] at hw
    obtain ⟨v₁, y, v₂, rfl, l₁, hYv⟩ := hw
    obtain ⟨w₁, y', w₂, ew, lw, -, hX'⟩ := (ttY _).mp hYv
    obtain ⟨e₁, e₂⟩ := List.append_inj ew (by omega)
    simp only [List.cons.injEq] at e₂
    rw [e₁, e₂.2]
    exact (sX _).mp hX'
  · intro hw
    have hw := (sX w).mpr hw
    obtain ⟨u, rfl⟩ := onlyX.1 _ hw
    have lu := longX u hw
    rw [tden_field spZ mapZ zU trZ (E := G U) id tr' u, sr]
    exact ⟨u.take i, y₀, u.drop i, by simp, by simp; omega, inY u y₀ hw hy₀⟩

/-- On a static type of tuples of a group, deleting an index gives the least type whose tuples with any value inserted
there hold the tuples of the type. -/
theorem g_delete_least {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple other : Term} (ct : Canonical tuple) (co : Canonical other)
    (ht : «arrows_static?/2» tuple (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (ho : «arrows_static?/2» other (.tuple #[.integer n, node]) = .ok (.atom "true")) (i : Nat) :
    ∃ B, ∀ m, B ≤ m → (∃ Z, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) tuple (.integer i) = .ok (.map Z)) →
      (∃ Y, Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) other (.integer i) (.atom "term") = .ok (.map Y) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) tuple (.map Y) = .ok (.atom "true")) →
      ∃ Z, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) tuple (.integer i) = .ok (.map Z) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) (.map Z) other = .ok (.atom "true") := by
  -- The inserted map, fixed at every call depth by a first hash invariant.
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, pk₀⟩ := recursive_group_pkgL cn rn [other]
  obtain ⟨K₀, pl₀⟩ := pk₀ n
  have to₀ := arrows_static_tda cn mt₀ n ho co (hx₀ _ (by simp))
  rcases to₀.2 with rfl | ⟨S, rfl, sDS⟩
  · refine ⟨0, fun m _ _ ⟨Y, h, _⟩ => ?_⟩
    rw [insert_at_term] at h; cases h
  cases hb : mapLookup S (.atom "tuple") with
  | none =>
    refine ⟨K₀ + K₀ + 6, fun m hm _ ⟨Y, h, _⟩ => ?_⟩
    rw [insert_at_static _ _ _ (Or.inl rfl)] at h
    have := (g_insert_tuple pl₀ to₀.1 sDS (tda_term n) i hm h).1
    rw [hb] at this; cases this
  | some b =>
  have fb : TField (TDA Nd₀ L₀ N₀ n) b :=
    fieldC_tuple ((tda_succ_fields pl₀.pk.gc.shape to₀.1).fields "tuple" b hb)
  obtain ⟨res, rres⟩ := insert_static_okU (den := gdw (TDA Nd₀ L₀ N₀ (n + 1)) Nd₀ nodeExp) pl₀.obE hb fb
    (tda_term n) i
  by_cases hres : ∃ Y₀, res = .map Y₀
  rotate_left
  · refine ⟨K₀ + K₀ + 6, fun m hm _ ⟨Y, h, _⟩ => ?_⟩
    rw [insert_at_static _ _ _ (Or.inl rfl)] at h
    obtain ⟨-, -, srun, -⟩ := g_insert_tuple pl₀ to₀.1 sDS (tda_term n) i (by omega) h
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    exact absurd ⟨Y, Except.ok.inj ((rres k (by omega)).symm.trans srun)⟩ hres
  obtain ⟨Y₀, rfl⟩ := hres
  -- A second hash invariant covering the inserted map, and the levels of the deletion.
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_del_setup cn rn [tuple, .map S, .map Y₀]
  obtain ⟨K₁, pl⟩ := pkL n
  have pk := pl.pk
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt n ht ct (hx _ (by simp))
  have tS := (arrows_static_tda cn mt n ho co (hx _ (by simp))).1
  rcases st with rfl | ⟨X, rfl, sD⟩
  · refine ⟨0, fun m _ ⟨Z, hZ⟩ => ?_⟩
    rw [Elixir.Module.Types.Descr.«tuple_delete_at/2».eq_def] at hZ
    simp at hZ
  obtain ⟨M, U, hM⟩ := del_bound pl X
  obtain ⟨K, Kp, Kl, Kg, Kz, Fn, Ty, Tp, Tz, F, G, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift,
    gmono, gTy, gob, gfu, tG, spZ, zU, mapZ, trZ⟩ := lev (n + 1) M U
  refine ⟨K₀ + K₀ + 6 + K₁ + K₁ + 6 + Kp + Kl + K + Kg + Kz + 5, fun m hm ⟨Z₀, hZ₀⟩ ⟨Y, h, hsub⟩ => ?_⟩
  rw [insert_at_static _ _ _ (Or.inl rfl)] at h
  obtain ⟨-, -, srun, b', eY, tb', sb'⟩ := g_insert_tuple pl tS sDS (tda_term n) i (by omega) h
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have eq := Except.ok.inj ((rres k (by omega)).symm.trans srun)
  have eq' : Y = Y₀ := by cases eq; rfl
  subst eq'
  have tY : TDA Nd L N (n + 1) (.map Y) := by
    have hY := hx (.map Y) (by simp)
    rw [eY] at hY ⊢
    exact tda_map (descrC_put (tda_succ_fields pk.gc.shape tS) tb') hY
  have ttY : ∀ u, GDen Nd L N (n + 1) (.map Y) (gwTup u) ↔
      Ins (fun v => GDen Nd L N (n + 1) (.map S) (gwTup v)) i (GDen Nd L N (n + 1) (.atom "term")) u := fun u => by
    rw [eY, gden_tup pk (by rw [lookup_put]; simp) tb' u]
    exact sb' u
  rw [g_sub2 pk tT tY (by omega)] at hsub
  have hsub := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hsub))
  obtain ⟨res, run, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨only, -, r, rfl, tr', sr⟩⟩ :=
    g_delete pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG tT sD i
      (fun b hb wb lines r => hM b hb wb _ lines r) (m := k + 3) (by omega)
  · rw [run] at hZ₀; cases hZ₀
  · rw [run] at hZ₀; cases hZ₀
  obtain ⟨zS, sS⟩ := g_top pl sp mono inF sub lift gmono gTy tG zU trZ tS
  have zZ : Tz (.map [(.atom "tuple", r)]) := mapZ ⟨_, rfl, descrC_put descrC_nil tr'⟩
  have incl : TSub Nd Tz (.map [(.atom "tuple", r)]) (.map S) := by
    intro w hw
    obtain ⟨u, rfl⟩ := tden_single_tuple spZ hw
    rw [tden_field spZ mapZ zU trZ (E := G U) id tr' u, sr] at hw
    obtain ⟨v₁, y, v₂, rfl, l₁, hXv⟩ := hw
    obtain ⟨w₁, y', w₂, ew, lw, -, hS'⟩ := (ttY _).mp (hsub _ hXv)
    obtain ⟨e₁, e₂⟩ := List.append_inj ew (by omega)
    simp only [List.cons.injEq] at e₂
    rw [e₁, e₂.2]
    exact (sS _).mp hS'
  refine ⟨_, run, ?_⟩
  rw [sub2_eq, g_sub3T spZ zZ zS (by omega), bp_true.mpr incl]
  rfl

end Elixir.STTDescrProofsTest.Nest
