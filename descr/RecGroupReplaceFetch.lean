module

public import Erlang.program
public import RecGroupDeleteFetch

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Laws reading the results of `tuple_replace_at/3` for any recursive node: the replaced map is fixed at every call
depth (`g_replaceU`), so a second deep invariant covers it, where it is a type of the group of a larger depth holding
the tuples with the element at the index replaced (`g_replace_setup`). -/

/-- What a replacement gives under a second deep invariant covering its result: the packages and levels of the group,
the type `X`, the replaced map `Y` and the value as types of the group of depth `j + 1`, and the tuples of `Y`. -/
structure RepOut (Nd L : List Term) (N : Nat) (X Y : List (Term × Term)) (value : Term) (i j : Nat) : Prop where
  pkL : ∀ d, ∃ K, GPkgL Nd L N d K
  lev : ∀ d M U, ∃ (K Kp Kl Kg Kz : Nat) (Fn Ty Tp Tz : Term → Prop) (F G : Nat → Term → Prop),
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
      ∀ w, TDen Nd Tz x w ↔ GDen Nd L N j x w
  tX : TDA Nd L N (j + 1) (.map X)
  sDX : mapLookup X (.atom "dynamic") = none
  tY : TDA Nd L N (j + 1) (.map Y)
  sDY : mapLookup Y (.atom "dynamic") = none
  tup : ∀ w, GDen Nd L N (j + 1) (.map Y) w → ∃ u, w = gwTup u
  tV : TDA Nd L N j value
  sV : value = .atom "term" ∨ ∃ Z, value = .map Z ∧ mapLookup Z (.atom "dynamic") = none
  only : TOnlyG Nd L N (j + 1) X
  long : ∀ x, GDen Nd L N (j + 1) (.map X) (gwTup x) → i < x.length
  sem : ∀ u, GDen Nd L N (j + 1) (.map Y) (gwTup u) ↔ ∃ x y, GDen Nd L N (j + 1) (.map X) (gwTup x) ∧
    i < x.length ∧ GDen Nd L N (j + 1) value y ∧ u = x.set i y

/-- Replacing an index of the tuples of a static type of a group by a static type: from a bound on, either no call depth
gives a map, or every call depth gives the same map, which a second deep invariant covers. -/
theorem g_replace_setup {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple value : Term} (ct : Canonical tuple) (cv : Canonical value)
    (ht : «arrows_static?/2» tuple (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (i : Nat) :
    ∃ B₀, (∀ m, B₀ ≤ m → ¬∃ Y, Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) tuple (.integer i) value =
        .ok (.map Y)) ∨
      ∃ (Nd L : List Term) (N j : Nat) (X Y : List (Term × Term)), tuple = .map X ∧
        (∀ m, B₀ ≤ m → Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) tuple (.integer i) value =
          .ok (.map Y)) ∧ RepOut Nd L N X Y value i j := by
  -- The replacement, fixed at every call depth by a first deep invariant.
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, pkL₀, lev₀⟩ := group_del_setup cn rn [tuple, value]
  obtain ⟨tT₀, st₀⟩ := arrows_static_tda cn mt₀ (n + 1) ht ct (hx₀ _ (by simp))
  obtain ⟨tV₀, sV⟩ := arrows_static_tda cn mt₀ n hv cv (hx₀ _ (by simp))
  rcases st₀ with rfl | ⟨X, rfl, sD⟩
  · exact ⟨0, Or.inl fun m _ ⟨Y, hY⟩ => by rw [replace_term] at hY; cases hY⟩
  obtain ⟨K₀', pl₀⟩ := pkL₀ (n + 1)
  obtain ⟨M₀, U₀, hM₀⟩ := del_bound pl₀ X
  obtain ⟨K', Kp', Kl', Kg', Kz', Fn', Ty', Tp', Tz', F', G', sp₀, sp₀', up₀, tr₀, mapC₀, mono₀, -, -, inF₀, sub₀,
    ops₀, lift₀, gmono₀, gTy₀, gob₀, gfu₀, tG₀, spZ₀, zU₀, mapZ₀, trZ₀⟩ := lev₀ (n + 1 + 1) M₀ U₀
  obtain ⟨rres, rr⟩ := g_replaceU pl₀ sp₀ sp₀' up₀ tr₀ mapC₀ mono₀ inF₀ sub₀ ops₀ lift₀ gmono₀ gTy₀ gob₀ gfu₀ tG₀
    spZ₀ zU₀ mapZ₀ trZ₀ tT₀ sD i tV₀ sV (fun b hb wb lines r => hM₀ b hb wb _ lines r)
  by_cases hres : ∃ Y₀, rres = .map Y₀
  rotate_left
  · exact ⟨K₀' + K₀' + 3 + Kp' + Kl' + K' + Kg' + Kz' + 5, Or.inl fun m hm ⟨Y, hY⟩ =>
      hres ⟨Y, Except.ok.inj ((rr m hm).symm.trans hY)⟩⟩
  obtain ⟨Y₀, rfl⟩ := hres
  -- A second deep invariant covering the replaced map.
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_del_setupX cn rn [.map X, value, .map Y₀]
  have tX := (arrows_static_tda cn mt (n + 1) ht ct (hx _ (by simp))).1
  have tV := (arrows_static_tda cn mt n hv cv (hx _ (by simp))).1
  obtain ⟨K₁, pl⟩ := pkL (n + 1)
  obtain ⟨M, U, hM⟩ := del_bound pl X
  obtain ⟨K, Kp, Kl, Kg, Kz, Fn, Ty, Tp, Tz, F, G, sp, sp', up, tr, mapC, mono, -, -, inF, sub, ops, lift,
    gmono, gTy, gob, gfu, tG, spZ, zU, mapZ, trZ, Bz, hBz⟩ := lev (n + 1 + 1) M U
  obtain ⟨res, run, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨onlyX, short, r, rfl, tr', sr⟩⟩ :=
    g_replace pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG spZ zU mapZ trZ tX sD i tV sV
      (fun b hb wb lines r => hM b hb wb _ lines r)
      (m := K₀' + K₀' + 3 + Kp' + Kl' + K' + Kg' + Kz' + 5 + (K₁ + K₁ + 3 + Kp + Kl + K + Kg + Kz + 5)) (by omega)
  · rw [rr _ (by omega)] at run; cases run
  · rw [rr _ (by omega)] at run; cases run
  have eY := Except.ok.inj ((rr _ (by omega)).symm.trans run)
  cases eY
  have zY : Tz (.map [(.atom "tuple", r)]) := mapZ ⟨_, rfl, descrC_put descrC_nil tr'⟩
  obtain ⟨tY, sY⟩ := hBz zY (hx _ (by simp)) (Bz + n + 1 + 1) (by omega)
  have upX : ∀ w, GDen Nd L N (n + 1 + 1) (.map X) w ↔ GDen Nd L N (Bz + n + 1 + 1) (.map X) w :=
    gden_up pkL (by omega) tX
  have upV : ∀ w, GDen Nd L N (n + 1) value w ↔ GDen Nd L N (Bz + n + 1 + 1) value w :=
    gden_up pkL (by omega) tV
  have upV' : ∀ w, GDen Nd L N (n + 1 + 1) value w ↔ GDen Nd L N (n + 1) value w :=
    fun w => (gden_up pkL (Nat.le_succ _) tV w).symm
  refine ⟨_, Or.inr ⟨Nd, L, N, Bz + n + 1, X, _, rfl, fun m hm => rr m (by omega), ⟨pkL, lev, tda_mono (by omega) tX,
    sD, tY, by simp [mapLookup], fun w hw => tden_single_tuple spZ ((sY w).mpr hw), tda_mono (by omega) tV, sV,
    ⟨fun w hw => onlyX.1 w ((upX w).mpr hw), let ⟨u, hu⟩ := onlyX.2; ⟨u, (upX _).mp hu⟩⟩,
    fun x hx' => Classical.byContradiction fun h' => short ⟨x, (upX _).mpr hx', by omega⟩, fun u => ?_⟩⟩⟩
  rw [← sY, tden_field spZ mapZ zU trZ (E := G U) id tr' u, sr]
  simp only [upX, upV', upV]


section
variable {Nd L : List Term} {N : Nat} {X Y : List (Term × Term)} {value : Term} {i j : Nat}
  (ro : RepOut Nd L N X Y value i j)
include ro

/-- The replaced map holds only tuples, and some, when the value has values. -/
theorem RepOut.onlyY {y₀ : GW} (hy₀ : GDen Nd L N (j + 1) value y₀) : TOnlyG Nd L N (j + 1) Y := by
  obtain ⟨u₀, hu₀⟩ := ro.only.2
  exact ⟨ro.tup, ⟨_, (ro.sem _).mpr ⟨u₀, y₀, hu₀, ro.long u₀ hu₀, hy₀, rfl⟩⟩⟩

/-- The value has values, when `empty?/1` says so. -/
theorem RepOut.value_ne {m : Nat} {Kf : Nat} (pk : GPkg Nd L N (j + 1) Kf) (hm : Kf ≤ m)
    (hne : Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false")) :
    ∃ y, GDen Nd L N (j + 1) value y := by
  rw [g_empty1 pk (tda_mono (Nat.le_succ _) ro.tV) hm] at hne
  have ne := bp_false.mp (boolAtom_inj (q := Bool.false) (Except.ok.inj hne))
  exact Classical.not_forall_not.mp ne

end

/-- Replacing an index of the tuples of a static type of a group by a non-empty static type and fetching that index
gives the type. -/
theorem g_replace_fetch {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple value : Term} (ct : Canonical tuple) (cv : Canonical value)
    (ht : «arrows_static?/2» tuple (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (i : Nat) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") →
      (∃ Y, Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) tuple (.integer i) value = .ok (.map Y)) →
      ∃ Y e, Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) tuple (.integer i) value = .ok (.map Y) ∧
        Elixir.Module.Types.Descr.«tuple_fetch/2» (D m) (.map Y) (.integer i) = .ok (.tuple #[.atom "false", e]) ∧
        Elixir.Module.Types.Descr.«equal?/2» (D m) e value = .ok (.atom "true") := by
  obtain ⟨B₀, none | ⟨Nd, L, N, j, X, Y, rfl, rr, ro⟩⟩ := g_replace_setup cn rn n ct cv ht hv i
  · exact ⟨B₀, fun m hm _ h => absurd h (none m hm)⟩
  obtain ⟨Kf₀, plf⟩ := ro.pkL j
  obtain ⟨M, hM⟩ := fetch_bound plf Y
  obtain ⟨K, Kp, Kl, -, -, Fn, Ty, Tp, -, F, -, sp, sp', up, tr, mapC, mono, -, -, inF, sub, ops, lift, -⟩ :=
    ro.lev (j + 1) M 0
  have tV : TDA Nd L N (j + 1) value := tda_mono (Nat.le_succ _) ro.tV
  refine ⟨B₀ + Kf₀ + Kf₀ + 3 + Kp + Kl + K + 4, fun m hm hne _ => ?_⟩
  obtain ⟨y₀, hy₀⟩ := ro.value_ne plf.pk (m := m) (by have := plf.pk.gc.hK; omega) hne
  have onlyY := ro.onlyY hy₀
  obtain ⟨u₀, hu₀⟩ := ro.only.2
  have lu₀ := ro.long u₀ hu₀
  obtain ⟨res, run, ⟨rfl, nonly⟩ | ⟨rfl, -, u, hu, len⟩ | ⟨e, rfl, he, -, -, s₁, s₂⟩⟩ :=
    g_fetch plf sp sp' up tr mapC mono inF sub ops lift ro.tY ro.sDY i (fun b hb wb lines r => hM b hb wb _ lines r)
      (m := m) (by omega)
  · exact absurd onlyY nonly
  · obtain ⟨x, y, hx, lx, -, rfl⟩ := (ro.sem u).mp hu
    simp at len; omega
  refine ⟨Y, e, rr m (by omega), run, gT_eq_true sp (sub he) (sub (inF tV)) (by omega) fun y => ?_⟩
  constructor
  · intro hy
    obtain ⟨w, hw, hwy⟩ := (split_getElem (P := fun w => GDen Nd L N (j + 1) (.map Y) (gwTup w))).mp (s₂ y hy)
    obtain ⟨x, y', -, lx, hy', rfl⟩ := (ro.sem w).mp hw
    rw [List.getElem?_set_self lx] at hwy
    cases hwy
    exact (lift tV y).mp hy'
  · intro hy
    obtain ⟨v₁, v₂, len, h⟩ := (split_getElem (P := fun w => GDen Nd L N (j + 1) (.map Y) (gwTup w))).mpr
      ⟨_, (ro.sem _).mpr ⟨u₀, y, hu₀, lu₀, (lift tV y).mpr hy, rfl⟩, List.getElem?_set_self lu₀⟩
    exact s₁ v₁ y v₂ len h

/-- Replacing an index of the tuples of a static type of a group by a non-empty static type and fetching another index
gives what fetching the tuples there gives. -/
theorem g_replace_other {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple value : Term} (ct : Canonical tuple) (cv : Canonical value)
    (ht : «arrows_static?/2» tuple (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (i o : Nat) (ne : o ≠ i) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") →
      (∃ Y, Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) tuple (.integer i) value = .ok (.map Y)) →
      ∃ Y a b, Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) tuple (.integer i) value = .ok (.map Y) ∧
        Elixir.Module.Types.Descr.«tuple_fetch/2» (D m) (.map Y) (.integer o) = .ok a ∧
        Elixir.Module.Types.Descr.«tuple_fetch/2» (D m) tuple (.integer o) = .ok b ∧
        «same_fetch?/2» (D m) a b = .ok (.atom "true") := by
  obtain ⟨B₀, none | ⟨Nd, L, N, j, X, Y, rfl, rr, ro⟩⟩ := g_replace_setup cn rn n ct cv ht hv i
  · exact ⟨B₀, fun m hm _ h => absurd h (none m hm)⟩
  obtain ⟨Kf₀, plf⟩ := ro.pkL j
  obtain ⟨M₁, hM₁⟩ := fetch_bound plf X
  obtain ⟨M₂, hM₂⟩ := fetch_bound plf Y
  obtain ⟨K, Kp, Kl, -, -, Fn, Ty, Tp, -, F, -, sp, sp', up, tr, mapC, mono, -, -, inF, sub, ops, lift, -⟩ :=
    ro.lev (j + 1) (M₁ + M₂) 0
  refine ⟨B₀ + Kf₀ + Kf₀ + 3 + Kp + Kl + K + 4, fun m hm hne _ => ?_⟩
  obtain ⟨y₀, hy₀⟩ := ro.value_ne plf.pk (m := m) (by have := plf.pk.gc.hK; omega) hne
  have onlyY := ro.onlyY hy₀
  have short : ShortG Nd L N (j + 1) Y o ↔ ShortG Nd L N (j + 1) X o := by
    constructor
    · rintro ⟨w, hw, lw⟩
      obtain ⟨x, y, hx, -, -, rfl⟩ := (ro.sem w).mp hw
      exact ⟨x, hx, by simpa using lw⟩
    · rintro ⟨x, hx, lx⟩
      exact ⟨_, (ro.sem _).mpr ⟨x, y₀, hx, ro.long x hx, hy₀, rfl⟩, by simpa using lx⟩
  have el : ∀ y, ElG Nd L N (j + 1) Y o y ↔ ElG Nd L N (j + 1) X o y := by
    intro y
    refine (split_getElem (P := fun w => GDen Nd L N (j + 1) (.map Y) (gwTup w)) (i := o) (y := y)).trans
      (Iff.trans ?_ (split_getElem (P := fun w => GDen Nd L N (j + 1) (.map X) (gwTup w)) (i := o) (y := y)).symm)
    constructor
    · rintro ⟨w, hw, hy⟩
      obtain ⟨x, y', hx, -, -, rfl⟩ := (ro.sem w).mp hw
      exact ⟨x, hx, by rwa [List.getElem?_set_ne (Ne.symm ne)] at hy⟩
    · rintro ⟨x, hx, hy⟩
      exact ⟨_, (ro.sem _).mpr ⟨x, y₀, hx, ro.long x hx, hy₀, rfl⟩, by rwa [List.getElem?_set_ne (Ne.symm ne)]⟩
  obtain ⟨a, b, ra, rb, same⟩ := g_same_fetch plf sp sp' up tr mapC mono inF sub ops lift ro.tY ro.sDY ro.tX ro.sDX
    (fun b hb wb lines r => Nat.le_trans (hM₂ b hb wb _ lines r) (Nat.le_add_left _ _))
    (fun b hb wb lines r => Nat.le_trans (hM₁ b hb wb _ lines r) (Nat.le_add_right _ _))
    o o (m := m) (by omega) ⟨fun _ => ro.only, fun _ => onlyY⟩ (fun _ => short) (fun _ _ y => el y)
  exact ⟨Y, a, b, rr m (by omega), ra, rb, same⟩


/-- Replacing an index of the tuples of a static type of a group by a non-empty static type twice gives the type of the
first replacement. -/
theorem g_replace_idempotent {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple value : Term} (ct : Canonical tuple) (cv : Canonical value)
    (ht : «arrows_static?/2» tuple (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (i : Nat) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") →
      (∃ Y, Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) tuple (.integer i) value = .ok (.map Y)) →
      ∃ Y Y₂, Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) tuple (.integer i) value = .ok (.map Y) ∧
        Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) (.map Y) (.integer i) value = .ok (.map Y₂) ∧
        Elixir.Module.Types.Descr.«equal?/2» (D m) (.map Y₂) (.map Y) = .ok (.atom "true") := by
  obtain ⟨B₀, none | ⟨Nd, L, N, j, X, Y, rfl, rr, ro⟩⟩ := g_replace_setup cn rn n ct cv ht hv i
  · exact ⟨B₀, fun m hm _ h => absurd h (none m hm)⟩
  obtain ⟨K₀, pl⟩ := ro.pkL j
  obtain ⟨M, U, hM⟩ := del_bound pl Y
  obtain ⟨K, Kp, Kl, Kg, Kz, Fn, Ty, Tp, Tz, F, G, sp, sp', up, tr, mapC, mono, -, -, inF, sub, ops, lift,
    gmono, gTy, gob, gfu, tG, spZ, zU, mapZ, trZ, -⟩ := ro.lev (j + 1) M U
  refine ⟨B₀ + K₀ + K₀ + 3 + Kp + Kl + K + Kg + Kz + 5, fun m hm hne _ => ?_⟩
  obtain ⟨y₀, hy₀⟩ := ro.value_ne pl.pk (m := m) (by have := pl.pk.gc.hK; omega) hne
  have onlyY := ro.onlyY hy₀
  obtain ⟨res, run, ⟨rfl, nonly⟩ | ⟨rfl, -, short⟩ | ⟨-, -, r, rfl, tr', sr⟩⟩ :=
    g_replace pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG spZ zU mapZ trZ ro.tY ro.sDY i ro.tV
      ro.sV (fun b hb wb lines r => hM b hb wb _ lines r) (m := m) (by omega)
  · exact absurd onlyY nonly
  · obtain ⟨u, hu, lu⟩ := short
    obtain ⟨x, y, hx, lx, -, rfl⟩ := (ro.sem u).mp hu
    simp at lu; omega
  obtain ⟨zY, sY⟩ := g_top pl sp mono inF sub lift gmono gTy tG zU trZ ro.tY
  have zY₂ : Tz (.map [(.atom "tuple", r)]) := mapZ ⟨_, rfl, descrC_put descrC_nil tr'⟩
  refine ⟨Y, _, rr m (by omega), run, gT_eq_true spZ zY₂ zY (by omega) fun w => ?_⟩
  constructor
  · intro hw
    obtain ⟨u, rfl⟩ := tden_single_tuple spZ hw
    rw [tden_field spZ mapZ zU trZ (E := G U) id tr' u, sr] at hw
    obtain ⟨x', y, hx', lx', hy, rfl⟩ := hw
    obtain ⟨x, y', hx, lx, -, rfl⟩ := (ro.sem x').mp hx'
    exact (sY _).mp ((ro.sem _).mpr ⟨x, y, hx, lx, hy, by simp⟩)
  · intro hw
    have hw := (sY w).mpr hw
    obtain ⟨u, rfl⟩ := ro.tup _ hw
    obtain ⟨x, y, hx, lx, hy, rfl⟩ := (ro.sem u).mp hw
    rw [tden_field spZ mapZ zU trZ (E := G U) id tr' _, sr]
    exact ⟨x.set i y, y, (ro.sem _).mpr ⟨x, y, hx, lx, hy, rfl⟩, by simpa using lx, hy, by simp⟩

end Elixir.STTDescrProofsTest.Nest
