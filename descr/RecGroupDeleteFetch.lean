module

public import Erlang.program
public import RecGroupDeleteLaws

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Laws reading the results of `tuple_delete_at/2` and `tuple_replace_at/3` for any recursive node. The results are
fixed at every call depth from a bound on (`g_delete`, `g_replace`), so a second deep invariant covers them; there
they are hashed maps over the top union level of the deletion, so types of the group of a larger depth
(`tdFA_tda`), with the same values (`group_del_setup`), where `tuple_fetch/2` and the operations run. -/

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
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, pkL₀, -, lev₀⟩ := group_del_setup cn rn [tuple]
  obtain ⟨tT₀, st₀⟩ := arrows_static_tda cn mt₀ n ht ct (hx₀ _ (by simp))
  rcases st₀ with rfl | ⟨X, rfl, sD⟩
  · refine ⟨0, fun m _ ⟨Z, hZ⟩ => ?_⟩
    rw [Elixir.Module.Types.Descr.«tuple_delete_at/2».eq_def] at hZ
    simp at hZ
  obtain ⟨K₀', pl₀⟩ := pkL₀ n
  obtain ⟨M₀, U₀, hM₀⟩ := del_bound pl₀ X
  obtain ⟨K', Kp', Kl', Kg', Kz', Fn', Ty', Tp', Tz', F', G', sp₀, sp₀', up₀, tr₀, mapC₀, mono₀, -, -, inF₀, sub₀, -,
    ops₀, lift₀, gmono₀, gTy₀, gob₀, gfu₀, tG₀, -, -, -, -⟩ := lev₀ (n + 1) M₀ U₀
  obtain ⟨dres, rd, -⟩ := g_delete pl₀ sp₀ sp₀' up₀ tr₀ mapC₀ mono₀ inF₀ sub₀ ops₀ lift₀ gmono₀ gTy₀ gob₀ gfu₀ tG₀
    tT₀ sD i (fun b hb wb lines r => hM₀ b hb wb _ lines r)
  by_cases hres : ∃ Z₀, dres = .map Z₀
  rotate_left
  · refine ⟨K₀' + K₀' + 3 + Kp' + Kl' + K' + Kg' + 5, fun m hm ⟨Z, hZ⟩ => ?_⟩
    exact absurd ⟨Z, Except.ok.inj ((rd m hm).symm.trans hZ)⟩ hres
  obtain ⟨Z₀, rfl⟩ := hres
  -- A second deep invariant covering the deleted map, and the levels of the deletion.
  obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_del_setup cn rn [.map X, .map Z₀]
  have tX := (arrows_static_tda cn mt n ht ct (hx _ (by simp))).1
  obtain ⟨K₁, pl⟩ := pkL n
  obtain ⟨M, U, hM⟩ := del_bound pl X
  obtain ⟨K, Kp, Kl, Kg, Kz, Fn, Ty, Tp, Tz, F, G, sp, sp', up, tr, mapC, mono, -, -, inF, sub, -, ops, lift,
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
  obtain ⟨Kf, Kpf, Klf, -, -, Fnf, Tyf, Tpf, -, Ff, -, spf, spf', upf, trf, mapCf, monof, -, -, inFf, subf, -, opsf, liftf,
    -⟩ := lev (Bz + n + 1) (M₁ + M₂) 0
  refine ⟨K₀' + K₀' + 3 + Kp' + Kl' + K' + Kg' + 5 + (Kf₀ + Kf₀ + 3 + Kpf + Klf + Kf + 4), fun m hm _ => ?_⟩
  obtain ⟨a, b, ra, rb, same⟩ := g_same_fetch plf spf spf' upf trf mapCf monof inFf subf opsf liftf tZ sDZ tXj sD
    (fun b hb wb lines r => Nat.le_trans (hM₂ b hb wb _ lines r) (Nat.le_add_left _ _))
    (fun b hb wb lines r => Nat.le_trans (hM₁ b hb wb _ lines r) (Nat.le_add_right _ _))
    o (if o < i then o else o + 1) (m := m) (by omega) ⟨fun _ => onlyX', fun _ => onlyZ⟩ (fun _ => shortE)
    (fun _ _ y => el y)
  exact ⟨_, a, b, rd m (by omega), ra, rb, same⟩

end Elixir.STTDescrProofsTest.Nest
