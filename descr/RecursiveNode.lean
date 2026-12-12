module

public import Erlang.program
public import RecursiveNodeBase
public import OptUnionNegation
public import ValidTypes

@[expose] public section

namespace Elixir.STTDescrProofsTest
open Lynx Lynx.Term BddProofs

/-! Plain operations compute on the expansion of a node. -/

theorem inter_node_l {nk : Int} {e : Term} (h : NodeAt nk e) (m : Nat) {k : Int}
    (run : Elixir.Module.Types.Descr.«expand_node/1» (D (m + 1)) e = .ok (expN e k)) (b : Term) (hb : b ≠ .atom "term") :
    Elixir.Module.Types.Descr.«bare_intersection/2» (D (m + 1)) e b =
      Elixir.Module.Types.Descr.«bare_intersection/2» (D (m + 1)) (expN e k) b := by
  subst h
  rw [Elixir.Module.Types.Descr.«bare_intersection/2».eq_def, Elixir.Module.Types.Descr.«bare_intersection/2».eq_def]
  cases b
  case atom name =>
    by_cases ht : name = "term"
    · exact absurd (by rw [ht]) hb
    · simp [run, unfold_map, expN]
  all_goals simp [run, unfold_map, expN]


theorem inter_node_r {nk : Int} {e : Term} (h : NodeAt nk e) (m : Nat) {k : Int}
    (run : Elixir.Module.Types.Descr.«expand_node/1» (D (m + 1)) e = .ok (expN e k)) (a : Term) (ha : a ≠ .atom "term") :
    Elixir.Module.Types.Descr.«bare_intersection/2» (D (m + 1)) a e =
      Elixir.Module.Types.Descr.«bare_intersection/2» (D (m + 1)) a (expN e k) := by
  subst h
  rw [Elixir.Module.Types.Descr.«bare_intersection/2».eq_def, Elixir.Module.Types.Descr.«bare_intersection/2».eq_def]
  cases a
  case atom name =>
    by_cases ht : name = "term"
    · exact absurd (by rw [ht]) ha
    · simp [run, unfold_map, expN]
  all_goals simp [run, unfold_map, expN]

theorem sub_node_l {nk : Int} {e : Term} (h : NodeAt nk e) (m : Nat) {k : Int}
    (run : Elixir.Module.Types.Descr.«expand_node/1» (D (m + 1)) e = .ok (expN e k)) (b : Term) :
    Elixir.Module.Types.Descr.«subtype?/2» (D (m + 1)) e b =
      Elixir.Module.Types.Descr.«subtype?/2» (D (m + 1)) (expN e k) b := by
  subst h
  rw [Elixir.Module.Types.Descr.«subtype?/2».eq_def, Elixir.Module.Types.Descr.«subtype?/3».eq_def, Elixir.Module.Types.Descr.«subtype?/2».eq_def, Elixir.Module.Types.Descr.«subtype?/3».eq_def]
  simp [run, unfold_map, expN]

theorem sub_node_r {nk : Int} {e : Term} (h : NodeAt nk e) (m : Nat) {k : Int}
    (run : Elixir.Module.Types.Descr.«expand_node/1» (D (m + 1)) e = .ok (expN e k)) (a : Term) :
    Elixir.Module.Types.Descr.«subtype?/2» (D (m + 1)) a e =
      Elixir.Module.Types.Descr.«subtype?/2» (D (m + 1)) a (expN e k) := by
  subst h
  rw [Elixir.Module.Types.Descr.«subtype?/2».eq_def, Elixir.Module.Types.Descr.«subtype?/3».eq_def, Elixir.Module.Types.Descr.«subtype?/2».eq_def, Elixir.Module.Types.Descr.«subtype?/3».eq_def]
  simp [run, unfold_map, expN]


theorem sub3_node_l {nk : Int} {e : Term} (h : NodeAt nk e) (m : Nat) {k : Int}
    (run : Elixir.Module.Types.Descr.«expand_node/1» (D (m + 1)) e = .ok (expN e k)) (b Sm : Term) :
    Elixir.Module.Types.Descr.«subtype?/3» (D (m + 1)) e b Sm =
      Elixir.Module.Types.Descr.«subtype?/3» (D (m + 1)) (expN e k) b Sm := by
  subst h
  rw [Elixir.Module.Types.Descr.«subtype?/3».eq_def, Elixir.Module.Types.Descr.«subtype?/3».eq_def]
  simp [run, unfold_map, expN]

theorem sub3_node_r {nk : Int} {e : Term} (h : NodeAt nk e) (m : Nat) {k : Int}
    (run : Elixir.Module.Types.Descr.«expand_node/1» (D (m + 1)) e = .ok (expN e k)) (a Sm : Term) :
    Elixir.Module.Types.Descr.«subtype?/3» (D (m + 1)) a e Sm =
      Elixir.Module.Types.Descr.«subtype?/3» (D (m + 1)) a (expN e k) Sm := by
  subst h
  rw [Elixir.Module.Types.Descr.«subtype?/3».eq_def, Elixir.Module.Types.Descr.«subtype?/3».eq_def]
  simp [run, unfold_map, expN]

theorem edsub_node_l {nk : Int} {e : Term} (h : NodeAt nk e) (m : Nat) {k : Int}
    (run : Elixir.Module.Types.Descr.«expand_node/1» (D (m + 1)) e = .ok (expN e k)) (b Sm : Term) :
    Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D (m + 1)) e b Sm =
      Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D (m + 1)) (expN e k) b Sm := by
  subst h
  rw [Elixir.Module.Types.Descr.«empty_difference_subtype?/3».eq_def,
    Elixir.Module.Types.Descr.«empty_difference_subtype?/3».eq_def]
  cases b
  case atom name =>
    by_cases ht : name = "term"
    · subst ht; simp [expN, getMapKeys]
    · simp [ht, run, unfold_map, expN, getMapKeys]
  all_goals simp [run, unfold_map, expN, getMapKeys]

theorem edsub_node_r {nk : Int} {e : Term} (h : NodeAt nk e) (m : Nat) {k : Int}
    (run : Elixir.Module.Types.Descr.«expand_node/1» (D (m + 1)) e = .ok (expN e k)) (a Sm : Term) :
    Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D (m + 1)) a e Sm =
      Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D (m + 1)) a (expN e k) Sm := by
  subst h
  rw [Elixir.Module.Types.Descr.«empty_difference_subtype?/3».eq_def,
    Elixir.Module.Types.Descr.«empty_difference_subtype?/3».eq_def]
  simp [run, unfold_map, expN, getMapKeys]

theorem node_ne_none {nk : Int} {e : Term} (h : NodeAt nk e) : Term.compare (Term.fuel e (.map [])) e (.map []) ≠ .eq := by
  subst h
  rw [Term.compare_step]; simp [Compare.compareStep]

theorem map_ne_none {B : List (Term × Term)} (ne : B ≠ []) : Term.compare (Term.fuel (Term.map B) (.map [])) (Term.map B) (.map []) ≠ .eq := by
  obtain ⟨e, xs, rfl⟩ : ∃ e xs, B = e :: xs := by
    cases B with
    | nil => exact absurd rfl ne
    | cons e xs => exact ⟨e, xs, rfl⟩
  have pos : ∀ (l : List (Term × Term)) (p : Term × Term),
      (Compare.mapViewInsert (fun a b => compareExact (fuel a b) a b) p l).length ≠ 0 := by
    intro l p
    cases l with
    | nil => simp [Compare.mapViewInsert]
    | cons q l => simp only [Compare.mapViewInsert]; split <;> simp
  intro h
  rw [Term.compare_step] at h
  simp [Compare.compareStep, Compare.compareMapViews, Compare.mapView] at h
  have h1 := h.1
  simp only [Compare.compareOn] at h1
  have := pos (Compare.mapView (fun a b => Term.compareExact (Term.fuel a b) a b) xs) e
  have z : (Compare.mapViewInsert (fun a b => compareExact (fuel a b) a b) e (Compare.mapView (fun a b => compareExact (fuel a b) a b) xs)).length = 0 := by
    simpa [Nat.compare_eq_eq] using h1
  exact this z


theorem expN_ne_none (e : Term) (k : Int) : Term.compare (Term.fuel (expN e k) (.map [])) (expN e k) (.map []) ≠ .eq :=
  map_ne_none (by simp)

theorem diff_node_r {nk : Int} {e : Term} (h : NodeAt nk e) (m : Nat) {k : Int}
    (run : Elixir.Module.Types.Descr.«expand_node/1» (D (m + 1)) e = .ok (expN e k)) (a : Term) :
    Elixir.Module.Types.Descr.«bare_difference/2» (D (m + 1)) a e =
      Elixir.Module.Types.Descr.«bare_difference/2» (D (m + 1)) a (expN e k) := by
  have ne := node_ne_none h
  have ne' := expN_ne_none e k
  subst h
  rw [Elixir.Module.Types.Descr.«bare_difference/2».eq_def, Elixir.Module.Types.Descr.«bare_difference/2».eq_def]
  simp [Erlang.erlang.«==/2», unfold_map, expN, *]

theorem upper_expN (d : Dispatcher) (e : Term) (k : Int) :
    Elixir.Module.Types.Descr.«upper_bound/1» d (expN e k) = .ok (expN e k) := by
  unfold Elixir.Module.Types.Descr.«upper_bound/1»
  simp [expN, getMapKeys_single, mapLookup]

theorem getMapKeys_tuple (ks : List Term) (xs : Array Term) : getMapKeys ks (.tuple xs) = [] := rfl

theorem disj_node_l {nk : Int} {e : Term} (h : NodeAt nk e) (m : Nat) {k : Int}
    (run : Elixir.Module.Types.Descr.«expand_node/1» (D (m + 1)) e = .ok (expN e k)) (b : Term) (hb : b ≠ .atom "term")
    (sb : ∀ X, b = .map X → mapLookup X (.atom "dynamic") = none) :
    Elixir.Module.Types.Descr.«disjoint?/2» (D (m + 1)) e b =
      Elixir.Module.Types.Descr.«disjoint?/2» (D (m + 1)) (expN e k) b := by
  subst h
  have ue := upper_expN (D (m + 1)) (.tuple #[.integer nk, varT, envT]) k
  simp only [expN] at ue
  rw [Elixir.Module.Types.Descr.«disjoint?/2».eq_def, Elixir.Module.Types.Descr.«disjoint?/2».eq_def]
  cases b
  case atom name =>
    by_cases ht : name = "term"
    · exact absurd (by rw [ht]) hb
    · simp [run, unfold_map, expN, getMapKeys, ue]
  case map X =>
    have hE : mapLookup [(.atom "atom", .tuple #[.atom "union", .map [(.atom "nil", .nil)]]),
        (.atom "tuple", litN (.tuple #[.integer nk, varT, envT]) k)] (.atom "dynamic") = none := by
      simp [mapLookup]
    simp [run, unfold_map, expN, getMapKeys_single, getMapKeys_tuple, ue, sb X rfl, hE]
  all_goals simp [run, unfold_map, expN, getMapKeys, ue]


theorem disj_node_r {nk : Int} {e : Term} (h : NodeAt nk e) (m : Nat) {k : Int}
    (run : Elixir.Module.Types.Descr.«expand_node/1» (D (m + 1)) e = .ok (expN e k)) (a : Term) (ha : a ≠ .atom "term")
    (sa : ∀ X, a = .map X → mapLookup X (.atom "dynamic") = none) :
    Elixir.Module.Types.Descr.«disjoint?/2» (D (m + 1)) a e =
      Elixir.Module.Types.Descr.«disjoint?/2» (D (m + 1)) a (expN e k) := by
  subst h
  have ue := upper_expN (D (m + 1)) (.tuple #[.integer nk, varT, envT]) k
  simp only [expN] at ue
  have hE : mapLookup [(.atom "atom", .tuple #[.atom "union", .map [(.atom "nil", .nil)]]),
      (.atom "tuple", litN (.tuple #[.integer nk, varT, envT]) k)] (.atom "dynamic") = none := by
    simp [mapLookup]
  rw [Elixir.Module.Types.Descr.«disjoint?/2».eq_def, Elixir.Module.Types.Descr.«disjoint?/2».eq_def]
  cases a
  case atom name =>
    by_cases ht : name = "term"
    · exact absurd (by rw [ht]) ha
    · simp [run, unfold_map, expN, getMapKeys, ue]
  case map X => simp [run, unfold_map, expN, getMapKeys_single, getMapKeys_tuple, ue, sa X rfl, hE]
  all_goals simp [run, unfold_map, expN, getMapKeys, ue]

theorem tail_node {nk : Int} {e : Term} (h : NodeAt nk e) (m : Nat) {k : Int}
    (run : Elixir.Module.Types.Descr.«expand_node/1» (D (m + 1)) e = .ok (expN e k)) :
    Elixir.Module.Types.Descr.«list_tail_unfold/1» (D (m + 1)) e = .ok (expN e k) := by
  subst h
  rw [Elixir.Module.Types.Descr.«list_tail_unfold/1».eq_def]
  simp [run, unfold_map, expN, Erlang.maps.«remove/2»]


/-! The emptiness of BDDs of the expansion literal: their elements are nodes, which hold nil, so they are not
empty unless seen. -/

/-- Accepted nodes are empty only when their node was seen. -/
theorem empty_isT {t e : Term} (he : IsT t e) (m : Nat) (S : List (Term × Term)) :
    Elixir.Module.Types.Descr.«empty_seen?/2» (D (m + 1)) e (.map S) = .ok (boolAtom (idIn (nodeOf t) S)) := by
  obtain rfl := he.eq
  exact empty_node (nk := nodeKey t) (e := nodeOf t) rfl m S

theorem diff_node_l {nk : Int} {e : Term} (h : NodeAt nk e) (m : Nat) {k : Int}
    (run : Elixir.Module.Types.Descr.«expand_node/1» (D (m + 1)) e = .ok (expN e k)) (b : Term) (hb : b ≠ .atom "term")
    (none : ¬Term.compare (Term.fuel b (.map [])) b (.map []) = .eq) :
    Elixir.Module.Types.Descr.«bare_difference/2» (D (m + 1)) e b =
      Elixir.Module.Types.Descr.«bare_difference/2» (D (m + 1)) (expN e k) b := by
  have ne := node_ne_none h
  subst h
  have tne : Term.compare (Term.fuel (Term.tuple #[.integer nk, varT, envT]) (.atom "term")) (Term.tuple #[.integer nk, varT, envT]) (.atom "term") ≠ .eq := by
    rw [Term.compare_step]; simp [Compare.compareStep]
  have ene : Term.compare (Term.fuel (expN (.tuple #[.integer nk, varT, envT]) k) (.atom "term")) (expN (.tuple #[.integer nk, varT, envT]) k) (.atom "term") ≠ .eq := by
    simp only [expN]; rw [Term.compare_step]; simp [Compare.compareStep]
  rw [Elixir.Module.Types.Descr.«bare_difference/2».eq_def, Elixir.Module.Types.Descr.«bare_difference/2».eq_def]
  cases b
  case atom name =>
    by_cases ht : name = "term"
    · exact absurd (by rw [ht]) hb
    · simp [Erlang.erlang.«==/2», unfold_map, expN, *]
  all_goals simp [Erlang.erlang.«==/2», unfold_map, expN, *]

theorem union_node_l {nk : Int} {e : Term} (h : NodeAt nk e) (m : Nat) {k : Int}
    (run : Elixir.Module.Types.Descr.«expand_node/1» (D (m + 1)) e = .ok (expN e k)) (b : Term) (hb : b ≠ .atom "term")
    (none : ¬Term.compare (Term.fuel b (.map [])) b (.map []) = .eq) :
    Elixir.Module.Types.Descr.«bare_union/2» (D (m + 1)) e b =
      Elixir.Module.Types.Descr.«bare_union/2» (D (m + 1)) (expN e k) b := by
  have ne := node_ne_none h
  have ne' := expN_ne_none e k
  subst h
  rw [Elixir.Module.Types.Descr.«bare_union/2».eq_def, Elixir.Module.Types.Descr.«bare_union/2».eq_def]
  cases b
  case atom name =>
    by_cases ht : name = "term"
    · exact absurd (by rw [ht]) hb
    · simp [Erlang.erlang.«==/2», unfold_map, expN, *]
  all_goals simp [Erlang.erlang.«==/2», unfold_map, expN, *]

theorem union_node_r {nk : Int} {e : Term} (h : NodeAt nk e) (m : Nat) {k : Int}
    (run : Elixir.Module.Types.Descr.«expand_node/1» (D (m + 1)) e = .ok (expN e k)) (a : Term) (ha : a ≠ .atom "term")
    (none : ¬Term.compare (Term.fuel a (.map [])) a (.map []) = .eq) :
    Elixir.Module.Types.Descr.«bare_union/2» (D (m + 1)) a e =
      Elixir.Module.Types.Descr.«bare_union/2» (D (m + 1)) a (expN e k) := by
  have ne := node_ne_none h
  have ne' := expN_ne_none e k
  subst h
  rw [Elixir.Module.Types.Descr.«bare_union/2».eq_def, Elixir.Module.Types.Descr.«bare_union/2».eq_def]
  cases a
  case atom name =>
    by_cases ht : name = "term"
    · exact absurd (by rw [ht]) ha
    · simp [Erlang.erlang.«==/2», unfold_map, expN, *]
  all_goals simp [Erlang.erlang.«==/2», unfold_map, expN, *]

/-! The nodes the laws accept share the expansion literal of `t`, so BDDs of expansion literals hold a single
literal. -/

theorem leaf_isT {t e : Term} (h : IsT t e) :
    Elixir.Module.Types.Descr.«bdd_leaf_new/2» (.atom "closed") (Term.list [.atom "term", e]) =
      .ok (.tuple #[.integer (keyOf t), .atom "closed", Term.list [.atom "term", e]]) := by
  obtain ⟨hash, hrun, -⟩ := Erlang.erlang.phash2_range (Term.list [.atom "term", t])
  have hk := h.hash
  rw [hrun] at hk
  simp [Elixir.Module.Types.Descr.«bdd_leaf_new/2», hk, keyOf, hrun, Elixir.Module.Types.Descr.«bdd_leaf_key/2»,
    Erlang.erlang.«is_list/1», bsl27, Term.list, Erlang.erlang.«length/1», Erlang.erlang.«-/2_integers»] <;> decide

/-- Accepted nodes expand with the key of `t`. -/
theorem expand_isT {t e : Term} (h : IsT t e) (m : Nat) :
    Elixir.Module.Types.Descr.«expand_node/1» (D (m + 1)) e = .ok (expN e (keyOf t)) :=
  expand_node_of h.node m (leaf_isT h)

theorem pureLit_not {t : Term} : ∀ l, PureLit t l → ¬IsTop l := by
  rintro l ⟨e, -, rfl⟩ ⟨k, h⟩
  simp [litN, Term.list] at h

theorem pure_inter {t x y : Term} (fx : OField (PureLit t) x) (fy : OField (PureLit t) y) :
    ∃ w, Elixir.Module.Types.Descr.«tuple_intersection/2» x y = .ok w ∧
      (kept (.atom "tuple", w) = Bool.true → OField (PureLit t) w) := by
  obtain ⟨w, run, k, -⟩ := open_inter_spec pureLit_not _ tuple_inter_shape.1 tuple_inter_shape.2.1
    tuple_inter_shape.2.2 (.atom "tuple") fx fy
  exact ⟨w, run, fun kw => (k kw).1⟩

theorem pure_union {t x y : Term} (fx : OField (PureLit t) x) (fy : OField (PureLit t) y) :
    ∃ w, Elixir.Module.Types.Descr.«tuple_union/2» x y = .ok w ∧ OField (PureLit t) w := by
  rcases fx with ⟨k, rfl⟩ | wx
  · exact ⟨_, by unfold Elixir.Module.Types.Descr.«tuple_union/2»; rfl, Or.inl ⟨k, rfl⟩⟩
  rcases fy with ⟨k, rfl⟩ | wy
  · refine ⟨_, ?_, Or.inl ⟨k, rfl⟩⟩
    have nx := not_top_of_ok wx pureLit_not
    unfold Elixir.Module.Types.Descr.«tuple_union/2»
    split
    · exact (nx _ rfl).elim
    · rename_i e; simp at e; subst e; rfl
    · rename_i h₁ h₂; exact (h₂ _ rfl).elim
  obtain ⟨r, hr, okr, -⟩ := union_ok wx wy
  exact ⟨r, by rw [tuple_union_bdd (not_top_of_ok wx pureLit_not) (not_top_of_ok wy pureLit_not), hr],
    Or.inr (okr _ wx wy)⟩

theorem pure_diff {t x y : Term} (fx : OField (PureLit t) x) (fy : OField (PureLit t) y) :
    ∃ w, Elixir.Module.Types.Descr.«tuple_difference/2» x y = .ok w ∧
      (kept (.atom "tuple", w) = Bool.true → OField (PureLit t) w) := by
  rcases fy with ⟨k, rfl⟩ | wy
  · exact ⟨.atom "bdd_bot", by unfold Elixir.Module.Types.Descr.«tuple_difference/2»; rfl,
      fun k => by simp [kept] at k⟩
  have ny := not_top_of_ok wy pureLit_not
  have special : ¬∃ k, y = .tuple #[k, .atom "closed", .nil] := by
    rintro ⟨k, rfl⟩
    unfold Bdd at wy
    split at wy <;> simp_all [PureLit, litN, Term.list]
    obtain ⟨e, -, -, h⟩ := wy
    cases h
  rcases fx with ⟨kt, rfl⟩ | wx
  · rcases wy.shape with rfl | rfl | ⟨k', a, b, rfl⟩ | ⟨h, lit, c, u, d, rfl⟩
    · refine ⟨.atom "bdd_bot", ?_, fun k => by simp [kept] at k⟩
      unfold Elixir.Module.Types.Descr.«tuple_difference/2»
      simp [diff_leaf_top]
    · refine ⟨_, ?_, fun _ => Or.inl ⟨kt, rfl⟩⟩
      unfold Elixir.Module.Types.Descr.«tuple_difference/2»
      simp [diff_leaf_bot]
    · obtain ⟨w, run, keep, -⟩ := neg_ok wy
      refine ⟨w, ?_, fun _ => Or.inr (keep _ wy)⟩
      rw [tuple_difference_neg ny (fun k e => special ⟨k, e⟩) _ rfl, run]
    · obtain ⟨w, run, keep, -⟩ := neg_ok wy
      refine ⟨w, ?_, fun _ => Or.inr (keep _ wy)⟩
      rw [tuple_difference_neg ny (fun k e => special ⟨k, e⟩) _ rfl, run]
  · obtain ⟨w, run, keep, -⟩ := diff_ok wx wy
    exact ⟨w, by rw [tuple_difference_bdd (not_top_of_ok wx pureLit_not) ny (fun ⟨_, h⟩ => special h), run],
      fun _ => Or.inr (keep _ wx wy)⟩

/-- The emptiness of the tuple field of a node expansion is decided, whatever was seen. -/
theorem pure_tuple_empty {t x : Term} (fx : OField (PureLit t) x) (S : List (Term × Term)) :
    ∃ b, ∀ m, 2 ≤ m → Elixir.Module.Types.Descr.«tuple_empty?/2» (D m) x (.map S) = .ok (boolAtom b) := by
  by_cases seen : S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom "tuple") x) e.1) (.cons (.atom "tuple") x) e.1 = .eq)) = Bool.true
  · refine ⟨Bool.true, fun m _ => ?_⟩
    unfold Elixir.Module.Types.Descr.«tuple_empty?/2» Elixir.Module.Types.Descr.«bdd_empty?/3»
      Elixir.Module.Types.Descr.«bdd_line_top/1»
    simp [Elixir.Module.Types.Descr.«empty_bdd_seen_key/2», Erlang.erlang.«is_map_key/2», mapLookup_isSome_any, seen,
      Term.true, boolAtom]
  have fresh : S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom "tuple") x) e.1) (.cons (.atom "tuple") x) e.1 = .eq)) = Bool.false := by
    simpa using seen
  obtain ⟨S', put⟩ : ∃ S', Erlang.maps.«put/3» (.cons (.atom "tuple") x) (.atom "true") (.map S) = .ok (.map S') :=
    ⟨_, by simp [Erlang.maps.«put/3»]; rfl⟩
  have walk : ∀ m, Elixir.Module.Types.Descr.«tuple_empty?/2» (D m) x (.map S) =
      Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "tuple") (.tuple #[.atom "open", .nil]) .nil x (.atom "bdd_top") (.map S') := by
    intro m
    unfold Elixir.Module.Types.Descr.«tuple_empty?/2» Elixir.Module.Types.Descr.«bdd_empty?/3»
      Elixir.Module.Types.Descr.«bdd_line_top/1»
    simp [Elixir.Module.Types.Descr.«empty_bdd_seen_key/2», Erlang.erlang.«is_map_key/2», mapLookup_isSome_any, fresh,
      Term.false, put]
  have two : ∀ m, 2 ≤ m → ∃ m', m = m' + 2 := fun m hm => ⟨m - 2, by omega⟩
  rcases fx with ⟨k, rfl⟩ | wx
  · exact ⟨Bool.false, fun m _ => by rw [walk]; exact tuple_walk_top_leaf _ _ _⟩
  rcases pure_shape wx with rfl | rfl | ⟨e, he, rfl⟩ | ⟨j, e, c, u, d, he, rfl⟩
  · exact ⟨Bool.false, fun m _ => by rw [walk]; exact tuple_walk_top _ _⟩
  · exact ⟨Bool.true, fun m _ => by rw [walk]; exact tuple_walk_bot _ _ _ _⟩
  · obtain rfl := he.eq
    exact ⟨idIn (nodeOf t) S', fun m hm => by
      obtain ⟨m', rfl⟩ := two m hm; rw [walk]; exact walk_leaf_node rfl _ m' S'⟩
  · obtain rfl := he.eq
    exact ⟨(!c || idIn (nodeOf t) S') && !u && !d, fun m hm => by
      obtain ⟨m', rfl⟩ := two m hm; rw [walk]; exact walk_node_node rfl _ _ m' S' c u d⟩

/-! Node expansions and their combinations with basic types: plain operations keep them, and their emptiness is
decided. -/

/-- Fields of node expansions and their combinations with basic types: basic fields, or a tuple field of
expansion literals. -/
def FieldP (t : Term) (name : String) (w : Term) : Prop := FieldOk name w ∨ (name = "tuple" ∧ OField (PureLit t) w)

/-- Maps of fields of node expansions. -/
structure PureMap (t : Term) (M : List (Term × Term)) : Prop where
  keys : ∀ q, (mapLookup M q).isSome → q = .atom "bitmap" ∨ q = .atom "atom" ∨ q = .atom "fun" ∨
    q = .atom "list" ∨ q = .atom "tuple" ∨ q = .atom "map"
  fields : ∀ name w, mapLookup M (.atom name) = some w → FieldP t name w

theorem PureMap.static {t : Term} {M : List (Term × Term)} (p : PureMap t M) :
    mapLookup M (.atom "dynamic") = Option.none := by
  cases h : mapLookup M (.atom "dynamic") with
  | none => rfl
  | some w => rcases p.keys _ (by rw [h]; rfl) with e | e | e | e | e | e <;> simp at e

theorem PureMap.atomKey {t : Term} {M : List (Term × Term)} (p : PureMap t M) {q w : Term}
    (h : mapLookup M q = some w) : ∃ name, q = .atom name := by
  rcases p.keys q (by rw [h]; rfl) with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem Basic.pure {t : Term} {M : List (Term × Term)} (b : Basic M) : PureMap t M :=
  ⟨b.keys, fun _ _ h => Or.inl (b.field h)⟩

theorem fieldP_tuple {t w : Term} (h : FieldP t "tuple" w) : OField (PureLit t) w := by
  rcases h with f | ⟨-, f⟩
  · rcases f with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, -, tv⟩
    · simp at e
    · simp at e
    · simp [topValue] at tv; subst tv; exact Or.inl ⟨_, rfl⟩
  · exact f

theorem fieldP_other {t w : Term} {name : String} (h : FieldP t name w) (nt : name ≠ "tuple") : FieldOk name w := by
  rcases h with f | ⟨e, -⟩
  · exact f
  · exact absurd e nt

theorem interP (t : Term) (name : String) (x y : Term) (hx : FieldP t name x) (hy : FieldP t name y) :
    ∃ r, (∀ d, Elixir.Module.Types.Descr.«bare_intersection/3» d (.atom name) x y = .ok r) ∧
      (kept (.atom name, r) = Bool.true → FieldP t name r) := by
  by_cases nt : name = "tuple"
  · subst nt
    obtain ⟨w, run, k⟩ := pure_inter (fieldP_tuple hx) (fieldP_tuple hy)
    exact ⟨w, fun d => by simp [Elixir.Module.Types.Descr.«bare_intersection/3», run], fun kw => Or.inr ⟨rfl, k kw⟩⟩
  · obtain ⟨r, run, ok, -⟩ := inter_key name x y (fieldP_other hx nt) (fieldP_other hy nt)
    exact ⟨r, run, fun kw => Or.inl (ok kw)⟩

theorem diffP (t : Term) (name : String) (x y : Term) (hx : FieldP t name x) (hy : FieldP t name y) :
    ∃ r, (∀ d, Elixir.Module.Types.Descr.«bare_difference/3» d (.atom name) x y = .ok r) ∧
      (kept (.atom name, r) = Bool.true → FieldP t name r) := by
  by_cases nt : name = "tuple"
  · subst nt
    obtain ⟨w, run, k⟩ := pure_diff (fieldP_tuple hx) (fieldP_tuple hy)
    exact ⟨w, fun d => by simp [Elixir.Module.Types.Descr.«bare_difference/3», run], fun kw => Or.inr ⟨rfl, k kw⟩⟩
  · obtain ⟨r, run, ok, -⟩ := diff_key name x y (fieldP_other hx nt) (fieldP_other hy nt)
    exact ⟨r, run, fun kw => Or.inl (ok kw)⟩

theorem unionP (t : Term) (name : String) (x y : Term) (hx : FieldP t name x) (hy : FieldP t name y) :
    ∃ r, (∀ n, Elixir.Module.Types.Descr.«bare_union/3» (D (n + 1)) (.atom name) x y = .ok r) ∧ FieldP t name r := by
  by_cases nt : name = "tuple"
  · subst nt
    obtain ⟨w, run, k⟩ := pure_union (fieldP_tuple hx) (fieldP_tuple hy)
    exact ⟨w, fun n => by simp [Elixir.Module.Types.Descr.«bare_union/3», run], Or.inr ⟨rfl, k⟩⟩
  · obtain ⟨r, run, ok⟩ := fieldok_union name (fieldP_other hx nt) (fieldP_other hy nt)
    exact ⟨r, run, Or.inl ok⟩

/-- Intersections of maps of fields of node expansions, which intersect their atoms. -/
theorem inter_pureA (t : Term) (A B : List (Term × Term)) (bA : PureMap t A) (bB : PureMap t B) :
    ∃ C, (∀ m, 0 + 1 ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) (.map A) (.map B) =
      .ok (.map C)) ∧ PureMap t C ∧ ∀ q, amemV (mapLookup C (.atom "atom")) q =
        (amemV (mapLookup A (.atom "atom")) q && amemV (mapLookup B (.atom "atom")) q) := by
  let g : Term → Term → Term → Term := fun k₀ v₁ v₂ =>
    match Elixir.Module.Types.Descr.«bare_intersection/3» (D 0) k₀ v₁ v₂ with
    | .ok w => w
    | .error _ => .nil
  have ik := fun name x y (hx : mapLookup A (.atom name) = some x) (hy : mapLookup B (.atom name) = some y) =>
    interP t name x y (bA.fields _ _ hx) (bB.fields _ _ hy)
  have gval : ∀ name x y r, (∀ d, Elixir.Module.Types.Descr.«bare_intersection/3» d (.atom name) x y = .ok r) →
      g (.atom name) x y = r := by
    intro name x y r h; simp [g, h]
  obtain ⟨I, C, run, lookI, lookC⟩ := inter_uniform 0 A B bA.static bB.static g (by
    intro q x y hx hy m _
    obtain ⟨name, key⟩ := bA.atomKey hx
    subst key
    obtain ⟨r, run, -⟩ := ik name x y hx hy
    rw [run, gval _ _ _ _ run])
  have look : ∀ name, mapLookup C (.atom name) =
      match mapLookup A (.atom name), mapLookup B (.atom name) with
      | some x, some y => if kept (.atom name, g (.atom name) x y) then some (g (.atom name) x y) else Option.none
      | _, _ => Option.none := by
    intro name
    rw [lookC, find_atom, lookI, find_atom]
    cases mapLookup A (.atom name) <;> cases hR : mapLookup B (.atom name) <;> simp [hR]
  have keys : ∀ q, (mapLookup C q).isSome → (mapLookup A q).isSome := by
    intro q some
    rw [lookC] at some
    split at some
    · rename_i e hit
      have hI := find_isSome I q hit
      rw [lookI] at hI
      split at hI
      · rename_i e' hit'
        exact find_isSome A q hit'
      · simp at hI
    · simp at some
  refine ⟨C, run, ⟨fun q h => bA.keys q (keys q h), fun name w h => ?_⟩, fun q => ?_⟩
  rotate_left
  · rw [look]
    cases hx : mapLookup A (.atom "atom") <;> cases hy : mapLookup B (.atom "atom")
    · rfl
    · simp [amemV]
    · simp [amemV]
    rename_i x y
    have fx := fieldP_other (bA.fields _ _ hx) (by decide)
    have fy := fieldP_other (bB.fields _ _ hy) (by decide)
    obtain ⟨r, run', -, -, am, -⟩ := inter_key "atom" x y fx fy
    simp only
    rw [gval _ _ _ _ run']
    exact am rfl q
  rw [look] at h
  cases hx : mapLookup A (.atom name) <;> cases hy : mapLookup B (.atom name) <;> rw [hx, hy] at h <;>
    try simp at h
  rename_i x y
  obtain ⟨r, run, ok⟩ := ik name x y hx hy
  simp only [gval _ _ _ _ run] at h
  obtain ⟨k, rfl⟩ := h
  exact ok k


theorem inter_pure (t : Term) (A B : List (Term × Term)) (bA : PureMap t A) (bB : PureMap t B) :
    ∃ C, (∀ m, 0 + 1 ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) (.map A) (.map B) =
      .ok (.map C)) ∧ PureMap t C := by
  obtain ⟨C, run, pC, -⟩ := inter_pureA t A B bA bB
  exact ⟨C, run, pC⟩

/-- Folding the difference of maps of fields of node expansions gives such a map. -/
theorem fold_pure (t : Term) (A B C : List (Term × Term)) (bA : PureMap t A) (g : Term → Term → Term → Term)
    (lookC : ∀ q, mapLookup C q =
      match (mapEntries B).find? (fun e => decide (compareExact (fuel q e.1) q e.1 = .eq)) with
      | some e => (mapLookup A e.1).bind fun v₁ =>
          if kept (e.1, g e.1 v₁ e.2) then some (g e.1 v₁ e.2) else Option.none
      | none => mapLookup A q)
    (dk : ∀ name x y, mapLookup A (.atom name) = some x → mapLookup B (.atom name) = some y →
      kept (.atom name, g (.atom name) x y) = Bool.true → FieldP t name (g (.atom name) x y)) :
    PureMap t C := by
  have look : ∀ name, mapLookup C (.atom name) =
      match mapLookup B (.atom name) with
      | some y => (mapLookup A (.atom name)).bind fun x =>
          if kept (.atom name, g (.atom name) x y) then some (g (.atom name) x y) else Option.none
      | none => mapLookup A (.atom name) := by
    intro name
    rw [lookC, find_atom]
    cases mapLookup B (.atom name) <;> rfl
  have keys : ∀ q, (mapLookup C q).isSome → (mapLookup A q).isSome := by
    intro q some
    rw [lookC] at some
    split at some
    · rename_i e hit
      have same : compareExact (fuel q e.1) q e.1 = .eq := by simpa using List.find?_some hit
      rw [mapLookup_congr same]
      cases h : mapLookup A e.1 <;> simp_all
    · exact some
  refine ⟨fun q h => bA.keys q (keys q h), fun name w h => ?_⟩
  rw [look] at h
  cases hy : mapLookup B (.atom name) with
  | none => rw [hy] at h; exact bA.fields _ _ h
  | some y =>
    rw [hy] at h
    cases hx : mapLookup A (.atom name) with
    | none => rw [hx] at h; cases h
    | some x =>
      rw [hx] at h
      simp only [Option.bind_some] at h
      split at h
      · rename_i k; cases h; exact dk name x y hx hy k
      · cases h

/-- Differences of maps of fields of node expansions, which subtract their atoms. -/
theorem diff_pureA (t : Term) (left : Term) (A B : List (Term × Term)) (bA : PureMap t A) (bB : PureMap t B)
    (hleft : left = .map A ∨ (left = .atom "term" ∧ B ≠ [] ∧
      Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map A))) :
    ∃ C, (∀ m, 2 ≤ m → Elixir.Module.Types.Descr.«bare_difference/2» (D m) left (.map B) = .ok (.map C)) ∧
      PureMap t C ∧ (∀ q, amemV (mapLookup C (.atom "atom")) q =
        (amemV (mapLookup A (.atom "atom")) q && !amemV (mapLookup B (.atom "atom")) q)) ∧
      (∀ name x y r, mapLookup A (.atom name) = some x → mapLookup B (.atom name) = some y →
        (∀ d, Elixir.Module.Types.Descr.«bare_difference/3» d (.atom name) x y = .ok r) →
        mapLookup C (.atom name) = if kept (.atom name, r) then some r else Option.none) ∧
      (∀ name, mapLookup B (.atom name) = Option.none → mapLookup C (.atom name) = mapLookup A (.atom name)) := by
  by_cases emptyB : B = []
  · subst emptyB
    rcases hleft with rfl | ⟨-, ne, -⟩
    rotate_left
    · exact absurd rfl ne
    refine ⟨A, fun m _ => ?_, bA, fun q => by simp [mapLookup, amemV],
      fun name x y r _ hy => by simp [mapLookup] at hy, fun _ _ => rfl⟩
    unfold Elixir.Module.Types.Descr.«bare_difference/2»
    simp [Erlang.erlang.«==/2»]
  let g : Term → Term → Term → Term := fun k₀ v₁ v₂ =>
    match Elixir.Module.Types.Descr.«bare_difference/3» (D 0) k₀ v₁ v₂ with
    | .ok w => w
    | .error _ => .nil
  have gval : ∀ name x y r, (∀ d, Elixir.Module.Types.Descr.«bare_difference/3» d (.atom name) x y = .ok r) →
      g (.atom name) x y = r := by
    intro name x y r h; simp [g, h]
  have fold := fun depth => difference_fold depth (.function false "Elixir.Module.Types.Descr" "bare_difference" 3 #[])
    g (mapEntries B) A (mapEntries_distinct B) (by
      intro e member v₁ found
      have hy := mapLookup_of_mem_mapEntries member
      obtain ⟨name, key⟩ := bA.atomKey found
      rw [key] at found hy ⊢
      obtain ⟨r, run, -⟩ := diffP t name v₁ e.2 (bA.fields _ _ found) (bB.fields _ _ hy)
      rw [Erlang.program.«Elixir.Module.Types.Descr:bare_difference/3».pure, run, gval _ _ _ _ run])
  obtain ⟨C, -, lookC, eqC⟩ := fold 0
  refine ⟨C, fun m hm => ?_, fold_pure t A B C bA g lookC fun name x y hx hy k => by
    obtain ⟨r, run, ok⟩ := diffP t name x y (bA.fields _ _ hx) (bB.fields _ _ hy)
    rw [gval _ _ _ _ run] at k ⊢; exact ok k, fun q => ?_, fun name x y r hx hy run => ?_, fun name hy => ?_⟩
  rotate_left
  · rw [lookC, find_atom]
    cases hy : mapLookup B (.atom "atom") <;> cases hx : mapLookup A (.atom "atom")
    · simp [amemV]
    · simp [amemV]
    · simp [hx, amemV]
    rename_i y x
    have fx := fieldP_other (bA.fields _ _ hx) (by decide)
    have fy := fieldP_other (bB.fields _ _ hy) (by decide)
    obtain ⟨r, run', -, -, am, -⟩ := diff_key "atom" x y fx fy
    simp only [Option.map_some, hx, Option.bind_some]
    rw [gval _ _ _ _ run']
    exact am rfl q
  · rw [lookC, find_atom, hy]
    simp [hx, gval _ _ _ _ run]
  · rw [lookC, find_atom, hy]
    rfl
  obtain ⟨depth, rfl⟩ : ∃ depth, m = depth + 2 := ⟨m - 2, by omega⟩
  obtain ⟨C', fold', -, eq'⟩ := fold depth
  rw [eqC, ← eq']
  rcases hleft with rfl | ⟨rfl, -, term⟩
  · unfold Elixir.Module.Types.Descr.«bare_difference/2»
    simp [Erlang.erlang.«==/2», unfold_map, static_map bA.static, static_map bB.static, emptyB]
    unfold Elixir.Module.Types.Descr.«dynamic_difference/3»
    simp [Erlang.erlang.«==/2», emptyB, Erlang.maps.«fold/3»]
    simpa using fold'
  · unfold Elixir.Module.Types.Descr.«bare_difference/2»
    simp [Erlang.erlang.«==/2», unfold_map, static_map bB.static, emptyB]
    unfold Elixir.Module.Types.Descr.«dynamic_difference/3»
    simp [Erlang.erlang.«==/2», emptyB, Erlang.maps.«fold/3», term]
    simpa using fold'

theorem diff_pure (t : Term) (left : Term) (A B : List (Term × Term)) (bA : PureMap t A) (bB : PureMap t B)
    (hleft : left = .map A ∨ (left = .atom "term" ∧ B ≠ [] ∧
      Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map A))) :
    ∃ C, (∀ m, 2 ≤ m → Elixir.Module.Types.Descr.«bare_difference/2» (D m) left (.map B) = .ok (.map C)) ∧
      PureMap t C := by
  obtain ⟨C, run, pC, -⟩ := diff_pureA t left A B bA bB hleft
  exact ⟨C, run, pC⟩

theorem union_pure (t : Term) (A B : List (Term × Term)) (bA : PureMap t A) (bB : PureMap t B) :
    ∃ U, (∀ m, 1 + 1 ≤ m → Elixir.Module.Types.Descr.«bare_union/2» (D m) (.map A) (.map B) = .ok (.map U)) ∧
      PureMap t U := by
  let g : Term → Term → Term → Term := fun q x y =>
    match Elixir.Module.Types.Descr.«bare_union/3» (D 1) q x y with | .ok w => w | .error _ => .nil
  have gval : ∀ name x y r, (∀ n, Elixir.Module.Types.Descr.«bare_union/3» (D (n + 1)) (.atom name) x y =
      .ok r) → g (.atom name) x y = r := by
    intro name x y r h; simp [g, h 0]
  have atomKey : ∀ {X : List (Term × Term)}, PureMap t X → ∀ {q w : Term}, mapLookup X q = some w →
      ∃ name, q = .atom name := fun bX q w h => by
    rcases bX.keys q (by rw [h]; rfl) with e | e | e | e | e | e <;> exact ⟨_, e⟩
  have calls : ∀ q x y, mapLookup A q = some x → mapLookup B q = some y → ∀ m, 1 ≤ m →
      Elixir.Module.Types.Descr.«bare_union/3» (D m) q x y = .ok (g q x y) := by
    intro q x y hx hy m hm
    obtain ⟨name, rfl⟩ := atomKey bA hx
    obtain ⟨r, run, -⟩ := unionP t name x y (bA.fields _ _ hx) (bB.fields _ _ hy)
    obtain ⟨n, rfl, -⟩ := succ_of_le hm
    rw [run, gval _ _ _ _ run]
  obtain ⟨U, run, look⟩ := union_uniform 1 A B bA.static bB.static (fun q h => by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h; exact atomKey bB hw) g calls
  refine ⟨U, run, ⟨fun q h => ?_, fun name w h => ?_⟩⟩
  · cases hb : mapLookup B q with
    | none => rw [(look q).1 hb] at h; exact bA.keys q h
    | some y => exact bB.keys q (by simp [hb])
  · cases hb : mapLookup B (.atom name) with
    | none => rw [(look _).1 hb] at h; exact bA.fields _ _ h
    | some y =>
      cases ha : mapLookup A (.atom name) with
      | none => rw [(look _).2.1 y hb ha] at h; rw [← Option.some.inj h]; exact bB.fields _ _ hb
      | some x =>
        rw [(look _).2.2 x y ha hb] at h
        rw [← Option.some.inj h]
        obtain ⟨r, run, ok⟩ := unionP t name x y (bA.fields _ _ ha) (bB.fields _ _ hb)
        rw [gval _ _ _ _ run]
        exact ok


theorem empty_pure {t : Term} {M : List (Term × Term)} (pM : PureMap t M) (S : List (Term × Term)) :
    ∃ b, ∀ m, 2 ≤ m → Elixir.Module.Types.Descr.«empty_seen?/2» (D m) (.map M) (.map S) = .ok (boolAtom b) := by
  by_cases nonempty : M = []
  · subst nonempty
    exact ⟨Bool.true, fun m _ => by simpa [boolAtom] using empty_none_seen (D m) (.map S)⟩
  obtain ⟨tb, ht⟩ : ∃ tb, ∀ m, 2 ≤ m → ∀ x, mapLookup M (.atom "tuple") = some x →
      Elixir.Module.Types.Descr.«tuple_empty?/2» (D m) x (.map S) = .ok (boolAtom tb) := by
    cases hx : mapLookup M (.atom "tuple") with
    | none => exact ⟨Bool.false, fun m _ x h => by cases h⟩
    | some x =>
      obtain ⟨b, hb⟩ := pure_tuple_empty (fieldP_tuple (pM.fields _ _ hx)) S
      exact ⟨b, fun m hm x' h => by cases h; exact hb m hm⟩
  obtain ⟨mb, hm⟩ := map_top_bool S
  have static : mapLookup M (.atom "dynamic") = Option.none := pM.static
  have top : ∀ name, name ≠ "bitmap" → name ≠ "atom" → name ≠ "tuple" → ∀ w, mapLookup M (.atom name) = some w →
      topValue name = some w := fun name n₁ n₂ n₃ w h => by
    rcases fieldP_other (pM.fields _ _ h) n₃ with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, -, tv⟩
    · exact absurd e n₁
    · exact absurd e n₂
    · exact tv
  have mapV := top "map" (by decide) (by decide) (by decide)
  have listV := top "list" (by decide) (by decide) (by decide)
  have funV := top "fun" (by decide) (by decide) (by decide)
  simp only [topValue] at mapV listV funV
  refine ⟨!(mapLookup M (.atom "atom")).isSome && !(mapLookup M (.atom "bitmap")).isSome &&
    (!(mapLookup M (.atom "tuple")).isSome || tb) && (!(mapLookup M (.atom "map")).isSome || mb) &&
    !(mapLookup M (.atom "list")).isSome && !(mapLookup M (.atom "fun")).isSome, fun m hm' => ?_⟩
  have nL := list_top_nonempty (D m) (.map S)
  have nF := fun_top_nonempty (D m) (.map S)
  have mB := hm (D m)
  unfold Elixir.Module.Types.Descr.«empty_seen?/2»
  simp [getMapKeys_single, static, Erlang.erlang.«==/2», nonempty]
  cases ha : mapLookup M (.atom "atom") with
  | some _ => simp [Erlang.erlang.«is_map_key/2», ha, Lynx.Except.andAlso, boolAtom]
  | none =>
  cases hb : mapLookup M (.atom "bitmap") with
  | some _ => simp [Erlang.erlang.«is_map_key/2», ha, hb, Erlang.erlang.«not/1», Lynx.Except.andAlso, boolAtom]
  | none =>
  have ab : ∀ x y : Bool,
      Lynx.Except.andAlso (.ok (boolAtom x)) (.ok (boolAtom y)) Bool.true = .ok (boolAtom (x && y)) := by
    intro x y; cases x <;> cases y <;> rfl
  have abT : ∀ x : Bool, Lynx.Except.andAlso (.ok (boolAtom x)) (.ok (.atom "true")) Bool.true = .ok (boolAtom x) := by
    intro x; cases x <;> rfl
  have abF : ∀ x : Bool, Lynx.Except.andAlso (.ok (boolAtom x)) (.ok (.atom "false")) Bool.true = .ok (.atom "false") := by
    intro x; cases x <;> rfl
  have bt : boolAtom Bool.true = .atom "true" := rfl
  have bf : boolAtom Bool.false = .atom "false" := rfl
  have val : ∀ {key : String} {v : Term}, (∀ w, mapLookup M (.atom key) = some w → some v = some w) →
      mapLookup M (.atom key) = Option.none ∨ mapLookup M (.atom key) = some v := by
    intro key v h
    cases e : mapLookup M (.atom key) with
    | none => exact Or.inl rfl
    | some w => exact Or.inr (by rw [Option.some.inj (h w e)])
  have tupleV : mapLookup M (.atom "tuple") = Option.none ∨ ∃ x, mapLookup M (.atom "tuple") = some x ∧
      Elixir.Module.Types.Descr.«tuple_empty?/2» (D m) x (.map S) = .ok (boolAtom tb) := by
    cases hx : mapLookup M (.atom "tuple") with
    | none => exact Or.inl rfl
    | some x => exact Or.inr ⟨x, rfl, ht m hm' x hx⟩
  rcases tupleV with htu | ⟨x, htu, tB⟩ <;> rcases val mapV with hma | hma <;>
    rcases val listV with hl | hl <;> rcases val funV with hf | hf <;>
    simp [Erlang.erlang.«is_map_key/2», Erlang.erlang.«not/1», abT, abF, bt, bf, ha, hb, htu, hma, hl, hf,
      mB, nL, nF]
  all_goals first
    | (cases tb <;> cases mb <;> simp [tB, boolAtom, Lynx.Except.andAlso] <;> rfl)
    | (apply nonempty
       apply nil_of_lookup_none
       intro q
       cases h : mapLookup M q with
       | none => rfl
       | some w =>
         rcases pM.keys q (by rw [h]; rfl) with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all)

/-- The node `t`, its expansion, and their combinations with basic types. -/
def Pure (t a : Term) : Prop := a = .atom "term" ∨ IsT t a ∨ ∃ M, a = .map M ∧ PureMap t M

theorem expN_pure {t e : Term} (he : IsT t e) : PureMap t
    [(.atom "atom", .tuple #[.atom "union", .map [(.atom "nil", .nil)]]), (.atom "tuple", litN e (keyOf t))] := by
  refine ⟨fun q h => ?_, fun name w h => ?_⟩
  · simp only [mapLookup, List.find?, equalExact_eq_decide] at h
    by_cases t₁ : Term.compareExact (Term.fuel q (.atom "tuple")) q (.atom "tuple") = .eq
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((compareExact_eq_atom _ _).mp t₁)))))
    · by_cases t₂ : Term.compareExact (Term.fuel q (.atom "atom")) q (.atom "atom") = .eq
      · exact Or.inr (Or.inl ((compareExact_eq_atom _ _).mp t₂))
      · simp [t₁, t₂] at h
  · by_cases t₁ : name = "tuple"
    · subst t₁
      simp [mapLookup] at h
      subst h
      exact Or.inr ⟨rfl, Or.inr (Bdd.leaf_iff.mpr ⟨e, he, rfl⟩)⟩
    · by_cases t₂ : name = "atom"
      · subst t₂
        simp [mapLookup] at h
        subst h
        exact Or.inl (Or.inr (Or.inl ⟨rfl, ⟨Bool.true, [(.atom "nil", .nil)], rfl, by simp [Lynx.Sets.elements?]⟩, .atom "nil", by
          simp [amemV, mapLookup]⟩))
      · simp [mapLookup, t₁, t₂] at h

theorem node_ne_term {t e : Term} (he : IsT t e) : e ≠ .atom "term" := by
  obtain ⟨S, rfl, -⟩ := he.node; simp

theorem expN_ne_term (e : Term) (k : Int) : expN e k ≠ .atom "term" := by simp [expN]

theorem pure_none (t : Term) : Pure t (.map []) :=
  Or.inr (Or.inr ⟨[], rfl, ⟨fun q h => by simp [mapLookup] at h, fun name w h => by simp [mapLookup] at h⟩⟩)

/-- Intersections of maps of the class, with nodes replaced by their expansions. -/
theorem pure_inter_maps {t : Term} {a b : Term} (ha : IsT t a ∨ ∃ A, a = .map A ∧ PureMap t A)
    (hb : IsT t b ∨ ∃ B, b = .map B ∧ PureMap t B) :
    ∃ C, (∀ m, 2 ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok (.map C)) ∧ PureMap t C := by
  obtain ⟨A, pA, ea⟩ : ∃ A, PureMap t A ∧ ∀ m b, b ≠ .atom "term" →
      Elixir.Module.Types.Descr.«bare_intersection/2» (D (m + 1)) a b =
        Elixir.Module.Types.Descr.«bare_intersection/2» (D (m + 1)) (.map A) b := by
    rcases ha with ha | ⟨A, rfl, pA⟩
    · exact ⟨_, expN_pure ha, fun m b hb => inter_node_l ha.node m (expand_isT ha m) b hb⟩
    · exact ⟨A, pA, fun _ _ _ => rfl⟩
  obtain ⟨B, pB, eb⟩ : ∃ B, PureMap t B ∧ ∀ m, b ≠ .atom "term" ∧
      Elixir.Module.Types.Descr.«bare_intersection/2» (D (m + 1)) (.map A) b =
        Elixir.Module.Types.Descr.«bare_intersection/2» (D (m + 1)) (.map A) (.map B) := by
    rcases hb with hb | ⟨B, rfl, pB⟩
    · exact ⟨_, expN_pure hb, fun m => ⟨node_ne_term hb, inter_node_r hb.node m (expand_isT hb m) _ (by simp)⟩⟩
    · exact ⟨B, pB, fun _ => ⟨by simp, rfl⟩⟩
  obtain ⟨C, run, pC⟩ := inter_pure t A B pA pB
  refine ⟨C, fun m hm => ?_, pC⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [ea m b (eb m).1, (eb m).2, run _ (by omega)]

theorem pureDiff (t : Term) : ElemDiff (Pure t) 2 := by
  refine ⟨fun {a b} ha hb => ?_⟩
  rcases hb with rfl | hb'
  · exact ⟨_, pure_none t, fun m _ => diff_term_right _ _⟩
  -- The right type as a map.
  obtain ⟨B, pB, eb⟩ : ∃ B, PureMap t B ∧ ∀ m a,
      Elixir.Module.Types.Descr.«bare_difference/2» (D (m + 1)) a b =
        Elixir.Module.Types.Descr.«bare_difference/2» (D (m + 1)) a (.map B) := by
    rcases hb' with hb | ⟨B, rfl, pB⟩
    · exact ⟨_, expN_pure hb, fun m a => diff_node_r hb.node m (expand_isT hb m) a⟩
    · exact ⟨B, pB, fun _ _ => rfl⟩
  have succ : ∀ m, 2 ≤ m → ∃ m', m = m' + 1 ∧ 1 ≤ m' := fun m hm => ⟨m - 1, by omega, by omega⟩
  -- The left type as a map, or the result as the left type.
  have mapCase : ∀ {left : Term} (A : List (Term × Term)), PureMap t A →
      (left = .map A ∨ (left = .atom "term" ∧ B ≠ [] ∧ Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map A))) →
      ∃ c, Pure t c ∧ ∀ m, 2 ≤ m → Elixir.Module.Types.Descr.«bare_difference/2» (D m) left (.map B) = .ok c :=
    fun A pA hl => let ⟨C, run, pC⟩ := diff_pure t _ A B pA pB hl; ⟨_, Or.inr (Or.inr ⟨C, rfl, pC⟩), run⟩
  obtain ⟨c, hc, run⟩ : ∃ c, Pure t c ∧ ∀ m, 2 ≤ m →
      Elixir.Module.Types.Descr.«bare_difference/2» (D m) a (.map B) = .ok c := by
    by_cases empty : B = []
    · subst empty
      refine ⟨a, ha, fun m _ => ?_⟩
      unfold Elixir.Module.Types.Descr.«bare_difference/2»
      simp [Erlang.erlang.«==/2»]
    rcases ha with rfl | ha | ⟨A, rfl, pA⟩
    · obtain ⟨T, term, -⟩ := unfolded_term_fields
      exact mapCase T (Basic.pure (term_basic term).1) (Or.inr ⟨rfl, empty, term⟩)
    · obtain ⟨c, hc, run⟩ := mapCase _ (expN_pure ha) (Or.inl rfl)
      refine ⟨c, hc, fun m hm => ?_⟩
      obtain ⟨m', rfl, hm'⟩ := succ m hm
      rw [diff_node_l ha.node m' (expand_isT ha m') (.map B) (by simp) (map_ne_none empty)]
      exact run _ (by omega)
    · exact mapCase A pA (Or.inl rfl)
  exact ⟨c, hc, fun m hm => by obtain ⟨m', rfl, -⟩ := succ m hm; rw [eb]; exact run _ hm⟩

theorem union_any_term (d : Dispatcher) (a : Term) :
    Elixir.Module.Types.Descr.«bare_union/2» d a (.atom "term") = .ok (.atom "term") := by
  unfold Elixir.Module.Types.Descr.«bare_union/2»; split <;> simp_all

theorem empty_any_node {t e : Term} (he : IsT t e) (m : Nat) :
    Elixir.Module.Types.Descr.«empty?/1» (D (m + 1)) e = .ok (.atom "false") := by
  obtain ⟨S, rfl, -⟩ := he.node
  have := empty_node he.node m []
  unfold Elixir.Module.Types.Descr.«empty?/1»
  simpa [boolAtom] using this

/-- Fields of node expansions decide their emptiness under any `seen`. -/
theorem fieldP_empty {t x : Term} {name : String} (hx : FieldP t name x) (S : List (Term × Term)) :
    BoolAt 2 (fun m => Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x (.map S)) := by
  by_cases nt : name = "tuple"
  · subst nt
    obtain ⟨b, hb⟩ := pure_tuple_empty (fieldP_tuple hx) S
    exact ⟨b, fun m hm => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using hb m hm⟩
  rcases fieldP_other hx nt with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨nb, na, tx⟩
  · exact ⟨Bool.false, fun m _ => by dsimp only; rw [Elixir.Module.Types.Descr.«empty_key?/3».eq_def]; rfl⟩
  · exact ⟨Bool.false, fun m _ => by dsimp only; rw [Elixir.Module.Types.Descr.«empty_key?/3».eq_def]; rfl⟩
  by_cases f : name = "fun"
  · subst f; simp [topValue] at tx; subst tx
    exact ⟨Bool.false, fun m _ => by
      simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using fun_top_nonempty (D m) (.map S)⟩
  by_cases l : name = "list"
  · subst l; simp [topValue] at tx; subst tx
    exact ⟨Bool.false, fun m _ => by
      simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using list_top_nonempty (D m) (.map S)⟩
  by_cases mp : name = "map"
  · subst mp; simp [topValue] at tx; subst tx
    obtain ⟨mb, hmb⟩ := map_top_bool S
    exact ⟨mb, fun m _ => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using hmb (D m)⟩
  · simp [topValue] at tx

/-- The map, tuple, and list fields of node expansions decide their disjointness at every call depth from 3. -/
theorem pureOk (t : Term) : ElemOk (Pure t) 2 := by
  obtain ⟨T, term, -⟩ := unfolded_term_fields
  have pT : PureMap t T := Basic.pure (term_basic term).1
  have fieldsSub : ∀ {A : List (Term × Term)}, PureMap t A → ∀ (B : List (Term × Term)), PureMap t B →
      ∀ S : List (Term × Term),
      (∀ e ∈ mapEntries A, ∀ y, mapLookup B e.1 = some y → ∃ r, (∀ m, 2 ≤ m →
        Elixir.Module.Types.Descr.«bare_difference/3» (D m) e.1 e.2 y = .ok r) ∧
        (kept (e.1, r) = Bool.true →
          BoolAt 2 (fun m => Elixir.Module.Types.Descr.«empty_key?/3» (D m) e.1 r (.map S)))) ∧
      (∀ e ∈ mapEntries A, mapLookup B e.1 = Option.none →
        BoolAt 2 (fun m => Elixir.Module.Types.Descr.«empty_key?/3» (D m) e.1 e.2 (.map S))) := by
    intro A pA B pB S
    refine ⟨fun e me y hy => ?_, fun e me _ => ?_⟩
    · have hx := mapLookup_of_mem_mapEntries me
      obtain ⟨name, key⟩ := pA.atomKey hx
      rw [key] at hx hy ⊢
      obtain ⟨r, run, k⟩ := diffP t name e.2 y (pA.fields _ _ hx) (pB.fields _ _ hy)
      exact ⟨r, fun m _ => run _, fun kk => fieldP_empty (k kk) S⟩
    · have hx := mapLookup_of_mem_mapEntries me
      obtain ⟨name, key⟩ := pA.atomKey hx
      rw [key] at hx ⊢
      exact fieldP_empty (pA.fields _ _ hx) S
  -- Nodes compute on their expansions.
  have normR : ∀ {b}, Pure t b → ∃ b', (b' = .atom "term" ∨ ∃ B, b' = .map B ∧ PureMap t B) ∧
      (∀ m a Sm, Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D (m + 1)) a b Sm =
        Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D (m + 1)) a b' Sm) ∧
      (∀ m a Sm, Elixir.Module.Types.Descr.«subtype?/3» (D (m + 1)) a b Sm =
        Elixir.Module.Types.Descr.«subtype?/3» (D (m + 1)) a b' Sm) := by
    intro b hb
    rcases hb with rfl | hb | ⟨B, rfl, pB⟩
    · exact ⟨_, Or.inl rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    · exact ⟨_, Or.inr ⟨_, rfl, expN_pure hb⟩, fun m a Sm => edsub_node_r hb.node m (expand_isT hb m) a Sm,
        fun m a Sm => sub3_node_r hb.node m (expand_isT hb m) a Sm⟩
    · exact ⟨_, Or.inr ⟨B, rfl, pB⟩, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have normL : ∀ {a}, Pure t a → ∃ a', (a' = .atom "term" ∨ ∃ A, a' = .map A ∧ PureMap t A) ∧
      (∀ m b Sm, Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D (m + 1)) a b Sm =
        Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D (m + 1)) a' b Sm) ∧
      (∀ m b Sm, Elixir.Module.Types.Descr.«subtype?/3» (D (m + 1)) a b Sm =
        Elixir.Module.Types.Descr.«subtype?/3» (D (m + 1)) a' b Sm) := by
    intro a ha
    rcases ha with rfl | ha | ⟨A, rfl, pA⟩
    · exact ⟨_, Or.inl rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    · exact ⟨_, Or.inr ⟨_, rfl, expN_pure ha⟩, fun m b Sm => edsub_node_l ha.node m (expand_isT ha m) b Sm,
        fun m b Sm => sub3_node_l ha.node m (expand_isT ha m) b Sm⟩
    · exact ⟨_, Or.inr ⟨A, rfl, pA⟩, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have subMaps : ∀ {a b : Term}, (a = .atom "term" ∨ ∃ A, a = .map A ∧ PureMap t A) →
      (b = .atom "term" ∨ ∃ B, b = .map B ∧ PureMap t B) → ∀ S : List (Term × Term),
      BoolAt 2 (fun m => Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a b (.map S)) := by
    intro a b ha hb S
    have hA : a = .atom "term" ∨ ∃ A, a = .map A ∧ mapLookup A (.atom "dynamic") = Option.none := by
      rcases ha with rfl | ⟨A, rfl, pA⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨A, rfl, pA.static⟩
    rcases hb with rfl | ⟨B, rfl, pB⟩
    · exact ⟨Bool.true, fun m _ => by dsimp only; exact edsub_term_right _ _ hA⟩
    rcases ha with rfl | ⟨A, rfl, pA⟩
    · obtain ⟨both, alone⟩ := fieldsSub pT B pB S
      exact edsub_term_left _ T B _ term both alone
    · obtain ⟨both, alone⟩ := fieldsSub pA B pB S
      exact edsub_maps _ A B _ pA.static both alone
  have unfOf : ∀ {a : Term}, (a = .atom "term" ∨ ∃ A, a = .map A ∧ PureMap t A) → ∃ A,
      ((a = .atom "term" ∧ Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map A)) ∨ a = .map A) ∧ PureMap t A := by
    intro a ha
    rcases ha with rfl | ⟨A, rfl, pA⟩
    · exact ⟨T, Or.inl ⟨rfl, term⟩, pT⟩
    · exact ⟨A, Or.inr rfl, pA⟩
  refine ⟨Or.inl rfl, fun {a b} ha hb => ?_, fun {a} ha S _ => ?_, pure_none t, by decide, fun {a b} ha hb S _ => ?_,
    fun {a b} ha hb S _ => ?_⟩
  rotate_left 2
  · obtain ⟨a', ha', ea, -⟩ := normL ha
    obtain ⟨b', hb', eb, -⟩ := normR hb
    obtain ⟨s, hs⟩ := subMaps ha' hb' S
    exact ⟨s, fun m hm => by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [ea, eb]; exact hs _ hm⟩
  · obtain ⟨a', ha', -, ea⟩ := normL ha
    obtain ⟨b', hb', -, eb⟩ := normR hb
    obtain ⟨A, ua, pA⟩ := unfOf ha'
    obtain ⟨B, ub, pB⟩ := unfOf hb'
    obtain ⟨s, hs⟩ := static_of_edsub (subMaps (Or.inr ⟨A, rfl, pA⟩) (Or.inr ⟨B, rfl, pB⟩) S)
    exact ⟨s, fun m hm => by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [ea, eb, sub3_static _ _ _ _ ua ub pA.static pB.static]; exact hs _ hm⟩
  · rcases ha with rfl | ha'
    · exact ⟨b, hb, fun _ _ => by unfold Elixir.Module.Types.Descr.«bare_intersection/2»; rfl⟩
    rcases hb with rfl | hb'
    · exact ⟨a, Or.inr ha', fun m _ => inter_term_right _ _⟩
    obtain ⟨C, run, pC⟩ := pure_inter_maps ha' hb'
    exact ⟨_, Or.inr (Or.inr ⟨C, rfl, pC⟩), run⟩
  · rcases ha with rfl | ha | ⟨M, rfl, pM⟩
    · exact ⟨Bool.false, fun m _ => by rw [Elixir.Module.Types.Descr.«empty_seen?/2».eq_def]; rfl⟩
    · exact ⟨_, fun m hm => by
        obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        exact empty_node ha.node m S⟩
    · exact empty_pure pM S


theorem fieldP_disjoint {t x y : Term} {name : String} (hx : FieldP t name x) (hy : FieldP t name y)
    (nm : name = "map" ∨ name = "tuple" ∨ name = "list") (S : List (Term × Term)) :
    BoolAt 3 (fun m => Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) (.atom name) x y (.map S)) := by
  have same := (fieldP_empty hx S).mono (by omega : 2 ≤ 3)
  by_cases nt : name = "tuple"
  · subst nt
    have wl : ∀ {w}, OField (PureLit t) w → Bdd (TupleLit (Pure t)) w := fun {w} f => by
      rcases f with ⟨k, rfl⟩ | wx
      · exact Bdd.leaf_iff.mpr ⟨k, "open", [], rfl, Or.inl rfl, by simp⟩
      · refine wx.mono fun l hl => ?_
        obtain ⟨e, he, rfl⟩ := hl
        exact ⟨_, "closed", [.atom "term", e], rfl, Or.inr rfl, by
          intro a ma; simp at ma; rcases ma with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl he)⟩
    have ops := pureOk t
    have dops := pureDiff t
    refine bdd_disjoint_total (.atom "tuple") (.tuple #[.atom "open", .nil]) 3 (TuplePos (Pure t)) (TupleLit (Pure t))
      rfl ⟨"open", [], rfl, Or.inl rfl, by simp⟩ S (fun _ S _ p t' hp ht => ?_) (fun _ S _ p negs hp hn => ?_)
      (wl (fieldP_tuple hx)) (fun _ h => h) (wl (fieldP_tuple hy)) (fun _ h => h) same
    · simp only [line_inter_tuple]
      rcases line_ok ops hp ht with line | ⟨p', hp', line⟩
      · exact Or.inl fun m hm => line m _ hm
      · refine Or.inr ⟨p', hp', ?_, fun m hm => line m _ hm⟩
        obtain ⟨_, _, rfl, _⟩ := hp'
        exact ⟨_, _, rfl⟩
    · obtain ⟨tag, l, rfl, -, el⟩ := hp
      obtain ⟨b, hb⟩ := line_seen_total (tag := tag) ops dops S el hn
      exact ⟨b, fun m hm => by dsimp only; rw [line_empty_tuple]; exact hb m hm⟩
  -- Map and list fields are the top literals.
  have top : ∀ {w}, FieldP t name w → topValue name = some w := fun {w} h => by
    rcases fieldP_other h nt with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, -, tv⟩
    · rcases nm with h | h | h <;> simp at h
    · rcases nm with h | h | h <;> simp at h
    · exact tv
  have e : x = y := Option.some.inj ((top hx).symm.trans (top hy))
  subst e
  have nb : x ≠ .atom "bdd_bot" := fun h => by
    have := top hx; subst h; rcases nm with rfl | rfl | rfl <;> simp [topValue] at this
  obtain ⟨b, hb⟩ := same
  exact ⟨b, fun m hm => by dsimp only; rw [disjoint_same _ _ _ _ _ (Term.compareExact_self _) nb nb]; exact hb m hm⟩

/-- The maps of the class, with nodes replaced by their expansions, for `subtype?/2` and `disjoint?/2`. -/
def PureC (t a : Term) : Prop := a = .atom "term" ∨ ∃ M, a = .map M ∧ PureMap t M

theorem pure_sub_disj (t : Term) :
    (∀ {a b}, PureC t a → PureC t b → BoolAt 3 (fun m => Elixir.Module.Types.Descr.«subtype?/2» (D m) a b)) ∧
      (∀ {a b}, PureC t a → PureC t b → BoolAt (3 + 6) (fun m => Elixir.Module.Types.Descr.«disjoint?/2» (D m) a b)) := by
  obtain ⟨T, term, -⟩ := unfolded_term_fields
  exact class_sub_disj (PureC t) (FieldP t) (PureMap t) 3 (fun ha => ha) ⟨T, term, Basic.pure (term_basic term).1⟩
    (fun bA => bA.static) (fun bA => bA.keys) (fun bA _ _ h => bA.fields _ _ h)
    (fun name x y hx hy => by
      obtain ⟨r, run, ok⟩ := diffP t name x y hx hy
      exact ⟨r, fun m _ => run _, ok⟩)
    (fun name x y hx hy => by
      obtain ⟨r, run, ok⟩ := interP t name x y hx hy
      exact ⟨r, fun m _ => run _, ok⟩)
    (fun name x hx => by
      by_cases nt : name = "tuple"
      · subst nt
        obtain ⟨b, hb⟩ := pure_tuple_empty (fieldP_tuple hx) []
        exact ⟨b, fun m hm => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using hb m (by omega)⟩
      · exact ⟨Bool.false, fun m _ => fieldok_empty (D m) name (fieldP_other hx nt)⟩)
    (fun {a} ha => by
      rcases ha with rfl | ⟨A, rfl, pA⟩
      · exact ⟨Bool.false, fun m _ => by dsimp only; unfold Elixir.Module.Types.Descr.«empty?/1»; rfl⟩
      · obtain ⟨b, hb⟩ := empty_pure pA []
        exact ⟨b, fun m hm => by dsimp only; unfold Elixir.Module.Types.Descr.«empty?/1»; exact hb m (by omega)⟩)
    (fun name x y nm hx hy => fieldP_disjoint hx hy nm [])

theorem disj_term_l (d : Dispatcher) (b : Term) :
    Elixir.Module.Types.Descr.«disjoint?/2» d (.atom "term") b = Elixir.Module.Types.Descr.«empty?/1» d b := by
  unfold Elixir.Module.Types.Descr.«disjoint?/2»; rfl

theorem disj_term_r (d : Dispatcher) (a : Term) :
    Elixir.Module.Types.Descr.«disjoint?/2» d a (.atom "term") = Elixir.Module.Types.Descr.«empty?/1» d a := by
  unfold Elixir.Module.Types.Descr.«disjoint?/2»; split <;> simp_all

theorem pureFun (t : Term) : ElemFun (Pure t) 10 := by
  obtain ⟨sub, disj⟩ := pure_sub_disj t
  have succ : ∀ m, 2 ≤ m → ∃ m', m = m' + 1 ∧ 1 ≤ m' := fun m hm => ⟨m - 1, by omega, by omega⟩
  have expC : ∀ {e}, IsT t e → PureC t (expN e (keyOf t)) := fun he => Or.inr ⟨_, rfl, expN_pure he⟩
  refine ⟨fun {a} ha => ?_, fun {a b} ha hb => ?_, fun {a b} ha hb _ => ?_, fun {a b} ha hb _ => ?_⟩
  · rcases ha with rfl | ha | ⟨A, rfl, pA⟩
    · exact Or.inl rfl
    · exact (show Static a from Or.inr (Or.inr ⟨_, _, _, ha.eq⟩)).g
    · exact Or.inr (Or.inl ⟨A, rfl, pA.static⟩)
  · -- Unions.
    rcases ha with rfl | ha' | ⟨A, rfl, pA⟩
    · exact ⟨_, Or.inl rfl, fun m _ => union_term_l _ _⟩
    rotate_left
    · rcases hb with rfl | hb' | ⟨B, rfl, pB⟩
      · exact ⟨_, Or.inl rfl, fun m _ => union_any_term _ _⟩
      · by_cases none : A = []
        · subst none
          refine ⟨b, Or.inr (Or.inl hb'), fun m _ => ?_⟩
          obtain ⟨S, rfl, -⟩ := hb'.node
          unfold Elixir.Module.Types.Descr.«bare_union/2»; simp [Erlang.erlang.«==/2»]
        obtain ⟨U, run, pU⟩ := union_pure t A _ pA (expN_pure hb')
        exact ⟨_, Or.inr (Or.inr ⟨U, rfl, pU⟩), fun m hm => by
          obtain ⟨m', rfl, -⟩ := succ m (by omega)
          rw [union_node_r hb'.node m' (expand_isT hb' m') _ (by simp) (map_ne_none none)]; exact run _ (by omega)⟩
      · obtain ⟨U, run, pU⟩ := union_pure t A B pA pB
        exact ⟨_, Or.inr (Or.inr ⟨U, rfl, pU⟩), fun m hm => run m (by omega)⟩
    · rcases hb with rfl | hb' | ⟨B, rfl, pB⟩
      · exact ⟨_, Or.inl rfl, fun m _ => union_any_term _ _⟩
      · obtain ⟨U, run, pU⟩ := union_pure t _ _ (expN_pure ha') (expN_pure hb')
        exact ⟨_, Or.inr (Or.inr ⟨U, rfl, pU⟩), fun m hm => by
          obtain ⟨m', rfl, -⟩ := succ m (by omega)
          rw [union_node_l ha'.node m' (expand_isT ha' m') _ (node_ne_term hb') (node_ne_none hb'.node),
            union_node_r hb'.node m' (expand_isT hb' m') _ (expN_ne_term _ _) (expN_ne_none _ _)]
          exact run _ (by omega)⟩
      · by_cases none : B = []
        · subst none
          refine ⟨a, Or.inr (Or.inl ha'), fun m _ => ?_⟩
          have := node_ne_none ha'.node
          obtain ⟨S, rfl, -⟩ := ha'.node
          unfold Elixir.Module.Types.Descr.«bare_union/2»; simp_all [Erlang.erlang.«==/2»]
        obtain ⟨U, run, pU⟩ := union_pure t _ B (expN_pure ha') pB
        exact ⟨_, Or.inr (Or.inr ⟨U, rfl, pU⟩), fun m hm => by
          obtain ⟨m', rfl, -⟩ := succ m (by omega)
          rw [union_node_l ha'.node m' (expand_isT ha' m') _ (by simp) (map_ne_none none)]
          exact run _ (by omega)⟩
  · -- Inclusions: nodes behave as their expansions.
    obtain ⟨A', cA, ea⟩ : ∃ A', PureC t A' ∧ ∀ m' b, Elixir.Module.Types.Descr.«subtype?/2» (D (m' + 1)) a b =
        Elixir.Module.Types.Descr.«subtype?/2» (D (m' + 1)) A' b := by
      rcases ha with rfl | ha | ⟨A, rfl, pA⟩
      · exact ⟨_, Or.inl rfl, fun _ _ => rfl⟩
      · exact ⟨_, expC ha, fun m' b => sub_node_l ha.node m' (expand_isT ha m') b⟩
      · exact ⟨_, Or.inr ⟨A, rfl, pA⟩, fun _ _ => rfl⟩
    obtain ⟨B', cB, eb⟩ : ∃ B', PureC t B' ∧ ∀ m' a, Elixir.Module.Types.Descr.«subtype?/2» (D (m' + 1)) a b =
        Elixir.Module.Types.Descr.«subtype?/2» (D (m' + 1)) a B' := by
      rcases hb with rfl | hb | ⟨B, rfl, pB⟩
      · exact ⟨_, Or.inl rfl, fun _ _ => rfl⟩
      · exact ⟨_, expC hb, fun m' a => sub_node_r hb.node m' (expand_isT hb m') a⟩
      · exact ⟨_, Or.inr ⟨B, rfl, pB⟩, fun _ _ => rfl⟩
    obtain ⟨s, hs⟩ := sub cA cB
    exact ⟨s, fun m hm => by
      obtain ⟨m', rfl, -⟩ := succ m (by omega); dsimp only; rw [ea, eb]; exact hs _ (by omega)⟩
  · -- Disjointness: the top type checks emptiness, and nodes behave as their expansions otherwise.
    have emptyOf : ∀ {a}, Pure t a → BoolAt 8 (fun m => Elixir.Module.Types.Descr.«empty?/1» (D m) a) := by
      intro a ha
      rcases ha with rfl | ha | ⟨A, rfl, pA⟩
      · exact ⟨Bool.false, fun m _ => by unfold Elixir.Module.Types.Descr.«empty?/1»; rfl⟩
      · exact ⟨Bool.false, fun m hm => by obtain ⟨m', rfl, -⟩ := succ m (by omega); exact empty_any_node ha m'⟩
      · obtain ⟨b, hb⟩ := empty_pure pA []
        exact ⟨b, fun m hm => by unfold Elixir.Module.Types.Descr.«empty?/1»; exact hb m (by omega)⟩
    by_cases bt : b = .atom "term"
    · subst bt
      obtain ⟨s, hs⟩ := emptyOf ha
      exact ⟨s, fun m hm => by dsimp only; rw [disj_term_r]; exact hs m (by omega)⟩
    by_cases at' : a = .atom "term"
    · subst at'
      obtain ⟨s, hs⟩ := emptyOf hb
      exact ⟨s, fun m hm => by dsimp only; rw [disj_term_l]; exact hs m (by omega)⟩
    have stat : ∀ {x}, Pure t x → ∀ X, x = .map X → mapLookup X (.atom "dynamic") = none := by
      intro x hx X e
      rcases hx with rfl | hx | ⟨A, rfl, pA⟩
      · cases e
      · obtain ⟨S, rfl, -⟩ := hx.node; cases e
      · cases e; exact pA.static
    obtain ⟨A', cA, sA, nt, ea⟩ : ∃ A', PureC t A' ∧ (∀ X, A' = .map X → mapLookup X (.atom "dynamic") = none) ∧
        A' ≠ .atom "term" ∧ ∀ m', Elixir.Module.Types.Descr.«disjoint?/2» (D (m' + 1)) a b =
          Elixir.Module.Types.Descr.«disjoint?/2» (D (m' + 1)) A' b := by
      rcases ha with rfl | ha | ⟨A, rfl, pA⟩
      · exact absurd rfl at'
      · exact ⟨_, expC ha, fun X e => by simp [expN] at e; subst e; simp [mapLookup], expN_ne_term _ _,
          fun m' => disj_node_l ha.node m' (expand_isT ha m') b bt (stat hb)⟩
      · exact ⟨_, Or.inr ⟨A, rfl, pA⟩, fun X e => by cases e; exact pA.static, by simp, fun _ => rfl⟩
    obtain ⟨B', cB, eb⟩ : ∃ B', PureC t B' ∧ ∀ m', Elixir.Module.Types.Descr.«disjoint?/2» (D (m' + 1)) A' b =
        Elixir.Module.Types.Descr.«disjoint?/2» (D (m' + 1)) A' B' := by
      rcases hb with rfl | hb | ⟨B, rfl, pB⟩
      · exact absurd rfl bt
      · exact ⟨_, expC hb, fun m' => disj_node_r hb.node m' (expand_isT hb m') A' nt sA⟩
      · exact ⟨_, Or.inr ⟨B, rfl, pB⟩, fun _ => rfl⟩
    obtain ⟨s, hs⟩ := disj cA cB
    exact ⟨s, fun m hm => by
      obtain ⟨m', rfl, -⟩ := succ m (by omega); dsimp only; rw [ea, eb]; exact hs _ (by omega)⟩

theorem node_nonmap {t a : Term} (ha : IsT t a) : ∀ X, a ≠ .map X := by
  obtain ⟨S, rfl, -⟩ := ha.node
  intro X h; cases h

theorem pureDisj (t : Term) : ElemDisj (Pure t) 6 := by
  have pops := pureOk t
  have viaInter : ∀ {a b}, Pure t a → Pure t b → ∀ S : List (Term × Term), (∀ d,
      Elixir.Module.Types.Descr.«disjoint_seen?/3» d a b (.map S) =
        (Elixir.Module.Types.Descr.«bare_intersection/2» d a b).bind
          fun c => Elixir.Module.Types.Descr.«empty_seen?/2» d c (.map S)) →
      BoolAt (6 + 3) (fun m => Elixir.Module.Types.Descr.«disjoint_seen?/3» (D m) a b (.map S)) := by
    intro a b ha hb S eq
    obtain ⟨c, hc, rc⟩ := pops.inter ha hb
    obtain ⟨e, he⟩ := pops.empty hc S
    exact ⟨e, fun m hm => by dsimp only; rw [eq, rc m (by omega)]; exact he m (by omega)⟩
  refine ⟨fun {a b} ha hb S _ => ?_⟩
  rcases ha with rfl | ha' | ⟨A, rfl, pA⟩
  · exact viaInter (Or.inl rfl) hb S fun d => disj_seen_term_l d b _
  · exact viaInter (Or.inr (Or.inl ha')) hb S fun d => disj_seen_nonmap_l d b _ (node_nonmap ha')
  rcases hb with rfl | hb' | ⟨B, rfl, pB⟩
  · exact viaInter (Or.inr (Or.inr ⟨A, rfl, pA⟩)) (Or.inl rfl) S fun d => disj_seen_term_r d _ _
  · exact viaInter (Or.inr (Or.inr ⟨A, rfl, pA⟩)) (Or.inr (Or.inl hb')) S
      fun d => disj_seen_nonmap_r d _ _ (node_nonmap hb')
  obtain ⟨b, hb⟩ := nondisj_fields 3 (FieldP t) A B (.map S) pA.keys pB.keys (fun _ _ h => pA.fields _ _ h)
    (fun _ _ h => pB.fields _ _ h)
    (fun name x y hx hy => by
      obtain ⟨r, run, ok⟩ := interP t name x y hx hy
      exact ⟨r, fun m _ => run _, ok⟩)
    (fun name x hx => (fieldP_empty hx S).mono (by omega))
    (fun name x y nm hx hy => fieldP_disjoint hx hy nm S)
  refine ⟨!b, fun m hm => ?_⟩
  have e := hb m (by omega)
  dsimp only at e ⊢
  rw [disj_seen_maps _ _ _ _ pA.static pB.static, e]
  cases b <;> rfl

section
variable {t : Term} {C : Term → Prop} {K : Nat}

/-! Classes with the node: operations on the node compute on its expansion, which the class holds. -/

/-- A class of maps with the node `t`. -/
def WithNode (t : Term) (C : Term → Prop) (a : Term) : Prop := C a ∨ IsT t a

theorem diff_none (d : Dispatcher) (a b : Term) (bt : b ≠ .atom "term") (none : Term.compare (Term.fuel b (.map [])) b (.map []) = .eq) :
    Elixir.Module.Types.Descr.«bare_difference/2» d a b = .ok a := by
  rw [Elixir.Module.Types.Descr.«bare_difference/2».eq_def]
  cases b
  case atom name =>
    by_cases ht : name = "term"
    · exact absurd (by rw [ht]) bt
    · simp_all [Erlang.erlang.«==/2»]
  all_goals simp_all [Erlang.erlang.«==/2»]

theorem union_none (d : Dispatcher) (a b : Term) (at' : a ≠ .atom "term") (bt : b ≠ .atom "term")
    (none : Term.compare (Term.fuel a (.map [])) a (.map []) = .eq) : Elixir.Module.Types.Descr.«bare_union/2» d a b = .ok b := by
  rw [Elixir.Module.Types.Descr.«bare_union/2».eq_def]
  split
  · exact absurd rfl at'
  · exact absurd rfl bt
  · simp_all [Erlang.erlang.«==/2»]

theorem union_none_r (d : Dispatcher) (a b : Term) (at' : a ≠ .atom "term") (bt : b ≠ .atom "term")
    (na : ¬Term.compare (Term.fuel a (.map [])) a (.map []) = .eq) (none : Term.compare (Term.fuel b (.map [])) b (.map []) = .eq) :
    Elixir.Module.Types.Descr.«bare_union/2» d a b = .ok a := by
  rw [Elixir.Module.Types.Descr.«bare_union/2».eq_def]
  split
  · exact absurd rfl at'
  · exact absurd rfl bt
  · simp_all [Erlang.erlang.«==/2»]

end

theorem PureMap.noList {t : Term} {M : List (Term × Term)} (p : PureMap t M) : PureMap t (noList M) := by
  refine ⟨fun q h => p.keys q (by rw [← noList_lookup M q h]; exact h), fun name w h => ?_⟩
  have := noList_lookup M (.atom name) (by rw [h]; rfl)
  rw [this] at h
  exact p.fields _ _ h

/-- Nested element types of a depth with the recursive node `t`, closed under intersection and difference: at
depth 0, they nest the node, its expansion, and their combinations with basic types. -/
def Closed (t : Term) : Nat → Term → Prop
  | 0 => WithNode t (NestC (Pure t))
  | d + 1 => WithNode t (NestC (Closed t d))

theorem FField.mono {E E' : Term → Prop} (h : ∀ t, E t → E' t) {w : Term} (f : FField E w) : FField E' w := by
  obtain ⟨p, R, rfl, b⟩ := f
  exact ⟨p, R, rfl, fun q v hv => (b q v hv).mono fun t ⟨n, e, k, args, ret, ht, len, ha, hr⟩ =>
    ⟨n, e, k, args, ret, ht, len, fun a ma => h a (ha a ma), h ret hr⟩⟩

/-! The law. -/

theorem Negatable.sem {X : List (Term × Term)} (v : Negatable E X) : Sem E X := by
  refine ⟨fun q h => ?_, fun name x hx => ?_⟩
  · rcases v.keys q h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, by simp [names], rfl⟩
  · rcases v.keys (.atom name) (by simp [hx]) with e | e | e | e | e | e <;> simp only [Term.atom.injEq] at e <;>
      subst e
    · exact Or.inl ⟨rfl, v.bitmap x hx⟩
    · obtain ⟨p, S, rfl, set⟩ := v.atom x hx
      refine Or.inr (Or.inl ⟨rfl, ⟨p, S, rfl, set⟩, atom_nonempty p S fun hp => v.atomUnion S ?_⟩)
      subst hp
      simpa using hx
    · obtain ⟨pos, R, rfl⟩ := v.funs x hx
      exact Or.inr (Or.inr (Or.inl ⟨rfl, pos, R, rfl, fun q w h => v.arities _ hx _ R rfl q w h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, v.lists x hx⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, v.tuples x hx⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, v.maps x hx⟩))))

theorem negation_none_term (δ : Nat) : Elixir.Module.Types.Descr.«bare_negation/1» (D (δ + 100)) (.map []) = .ok (.atom "term") := by
  simp only [Elixir.Module.Types.Descr.«bare_negation/1»]
  unfold Elixir.Module.Types.Descr.«bare_difference/2»
  simp [Erlang.erlang.«==/2»]

theorem equal_self (δ : Nat) (x : Term) : Elixir.Module.Types.Descr.«equal?/2» (D (δ + 100)) x x = .ok (.atom "true") := by
  simp [Elixir.Module.Types.Descr.«equal?/2», Erlang.erlang.«==/2», Std.ReflCmp.compare_self, Lynx.Except.orElse,
    Term.true]

/-- De Morgan's law for any two types of bitmaps, atoms, functions, lists, tuples, and maps. -/
theorem de_morgan_union_law (δ : Nat) (ops : ElemOk E K) (dops : ElemDiff E K) (hK : K ≤ δ + 90) (L R : List (Term × Term)) (vL : Negatable E L) (vR : Negatable E R) :
    (do
      let u ← Elixir.Module.Types.Descr.«bare_union/2» (D (δ + 100)) (.map L) (.map R)
      let a ← Elixir.Module.Types.Descr.«bare_negation/1» (D (δ + 100)) u
      let nl ← Elixir.Module.Types.Descr.«bare_negation/1» (D (δ + 100)) (.map L)
      let nr ← Elixir.Module.Types.Descr.«bare_negation/1» (D (δ + 100)) (.map R)
      let b ← Elixir.Module.Types.Descr.«bare_intersection/2» (D (δ + 100)) nl nr
      Elixir.Module.Types.Descr.«equal?/2» (D (δ + 100)) a b) = .ok (.atom "true") := by
  by_cases eL : L = [] <;> by_cases eR : R = []
  · subst eL eR
    have union : Elixir.Module.Types.Descr.«bare_union/2» (D (δ + 100)) (.map []) (.map []) = .ok (.map []) := by
      unfold Elixir.Module.Types.Descr.«bare_union/2»; simp [Erlang.erlang.«==/2»]
    have inter : Elixir.Module.Types.Descr.«bare_intersection/2» (D (δ + 100)) (.atom "term") (.atom "term") =
        .ok (.atom "term") := by
      unfold Elixir.Module.Types.Descr.«bare_intersection/2»; rfl
    simp [union, negation_none_term, inter, equal_self]
  · subst eL
    obtain ⟨N, neg, -⟩ := sem_neg δ ops.term R vR.sem eR
    have union : Elixir.Module.Types.Descr.«bare_union/2» (D (δ + 100)) (.map []) (.map R) = .ok (.map R) := by
      unfold Elixir.Module.Types.Descr.«bare_union/2»; simp [Erlang.erlang.«==/2»]
    have inter : Elixir.Module.Types.Descr.«bare_intersection/2» (D (δ + 100)) (.atom "term") (.map N) = .ok (.map N) := by
      unfold Elixir.Module.Types.Descr.«bare_intersection/2»; rfl
    simp [union, neg, negation_none_term, inter, equal_self]
  · subst eR
    obtain ⟨N, neg, -⟩ := sem_neg δ ops.term L vL.sem eL
    have union : Elixir.Module.Types.Descr.«bare_union/2» (D (δ + 100)) (.map L) (.map []) = .ok (.map L) := by
      unfold Elixir.Module.Types.Descr.«bare_union/2»
      cases L with
      | nil => exact absurd rfl eL
      | cons e rest => simp [Erlang.erlang.«==/2»]
    have inter : Elixir.Module.Types.Descr.«bare_intersection/2» (D (δ + 100)) (.map N) (.atom "term") = .ok (.map N) := by
      unfold Elixir.Module.Types.Descr.«bare_intersection/2»; rfl
    simp [union, neg, negation_none_term, inter, equal_self]
  · obtain ⟨U, A, NL, NR, B, union, negU, negL, negR, inter, sub₁, sub₂⟩ := de_morgan_sem δ ops dops hK L R vL.sem vR.sem eL eR
    simp only [union, negU, negL, negR, inter, Lynx.Except.ok_bind]
    by_cases c : Term.compare (Term.fuel (.map A) (.map B)) (.map A) (.map B) = .eq <;>
      simp [Elixir.Module.Types.Descr.«equal?/2», sub₁, sub₂, Lynx.Except.orElse, Lynx.Except.andAlso,
        Erlang.erlang.«==/2», c, Term.true, Term.false]

end Elixir.STTDescrProofsTest

namespace Elixir.STTDescrProofsTest
open Lynx Lynx.Term BddProofs

/-- Element types whose emptiness checks are complete: they answer false only for types holding values `V`. -/
structure ElemComplete (E : Term → Prop) (K : Nat) (V : Type) (den : Term → V → Prop)
    (Safe : List (Term × Term) → Prop) : Prop extends ElemSemOps E K V den where
  complete : ∀ {a : Term} {S : List (Term × Term)} {m : Nat}, E a → Safe S → K ≤ m →
    Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S) = .ok (.atom "false") → ∃ v, den a v

theorem ElemSem.complete {E : Term → Prop} {K : Nat} {V : Type} {den : Term → V → Prop}
    {Safe : List (Term × Term) → Prop} (sem : ElemSem E K V den Safe) : ElemComplete E K V den Safe :=
  ⟨sem.toElemSemOps, fun ha hS hm run => Classical.byContradiction fun h =>
    absurd ((sem.empty (b := Bool.false) ha hS hm run).mpr fun v hv => h ⟨v, hv⟩) (by decide)⟩

instance {E : Term → Prop} {K : Nat} {V : Type} {den : Term → V → Prop} {Safe : List (Term × Term) → Prop} :
    CoeOut (ElemComplete E K V den Safe) (ElemSemOps E K V den) := ⟨ElemComplete.toElemSemOps⟩

instance {E : Term → Prop} {K : Nat} {V : Type} {den : Term → V → Prop} {Safe : List (Term × Term) → Prop} :
    Coe (ElemSem E K V den Safe) (ElemComplete E K V den Safe) := ⟨ElemSem.complete⟩

variable {V : Type} {den : Term → V → Prop} {Safe : List (Term × Term) → Prop}

/-- Element-wise intersections of the elements of two tuples hold the values of both, past the shorter one too. -/
theorem zip_sem (ops : ElemOk E K) (sem : ElemSemOps E K V den) {m : Nat} (hm : K + 1 ≤ m) :
    ∀ (l₁ : List Term), (∀ e ∈ l₁, E e) → ∀ (l₂ : List Term), (∀ e ∈ l₂, E e) → ∀ acc : List Term,
      ∃ r : List Term, Elixir.Module.Types.Descr.«zip_intersection/4» (D m) (Term.list l₁) (Term.list l₂)
          (Term.list acc) (.function false "Elixir.Module.Types.Descr" "bare_intersection" 2 #[]) =
          .ok (Term.list (acc.reverse ++ r)) ∧ (∀ e ∈ r, E e) ∧ r.length = max l₁.length l₂.length ∧
        ∀ v, InT den Bool.false r v ↔ InT den Bool.false l₁ v ∧ InT den Bool.false l₂ v := fun l₁ h₁ l₂ h₂ acc =>
  let ⟨r, run, rest⟩ := zip_semU ops sem l₁ h₁ l₂ h₂ acc
  ⟨r, run m hm, rest⟩

open Classical in

theorem list_compare_inT {c : Bool} (sem : ElemSem E K V den Safe) {l l' : List Term} {v : List V}
    (hl : ∀ e ∈ l, E e) (hl' : ∀ e ∈ l', E e)
    (e : compare (fuel (Term.list l) (Term.list l')) (Term.list l) (Term.list l') = .eq) (h : InT den c l' v) :
    InT den c l v := list_compare_inTR (E := E) (den := den) (fun _ _ _ => sem.resp) hl hl' e h

end Elixir.STTDescrProofsTest

namespace Elixir.STTDescrProofsTest
open Lynx Lynx.Term BddProofs

theorem open_leaf_ok {Val : (Term → Bool) → Prop} (resp : ∀ ρ, Val ρ → Resp ρ) {ok : Term → Prop} {d : Dispatcher}
    {sub fo : Term} {kL : Int} (hL : ok (.tuple #[.integer kL, .atom "open", fo]))
    (order : ∀ (k : Int) cl, ok (.tuple #[.integer k, .atom "closed", cl]) →
      Term.compare (Term.fuel (.tuple #[.integer k, .atom "closed", cl]) (.tuple #[.integer kL, .atom "open", fo])) (.tuple #[.integer k, .atom "closed", cl]) (.tuple #[.integer kL, .atom "open", fo]) = .lt)
    (spec : ∀ (k : Int) cl, ok (.tuple #[.integer k, .atom "closed", cl]) → ∃ c : Bool,
      d.pure sub #[cl, fo] = .ok (boolAtom c) ∧ (c = Bool.true → ∀ ρ, Val ρ →
        ρ (.tuple #[.integer k, .atom "closed", cl]) = Bool.true → ρ (.tuple #[.integer kL, .atom "open", fo]) = Bool.true)) :
    ∀ ok₁ b, Bdd ok₁ b → (∀ t, ok₁ t → ok t) → ∃ r,
      Elixir.Module.Types.Descr.«bdd_open_leaf_intersection/3» d b (.tuple #[.integer kL, .atom "open", fo]) sub =
        .ok r ∧ (∀ P : Term → Prop, (∀ t, ok₁ t → P t) → P (.tuple #[.integer kL, .atom "open", fo]) → Bdd P r) ∧
      ∀ ρ, Val ρ → eval ρ r = (eval ρ b && ρ (.tuple #[.integer kL, .atom "open", fo])) := fun ok₁ b wb sub₁ =>
  let ⟨r, run, rest⟩ := open_leaf_okF resp (fun _ : Unit => True) (fun _ => d) hL order
    (fun k cl h => let ⟨c, run, sc⟩ := spec k cl h; ⟨c, fun _ _ => run, sc⟩) ok₁ b wb sub₁
  ⟨r, run () trivial, rest⟩

end Elixir.STTDescrProofsTest

namespace Elixir.STTDescrProofsTest
open Lynx Lynx.Term BddProofs

/-! Optimized unions of tuple literals. -/

theorem plus_one (n : Nat) : Erlang.erlang.«+/2» (.integer (n : Int)) (.integer 1) = .ok (.integer ((n + 1 : Nat) : Int)) := by
  rw [Erlang.erlang.«+/2_integers»]; congr 2

theorem aob_bool (e : Term) : ∃ c : Bool, Elixir.Module.Types.Descr.«atom_or_bitmap_only?/1» e = .ok (boolAtom c) := by
  unfold Elixir.Module.Types.Descr.«atom_or_bitmap_only?/1»
  cases e with
  | map X =>
    simp only
    split
    · simp [Erlang.erlang.«map_size/1»]; exact (Classical.em _).symm
    · split
      · simp [Erlang.erlang.«map_size/1»]; exact (Classical.em _).symm
      · split
        · simp [Erlang.erlang.«map_size/1»]; exact (Classical.em _).symm
        · exact ⟨Bool.false, rfl⟩
  | _ => exact ⟨Bool.false, by simp [getMapKeys]⟩

end Elixir.STTDescrProofsTest

namespace Elixir.STTDescrProofsTest
open Lynx Lynx.Term BddProofs

/-! Completeness of map line emptiness on values. -/

theorem cmp_lt_trans {x y z : Term} (h₁ : Term.compare (Term.fuel x y) x y = .lt) (h₂ : Term.compare (Term.fuel y z) y z = .lt) :
    Term.compare (Term.fuel x z) x z = .lt := Lynx.Term.compare_lt_trans h₁ h₂

end Elixir.STTDescrProofsTest

namespace Elixir.STTDescrProofsTest
open Lynx Lynx.Term BddProofs

/-! Optimized unions of map literals on value maps. -/

/-- Optimized unions of element types are their unions. -/
theorem opt_union_top (n : Nat) {name : String} {w : Term} (hn : topValue name = some w) (S : Term) :
    Elixir.Module.Types.Descr.«opt_union/4» (D (n + 1)) (.atom name) w w S = .ok w := by
  rcases top_cases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [opt_union4_eq _ (Or.inr (Or.inr (Or.inl rfl)))]; exact fun_top_union n
  · rfl
  · have st := strategy_start (D (n + 1)) "open" "open" (Or.inl rfl) (Or.inl rfl) [] []
    simp only [Term.list, List.length_nil, and_self, ite_true] at st
    rw [show Elixir.Module.Types.Descr.«opt_tuple_union_strategy_index/4» (D (n + 1)) .nil .nil (.integer 0)
      (.atom "all_equal") = .ok (.atom "left_subtype_of_right") from index_nil_left _ [] _ _] at st
    simp only [Elixir.Module.Types.Descr.«opt_union/4»]
    unfold Elixir.Module.Types.Descr.«opt_tuple_union/2»
    simp [Erlang.erlang.«=:=/2»]
  · rfl

theorem opt_diff_top (d : Dispatcher) {name : String} {w : Term} (hn : topValue name = some w) (S : Term) :
    Elixir.Module.Types.Descr.«opt_difference/4» d (.atom name) w w S =
      Elixir.Module.Types.Descr.«bare_difference/3» d (.atom name) w w := by
  rcases top_cases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first
    | rfl
    | (simp only [Elixir.Module.Types.Descr.«opt_difference/4», Elixir.Module.Types.Descr.«bare_difference/3»]
       rw [Elixir.Module.Types.Descr.«opt_list_difference/3».eq_def, Elixir.Module.Types.Descr.«list_difference/2».eq_def]
       simp [Erlang.erlang.«=:=/2»])

end Elixir.STTDescrProofsTest

namespace Elixir.STTDescrProofsTest
open Lynx Lynx.Term BddProofs

/-! Optimized intersections of basic types. -/

theorem opt_inter_key (depth : Nat) (name : String) (x y S : Term) (hx : FieldOk name x) (hy : FieldOk name y) :
    ∃ r, Elixir.Module.Types.Descr.«opt_intersection/4» (D depth) (.atom name) x y S = .ok r ∧
      (kept (.atom name, r) = Bool.true → FieldOk name r) ∧
      (name = "bitmap" → ∃ a b : Nat, x = .integer a ∧ y = .integer b ∧ r = .integer ↑(a &&& b)) ∧
      (name = "atom" → ∀ q, amemV (if kept (.atom name, r) then some r else Option.none) q =
        (amemV (some x) q && amemV (some y) q)) ∧
      (name ≠ "bitmap" → name ≠ "atom" → kept (.atom name, r) = Bool.true) := by
  by_cases bf : name = "bitmap" ∨ name = "atom" ∨ name = "fun"
  · obtain ⟨r, run, rest⟩ := inter_key name x y hx hy
    refine ⟨r, ?_, rest⟩
    rw [opt_inter4_eq depth (by rcases bf with rfl | rfl | rfl <;> simp) S]
    exact run _
  · have nb : name ≠ "bitmap" := fun e => bf (Or.inl e)
    have na : name ≠ "atom" := fun e => bf (Or.inr (Or.inl e))
    have nf : name ≠ "fun" := fun e => bf (Or.inr (Or.inr e))
    have tx : topValue name = some x := by
      rcases hx with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, -, t⟩
      · exact absurd e nb
      · exact absurd e na
      · exact t
    have ty : topValue name = some y := by
      rcases hy with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, -, t⟩
      · exact absurd e nb
      · exact absurd e na
      · exact t
    have xy : x = y := by rw [tx] at ty; cases ty; rfl
    subst xy
    have names : name = "list" ∨ name = "tuple" ∨ name = "map" := by
      unfold topValue at tx
      split at tx <;> simp_all
    refine ⟨x, ?_, fun _ => hx, fun e => absurd e nb, fun e => absurd e na, fun _ _ => ?_⟩
    · rcases names with rfl | rfl | rfl <;> simp only [topValue, Option.some.injEq] at tx <;> subst tx <;> rfl
    · rcases names with rfl | rfl | rfl <;> simp [topValue] at tx <;> subst tx <;> simp [kept]

theorem opt_inter_term_l (d : Dispatcher) (x S : Term) :
    Elixir.Module.Types.Descr.«opt_intersection/3» d (.atom "term") x S = .ok x := by
  unfold Elixir.Module.Types.Descr.«opt_intersection/3»; rfl

/-- The intersection function of optimized map leaf intersections. -/
def optMapIFun (S : Term) : Term := .function false "Elixir.Module.Types.Descr" "-opt_map_leaf_intersection/3-fun-0-" 2 #[S]

end Elixir.STTDescrProofsTest

namespace Elixir.STTDescrProofsTest
open Lynx Lynx.Term BddProofs

/-! Lines of BDDs hold what their valuations satisfy. -/

theorem line_inj {a b c d : List Term} (h : Term.tuple #[Term.list a, Term.list b] = .tuple #[Term.list c, Term.list d]) :
    a = c ∧ b = d := by
  simp only [Term.tuple.injEq] at h
  have e₁ : Term.list a = Term.list c := by have := congrArg (fun x : Array Term => x[0]?) h; simpa using this
  have e₂ : Term.list b = Term.list d := by have := congrArg (fun x : Array Term => x[1]?) h; simpa using this
  exact ⟨list_inj e₁, list_inj e₂⟩

/-- Valuations that satisfy a line of a BDD satisfy the BDD. -/
theorem dnf_sat {ok : Term → Prop} {r : Term} (wr : Bdd ok r) :
    ∀ (acc pos negs : List Term), ∃ lines : List Term,
      Elixir.Module.Types.Descr.«bdd_to_dnf/4» (Term.list acc) (Term.list pos) (Term.list negs) r =
        .ok (Term.list lines) ∧
      ∀ l ∈ lines, l ∈ acc ∨ ∀ ρ, LineSat ρ l → (∀ t ∈ pos, ρ t = Bool.true) ∧ (∀ t ∈ negs, ρ t = Bool.false) ∧
        eval ρ r = Bool.true := by
  refine Bdd.induction (P := fun ok r => ∀ (acc pos negs : List Term), ∃ lines : List Term,
      Elixir.Module.Types.Descr.«bdd_to_dnf/4» (Term.list acc) (Term.list pos) (Term.list negs) r =
        .ok (Term.list lines) ∧
      ∀ l ∈ lines, l ∈ acc ∨ ∀ ρ, LineSat ρ l → (∀ t ∈ pos, ρ t = Bool.true) ∧ (∀ t ∈ negs, ρ t = Bool.false) ∧
        eval ρ r = Bool.true) ?_ ?_ ?_ ?_ ok r wr
  · intro ok acc pos negs
    refine ⟨.tuple #[Term.list pos, Term.list negs] :: acc, by
      simp [Elixir.Module.Types.Descr.«bdd_to_dnf/4», Term.list], fun l m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · refine Or.inr fun ρ ⟨P, N, e, hP, hN⟩ => ?_
      obtain ⟨rfl, rfl⟩ := line_inj e
      exact ⟨hP, hN, by simp⟩
    · exact Or.inl m
  · intro ok acc pos negs
    exact ⟨acc, by simp [Elixir.Module.Types.Descr.«bdd_to_dnf/4»], fun l m => Or.inl m⟩
  · intro ok k x y _ acc pos negs
    refine ⟨.tuple #[Term.list (.tuple #[.integer k, x, y] :: pos), Term.list negs] :: acc, by
      simp [Elixir.Module.Types.Descr.«bdd_to_dnf/4», Term.list], fun l m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · refine Or.inr fun ρ ⟨P, N, e, hP, hN⟩ => ?_
      obtain ⟨rfl, rfl⟩ := line_inj e
      exact ⟨fun t mt => hP t (List.mem_cons_of_mem _ mt), hN, by simp [hP _ List.mem_cons_self]⟩
    · exact Or.inl m
  · intro ok h lit c u d _ _ hc hu hd ic iu id acc pos negs
    obtain ⟨l₁, r₁, h₁⟩ := iu acc pos negs
    obtain ⟨l₂, r₂, h₂⟩ := ic l₁ (lit :: pos) negs
    obtain ⟨l₃, r₃, h₃⟩ := id l₂ pos (lit :: negs)
    refine ⟨l₃, ?_, fun l m => ?_⟩
    · simp only [Term.list] at r₁ r₂ r₃ ⊢
      simp [Elixir.Module.Types.Descr.«bdd_to_dnf/4», r₁, r₂, r₃]
    rcases h₃ l m with m₂ | s₃
    · rcases h₂ l m₂ with m₁ | s₂
      · rcases h₁ l m₁ with m₀ | s₁
        · exact Or.inl m₀
        · refine Or.inr fun ρ sat => ?_
          obtain ⟨p, n, e⟩ := s₁ ρ sat
          exact ⟨p, n, by simp [e]⟩
      · refine Or.inr fun ρ sat => ?_
        obtain ⟨p, n, e⟩ := s₂ ρ sat
        exact ⟨fun t mt => p t (List.mem_cons_of_mem _ mt), n, by simp [p lit List.mem_cons_self, e]⟩
    · refine Or.inr fun ρ sat => ?_
      obtain ⟨p, n, e⟩ := s₃ ρ sat
      exact ⟨p, fun t mt => n t (List.mem_cons_of_mem _ mt), by simp [n lit List.mem_cons_self, e]⟩

/-! Non-empty lists of values: their elements and their tail, which is never a non-empty list. -/

variable {E : Term → Prop} {K : Nat} {V : Type} {den : Term → V → Prop} {Safe : List (Term × Term) → Prop}

open Classical in

/-- `non_empty_list_literals_intersection/2` intersects the positive literals of a line, or finds them empty. -/
theorem literals_val (ops : ElemOk E K) (sem : ElemSem E K V den Safe) (S : List (Term × Term)) (pos : List Term)
    (lits : ∀ t ∈ pos, LLit E t) :
    (∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«non_empty_list_literals_intersection/2» (D m) (Term.list pos)
      (.map S) = .ok (.atom "empty")) ∨
    ∃ a b, E a ∧ E b ∧ (∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«non_empty_list_literals_intersection/2» (D m)
      (Term.list pos) (.map S) = .ok (.tuple #[a, b])) ∧
      ∀ v : LV V, ((∀ x ∈ v.xs, den a x) ∧ den b v.last) ↔ ∀ t ∈ pos, LLitSem den t v := by
  obtain ⟨a, b, ha, hb, fold, semf⟩ := lits_sem ops sem.toElemSemOps pos lits _ _ ops.term ops.term
  obtain ⟨ea, hea⟩ := ops.empty ha S
  obtain ⟨eb, heb⟩ := ops.empty hb S
  have foldEq : ∀ d, Erlang.lists.«foldl/3» d litsFun (.tuple #[.atom "term", .atom "term"]) (Term.list pos) =
      Erlang.lists.«foldl_1/3» d litsFun (.tuple #[.atom "term", .atom "term"]) (Term.list pos) := by
    intro d
    cases pos with
    | nil =>
      rw [Erlang.lists.«foldl_1/3».eq_def]
      simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», litsFun]
    | cons t rest =>
      conv => rhs; rw [Erlang.lists.«foldl_1/3».eq_def]
      simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», litsFun]
  have unfold : ∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«non_empty_list_literals_intersection/2» (D m)
      (Term.list pos) (.map S) = if ea || eb then .ok (.atom "empty") else .ok (.tuple #[a, b]) := by
    intro m hm
    have f := fold m hm
    have e₁ := hea m (by omega)
    have e₂ := heb m (by omega)
    unfold Elixir.Module.Types.Descr.«non_empty_list_literals_intersection/2»
    have f' : Erlang.lists.«foldl/3» (D m) (.function false "Elixir.Module.Types.Descr"
        "-non_empty_list_literals_intersection/2-fun-0-" 2 #[]) (.tuple #[.atom "term", .atom "term"])
        (Term.list pos) = .ok (.tuple #[a, b]) := by rw [← litsFun, foldEq, f]
    simp only [pure_bind, f', Lynx.Except.ok_bind, e₁, e₂, Elixir.STTDescrProofsTest.orElse_bool]
    cases ea <;> cases eb <;> simp [boolAtom, isMember]
  by_cases e : (ea || eb) = Bool.true
  · exact Or.inl fun m hm => by rw [unfold m hm, ite_eq_left e]
  · refine Or.inr ⟨a, b, ha, hb, fun m hm => by rw [unfold m hm, ite_eq_right e], fun v => ?_⟩
    rw [semf v]
    exact ⟨fun h => h.2, fun h => ⟨⟨fun x _ => sem.term x, sem.term _⟩, h⟩⟩

end Elixir.STTDescrProofsTest

namespace Elixir.STTDescrProofsTest
open Lynx Lynx.Term BddProofs

theorem lt_true {a b : Term} (h : Erlang.erlang.«</2» a b = .ok Term.true) : Term.compare (Term.fuel a b) a b = .lt := by
  refine Classical.byContradiction fun ne => ?_
  simp [Erlang.erlang.«</2», ne, Term.true] at h

theorem is_atom_true {a : Term} (h : Erlang.erlang.«is_atom/1» a = .ok Term.true) : ∃ s : String, a = .atom s := by
  cases a <;> simp_all [Erlang.erlang.«is_atom/1», Term.true]

/-- The keys `sorted_keys?/1` checks: atoms in increasing order. -/
theorem sorted_keys_spec : ∀ l : List (Term × Term), «sorted_keys?/1» (fieldsTerm l) = .ok Term.true →
    (∀ e ∈ l, ∃ s : String, e.1 = .atom s) ∧ l.Pairwise (fun a b => Term.compare (Term.fuel a.1 b.1) a.1 b.1 = .lt)
  | [], _ => ⟨by simp, by simp⟩
  | [(k, v)], h => by
    rw [«sorted_keys?/1».eq_def] at h
    simp only [fieldsTerm, List.map, Term.list] at h
    exact ⟨by simpa using is_atom_true h, by simp⟩
  | (k, v) :: (k', v') :: rest, h => by
    rw [«sorted_keys?/1».eq_def] at h
    simp only [fieldsTerm, List.map, Term.list] at h
    simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
    obtain ⟨⟨ha, hlt⟩, hr⟩ := h
    obtain ⟨keys, pw⟩ := sorted_keys_spec ((k', v') :: rest) (by simpa [fieldsTerm, Term.list] using hr)
    have lt := lt_true (by simpa [Term.true] using hlt)
    refine ⟨fun e me => ?_, List.pairwise_cons.mpr ⟨fun e me => ?_, pw⟩⟩
    · rcases List.mem_cons.mp me with rfl | me
      · exact is_atom_true (by simpa [Term.true] using ha)
      · exact keys e me
    · rcases List.mem_cons.mp me with rfl | me
      · exact lt
      · exact cmp_lt_trans lt ((List.pairwise_cons.mp pw).1 e me)

end Elixir.STTDescrProofsTest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Element types of values: the interface each nesting level provides to the next. -/

/-- The optimized unions of elements at the seen set `S` (the part of `OptAt` unions need). -/
structure OptUAt (A B E : Term → Prop) (V : Type) (den : Term → V → Prop) (K : Nat) (S : List (Term × Term)) : Prop where
  opt_unionU : ∀ {a b}, A a → B b → ∃ c, E c ∧
    (∀ m, K ≤ m → Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map S) = .ok c) ∧ ∀ v, den c v ↔ den a v ∨ den b v

section
variable {A B E Ein : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat} {S : List (Term × Term)}

/-! The per-call-depth forms of the uniform operations. -/

theorem OptAt.opt_union (oa : OptAt A B E V den K S) {a b m} (ha : A a) (hb : B b) (hm : K ≤ m) : ∃ c, E c ∧
    Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map S) = .ok c ∧ ∀ v, den c v ↔ den a v ∨ den b v :=
  let ⟨c, hc, run, sem⟩ := oa.opt_unionU ha hb; ⟨c, hc, run m hm, sem⟩

theorem OptAt.opt_inter (oa : OptAt A B E V den K S) {a b m} (ha : A a) (hb : B b) (hm : K ≤ m) : ∃ c, E c ∧
    Elixir.Module.Types.Descr.«opt_intersection/3» (D m) a b (.map S) = .ok c ∧ ∀ v, den c v ↔ den a v ∧ den b v :=
  let ⟨c, hc, run, sem⟩ := oa.opt_interU ha hb; ⟨c, hc, run m hm, sem⟩

theorem OptAt.opt_diff (oa : OptAt A B E V den K S) {a b m} (ha : A a) (hb : B b) (hm : K ≤ m) : ∃ c, E c ∧
    Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c ∧ ∀ v, den c v ↔ den a v ∧ ¬den b v :=
  let ⟨c, hc, run, sem⟩ := oa.opt_diffU ha hb; ⟨c, hc, run m hm, sem⟩

theorem OptIAt.opt_inter (oa : OptIAt A B E V den K S) {a b m} (ha : A a) (hb : B b) (hm : K ≤ m) : ∃ c, E c ∧
    Elixir.Module.Types.Descr.«opt_intersection/3» (D m) a b (.map S) = .ok c ∧ ∀ v, den c v ↔ den a v ∧ den b v :=
  let ⟨c, hc, run, sem⟩ := oa.opt_interU ha hb; ⟨c, hc, run m hm, sem⟩

theorem OptUAt.opt_union (oa : OptUAt A B E V den K S) {a b m} (ha : A a) (hb : B b) (hm : K ≤ m) : ∃ c, E c ∧
    Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map S) = .ok c ∧ ∀ v, den c v ↔ den a v ∨ den b v :=
  let ⟨c, hc, run, sem⟩ := oa.opt_unionU ha hb; ⟨c, hc, run m hm, sem⟩

theorem FuseAt.fuse (fu : FuseAt Ein E V den K) {a b} (n : Int) {m} (ha : Ein a) (hb : E b)
    (ne : compareExact (fuel a b) a b ≠ .eq) (hm : K ≤ m) : ∃ r,
    Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3» (D m) a b (.integer n) = .ok r ∧
    (r = .atom "nil" ∨ (E r ∧ ∀ v, den r v ↔ den a v ∨ den b v)) :=
  let ⟨r, run, out⟩ := fu.fuseU n ha hb ne; ⟨r, run m hm, out⟩

theorem OptAt.toU (oa : OptAt A B E V den K S) : OptUAt A B E V den K S := ⟨oa.opt_unionU⟩

end

theorem OptSeen.mono {F G : List (Term × Term) → Prop} {S : List (Term × Term)} {op : String} {P Q : Term → Prop}
    (oe : OptSeen F S op P Q) (h : ∀ S, F S → G S) : OptSeen G S op P Q :=
  fun a b S' pa pb run => h S' (oe a b S' pa pb run)

section
variable {nd : Term} {E Ein : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

theorem EF.opt_union (ef : EF nd E V den tl K) {a b} (S : List (Term × Term)) {m} (ha : E a) (hb : E b) (hm : K ≤ m) :
    ∃ c, E c ∧ Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map S) = .ok c ∧
      ∀ v, den c v ↔ den a v ∨ den b v :=
  let ⟨c, hc, run, sem⟩ := ef.opt_unionU S ha hb; ⟨c, hc, run m hm, sem⟩

theorem EF.opt_inter (ef : EF nd E V den tl K) {a b} (S : List (Term × Term)) {m} (ha : E a) (hb : E b) (hm : K ≤ m) :
    ∃ c, E c ∧ Elixir.Module.Types.Descr.«opt_intersection/3» (D m) a b (.map S) = .ok c ∧
      ∀ v, den c v ↔ den a v ∧ den b v :=
  let ⟨c, hc, run, sem⟩ := ef.opt_interU S ha hb; ⟨c, hc, run m hm, sem⟩

theorem EF.opt_diff (ef : EF nd E V den tl K) {a b} (S : List (Term × Term)) {m} (ha : E a) (hb : E b) (hm : K ≤ m) :
    ∃ c, E c ∧ Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c ∧
      ∀ v, den c v ↔ den a v ∧ ¬den b v :=
  let ⟨c, hc, run, sem⟩ := ef.opt_diffU S ha hb; ⟨c, hc, run m hm, sem⟩

theorem EF.fuse (ef : EF nd E V den tl K) {a b} (n : Int) {m} (ha : E a) (hb : E b)
    (ne : compareExact (fuel a b) a b ≠ .eq) (hm : K ≤ m) : ∃ r,
    Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3» (D m) a b (.integer n) = .ok r ∧
    (r = .atom "nil" ∨ (E r ∧ ∀ v, den r v ↔ den a v ∨ den b v)) :=
  let ⟨r, run, out⟩ := ef.fuseU n ha hb ne; ⟨r, run m hm, out⟩

theorem EF.optSeenU (ef : EF nd E V den tl K) (S : List (Term × Term)) (op : String) (P Q : Term → Prop) :
    OptSeen (OptUAt E E E V den K) S op P Q :=
  fun _ _ S' _ _ _ => (ef.optAt S').toU

theorem EF.jops (ef : EF nd E V den tl K) (N : Nat) : ElemDisj (EB E N) K :=
  ⟨fun ha hb S _ => let ⟨s, run, _⟩ := ef.sdisj S ha.1 hb.1; ⟨s, fun m hm => run m (by omega)⟩⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Flat element types: the bottom nesting level, whose values are bits, atoms, and the kinds of other values. -/

/-- Maps of size one hold a single key, up to exact equality. -/
theorem size_one_keys {A : List (Term × Term)} (h : Erlang.erlang.«map_size/1» (.map A) = .ok (.integer 1))
    {q q' x x' : Term} (hx : mapLookup A q = some x) (hx' : mapLookup A q' = some x') : compareExact (fuel q q') q q' = .eq := by
  simp only [Erlang.erlang.«map_size/1», Except.ok.injEq, Term.integer.injEq, equalExact_eq_decide] at h
  have mem : ∀ {q x}, mapLookup A q = some x → ∃ e ∈ A, compareExact (fuel q e.1) q e.1 = .eq := by
    intro q x hq
    simp only [mapLookup, Option.map_eq_some_iff, equalExact_eq_decide] at hq
    obtain ⟨e, he, -⟩ := hq
    exact ⟨e, List.mem_of_find?_eq_some he, by simpa using List.find?_some he⟩
  obtain ⟨e, me, qe⟩ := mem hx
  obtain ⟨e', me', qe'⟩ := mem hx'
  cases A with
  | nil => simp at me
  | cons e₀ rest =>
    simp only [List.map_cons, List.eraseDupsBy_cons, List.length_cons] at h
    have none : List.filter (fun b => decide ((decide (compareExact (fuel b e₀.1) b e₀.1 = .eq)) = Bool.false)) (rest.map Prod.fst) = [] := by
      cases hf : List.filter (fun b => decide ((decide (compareExact (fuel b e₀.1) b e₀.1 = .eq)) = Bool.false)) (rest.map Prod.fst) with
      | nil => rfl
      | cons a as =>
        exfalso
        rw [hf, List.eraseDupsBy_cons] at h
        simp at h
        omega
    have all : ∀ f ∈ e₀ :: rest, compareExact (fuel f.1 e₀.1) f.1 e₀.1 = .eq := by
      intro f mf
      rcases List.mem_cons.mp mf with rfl | mf
      · simp
      · have := List.filter_eq_nil_iff.mp none f.1 (List.mem_map.mpr ⟨f, mf, rfl⟩)
        simpa using this
    exact Lynx.Term.compareExact_eq_trans (Lynx.Term.compareExact_eq_trans qe (all e me))
      (Lynx.Term.compareExact_eq_symm (Lynx.Term.compareExact_eq_trans qe' (all e' me')))

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Optimized unions of tuple literals of element types. -/

variable {nd : Term} {E Ein : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

theorem sub_bool (ef : OptBase E V den K) {m : Nat} (hm : K ≤ m) {a b : Term} (ha : E a) (hb : E b) :
    ∃ s : Bool, Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (boolAtom s) ∧ (s = Bool.true → (SubD den) a b) := by
  obtain ⟨s, hs, sound⟩ := ef.sub ha hb
  exact ⟨s, hs m hm, sound⟩

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Fusing tuple literals of element types. -/

variable {nd : Term} {E Ein : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

theorem fuse_elements_sem (ef : OptBase E V den K) (inc : ∀ {a}, Ein a → E a) (fu : FuseAt Ein E V den K)
    {m : Nat} (hm : K ≤ m) (n : Int) :
    ∀ (e₁ e₂ acc : List Term), (∀ e ∈ e₁, Ein e) →
    (∀ e ∈ e₂, E e) → (∀ e ∈ acc, E e) → ∃ r,
      Elixir.Module.Types.Descr.«opt_tuple_fuse_elements/4» (D m) (Term.list e₁) (Term.list e₂) (Term.list acc)
        (.integer n) = .ok r ∧
      (r = .atom "nil" ∨ ∃ l, r = Term.list l ∧ (∀ e ∈ l, E e) ∧ List.length l = acc.length + e₁.length ∧
        ∀ c v, InT den c l v ↔ InT den c (acc.reverse ++ e₁) v ∨ InT den c (acc.reverse ++ e₂) v) :=
  fun e₁ e₂ acc h₁ h₂ ha => let ⟨r, run, out⟩ := fuse_elements_semU ef inc fu n e₁ e₂ acc h₁ h₂ ha; ⟨r, run m hm, out⟩

/-! Optimized unions of tuple types of flat element types. -/

/-- Optimized unions of tuple types of element types hold the tuples of either, at a call depth. -/
theorem opt_tuple_union_sem (ef : OptBase E V den K) (inc : ∀ {a}, Ein a → E a) (fu : FuseAt Ein E V den K)
    {m : Nat} (hm : K ≤ m) {x y : Term} (hx₀ : TField Ein x) (hy₀ : TField Ein y) :
    ∃ r, Elixir.Module.Types.Descr.«opt_tuple_union/2» (D m) x y = .ok r ∧ TField E r ∧
      ∀ v, denTF E den r v = (denTF E den x v || denTF E den y v) :=
  let ⟨r, run, rest⟩ := opt_tuple_union_semU ef inc fu hx₀ hy₀; ⟨r, run m hm, rest⟩

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Optimized intersections of tuple types of element types on tuples of values. -/

variable {nd : Term} {E Ein : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

theorem EF.empty_pub (ef : EF nd E V den tl K) {a : Term} (ha : E a) :
    ∃ b : Bool, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) a = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ v, ¬den a v) := ef.optBase.empty_pub ha

/-! Clauses of `opt_tuple_intersection/3`. -/

/-- Optimized intersections of tuple types hold the tuples of both, at a call depth. -/
theorem opt_tuple_inter_val (ef : OptBase E V den K) (inc : ∀ {a}, Ein a → E a) {P : Term → Prop}
    (hP : ∀ {t}, P t → TLit Ein t) {m : Nat} (hm : K + 3 ≤ m)
    {x y : Term} (fx₀ : OField P x) (fy₀ : OField P y) (S : List (Term × Term))
    (oe : OptSeen (OptIAt Ein Ein E V den K) S "tuple_intersection" P P) :
    ∃ r, Elixir.Module.Types.Descr.«opt_tuple_intersection/3» (D m) x y (.map S) = .ok r ∧ TField E r ∧
      ∀ v, denTF E den r v = (denTF E den x v && denTF E den y v) :=
  let ⟨r, run, rest⟩ := opt_tuple_inter_valU ef inc hP fx₀ fy₀ S oe; ⟨r, run m hm, rest⟩

end Elixir.STTDescrProofsTest.Nest
