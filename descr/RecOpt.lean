module

public import Erlang.program
public import RecOptBase

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Optimized operations on the types of a recursive group: they run and compute unions, intersections and
differences, at every seen set, by induction on how many keys of a finite universe of walk keys the seen set has not
seen yet. -/

/-- A run the same at every call depth from `K` as at `K` gives the same result at every call depth from `K`. -/
theorem uni_ref {ε α : Type} {K : Nat} {f : Nat → Except ε α} {Q : α → Prop} (key : ∀ m, K ≤ m → f m = f K)
    (h : ∃ r, f K = .ok r ∧ Q r) : ∃ r, (∀ m, K ≤ m → f m = .ok r) ∧ Q r :=
  let ⟨r, run, q⟩ := h; ⟨r, fun m hm => (key m hm).trans run, q⟩

/-! The keys of optimized walks. -/

/-- The operations whose walks put keys `{op, bdd1, bdd2}` in seen sets. -/
def optOps : List String :=
  ["tuple_intersection", "list_intersection", "list_difference", "map_union", "map_intersection", "map_difference"]

/-- The keys of optimized walks on literals of `L`. -/
def optUniv (L : List Term) : List Term :=
  optOps.flatMap fun op => L.flatMap fun a => L.map fun b => .tuple #[.atom op, a, b]

theorem mem_optUniv {L : List Term} {op : String} {a b : Term} (hop : op ∈ optOps) (ha : a ∈ L) (hb : b ∈ L) :
    .tuple #[.atom op, a, b] ∈ optUniv L := by
  simp only [optUniv, List.mem_flatMap, List.mem_map]
  exact ⟨op, hop, a, ha, b, hb, rfl⟩

theorem seenK_of_lookup {S : List (Term × Term)} {k : Term} (h : mapLookup S k = Option.none) : seenK S k = Bool.false := by
  simp only [mapLookup, Option.map_eq_none_iff, List.find?_eq_none, equalExact_eq_decide, decide_eq_true_eq] at h
  simp only [seenK, List.any_eq_false, decide_eq_true_eq]
  exact fun e me => h e me

/-- A walk key put by `opt_bdd_seen/4` was not seen, and the new seen set puts it. -/
theorem opt_seen_put {S S' : List (Term × Term)} {op a b : Term}
    (h : Elixir.Module.Types.Descr.«opt_bdd_seen/4» (.map S) op a b = .ok (.tuple #[.atom "ok", .map S'])) :
    seenK S (.tuple #[op, a, b]) = Bool.false ∧
      Erlang.maps.«put/3» (.tuple #[op, a, b]) (.atom "true") (.map S) = .ok (.map S') := by
  unfold Elixir.Module.Types.Descr.«opt_bdd_seen/4» at h
  cases hl : mapLookup S (.tuple #[op, a, b]) with
  | none =>
    simp [getMapKeys_single, hl, Erlang.maps.«put/3»] at h
    refine ⟨seenK_of_lookup hl, ?_⟩
    simp [Erlang.maps.«put/3», h]
  | some w => simp [getMapKeys_single, hl] at h

/-- Walk keys on literals of `L` leave fewer keys of the universe to see. -/
theorem opt_left_lt {L : List Term} {S S' : List (Term × Term)} {op : String} {a b : Term} (hop : op ∈ optOps)
    (ha : a ∈ L) (hb : b ∈ L)
    (h : Elixir.Module.Types.Descr.«opt_bdd_seen/4» (.map S) (.atom op) a b = .ok (.tuple #[.atom "ok", .map S'])) :
    left (optUniv L) S' < left (optUniv L) S := by
  obtain ⟨fresh, put⟩ := opt_seen_put h
  exact put_left (mem_optUniv hop ha hb) fresh put


/-! The top type and the empty type: closed under the plain and optimized operations, at every seen set. -/

/-- The top type and the empty type. -/
def TN (e : Term) : Prop := e = .atom "term" ∨ e = .map []

theorem tn_term : TN (.atom "term") := Or.inl rfl
theorem tn_none : TN (.map []) := Or.inr rfl

theorem none_ne_term : (Term.map [] : Term) ≠ .atom "term" := by simp

theorem none_cmp_none : Term.compare (Term.fuel (Term.map []) (Term.map [])) (Term.map []) (Term.map []) = .eq :=
  compare_self _

theorem inter_none_none (d : Dispatcher) :
    Elixir.Module.Types.Descr.«bare_intersection/2» d (.map []) (.map []) = .ok (.map []) := by
  unfold Elixir.Module.Types.Descr.«bare_intersection/2»
  simp [getMapKeys_single, mapLookup]
  unfold Elixir.Module.Types.Descr.«symmetrical_intersection/3»
  simp [Erlang.maps.«intersect_with/3», Erlang.maps.«filter/2»]
  simp [List.reduceOption, mapEntries_nil]

theorem opt_inter_none_none (d : Dispatcher) (S : Term) :
    Elixir.Module.Types.Descr.«opt_intersection/3» d (.map []) (.map []) S = .ok (.map []) := by
  unfold Elixir.Module.Types.Descr.«opt_intersection/3»
  simp [getMapKeys_single, mapLookup]
  unfold Elixir.Module.Types.Descr.«symmetrical_intersection/3»
  simp [Erlang.maps.«intersect_with/3», Erlang.maps.«filter/2»]
  simp [List.reduceOption, mapEntries_nil]

theorem opt_diff_term_r (d : Dispatcher) (a S : Term) :
    Elixir.Module.Types.Descr.«opt_difference/3» d a (.atom "term") S = .ok (.map []) := by
  unfold Elixir.Module.Types.Descr.«opt_difference/3»; rfl

section
variable {V : Type} {den : Term → V → Prop} (dt : ∀ v, den (.atom "term") v) (dn0 : ∀ v, ¬den (.map []) v)
include dt dn0

/-- The optimized operations on the top and empty types, at every seen set. -/
theorem tn_optAt (K : Nat) (S : List (Term × Term)) : OptAt TN TN TN V den K S where
  opt_unionU := fun {a b} ha hb => by
    rcases ha with rfl | rfl
    · exact ⟨_, tn_term, fun _ _ => opt_union_term_left _ _ _, fun v => ⟨fun _ => Or.inl (dt v), fun _ => dt v⟩⟩
    rcases hb with rfl | rfl
    · exact ⟨_, tn_term, fun _ _ => opt_union_term_r _ _ _, fun v => ⟨fun _ => Or.inr (dt v), fun _ => dt v⟩⟩
    · exact ⟨_, tn_none, fun _ _ => opt_union_none_l _ none_ne_term none_ne_term none_cmp_none,
        fun v => ⟨Or.inr, fun h => h.elim id id⟩⟩
  opt_interU := fun {a b} ha hb => by
    rcases ha with rfl | rfl
    · exact ⟨b, hb, fun _ _ => opt_inter_term_l _ _ _, fun v => ⟨fun h => ⟨dt v, h⟩, fun h => h.2⟩⟩
    rcases hb with rfl | rfl
    · exact ⟨_, tn_none, fun _ _ => opt_inter_term_r _ _ _, fun v => ⟨fun h => ⟨h, dt v⟩, fun h => h.1⟩⟩
    · exact ⟨_, tn_none, fun _ _ => opt_inter_none_none _ _, fun v => ⟨fun h => ⟨h, h⟩, fun h => h.1⟩⟩
  opt_diffU := fun {a b} ha hb => by
    rcases hb with rfl | rfl
    · exact ⟨_, tn_none, fun _ _ => opt_diff_term_r _ _ _, fun v => ⟨fun h => absurd h (dn0 v), fun h => absurd (dt v) h.2⟩⟩
    · exact ⟨a, ha, fun _ _ => opt_diff_none_r _ none_ne_term none_cmp_none, fun v => ⟨fun h => ⟨h, dn0 v⟩, fun h => h.1⟩⟩

end

/-- The facts the optimized operations need hold of the top and empty types of any element types. -/
theorem OptBase.tn {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat} (ef : OptBase E V den K)
    (sub : ∀ {a}, TN a → E a) : OptBase TN V den K where
  term := tn_term
  den_term := ef.den_term
  static := fun h => ef.static (sub h)
  inhabited := ef.inhabited
  resp := fun he he' c d => ef.resp (sub he) (sub he') c d
  union := fun {a b} ha hb => by
    obtain ⟨c, -, run, sem⟩ := ef.union (sub ha) (sub hb)
    have r := run K (Nat.le_refl _)
    refine ⟨c, ?_, run, sem⟩
    rcases ha with rfl | rfl
    · rw [union_term_l] at r; cases r; exact tn_term
    rcases hb with rfl | rfl
    · rw [union_any_term] at r; cases r; exact tn_term
    · rw [union_none_l _ none_ne_term] at r; cases r; exact tn_none
  inter := fun {a b} ha hb => by
    obtain ⟨c, -, run, sem⟩ := ef.inter (sub ha) (sub hb)
    have r := run K (Nat.le_refl _)
    refine ⟨c, ?_, run, sem⟩
    rcases ha with rfl | rfl
    · rw [show Elixir.Module.Types.Descr.«bare_intersection/2» (D K) (.atom "term") b = .ok b by
        unfold Elixir.Module.Types.Descr.«bare_intersection/2»; rfl] at r
      cases r; exact hb
    rcases hb with rfl | rfl
    · rw [inter_term_right] at r; cases r; exact tn_none
    · rw [inter_none_none] at r; cases r; exact tn_none
  diff := fun {a b} ha hb => by
    obtain ⟨c, -, run, sem⟩ := ef.diff (sub ha) (sub hb)
    have r := run K (Nat.le_refl _)
    refine ⟨c, ?_, run, sem⟩
    rcases hb with rfl | rfl
    · rw [diff_term_right] at r; cases r; exact tn_none
    · rw [diff_none_r] at r; cases r; exact ha
  empty := fun S h => ef.empty S (sub h)
  sub := fun ha hb => ef.sub (sub ha) (sub hb)
  disj := fun ha hb => ef.disj (sub ha) (sub hb)
  esub := fun S ha hb => ef.esub S (sub ha) (sub hb)
  gsub := fun S ha hb => ef.gsub S (sub ha) (sub hb)
  none := tn_none
  pos := ef.pos


/-! Map fields of the group's own types are top: their optimized operations stay among fields of the top and empty
types, whose values the class decides. -/

section
variable {V : Type} {E E' : Term → Prop} {den : Term → V → Prop}

theorem valM_sub (sub : ∀ e, E e → E' e)
    (lit' : ∀ {w : MW V} {t : Term}, MapLitV E' t → valM E' den w t = Bool.true → NSem den t w)
    {w : MW V} {t : Term} (ht : MapLitV E t) : valM E den w t = valM E' den w t := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    simp only [valM, decide_eq_true_eq] at h ⊢
    obtain ⟨t', e, h', n⟩ := h
    exact ⟨t', e, MapLitV.mono sub h', n⟩
  · intro h
    exact valM_true ht (lit' (MapLitV.mono sub ht) h)

theorem denMF_sub (sub : ∀ e, E e → E' e)
    (lit' : ∀ {w : MW V} {t : Term}, MapLitV E' t → valM E' den w t = Bool.true → NSem den t w)
    {x : Term} (hx : MField E x) (w : MW V) : denMF E den x w = denMF E' den x w := by
  rcases hx with ⟨k, rfl⟩ | wx
  · rw [denMF_top, denMF_top]
  · simp only [denMF]
    rw [denO_bdd mlit_not wx, denO_bdd mlit_not (wx.mono fun _ h => MLit.mono sub h),
      eval_ext wx fun t ht => valM_sub sub lit' ht.1]

end

/-- The top function type is in the function class of every semantic class. -/
theorem GClass.ftop {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {K : Nat}
    (gc : GClass Fn Nd Ty exp K) : ∀ {x}, FunTop x → Fn x := fun {_} h => (show _ = funTopT from h) ▸ gc.fn.top

/-- Semantic types unfold, the top type included, to map types holding the same values. -/
theorem eld_unfTF {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {K : Nat}
    (gc : GClass Fn Nd Ty exp K) {a : Term} (ha : Ty a) :
    ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧
      DescrC Fn (TField Ty) (LF Ty) (MField Ty) A ∧
      (∀ w, gdw Ty Nd exp a w ↔ gdw Ty Nd exp (.map A) w) := by
  by_cases ta : a = .atom "term"
  · subst ta
    obtain ⟨T, term, -⟩ := unfolded_term_fields
    obtain ⟨-, sT⟩ := gdw_unfolded_term gc term ⟨GVal.atm .nil, wf_atm _⟩
    exact ⟨T, fun m _ => Or.inl ⟨rfl, term⟩, sT, fun w =>
      ⟨fun _ => (gdw_unfolded_term gc term w).1, fun _ => gden_term (term_notin gc) w.1⟩⟩
  · exact eld_unf gc ha ta

theorem mftop_tn {x : Term} (h : MFTop x) : MField TN x := OField.mono (fun _ h => MLit.mono (fun _ h => h.elim) h) h

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {exp : Term → Term} {K Ke : Nat} (gc : GClass Fn Nd Ty exp K)
  (ef : OptBase Ty GW (gdw Ty Nd exp) Ke)
include gc ef

omit ef in
theorem tn_ty {a : Term} (h : TN a) : Ty a := by
  rcases h with rfl | rfl
  · exact gc.ops.term
  · exact gc.ops.none

omit ef in
theorem lit_ty {w : MW GW} {t : Term} (ht : MapLitV Ty t) (h : valM Ty (gdw Ty Nd exp) w t = Bool.true) :
    NSem (gdw Ty Nd exp) t w :=
  valM_lit (gc.ops.mono (Nat.le_add_right _ 3)) (ElemDiff.mono ⟨gc.diff⟩ (Nat.le_add_right _ 3))
    (semGW gc (Nat.le_refl _)) ht h

theorem tn_base : OptBase TN GW (gdw Ty Nd exp) Ke := ef.tn fun h => tn_ty gc h

omit ef in
theorem tn_seen (S : List (Term × Term)) (op : String) (P Q : Term → Prop) :
    OptSeen (OptAt TN TN TN GW (gdw Ty Nd exp) Ke) S op P Q :=
  fun _ _ S' _ _ _ => tn_optAt (fun w => gden_term (term_notin gc) w.1) (gdw_none gc) Ke S'

omit ef in
theorem tn_tr {z : Term} (hz : MField TN z) (w : MW GW) :
    denMF TN (gdw Ty Nd exp) z w = denMF Ty (gdw Ty Nd exp) z w :=
  denMF_sub (fun _ h => tn_ty gc h) (lit_ty gc) hz w

omit ef in
theorem tn_up {z : Term} (hz : MField TN z) : MField Ty z :=
  OField.mono (fun _ h => MLit.mono (fun _ h => tn_ty gc h) h) hz

/-- Optimized unions of map fields whose literals hold the top and empty types, the same at every call depth. -/
theorem tn_opt_unionU {x y : Term} (fx : MField TN x) (fy : MField TN y) (S : List (Term × Term)) :
    ∃ r, (∀ m, Ke + 2 ≤ m → Elixir.Module.Types.Descr.«opt_map_union/3» (D m) x y (.map S) = .ok r) ∧ MField TN r ∧
      ∀ w, denMF Ty (gdw Ty Nd exp) r w = (denMF Ty (gdw Ty Nd exp) x w || denMF Ty (gdw Ty Nd exp) y w) := by
  obtain ⟨r, run, fr, -, sem⟩ := opt_map_union_semU (tn_base gc ef) id fx fy S
    ((tn_seen gc S _ _ _).mono fun _ h => h.toU)
  refine ⟨r, run, fr, fun w => ?_⟩
  rw [← tn_tr gc fr, ← tn_tr gc fx, ← tn_tr gc fy, sem]

/-- Optimized unions of map fields whose literals hold the top and empty types. -/
theorem tn_opt_union {x y : Term} (fx : MField TN x) (fy : MField TN y) (S : List (Term × Term)) {m : Nat}
    (hm : Ke + 2 ≤ m) :
    ∃ r, Elixir.Module.Types.Descr.«opt_map_union/3» (D m) x y (.map S) = .ok r ∧ MField TN r ∧
      ∀ w, denMF Ty (gdw Ty Nd exp) r w = (denMF Ty (gdw Ty Nd exp) x w || denMF Ty (gdw Ty Nd exp) y w) :=
  let ⟨r, run, rest⟩ := tn_opt_unionU gc ef fx fy S; ⟨r, run m hm, rest⟩

/-- Optimized intersections of map fields whose literals hold the top and empty types, the same at every call
depth. -/
theorem tn_opt_interU {x y : Term} (fx : MField TN x) (fy : MField TN y) (S : List (Term × Term)) :
    ∃ r, (∀ m, Ke + 3 ≤ m → Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) = .ok r) ∧
      MField TN r ∧
      ∀ w, denMF Ty (gdw Ty Nd exp) r w = (denMF Ty (gdw Ty Nd exp) x w && denMF Ty (gdw Ty Nd exp) y w) := by
  obtain ⟨r, run, fr, sem⟩ := opt_map_inter_valU (tn_base gc ef) id tn_term tn_none fx fy S
    ((tn_seen gc S _ _ _).mono fun _ h => h.toI)
  refine ⟨r, run, fr, fun w => ?_⟩
  rw [← tn_tr gc fr, ← tn_tr gc fx, ← tn_tr gc fy, sem]

/-- Optimized intersections of map fields whose literals hold the top and empty types. -/
theorem tn_opt_inter {x y : Term} (fx : MField TN x) (fy : MField TN y) (S : List (Term × Term)) {m : Nat}
    (hm : Ke + 3 ≤ m) :
    ∃ r, Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) = .ok r ∧ MField TN r ∧
      ∀ w, denMF Ty (gdw Ty Nd exp) r w = (denMF Ty (gdw Ty Nd exp) x w && denMF Ty (gdw Ty Nd exp) y w) :=
  let ⟨r, run, rest⟩ := tn_opt_interU gc ef fx fy S; ⟨r, run m hm, rest⟩

/-- Optimized differences of map fields whose literals hold the top and empty types, the same at every call depth. -/
theorem tn_opt_diffU {x y : Term} (fx : MField TN x) (fy : MField TN y) (S : List (Term × Term)) :
    ∃ w, (∀ n, Ke ≤ n → Elixir.Module.Types.Descr.«opt_map_difference/3» (D (n + 1)) x y (.map S) = .ok w) ∧
      (kept (.atom "map", w) = Bool.true → MField TN w ∧
        ∀ v, denMF Ty (gdw Ty Nd exp) w v = (denMF Ty (gdw Ty Nd exp) x v && !denMF Ty (gdw Ty Nd exp) y v)) ∧
      (kept (.atom "map", w) = Bool.false →
        ∀ v, (denMF Ty (gdw Ty Nd exp) x v && !denMF Ty (gdw Ty Nd exp) y v) = Bool.false) := by
  obtain ⟨r, run, k, d⟩ := opt_map_diff_valU (tn_base gc ef) id fx fy S (tn_seen gc S _ _ _)
  refine ⟨r, run, fun kw => ⟨(k kw).1, fun v => ?_⟩, fun kw v => ?_⟩
  · rw [← tn_tr gc (k kw).1, ← tn_tr gc fx, ← tn_tr gc fy, (k kw).2]
  · rw [← tn_tr gc fx, ← tn_tr gc fy]; exact d kw v

/-- Optimized differences of map fields whose literals hold the top and empty types. -/
theorem tn_opt_diff {x y : Term} (fx : MField TN x) (fy : MField TN y) (S : List (Term × Term)) {n : Nat}
    (hn : Ke ≤ n) :
    ∃ w, Elixir.Module.Types.Descr.«opt_map_difference/3» (D (n + 1)) x y (.map S) = .ok w ∧
      (kept (.atom "map", w) = Bool.true → MField TN w ∧
        ∀ v, denMF Ty (gdw Ty Nd exp) w v = (denMF Ty (gdw Ty Nd exp) x v && !denMF Ty (gdw Ty Nd exp) y v)) ∧
      (kept (.atom "map", w) = Bool.false →
        ∀ v, (denMF Ty (gdw Ty Nd exp) x v && !denMF Ty (gdw Ty Nd exp) y v) = Bool.false) :=
  let ⟨w, run, rest⟩ := tn_opt_diffU gc ef fx fy S; ⟨w, run n hn, rest⟩

/-- Optimized unions of top map fields. -/
theorem mftop_opt_union {x y : Term} (fx : MFTop x) (fy : MFTop y) (S : List (Term × Term)) {m : Nat}
    (hm : Ke + 2 ≤ m) :
    ∃ r, Elixir.Module.Types.Descr.«opt_map_union/3» (D m) x y (.map S) = .ok r ∧ MField TN r ∧
      ∀ w, denMF Ty (gdw Ty Nd exp) r w = (denMF Ty (gdw Ty Nd exp) x w || denMF Ty (gdw Ty Nd exp) y w) :=
  tn_opt_union gc ef (mftop_tn fx) (mftop_tn fy) S hm

/-- Optimized intersections of top map fields. -/
theorem mftop_opt_inter {x y : Term} (fx : MFTop x) (fy : MFTop y) (S : List (Term × Term)) {m : Nat}
    (hm : Ke + 3 ≤ m) :
    ∃ r, Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) = .ok r ∧ MField TN r ∧
      ∀ w, denMF Ty (gdw Ty Nd exp) r w = (denMF Ty (gdw Ty Nd exp) x w && denMF Ty (gdw Ty Nd exp) y w) :=
  tn_opt_inter gc ef (mftop_tn fx) (mftop_tn fy) S hm

/-- Optimized differences of top map fields. -/
theorem mftop_opt_diff {x y : Term} (fx : MFTop x) (fy : MFTop y) (S : List (Term × Term)) {n : Nat}
    (hn : Ke ≤ n) :
    ∃ w, Elixir.Module.Types.Descr.«opt_map_difference/3» (D (n + 1)) x y (.map S) = .ok w ∧
      (kept (.atom "map", w) = Bool.true → MField TN w ∧
        ∀ v, denMF Ty (gdw Ty Nd exp) w v = (denMF Ty (gdw Ty Nd exp) x v && !denMF Ty (gdw Ty Nd exp) y v)) ∧
      (kept (.atom "map", w) = Bool.false →
        ∀ v, (denMF Ty (gdw Ty Nd exp) x v && !denMF Ty (gdw Ty Nd exp) y v) = Bool.false) :=
  tn_opt_diff gc ef (mftop_tn fx) (mftop_tn fy) S hn

end

/-- Fields other than map fields whatever the class of the map fields. -/
theorem fieldC_nomap {Fn TF LF MF MF' : Term → Prop} {name : String} {x : Term} (h : FieldC Fn TF LF MF name x)
    (nm : name ≠ "map") : FieldC Fn TF LF MF' name x := by
  rcases h with h | h | h | h | h | ⟨rfl, -⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact absurd rfl nm


/-! Fields under monotone classes. -/

theorem FieldC.monoF {Fn TF LF MF Fn' TF' LF' MF' : Term → Prop} (hf : ∀ {x}, Fn x → Fn' x)
    (ht : ∀ {x}, TF x → TF' x) (hl : ∀ {x}, LF x → LF' x) (hm : ∀ {x}, MF x → MF' x) {name : String} {x : Term}
    (h : FieldC Fn TF LF MF name x) : FieldC Fn' TF' LF' MF' name x := by
  rcases h with ⟨rfl, b⟩ | ⟨rfl, a⟩ | ⟨rfl, f⟩ | ⟨rfl, l⟩ | ⟨rfl, t⟩ | ⟨rfl, m⟩
  · exact Or.inl ⟨rfl, b⟩
  · exact Or.inr (Or.inl ⟨rfl, a⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, hf f⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hl l⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ht t⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hm m⟩))))

theorem DescrC.monoF {Fn TF LF MF Fn' TF' LF' MF' : Term → Prop} (hf : ∀ {x}, Fn x → Fn' x)
    (ht : ∀ {x}, TF x → TF' x) (hl : ∀ {x}, LF x → LF' x) (hm : ∀ {x}, MF x → MF' x) {M : List (Term × Term)}
    (h : DescrC Fn TF LF MF M) : DescrC Fn' TF' LF' MF' M :=
  ⟨h.keys, fun name x hx => (h.fields name x hx).monoF hf ht hl hm⟩


/-! The group's own types without map literals, and their literals. -/

/-- Tuple literals of the group's own types: of basic types and nodes, among the literals `L`. -/
def PT (Nd L : List Term) (N : Nat) (t : Term) : Prop := TLit (E0 Nd L N) t ∧ t ∈ L

/-- List literals of the group's own types. -/
def PL (Nd L : List Term) (N : Nat) (t : Term) : Prop := LLit (E0 Nd L N) t ∧ t ∈ L

/-- Fields of the group's own types, with their literals among `L`. -/
abbrev GF (Nd L : List Term) (N : Nat) : String → Term → Prop :=
  FieldC FunTop (OField (PT Nd L N)) (Bdd (PL Nd L N)) MFTop

/-- Maps of the group's own types: top map and function fields, and tuple and list literals of basic types and
nodes. -/
abbrev OMap (Nd L : List Term) (N : Nat) (M : List (Term × Term)) : Prop :=
  DescrC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) MFTop M

/-- The group's own types without map literals, under the deep invariant: the top type, the nodes, and its maps. -/
def OM (Nd L : List Term) (N : Nat) (x : Term) : Prop :=
  HashD N (· ∈ L) x ∧ (x = .atom "term" ∨ x ∈ Nd ∨ ∃ M, x = .map M ∧ OMap Nd L N M)

section
variable {Nd L : List Term} {N : Nat}

theorem lit_mem {t : Term} (sh : ∃ (k : Int) (x y : Term), t = .tuple #[.integer k, x, y]) (ht : HashD N (· ∈ L) t) :
    t ∈ L := by
  obtain ⟨k, x, y, rfl⟩ := sh
  exact (hashD_tuple.mp ht).2.2 k x y rfl

theorem omap_gf {M : List (Term × Term)} (sM : OMap Nd L N M) (hM : HashD N (· ∈ L) (.map M)) :
    DescrC FunTop (OField (PT Nd L N)) (Bdd (PL Nd L N)) MFTop M := by
  refine ⟨sM.keys, fun name w hw => ?_⟩
  have hw' := hashD_mapLookup (hashD_map.mp hM) hw
  rcases sM.fields name w hw with ⟨rfl, b⟩ | ⟨rfl, a⟩ | ⟨rfl, f⟩ | ⟨rfl, l⟩ | ⟨rfl, t⟩ | ⟨rfl, m⟩
  · exact Or.inl ⟨rfl, b⟩
  · exact Or.inr (Or.inl ⟨rfl, a⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, f⟩))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (bdd_hashD l hw').mono fun t ⟨ok, ht⟩ => ⟨ok, ?_⟩⟩)))
    obtain ⟨k, a, b, rfl, -, -⟩ := ok
    exact lit_mem ⟨k, a, b, rfl⟩ ht
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))))
    rcases t with top | wb
    · exact Or.inl top
    · refine Or.inr ((bdd_hashD wb hw').mono fun t ⟨ok, ht⟩ => ⟨ok, ?_⟩)
      obtain ⟨⟨⟨k, tag, l, rfl, -, -⟩, -⟩, -⟩ := ok
      exact lit_mem ⟨k, _, _, rfl⟩ ht
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, m⟩))))

theorem mftop_mfield {E : Term → Prop} {x : Term} (h : MFTop x) : MField E x :=
  OField.mono (fun _ h => MLit.mono (fun _ h => h.elim) h) h

theorem omap_descr {M : List (Term × Term)} (sM : OMap Nd L N M) :
    DescrC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) M :=
  sM.monoF id id id mftop_mfield

theorem om_eld {x : Term} (h : OM Nd L N x) : ELd FunTop Nd L N x := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with rfl | mn | ⟨M, rfl, sM⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl mn)
  · exact Or.inr (Or.inr ⟨M, rfl, omap_descr sM⟩)

theorem tn_om {e : Term} (h : TN e) : OM Nd L N e := by
  rcases h with rfl | rfl
  · exact ⟨.atom _, Or.inl rfl⟩
  · exact ⟨hashD_none, Or.inr (Or.inr ⟨[], rfl, ⟨fun q h => by simp [mapLookup] at h,
      fun w x h => by simp [mapLookup] at h⟩⟩)⟩

theorem e0_om {e : Term} (h : E0 Nd L N e) : OM Nd L N e := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with (rfl | ⟨X, rfl, v⟩) | mn
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨X, rfl, valid_descrC v⟩)
  · exact Or.inr (Or.inl mn)

end


/-! Element fusions of basic types and nodes with types of a class. -/

theorem fuse_triple_l (d : Dispatcher) (x y z b n : Term) :
    Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3» d (.tuple #[x, y, z]) b n = .ok (.atom "nil") := by
  unfold Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3»
  simp [Elixir.Module.Types.Descr.«atom_or_bitmap_only?/1», getMapKeys]
  repeat' split
  all_goals simp_all [Lynx.Except.andAlso, Erlang.erlang.«==/2», Erlang.erlang.«map_size/1»]

theorem fuse_triple_r (d : Dispatcher) (a x y z n : Term) :
    Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3» d a (.tuple #[x, y, z]) n = .ok (.atom "nil") := by
  obtain ⟨c, rc⟩ := aob_bool a
  rw [Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3».eq_def]
  simp only [getMapKeys_tuple]
  split <;> cases c <;> simp [rc, aob_node, Lynx.Except.andAlso, boolAtom, isMember]

section
variable {Fn : Term → Prop} {Nd L : List Term} {N : Nat} {Ty : Term → Prop} {exp : Term → Term} {K Ke : Nat}
  (gc : GClass Fn Nd Ty exp K) (hKe : K + 3 ≤ Ke) (e0ty : ∀ {a}, E0 Nd L N a → Ty a)
include gc hKe e0ty

/-- Fusing a basic type or a node with a type of the class gives up, or unites them. -/
theorem e0_fuseAt : FuseAt (E0 Nd L N) Ty GW (gdw Ty Nd exp) Ke where
  fuseU := fun {a b} n ha hb _ => by
    rcases ha.2 with (rfl | ⟨X, rfl, vX⟩) | mn
    · exact ⟨_, fun _ _ => fuse_term_l _ _ _, Or.inl rfl⟩
    rotate_left
    · obtain ⟨k, x, S, rfl⟩ := gc.shape _ mn
      exact ⟨_, fun _ _ => fuse_triple_l _ _ _ _ _ _, Or.inl rfl⟩
    rcases gc.cases hb with rfl | mn | ⟨B, rfl, sB⟩
    · exact ⟨_, fun _ _ => fuse_term_r _ _ _, Or.inl rfl⟩
    · obtain ⟨k, x, S, rfl⟩ := gc.shape _ mn
      exact ⟨_, fun _ _ => fuse_triple_r _ _ _ _ _ _, Or.inl rfl⟩
    obtain ⟨u, hu, urun, usem⟩ := eld_union gc (e0ty ha) hb
    obtain ⟨c₁, r₁⟩ := aob_bool (.map X)
    obtain ⟨c₂, r₂⟩ := aob_bool (.map B)
    have nt : mapLookup X (.atom "tuple") = Option.none := by
      cases h : mapLookup X (.atom "tuple") with
      | none => rfl
      | some w =>
        rcases vX.keys _ (by rw [h]; rfl) with e | e <;> simp at e
    refine uni_ref (K := Ke)
      (f := fun m => Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3» (D m) (.map X) (.map B) (.integer n))
      (fun m hm => ?_) ?_
    · have run := urun m (by omega)
      have run0 := urun Ke (by omega)
      rw [Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3».eq_def,
        Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3».eq_def]
      simp only [getMapKeys_single, nt]
      cases c₁ <;> cases c₂ <;>
        simp [r₁, r₂, Lynx.Except.andAlso, boolAtom, isMember, run, run0]
    · have run := urun Ke (by omega)
      rw [Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3».eq_def]
      simp only [getMapKeys_single, nt]
      cases c₁ <;> cases c₂ <;>
        simp [r₁, r₂, Lynx.Except.andAlso, boolAtom, isMember, run, hu, usem]

end


theorem gf_up {Fn : Term → Prop} (ft : ∀ {x}, FunTop x → Fn x) {Nd L : List Term} {N : Nat} {Ty : Term → Prop}
    (e0ty : ∀ {a}, E0 Nd L N a → Ty a) {name : String}
    {x : Term} (h : GF Nd L N name x) : FieldC Fn (TField Ty) (LF Ty) (MField Ty) name x :=
  h.monoF ft (OField.mono fun _ h => TLit.mono (fun _ h => e0ty h) h.1)
    (fun h => h.mono fun _ h => LLit.mono (fun _ h => e0ty h) h.1) mftop_mfield

theorem gf_upN {Fn : Term → Prop} (ft : ∀ {x}, FunTop x → Fn x) {Nd L : List Term} {N : Nat} {Ty : Term → Prop}
    (e0ty : ∀ {a}, E0 Nd L N a → Ty a) {name : String}
    {x : Term} (h : GF Nd L N name x) : FieldC Fn (TField Ty) (LF Ty) (MField TN) name x :=
  h.monoF ft (OField.mono fun _ h => TLit.mono (fun _ h => e0ty h) h.1)
    (fun h => h.mono fun _ h => LLit.mono (fun _ h => e0ty h) h.1) mftop_tn

theorem tf_e0 {Nd L : List Term} {N : Nat} {x : Term} (h : OField (PT Nd L N) x) : TField (E0 Nd L N) x :=
  OField.mono (fun _ h => h.1) h

/-! Optimized operations on the fields of the group's own types. -/

section
variable {Fn : Term → Prop} {Nd L : List Term} {N : Nat} {Ty : Term → Prop} {exp : Term → Term} {K Ke : Nat}
  (gc : GClass Fn Nd Ty exp K) (ef : OptBase Ty GW (gdw Ty Nd exp) Ke) (hKe : K + 3 ≤ Ke)
  (e0ty : ∀ {a}, E0 Nd L N a → Ty a)
include gc ef hKe e0ty

/-- Points of the fields of the class. -/
abbrev PtGr (Ty : Term → Prop) (Nd : List Term) (exp : Term → Term) (name : String) (p : Point) : Prop :=
  PtOkC (ValT Ty (gdw Ty Nd exp)) (ValLN Ty (gdw Ty Nd exp) tlw) (ValMN Ty (gdw Ty Nd exp)) (FVal Ty (gdw Ty Nd exp))
    name p


/-- Optimized unions of fields, the same at every call depth: they need no walk at a seen set. -/
theorem gf_opt_unionU {name : String} {x y : Term} (fx : GF Nd L N name x) (fy : GF Nd L N name y)
    (S : List (Term × Term)) :
    ∃ u, (∀ m, Ke + 3 ≤ m → Elixir.Module.Types.Descr.«opt_union/4» (D m) (.atom name) x y (.map S) = .ok u) ∧
      FieldC Fn (TField Ty) (LF Ty) (MField TN) name u ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (some u) p = (dn name (some x) p || dn name (some y) p) := by
  have hK := gc.hK
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨w, run, fw, sem, -⟩ := fieldC_union (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega)
      (gf_up gc.ftop e0ty fx) (gf_up gc.ftop e0ty fy)
    exact ⟨w, fun m _ => by rw [opt_union4_eq _ (Or.inl rfl), ← run]; rfl, fieldC_nomap fw (by decide), sem⟩
  · obtain ⟨w, run, fw, sem, -⟩ := fieldC_union (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega)
      (gf_up gc.ftop e0ty fx) (gf_up gc.ftop e0ty fy)
    exact ⟨w, fun m _ => by rw [opt_union4_eq _ (Or.inr (Or.inl rfl)), ← run]; rfl, fieldC_nomap fw (by decide), sem⟩
  · obtain ⟨w, run, fw, sem, -⟩ := fieldC_union (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega)
      (gf_up gc.ftop e0ty fx) (gf_up gc.ftop e0ty fy)
    refine ⟨w, fun m hm => ?_, fieldC_nomap fw (by decide), sem⟩
    rw [opt_union4_eq _ (Or.inr (Or.inr (Or.inl rfl))), ← run]
    obtain ⟨n, rfl, -⟩ := succ_of_le (show 1 ≤ m by omega)
    exact fun_union_congr n (Ke + 2) (gc.fn.ops.funF (fieldC_fun (gf_up gc.ftop e0ty fx)))
      (gc.fn.ops.funF (fieldC_fun (gf_up gc.ftop e0ty fy)))
  · have wx := fieldC_list (gf_up gc.ftop e0ty fx)
    have wy := fieldC_list (gf_up gc.ftop e0ty fy)
    obtain ⟨w, run, fw, sem, -⟩ := nl_opt_union ef wx wy
    refine ⟨w, fun _ _ => run _ _, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩))), fun p ok => ?_⟩
    obtain ⟨v, -, hv⟩ := ok.2.2.1 rfl
    rw [dn_listL (tyBase gc) fw hv, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv, sem]
  · obtain ⟨w, run, fw, sem⟩ := opt_tuple_union_semU ef e0ty (e0_fuseAt gc hKe e0ty)
      (tf_e0 (fieldC_tuple fx)) (tf_e0 (fieldC_tuple fy))
    refine ⟨w, fun m hm => by simpa [Elixir.Module.Types.Descr.«opt_union/4»] using run m (by omega),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩)))), fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.1 rfl
    rw [dn_tupleT hv, dn_tupleT hv, dn_tupleT hv, sem]
  · obtain ⟨w, run, fw, sem⟩ := tn_opt_unionU gc ef (mftop_tn (fieldC_map fx)) (mftop_tn (fieldC_map fy)) S
    refine ⟨w, fun m hm => by simpa [Elixir.Module.Types.Descr.«opt_union/4»] using run m (by omega),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, fw⟩)))), fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.2.1 rfl
    rw [dn_mapW hv, dn_mapW hv, dn_mapW hv, sem]

/-- Optimized unions of fields: they need no walk at a seen set. -/
theorem gf_opt_union {name : String} {x y : Term} (fx : GF Nd L N name x) (fy : GF Nd L N name y)
    (S : List (Term × Term)) {m : Nat} (hm : Ke + 3 ≤ m) :
    ∃ u, Elixir.Module.Types.Descr.«opt_union/4» (D m) (.atom name) x y (.map S) = .ok u ∧
      FieldC Fn (TField Ty) (LF Ty) (MField TN) name u ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (some u) p = (dn name (some x) p || dn name (some y) p) :=
  let ⟨u, run, rest⟩ := gf_opt_unionU gc ef hKe e0ty fx fy S; ⟨u, run m hm, rest⟩

variable {S : List (Term × Term)}
  (IH : ∀ S', left (optUniv L) S' < left (optUniv L) S → OptAt (E0 Nd L N) (E0 Nd L N) Ty GW (gdw Ty Nd exp) Ke S')

omit gc ef hKe e0ty in
include IH in
theorem ih_seen {op : String} (hop : op ∈ optOps) {P : Term → Prop} (hP : ∀ {t}, P t → t ∈ L) :
    OptSeen (OptAt (E0 Nd L N) (E0 Nd L N) Ty GW (gdw Ty Nd exp) Ke) S op P P :=
  fun _ _ S' pa pb h => IH S' (opt_left_lt hop (hP pa) (hP pb) h)

include IH in
/-- Optimized intersections of fields, the same at every call depth. -/
theorem gf_opt_interU {name : String} {x y : Term} (fx : GF Nd L N name x) (fy : GF Nd L N name y) :
    ∃ w, (∀ m, Ke + 3 ≤ m →
        Elixir.Module.Types.Descr.«opt_intersection/4» (D m) (.atom name) x y (.map S) = .ok w) ∧
      (kept (.atom name, w) = Bool.true → FieldC Fn (TField Ty) (LF Ty) (MField TN) name w) ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (keptO name w) p = (dn name (some x) p && dn name (some y) p) := by
  have hK := gc.hK
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨w, run, k, sem⟩ := fieldC_inter (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega)
      (gf_up gc.ftop e0ty fx) (gf_up gc.ftop e0ty fy)
    exact ⟨w, fun m _ => by rw [opt_inter4_eq _ (Or.inl rfl), ← run]; rfl,
      fun kw => fieldC_nomap (k kw).1 (by decide), sem⟩
  · obtain ⟨w, run, k, sem⟩ := fieldC_inter (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega)
      (gf_up gc.ftop e0ty fx) (gf_up gc.ftop e0ty fy)
    exact ⟨w, fun m _ => by rw [opt_inter4_eq _ (Or.inr (Or.inl rfl)), ← run]; rfl,
      fun kw => fieldC_nomap (k kw).1 (by decide), sem⟩
  · obtain ⟨w, run, k, sem⟩ := fieldC_inter (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega)
      (gf_up gc.ftop e0ty fx) (gf_up gc.ftop e0ty fy)
    refine ⟨w, fun m hm => ?_, fun kw => fieldC_nomap (k kw).1 (by decide), sem⟩
    rw [opt_inter4_eq _ (Or.inr (Or.inr rfl)), ← run]
    obtain ⟨n, rfl, -⟩ := succ_of_le (show 1 ≤ m by omega)
    exact fun_inter_congr n (Ke + 2) (gc.fn.ops.funF (fieldC_fun (gf_up gc.ftop e0ty fx)))
      (gc.fn.ops.funF (fieldC_fun (gf_up gc.ftop e0ty fy)))
  · have wx := fieldC_list (gf_up gc.ftop e0ty fx)
    have wy := fieldC_list (gf_up gc.ftop e0ty fy)
    obtain ⟨w, run, fw, sem⟩ := nl_opt_interU ef e0ty (P := PL Nd L N) (fun h => h.1)
      (fieldC_list fx) (fieldC_list fy) S ((ih_seen IH (by simp [optOps]) fun h => h.2).mono fun _ h => h.toI)
    refine ⟨w, fun m hm => run m (by omega), fun _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩))), fun p ok => ?_⟩
    obtain ⟨v, lv, hv⟩ := ok.2.2.1 rfl
    cases k : kept (.atom "list", w)
    · rw [keptO_false k, dn_none, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv, ← sem v lv,
        dropped_bdd (by rw [kept_name]; exact k) (lf_nz fw), nl_dL_bot]
    · rw [keptO_true k, dn_listL (tyBase gc) fw hv, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv,
        sem v lv]
  · obtain ⟨w, run, fw, sem⟩ := opt_tuple_inter_valU ef e0ty (P := PT Nd L N) (fun h => h.1)
      (fieldC_tuple fx) (fieldC_tuple fy) S ((ih_seen IH (by simp [optOps]) fun h => h.2).mono fun _ h => h.toI)
    refine ⟨w, fun m hm => by simpa [Elixir.Module.Types.Descr.«opt_intersection/4»] using run m hm,
      fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩)))), fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.1 rfl
    cases k : kept (.atom "tuple", w)
    · rw [keptO_false k, dn_none, dn_tupleT hv, dn_tupleT hv, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (tfield_nz fw), denTF_bot]
    · rw [keptO_true k, dn_tupleT hv, dn_tupleT hv, dn_tupleT hv, sem]
  · obtain ⟨w, run, fw, sem⟩ := tn_opt_interU gc ef (mftop_tn (fieldC_map fx)) (mftop_tn (fieldC_map fy)) S
    refine ⟨w, fun m hm => by simpa [Elixir.Module.Types.Descr.«opt_intersection/4»] using run m hm,
      fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, fw⟩)))), fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.2.1 rfl
    cases k : kept (.atom "map", w)
    · rw [keptO_false k, dn_none, dn_mapW hv, dn_mapW hv, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (mfield_nz fw), denMF_bot]
    · rw [keptO_true k, dn_mapW hv, dn_mapW hv, dn_mapW hv, sem]

include IH in
/-- Optimized intersections of fields. -/
theorem gf_opt_inter {name : String} {x y : Term} (fx : GF Nd L N name x) (fy : GF Nd L N name y)
    {m : Nat} (hm : Ke + 3 ≤ m) :
    ∃ w, Elixir.Module.Types.Descr.«opt_intersection/4» (D m) (.atom name) x y (.map S) = .ok w ∧
      (kept (.atom name, w) = Bool.true → FieldC Fn (TField Ty) (LF Ty) (MField TN) name w) ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (keptO name w) p = (dn name (some x) p && dn name (some y) p) :=
  let ⟨w, run, rest⟩ := gf_opt_interU gc ef hKe e0ty IH fx fy; ⟨w, run m hm, rest⟩

include IH in
/-- Optimized differences of fields, the same at every call depth. -/
theorem gf_opt_diffU {name : String} {x y : Term} (fx : GF Nd L N name x) (fy : GF Nd L N name y) :
    ∃ w, (∀ m, Ke + 3 ≤ m →
        Elixir.Module.Types.Descr.«opt_difference/4» (D m) (.atom name) x y (.map S) = .ok w) ∧
      (kept (.atom name, w) = Bool.true → FieldC Fn (TField Ty) (LF Ty) (MField TN) name w) ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (keptO name w) p = (dn name (some x) p && !dn name (some y) p) := by
  have hK := gc.hK
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨w, run, k, sem⟩ := fieldC_diff (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega)
      (gf_up gc.ftop e0ty fx) (gf_up gc.ftop e0ty fy)
    exact ⟨w, fun m _ => by rw [opt_diff4_eq _ (Or.inl rfl), ← run]; rfl,
      fun kw => fieldC_nomap (k kw).1 (by decide), sem⟩
  · obtain ⟨w, run, k, sem⟩ := fieldC_diff (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega)
      (gf_up gc.ftop e0ty fx) (gf_up gc.ftop e0ty fy)
    exact ⟨w, fun m _ => by rw [opt_diff4_eq _ (Or.inr (Or.inl rfl)), ← run]; rfl,
      fun kw => fieldC_nomap (k kw).1 (by decide), sem⟩
  · obtain ⟨w, run, k, sem⟩ := fieldC_diff (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega)
      (gf_up gc.ftop e0ty fx) (gf_up gc.ftop e0ty fy)
    refine ⟨w, fun m hm => ?_, fun kw => fieldC_nomap (k kw).1 (by decide), sem⟩
    rw [opt_diff4_eq _ (Or.inr (Or.inr rfl)), ← run]
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    exact fun_diff_congr n (Ke + 1) (gc.fn.ops.funF (fieldC_fun (gf_up gc.ftop e0ty fx)))
      (gc.fn.ops.funF (fieldC_fun (gf_up gc.ftop e0ty fy)))
  · have wx := fieldC_list (gf_up gc.ftop e0ty fx)
    have wy := fieldC_list (gf_up gc.ftop e0ty fy)
    obtain ⟨w, run, fw, sem⟩ := nl_opt_diffU ef e0ty (P := PL Nd L N) (fun h => h.1)
      (fieldC_list fx) (fieldC_list fy) S (ih_seen IH (by simp [optOps]) fun h => h.2)
    refine ⟨w, fun m hm => run m (by omega), fun _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩))), fun p ok => ?_⟩
    obtain ⟨v, lv, hv⟩ := ok.2.2.1 rfl
    cases k : kept (.atom "list", w)
    · rw [keptO_false k, dn_none, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv, ← sem v lv,
        dropped_bdd (by rw [kept_name]; exact k) (lf_nz fw), nl_dL_bot]
    · rw [keptO_true k, dn_listL (tyBase gc) fw hv, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv,
        sem v lv]
  · have tx := fieldC_tuple (gf_up gc.ftop e0ty fx)
    have ty := fieldC_tuple (gf_up gc.ftop e0ty fy)
    obtain ⟨w, run, fw, sem⟩ := opt_tuple_diff_valU ef tx ty
    refine ⟨w, fun m hm => ?_, fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩)))), fun p ok => ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      simpa [Elixir.Module.Types.Descr.«opt_difference/4»] using run n (by omega)
    obtain ⟨v, hv⟩ := ok.2.2.2.1 rfl
    cases k : kept (.atom "tuple", w)
    · rw [keptO_false k, dn_none, dn_tupleT hv, dn_tupleT hv, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (tfield_nz fw), denTF_bot]
    · rw [keptO_true k, dn_tupleT hv, dn_tupleT hv, dn_tupleT hv, sem]
  · obtain ⟨w, run, k, d⟩ := tn_opt_diffU gc ef (mftop_tn (fieldC_map fx)) (mftop_tn (fieldC_map fy)) S
    refine ⟨w, fun m hm => ?_, fun kw => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, (k kw).1⟩)))),
      fun p ok => ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      simpa [Elixir.Module.Types.Descr.«opt_difference/4»] using run n (by omega)
    obtain ⟨v, hv⟩ := ok.2.2.2.2.1 rfl
    cases kw : kept (.atom "map", w)
    · rw [keptO_false kw, dn_none, dn_mapW hv, dn_mapW hv, d kw v]
    · rw [keptO_true kw, dn_mapW hv, dn_mapW hv, dn_mapW hv, (k kw).2]

include IH in
/-- Optimized differences of fields. -/
theorem gf_opt_diff {name : String} {x y : Term} (fx : GF Nd L N name x) (fy : GF Nd L N name y)
    {m : Nat} (hm : Ke + 3 ≤ m) :
    ∃ w, Elixir.Module.Types.Descr.«opt_difference/4» (D m) (.atom name) x y (.map S) = .ok w ∧
      (kept (.atom name, w) = Bool.true → FieldC Fn (TField Ty) (LF Ty) (MField TN) name w) ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (keptO name w) p = (dn name (some x) p && !dn name (some y) p) :=
  let ⟨w, run, rest⟩ := gf_opt_diffU gc ef hKe e0ty IH fx fy; ⟨w, run m hm, rest⟩

end


/-! Field by field operations whose results are fields of another class than their operands. -/

section
variable {TV LV MV : (Term → Bool) → Prop} {FV : Term → (Term → Bool) → Prop} {Fc : String → Term → Prop}
  {L R : List (Term × Term)}
  (kL : ∀ q, (mapLookup L q).isSome → ∃ name ∈ names, q = .atom name)
  (fL : ∀ name x, mapLookup L (.atom name) = some x → Fc name x)

include kL fL in
theorem union_gen2 {U : List (Term × Term)}
    (kR : ∀ q, (mapLookup R q).isSome → ∃ name ∈ names, q = .atom name)
    (fR : ∀ name x, mapLookup R (.atom name) = some x → Fc name x)
    (f : Term → Term → Term → Except Exception Term)
    (look : ∀ name, (mapLookup R (.atom name) = none → mapLookup U (.atom name) = mapLookup L (.atom name)) ∧
      (∀ y, mapLookup R (.atom name) = some y → mapLookup L (.atom name) = none → mapLookup U (.atom name) = some y) ∧
      (∀ x y u, mapLookup L (.atom name) = some x → mapLookup R (.atom name) = some y → f (.atom name) x y = .ok u →
        mapLookup U (.atom name) = some u))
    (keysU : ∀ q, (mapLookup U q).isSome → (mapLookup L q).isSome ∨ (mapLookup R q).isSome)
    (spec : ∀ name x y, mapLookup L (.atom name) = some x → mapLookup R (.atom name) = some y → ∃ u,
      f (.atom name) x y = .ok u ∧ Fc name u ∧
      ∀ p, PtOkC TV LV MV FV name p → dn name (some u) p = (dn name (some x) p || dn name (some y) p)) :
    (∀ q, (mapLookup U q).isSome → ∃ name ∈ names, q = .atom name) ∧
      (∀ name u, mapLookup U (.atom name) = some u → Fc name u) ∧
      ∀ name p, PtOkC TV LV MV FV name p → dn name (mapLookup U (.atom name)) p =
        (dn name (mapLookup L (.atom name)) p || dn name (mapLookup R (.atom name)) p) := by
  have at_name : ∀ name, (mapLookup R (.atom name) = none ∧ mapLookup U (.atom name) = mapLookup L (.atom name)) ∨
      (∃ y, mapLookup R (.atom name) = some y ∧ mapLookup L (.atom name) = none ∧ mapLookup U (.atom name) = some y) ∨
      ∃ x y u, mapLookup L (.atom name) = some x ∧ mapLookup R (.atom name) = some y ∧
        mapLookup U (.atom name) = some u ∧ Fc name u ∧
        (∀ p, PtOkC TV LV MV FV name p → dn name (some u) p = (dn name (some x) p || dn name (some y) p)) := by
    intro name
    obtain ⟨h₁, h₂, h₃⟩ := look name
    cases hR : mapLookup R (.atom name) with
    | none => exact Or.inl ⟨rfl, h₁ hR⟩
    | some y =>
      cases hL : mapLookup L (.atom name) with
      | none => exact Or.inr (Or.inl ⟨y, rfl, rfl, h₂ y hR hL⟩)
      | some x =>
        obtain ⟨u, run, fu, sem⟩ := spec name x y hL hR
        exact Or.inr (Or.inr ⟨x, y, u, rfl, rfl, h₃ x y u hL hR run, fu, sem⟩)
  refine ⟨fun q h => (keysU q h).elim (kL q) (kR q), fun name u hu => ?_, fun name p ok => ?_⟩
  · rcases at_name name with ⟨-, hU⟩ | ⟨y, hR, -, hU⟩ | ⟨x, y, u', -, -, hU, fu, -⟩
    · rw [hU] at hu; exact fL name u hu
    · rw [hU] at hu; cases hu; exact fR name _ hR
    · rw [hU] at hu; cases hu; exact fu
  · rcases at_name name with ⟨hR, hU⟩ | ⟨y, hR, hL, hU⟩ | ⟨x, y, u, hL, hR, hU, -, sem⟩
    · rw [hU, hR, dn_none]; simp
    · rw [hU, hR, hL, dn_none]; simp
    · rw [hU, hL, hR, sem p ok]

include kL in
theorem inter_gen2 {I : List (Term × Term)}
    (f : Term → Term → Term → Except Exception Term)
    (look : ∀ name, (mapLookup L (.atom name) = none → mapLookup I (.atom name) = none) ∧
      (mapLookup R (.atom name) = none → mapLookup I (.atom name) = none) ∧
      (∀ x y w, mapLookup L (.atom name) = some x → mapLookup R (.atom name) = some y → f (.atom name) x y = .ok w →
        mapLookup I (.atom name) = keptO name w))
    (keysI : ∀ q, (mapLookup I q).isSome → (mapLookup L q).isSome)
    (spec : ∀ name x y, mapLookup L (.atom name) = some x → mapLookup R (.atom name) = some y → ∃ w,
      f (.atom name) x y = .ok w ∧ (kept (.atom name, w) = Bool.true → Fc name w) ∧
      ∀ p, PtOkC TV LV MV FV name p → dn name (keptO name w) p = (dn name (some x) p && dn name (some y) p)) :
    (∀ q, (mapLookup I q).isSome → ∃ name ∈ names, q = .atom name) ∧
      (∀ name u, mapLookup I (.atom name) = some u → Fc name u) ∧
      ∀ name p, PtOkC TV LV MV FV name p → dn name (mapLookup I (.atom name)) p =
        (dn name (mapLookup L (.atom name)) p && dn name (mapLookup R (.atom name)) p) := by
  have at_name : ∀ name, (mapLookup L (.atom name) = none ∧ mapLookup I (.atom name) = none) ∨
      (mapLookup R (.atom name) = none ∧ mapLookup I (.atom name) = none) ∨
      ∃ x y w, mapLookup L (.atom name) = some x ∧ mapLookup R (.atom name) = some y ∧
        mapLookup I (.atom name) = keptO name w ∧ (kept (.atom name, w) = Bool.true → Fc name w) ∧
        (∀ p, PtOkC TV LV MV FV name p → dn name (keptO name w) p = (dn name (some x) p && dn name (some y) p)) := by
    intro name
    obtain ⟨h₁, h₂, h₃⟩ := look name
    cases hL : mapLookup L (.atom name) with
    | none => exact Or.inl ⟨rfl, h₁ hL⟩
    | some x =>
      cases hR : mapLookup R (.atom name) with
      | none => exact Or.inr (Or.inl ⟨rfl, h₂ hR⟩)
      | some y =>
        obtain ⟨w, run, k, sem⟩ := spec name x y hL hR
        exact Or.inr (Or.inr ⟨x, y, w, rfl, rfl, h₃ x y w hL hR run, k, sem⟩)
  refine ⟨fun q h => kL q (keysI q h), fun name w hw => ?_, fun name p ok => ?_⟩
  · rcases at_name name with ⟨-, hI⟩ | ⟨-, hI⟩ | ⟨x, y, w', -, -, hI, k, -⟩
    · rw [hI] at hw; cases hw
    · rw [hI] at hw; cases hw
    · rw [hI] at hw
      cases kw : kept (.atom name, w')
      · rw [keptO_false kw] at hw; cases hw
      · rw [keptO_true kw] at hw; cases hw; exact k kw
  · rcases at_name name with ⟨hL, hI⟩ | ⟨hR, hI⟩ | ⟨x, y, w, hL, hR, hI, -, sem⟩
    · rw [hI, hL, dn_none]; simp
    · rw [hI, hR, dn_none]; simp
    · rw [hI, hL, hR, sem p ok]

include kL fL in
theorem diff_gen2 (depth : Nat) (fn : Term) (f : Term → Term → Term → Except Exception Term)
    (kR : ∀ q, (mapLookup R q).isSome → ∃ name ∈ names, q = .atom name)
    (call : ∀ q v₁ v₂, Lynx.Dispatcher.pure (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) fn #[q, v₁, v₂] =
      f q v₁ v₂)
    (spec : ∀ name x y, mapLookup L (.atom name) = some x → mapLookup R (.atom name) = some y → ∃ w,
      f (.atom name) x y = .ok w ∧ (kept (.atom name, w) = Bool.true → Fc name w) ∧
      ∀ p, PtOkC TV LV MV FV name p → dn name (keptO name w) p = (dn name (some x) p && !dn name (some y) p)) :
    ∃ O, (mapEntries R).foldlM (fun acc entry =>
        (Dispatch.dispatch (Dispatcher.ofTable Erlang.program.fun_table (depth + 2))
          (.function false "Elixir.Module.Types.Descr" "-dynamic_difference/3-fun-0-" 3 #[fn]) #[entry.1, entry.2, acc] :
          Except Exception Term)) (.map L) = .ok (.map O) ∧
      (∀ q, (mapLookup O q).isSome → ∃ name ∈ names, q = .atom name) ∧
      (∀ name u, mapLookup O (.atom name) = some u → Fc name u) ∧
      ∀ name p, PtOkC TV LV MV FV name p → dn name (mapLookup O (.atom name)) p =
        (dn name (mapLookup L (.atom name)) p && !dn name (mapLookup R (.atom name)) p) := by
  let g : Term → Term → Term → Term := fun q v₁ v₂ =>
    match f q v₁ v₂ with
    | .ok w => w
    | .error _ => .nil
  have value : ∀ q x y w, f q x y = .ok w → g q x y = w := by intro q x y w run; simp [g, run]
  obtain ⟨O, fold, lookO, -⟩ := difference_fold depth fn g (mapEntries R) L (mapEntries_distinct R) (by
    intro e member v₁ found
    have hy := mapLookup_of_mem_mapEntries member
    obtain ⟨name, -, he⟩ := kR e.1 (by simp [hy])
    rw [he] at hy found ⊢
    obtain ⟨w, run, -⟩ := spec name v₁ e.2 found hy
    rw [call, run, value _ _ _ _ run])
  have look := lookup_fold lookO
  have at_name : ∀ name, (mapLookup R (.atom name) = none ∧ mapLookup O (.atom name) = mapLookup L (.atom name)) ∨
      (mapLookup L (.atom name) = none ∧ mapLookup O (.atom name) = none) ∨
      ∃ x y w, mapLookup L (.atom name) = some x ∧ mapLookup R (.atom name) = some y ∧
        mapLookup O (.atom name) = keptO name w ∧ (kept (.atom name, w) = Bool.true → Fc name w) ∧
        ∀ p, PtOkC TV LV MV FV name p → dn name (keptO name w) p = (dn name (some x) p && !dn name (some y) p) := by
    intro name
    rw [look name]
    cases hR : mapLookup R (.atom name) with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some y =>
      cases hL : mapLookup L (.atom name) with
      | none => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | some x =>
        obtain ⟨w, run, k, d⟩ := spec name x y hL hR
        exact Or.inr (Or.inr ⟨x, y, w, rfl, rfl, by simp [value _ _ _ _ run, keptO], k, d⟩)
  have keysO : ∀ q, (mapLookup O q).isSome → ∃ name ∈ names, q = .atom name := by
    intro q h
    rw [lookO] at h
    cases hit : (mapEntries R).find? (fun e => decide (compareExact (fuel q e.1) q e.1 = .eq)) with
    | none => rw [hit] at h; exact kL q h
    | some e =>
      rw [hit] at h
      obtain ⟨qe, -⟩ := find_entry hit
      cases hl : mapLookup L e.1 with
      | none => simp [hl] at h
      | some x =>
        obtain ⟨name, m, he⟩ := kL e.1 (by simp [hl])
        rw [he] at qe
        exact ⟨name, m, (compareExact_eq_atom q name).mp qe⟩
  refine ⟨O, by simpa using fold, keysO, fun name w hw => ?_, fun name p ok => ?_⟩
  · rcases at_name name with ⟨-, hO⟩ | ⟨-, hO⟩ | ⟨x, y, w', -, -, hO, k, -⟩
    · rw [hO] at hw; exact fL name w hw
    · rw [hO] at hw; cases hw
    · rw [hO] at hw
      cases kw : kept (.atom name, w')
      · rw [keptO_false kw] at hw; cases hw
      · rw [keptO_true kw] at hw; cases hw; exact k kw
  · rcases at_name name with ⟨hR, hO⟩ | ⟨hL, hO⟩ | ⟨x, y, w, hL, hR, hO, -, d⟩
    · rw [hO, hR, dn_none]; simp
    · rw [hO, hL, dn_none]; simp
    · rw [hO, hL, hR, d p ok]

end


/-! Optimized operations through the unfoldings of their operands. -/

/-- The function the optimized unions merge fields with. -/
abbrev optUFn (S : Term) : Term := .function false "Elixir.Module.Types.Descr" "-opt_union/3-anonymous-0-" 3 #[S]

/-- The function the optimized differences subtract fields with. -/
abbrev optDFn (S : Term) : Term := .function false "Elixir.Module.Types.Descr" "-opt_difference/3-anonymous-0-" 3 #[S]

theorem unf_opt_union (d : Dispatcher) {a b : Term} {A B : List (Term × Term)} (ha : Unf d a A) (hb : Unf d b B)
    (na : a ≠ .atom "term") (nb : b ≠ .atom "term")
    (ca : Term.compare (Term.fuel a (.map [])) a (.map []) ≠ .eq)
    (cb : Term.compare (Term.fuel b (.map [])) b (.map []) ≠ .eq)
    (sA : mapLookup A (.atom "dynamic") = Option.none) (sB : mapLookup B (.atom "dynamic") = Option.none) (S : Term) :
    Elixir.Module.Types.Descr.«opt_union/3» d a b S =
      Erlang.maps.«merge_with/3» d (optUFn S) (.map A) (.map B) := by
  rw [Elixir.Module.Types.Descr.«opt_union/3».eq_def]
  rcases ha with ⟨rfl, ta⟩ | rfl | ⟨⟨x, y, z, rfl⟩, r, ra, ⟨rfl, ta⟩ | rfl⟩
  · exact absurd rfl na
  all_goals
    rcases hb with ⟨rfl, tb⟩ | rfl | ⟨⟨x', y', z', rfl⟩, r', rb, ⟨rfl, tb⟩ | rfl⟩
    · exact absurd rfl nb
    all_goals (try (have e := ta.symm.trans tb; simp only [Except.ok.injEq, Term.map.injEq] at e; subst e))
    all_goals simp [*, unfold_map, unfold_term, Erlang.erlang.«==/2», getMapKeys_single,
      Elixir.Module.Types.Descr.«symmetrical_merge/3»]

theorem unf_opt_inter (d : Dispatcher) {a b : Term} {A B : List (Term × Term)} (ha : Unf d a A) (hb : Unf d b B)
    (na : a ≠ .atom "term") (nb : b ≠ .atom "term") (S : Term) :
    Elixir.Module.Types.Descr.«opt_intersection/3» d a b S =
      Elixir.Module.Types.Descr.«opt_intersection/3» d (.map A) (.map B) S := by
  rw [Elixir.Module.Types.Descr.«opt_intersection/3».eq_def, Elixir.Module.Types.Descr.«opt_intersection/3».eq_def]
  rcases ha with ⟨rfl, ta⟩ | rfl | ⟨⟨x, y, z, rfl⟩, r, ra, ⟨rfl, ta⟩ | rfl⟩
  · exact absurd rfl na
  all_goals
    rcases hb with ⟨rfl, tb⟩ | rfl | ⟨⟨x', y', z', rfl⟩, r', rb, ⟨rfl, tb⟩ | rfl⟩
    · exact absurd rfl nb
    all_goals (try (have e := ta.symm.trans tb; simp only [Except.ok.injEq, Term.map.injEq] at e; subst e))
    all_goals simp [*, unfold_map, unfold_term]

theorem unf_opt_diff (d : Dispatcher) {a b : Term} {A B : List (Term × Term)} (ha : Unf d a A) (hb : Unf d b B)
    (nb : b ≠ .atom "term") (cb : Term.compare (Term.fuel b (.map [])) b (.map []) ≠ .eq) (nB : B ≠ [])
    (sA : mapLookup A (.atom "dynamic") = Option.none) (sB : mapLookup B (.atom "dynamic") = Option.none) (S : Term) :
    Elixir.Module.Types.Descr.«opt_difference/3» d a b S =
      Erlang.maps.«fold/3» d (.function false "Elixir.Module.Types.Descr" "-dynamic_difference/3-fun-0-" 3
        #[optDFn S]) (.map A) (.map B) := by
  have hB := map_ne_none nB
  rw [Elixir.Module.Types.Descr.«opt_difference/3».eq_def]
  rcases hb with ⟨rfl, tb⟩ | rfl | ⟨⟨x', y', z', rfl⟩, r', rb, ⟨rfl, tb⟩ | rfl⟩
  · exact absurd rfl nb
  all_goals
    rcases ha with ⟨rfl, ta⟩ | rfl | ⟨⟨x, y, z, rfl⟩, r, ra, ⟨rfl, ta⟩ | rfl⟩
    all_goals (try (have e := ta.symm.trans tb; simp only [Except.ok.injEq, Term.map.injEq] at e; subst e))
    all_goals
      simp [*, unfold_map, unfold_term, Erlang.erlang.«==/2»,
        Lynx.Except.orElse, isMember, static_map sA, static_map sB]
      unfold Elixir.Module.Types.Descr.«dynamic_difference/3»
      simp [*, Erlang.erlang.«==/2»]

open Classical in
theorem unf_opt_diff_nil (d : Dispatcher) {a b : Term} {A : List (Term × Term)} (ha : Unf d a A) (hb : Unf d b [])
    (nb : b ≠ .atom "term") (cb : Term.compare (Term.fuel b (.map [])) b (.map []) ≠ .eq)
    (sA : mapLookup A (.atom "dynamic") = Option.none) (S : Term) :
    Elixir.Module.Types.Descr.«opt_difference/3» d a b S = .ok (if a = .atom "term" then a else .map A) := by
  rw [Elixir.Module.Types.Descr.«opt_difference/3».eq_def]
  rcases hb with ⟨rfl, tb⟩ | rfl | ⟨⟨x', y', z', rfl⟩, r', rb, ⟨rfl, tb⟩ | rfl⟩
  · exact absurd rfl nb
  all_goals
    rcases ha with ⟨rfl, ta⟩ | rfl | ⟨⟨x, y, z, rfl⟩, r, ra, ⟨rfl, ta⟩ | rfl⟩
    all_goals (try (have e := ta.symm.trans tb; simp only [Except.ok.injEq, Term.map.injEq] at e; subst e))
    all_goals
      simp [*, unfold_map, unfold_term, Erlang.erlang.«==/2»,
        Lynx.Except.orElse, isMember, static_map sA, static_map (X := []) rfl]
  all_goals first
    | done
    | (unfold Elixir.Module.Types.Descr.«dynamic_difference/3»; simp [*, Erlang.erlang.«==/2»])
    | simp_all


/-- Optimized unions merge fields, uniting those in both. -/
theorem opt_merge_lookup (depth : Nat) (L R : List (Term × Term)) (seen : Term)
    (calls : ∀ q x y, mapLookup L q = some x → mapLookup R q = some y →
      ∃ u, Elixir.Module.Types.Descr.«opt_union/4» (D depth) q x y seen = .ok u) :
    ∃ U, (Erlang.maps.«merge_with/3» (D (depth + 1)) (optUFn seen) (.map L) (.map R) : Except Exception Term) =
        .ok (.map U) ∧
      (∀ name, (mapLookup R (.atom name) = Option.none → mapLookup U (.atom name) = mapLookup L (.atom name)) ∧
        (∀ y, mapLookup R (.atom name) = some y → mapLookup L (.atom name) = Option.none →
          mapLookup U (.atom name) = some y) ∧
        (∀ x y u, mapLookup L (.atom name) = some x → mapLookup R (.atom name) = some y →
          Elixir.Module.Types.Descr.«opt_union/4» (D depth) (.atom name) x y seen = .ok u →
          mapLookup U (.atom name) = some u)) ∧
      ∀ q, (mapLookup U q).isSome → (mapLookup L q).isSome ∨ (mapLookup R q).isSome := by
  let g : Term → Term → Term → Term := fun k₀ v₁ v₂ =>
    match Elixir.Module.Types.Descr.«opt_union/4» (D depth) k₀ v₁ v₂ seen with
    | .ok w => w
    | .error _ => .nil
  have value : ∀ q x y u, Elixir.Module.Types.Descr.«opt_union/4» (D depth) q x y seen = .ok u → g q x y = u := by
    intro q x y u run; simp [g, run]
  obtain ⟨out, run, look⟩ := Erlang.maps.merge_with_lookup
    (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) false "Elixir.Module.Types.Descr" "-opt_union/3-anonymous-0-"
      #[seen] L R g (by
      intro e me x hx
      have hy := mapLookup_of_mem_mapEntries me
      obtain ⟨u, ru⟩ := calls e.1 x e.2 hx hy
      rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_union/3-anonymous-0-/3».pure]
      simp only [Elixir.Module.Types.Descr.«-opt_union/3-anonymous-0-/4»]
      rw [ru, value _ _ _ _ ru])
  have look' : ∀ name, mapLookup out (.atom name) =
      match mapLookup R (.atom name) with
      | some y => some (match mapLookup L (.atom name) with | some x => g (.atom name) x y | none => y)
      | none => mapLookup L (.atom name) := by
    intro name
    rw [look, find_atom]
    cases mapLookup R (.atom name) <;> rfl
  refine ⟨out, by simpa using run, fun name => ⟨fun hR => ?_, fun y hR hL => ?_, fun x y u hL hR ru => ?_⟩,
    fun q h => ?_⟩
  · rw [look', hR]
  · rw [look', hR, hL]
  · rw [look', hR, hL]; simp only [value _ _ _ _ ru]
  · rw [look] at h
    split at h
    · rename_i e hit; exact Or.inr (find_isSome R q hit)
    · exact Or.inl h


section
variable {a b : Term} {A B : List (Term × Term)} {K : Nat} (uA : ∀ m, 3 ≤ m → Unf (D m) a A)
  (uB : ∀ m, 3 ≤ m → Unf (D m) b B) (sA : mapLookup A (.atom "dynamic") = Option.none)
  (sB : mapLookup B (.atom "dynamic") = Option.none) (S : Term) (g : Term → Term → Term → Term)
include uA uB sA sB

/-- Optimized unions through the unfoldings of their operands are the same at every call depth at which the unions of
their fields are. -/
theorem unf_union_congr
    (c : ∀ k, K ≤ k → ∀ q x y, mapLookup A q = some x → mapLookup B q = some y →
      Elixir.Module.Types.Descr.«opt_union/4» (D k) q x y S = .ok (g q x y))
    {m m' : Nat} (hm : K + 1 ≤ m) (hm' : K + 1 ≤ m') (h3 : 3 ≤ m) (h3' : 3 ≤ m') :
    Elixir.Module.Types.Descr.«opt_union/3» (D m) a b S = Elixir.Module.Types.Descr.«opt_union/3» (D m') a b S := by
  by_cases ta : a = .atom "term"
  · subst ta; rw [opt_union_term_left, opt_union_term_left]
  by_cases tb : b = .atom "term"
  · subst tb; rw [opt_union_term_r, opt_union_term_r]
  by_cases na : Term.compare (Term.fuel a (.map [])) a (.map []) = .eq
  · rw [opt_union_none_l _ ta tb na, opt_union_none_l _ ta tb na]
  by_cases nb : Term.compare (Term.fuel b (.map [])) b (.map []) = .eq
  · rw [opt_union_none_r _ ta tb na nb, opt_union_none_r _ ta tb na nb]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', m' = n' + 1 := ⟨m' - 1, by omega⟩
  rw [unf_opt_union _ (uA _ h3) (uB _ h3) ta tb na nb sA sB, unf_opt_union _ (uA _ h3') (uB _ h3') ta tb na nb sA sB]
  refine merge_with_congrU (D (n + 1)) (D (n' + 1)) false _ _ #[S] A B g ?_ ?_
  · intro e me x hx
    rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_union/3-anonymous-0-/3».pure]
    simp only [Elixir.Module.Types.Descr.«-opt_union/3-anonymous-0-/4»]
    exact c n (by omega) e.1 x e.2 hx (mapLookup_of_mem_mapEntries me)
  · intro e me x hx
    rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_union/3-anonymous-0-/3».pure]
    simp only [Elixir.Module.Types.Descr.«-opt_union/3-anonymous-0-/4»]
    exact c n' (by omega) e.1 x e.2 hx (mapLookup_of_mem_mapEntries me)

/-- Optimized intersections through the unfoldings of their operands are the same at every call depth at which the
intersections of their fields are. -/
theorem unf_inter_congr
    (c : ∀ k, K ≤ k → ∀ q x y, mapLookup A q = some x → mapLookup B q = some y →
      Elixir.Module.Types.Descr.«opt_intersection/4» (D k) q x y S = .ok (g q x y))
    {m m' : Nat} (hm : K + 1 ≤ m) (hm' : K + 1 ≤ m') (h3 : 3 ≤ m) (h3' : 3 ≤ m') :
    Elixir.Module.Types.Descr.«opt_intersection/3» (D m) a b S =
      Elixir.Module.Types.Descr.«opt_intersection/3» (D m') a b S := by
  by_cases ta : a = .atom "term"
  · subst ta; rw [opt_inter_term_l, opt_inter_term_l]
  by_cases tb : b = .atom "term"
  · subst tb; rw [opt_inter_term_r, opt_inter_term_r]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', m' = n' + 1 := ⟨m' - 1, by omega⟩
  rw [unf_opt_inter _ (uA _ h3) (uB _ h3) ta tb, unf_opt_inter _ (uA _ h3') (uB _ h3') ta tb]
  exact opt_inter3_congr n n' A B S sA sB g (c n (by omega)) (c n' (by omega))

/-- Optimized differences through the unfoldings of their operands are the same at every call depth at which the
differences of their fields are. -/
theorem unf_diff_congr
    (c : ∀ k, K ≤ k → ∀ q x y, mapLookup A q = some x → mapLookup B q = some y →
      Elixir.Module.Types.Descr.«opt_difference/4» (D k) q x y S = .ok (g q x y))
    {m m' : Nat} (hm : K + 2 ≤ m) (hm' : K + 2 ≤ m') (h3 : 3 ≤ m) (h3' : 3 ≤ m') :
    Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b S =
      Elixir.Module.Types.Descr.«opt_difference/3» (D m') a b S := by
  by_cases tb : b = .atom "term"
  · subst tb; rw [opt_diff_term_r, opt_diff_term_r]
  by_cases nb : Term.compare (Term.fuel b (.map [])) b (.map []) = .eq
  · rw [opt_diff_none_r _ tb nb, opt_diff_none_r _ tb nb]
  by_cases nB : B = []
  · subst nB
    rw [unf_opt_diff_nil _ (uA m h3) (uB m h3) tb nb sA, unf_opt_diff_nil _ (uA m' h3') (uB m' h3') tb nb sA]
  have calls : ∀ k, K ≤ k → ∀ e ∈ mapEntries B, ∀ v₁, mapLookup A e.1 = some v₁ →
      Lynx.Dispatcher.pure (Dispatcher.ofTable Erlang.program.fun_table (k + 1)) (optDFn S) #[e.1, v₁, e.2] =
        .ok (g e.1 v₁ e.2) := by
    intro k hk e me v₁ hv
    rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_difference/3-anonymous-0-/3».pure]
    simp only [Elixir.Module.Types.Descr.«-opt_difference/3-anonymous-0-/4»]
    exact c k hk e.1 v₁ e.2 hv (mapLookup_of_mem_mapEntries me)
  have key : ∀ k (O : List (Term × Term)), 1 ≤ k → (mapEntries B).foldlM (fun acc entry =>
        (Dispatch.dispatch (Dispatcher.ofTable Erlang.program.fun_table (k + 2))
          (.function false "Elixir.Module.Types.Descr" "-dynamic_difference/3-fun-0-" 3 #[optDFn S])
          #[entry.1, entry.2, acc] : Except Exception Term)) (.map A) = .ok (.map O) →
      Elixir.Module.Types.Descr.«opt_difference/3» (D (k + 2)) a b S = .ok (.map O) := by
    intro k O hk fold
    rw [unf_opt_diff _ (uA _ (by omega)) (uB _ (by omega)) tb nb nB sA sB]
    simp [Erlang.maps.«fold/3»]
    simpa using fold
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', m' = n' + 2 := ⟨m' - 2, by omega⟩
  obtain ⟨M₁, f₁, -, e₁⟩ := difference_fold n (optDFn S) g (mapEntries B) A (mapEntries_distinct B)
    (calls n (by omega))
  obtain ⟨M₂, f₂, -, e₂⟩ := difference_fold n' (optDFn S) g (mapEntries B) A (mapEntries_distinct B)
    (calls n' (by omega))
  rw [key n M₁ (by omega) f₁, key n' M₂ (by omega) f₂, e₁, e₂]

end

/-! Membership transfers between semantic classes with any function classes: maps over the fields of a class hold the
same values in any class containing it. -/

section
variable {V : Type} {den den' : Term → V → Prop}

theorem allows_congrOn {args : List Term} {ret : Term} {r : FunSem.Row V}
    (h : ∀ x, (some x ∈ r.1 ∨ r.2 = some x) → ∀ t, (t ∈ args ∨ t = ret) → (den t x ↔ den' t x)) :
    FunSem.Allows (args.map den, den ret) r ↔ FunSem.Allows (args.map den', den' ret) r := by
  unfold FunSem.Allows
  have dom : FunSem.InDom (args.map den) r.1 ↔ FunSem.InDom (args.map den') r.1 :=
    inDom_congr (by simp) fun i hi hi' x e => by
      simp only [List.getElem_map]
      exact h x (Or.inl (List.mem_of_getElem? e)) _ (Or.inl (List.getElem_mem _))
  rw [dom]
  constructor <;> intro hh d <;> obtain ⟨y, ey, hy⟩ := hh d <;>
    exact ⟨y, ey, by first | exact (h y (Or.inr ey) ret (Or.inr rfl)).mp hy |
      exact (h y (Or.inr ey) ret (Or.inr rfl)).mpr hy⟩

end

theorem valF_toW (E : Term → Prop) (Nd : List Term) (exp : Term → Term) {k : Nat} {g : List (FunSem.Row GVal)}
    (hv : GVal.WF (.fn k g)) :
    valF E (fun a x => gden E Nd exp x a) g = valF E (gdw E Nd exp) (g.map (rowMap toW)) := by
  rw [valF_map, valF_congr fun r mr x m t => agree_comp E Nd exp hv ⟨r, mr, m⟩ t]

theorem gdw_cgA {Fn : Term → Prop} {Nd : List Term} {exp : Term → Term} {Ty : Term → Prop} {K : Nat}
    (gc : GClass Fn Nd Ty exp K) : DenCongr Ty (gdw Ty Nd exp) := fun ha ha' c => funext fun v => propext
  ⟨fun h => gdw_resp gc ha' ha (Lynx.Term.compare_eq_symm c) v h, fun h => gdw_resp gc ha ha' c v h⟩

section
variable {Fn₁ Fn₂ : Term → Prop} {Nd : List Term} {Ty₁ Ty₂ : Term → Prop} {exp : Term → Term} {K₁ K₂ : Nat}
  (gc₁ : GClass Fn₁ Nd Ty₁ exp K₁) (gc₂ : GClass Fn₂ Nd Ty₂ exp K₂) (sub : ∀ {x}, Ty₁ x → Ty₂ x)
include gc₁ gc₂ sub

/-- Maps over the fields of the first class hold the same values in both, given the values of their components. -/
theorem gdw_mapA {v : GVal} (hv : GVal.WF v)
    (ih : ∀ c, GVal.Comp c v → ∀ e, Ty₁ e → (gdw Ty₁ Nd exp e (toW c) ↔ gdw Ty₂ Nd exp e (toW c)))
    {M : List (Term × Term)} (sM : DescrC Fn₁ (TField Ty₁) (LF Ty₁) (MField Ty₁) M) :
    gdw Ty₁ Nd exp (.map M) ⟨v, hv⟩ ↔ gdw Ty₂ Nd exp (.map M) ⟨v, hv⟩ := by
  rw [gdw_map_iff gc₁, gdw_map_iff gc₂]
  cases v with
  | bit i => exact Iff.rfl
  | atm t => exact Iff.rfl
  | fn k g =>
    show dn "fun" (mapLookup M (.atom "fun")) (0, .integer k, valF Ty₁ (fun a x => gden Ty₁ Nd exp x a) g) =
        Bool.true ↔
      dn "fun" (mapLookup M (.atom "fun")) (0, .integer k, valF Ty₂ (fun a x => gden Ty₂ Nd exp x a) g) = Bool.true
    rw [valF_toW _ _ _ hv, valF_toW _ _ _ hv]
    cases hl : mapLookup M (.atom "fun") with
    | none => simp only [dn_none]
    | some f =>
      obtain ⟨p, R, rfl, -, bR, -⟩ := gc₁.fn.funA (fieldC_fun (sM.fields _ f hl))
      rw [dn_fun, dn_fun, arity_tag, arity_tag]
      simp only [evalR]
      cases hb : mapLookup R (.integer k) with
      | none => rfl
      | some b =>
        simp only [Option.elim]
        rw [eval_ext (bR _ _ hb) fun t ht => ?_]
        obtain ⟨n', -, k', args, ret, rfl, -, hargs, hret⟩ := ht
        apply Bool.eq_iff_iff.mpr
        rw [valF_iff (gdw_cgA gc₁) _ hargs hret, valF_iff (gdw_cgA gc₂) _ (fun a ma => sub (hargs a ma)) (sub hret)]
        refine forall₂_congr fun r mr => ?_
        obtain ⟨r', mr', rfl⟩ := List.mem_map.mp mr
        refine (allows_congrOn fun x mx t mt => ?_).symm
        have ht : Ty₁ t := mt.elim (hargs t) (fun e => e ▸ hret)
        obtain ⟨c, mc, rfl⟩ : ∃ c, (some c ∈ r'.1 ∨ r'.2 = some c) ∧ toW c = x := by
          rcases mx with mx | mx
          · simp only [rowMap, List.mem_map] at mx
            obtain ⟨o, mo, eo⟩ := mx
            cases o with
            | none => cases eo
            | some c => exact ⟨c, Or.inl mo, by simpa using eo⟩
          · simp only [rowMap] at mx
            cases h : r'.2 with
            | none => rw [h] at mx; cases mx
            | some c => rw [h] at mx; exact ⟨c, Or.inr rfl, by simpa using mx⟩
        exact (ih c ⟨r', mr', mc⟩ t ht).symm
  | tup vs =>
    show dn "tuple" (mapLookup M (.atom "tuple")) (0, .nil, valT Ty₁ (fun a x => gden Ty₁ Nd exp x a) vs) =
        Bool.true ↔
      dn "tuple" (mapLookup M (.atom "tuple")) (0, .nil, valT Ty₂ (fun a x => gden Ty₂ Nd exp x a) vs) = Bool.true
    rw [valT_toW _ _ _ hv, valT_toW _ _ _ hv]
    cases hl : mapLookup M (.atom "tuple") with
    | none => simp only [dn_none]
    | some f =>
      rw [dn_tuple, dn_tuple]
      rcases fieldC_tuple (sM.fields _ f hl) with ⟨k, rfl⟩ | wf
      · rw [denO_top, denO_top]
      · rw [denO_bdd tlit_not wf, denO_bdd tlit_not wf,
          eval_ext wf fun t ht => valT_transfer gc₁ gc₂ sub (fun e he w mw => by
            obtain ⟨c, mc, rfl⟩ := List.mem_map.mp mw
            exact ih c mc e he) ht]
  | lst xs last =>
    show dn "list" (mapLookup M (.atom "list")) (0, .nil, valL Ty₁ (fun a x => gden Ty₁ Nd exp x a) ⟨xs, last⟩) =
        Bool.true ↔
      dn "list" (mapLookup M (.atom "list")) (0, .nil, valL Ty₂ (fun a x => gden Ty₂ Nd exp x a) ⟨xs, last⟩) =
        Bool.true
    rw [valL_toW _ _ _ hv, valL_toW _ _ _ hv]
    cases hl : mapLookup M (.atom "list") with
    | none => simp only [dn_none]
    | some f =>
      have wf := fieldC_list (sM.fields _ f hl)
      rw [dn_list, dn_list, denL, denL,
        eval_ext wf fun t ht => valL_transfer gc₁ gc₂ sub (fun e he w mw => by
          rcases mw with mw | rfl
          · obtain ⟨c, mc, rfl⟩ := List.mem_map.mp mw
            exact ih c (Or.inl mc) e he
          · exact ih last (Or.inr rfl) e he) ht]
  | mp fs =>
    show dn "map" (mapLookup M (.atom "map")) (0, .nil, valM Ty₁ (fun a x => gden Ty₁ Nd exp x a) (gmw fs)) =
        Bool.true ↔
      dn "map" (mapLookup M (.atom "map")) (0, .nil, valM Ty₂ (fun a x => gden Ty₂ Nd exp x a) (gmw fs)) =
        Bool.true
    rw [valM_toW _ _ _ hv, valM_toW _ _ _ hv]
    cases hl : mapLookup M (.atom "map") with
    | none => simp only [dn_none]
    | some f =>
      rw [dn_map, dn_map]
      rcases fieldC_map (sM.fields _ f hl) with ⟨k, rfl⟩ | wf
      · rw [denO_top, denO_top]
      · rw [denO_bdd mlit_not wf, denO_bdd mlit_not wf,
          eval_ext wf fun t ht => valM_transfer gc₁ gc₂ sub (fun e he k y ey => by
            obtain ⟨c, ec, rfl⟩ := Option.map_eq_some_iff.mp ey
            exact ih c (gmw_comp ec) e he) ht]

theorem gdw_transferA_lt : ∀ (n : Nat) (w : GW), sizeOf w.1 < n → ∀ {x : Term}, Ty₁ x →
    (gdw Ty₁ Nd exp x w ↔ gdw Ty₂ Nd exp x w)
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, ⟨v, hv⟩, hs, x, hx => by
    have ih : ∀ c, GVal.Comp c v → ∀ e, Ty₁ e → (gdw Ty₁ Nd exp e (toW c) ↔ gdw Ty₂ Nd exp e (toW c)) :=
      fun c cc e he => gdw_transferA_lt n (toW c) (by
        rw [toW_val (hv.comp cc)]; have := GVal.sizeOf_comp cc; simp only at hs; omega) he
    have notNode : ∀ {y}, Ty₁ y → y ∉ Nd → (gdw Ty₁ Nd exp y ⟨v, hv⟩ ↔ gdw Ty₂ Nd exp y ⟨v, hv⟩) := by
      intro y hy ny
      rcases gc₁.cases hy with rfl | mn | ⟨M, rfl, sM⟩
      · exact ⟨fun _ => gden_term (term_notin gc₂) v, fun _ => gden_term (term_notin gc₁) v⟩
      · exact absurd mn ny
      · exact gdw_mapA gc₁ gc₂ sub hv ih sM
    by_cases mx : x ∈ Nd
    · obtain ⟨he, ne⟩ := gc₁.expd x mx
      have := notNode he ne
      simp only [gdw] at this ⊢
      rw [gden_node mx ne, gden_node mx ne]
      exact this
    · exact notNode hx mx

/-- Membership in a type of a class included in another does not depend on which of the two classes gives the
semantics, whatever their function classes. -/
theorem gdw_transferA {x : Term} (hx : Ty₁ x) (w : GW) : gdw Ty₁ Nd exp x w ↔ gdw Ty₂ Nd exp x w :=
  gdw_transferA_lt gc₁ gc₂ sub _ w (Nat.lt_succ_self _) hx

theorem gdw_transfer_map {M : List (Term × Term)} (sM : DescrC Fn₁ (TField Ty₁) (LF Ty₁) (MField Ty₁) M) (w : GW) :
    gdw Ty₁ Nd exp (.map M) w ↔ gdw Ty₂ Nd exp (.map M) w :=
  gdw_mapA gc₁ gc₂ sub w.2 (fun c _ e he => gdw_transferA gc₁ gc₂ sub he (toW c)) sM

end


/-! The unfoldings of the group's own types. -/

section
variable {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X)
include g no mfx

theorem om_unf {a : Term} (ha : OM Nd L N a) :
    ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧ OMap Nd L N A ∧ HashD N (· ∈ L) (.map A) := by
  obtain ⟨T, term, sT, -⟩ := termC (FV := fun _ _ => True) (expOps (e0_term g) (e0_shape no)) (Fn := FunTop)
    (funTop_class (E := E0 Nd L N)).top
  rcases ha.2 with rfl | mn | ⟨M, rfl, sM⟩
  · exact ⟨T, fun m _ => Or.inl ⟨rfl, term⟩, sT, g.term T term⟩
  · have tr : IsTriple a := let ⟨k, x, S, e⟩ := no.shape a mn; ⟨_, _, _, e⟩
    rcases mfx a mn with h | ⟨X, h, sX⟩
    · exact ⟨T, fun m hm => Or.inr (Or.inr ⟨tr, _, no.run a mn m hm, Or.inl ⟨h, term⟩⟩), sT, g.term T term⟩
    · refine ⟨X, fun m hm => Or.inr (Or.inr ⟨tr, _, no.run a mn m hm, Or.inr h⟩), sX, ?_⟩
      rw [← h]; exact exp_hashD g no mn
  · exact ⟨M, fun m _ => Or.inr (Or.inl rfl), sM, ha.1⟩

omit g mfx in
theorem om_ne_none {a : Term} (ha : OM Nd L N a) (nt : a ≠ .atom "term")
    (c : Term.compare (Term.fuel a (.map [])) a (.map []) = .eq) : a = .map [] := by
  rcases ha.2 with rfl | mn | ⟨M, rfl, -⟩
  · exact absurd rfl nt
  · obtain ⟨k, x, S, rfl⟩ := no.shape _ mn; exact absurd c triple_ne_none
  · by_cases e : M = []
    · rw [e]
    · exact absurd c (map_ne_none e)

end


/-! Optimized operations on the group's own types, given those of their literal elements at lower seen sets. -/

/-- Results of the optimized operations over a class: its types, or maps over its fields. -/
def ResC (Fn Ty : Term → Prop) (c : Term) : Prop :=
  Ty c ∨ ∃ U, c = .map U ∧ DescrC Fn (TField Ty) (LF Ty) (MField Ty) U

/-- Results of the optimized operations over a class whose map literals hold types of the class `Tm`. -/
def ResC2 (Fn Ty Tm : Term → Prop) (c : Term) : Prop :=
  Ty c ∨ ∃ U, c = .map U ∧ DescrC Fn (TField Ty) (LF Ty) (MField Tm) U

theorem ResC2.resC {Fn Ty Tm : Term → Prop} (sub : ∀ {a}, Tm a → Ty a) {c : Term} (h : ResC2 Fn Ty Tm c) : ResC Fn Ty c := by
  rcases h with h | ⟨U, rfl, sU⟩
  · exact Or.inl h
  · exact Or.inr ⟨U, rfl, sU.monoF id id id (OField.mono fun _ h => MLit.mono (fun _ h => sub h) h)⟩

section
variable {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X)
  {Fn Ty : Term → Prop} {K Ke : Nat} (gc : GClass Fn Nd Ty exp K) (ef : OptBase Ty GW (gdw Ty Nd exp) Ke)
  (hKe : K + 3 ≤ Ke) (omty : ∀ {a}, OM Nd L N a → Ty a)
include g no mfx gc ef hKe omty

omit ef hKe in
theorem om_unfT {a : Term} (ha : OM Nd L N a) :
    ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧ OMap Nd L N A ∧ HashD N (· ∈ L) (.map A) ∧
      (∀ w, gdw Ty Nd exp a w ↔ gdw Ty Nd exp (.map A) w) := by
  obtain ⟨A, uA, sA, hA⟩ := om_unf g no mfx ha
  obtain ⟨A', uA', -, eA⟩ := eld_unfTF gc (omty ha)
  obtain rfl := unf_det (uA' 3 (Nat.le_refl _)) (uA 3 (Nat.le_refl _))
  exact ⟨A', uA, sA, hA, eA⟩

/-- Optimized unions of the group's own types. -/
theorem om_opt_union {a b : Term} (ha : OM Nd L N a) (hb : OM Nd L N b) (S : List (Term × Term)) {m : Nat}
    (hm : Ke + 5 ≤ m) :
    ∃ c, ResC2 Fn Ty TN c ∧ Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map S) = .ok c ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∨ gdw Ty Nd exp b w := by
  have hK := gc.hK
  have e0ty : ∀ {a}, E0 Nd L N a → Ty a := fun h => omty (e0_om h)
  have tt := fun (w : GW) => gden_term (E := Ty) (exp := exp) (term_notin gc) w.1
  by_cases ta : a = .atom "term"
  · subst ta
    exact ⟨_, Or.inl gc.ops.term, opt_union_term_left _ _ _, fun w => ⟨fun _ => Or.inl (tt w), fun _ => tt w⟩⟩
  by_cases tb : b = .atom "term"
  · subst tb
    exact ⟨_, Or.inl gc.ops.term, opt_union_term_r _ _ _, fun w => ⟨fun _ => Or.inr (tt w), fun _ => tt w⟩⟩
  by_cases na : Term.compare (Term.fuel a (.map [])) a (.map []) = .eq
  · have e := om_ne_none no ha ta na
    subst e
    exact ⟨b, Or.inl (omty hb), opt_union_none_l _ ta tb na,
      fun w => ⟨Or.inr, fun h => h.elim (fun h' => absurd h' (gdw_none gc w)) id⟩⟩
  by_cases nb : Term.compare (Term.fuel b (.map [])) b (.map []) = .eq
  · have e := om_ne_none no hb tb nb
    subst e
    exact ⟨a, Or.inl (omty ha), opt_union_none_r _ ta tb na nb,
      fun w => ⟨Or.inl, fun h => h.elim id (fun h' => absurd h' (gdw_none gc w))⟩⟩
  obtain ⟨A, uA, sA, hA, eA⟩ := om_unfT g no mfx gc omty ha
  obtain ⟨B, uB, sB, hB, eB⟩ := om_unfT g no mfx gc omty hb
  have gA := omap_gf sA hA
  have gB := omap_gf sB hB
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show Ke + 4 + 1 ≤ m by omega)
  obtain ⟨U, run, look, keysU⟩ := opt_merge_lookup n A B (.map S) (fun q x y hx hy => by
    obtain ⟨name, -, rfl⟩ := gA.keys q (by simp [hx])
    obtain ⟨u, run, -⟩ := gf_opt_union gc ef hKe e0ty (gA.fields name x hx) (gB.fields name y hy) S (m := n)
      (by omega)
    exact ⟨u, run⟩)
  obtain ⟨kU, fU, semU⟩ := union_gen2 (Fc := FieldC Fn (TField Ty) (LF Ty) (MField TN)) gA.keys
    (fun name x hx => gf_upN gc.ftop e0ty (gA.fields name x hx)) gB.keys (fun name x hx => gf_upN gc.ftop e0ty (gB.fields name x hx))
    (fun q x y => Elixir.Module.Types.Descr.«opt_union/4» (D n) q x y (.map S)) look keysU
    (fun name x y hx hy => gf_opt_union gc ef hKe e0ty (gA.fields name x hx) (gB.fields name y hy) S (m := n)
      (by omega))
  refine ⟨.map U, Or.inr ⟨U, rfl, ⟨kU, fU⟩⟩, ?_, fun w => ?_⟩
  · rw [unf_opt_union _ (uA _ (by omega)) (uB _ (by omega)) ta tb na nb sA.static sB.static]; exact run
  · rw [eA, eB, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc, semU _ _ (gptW _ _ _ w).2.2, Bool.or_eq_true]

/-- Optimized unions of the group's own types, the same at every call depth. -/
theorem om_opt_unionU {a b : Term} (ha : OM Nd L N a) (hb : OM Nd L N b) (S : List (Term × Term)) :
    ∃ c, ResC2 Fn Ty TN c ∧ (∀ m, Ke + 5 ≤ m → Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map S) = .ok c) ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∨ gdw Ty Nd exp b w := by
  obtain ⟨c, hc, run₀, sem⟩ := om_opt_union g no mfx gc ef hKe omty ha hb S (Nat.le_refl _)
  refine ⟨c, hc, fun m hm => ?_, sem⟩
  rw [← run₀]
  have hK := gc.hK
  have e0ty : ∀ {a}, E0 Nd L N a → Ty a := fun h => omty (e0_om h)
  by_cases ta : a = .atom "term"
  · subst ta; rw [opt_union_term_left, opt_union_term_left]
  by_cases tb : b = .atom "term"
  · subst tb; rw [opt_union_term_r, opt_union_term_r]
  by_cases na : Term.compare (Term.fuel a (.map [])) a (.map []) = .eq
  · have e := om_ne_none no ha ta na
    subst e
    rw [opt_union_none_l _ ta tb na, opt_union_none_l _ ta tb na]
  by_cases nb : Term.compare (Term.fuel b (.map [])) b (.map []) = .eq
  · have e := om_ne_none no hb tb nb
    subst e
    rw [opt_union_none_r _ ta tb na nb, opt_union_none_r _ ta tb na nb]
  obtain ⟨A, uA, sA, hA, eA⟩ := om_unfT g no mfx gc omty ha
  obtain ⟨B, uB, sB, hB, eB⟩ := om_unfT g no mfx gc omty hb
  have gA := omap_gf sA hA
  have gB := omap_gf sB hB
  let gf : Term → Term → Term → Term := fun q x y =>
    match Elixir.Module.Types.Descr.«opt_union/4» (D (Ke + 3)) q x y (.map S) with | .ok w => w | .error _ => .nil
  have calls : ∀ k, Ke + 3 ≤ k → ∀ e ∈ mapEntries B, ∀ x, mapLookup A e.1 = some x →
      (D (k + 1)).pure (optUFn (.map S)) #[e.1, x, e.2] = .ok (gf e.1 x e.2) := by
    intro k hk e me x hx
    have hy := mapLookup_of_mem_mapEntries me
    obtain ⟨name, -, he⟩ := gA.keys e.1 (by simp [hx])
    rw [he] at hx hy
    obtain ⟨u, r, -⟩ := gf_opt_unionU gc ef hKe e0ty (gA.fields name x hx) (gB.fields name e.2 hy) S
    rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_union/3-anonymous-0-/3».pure]
    simp only [Elixir.Module.Types.Descr.«-opt_union/3-anonymous-0-/4»]
    rw [he, r k hk]
    simp [gf, r (Ke + 3) (Nat.le_refl _)]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [unf_opt_union _ (uA _ (by omega)) (uB _ (by omega)) ta tb na nb sA.static sB.static,
    unf_opt_union _ (uA _ (by omega)) (uB _ (by omega)) ta tb na nb sA.static sB.static]
  exact merge_with_congrU (D (n + 1)) (D (Ke + 4 + 1)) false _ _ #[.map S] A B gf (calls n (by omega))
    (calls (Ke + 4) (by omega))

variable {S : List (Term × Term)}
  (IH : ∀ S', left (optUniv L) S' < left (optUniv L) S → OptAt (E0 Nd L N) (E0 Nd L N) Ty GW (gdw Ty Nd exp) Ke S')
include IH

/-- Optimized intersections of the group's own types. -/
theorem om_opt_inter {a b : Term} (ha : OM Nd L N a) (hb : OM Nd L N b) {m : Nat} (hm : Ke + 5 ≤ m) :
    ∃ c, ResC2 Fn Ty TN c ∧ Elixir.Module.Types.Descr.«opt_intersection/3» (D m) a b (.map S) = .ok c ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∧ gdw Ty Nd exp b w := by
  have hK := gc.hK
  have e0ty : ∀ {a}, E0 Nd L N a → Ty a := fun h => omty (e0_om h)
  have tt := fun (w : GW) => gden_term (E := Ty) (exp := exp) (term_notin gc) w.1
  by_cases ta : a = .atom "term"
  · subst ta
    exact ⟨b, Or.inl (omty hb), opt_inter_term_l _ _ _, fun w => ⟨fun h => ⟨tt w, h⟩, fun h => h.2⟩⟩
  by_cases tb : b = .atom "term"
  · subst tb
    exact ⟨a, Or.inl (omty ha), opt_inter_term_r _ _ _, fun w => ⟨fun h => ⟨h, tt w⟩, fun h => h.1⟩⟩
  obtain ⟨A, uA, sA, hA, eA⟩ := om_unfT g no mfx gc omty ha
  obtain ⟨B, uB, sB, hB, eB⟩ := om_unfT g no mfx gc omty hb
  have gA := omap_gf sA hA
  have gB := omap_gf sB hB
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show Ke + 4 + 1 ≤ m by omega)
  obtain ⟨I, run, look, keysI⟩ := opt_inter_lookup n A B (.map S) sA.static sB.static (fun q x y hx hy => by
    obtain ⟨name, -, rfl⟩ := gA.keys q (by simp [hx])
    obtain ⟨u, run, -⟩ := gf_opt_inter gc ef hKe e0ty IH (gA.fields name x hx) (gB.fields name y hy) (m := n)
      (by omega)
    exact ⟨u, run⟩)
  obtain ⟨kI, fI, semI⟩ := inter_gen2 (Fc := FieldC Fn (TField Ty) (LF Ty) (MField TN)) (R := B) gA.keys
    (fun q x y => Elixir.Module.Types.Descr.«opt_intersection/4» (D n) q x y (.map S))
    (fun name => ⟨(look name).1, (look name).2.1, fun x y w hx hy r => by rw [(look name).2.2 x y w hx hy r]; rfl⟩)
    keysI
    (fun name x y hx hy => gf_opt_inter gc ef hKe e0ty IH (gA.fields name x hx) (gB.fields name y hy) (m := n)
      (by omega))
  refine ⟨.map I, Or.inr ⟨I, rfl, ⟨kI, fI⟩⟩, ?_, fun w => ?_⟩
  · rw [unf_opt_inter _ (uA _ (by omega)) (uB _ (by omega)) ta tb]; exact run
  · rw [eA, eB, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc, semI _ _ (gptW _ _ _ w).2.2, Bool.and_eq_true]

/-- Optimized differences of the group's own types. -/
theorem om_opt_diff {a b : Term} (ha : OM Nd L N a) (hb : OM Nd L N b) {m : Nat} (hm : Ke + 5 ≤ m) :
    ∃ c, ResC2 Fn Ty TN c ∧ Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∧ ¬gdw Ty Nd exp b w := by
  have hK := gc.hK
  have e0ty : ∀ {a}, E0 Nd L N a → Ty a := fun h => omty (e0_om h)
  have tt := fun (w : GW) => gden_term (E := Ty) (exp := exp) (term_notin gc) w.1
  by_cases tb : b = .atom "term"
  · subst tb
    exact ⟨_, Or.inl gc.ops.none, opt_diff_term_r _ _ _,
      fun w => ⟨fun h => absurd h (gdw_none gc w), fun h => absurd (tt w) h.2⟩⟩
  by_cases nb : Term.compare (Term.fuel b (.map [])) b (.map []) = .eq
  · have e := om_ne_none no hb tb nb
    subst e
    exact ⟨a, Or.inl (omty ha), opt_diff_none_r _ tb nb, fun w => ⟨fun h => ⟨h, gdw_none gc w⟩, fun h => h.1⟩⟩
  obtain ⟨A, uA, sA, hA, eA⟩ := om_unfT g no mfx gc omty ha
  obtain ⟨B, uB, sB, hB, eB⟩ := om_unfT g no mfx gc omty hb
  have gA := omap_gf sA hA
  have gB := omap_gf sB hB
  by_cases nB : B = []
  · subst nB
    have nb' : ∀ w, ¬gdw Ty Nd exp b w := fun w h => gdw_none gc w ((eB w).mp h)
    rw [unf_opt_diff_nil _ (uA m (by omega)) (uB m (by omega)) tb nb sA.static]
    by_cases ta : a = .atom "term"
    · subst ta
      refine ⟨_, Or.inl gc.ops.term, by simp, fun w => ⟨fun h => ⟨h, nb' w⟩, fun h => h.1⟩⟩
    · refine ⟨.map A, Or.inr ⟨A, rfl, sA.monoF gc.ftop (OField.mono fun _ h => TLit.mono (fun _ h => e0ty h) h)
        (fun h => h.mono fun _ h => LLit.mono (fun _ h => e0ty h) h) mftop_tn⟩, by simp [ta],
        fun w => ⟨fun h => ⟨(eA w).mpr h, nb' w⟩, fun h => (eA w).mp h.1⟩⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  obtain ⟨O, fold, kO, fO, semO⟩ := diff_gen2 (Fc := FieldC Fn (TField Ty) (LF Ty) (MField TN)) gA.keys
    (fun name x hx => gf_upN gc.ftop e0ty (gA.fields name x hx)) n (optDFn (.map S))
    (fun q x y => Elixir.Module.Types.Descr.«opt_difference/4» (D n) q x y (.map S)) gB.keys
    (fun q x y => by
      rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_difference/3-anonymous-0-/3».pure]
      simp only [Elixir.Module.Types.Descr.«-opt_difference/3-anonymous-0-/4»])
    (fun name x y hx hy => gf_opt_diff gc ef hKe e0ty IH (gA.fields name x hx) (gB.fields name y hy) (m := n)
      (by omega))
  refine ⟨.map O, Or.inr ⟨O, rfl, ⟨kO, fO⟩⟩, ?_, fun w => ?_⟩
  · rw [unf_opt_diff _ (uA _ (by omega)) (uB _ (by omega)) tb nb nB sA.static sB.static]
    simp [Erlang.maps.«fold/3»]
    simpa using fold
  · rw [eA, eB, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc, semO _ _ (gptW _ _ _ w).2.2]
    simp [Bool.and_eq_true]


/-- Optimized intersections of the group's own types, the same at every call depth. -/
theorem om_opt_interU {a b : Term} (ha : OM Nd L N a) (hb : OM Nd L N b) :
    ∃ c, ResC2 Fn Ty TN c ∧
      (∀ m, Ke + 5 ≤ m → Elixir.Module.Types.Descr.«opt_intersection/3» (D m) a b (.map S) = .ok c) ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∧ gdw Ty Nd exp b w := by
  obtain ⟨c, hc, run₀, sem⟩ := om_opt_inter g no mfx gc ef hKe omty IH ha hb (Nat.le_refl _)
  refine ⟨c, hc, fun m hm => ?_, sem⟩
  rw [← run₀]
  have hK := gc.hK
  have e0ty : ∀ {a}, E0 Nd L N a → Ty a := fun h => omty (e0_om h)
  by_cases ta : a = .atom "term"
  · subst ta; rw [opt_inter_term_l, opt_inter_term_l]
  by_cases tb : b = .atom "term"
  · subst tb; rw [opt_inter_term_r, opt_inter_term_r]
  obtain ⟨A, uA, sA, hA, eA⟩ := om_unfT g no mfx gc omty ha
  obtain ⟨B, uB, sB, hB, eB⟩ := om_unfT g no mfx gc omty hb
  have gA := omap_gf sA hA
  have gB := omap_gf sB hB
  let gf : Term → Term → Term → Term := fun q x y =>
    match Elixir.Module.Types.Descr.«opt_intersection/4» (D (Ke + 3)) q x y (.map S) with
    | .ok w => w | .error _ => .nil
  have calls : ∀ k, Ke + 3 ≤ k → ∀ q x y, mapLookup A q = some x → mapLookup B q = some y →
      Elixir.Module.Types.Descr.«opt_intersection/4» (D k) q x y (.map S) = .ok (gf q x y) := by
    intro k hk q x y hx hy
    obtain ⟨name, -, rfl⟩ := gA.keys q (by simp [hx])
    obtain ⟨u, r, -⟩ := gf_opt_interU gc ef hKe e0ty IH (gA.fields name x hx) (gB.fields name y hy)
    rw [r k hk]
    simp [gf, r (Ke + 3) (Nat.le_refl _)]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [unf_opt_inter _ (uA _ (by omega)) (uB _ (by omega)) ta tb,
    unf_opt_inter _ (uA _ (by omega)) (uB _ (by omega)) ta tb]
  exact opt_inter3_congr n (Ke + 4) A B (.map S) sA.static sB.static gf (calls n (by omega))
    (calls (Ke + 4) (by omega))

/-- Optimized differences of the group's own types, the same at every call depth. -/
theorem om_opt_diffU {a b : Term} (ha : OM Nd L N a) (hb : OM Nd L N b) :
    ∃ c, ResC2 Fn Ty TN c ∧
      (∀ m, Ke + 5 ≤ m → Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c) ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∧ ¬gdw Ty Nd exp b w := by
  obtain ⟨c, hc, run₀, sem⟩ := om_opt_diff g no mfx gc ef hKe omty IH ha hb (Nat.le_refl _)
  refine ⟨c, hc, fun m hm => ?_, sem⟩
  rw [← run₀]
  have hK := gc.hK
  have e0ty : ∀ {a}, E0 Nd L N a → Ty a := fun h => omty (e0_om h)
  by_cases tb : b = .atom "term"
  · subst tb; rw [opt_diff_term_r, opt_diff_term_r]
  by_cases nb : Term.compare (Term.fuel b (.map [])) b (.map []) = .eq
  · have e := om_ne_none no hb tb nb
    subst e
    rw [opt_diff_none_r _ tb nb, opt_diff_none_r _ tb nb]
  obtain ⟨A, uA, sA, hA, eA⟩ := om_unfT g no mfx gc omty ha
  obtain ⟨B, uB, sB, hB, eB⟩ := om_unfT g no mfx gc omty hb
  have gA := omap_gf sA hA
  have gB := omap_gf sB hB
  by_cases nB : B = []
  · subst nB
    rw [unf_opt_diff_nil _ (uA m (by omega)) (uB m (by omega)) tb nb sA.static,
      unf_opt_diff_nil _ (uA _ (by omega)) (uB _ (by omega)) tb nb sA.static]
  let gf : Term → Term → Term → Term := fun q x y =>
    match Elixir.Module.Types.Descr.«opt_difference/4» (D (Ke + 3)) q x y (.map S) with
    | .ok w => w | .error _ => .nil
  have calls : ∀ k, Ke + 3 ≤ k → ∀ e ∈ mapEntries B, ∀ v₁, mapLookup A e.1 = some v₁ →
      Lynx.Dispatcher.pure (Dispatcher.ofTable Erlang.program.fun_table (k + 1)) (optDFn (.map S)) #[e.1, v₁, e.2] =
        .ok (gf e.1 v₁ e.2) := by
    intro k hk e me v₁ hv
    rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_difference/3-anonymous-0-/3».pure]
    simp only [Elixir.Module.Types.Descr.«-opt_difference/3-anonymous-0-/4»]
    have hy := mapLookup_of_mem_mapEntries me
    obtain ⟨name, -, he⟩ := gB.keys e.1 (by simp [hy])
    rw [he] at hy hv ⊢
    obtain ⟨w, r, -⟩ := gf_opt_diffU gc ef hKe e0ty IH (gA.fields name v₁ hv) (gB.fields name e.2 hy)
    rw [r k hk]
    simp [gf, r (Ke + 3) (Nat.le_refl _)]
  have key : ∀ k (O : List (Term × Term)), 1 ≤ k → (mapEntries B).foldlM (fun acc entry =>
        (Dispatch.dispatch (Dispatcher.ofTable Erlang.program.fun_table (k + 2))
          (.function false "Elixir.Module.Types.Descr" "-dynamic_difference/3-fun-0-" 3 #[optDFn (.map S)])
          #[entry.1, entry.2, acc] : Except Exception Term)) (.map A) = .ok (.map O) →
      Elixir.Module.Types.Descr.«opt_difference/3» (D (k + 2)) a b (.map S) = .ok (.map O) := by
    intro k O hk fold
    rw [unf_opt_diff _ (uA _ (by omega)) (uB _ (by omega)) tb nb nB sA.static sB.static]
    simp [Erlang.maps.«fold/3»]
    simpa using fold
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  obtain ⟨M₁, f₁, -, e₁⟩ := difference_fold n (optDFn (.map S)) gf (mapEntries B) A (mapEntries_distinct B)
    (calls n (by omega))
  obtain ⟨M₂, f₂, -, e₂⟩ := difference_fold (Ke + 3) (optDFn (.map S)) gf (mapEntries B) A (mapEntries_distinct B)
    (calls (Ke + 3) (Nat.le_refl _))
  show _ = Elixir.Module.Types.Descr.«opt_difference/3» (D (Ke + 3 + 2)) a b (.map S)
  rw [key n M₁ (by omega) f₁, key (Ke + 3) M₂ (by omega) f₂, e₁, e₂]

end


/-! The induction on the keys left to see. -/

theorem OptBase.mono {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K K' : Nat} (ef : OptBase E V den K)
    (le : K ≤ K') : OptBase E V den K' where
  term := ef.term
  den_term := ef.den_term
  static := ef.static
  inhabited := ef.inhabited
  resp := ef.resp
  union := fun ha hb => let ⟨c, hc, run, sem⟩ := ef.union ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩
  inter := fun ha hb => let ⟨c, hc, run, sem⟩ := ef.inter ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩
  diff := fun ha hb => let ⟨c, hc, run, sem⟩ := ef.diff ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩
  empty := fun S ha => let ⟨b, run, ex⟩ := ef.empty S ha; ⟨b, fun m hm => run m (by omega), ex⟩
  sub := fun ha hb => let ⟨s, run, so⟩ := ef.sub ha hb; ⟨s, fun m hm => run m (by omega), so⟩
  disj := fun ha hb => let ⟨s, run, so⟩ := ef.disj ha hb; ⟨s, fun m hm => run m (by omega), so⟩
  esub := fun S ha hb => let ⟨s, run⟩ := ef.esub S ha hb; ⟨s, fun m hm => run m (by omega)⟩
  gsub := fun S ha hb => let ⟨s, run⟩ := ef.gsub S ha hb; ⟨s, fun m hm => run m (by omega)⟩
  none := ef.none
  pos := by have := ef.pos; omega

theorem OptAt.restrict {A B E A' B' E' : Term → Prop} {V : Type} {den : Term → V → Prop} {K K' : Nat}
    {S : List (Term × Term)} (oa : OptAt A B E V den K S) (ha : ∀ {a}, A' a → A a) (hb : ∀ {b}, B' b → B b)
    (he : ∀ {c}, E c → E' c) (le : K ≤ K') : OptAt A' B' E' V den K' S where
  opt_unionU := fun pa pb => let ⟨c, hc, run, sem⟩ := oa.opt_unionU (ha pa) (hb pb)
    ⟨c, he hc, fun m hm => run m (by omega), sem⟩
  opt_interU := fun pa pb => let ⟨c, hc, run, sem⟩ := oa.opt_interU (ha pa) (hb pb)
    ⟨c, he hc, fun m hm => run m (by omega), sem⟩
  opt_diffU := fun pa pb => let ⟨c, hc, run, sem⟩ := oa.opt_diffU (ha pa) (hb pb)
    ⟨c, he hc, fun m hm => run m (by omega), sem⟩

section
variable {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
include g no

omit g no in
theorem om_td {n : Nat} {a : Term} (h : OM Nd L N a) : TD FunTop Nd L N n a := by
  simpa using td_le n (show TD FunTop Nd L N 0 a from om_eld h)

omit g no in
/-- The nested types whose function fields are top are nested types of any function class holding the top. -/
theorem td_monoF {Fn : Term → Prop} (ft : ∀ {x}, FunTop x → Fn x) :
    ∀ {n : Nat} {x : Term}, TD FunTop Nd L N n x → TD Fn Nd L N n x
  | 0, _, ⟨hx, h⟩ => ⟨hx, by
      rcases h with h | h | ⟨M, e, sM⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨M, e, sM.monoF ft id id id⟩)⟩
  | _ + 1, _, Or.inl h => Or.inl (td_monoF ft h)
  | _ + 1, _, Or.inr ⟨M, e, sM⟩ => Or.inr ⟨M, e, sM.monoF ft (OField.mono fun _ h => TLit.mono (fun _ h => td_monoF ft h) h)
      (fun h => h.mono fun _ h => LLit.mono (fun _ h => td_monoF ft h) h)
      (OField.mono fun _ h => MLit.mono (fun _ h => td_monoF ft h) h)⟩

omit g no in
theorem om_tdF {Fn : Term → Prop} (ft : ∀ {x}, FunTop x → Fn x) {n : Nat} {a : Term} (h : OM Nd L N a) :
    TD Fn Nd L N n a := td_monoF ft (om_td h)

variable (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X) (cov : GroupCovers Nd)
include mfx cov

/-- One more key to see, into any pair of semantic classes, the second holding the first and the maps over its fields
whose map literals hold the top and empty types: optimized operations of the group's own types run at seen sets with
one more key left than those where their literal elements' operations run, and nest one depth deeper. -/
theorem opt_levelG {Ty Ty' : Term → Prop} {K K' Ke : Nat} (gc : GClass FunTop Nd Ty exp K)
    (gc' : GClass FunTop Nd Ty' exp K') (tyT : ∀ T, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) → Ty (.map T))
    (omty : ∀ {a}, OM Nd L N a → Ty a) (sub : ∀ {x}, Ty x → Ty' x)
    (mapIn : ∀ {U}, DescrC FunTop (TField Ty) (LF Ty) (MField TN) U → Ty' (.map U)) (hKe : K + 15 ≤ Ke)
    (S : List (Term × Term))
    (IH : ∀ S', left (optUniv L) S' < left (optUniv L) S →
      OptAt (E0 Nd L N) (E0 Nd L N) Ty GW (gdw Ty Nd exp) Ke S') :
    OptAt (OM Nd L N) (OM Nd L N) Ty' GW (gdw Ty' Nd exp) (Ke + 5) S := by
  have ef := (class_optBase gc tyT cov).mono hKe
  have hK3 : K + 3 ≤ Ke := by omega
  have up : ∀ {c}, ResC2 FunTop Ty TN c → Ty' c ∧ ∀ w, gdw Ty' Nd exp c w ↔ gdw Ty Nd exp c w := by
    intro c hc
    rcases hc with hc | ⟨U, rfl, sU⟩
    · exact ⟨sub hc, fun w => (gdw_transfer gc gc' sub hc w).symm⟩
    · exact ⟨mapIn sU, fun w => (gdw_transfer_map gc gc' sub
        (sU.monoF id id id (OField.mono fun _ h => MLit.mono (fun _ h => tn_ty gc h) h)) w).symm⟩
  have tr := fun {a} (ha : OM Nd L N a) w => gdw_transfer gc gc' sub (omty ha) w
  refine ⟨fun {a b} ha hb => ?_, fun {a b} ha hb => ?_, fun {a b} ha hb => ?_⟩
  · obtain ⟨c, hc, run, sem⟩ := om_opt_unionU g no mfx gc ef hK3 omty ha hb S
    refine ⟨c, (up hc).1, run, fun w => ?_⟩
    rw [(up hc).2, sem, tr ha, tr hb]
  · obtain ⟨c, hc, run, sem⟩ := om_opt_interU g no mfx gc ef hK3 omty IH ha hb
    refine ⟨c, (up hc).1, run, fun w => ?_⟩
    rw [(up hc).2, sem, tr ha, tr hb]
  · obtain ⟨c, hc, run, sem⟩ := om_opt_diffU g no mfx gc ef hK3 omty IH ha hb
    refine ⟨c, (up hc).1, run, fun w => ?_⟩
    rw [(up hc).2, sem, tr ha, tr hb]

/-- Optimized operations of the group's own types into a family of semantic classes, each holding the one before and
the maps over its fields whose map literals hold the top and empty types, run at every seen set with at most `n` keys
left to see, and give types of some class of the family holding their unions, intersections and differences. -/
theorem opt_levelsG {T : Nat → Term → Prop} (gcs : ∀ B, ∃ K, GClass FunTop Nd (T B) exp K)
    (tyT : ∀ B T', Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T') → T B (.map T'))
    (omty : ∀ B {a}, OM Nd L N a → T B a) (sub : ∀ B {x}, T B x → T (B + 1) x)
    (mapIn : ∀ B {U}, DescrC FunTop (TField (T B)) (LF (T B)) (MField TN) U → T (B + 1) (.map U)) :
    ∀ n, ∃ B Ke, ∀ S, left (optUniv L) S ≤ n →
      OptAt (OM Nd L N) (OM Nd L N) (T B) GW (gdw (T B) Nd exp) Ke S
  | 0 => by
    obtain ⟨K, gc⟩ := gcs 0
    obtain ⟨K', gc'⟩ := gcs 1
    exact ⟨1, K + 15 + 5, fun S hS => opt_levelG g no mfx cov gc gc' (tyT 0) (omty 0) (sub 0) (mapIn 0)
      (Nat.le_refl _) S fun S' lt => absurd lt (by omega)⟩
  | n + 1 => by
    obtain ⟨B, Ke, ih⟩ := opt_levelsG gcs tyT omty sub mapIn n
    obtain ⟨K, gc⟩ := gcs B
    obtain ⟨K', gc'⟩ := gcs (B + 1)
    exact ⟨B + 1, max Ke (K + 15) + 5, fun S hS => opt_levelG g no mfx cov gc gc' (tyT B) (omty B) (sub B)
      (mapIn B) (Nat.le_max_right _ _) S
      fun S' lt => (ih S' (by omega)).restrict (fun h => e0_om h) (fun h => e0_om h) id (Nat.le_max_left _ _)⟩

/-- Optimized operations of the group's own types into such a family run at every seen set. -/
theorem opt_totalG {T : Nat → Term → Prop} (gcs : ∀ B, ∃ K, GClass FunTop Nd (T B) exp K)
    (tyT : ∀ B T', Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T') → T B (.map T'))
    (omty : ∀ B {a}, OM Nd L N a → T B a) (sub : ∀ B {x}, T B x → T (B + 1) x)
    (mapIn : ∀ B {U}, DescrC FunTop (TField (T B)) (LF (T B)) (MField TN) U → T (B + 1) (.map U)) :
    ∃ B Ke, ∀ S, OptAt (OM Nd L N) (OM Nd L N) (T B) GW (gdw (T B) Nd exp) Ke S := by
  obtain ⟨B, Ke, h⟩ := opt_levelsG g no mfx cov gcs tyT omty sub mapIn (optUniv L).length
  exact ⟨B, Ke, fun S => h S (List.countP_le_length)⟩

/-- Optimized unions, intersections and differences of the group's own types run at every seen set, from some call
depth, and give types of some depth holding the union, intersection or difference of their values. -/
theorem opt_total : ∃ B Ke, ∀ S,
    OptAt (OM Nd L N) (OM Nd L N) (TD FunTop Nd L N B) GW (gdw (TD FunTop Nd L N B) Nd exp) Ke S :=
  opt_totalG g no mfx cov (fun B => let ⟨K, gc, _⟩ := gclass_depth g no B; ⟨K, gc⟩) (td_tyT g no)
    (fun _ {_} h => om_td h) (fun _ {_} h => Or.inl h)
    (fun _ {_} sU => Or.inr ⟨_, rfl, sU.monoF id id id (OField.mono fun _ h => MLit.mono (fun _ h => om_td (tn_om h)) h)⟩)

end


/-! Groups of contractive equations without function constructors. -/

/-- `ExpC` maps whose literal elements are also nested over `E'` are maps of the group's own types over `E'`. -/
theorem omap_of_expC {E E' : Term → Prop} {R : List (Term × Term)} (sR : DescrC FunTop (TField E) (LF E) MFTop R)
    (nR : NestFields E' R) : DescrC FunTop (TField E') (LF E') MFTop R := by
  refine ⟨sR.keys, fun name w hw => ?_⟩
  rcases sR.fields name w hw with ⟨rfl, b⟩ | ⟨rfl, a⟩ | ⟨rfl, f⟩ | ⟨rfl, -⟩ | ⟨rfl, t⟩ | ⟨rfl, m⟩
  · exact Or.inl ⟨rfl, b⟩
  · exact Or.inr (Or.inl ⟨rfl, a⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, f⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, nfield_list_bdd (nR.fields _ _ hw)⟩)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))))
    rcases t with top | bt
    · exact Or.inl top
    rcases nfield_tuple_of (nR.fields _ _ hw) with top | bt'
    · exact Or.inl top
    · exact Or.inr ((Bdd.and bt' bt).mono fun _ ⟨o, l⟩ => ⟨o, l.2⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, m⟩))))

section
variable {k : Int} {S : List (Term × Term)} {A : List Term} (env : EnvOk False S A) {n : Term} (hn : VarOf S n)
include env hn

/-- The nodes of a group of equations without map nor function constructors expand to the group's own types. -/
theorem group_mfx {L : List Term} {N : Nat} (g : GroupOk (groupNodes k S A n) L N 3) :
    ∀ nd ∈ groupNodes k S A n, nodeExp nd = .atom "term" ∨
      ∃ X, nodeExp nd = .map X ∧ OMap (groupNodes k S A n) L N X := by
  intro nd mnd
  have syn : ∀ a ∈ groupArgs A n, Syn (VarOf S) A False Bool.true a := by
    intro a ma
    rcases List.mem_cons.mp ma with rfl | ma
    · exact .var _ hn
    · exact env.2.1 a (List.mem_filter.mp ma).1
  obtain ⟨-, -, -, r, run, -, nr⟩ := g.nodes nd mnd
  rw [nodeExp_spec run]
  obtain ⟨a, ma, rfl⟩ := List.mem_map.mp mnd
  obtain ⟨r', cr, run'⟩ := rexpand_node_expC (k := k) env (syn a ma)
  have e := (run 3 (Nat.le_refl _)).symm.trans (run' 3 (Nat.le_refl _))
  cases e
  rcases cr with rfl | ⟨R, rfl, sR⟩
  · exact Or.inl rfl
  · rcases nr with h | ⟨R', h, nR⟩
    · cases h
    · cases h
      exact Or.inr ⟨R, rfl, omap_of_expC sR nR⟩

theorem env_covers : GroupCovers (groupNodes k S A n) := fun extra =>
  let ⟨L, N, g, h⟩ := group_ok_ext (k := k) env hn extra; ⟨L, N, g, h⟩

/-- Contractive equations without function constructors, whose arguments compare equal only when equal: for any
finitely many given terms, there is a deep invariant covering them under which, from some call depth, at every seen
set, the optimized union, intersection and difference of any two of the group's own types (the top type, its nodes,
and maps whose tuple and list literals hold basic types and nodes, and whose map fields are top) run and give types
of some fixed depth over the group holding the union, intersection or difference of their values. -/
theorem env_opt_total (dis : ArgsDistinct A n) (extra : List Term) :
    ∃ L N, (∀ t ∈ extra, HashD N (· ∈ L) t) ∧ ∃ B Ke, ∀ S',
      OptAt (OM (groupNodes k S A n) L N) (OM (groupNodes k S A n) L N) (TD FunTop (groupNodes k S A n) L N B) GW
        (gdw (TD FunTop (groupNodes k S A n) L N B) (groupNodes k S A n) nodeExp) Ke S' := by
  obtain ⟨L, N, g, hx⟩ := group_ok_ext (k := k) env hn extra
  exact ⟨L, N, hx, opt_total g (nodesOk_of env hn dis g) (group_mfx env hn g) (env_covers env hn)⟩

end


/-! Element fusions of the group's own types with types one depth deeper. -/

theorem denTF_leafO {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat} (ef : OptBase E V den K)
    {k : Int} {tag : String} {l : List Term} (g : tag = "open" ∨ tag = "closed") (hl : ∀ e ∈ l, E e) (v : List V) :
    denTF E den (.tuple #[.integer k, .atom tag, Term.list l]) v = valT E den v (.tuple #[.integer k, .atom tag, Term.list l]) := by
  by_cases top : tag = "open" ∧ l = []
  · obtain ⟨rfl, rfl⟩ := top
    have : valT E den v (.tuple #[.integer k, .atom "open", Term.list []]) = Bool.true := by
      rw [vT_lit ef g hl]
      cases v <;> simp [InT]
    rw [this]; exact denTF_top _ _
  · have nt : isOpenTop (.tuple #[.integer k, .atom tag, Term.list l]) = Bool.false := by
      cases l with
      | nil =>
        have : tag ≠ "open" := fun e => top ⟨e, rfl⟩
        simp only [Term.list]
        unfold isOpenTop
        split
        · rename_i heq; simp at heq; exact absurd heq.2 this
        · rfl
      | cons _ _ => simp [isOpenTop, Term.list]
    simp [denTF, denO, nt]

/-- Element fusions of two maps are the same at every call depth at which their union and the fusions of the elements
of their tuple literals are. -/
theorem fuse_maps_congr {E Ein : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat} (ef : OptBase E V den K)
    (inc : ∀ {a}, Ein a → E a) (fu : FuseAt Ein E V den K) {X Y : List (Term × Term)}
    (tX : ∀ t, mapLookup X (.atom "tuple") = some t → TField Ein t)
    (tY : ∀ t, mapLookup Y (.atom "tuple") = some t → TField E t) {u : Term}
    (urun : ∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_union/2» (D m) (.map X) (.map Y) = .ok u) (n : Int)
    {m m' : Nat} (hm : K ≤ m) (hm' : K ≤ m') :
    Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3» (D m) (.map X) (.map Y) (.integer n) =
      Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3» (D m') (.map X) (.map Y) (.integer n) := by
  have u₁ := urun m hm
  have u₂ := urun m' hm'
  rw [Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3».eq_def,
    Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3».eq_def]
  simp only [getMapKeys_single]
  split
  · rename_i k₀ tag e₁ hA
    have hxA : mapLookup X (.atom "tuple") = some (.tuple ⟨[k₀, tag, e₁]⟩) := by
      cases h : mapLookup X (.atom "tuple") <;> simp_all
    obtain ⟨kA, tA, lA, eA, gA, elA⟩ := tfield_three (tX _ hxA) rfl
    obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj eA
    split
    · rename_i k₁ tag₂ e₂ hB
      have hxB : mapLookup Y (.atom "tuple") = some (.tuple ⟨[k₁, tag₂, e₂]⟩) := by
        cases h : mapLookup Y (.atom "tuple") <;> simp_all
      obtain ⟨kB, tB, lB, eB, gB, elB⟩ := tfield_three (tY _ hxB) rfl
      obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj eB
      obtain ⟨r', rr, -⟩ := fuse_elements_semU ef inc fu (n - 1) lA lB [] elA elB (by simp)
      have r₁ := rr m hm
      have r₂ := rr m' hm'
      simp only [Term.list] at r₁ r₂
      simp [Erlang.erlang.«-/2_integers», r₁, r₂, u₁, u₂]
    · simp [u₁, u₂]
  · simp [u₁, u₂]

section
variable {Fn : Term → Prop} {Nd L : List Term} {N : Nat} {exp : Term → Term} {B K K' Ke : Nat}
  (gc : GClass Fn Nd (TD Fn Nd L N B) exp K) (gc' : GClass Fn Nd (TD Fn Nd L N (B + 1)) exp K')
  (ef : OptBase (TD Fn Nd L N B) GW (gdw (TD Fn Nd L N B) Nd exp) Ke) (hKe : K + 3 ≤ Ke) (hKe' : K' + 3 ≤ Ke)
include gc

/-- Maps of one more depth are maps over the fields of the depth. -/
theorem td_succ_map {Y : List (Term × Term)} (h : TD Fn Nd L N (B + 1) (.map Y)) :
    DescrC Fn (TField (TD Fn Nd L N B)) (LF (TD Fn Nd L N B)) (MField (TD Fn Nd L N B)) Y := by
  rcases h with h | ⟨Y', e, sY⟩
  · rcases gc.cases h with h' | mn | ⟨Y', e, sY⟩
    · cases h'
    · exact absurd mn (map_notin gc Y)
    · cases e; exact sY
  · cases e; exact sY

include gc' ef hKe hKe'

/-- Fusing one of the group's own types with a type one depth deeper gives up, or unites them into a type of that
depth. -/
theorem om_fuse {a b : Term} (n : Int) {m : Nat} (ha : OM Nd L N a) (hb : TD Fn Nd L N (B + 1) b) (hm : Ke ≤ m) :
    ∃ r, Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3» (D m) a b (.integer n) = .ok r ∧
      (r = .atom "nil" ∨ (TD Fn Nd L N (B + 1) r ∧
        ∀ v, gdw (TD Fn Nd L N (B + 1)) Nd exp r v ↔
          gdw (TD Fn Nd L N (B + 1)) Nd exp a v ∨ gdw (TD Fn Nd L N (B + 1)) Nd exp b v)) := by
  have e0ty : ∀ {a}, E0 Nd L N a → TD Fn Nd L N B a := fun h => om_tdF gc.ftop (e0_om h)
  have sub : ∀ {x}, TD Fn Nd L N B x → TD Fn Nd L N (B + 1) x := fun h => Or.inl h
  rcases ha.2 with rfl | mn | ⟨X, rfl, sX⟩
  · exact ⟨_, fuse_term_l _ _ _, Or.inl rfl⟩
  · obtain ⟨k, x, S, rfl⟩ := gc.shape _ mn
    exact ⟨_, fuse_triple_l _ _ _ _ _ _, Or.inl rfl⟩
  rcases gc'.cases hb with rfl | mn | ⟨Y, rfl, -⟩
  · exact ⟨_, fuse_term_r _ _ _, Or.inl rfl⟩
  · obtain ⟨k, x, S, rfl⟩ := gc'.shape _ mn
    exact ⟨_, fuse_triple_r _ _ _ _ _ _, Or.inl rfl⟩
  have sY := td_succ_map gc hb
  have hX : TD Fn Nd L N B (.map X) := om_tdF gc.ftop ha
  obtain ⟨u, hu, urun, usem⟩ := eld_union gc' (sub hX) hb
  have run := urun m (by omega)
  obtain ⟨c₁, r₁⟩ := aob_bool (.map X)
  obtain ⟨c₂, r₂⟩ := aob_bool (.map Y)
  have second : ∃ r, (do
      let _19 ← Lynx.Except.andAlso (Elixir.Module.Types.Descr.«atom_or_bitmap_only?/1» (.map X))
        (Elixir.Module.Types.Descr.«atom_or_bitmap_only?/1» (.map Y)) Bool.true
      Lynx.Except.guard (Except.ok (_19.isMember [Term.atom "false", Term.atom "nil"]))
        (fun _ => pure (Term.atom "nil")) fun _ => Elixir.Module.Types.Descr.«bare_union/2» (D m) (.map X) (.map Y)) =
        .ok r ∧
      (r = .atom "nil" ∨ (TD Fn Nd L N (B + 1) r ∧ ∀ v, gdw (TD Fn Nd L N (B + 1)) Nd exp r v ↔
        gdw (TD Fn Nd L N (B + 1)) Nd exp (.map X) v ∨ gdw (TD Fn Nd L N (B + 1)) Nd exp (.map Y) v)) := by
    rw [r₁, r₂]
    cases c₁ <;> cases c₂ <;>
      simp [Lynx.Except.andAlso, boolAtom, isMember, run, hu, usem]
  rw [Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3».eq_def]
  simp only [getMapKeys_single]
  split
  · rename_i k₀ tag e₁ hA
    have hxA : mapLookup X (.atom "tuple") = some (.tuple ⟨[k₀, tag, e₁]⟩) := by
      cases h : mapLookup X (.atom "tuple") <;> simp_all
    obtain ⟨kA, tA, lA, eA, gA, elA⟩ := tfield_three (fieldC_tuple (sX.fields _ _ hxA)) rfl
    obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj eA
    split
    · rename_i k₁ tag₂ e₂ hB
      have hxB : mapLookup Y (.atom "tuple") = some (.tuple ⟨[k₁, tag₂, e₂]⟩) := by
        cases h : mapLookup Y (.atom "tuple") <;> simp_all
      obtain ⟨kB, tB, lB, eB, gB, elB⟩ := tfield_three (fieldC_tuple (sY.fields _ _ hxB)) rfl
      obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj eB
      obtain ⟨sa, hsa⟩ : ∃ sa : Int, Erlang.erlang.«map_size/1» (.map X) = .ok (.integer sa) :=
        ⟨_, by simp [Erlang.erlang.«map_size/1»]; rfl⟩
      obtain ⟨sb, hsb⟩ : ∃ sb : Int, Erlang.erlang.«map_size/1» (.map Y) = .ok (.integer sb) :=
        ⟨_, by simp [Erlang.erlang.«map_size/1»]; rfl⟩
      have fallback : ∀ (x : Except Exception Term),
          (∀ c₁ c₂ : Bool, Elixir.Module.Types.Descr.«atom_or_bitmap_only?/1» (.map X) = .ok (boolAtom c₁) →
            Elixir.Module.Types.Descr.«atom_or_bitmap_only?/1» (.map Y) = .ok (boolAtom c₂) →
            x = .ok (if c₁ && c₂ then u else .atom "nil")) →
          ∃ r, x = .ok r ∧ (r = .atom "nil" ∨ (TD Fn Nd L N (B + 1) r ∧ ∀ v,
            gdw (TD Fn Nd L N (B + 1)) Nd exp r v ↔
              gdw (TD Fn Nd L N (B + 1)) Nd exp (.map X) v ∨ gdw (TD Fn Nd L N (B + 1)) Nd exp (.map Y) v)) := by
        intro x hx
        refine ⟨_, hx c₁ c₂ r₁ r₂, ?_⟩
        cases c₁ <;> cases c₂ <;> simp [hu, usem]
      by_cases G : tB = tA ∧ sa = 1 ∧ sb = 1 ∧ 0 < n
      · obtain ⟨rfl, rfl, rfl, pos⟩ := G
        have pc : compare n 0 = Ordering.gt := by exact Int.compare_eq_gt.mpr pos
        obtain ⟨r, rr, out⟩ := fuse_elements_sem ef e0ty (e0_fuseAt gc hKe e0ty) (m := m) (by omega) (n - 1)
          lA lB [] elA elB (by simp)
        rcases out with rfl | ⟨l, rfl, hl, ll, sl⟩
        · refine ⟨_, ?_, Or.inl rfl⟩
          simp only [Term.list] at rr
          simp [hsa, hsb, Erlang.erlang.«=:=/2», Lynx.Except.andAlso,
            Erlang.erlang.«and/2», Erlang.erlang.«==/2», Erlang.erlang.«>/2», pc, rr, isMember]
        · obtain ⟨k, hk, key⟩ := leaf_new_key tB gA l
          have nf : Term.compareExact (Term.fuel (Term.list l) (.atom "false")) (Term.list l) (.atom "false") ≠ .eq ∧
              Term.compareExact (Term.fuel (Term.list l) (.atom "nil")) (Term.list l) (.atom "nil") ≠ .eq := by
            cases l <;> simp [Term.list]
          have sF : DescrC Fn (TField (TD Fn Nd L N B)) (LF (TD Fn Nd L N B))
              (MField (TD Fn Nd L N B)) [(.atom "tuple", .tuple #[.integer k, .atom tB, Term.list l])] :=
            descrC_one (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, tfield_lit gA hl key⟩)))))
          have sXB : DescrC Fn (TField (TD Fn Nd L N B)) (LF (TD Fn Nd L N B))
              (MField (TD Fn Nd L N B)) X := sX.monoF gc.ftop
                (OField.mono fun _ h => TLit.mono (fun _ h => e0ty h) h)
                (fun h => h.mono fun _ h => LLit.mono (fun _ h => e0ty h) h) mftop_mfield
          refine ⟨_, ?_, Or.inr ⟨Or.inr ⟨_, rfl, sF⟩, fun w => ?_⟩⟩
          · simp [hsa, hsb, Erlang.erlang.«=:=/2», Lynx.Except.andAlso,
              Erlang.erlang.«and/2», Erlang.erlang.«==/2», Erlang.erlang.«>/2», pc, rr, isMember, hk, nf.1, nf.2]
          · rw [← gdw_transfer_map gc gc' sub sF, ← gdw_transfer_map gc gc' sub sXB,
              ← gdw_transfer_map gc gc' sub sY, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc]
            obtain ⟨⟨name, p⟩, -, ok⟩ := gptW (TD Fn Nd L N B) Nd exp w
            simp only
            by_cases hn : name = "tuple"
            · subst hn
              obtain ⟨v, hv⟩ := ok.2.2.2.1 rfl
              have one : mapLookup [(.atom "tuple", .tuple #[.integer k, .atom tB, Term.list l])] (.atom "tuple") =
                  some (.tuple #[.integer k, .atom tB, Term.list l]) := by simp [mapLookup]
              have hA' : ∀ e ∈ lA, TD Fn Nd L N B e := fun e me => e0ty (elA e me)
              rw [one, hxA, hxB, dn_tupleT hv, dn_tupleT hv, dn_tupleT hv, denTF_leafO ef gA hl,
                denTF_leafO ef gA hA', denTF_leafO ef gA elB,
                vT_fused ef (k₁ := kA) (k₂ := kB) gA gA hA' elB hl (fun w => by simpa using sl (tB == "closed") w),
                Bool.or_eq_true]
            · have none : mapLookup [(.atom "tuple", .tuple #[.integer k, .atom tB, Term.list l])] (.atom name) =
                  Option.none := by simp [mapLookup, hn]
              rw [none, single_other hsa hxA hn, single_other hsb hxB hn]
              simp [dn_none]
      · refine fallback _ fun c₁ c₂ r₁ r₂ => ?_
        have pc : compare n 0 = Ordering.gt ↔ 0 < n := Int.compare_eq_gt
        by_cases e₁ : tB = tA <;> by_cases e₂ : sa = 1 <;> by_cases e₃ : sb = 1 <;> by_cases e₄ : 0 < n <;>
          simp only [e₁, e₂, e₃, e₄, and_self, not_true_eq_false] at G <;>
          cases c₁ <;> cases c₂ <;>
          simp [hsa, hsb, e₁, e₂, e₃, e₄, pc, r₁, r₂, run, Erlang.erlang.«=:=/2»,
            Lynx.Except.andAlso, Erlang.erlang.«and/2», Erlang.erlang.«==/2»,
            Erlang.erlang.«>/2», isMember, boolAtom]
    · exact second
  · exact second


/-- Fusing one of the group's own types with a type one depth deeper gives up, or unites them into a type of that
depth, the same at every call depth. -/
theorem om_fuseAt : FuseAt (OM Nd L N) (TD Fn Nd L N (B + 1)) GW (gdw (TD Fn Nd L N (B + 1)) Nd exp) Ke where
  fuseU := fun {a b} n ha hb _ => by
    obtain ⟨r, run, out⟩ := om_fuse gc gc' ef hKe hKe' n ha hb (Nat.le_refl _)
    refine ⟨r, fun m hm => ?_, out⟩
    rw [← run]
    have e0ty : ∀ {a}, E0 Nd L N a → TD Fn Nd L N B a := fun h => om_tdF gc.ftop (e0_om h)
    have sub : ∀ {x}, TD Fn Nd L N B x → TD Fn Nd L N (B + 1) x := fun h => Or.inl h
    rcases ha.2 with rfl | mn | ⟨X, rfl, sX⟩
    · rw [fuse_term_l, fuse_term_l]
    · obtain ⟨k, x, S, rfl⟩ := gc.shape _ mn
      rw [fuse_triple_l, fuse_triple_l]
    rcases gc'.cases hb with rfl | mn | ⟨Y, rfl, -⟩
    · rw [fuse_term_r, fuse_term_r]
    · obtain ⟨k, x, S, rfl⟩ := gc'.shape _ mn
      rw [fuse_triple_r, fuse_triple_r]
    have sY := td_succ_map gc hb
    have hX : TD Fn Nd L N B (.map X) := om_tdF gc.ftop ha
    obtain ⟨u, -, urun, -⟩ := eld_union gc' (sub hX) hb
    have u₁ := urun m (by omega)
    have u₂ := urun Ke (by omega)
    rw [Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3».eq_def,
      Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3».eq_def]
    simp only [getMapKeys_single]
    split
    · rename_i k₀ tag e₁ hA
      have hxA : mapLookup X (.atom "tuple") = some (.tuple ⟨[k₀, tag, e₁]⟩) := by
        cases h : mapLookup X (.atom "tuple") <;> simp_all
      obtain ⟨kA, tA, lA, eA, gA, elA⟩ := tfield_three (fieldC_tuple (sX.fields _ _ hxA)) rfl
      obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj eA
      split
      · rename_i k₁ tag₂ e₂ hB
        have hxB : mapLookup Y (.atom "tuple") = some (.tuple ⟨[k₁, tag₂, e₂]⟩) := by
          cases h : mapLookup Y (.atom "tuple") <;> simp_all
        obtain ⟨kB, tB, lB, eB, gB, elB⟩ := tfield_three (fieldC_tuple (sY.fields _ _ hxB)) rfl
        obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj eB
        obtain ⟨r', rr, -⟩ := fuse_elements_semU ef e0ty (e0_fuseAt gc hKe e0ty) (n - 1) lA lB [] elA elB (by simp)
        have r₁ := rr m (by omega)
        have r₂ := rr Ke (Nat.le_refl _)
        simp only [Term.list] at r₁ r₂
        simp [Erlang.erlang.«-/2_integers», r₁, r₂, u₁, u₂]
      · simp [u₁, u₂]
    · simp [u₁, u₂]
end

/-- The group's own types without map literals are depth-0 types under the deep invariant. -/
theorem om_tdh {Nd L : List Term} {N : Nat} {x : Term} (h : OM Nd L N x) : TDH Nd L N 0 x := ⟨om_eld h, h.1⟩

end Elixir.STTDescrProofsTest.Nest
