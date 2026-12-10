module

public import Erlang.program
public import RecOptDiff

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Bounds on the literals of BDDs. -/

/-- The literals of a BDD are among at most `n` terms. -/
def LitsLe (n : Nat) (b : Term) : Prop := ∃ U : List Term, U.length ≤ n ∧ Bdd (· ∈ U) b

theorem LitsLe.mono {n n' : Nat} {b : Term} (le : n ≤ n') (h : LitsLe n b) : LitsLe n' b :=
  let ⟨U, l, w⟩ := h
  ⟨U, by omega, w⟩

theorem litsLe_top : LitsLe 0 (.atom "bdd_top") := ⟨[], Nat.le_refl _, Bdd.top⟩
theorem litsLe_bot : LitsLe 0 (.atom "bdd_bot") := ⟨[], Nat.le_refl _, Bdd.bot⟩

theorem litsLe_leaf (k : Int) (x y : Term) : LitsLe 1 (.tuple #[.integer k, x, y]) :=
  ⟨[_], Nat.le_refl _, Bdd.leaf_iff.mpr (List.mem_singleton_self _)⟩

theorem litsLe_leafOrBot {ok : Term → Prop} {t : Term} (h : LeafOrBot ok t) : LitsLe 1 t := by
  rcases h with rfl | ⟨k, x, y, rfl, -⟩
  · exact litsLe_bot.mono (Nat.zero_le _)
  · exact litsLe_leaf k x y

theorem litsLe_leaf_pos {n : Nat} {k : Int} {x y : Term} (h : LitsLe n (.tuple #[.integer k, x, y])) : 1 ≤ n := by
  obtain ⟨U, l, w⟩ := h
  have := Bdd.leaf_iff.mp w
  cases U with
  | nil => simp at this
  | cons _ _ => simp at l; omega

/-- The children of a node have fewer literals: none of them is the node's literal. -/
theorem litsLe_node {n : Nat} {h : Int} {a c u d : Term} (hb : LitsLe n (.tuple #[.integer h, a, c, u, d])) :
    1 ≤ n ∧ LitsLe (n - 1) c ∧ LitsLe (n - 1) u ∧ LitsLe (n - 1) d := by
  obtain ⟨U, l, w⟩ := hb
  obtain ⟨-, aU, wc, wu, wd⟩ := Bdd.node_iff.mp w
  have lt : (U.filter fun t => decide (compare (fuel a t) a t = .lt)).length < U.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨a, aU, by simp⟩
  have sub : ∀ t, Above (· ∈ U) a t → t ∈ U.filter fun t => decide (compare (fuel a t) a t = .lt) :=
    fun t ht => List.mem_filter.mpr ⟨ht.1, by simp [ht.2]⟩
  exact ⟨by omega, ⟨_, by omega, wc.mono sub⟩, ⟨_, by omega, wu.mono sub⟩, ⟨_, by omega, wd.mono sub⟩⟩

/-- A node with the literal and the branches of a node. -/
theorem litsLe_node_bot {n : Nat} {h h' : Int} {a c u d : Term} (hb : LitsLe n (.tuple #[.integer h, a, c, u, d])) :
    LitsLe n (.tuple #[.integer h', a, c, .atom "bdd_bot", d]) := by
  obtain ⟨U, l, w⟩ := hb
  obtain ⟨la, aU, wc, -, wd⟩ := Bdd.node_iff.mp w
  exact ⟨U, l, Bdd.node_iff.mpr ⟨la, aU, wc, Bdd.bot, wd⟩⟩

/-- The results of operations whose results are BDDs of the literals of their operand. -/
theorem litsLe_keep {a r : Term} {n : Nat} (keep : ∀ ok, Bdd ok a → Bdd ok r) (ha : LitsLe n a) : LitsLe n r :=
  let ⟨U, l, w⟩ := ha
  ⟨U, l, keep _ w⟩

/-- The results of operations whose results are BDDs of the literals of their operands. -/
theorem litsLe_op {a b r : Term} {na nb : Nat} (keep : ∀ ok, Bdd ok a → Bdd ok b → Bdd ok r) (ha : LitsLe na a)
    (hb : LitsLe nb b) : LitsLe (na + nb) r := by
  obtain ⟨Ua, la, wa⟩ := ha
  obtain ⟨Ub, lb, wb⟩ := hb
  exact ⟨Ua ++ Ub, by simp; omega,
    keep _ (wa.mono fun _ h => List.mem_append_left _ h) (wb.mono fun _ h => List.mem_append_right _ h)⟩

/-! Optimized differences of map types whose literals climb levels: the comparison of two map literals whose fields
hold elements of a class `Fin` answers with differences and intersections whose fields hold elements of a class `Fd`,
and with unions whose fields hold elements of a class `Fu`; with all three the levels of a family of classes,
`bdd_difference/3` on map BDDs climbs a number of levels bounded by the numbers of literals of its BDDs
(`diff3C_ok`). -/

/-- What a leaf comparison answers, with result leaves of differences and intersections in `okd` and of unions in
`oku`. -/
def CmpOkG (Val : (Term → Bool) → Prop) (okd oku : Term → Prop) (a₁ a₂ type res : Term) : Prop :=
  (res = .atom "disjoint" ∧ ∀ ρ, Val ρ → (ρ a₁ && ρ a₂) = Bool.false) ∨
  (res = .atom "subtype" ∧ ∀ ρ, Val ρ → ρ a₁ = Bool.true → ρ a₂ = Bool.true) ∨
  (∃ ad at', res = .tuple #[.atom "one_key_difference", ad, at'] ∧ LeafOrBot okd ad ∧
    (type ≠ .atom "union" → LeafOrBot okd at') ∧ (type = .atom "union" → LeafOrBot oku at') ∧
    (∀ ρ, Val ρ → eval ρ ad = (ρ a₁ && !ρ a₂)) ∧
    (type = .atom "intersection" → ∀ ρ, Val ρ → eval ρ at' = (ρ a₁ && ρ a₂)) ∧
    (type = .atom "union" → ∀ ρ, Val ρ → eval ρ at' = (ρ a₁ || ρ a₂)) ∧
    (type = .atom "none" → at' = .atom "bdd_bot")) ∨
  res = .atom "none"

theorem leafOrBot_mono {ok ok' : Term → Prop} (h : ∀ {t}, ok t → ok' t) {t : Term} (ht : LeafOrBot ok t) :
    LeafOrBot ok' t := by
  rcases ht with rfl | ⟨k, x, y, rfl, okt⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨k, x, y, rfl, h okt⟩

section
variable {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

/-- Storing a field into the fields of a literal makes a leaf of the literal's maps with that field, a literal of any
class holding the tag, the fields and the stored field. -/
theorem store_leafL (ef : OptBase E V den K) {F : Term → Prop} (inc : ∀ {a}, F a → E a) {tag : Term} (g : TagV F tag)
    {l : List (Term × Term)} (sl : FieldsV F l) (a : String) {d : Term} (hd : FieldValue F d) :
    ∃ (k : Int) (l' : List (Term × Term)), Erlang.orddict.«store/3» (.atom a) d (fieldsTerm l) = .ok (fieldsTerm l') ∧
      Elixir.Module.Types.Descr.«bdd_leaf_new/2» tag (fieldsTerm l') =
        .ok (.tuple #[.integer k, tag, fieldsTerm l']) ∧
      MLit F (.tuple #[.integer k, tag, fieldsTerm l']) ∧
      ∀ w, valM E den w (.tuple #[.integer k, tag, fieldsTerm l']) = Bool.true ↔
        MSemExcept den tag l a w ∧ FieldSem den d (w (.atom a)) := by
  obtain ⟨l', runS, sl', -, look⟩ := store_val a hd sl
  obtain ⟨k, leaf, key⟩ := leaf_new_keyM g (l'.map fun e => .tuple #[e.1, e.2])
  have ne : ¬(tag = .atom "open" ∧ l' = []) := by
    rintro ⟨-, rfl⟩
    have := look a
    simp [mapLookup] at this
  refine ⟨k, l', runS, leaf, ⟨⟨k, tag, l', rfl, g, sl'⟩, fun ⟨_, e⟩ => leaf_not_top ne e, key⟩, fun w => ?_⟩
  rw [valM_leaf ef (FieldsV.mono (fun _ h => inc h) sl') (TagV.mono (fun _ h => inc h) g), msem_store look]

variable {Fin Fd Fu : Term → Prop} (ef : OptBase E V den K) (inD : ∀ {a}, Fin a → Fd a) (inU : ∀ {a}, Fin a → Fu a)
  (dE : ∀ {a}, Fd a → E a) (uE : ∀ {a}, Fu a → E a)
include ef inD inU dE uE

/-- The one-key difference of a literal and another that agrees with it but at one key, with the fields of the
answers in the classes of the field operations' results. -/
theorem one_key_valGU {k₁ : Int} {tag : Term} (g : TagV Fin tag)
    {l : List (Term × Term)} (sl : FieldsV Fin l) (a₂ : Term) {a : String}
    {t₁ t₂ : Term} {o₁ o₂ : Bool} (ht₁ : Fin t₁) (ht₂ : Fin t₂)
    (split : ∀ w, MSem den tag l w ↔ MSemExcept den tag l a w ∧ FieldSem den (.tuple #[t₁, boolAtom o₁]) (w (.atom a)))
    (type : Term) (S : List (Term × Term)) (od : OptDAt Fin Fin Fd V den K S) (oi : OptIAt Fin Fin Fd V den K S)
    (ou : OptUAt Fin Fin Fu V den K S)
    (htype : type = .atom "none" ∨ type = .atom "intersection" ∨ type = .atom "union")
    (rel : ∀ w, MSem den tag l w → (valM E den w a₂ = Bool.true ↔ FieldSem den (.tuple #[t₂, boolAtom o₂]) (w (.atom a))))
    (full : type = .atom "union" → ∀ w, valM E den w a₂ = Bool.true ↔
      MSemExcept den tag l a w ∧ FieldSem den (.tuple #[t₂, boolAtom o₂]) (w (.atom a))) :
    ∃ res, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«opt_map_leaf_one_key_difference/7» (D m) tag (fieldsTerm l) (.atom a)
        (.tuple #[t₁, boolAtom o₁]) (.tuple #[t₂, boolAtom o₂]) type (.map S) = .ok res) ∧
      CmpOkG (ValM E den) (MLit Fd) (MLit Fu) (.tuple #[.integer k₁, tag, fieldsTerm l]) a₂ type res := by
  have iE : ∀ {a}, Fin a → E a := fun h => dE (inD h)
  have v₁ : ∀ w, valM E den w (.tuple #[.integer k₁, tag, fieldsTerm l]) = Bool.true ↔ MSem den tag l w :=
    valM_leaf ef (FieldsV.mono (fun _ h => iE h) sl) (TagV.mono (fun _ h => iE h) g)
  obtain ⟨c, hc, runc, semc⟩ : ∃ c, Fd c ∧ (∀ m, K ≤ m → Elixir.Module.Types.Descr.«field_opt_difference/3» (D m)
      (.tuple #[t₁, boolAtom o₁]) (.tuple #[t₂, boolAtom o₂]) (.map S) = .ok (.tuple #[c, boolAtom (o₁ && !o₂)])) ∧
      ∀ x, FieldSem den (.tuple #[c, boolAtom (o₁ && !o₂)]) x ↔
        FieldSem den (.tuple #[t₁, boolAtom o₁]) x ∧ ¬FieldSem den (.tuple #[t₂, boolAtom o₂]) x := by
    obtain ⟨c, hc, run, sem⟩ := od.opt_diffU ht₁ ht₂
    refine ⟨c, hc, fun m hm => ?_, fieldSem_diff sem⟩
    simp only [Elixir.Module.Types.Descr.«field_opt_difference/3», run m hm]
    cases o₁ <;> cases o₂ <;> simp [boolAtom, Lynx.Except.andAlso, Erlang.erlang.«not/1»]
  obtain ⟨e, rune, seme⟩ := field_empty1_valU ef (dE hc) (o₁ && !o₂)
  cases e
  rotate_left
  · refine ⟨.atom "subtype", fun m hm => ?_, Or.inr (Or.inl ⟨rfl, fun ρ ⟨w, ew⟩ h => ?_⟩)⟩
    · rw [Elixir.Module.Types.Descr.«opt_map_leaf_one_key_difference/7».eq_def]
      simp only [runc m hm, rune m hm, Lynx.Except.ok_bind]
      simp [boolAtom, isMember]
    · subst ew
      have hm₁ := (v₁ w).mp h
      have f₁ := ((split w).mp hm₁).2
      refine (rel w hm₁).mpr (Classical.byContradiction fun nf => ?_)
      exact (seme.mp rfl) (w (.atom a)) ((semc (w (.atom a))).mpr ⟨f₁, nf⟩)
  obtain ⟨kd, ld, runS, leafd, okd, semd⟩ := store_leafL ef dE (TagV.mono (fun _ h => inD h) g)
    (FieldsV.mono (fun _ h => inD h) sl) a (d := .tuple #[c, boolAtom (o₁ && !o₂)]) ⟨c, _, rfl, hc⟩
  have sad : ∀ ρ, ValM E den ρ → eval ρ (.tuple #[.integer kd, tag, fieldsTerm ld]) =
      (ρ (.tuple #[.integer k₁, tag, fieldsTerm l]) && !ρ a₂) := by
    rintro ρ ⟨w, rfl⟩
    rw [eval_leaf]
    apply Bool.eq_iff_iff.mpr
    rw [semd, Bool.and_eq_true, v₁, Bool.not_eq_true', ← Bool.not_eq_true, split, semc]
    constructor
    · rintro ⟨h, f₁, nf₂⟩
      exact ⟨⟨h, f₁⟩, fun r => nf₂ ((rel w ((split w).mpr ⟨h, f₁⟩)).mp r)⟩
    · rintro ⟨⟨h, f₁⟩, nr⟩
      exact ⟨h, f₁, fun f₂ => nr ((rel w ((split w).mpr ⟨h, f₁⟩)).mpr f₂)⟩
  have ad : LeafOrBot (MLit Fd) (.tuple #[.integer kd, tag, fieldsTerm ld]) := Or.inr ⟨kd, _, _, rfl, okd⟩
  rcases htype with rfl | rfl | rfl
  · refine ⟨_, fun m hm => ?_, Or.inr (Or.inr (Or.inl ⟨_, .atom "bdd_bot", rfl, ad, fun _ => Or.inl rfl, fun h => by simp at h,
      sad, fun h => by simp at h, fun h => by simp at h, fun _ => rfl⟩))⟩
    rw [Elixir.Module.Types.Descr.«opt_map_leaf_one_key_difference/7».eq_def]
    simp only [runc m hm, rune m hm, runS, leafd, Lynx.Except.ok_bind]
    simp [boolAtom, isMember]
  · obtain ⟨ci, hci, runi, semi⟩ : ∃ c, Fd c ∧ (∀ m, K ≤ m → Elixir.Module.Types.Descr.«field_opt_intersection/3» (D m)
        (.tuple #[t₁, boolAtom o₁]) (.tuple #[t₂, boolAtom o₂]) (.map S) = .ok (.tuple #[c, boolAtom (o₁ && o₂)])) ∧
        ∀ x, FieldSem den (.tuple #[c, boolAtom (o₁ && o₂)]) x ↔
          FieldSem den (.tuple #[t₁, boolAtom o₁]) x ∧ FieldSem den (.tuple #[t₂, boolAtom o₂]) x := by
      obtain ⟨c, hc, run, sem⟩ := oi.opt_interU ht₁ ht₂
      refine ⟨c, hc, fun m hm => ?_, fieldSem_meet sem⟩
      simp only [Elixir.Module.Types.Descr.«field_opt_intersection/3», run m hm]
      cases o₁ <;> cases o₂ <;> simp [boolAtom, Lynx.Except.andAlso]
    obtain ⟨ei, runei, semei⟩ := field_empty1_valU ef (dE hci) (o₁ && o₂)
    cases ei
    · obtain ⟨ki, li, runSi, leafi, oki, semli⟩ := store_leafL ef dE (TagV.mono (fun _ h => inD h) g)
        (FieldsV.mono (fun _ h => inD h) sl) a (d := .tuple #[ci, boolAtom (o₁ && o₂)]) ⟨ci, _, rfl, hci⟩
      refine ⟨_, fun m hm => ?_, Or.inr (Or.inr (Or.inl ⟨_, _, rfl, ad, fun _ => Or.inr ⟨ki, _, _, rfl, oki⟩,
        fun h => by simp at h, sad, fun _ ρ hρ => ?_, fun h => by simp at h, fun h => by simp at h⟩))⟩
      · rw [Elixir.Module.Types.Descr.«opt_map_leaf_one_key_difference/7».eq_def]
        simp only [runc m hm, rune m hm, runS, leafd, runi m hm, runei m hm, runSi, leafi, Lynx.Except.ok_bind]
        simp [boolAtom, isMember]
      · obtain ⟨w, rfl⟩ := hρ
        rw [eval_leaf]
        apply Bool.eq_iff_iff.mpr
        rw [semli, Bool.and_eq_true, v₁, split, semi]
        constructor
        · rintro ⟨h, f₁, f₂⟩
          exact ⟨⟨h, f₁⟩, (rel w ((split w).mpr ⟨h, f₁⟩)).mpr f₂⟩
        · rintro ⟨⟨h, f₁⟩, r⟩
          exact ⟨h, f₁, (rel w ((split w).mpr ⟨h, f₁⟩)).mp r⟩
    · refine ⟨_, fun m hm => ?_, Or.inr (Or.inr (Or.inl ⟨_, .atom "bdd_bot", rfl, ad, fun _ => Or.inl rfl,
        fun h => by simp at h, sad, fun _ ρ hρ => ?_, fun h => by simp at h, fun h => by simp at h⟩))⟩
      · rw [Elixir.Module.Types.Descr.«opt_map_leaf_one_key_difference/7».eq_def]
        simp only [runc m hm, rune m hm, runS, leafd, runi m hm, runei m hm, Lynx.Except.ok_bind]
        simp [boolAtom, isMember]
      · obtain ⟨w, rfl⟩ := hρ
        symm
        apply Bool.eq_false_iff.mpr
        intro h
        rw [Bool.and_eq_true, v₁] at h
        obtain ⟨h₁, h₂⟩ := h
        have f₁ := ((split w).mp h₁).2
        exact (semei.mp rfl) (w (.atom a)) ((semi (w (.atom a))).mpr ⟨f₁, (rel w h₁).mp h₂⟩)
  · obtain ⟨cu, hcu, runu, semu⟩ := field_opt_union_valUni (o₁ := o₁) (o₂ := o₂) rfl rfl ht₁ ht₂ S
      ou
    obtain ⟨ku, lu, runSu, leafu, oku, semlu⟩ := store_leafL ef uE (TagV.mono (fun _ h => inU h) g)
      (FieldsV.mono (fun _ h => inU h) sl) a (d := .tuple #[cu, boolAtom (o₁ || o₂)]) ⟨cu, _, rfl, hcu⟩
    refine ⟨_, fun m hm => ?_, Or.inr (Or.inr (Or.inl ⟨_, _, rfl, ad, fun h => absurd rfl h, fun _ => Or.inr ⟨ku, _, _, rfl, oku⟩,
      sad, fun h => by simp at h, fun _ ρ hρ => ?_, fun h => by simp at h⟩))⟩
    · rw [Elixir.Module.Types.Descr.«opt_map_leaf_one_key_difference/7».eq_def]
      simp only [runc m hm, rune m hm, runS, leafd, runu m hm, runSu, leafu, Lynx.Except.ok_bind]
      simp [boolAtom, isMember]
    · obtain ⟨w, rfl⟩ := hρ
      rw [eval_leaf]
      apply Bool.eq_iff_iff.mpr
      rw [semlu, Bool.or_eq_true, v₁, split, full rfl w, semu]
      constructor
      · rintro ⟨h, f₁ | f₂⟩
        · exact Or.inl ⟨h, f₁⟩
        · exact Or.inr ⟨h, f₂⟩
      · rintro (⟨h, f₁⟩ | ⟨h, f₂⟩)
        · exact ⟨h, Or.inl f₁⟩
        · exact ⟨h, Or.inr f₂⟩

/-- The one-key difference of a literal and another that agrees with it but at one key, with the fields of the
answers in the classes of the field operations' results. -/
theorem one_key_valG {m : Nat} (hm : K ≤ m) {k₁ : Int} {tag : Term} (g : TagV Fin tag)
    {l : List (Term × Term)} (sl : FieldsV Fin l) (a₂ : Term) {a : String}
    {t₁ t₂ : Term} {o₁ o₂ : Bool} (ht₁ : Fin t₁) (ht₂ : Fin t₂)
    (split : ∀ w, MSem den tag l w ↔ MSemExcept den tag l a w ∧ FieldSem den (.tuple #[t₁, boolAtom o₁]) (w (.atom a)))
    (type : Term) (S : List (Term × Term)) (od : OptDAt Fin Fin Fd V den K S) (oi : OptIAt Fin Fin Fd V den K S)
    (ou : OptUAt Fin Fin Fu V den K S)
    (htype : type = .atom "none" ∨ type = .atom "intersection" ∨ type = .atom "union")
    (rel : ∀ w, MSem den tag l w → (valM E den w a₂ = Bool.true ↔ FieldSem den (.tuple #[t₂, boolAtom o₂]) (w (.atom a))))
    (full : type = .atom "union" → ∀ w, valM E den w a₂ = Bool.true ↔
      MSemExcept den tag l a w ∧ FieldSem den (.tuple #[t₂, boolAtom o₂]) (w (.atom a))) :
    ∃ res, Elixir.Module.Types.Descr.«opt_map_leaf_one_key_difference/7» (D m) tag (fieldsTerm l) (.atom a)
        (.tuple #[t₁, boolAtom o₁]) (.tuple #[t₂, boolAtom o₂]) type (.map S) = .ok res ∧
      CmpOkG (ValM E den) (MLit Fd) (MLit Fu) (.tuple #[.integer k₁, tag, fieldsTerm l]) a₂ type res :=
  let ⟨res, run, cmp⟩ := one_key_valGU ef inD inU dE uE g sl a₂ ht₁ ht₂ split type S od oi ou htype rel full
  ⟨res, run m hm, cmp⟩

/-- `opt_map_leaf_difference/4` compares map literals soundly, with the fields of the answers in the classes of the
field operations' results. -/
theorem map_leaf_cmpGU (fT : Fin (.atom "term")) (fN : Fin (.map [])) (a₁ a₂ type : Term)
    (S : List (Term × Term)) (od : OptDAt Fin Fin Fd V den K S) (oi : OptIAt Fin Fin Fd V den K S)
    (ou : OptUAt Fin Fin Fu V den K S) (ht : TypeOk type) (h₁ : MLit Fin a₁) (h₂ : MLit Fin a₂) :
    ∃ res, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«opt_map_leaf_difference/4» (D m) a₁ a₂ type (.map S) = .ok res) ∧
      CmpOkG (ValM E den) (MLit Fd) (MLit Fu) a₁ a₂ type res := by
  have iE : ∀ e, Fin e → E e := fun _ h => dE (inD h)
  obtain ⟨⟨k₁, t₁, l₁, rfl, g₁, s₁⟩, n₁, key₁⟩ := h₁
  obtain ⟨⟨k₂, t₂, l₂, rfl, g₂, s₂⟩, n₂, key₂⟩ := h₂
  have nt₁ : ¬(t₁ = .atom "open" ∧ l₁ = []) := fun ⟨a, b⟩ => n₁ ⟨_, by rw [a, b]; rfl⟩
  have v₁ := valM_leaf ef (k := k₁) (FieldsV.mono iE s₁) (TagV.mono iE g₁)
  have v₂ := valM_leaf ef (k := k₂) (FieldsV.mono iE s₂) (TagV.mono iE g₂)
  by_cases c1 : (t₂ = .atom "open" ∧ ∃ b f, l₂ = [(.atom b, f)]) ∧ type ≠ .atom "union"
  · obtain ⟨⟨rfl, b, f₂, rfl⟩, nu⟩ := c1
    obtain ⟨u₂, o₂, rfl, hu₂⟩ := (s₂.1 (.atom b, f₂) (by simp)).2
    have rel₂ : ∀ w, valM E den w (.tuple #[.integer k₂, .atom "open", fieldsTerm [(.atom b, .tuple #[u₂, boolAtom o₂])]]) =
        Bool.true ↔ FieldSem den (.tuple #[u₂, boolAtom o₂]) (w (.atom b)) := fun w => by rw [v₂, msem_one]
    have e2 : fieldsTerm [(Term.atom b, Term.tuple #[u₂, boolAtom o₂])] =
        .cons (.tuple #[.atom b, .tuple #[u₂, boolAtom o₂]]) .nil := rfl
    have tyc : type = .atom "none" ∨ type = .atom "intersection" := by
      rcases ht with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h nu
    have fnd := find_val b s₁
    cases hl : mapLookup l₁ (.atom b) with
    | none =>
      rw [hl] at fnd
      rcases g₁ with rfl | rfl | ⟨dl, rfl, dv⟩
      · have nn : fieldsTerm l₁ ≠ .nil := fun e => nt₁ ⟨rfl, fieldsTerm_eq_nil.mp e⟩
        refine ⟨.atom "none", fun m hm => ?_, Or.inr (Or.inr (Or.inr rfl))⟩
        rw [Elixir.Module.Types.Descr.«opt_map_leaf_difference/4».eq_def]
        simp only [e2]
        rcases tyc with rfl | rfl <;>
          simp [Erlang.erlang.«/=/2», fnd, Erlang.erlang.«==/2», Lynx.Except.andAlso,
            Erlang.erlang.«not/1», nn, Elixir.Module.Types.Descr.«map_key_tag_to_field/1»]
      · have absent : ∀ w, MSem den (.atom "closed") l₁ w → w (.atom b) = Option.none := fun w h => by
          rcases (fsem_none hl (w (.atom b))).mp (h b) with c | e
          · exact absurd c (by decide)
          · exact e
        cases o₂
        · refine ⟨.atom "disjoint", fun m hm => ?_, Or.inl ⟨rfl, fun ρ ⟨w, e⟩ => ?_⟩⟩
          · rw [Elixir.Module.Types.Descr.«opt_map_leaf_difference/4».eq_def]
            simp only [e2]
            rcases tyc with rfl | rfl <;>
              simp [Erlang.erlang.«/=/2», fnd, Erlang.erlang.«==/2», Lynx.Except.andAlso,
                Erlang.erlang.«not/1», Elixir.Module.Types.Descr.«map_key_tag_to_field/1», boolAtom, isMember]
          · subst e
            apply Bool.eq_false_iff.mpr
            intro h
            rw [Bool.and_eq_true, v₁, rel₂] at h
            rw [absent w h.1, fieldSem_mk] at h
            simp at h
        · refine ⟨.atom "subtype", fun m hm => ?_, Or.inr (Or.inl ⟨rfl, fun ρ ⟨w, e⟩ h => ?_⟩)⟩
          · rw [Elixir.Module.Types.Descr.«opt_map_leaf_difference/4».eq_def]
            simp only [e2]
            rcases tyc with rfl | rfl <;>
              simp [Erlang.erlang.«/=/2», fnd, Erlang.erlang.«==/2», Lynx.Except.andAlso,
                Erlang.erlang.«not/1», Elixir.Module.Types.Descr.«map_key_tag_to_field/1», boolAtom, isMember]
          · subst e
            rw [v₁] at h
            rw [rel₂, absent w h, fieldSem_mk]
            simp
      · -- the default field of the domains at the key meets the field of the negated literal
        have gd : TagV Fin (fieldsTerm dl) := Or.inr (Or.inr ⟨dl, rfl, dv⟩)
        have hu₁ := tagType_valueP fT fN gd "atom"
        have split := msem_split_absent ef (TagV.mono iE gd) hl
        obtain ⟨bd, rund, soundd⟩ := field_disj_boolU ef (f₁ := tagField (fieldsTerm dl))
          ⟨_, Bool.true, rfl, iE _ hu₁⟩ ⟨u₂, o₂, rfl, iE _ hu₂⟩
        have ne : ∀ s, Erlang.erlang.«==/2» (fieldsTerm dl) (.atom s) = .ok (.atom "false") := fun s => by
          simp [Erlang.erlang.«==/2», fieldsTerm_ne_atom, Term.false]
        cases bd
        · obtain ⟨res, run, cmp⟩ := one_key_valGU ef inD inU dE uE gd s₁ (k₁ := k₁) (o₁ := Bool.true)
            (.tuple #[.integer k₂, .atom "open", fieldsTerm [(.atom b, .tuple #[u₂, boolAtom o₂])]]) hu₁ hu₂ split
            type S od oi ou (by rcases tyc with h | h <;> simp [h]) (fun w _ => rel₂ w) (fun h => absurd h nu)
          refine ⟨res, fun m hm => ?_, cmp⟩
          specialize run m hm
          rw [Elixir.Module.Types.Descr.«opt_map_leaf_difference/4».eq_def]
          simp only [e2]
          simp [tagField, boolAtom] at run rund
          rcases tyc with rfl | rfl <;>
            simp [Erlang.erlang.«/=/2», fnd, ne, Lynx.Except.andAlso, key_tag_field gd, tagField,
              rund m hm, boolAtom, run]
        · refine ⟨.atom "disjoint", fun m hm => ?_, Or.inl ⟨rfl, fun ρ ⟨w, e⟩ => ?_⟩⟩
          · rw [Elixir.Module.Types.Descr.«opt_map_leaf_difference/4».eq_def]
            simp only [e2]
            simp [tagField, boolAtom] at rund
            rcases tyc with rfl | rfl <;>
              simp [Erlang.erlang.«/=/2», fnd, ne, Lynx.Except.andAlso, key_tag_field gd, tagField,
                rund m hm, boolAtom]
          · subst e
            apply Bool.eq_false_iff.mpr
            intro h
            rw [Bool.and_eq_true, v₁, rel₂, split] at h
            exact soundd rfl _ h.1.2 h.2
    | some f₁ =>
      rw [hl] at fnd
      obtain ⟨u₁, o₁, ef₁, hu₁⟩ := lookup_fieldValue s₁ hl
      subst ef₁
      obtain ⟨bd, rund, soundd⟩ := field_disj_boolU ef ⟨u₁, o₁, rfl, iE _ hu₁⟩ ⟨u₂, o₂, rfl, iE _ hu₂⟩
      cases bd
      · obtain ⟨res, run, cmp⟩ := one_key_valGU ef inD inU dE uE g₁ s₁ (k₁ := k₁)
          (.tuple #[.integer k₂, .atom "open", fieldsTerm [(.atom b, .tuple #[u₂, boolAtom o₂])]]) hu₁ hu₂
          (msem_split hl) type S od oi ou
          (by rcases tyc with h | h <;> simp [h]) (fun w _ => rel₂ w) (fun h => absurd h nu)
        refine ⟨res, fun m hm => ?_, cmp⟩
        specialize run m hm
        rw [Elixir.Module.Types.Descr.«opt_map_leaf_difference/4».eq_def]
        simp only [e2]
        simp only [boolAtom] at run rund
        rcases g₁ with rfl | rfl | ⟨dl, rfl, -⟩ <;> rcases tyc with rfl | rfl <;>
          simp [Erlang.erlang.«/=/2», fnd, Erlang.erlang.«==/2», Lynx.Except.andAlso,
            Erlang.erlang.«not/1», rund m hm, boolAtom, run, fieldsTerm_ne_atom]
      · refine ⟨.atom "disjoint", fun m hm => ?_, Or.inl ⟨rfl, fun ρ ⟨w, e⟩ => ?_⟩⟩
        · rw [Elixir.Module.Types.Descr.«opt_map_leaf_difference/4».eq_def]
          simp only [e2]
          simp only [boolAtom] at rund
          rcases g₁ with rfl | rfl | ⟨dl, rfl, -⟩ <;> rcases tyc with rfl | rfl <;>
            simp [Erlang.erlang.«/=/2», fnd, Erlang.erlang.«==/2», Lynx.Except.andAlso,
              Erlang.erlang.«not/1», rund m hm, boolAtom, fieldsTerm_ne_atom]
        · subst e
          apply Bool.eq_false_iff.mpr
          intro h
          rw [Bool.and_eq_true, v₁, rel₂, msem_split hl] at h
          exact soundd rfl _ h.1.2 h.2
  · have h : t₂ = .atom "open" → (∃ key f, l₂ = [(key, f)]) → type = .atom "union" := by
      rintro ho ⟨key, f, rfl⟩
      obtain ⟨b, rfl⟩ := (s₂.1 (key, f) (by simp)).1
      exact Classical.byContradiction fun nu => c1 ⟨⟨ho, b, f, rfl⟩, nu⟩
    -- literals with domains have no strategy
    by_cases atoms : ¬∃ x₁ x₂ : String, t₁ = .atom x₁ ∧ t₂ = .atom x₂
    · have hs : ∀ m, K ≤ m → Elixir.Module.Types.Descr.«opt_map_difference_strategy/4» (D m) (fieldsTerm l₁) (fieldsTerm l₂) t₁ t₂ =
          .ok (.atom "none") := by
        intro m _
        rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/4».eq_def]
        simp [atoms_guard g₁ g₂ atoms]
      exact ⟨_, fun m hm => leaf_diff_general h (hs m hm) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), Or.inr (Or.inr (Or.inr rfl))⟩
    obtain ⟨t₁, t₂, rfl, rfl⟩ := Classical.not_not.mp atoms
    have g₁' := g₁.of_atom
    have g₂' := g₂.of_atom
    obtain ⟨st, hs, dres⟩ := dstrat_valU ef g₁' g₂' (FieldsV.mono iE s₁) (FieldsV.mono iE s₂)
    rcases dres with ⟨rfl, s, hd⟩ | ⟨a, p₁, p₂, rfl, et, -, -, la₁, la₂, eqv⟩ | ⟨rfl, sub⟩ | rfl
    · refine ⟨_, fun m hm => leaf_diff_general h (hs m hm) (Or.inl ⟨rfl, rfl⟩), Or.inl ⟨rfl, fun ρ ⟨w, e⟩ => ?_⟩⟩
      subst e
      apply Bool.eq_false_iff.mpr
      intro hh
      rw [Bool.and_eq_true, v₁, v₂] at hh
      exact hd (w (.atom s)) (hh.1 s) (hh.2 s)
    · obtain ⟨u₁, o₁, rfl, hu₁⟩ := lookup_fieldValue s₁ la₁
      obtain ⟨u₂, o₂, rfl, hu₂⟩ := lookup_fieldValue s₂ la₂
      subst et
      have full : ∀ w, valM E den w (.tuple #[.integer k₂, .atom t₁, fieldsTerm l₂]) = Bool.true ↔
          MSemExcept den (.atom t₁) l₁ a w ∧ FieldSem den (.tuple #[u₂, boolAtom o₂]) (w (.atom a)) := by
        intro w
        rw [v₂, msem_split la₂]
        constructor
        · rintro ⟨⟨hs', hd⟩, ha⟩; exact ⟨⟨fun s ne => (eqv s ne t₁ (w (.atom s))).mpr (hs' s ne), hd⟩, ha⟩
        · rintro ⟨⟨hs', hd⟩, ha⟩; exact ⟨⟨fun s ne => (eqv s ne t₁ (w (.atom s))).mp (hs' s ne), hd⟩, ha⟩
      obtain ⟨res, run, cmp⟩ := one_key_valGU ef inD inU dE uE g₁ s₁ (k₁ := k₁) _ hu₁ hu₂ (msem_split la₁) type S
        od oi ou ht (fun w hw => by rw [full w, msem_split la₁] at *; exact ⟨fun h => h.2, fun h => ⟨hw.1, h⟩⟩)
        (fun _ => full)
      exact ⟨res, fun m hm => leaf_diff_general h (hs m hm) (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, run m hm⟩))), cmp⟩
    · refine ⟨_, fun m hm => leaf_diff_general h (hs m hm) (Or.inr (Or.inl ⟨rfl, rfl⟩)), Or.inr (Or.inl ⟨rfl, fun ρ ⟨w, e⟩ hh => ?_⟩)⟩
      subst e
      rw [v₁] at hh
      rw [v₂]
      obtain ⟨v₀⟩ := ef.inhabited
      exact msem_of_atoms v₀ (fun s o => sub s o) hh
    · exact ⟨_, fun m hm => leaf_diff_general h (hs m hm) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), Or.inr (Or.inr (Or.inr rfl))⟩

/-- `opt_map_leaf_difference/4` compares map literals soundly, with the fields of the answers in the classes of the
field operations' results. -/
theorem map_leaf_cmpG (fT : Fin (.atom "term")) (fN : Fin (.map [])) {m : Nat} (hm : K ≤ m) (a₁ a₂ type : Term)
    (S : List (Term × Term)) (od : OptDAt Fin Fin Fd V den K S) (oi : OptIAt Fin Fin Fd V den K S)
    (ou : OptUAt Fin Fin Fu V den K S) (ht : TypeOk type) (h₁ : MLit Fin a₁) (h₂ : MLit Fin a₂) :
    ∃ res, Elixir.Module.Types.Descr.«opt_map_leaf_difference/4» (D m) a₁ a₂ type (.map S) = .ok res ∧
      CmpOkG (ValM E den) (MLit Fd) (MLit Fu) a₁ a₂ type res :=
  let ⟨res, run, cmp⟩ := map_leaf_cmpGU ef inD inU dE uE fT fN a₁ a₂ type S od oi ou ht h₁ h₂
  ⟨res, run m hm, cmp⟩

end

section
variable {E Ein Fr : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

/-- Optimized negations of map types, with the fields of the negated literals in the class of the optimized
differences of the top type and the literals' fields. -/
theorem map_neg_valDU (ef : OptBase E V den K) (inR : ∀ {a}, Ein a → Fr a) (rE : ∀ {a}, Fr a → E a) (k₀ : Int)
    {x : Term} (fx : MField Ein x) (S : List (Term × Term))
    (oe : OptSeen (fun S' => OptDAt (· = .atom "term") Ein Fr V den K S') S "map_difference" (MField Ein)
      (MField Ein)) :
    ∃ w, (∀ m, K + 1 ≤ m →
        Elixir.Module.Types.Descr.«opt_map_difference/3» (D m) (.tuple #[.integer k₀, .atom "open", .nil]) x (.map S) = .ok w) ∧
      (kept (.atom "map", w) = Bool.true → MField Fr w ∧ ∀ v, denMF E den w v = !denMF E den x v) ∧
      (kept (.atom "map", w) = Bool.false → ∀ v, denMF E den x v = Bool.true) ∧
      ∀ n, LitsLe n x → LitsLe (n + 1) w := by
  have inc : ∀ {a}, Ein a → E a := fun h => rE (inR h)
  rcases fx with ⟨k, rfl⟩ | wx
  · exact ⟨.atom "bdd_bot", fun m _ => by unfold Elixir.Module.Types.Descr.«opt_map_difference/3»; rfl,
      fun k => by simp [kept] at k, fun _ v => denMF_top (E := E) (den := den) _ v,
      fun _ _ => litsLe_bot.mono (Nat.zero_le _)⟩
  have wE : Bdd (MLit E) x := wx.mono fun _ => MLit.mono fun _ => inc
  have wR : Bdd (MLit Fr) x := wx.mono fun _ => MLit.mono fun _ => inR
  -- plain negations
  have plain : ∀ (arr : Array Term), x = .tuple arr →
      (∀ k key f, x ≠ .tuple #[k, .atom "open", .cons (.tuple #[key, f]) .nil]) →
      ∃ w, (∀ m, K + 1 ≤ m →
          Elixir.Module.Types.Descr.«opt_map_difference/3» (D m) (.tuple #[.integer k₀, .atom "open", .nil]) x (.map S) = .ok w) ∧
        (kept (.atom "map", w) = Bool.true → MField Fr w ∧ ∀ v, denMF E den w v = !denMF E den x v) ∧
        (kept (.atom "map", w) = Bool.false → ∀ v, denMF E den x v = Bool.true) ∧
        ∀ n, LitsLe n x → LitsLe (n + 1) w := by
    intro arr hx none
    obtain ⟨w, run, keep, sem, nl⟩ := neg_okN wE
    have ww := keep _ wE
    refine ⟨w, fun m _ => by rw [opt_neg_plainK k₀ (D m) _ arr hx (not_top_of_ok wE mlit_not) none, run],
      fun _ => ⟨Or.inr (keep _ wR), fun v => by rw [denMF_bdd ww, denMF_bdd wE, sem _ (valM_resp v)]⟩, fun kw v => ?_,
      fun n h => (litsLe_keep keep h).mono (Nat.le_succ n)⟩
    rw [denMF_bdd wE]
    exact neg_drop (sem _ (valM_resp v)) (drop_bdd ww kw _)
  rcases wx.shape with rfl | rfl | ⟨k, a, b, rfl⟩ | ⟨h, lit, c, u, d, rfl⟩
  · refine ⟨.atom "bdd_bot", fun m _ => ?_, fun k => by simp [kept] at k, fun _ v => by simp [denMF_bdd wE],
      fun _ _ => litsLe_bot.mono (Nat.zero_le _)⟩
    rcases opt_bdd_seen_map S (.atom "map_difference") (.tuple #[.integer k₀, .atom "open", .nil]) (.atom "bdd_top") with seen | ⟨S', ok⟩
    · unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
      simp [seen, Elixir.Module.Types.Descr.«map_difference/2», Elixir.Module.Types.Descr.«bdd_difference/2»,
        Erlang.erlang.«=:=/2»]
    · unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
      simp [ok]
      unfold Elixir.Module.Types.Descr.«bdd_difference/3»
      simp [Elixir.Module.Types.Descr.«bdd_difference/2», Erlang.erlang.«=:=/2»]
  · refine ⟨(.tuple #[.integer k₀, .atom "open", .nil]), fun m _ => ?_, fun _ => ⟨Or.inl ⟨_, rfl⟩, fun v => by simp [denMF_top, denMF_bdd wE]⟩,
      fun k => by simp [kept] at k, fun _ _ => (litsLe_leaf _ _ _).mono (by omega)⟩
    rcases opt_bdd_seen_map S (.atom "map_difference") (.tuple #[.integer k₀, .atom "open", .nil]) (.atom "bdd_bot") with seen | ⟨S', ok⟩
    · unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
      simp [seen, Elixir.Module.Types.Descr.«map_difference/2», Elixir.Module.Types.Descr.«bdd_difference/2»,
        Erlang.erlang.«=:=/2»]
    · unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
      simp [ok]
      unfold Elixir.Module.Types.Descr.«bdd_difference/3»
      simp [Elixir.Module.Types.Descr.«bdd_difference/2», Erlang.erlang.«=:=/2»]
  · obtain ⟨l, rfl, g, sl, nt, -, -⟩ := mlit_leaf (Bdd.leaf_iff.mp wx)
    by_cases one : ∃ key f, a = .atom "open" ∧ l = [(key, f)]
    · obtain ⟨key, f, rfl, rfl⟩ := one
      obtain ⟨a, ka⟩ := (sl.1 (key, f) (by simp)).1
      simp only at ka
      subst ka
      obtain ⟨t, o, eft, ht⟩ := (sl.1 (.atom a, f) (by simp)).2
      simp only at eft
      subst eft
      have fx := denMF_one ef (H := k) (a := a) (f := .tuple #[t, boolAtom o]) ⟨t, o, rfl, inc ht⟩
      rcases opt_bdd_seen_map S (.atom "map_difference") (.tuple #[.integer k₀, .atom "open", .nil])
        (.tuple #[.integer k, .atom "open", fieldsTerm [(.atom a, .tuple #[t, boolAtom o])]]) with seen | ⟨S', ok⟩
      · obtain ⟨w, run, keep, sem, nl⟩ := neg_okN wE
        have ww := keep _ wE
        refine ⟨w, fun m _ => ?_, fun _ => ⟨Or.inr (keep _ wR), fun v => by
          rw [denMF_bdd ww, denMF_bdd wE, sem _ (valM_resp v)]⟩, fun kw v => ?_,
          fun n h => (litsLe_keep keep h).mono (Nat.le_succ n)⟩
        · unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
          simp only [fieldsTerm, List.map, Term.list] at seen ⊢
          simp only [leaf_guard, cons_ne_top3, ite_false]
          simp [seen]
          exact (map_difference_neg (not_top_of_ok wE mlit_not) _ rfl).trans run
        · rw [denMF_bdd wE]
          exact neg_drop (sem _ (valM_resp v)) (drop_bdd ww kw _)
      · obtain ⟨c, hc, runc, semc'⟩ := (oe _ _ S' (Or.inl ⟨_, rfl⟩) (Or.inr wx) ok).opt_diffU rfl ht
        have semc : ∀ v, den c v ↔ ¬den t v := fun v => by simp [semc' v, ef.den_term]
        have fd : ∀ m, K ≤ m → Elixir.Module.Types.Descr.«field_opt_difference/3» (D m) (.tuple #[.atom "term", .atom "true"])
            (.tuple #[t, boolAtom o]) (.map S') = .ok (.tuple #[c, boolAtom (!o)]) := by
          intro m hm
          simp only [Elixir.Module.Types.Descr.«field_opt_difference/3», runc m hm]
          cases o <;> simp [boolAtom, Lynx.Except.andAlso, Erlang.erlang.«not/1»]
        have compl := fieldSem_compl (o := o) semc
        have leafCase : ∃ H : Int, 0 ≤ H ∧
            Elixir.Module.Types.Descr.«bdd_leaf_new/2» (.atom "open") (Term.list [.tuple #[.atom a, .tuple #[c, boolAtom (!o)]]]) =
              .ok (.tuple #[.integer H, .atom "open", fieldsTerm [(.atom a, .tuple #[c, boolAtom (!o)])]]) :=
          leaf_one_open _ _
        obtain ⟨H, hH, leaf⟩ := leafCase
        have leafSem : ∀ v, denMF E den (.tuple #[.integer H, .atom "open", fieldsTerm [(.atom a, .tuple #[c, boolAtom (!o)])]]) v =
            !denMF E den (.tuple #[.integer k, .atom "open", fieldsTerm [(.atom a, .tuple #[t, boolAtom o])]]) v := by
          intro v
          apply Bool.eq_iff_iff.mpr
          rw [denMF_one ef (f := .tuple #[c, boolAtom (!o)]) ⟨c, !o, rfl, rE hc⟩, Bool.not_eq_true', ← Bool.not_eq_true, fx,
            compl]
        have leafNeg : MField Fr (.tuple #[.integer H, .atom "open", fieldsTerm [(.atom a, .tuple #[c, boolAtom (!o)])]]) := by
          refine leaf_field (Or.inl rfl) (fieldsV_one ⟨c, !o, rfl, hc⟩) fun k tag l e => ?_
          obtain ⟨e₁, e₂, -⟩ := tuple3_eq e
          simp only [Term.integer.injEq, Term.atom.injEq] at e₁ e₂
          subst e₁ e₂
          exact ⟨fun h => by simp at h, fun _ _ => hH⟩
        simp only [fieldsTerm, List.map, Term.list] at ok leaf
        cases o
        · simp only [boolAtom, Bool.not_false, ite_true, Bool.false_eq_true, ite_false] at ok leaf fd
          refine ⟨_, fun m hm => ?_, fun _ => ⟨leafNeg, leafSem⟩, fun kw => by simp [kept] at kw,
            fun _ _ => (litsLe_leaf _ _ _).mono (by omega)⟩
          have fd := fd m (by omega)
          unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
          simp only [fieldsTerm, List.map, Term.list] at ok leaf ⊢
          simp only [leaf_guard, cons_ne_top3, ite_false]
          simp [ok, fd, Elixir.Module.Types.Descr.«field_empty?/1», Elixir.Module.Types.Descr.«map_key_tag_to_field/1», boolAtom, isMember, leaf]
        · obtain ⟨b, runb, semb⟩ := ef.empty1U (rE hc)
          simp only [boolAtom, Bool.not_true, ite_true, Bool.false_eq_true, ite_false] at ok leaf fd
          cases b
          · refine ⟨_, fun m hm => ?_, fun _ => ⟨leafNeg, leafSem⟩, fun kw => by simp [kept] at kw,
            fun _ _ => (litsLe_leaf _ _ _).mono (by omega)⟩
            have fd := fd m (by omega)
            have runb := runb m (by omega)
            unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
            simp only [fieldsTerm, List.map, Term.list] at ok leaf ⊢
            simp only [leaf_guard, cons_ne_top3, ite_false]
            simp [ok, fd, Elixir.Module.Types.Descr.«field_empty?/1», Elixir.Module.Types.Descr.«map_key_tag_to_field/1», boolAtom, isMember, leaf,
              runb]
          · refine ⟨.atom "bdd_bot", fun m hm => ?_, fun kw => by simp [kept] at kw, fun _ v => ?_,
              fun _ _ => litsLe_bot.mono (Nat.zero_le _)⟩
            · have fd := fd m (by omega)
              have runb := runb m (by omega)
              unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
              simp only [fieldsTerm, List.map, Term.list] at ok ⊢
              simp only [leaf_guard, cons_ne_top3, ite_false]
              simp [ok, fd, Elixir.Module.Types.Descr.«field_empty?/1», Elixir.Module.Types.Descr.«map_key_tag_to_field/1», boolAtom, isMember, runb]
            · rw [fx, fieldSem_mk]
              cases e : v (.atom a) with
              | none => exact Or.inl ⟨rfl, rfl⟩
              | some y =>
                refine Or.inr ⟨y, rfl, ?_⟩
                exact Classical.byContradiction fun h => (semb.mp rfl) y ((semc y).mpr h)
    · exact plain _ rfl fun k' key f e => one ⟨key, f, by
        simp only [Term.tuple.injEq] at e
        have e₁ := congrArg (fun a : Array Term => a[1]?) e
        have e₂ := congrArg (fun a : Array Term => a[2]?) e
        simp at e₁ e₂
        refine ⟨e₁, ?_⟩
        cases l with
        | nil => simp [fieldsTerm, Term.list] at e₂
        | cons x xs =>
          cases xs with
          | nil =>
            simp [fieldsTerm, Term.list] at e₂ ⊢
            obtain ⟨k₁, k₂⟩ := e₂
            exact Prod.ext k₁ k₂
          | cons y ys => simp [fieldsTerm, Term.list] at e₂⟩
  · exact plain _ rfl fun _ _ _ e => by simp at e

/-- Optimized negations of map types, with the fields of the negated literals in the class of the optimized
differences of the top type and the literals' fields. -/
theorem map_neg_valD (ef : OptBase E V den K) (inR : ∀ {a}, Ein a → Fr a) (rE : ∀ {a}, Fr a → E a) (k₀ : Int)
    {m : Nat} (hm : K + 1 ≤ m) {x : Term} (fx : MField Ein x) (S : List (Term × Term))
    (oe : OptSeen (fun S' => OptDAt (· = .atom "term") Ein Fr V den K S') S "map_difference" (MField Ein)
      (MField Ein)) :
    ∃ w, Elixir.Module.Types.Descr.«opt_map_difference/3» (D m) (.tuple #[.integer k₀, .atom "open", .nil]) x (.map S) = .ok w ∧
      (kept (.atom "map", w) = Bool.true → MField Fr w ∧ ∀ v, denMF E den w v = !denMF E den x v) ∧
      (kept (.atom "map", w) = Bool.false → ∀ v, denMF E den x v = Bool.true) ∧
      ∀ n, LitsLe n x → LitsLe (n + 1) w :=
  let ⟨w, run, rest⟩ := map_neg_valDU ef inR rE k₀ fx S oe; ⟨w, run m hm, rest⟩

end

/-! Differences guided by comparing leaves whose answers all climb levels: the comparison of two leaves of a level
answers with differences, intersections and unions one level higher. Then `bdd_difference/3` climbs at most a number
of levels that only depends on how many literals its two BDDs have (their literals are ordered along every path, so
the number of literals bounds the paths, and the results of the bare operations only have literals of their
operands), and its result has at most a number of literals that only depends on those two numbers. -/

/-- Leaf comparisons of the levels below `M` answer with leaves one level up. -/
def CmpSpecC (Val : (Term → Bool) → Prop) (ok : Nat → Term → Prop) (M : Nat) {ι : Type} (I : ι → Prop)
    (ds : ι → Dispatcher) (cmp : Term) : Prop :=
  ∀ i, i < M → ∀ a₁ a₂ type, TypeOk type → ok i a₁ → ok i a₂ →
    ∃ res, (∀ ix, I ix → (ds ix).pure cmp #[a₁, a₂, type] = .ok res) ∧ CmpOkG Val (ok (i + 1)) (ok (i + 1)) a₁ a₂ type res

/-- What `bdd_difference/3` guarantees, with a bound on the literals of its result. -/
def Diff3C (Val : (Term → Bool) → Prop) (ok : Term → Prop) (t : Nat) {ι : Type} (I : ι → Prop) (ds : ι → Dispatcher)
    (cmp a b : Term) : Prop :=
  ∃ r, (∀ ix, I ix → Elixir.Module.Types.Descr.«bdd_difference/3» (ds ix) a b cmp = .ok r) ∧ Bdd ok r ∧ LitsLe t r ∧
    ∀ ρ, Val ρ → eval ρ r = (eval ρ a && !eval ρ b)

theorem Diff3C.mono {Val : (Term → Bool) → Prop} {ok ok' : Term → Prop} {t t' : Nat} {ι : Type} {I : ι → Prop}
    {ds : ι → Dispatcher} {cmp a b : Term} (h : Diff3C Val ok t I ds cmp a b) (hok : ∀ x, ok x → ok' x) (ht : t ≤ t') :
    Diff3C Val ok' t' I ds cmp a b :=
  let ⟨r, run, w, u, s⟩ := h
  ⟨r, run, w.mono hok, u.mono ht, s⟩

theorem diff3C_plain {Val : (Term → Bool) → Prop} (resp : ∀ ρ, Val ρ → Resp ρ) {ok : Term → Prop} {ι : Type}
    {I : ι → Prop} {ds : ι → Dispatcher}
    {cmp a b : Term} {na nb : Nat} (wa : Bdd ok a) (wb : Bdd ok b) (ua : LitsLe na a) (ub : LitsLe nb b)
    (run : ∀ ix, I ix → Elixir.Module.Types.Descr.«bdd_difference/3» (ds ix) a b cmp =
      Elixir.Module.Types.Descr.«bdd_difference/2» a b) :
    Diff3C Val ok (na + nb) I ds cmp a b := by
  obtain ⟨r, hr, okr, semr⟩ := diff_ok wa wb
  exact ⟨r, fun ix hix => by rw [run ix hix, hr], okr ok wa wb, litsLe_op (fun ok => okr ok) ua ub, fun ρ v => semr ρ (resp ρ v)⟩

/-- How many literals `bdd_difference/3` of a BDD with `n` literals minus a leaf gives at most. -/
def climbT : Nat → Nat
  | 0 => 1
  | n + 1 => n + 2 + 2 * climbT n

theorem climbT_ge : ∀ n, n + 1 ≤ climbT n
  | 0 => by simp [climbT]
  | n + 1 => by have := climbT_ge n; simp only [climbT]; omega

theorem bdd_liftL {ok : Nat → Term → Prop} (mono : ∀ {i t}, ok i t → ok (i + 1) t) {i j : Nat} {b : Term}
    (le : i ≤ j) (w : Bdd (ok i) b) : Bdd (ok j) b :=
  w.mono fun _ h => okL_le (ok := ok) mono le h

section
variable {Val : (Term → Bool) → Prop} {ok : Nat → Term → Prop}
  (resp : ∀ ρ, Val ρ → Resp ρ) (mono : ∀ {i t}, ok i t → ok (i + 1) t)
include resp mono

/-- Leaves minus leaves, one level up. -/
theorem diff3C_leaves {ι : Type} {I : ι → Prop} {ds : ι → Dispatcher} {cmp : Term} {M : Nat}
    (spec : CmpSpecC Val ok M I ds cmp) {i n : Nat}
    (hi : i < M) (k₁ : Int) (x₁ y₁ : Term) (k₂ : Int) (x₂ y₂ : Term)
    (h₁ : ok i (.tuple #[.integer k₁, x₁, y₁])) (h₂ : ok i (.tuple #[.integer k₂, x₂, y₂]))
    (u₁ : LitsLe n (.tuple #[.integer k₁, x₁, y₁])) :
    Diff3C Val (ok (i + 1)) (n + 1) I ds cmp (.tuple #[.integer k₁, x₁, y₁]) (.tuple #[.integer k₂, x₂, y₂]) := by
  obtain ⟨res, run, cmpOk⟩ := spec i hi _ _ (.atom "none") (Or.inl rfl) h₁ h₂
  have w₁ : Bdd (ok (i + 1)) (.tuple #[.integer k₁, x₁, y₁]) := Bdd.leaf_iff.mpr (mono h₁)
  have w₂ : Bdd (ok (i + 1)) (.tuple #[.integer k₂, x₂, y₂]) := Bdd.leaf_iff.mpr (mono h₂)
  have p := litsLe_leaf_pos u₁
  rcases cmpOk with ⟨rfl, disj⟩ | ⟨rfl, sub⟩ | ⟨ad, at', rfl, had, -, -, sad, -, -, -⟩ | rfl
  · refine ⟨_, fun ix hix => ?_, w₁, u₁.mono (by omega), fun ρ v => ?_⟩
    · rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]; simp only [run ix hix, Lynx.Except.ok_bind]; rfl
    · have := disj ρ v
      simp only [eval_leaf] at this ⊢
      revert this; cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k₂, x₂, y₂]) <;> simp
  · refine ⟨_, fun ix hix => ?_, Bdd.bot, litsLe_bot.mono (Nat.zero_le _), fun ρ v => ?_⟩
    · rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]; simp only [run ix hix, Lynx.Except.ok_bind]; rfl
    · have := sub ρ v
      simp only [eval_leaf] at this ⊢
      revert this; cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k₂, x₂, y₂]) <;> simp
  · refine ⟨ad, fun ix hix => ?_, had.bdd, (litsLe_leafOrBot had).mono (by omega),
      fun ρ v => by simp only [eval_leaf]; exact sad ρ v⟩
    rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]; simp only [run ix hix, Lynx.Except.ok_bind]; rfl
  · refine diff3C_plain resp w₁ w₂ u₁ (litsLe_leaf k₂ x₂ y₂) fun ix hix => ?_
    rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]; simp only [run ix hix, Lynx.Except.ok_bind]

/-- BDDs with `n` literals of a level minus leaves of that level climb at most `n` levels, along the dual branches
(where the answers' unions are subtracted). -/
theorem diff3C_left {ι : Type} {I : ι → Prop} {ds : ι → Dispatcher} {cmp : Term} {M : Nat}
    (spec : CmpSpecC Val ok M I ds cmp) :
    ∀ n i, i + n ≤ M → ∀ b₁, Bdd (ok i) b₁ → LitsLe n b₁ → ∀ (k : Int) x y, ok i (.tuple #[.integer k, x, y]) →
      Diff3C Val (ok (i + n)) (climbT n) I ds cmp b₁ (.tuple #[.integer k, x, y]) := by
  intro n
  induction n with
  | zero =>
    intro i _ b₁ w₁ u₁ k x y h₂
    have w₂ : Bdd (ok i) (.tuple #[.integer k, x, y]) := Bdd.leaf_iff.mpr h₂
    rcases w₁.shape with rfl | rfl | ⟨k₁, x₁, y₁, rfl⟩ | ⟨h₁, l₁, c₁, u₁', d₁, rfl⟩
    · exact (diff3C_plain resp w₁ w₂ u₁ (litsLe_leaf k x y) (fun _ _ => d3_top_left _ _ _)).mono (fun _ h => h) (by simp [climbT])
    · exact (diff3C_plain resp w₁ w₂ u₁ (litsLe_leaf k x y) (fun _ _ => d3_bot_left _ _ _)).mono (fun _ h => h) (by simp [climbT])
    · exact absurd (litsLe_leaf_pos u₁) (by omega)
    · exact absurd (litsLe_node u₁).1 (by omega)
  | succ n ih =>
    intro i hi b₁ w₁ ub₁ k x y h₂
    have w₂ : Bdd (ok i) (.tuple #[.integer k, x, y]) := Bdd.leaf_iff.mpr h₂
    have hT := climbT_ge n
    have lup : ∀ {j : Nat} {b : Term}, j ≤ i + (n + 1) → Bdd (ok j) b → Bdd (ok (i + (n + 1))) b :=
      fun le w => bdd_liftL mono le w
    rcases w₁.shape with rfl | rfl | ⟨k₁, x₁, y₁, rfl⟩ | ⟨hh, a₁, c₁, u₁, d₁, rfl⟩
    · exact (diff3C_plain resp w₁ w₂ ub₁ (litsLe_leaf k x y) (fun _ _ => d3_top_left _ _ _)).mono
        (fun _ h => okL_le mono (by omega) h) (by simp only [climbT]; omega)
    · exact (diff3C_plain resp w₁ w₂ ub₁ (litsLe_leaf k x y) (fun _ _ => d3_bot_left _ _ _)).mono
        (fun _ h => okL_le mono (by omega) h) (by simp only [climbT]; omega)
    · exact (diff3C_leaves resp mono spec (by omega) k₁ x₁ y₁ k x y (Bdd.leaf_iff.mp w₁) h₂ ub₁).mono
        (fun _ h => okL_le mono (by omega) h) (by simp only [climbT]; omega)
    obtain ⟨isLeaf, oka, hc, hu, hd⟩ := Bdd.node_iff.mp w₁
    obtain ⟨-, uc, uu, ud⟩ := litsLe_node ub₁
    simp only [Nat.add_sub_cancel] at uc uu ud
    have wc : Bdd (ok i) c₁ := hc.mono fun t ht => ht.1
    have wu : Bdd (ok i) u₁ := hu.mono fun t ht => ht.1
    have wd : Bdd (ok i) d₁ := hd.mono fun t ht => ht.1
    obtain ⟨k₁, x₁, y₁, rfl⟩ := isLeaf
    classical
    let type : Term := .atom (if d₁ = .atom "bdd_bot" then "none" else "union")
    obtain ⟨res, run, cmpOk⟩ := spec i (by omega) _ _ type (by simp only [type]; split <;> simp [TypeOk]) oka h₂
    obtain ⟨ru, hru, okru, uru, semru⟩ := ih i (by omega) u₁ wu uu k x y h₂
    have okru' := lup (by omega) okru
    rcases cmpOk with ⟨rfl, -⟩ | ⟨rfl, sb⟩ | ⟨ad, au, rfl, had, -, hau', sad, -, sau, snone⟩ | rfl
    · obtain ⟨hn, runn⟩ := node_new (.tuple #[.integer k₁, x₁, y₁]) c₁ (.atom "bdd_bot") d₁ ⟨k₁, x₁, y₁, rfl⟩ hc
        (Bdd.bot (ok := ok i)) hd
      have wn : Bdd (ok i) (.tuple #[.integer hn, .tuple #[.integer k₁, x₁, y₁], c₁, .atom "bdd_bot", d₁]) :=
        Bdd.node_iff.mpr ⟨⟨k₁, x₁, y₁, rfl⟩, oka, hc, Bdd.bot, hd⟩
      have un := litsLe_node_bot (h' := hn) ub₁
      obtain ⟨r₂, hr₂, okr₂, semr₂⟩ := diff_ok wn w₂
      have ur₂ := litsLe_op (fun ok => okr₂ ok) un (litsLe_leaf k x y)
      obtain ⟨r, hr, okr, semr⟩ := union_ok okru (okr₂ _ wn w₂)
      refine ⟨r, fun ix hix => ?_, okr _ okru' (lup (by omega) (okr₂ _ wn w₂)),
        (litsLe_op (fun ok => okr ok) uru ur₂).mono (by simp only [climbT]; omega), fun ρ v => ?_⟩
      · have run := run ix hix
        have hru := hru ix hix
        rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
        simp only [eq_bot_atom]
        by_cases e : d₁ = .atom "bdd_bot"
        · simp only [ite_eq_left e, type] at run ⊢; simp [run, hru, runn, hr₂, hr]
        · simp only [ite_eq_right e, type] at run ⊢; simp [run, hru, runn, hr₂, hr]
      · rw [semr ρ (resp ρ v), semru ρ v, semr₂ ρ (resp ρ v)]
        simp only [eval]
        cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k, x, y]) <;> cases eval ρ c₁ <;>
          cases eval ρ u₁ <;> cases eval ρ d₁ <;> rfl
    · obtain ⟨rd, hrd, okrd, urd, semrd⟩ := ih i (by omega) d₁ wd ud k x y h₂
      obtain ⟨r, hr, okr, semr⟩ := union_ok okru okrd
      refine ⟨r, fun ix hix => ?_, okr _ okru' (lup (by omega) okrd),
        (litsLe_op (fun ok => okr ok) uru urd).mono (by simp only [climbT]; omega), fun ρ v => ?_⟩
      · have run := run ix hix
        have hru := hru ix hix
        have hrd := hrd ix hix
        rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
        simp only [eq_bot_atom]
        by_cases e : d₁ = .atom "bdd_bot"
        · simp only [ite_eq_left e, type] at run ⊢; simp [run, hru, hrd, hr]
        · simp only [ite_eq_right e, type] at run ⊢; simp [run, hru, hrd, hr]
      · rw [semr ρ (resp ρ v), semru ρ v, semrd ρ v]
        have := sb ρ v
        simp only [eval_node, eval_leaf]
        revert this
        cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k, x, y]) <;> cases eval ρ c₁ <;>
          cases eval ρ u₁ <;> cases eval ρ d₁ <;> simp
    · have wc' : Bdd (ok (i + 1)) c₁ := bdd_liftL mono (by omega) wc
      obtain ⟨ri, hri, okri, semri⟩ := inter_ok had.bdd wc'
      have uri := litsLe_op (fun ok => okri ok) (litsLe_leafOrBot had) (uc.mono (Nat.le_succ n))
      obtain ⟨r₁, hr₁, okr₁, semr₁⟩ := union_ok (okri _ had.bdd wc') okru
      have ur₁ := litsLe_op (fun ok => okr₁ ok) uri uru
      have ok₁ := okr₁ _ (lup (by omega) (okri _ had.bdd wc')) okru'
      obtain ⟨rd, hrd, okrd, urd, semrd⟩ : Diff3C Val (ok (i + (n + 1))) (climbT n) I ds cmp d₁ au := by
        by_cases e : d₁ = .atom "bdd_bot"
        · subst e
          have := snone (by simp [type])
          subst this
          exact (diff3C_plain resp Bdd.bot Bdd.bot litsLe_bot (litsLe_bot) (fun _ _ => d3_bot_left _ _ _)).mono
            (fun _ h => h) (Nat.zero_le _)
        · rcases hau' (by simp [type, e]) with rfl | ⟨k', x', y', rfl, okau⟩
          · exact (diff3C_plain resp (lup (by omega) wd) Bdd.bot ud litsLe_bot (fun _ _ => d3_atom_right _ wd _ _)).mono
              (fun _ h => h) (by omega)
          · exact (ih (i + 1) (by omega) d₁ (bdd_liftL mono (by omega) wd) ud k' x' y' okau).mono
              (fun _ h => okL_le mono (by omega) h) (by omega)
      obtain ⟨r, hr, okr, semr⟩ := union_ok ok₁ okrd
      refine ⟨r, fun ix hix => ?_, okr _ ok₁ okrd, (litsLe_op (fun ok => okr ok) ur₁ urd).mono (by simp only [climbT]; omega),
        fun ρ v => ?_⟩
      · have run := run ix hix
        have hru := hru ix hix
        have hrd := hrd ix hix
        rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
        simp only [eq_bot_atom]
        by_cases e : d₁ = .atom "bdd_bot"
        · simp only [ite_eq_left e, type] at run ⊢; simp [run, hri, hru, hr₁, hrd, hr]
        · simp only [ite_eq_right e, type] at run ⊢; simp [run, hri, hru, hr₁, hrd, hr]
      · rw [semr ρ (resp ρ v), semr₁ ρ (resp ρ v), semri ρ (resp ρ v), semru ρ v, semrd ρ v, sad ρ v]
        simp only [eval_node, eval_leaf]
        by_cases e : d₁ = .atom "bdd_bot"
        · have := snone (by simp [type, e])
          subst this e
          try simp only [eval]
          cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k, x, y]) <;> cases eval ρ c₁ <;>
            cases eval ρ u₁ <;> rfl
        · rw [sau (by simp [type, e]) ρ v]
          cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k, x, y]) <;> cases eval ρ c₁ <;>
            cases eval ρ u₁ <;> cases eval ρ d₁ <;> rfl
    · refine (diff3C_plain resp w₁ w₂ ub₁ (litsLe_leaf k x y) fun ix hix => ?_).mono (fun _ h => okL_le mono (by omega) h)
        (by simp only [climbT]; omega)
      have run := run ix hix
      rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
      simp only [eq_bot_atom]
      by_cases e : d₁ = .atom "bdd_bot"
      · simp only [ite_eq_left e, type] at run ⊢; simp [run]
      · simp only [ite_eq_right e, type] at run ⊢; simp [run]

end

/-- `bdd_difference/3` subtracts BDDs exactly, climbing at most a number of levels that only depends on how many
literals its BDDs have, into a BDD with at most a number of literals that only depends on them too, for the valuations
its leaf comparisons are right about. -/
theorem diff3C_ok : ∀ m n, ∃ c t, ∀ {Val : (Term → Bool) → Prop} {ok : Nat → Term → Prop},
    (∀ ρ, Val ρ → Resp ρ) → (∀ {i t}, ok i t → ok (i + 1) t) → ∀ {ι : Type} (I : ι → Prop) (ds : ι → Dispatcher)
    (cmp : Term) (M : Nat), CmpSpecC Val ok M I ds cmp →
    ∀ i, i + c ≤ M → ∀ b₂, Bdd (ok i) b₂ → LitsLe m b₂ → ∀ b₁, Bdd (ok i) b₁ → LitsLe n b₁ →
      Diff3C Val (ok (i + c)) t I ds cmp b₁ b₂ := by
  intro m
  induction m with
  | zero =>
    intro n
    refine ⟨0, n, fun {Val ok} resp mono {ι} I ds cmp M _ i _ b₂ w₂ u₂ b₁ w₁ u₁ => ?_⟩
    rcases w₂.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h, l, c, u, d', rfl⟩
    · exact (diff3C_plain resp w₁ w₂ u₁ u₂ (fun _ _ => d3_atom_right _ w₁ _ _)).mono (fun _ h => h) (by omega)
    · exact (diff3C_plain resp w₁ w₂ u₁ u₂ (fun _ _ => d3_atom_right _ w₁ _ _)).mono (fun _ h => h) (by omega)
    · exact absurd (litsLe_leaf_pos u₂) (by omega)
    · exact absurd (litsLe_node u₂).1 (by omega)
  | succ m ih =>
    intro n
    obtain ⟨c₁, t₁, h₁⟩ := ih 1
    obtain ⟨c₂, t₂, h₂⟩ := ih t₁
    refine ⟨n + 1 + c₁ + c₂, climbT n + (n + (m + 1)) + 2 * t₂,
      fun {Val ok} resp mono {ι} I ds cmp M spec i hi b₂ w₂ u₂ b₁ w₁ u₁ => ?_⟩
    have lup : ∀ {j : Nat} {b : Term}, j ≤ i + (n + 1 + c₁ + c₂) → Bdd (ok j) b →
        Bdd (ok (i + (n + 1 + c₁ + c₂))) b := fun le w => bdd_liftL mono le w
    have plain : (∀ ix, I ix → Elixir.Module.Types.Descr.«bdd_difference/3» (ds ix) b₁ b₂ cmp =
        Elixir.Module.Types.Descr.«bdd_difference/2» b₁ b₂) →
        Diff3C Val (ok (i + (n + 1 + c₁ + c₂))) (climbT n + (n + (m + 1)) + 2 * t₂) I ds cmp b₁ b₂ :=
      fun run => (diff3C_plain resp w₁ w₂ u₁ u₂ run).mono (fun _ h => okL_le mono (by omega) h) (by omega)
    rcases w₂.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨hh, a₂, c₂', u₂', d₂, rfl⟩
    · exact plain (fun _ _ => d3_atom_right _ w₁ _ _)
    · exact plain (fun _ _ => d3_atom_right _ w₁ _ _)
    · exact (diff3C_left resp mono spec n i (by omega) b₁ w₁ u₁ k x y (Bdd.leaf_iff.mp w₂)).mono
        (fun _ h => okL_le mono (by omega) h) (by omega)
    obtain ⟨isLeaf, oka, hc, hu, hd⟩ := Bdd.node_iff.mp w₂
    obtain ⟨-, uc, uu, ud⟩ := litsLe_node u₂
    simp only [Nat.add_sub_cancel] at uc uu ud
    have wc : ∀ {j}, i ≤ j → Bdd (ok j) c₂' := fun le => bdd_liftL mono le (hc.mono fun t ht => ht.1)
    have wu : ∀ {j}, i ≤ j → Bdd (ok j) u₂' := fun le => bdd_liftL mono le (hu.mono fun t ht => ht.1)
    have wd : ∀ {j}, i ≤ j → Bdd (ok j) d₂ := fun le => bdd_liftL mono le (hd.mono fun t ht => ht.1)
    obtain ⟨k₂, x₂, y₂, rfl⟩ := isLeaf
    rcases w₁.shape with rfl | rfl | ⟨k₁, x₁, y₁, rfl⟩ | ⟨h₁, l₁, c₁', u₁', d₁', rfl⟩
    · exact plain (fun _ _ => d3_top_left _ _ _)
    · exact plain (fun _ _ => d3_bot_left _ _ _)
    rotate_left
    · exact plain (fun _ _ => by rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def])
    have ha₁ : ok i (.tuple #[.integer k₁, x₁, y₁]) := Bdd.leaf_iff.mp w₁
    classical
    let type : Term := .atom (if c₂' = .atom "bdd_top" then "none" else "intersection")
    obtain ⟨res, run, cmpOk⟩ := spec i (by omega) _ _ type (by simp only [type]; split <;> simp [TypeOk]) ha₁ oka
    rcases cmpOk with ⟨rfl, dj⟩ | ⟨rfl, sb⟩ | ⟨ad, ai, rfl, had, hai, -, sad, sai, -, snone⟩ | rfl
    · obtain ⟨r₁, hr₁, okr₁, ur₁, semr₁⟩ := h₁ resp mono I ds cmp M spec i (by omega) d₂ (wd (Nat.le_refl _)) ud _ w₁
        (litsLe_leaf k₁ x₁ y₁)
      obtain ⟨r, hr, okr, ur, semr⟩ := h₂ resp mono I ds cmp M spec (i + c₁) (by omega) u₂' (wu (by omega)) uu _ okr₁ ur₁
      refine ⟨r, fun ix hix => ?_, lup (by omega) okr, ur.mono (by omega), fun ρ v => ?_⟩
      · have run := run ix hix
        have hr₁ := hr₁ ix hix
        have hr := hr ix hix
        rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
        simp only [eq_top_atom]
        by_cases e : c₂' = .atom "bdd_top"
        · simp only [ite_eq_left e, type] at run ⊢; simp [run, hr₁, hr]
        · simp only [ite_eq_right e, type] at run ⊢; simp [run, hr₁, hr]
      · rw [semr ρ v, semr₁ ρ v]
        have := dj ρ v
        simp only [eval_node, eval_leaf] at this ⊢
        revert this
        cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k₂, x₂, y₂]) <;> cases eval ρ c₂' <;>
          cases eval ρ u₂' <;> cases eval ρ d₂ <;> simp
    · obtain ⟨r₁, hr₁, okr₁, ur₁, semr₁⟩ := h₁ resp mono I ds cmp M spec i (by omega) c₂' (wc (Nat.le_refl _)) uc _ w₁
        (litsLe_leaf k₁ x₁ y₁)
      obtain ⟨r, hr, okr, ur, semr⟩ := h₂ resp mono I ds cmp M spec (i + c₁) (by omega) u₂' (wu (by omega)) uu _ okr₁ ur₁
      refine ⟨r, fun ix hix => ?_, lup (by omega) okr, ur.mono (by omega), fun ρ v => ?_⟩
      · have run := run ix hix
        have hr₁ := hr₁ ix hix
        have hr := hr ix hix
        rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
        simp only [eq_top_atom]
        by_cases e : c₂' = .atom "bdd_top"
        · simp only [ite_eq_left e, type] at run ⊢; simp [run, hr₁, hr]
        · simp only [ite_eq_right e, type] at run ⊢; simp [run, hr₁, hr]
      · rw [semr ρ v, semr₁ ρ v]
        have := sb ρ v
        simp only [eval_node, eval_leaf] at this ⊢
        revert this
        cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k₂, x₂, y₂]) <;> cases eval ρ c₂' <;>
          cases eval ρ u₂' <;> cases eval ρ d₂ <;> simp
    · have hai' := hai (by simp only [type]; split <;> simp)
      obtain ⟨r₁, hr₁, okr₁, ur₁, semr₁⟩ := h₁ resp mono I ds cmp M spec (i + 1) (by omega) d₂ (wd (by omega)) ud _ had.bdd
        (litsLe_leafOrBot had)
      obtain ⟨r₂, hr₂, okr₂, ur₂, semr₂⟩ := h₂ resp mono I ds cmp M spec (i + 1 + c₁) (by omega) u₂' (wu (by omega)) uu _ okr₁ ur₁
      obtain ⟨r₃, hr₃, okr₃, ur₃, semr₃⟩ := h₁ resp mono I ds cmp M spec (i + 1) (by omega) c₂' (wc (by omega)) uc _ hai'.bdd
        (litsLe_leafOrBot hai')
      obtain ⟨r₄, hr₄, okr₄, ur₄, semr₄⟩ := h₂ resp mono I ds cmp M spec (i + 1 + c₁) (by omega) u₂' (wu (by omega)) uu _ okr₃ ur₃
      have o₂ := lup (by omega) okr₂
      have o₄ := lup (by omega) okr₄
      obtain ⟨r, hr, okr, semr⟩ := union_ok o₂ o₄
      refine ⟨r, fun ix hix => ?_, okr _ o₂ o₄, (litsLe_op (fun ok => okr ok) ur₂ ur₄).mono (by omega), fun ρ v => ?_⟩
      · have run := run ix hix
        have hr₁ := hr₁ ix hix
        have hr₂ := hr₂ ix hix
        have hr₃ := hr₃ ix hix
        have hr₄ := hr₄ ix hix
        rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
        simp only [eq_top_atom]
        by_cases e : c₂' = .atom "bdd_top"
        · simp only [ite_eq_left e, type] at run ⊢; simp [run, hr₁, hr₂, hr₃, hr₄, hr]
        · simp only [ite_eq_right e, type] at run ⊢; simp [run, hr₁, hr₂, hr₃, hr₄, hr]
      · rw [semr ρ (resp ρ v), semr₂ ρ v, semr₁ ρ v, semr₄ ρ v, semr₃ ρ v, sad ρ v]
        simp only [eval_node, eval_leaf]
        by_cases e : c₂' = .atom "bdd_top"
        · have := snone (by simp [type, e])
          subst this e
          simp only [eval]
          cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k₂, x₂, y₂]) <;>
            cases eval ρ u₂' <;> cases eval ρ d₂ <;> rfl
        · rw [sai (by simp [type, e]) ρ v]
          cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k₂, x₂, y₂]) <;> cases eval ρ c₂' <;>
            cases eval ρ u₂' <;> cases eval ρ d₂ <;> rfl
    · refine plain fun ix hix => ?_
      have run := run ix hix
      rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
      simp only [eq_top_atom]
      by_cases e : c₂' = .atom "bdd_top"
      · simp only [ite_eq_left e, type] at run ⊢; simp [run]
      · simp only [ite_eq_right e, type] at run ⊢; simp [run]

/-- The leaf comparisons of the optimized differences of map types whose literals hold elements of the levels of a
family of classes, whose optimized differences, intersections and unions all climb one level, at the seen sets of the
walks. -/
def LevelOpsC (F : Nat → Term → Prop) (V : Type) (den : Term → V → Prop) (K M : Nat) (S : List (Term × Term)) : Prop :=
  ∀ i, i < M → OptDAt (F i) (F i) (F (i + 1)) V den K S ∧ OptIAt (F i) (F i) (F (i + 1)) V den K S ∧
    OptUAt (F i) (F i) (F (i + 1)) V den K S

theorem LevelOpsC.mono {F : Nat → Term → Prop} {V : Type} {den : Term → V → Prop} {K M M' : Nat}
    {S : List (Term × Term)} (h : LevelOpsC F V den K M S) (le : M' ≤ M) : LevelOpsC F V den K M' S :=
  fun i hi => h i (by omega)

/-- Optimized differences of map types whose literals hold elements of the bottom level of a family of classes, whose
optimized differences, intersections and unions all climb one level: for map types with at most `mx` and `my`
literals, the literals of the difference hold elements of a level `c` and the difference has at most `t` literals, with
`c` and `t` only depending on `mx` and `my`, given the operations of the elements of the levels below `c` at the seen
sets of the walk. -/
theorem opt_map_diff_valC : ∀ mx my : Nat, ∃ c t, ∀ {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}
    (ef : OptBase E V den K) {F : Nat → Term → Prop} (inc : ∀ {i a}, F i a → E a)
    (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
    {x y : Term} (fx : MField (F 0) x) (fy : MField (F 0) y)
    (lx : LitsLe mx x) (ly : LitsLe my y) (S : List (Term × Term))
    (oe : OptSeen (LevelOpsC F V den K c) S "map_difference" (MField (F 0)) (MField (F 0))),
    ∃ w, (∀ n, K ≤ n → Elixir.Module.Types.Descr.«opt_map_difference/3» (D (n + 1)) x y (.map S) = .ok w) ∧
      LitsLe t w ∧
      (kept (.atom "map", w) = Bool.true →
        MField (F c) w ∧ ∀ v, denMF E den w v = (denMF E den x v && !denMF E den y v)) ∧
      (kept (.atom "map", w) = Bool.false → ∀ v, (denMF E den x v && !denMF E den y v) = Bool.false) := by
  intro mx my
  obtain ⟨c₀, t₀, climb⟩ := diff3C_ok my mx
  refine ⟨c₀ + 1, t₀ + (mx + my + 1), fun {E V den K} ef {F} inc mono fT fN {x y} fx fy lx ly S oe => ?_⟩
  have lift : ∀ {i j a}, i ≤ j → F i a → F j a := fun le h => okL_le (ok := F) mono le h
  rcases fy with ⟨k, rfl⟩ | wy
  · exact ⟨.atom "bdd_bot", fun n _ => by unfold Elixir.Module.Types.Descr.«opt_map_difference/3»; rfl,
      litsLe_bot.mono (Nat.zero_le _), fun kw => by simp [kept] at kw, fun _ v => by rw [denMF_top]; simp⟩
  rcases fx with ⟨k₀, rfl⟩ | wx
  · obtain ⟨w, run, k, d, lw⟩ := map_neg_valDU ef (Ein := F 0) (Fr := F (c₀ + 1)) (fun h => lift (Nat.zero_le _) h) inc
      k₀ (Or.inr wy) S
      (fun a b S' pa pb run => ((oe a b S' pa pb run) 0 (by omega)).1.restrict (fun h => h ▸ fT 0) id
        (fun h => lift (by omega) h) (Nat.le_refl _))
    exact ⟨w, fun n hn => run (n + 1) (by omega), (lw my ly).mono (by omega), fun kw => ⟨(k kw).1, fun v => by rw [(k kw).2 v, denMF_top]; simp⟩,
      fun kw v => by rw [d kw v]; simp⟩
  have wxV : Bdd (MLit E) x := wx.mono fun _ => MLit.mono fun _ => inc
  have wyV : Bdd (MLit E) y := wy.mono fun _ => MLit.mono fun _ => inc
  have wxM : Bdd (MLit (F (c₀ + 1))) x := wx.mono fun _ => MLit.mono fun _ h => lift (Nat.zero_le _) h
  have wyM : Bdd (MLit (F (c₀ + 1))) y := wy.mono fun _ => MLit.mono fun _ h => lift (Nat.zero_le _) h
  have nx := not_top_of_ok wxV mlit_not
  have ny := not_top_of_ok wyV mlit_not
  by_cases same : ∃ a b c, x = .tuple #[a, b, c] ∧ compareExact (fuel y x) y x = .eq
  · obtain ⟨a, b, c, rfl, e⟩ := same
    exact ⟨.atom "bdd_bot", fun n _ => opt_map_diff_same ny e, litsLe_bot.mono (Nat.zero_le _), fun kw => by simp [kept] at kw, fun _ v => by
      rw [denMF_exact (Or.inr wxV) (Or.inr wyV) e, Bool.and_not_self]⟩
  have ne : ∀ a b c, x = .tuple #[a, b, c] → compareExact (fuel y x) y x ≠ .eq := fun a b c ex e => same ⟨a, b, c, ex, e⟩
  rcases opt_bdd_seen_map S (.atom "map_difference") x y with seen | ⟨S', ok⟩
  · obtain ⟨w, run, fw, sem⟩ := map_diff_val (den := den) (Or.inr wxV) (Or.inr wyV)
    obtain ⟨w', run', fw', -⟩ := map_diff_val (den := den) (Or.inr wxM) (Or.inr wyM)
    have ew : w' = w := by rw [run] at run'; cases run'; rfl
    rw [ew] at fw'
    obtain ⟨w₂, run₂, keep₂, -⟩ := diff_ok wxV wyV
    have ew₂ : w₂ = w := by rw [map_difference_bdd nx ny, run₂] at run; cases run; rfl
    rw [ew₂] at keep₂
    refine ⟨w, fun n _ => by rw [opt_map_seen nx ny ne seen, run], (litsLe_op (fun ok => keep₂ ok) lx ly).mono (by omega),
      fun _ => ⟨fw', sem⟩, fun kw v => ?_⟩
    rw [← sem v]
    rcases fw with ⟨k', rfl⟩ | ww
    · simp [kept] at kw
    · rw [denMF_bdd ww]; exact drop_bdd ww kw _
  · have ops := oe _ _ S' (Or.inr wx) (Or.inr wy) ok
    obtain ⟨r, hr, okr, ur, semr⟩ := climb (Val := ValM E den) (ok := fun i t => MLit (F i) t) valM_respM
      (fun h => MLit.mono (fun _ h => mono h) h) (fun n => K ≤ n) (fun n => D (n + 1))
      (.function false "Elixir.Module.Types.Descr" "-opt_map_difference/3-fun-0-" 3 #[.map S']) c₀
      (fun i hi a₁ a₂ type ht h₁ h₂ => by
        obtain ⟨od, oi, ou⟩ := ops i (by omega)
        obtain ⟨res, run, cmp⟩ := map_leaf_cmpGU ef (Fin := F i) (Fd := F (i + 1)) (Fu := F (i + 1)) (fun h => mono h)
          (fun h => mono h) (fun h => inc h) (fun h => inc h) (fT i) (fN i) a₁ a₂ type S' od oi ou ht h₁ h₂
        refine ⟨res, fun n hn => ?_, cmp⟩
        rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_map_difference/3-fun-0-/3».pure]
        simpa [Elixir.Module.Types.Descr.«-opt_map_difference/3-fun-0-/4»] using run n hn)
      0 (by omega) y wy ly x wx lx
    have okrE : Bdd (MLit E) r := okr.mono fun _ => MLit.mono fun _ => inc
    have okrM : Bdd (MLit (F (c₀ + 1))) r := okr.mono fun _ => MLit.mono fun _ h => lift (by omega) h
    have sem : ∀ v, denMF E den r v = (denMF E den x v && !denMF E den y v) := fun v => by
      rw [denMF_bdd okrE, denMF_bdd wxV, denMF_bdd wyV, semr _ ⟨v, rfl⟩]
    refine ⟨r, fun n hn => by rw [opt_map_ok nx ny ne ok, hr n hn], ur.mono (by omega), fun _ => ⟨Or.inr okrM, sem⟩, fun kw v => ?_⟩
    rw [← sem v, denMF_bdd okrE]; exact drop_bdd okrE kw _


/-! Optimized differences of nested types whose map fields have literals, one depth more, given leveled operations of
their literal elements: the map fields subtract by `opt_map_diff_valC`, the other fields as without map literals. -/

/-- How many levels the optimized difference of map types with at most `mx` and `my` literals climbs. -/
noncomputable def mapClimb (mx my : Nat) : Nat := (opt_map_diff_valC mx my).choose

/-- How many literals the optimized difference of map types with at most `mx` and `my` literals has at most. -/
noncomputable def mapLitsB (mx my : Nat) : Nat := (opt_map_diff_valC mx my).choose_spec.choose

theorem opt_map_diff_climbU (mx my : Nat) {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}
    (ef : OptBase E V den K) {F : Nat → Term → Prop} (inc : ∀ {i a}, F i a → E a)
    (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
    {x y : Term} (fx : MField (F 0) x) (fy : MField (F 0) y)
    (lx : LitsLe mx x) (ly : LitsLe my y) (S : List (Term × Term))
    (oe : OptSeen (LevelOpsC F V den K (mapClimb mx my)) S "map_difference" (MField (F 0)) (MField (F 0))) :
    ∃ w, (∀ n, K ≤ n → Elixir.Module.Types.Descr.«opt_map_difference/3» (D (n + 1)) x y (.map S) = .ok w) ∧
      LitsLe (mapLitsB mx my) w ∧
      (kept (.atom "map", w) = Bool.true →
        MField (F (mapClimb mx my)) w ∧ ∀ v, denMF E den w v = (denMF E den x v && !denMF E den y v)) ∧
      (kept (.atom "map", w) = Bool.false → ∀ v, (denMF E den x v && !denMF E den y v) = Bool.false) :=
  (opt_map_diff_valC mx my).choose_spec.choose_spec ef inc mono fT fN fx fy lx ly S oe

theorem opt_map_diff_climb (mx my : Nat) {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}
    (ef : OptBase E V den K) {F : Nat → Term → Prop} (inc : ∀ {i a}, F i a → E a)
    (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
    {n : Nat} (hn : K ≤ n) {x y : Term} (fx : MField (F 0) x) (fy : MField (F 0) y)
    (lx : LitsLe mx x) (ly : LitsLe my y) (S : List (Term × Term))
    (oe : OptSeen (LevelOpsC F V den K (mapClimb mx my)) S "map_difference" (MField (F 0)) (MField (F 0))) :
    ∃ w, Elixir.Module.Types.Descr.«opt_map_difference/3» (D (n + 1)) x y (.map S) = .ok w ∧
      LitsLe (mapLitsB mx my) w ∧
      (kept (.atom "map", w) = Bool.true →
        MField (F (mapClimb mx my)) w ∧ ∀ v, denMF E den w v = (denMF E den x v && !denMF E den y v)) ∧
      (kept (.atom "map", w) = Bool.false → ∀ v, (denMF E den x v && !denMF E den y v) = Bool.false) :=
  let ⟨w, run, rest⟩ := opt_map_diff_climbU mx my ef inc mono fT fN fx fy lx ly S oe; ⟨w, run n hn, rest⟩

/-- Every literal of a BDD is a leaf. -/
theorem bdd_leafShape {ok : Term → Prop} {b : Term} (wb : Bdd ok b) :
    Bdd (fun t => ∃ (k : Int) (x y : Term), t = .tuple #[.integer k, x, y]) b := by
  refine Bdd.induction (P := fun _ b => Bdd (fun t => ∃ (k : Int) (x y : Term), t = .tuple #[.integer k, x, y]) b)
    ?_ ?_ ?_ ?_ ok b wb
  · intro _; exact Bdd.top
  · intro _; exact Bdd.bot
  · intro _ k x y _; exact Bdd.leaf_iff.mpr ⟨k, x, y, rfl⟩
  · intro _ h lit c u d leaf _ hc hu hd ic iu id
    exact Bdd.node_iff.mpr ⟨leaf, leaf, (Bdd.and ic hc).mono fun t ht => ⟨ht.1, ht.2.2⟩,
      (Bdd.and iu hu).mono fun t ht => ⟨ht.1, ht.2.2⟩, (Bdd.and id hd).mono fun t ht => ⟨ht.1, ht.2.2⟩⟩

/-- BDDs under the deep invariant with literals in `L` have at most as many literals as `L`. -/
theorem hashD_litsLe {N : Nat} {L : List Term} {ok : Term → Prop} {b : Term} (wb : Bdd ok b)
    (hb : HashD N (· ∈ L) b) : LitsLe L.length b :=
  ⟨L, Nat.le_refl _, (bdd_hashD (bdd_leafShape wb) hb).mono fun t ht => lit_mem ht.1 ht.2⟩

/-- Map fields under the deep invariant with literals in `L`. -/
theorem hashD_mfield_lits {N : Nat} {L : List Term} {E : Term → Prop} {x : Term} (fx : MField E x)
    (hx : HashD N (· ∈ L) x) : LitsLe (L.length + 1) x := by
  rcases fx with ⟨k, rfl⟩ | wx
  · exact (litsLe_leaf _ _ _).mono (by omega)
  · exact (hashD_litsLe wx hx).mono (by omega)

/-- Map fields of a class whose BDDs have at most `n` literals. -/
abbrev MFL (Ein : Term → Prop) (n : Nat) (x : Term) : Prop := MField Ein x ∧ LitsLe n x

/-- Fields whose literals hold elements of `Ein`, with map fields of at most `n` literals. -/
abbrev XFL (Fn Ein : Term → Prop) (n : Nat) : String → Term → Prop := FieldC Fn (TField Ein) (LF Ein) (MFL Ein n)

theorem xfl_up {Fn : Term → Prop} {Ein Ty : Term → Prop} (inty : ∀ {a}, Ein a → Ty a) {n : Nat} {name : String} {x : Term}
    (h : XFL Fn Ein n name x) : FieldC Fn (TField Ty) (LF Ty) (MField Ty) name x :=
  h.monoF id (OField.mono fun _ h => TLit.mono (fun _ h => inty h) h)
    (fun h => h.mono fun _ h => LLit.mono (fun _ h => inty h) h)
    (fun h => OField.mono (fun _ h => MLit.mono (fun _ h => inty h) h) h.1)

theorem xfl_xf {Fn : Term → Prop} {Ein : Term → Prop} {n : Nat} {name : String} {x : Term} (h : XFL Fn Ein n name x) : XF Fn Ein name x :=
  h.monoF id id id (fun h => h.1)

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty Ein : Term → Prop} {exp : Term → Term} {K Ke : Nat}
  (gc : GClass Fn Nd Ty exp K) (ef : OptBase Ty GW (gdw Ty Nd exp) Ke) (hKe : K + 3 ≤ Ke)
  (inty : ∀ {a}, Ein a → Ty a) {F : Nat → Term → Prop} (incF : ∀ {i a}, F i a → Ty a)
  (monoF : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (inF : ∀ {a}, Ein a → F 0 a)
include gc ef hKe inty incF monoF fT fN inF

/-- Optimized differences of fields whose map fields have at most `mx` literals, given the optimized operations of
their literal elements at every seen set, and those of the levels the map differences climb. -/
theorem xfl_opt_diffU {mx : Nat} (oa : ∀ S, OptAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S)
    (ops : ∀ S, LevelOpsC F GW (gdw Ty Nd exp) Ke (mapClimb mx mx) S) {name : String} {x y : Term}
    (fx : XFL Fn Ein mx name x) (fy : XFL Fn Ein mx name y) (S : List (Term × Term)) :
    ∃ w, (∀ m, Ke + 3 ≤ m → Elixir.Module.Types.Descr.«opt_difference/4» (D m) (.atom name) x y (.map S) = .ok w) ∧
      (kept (.atom name, w) = Bool.true → FieldC Fn (TField Ty) (LF Ty) (MField Ty) name w ∧
        (name = "map" → LitsLe (mapLitsB mx mx) w)) ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (keptO name w) p = (dn name (some x) p && !dn name (some y) p) := by
  have hK := gc.hK
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨w, run, k, sem⟩ := fieldC_diff (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega)
      (xfl_up inty fx) (xfl_up inty fy)
    exact ⟨w, fun m _ => by rw [opt_diff4_eq _ (Or.inl rfl), ← run]; rfl, fun kw => ⟨(k kw).1, fun h => absurd h (by decide)⟩,
      sem⟩
  · obtain ⟨w, run, k, sem⟩ := fieldC_diff (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega)
      (xfl_up inty fx) (xfl_up inty fy)
    exact ⟨w, fun m _ => by rw [opt_diff4_eq _ (Or.inr (Or.inl rfl)), ← run]; rfl,
      fun kw => ⟨(k kw).1, fun h => absurd h (by decide)⟩, sem⟩
  · obtain ⟨w, run, k, sem⟩ := fieldC_diff (groupOps gc 1) gc.fn.ops (m := Ke + 3) (by omega)
      (xfl_up inty fx) (xfl_up inty fy)
    exact ⟨w, fun m hm => by
        rw [opt_diff4_eq _ (Or.inr (Or.inr rfl)), ← run]
        obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
        exact fun_diff_congr n (Ke + 1) (gc.fn.ops.funF (fieldC_fun (xfl_up inty fx)))
          (gc.fn.ops.funF (fieldC_fun (xfl_up inty fy))),
      fun kw => ⟨(k kw).1, fun h => absurd h (by decide)⟩, sem⟩
  · have wx := fieldC_list (xfl_up inty fx)
    have wy := fieldC_list (xfl_up inty fy)
    obtain ⟨w, run, fw, sem⟩ := nl_opt_diffU ef inty (P := LLit Ein) id
      (fieldC_list fx) (fieldC_list fy) S (fun _ _ S' _ _ _ => oa S')
    refine ⟨w, fun m hm => run m (by omega), fun _ => ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩))), fun h => absurd h (by decide)⟩,
      fun p ok => ?_⟩
    obtain ⟨v, lv, hv⟩ := ok.2.2.1 rfl
    cases k : kept (.atom "list", w)
    · rw [keptO_false k, dn_none, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv, ← sem v lv,
        dropped_bdd (by rw [kept_name]; exact k) (lf_nz fw), nl_dL_bot]
    · rw [keptO_true k, dn_listL (tyBase gc) fw hv, dn_listL (tyBase gc) wx hv, dn_listL (tyBase gc) wy hv,
        sem v lv]
  · have tx := fieldC_tuple (xfl_up inty fx)
    have ty := fieldC_tuple (xfl_up inty fy)
    obtain ⟨w, run, fw, sem⟩ := opt_tuple_diff_valU ef tx ty
    refine ⟨w, fun m hm => by
        obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        simpa [Elixir.Module.Types.Descr.«opt_difference/4»] using run n (by omega),
      fun _ => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fw⟩)))), fun h => absurd h (by decide)⟩,
      fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.1 rfl
    cases k : kept (.atom "tuple", w)
    · rw [keptO_false k, dn_none, dn_tupleT hv, dn_tupleT hv, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (tfield_nz fw), denTF_bot]
    · rw [keptO_true k, dn_tupleT hv, dn_tupleT hv, dn_tupleT hv, sem]
  · have mx' := fieldC_map fx
    have my' := fieldC_map fy
    have up : ∀ {z}, MField Ein z → MField (F 0) z := fun h => OField.mono (fun _ h => MLit.mono (fun _ h => inF h) h) h
    obtain ⟨w, run, lw, k, d⟩ := opt_map_diff_climbU mx mx ef incF monoF fT fN (up mx'.1)
      (up my'.1) mx'.2 my'.2 S (fun _ _ S' _ _ _ => ops S')
    have down : ∀ {z}, MField (F (mapClimb mx mx)) z → MField Ty z :=
      fun h => OField.mono (fun _ h => MLit.mono (fun _ h => incF h) h) h
    refine ⟨w, fun m hm => by
        obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        simpa [Elixir.Module.Types.Descr.«opt_difference/4»] using run n (by omega),
      fun kw => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, down (k kw).1⟩)))), fun _ => lw⟩, fun p ok => ?_⟩
    obtain ⟨v, hv⟩ := ok.2.2.2.2.1 rfl
    cases kw : kept (.atom "map", w)
    · rw [keptO_false kw, dn_none, dn_mapW hv, dn_mapW hv, d kw v]
    · rw [keptO_true kw, dn_mapW hv, dn_mapW hv, dn_mapW hv, (k kw).2]

/-- Optimized differences of fields whose map fields have at most `mx` literals, given the optimized operations of
their literal elements at every seen set, and those of the levels the map differences climb. -/
theorem xfl_opt_diff {mx : Nat} (oa : ∀ S, OptAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S)
    (ops : ∀ S, LevelOpsC F GW (gdw Ty Nd exp) Ke (mapClimb mx mx) S) {name : String} {x y : Term}
    (fx : XFL Fn Ein mx name x) (fy : XFL Fn Ein mx name y) (S : List (Term × Term)) {m : Nat} (hm : Ke + 3 ≤ m) :
    ∃ w, Elixir.Module.Types.Descr.«opt_difference/4» (D m) (.atom name) x y (.map S) = .ok w ∧
      (kept (.atom name, w) = Bool.true → FieldC Fn (TField Ty) (LF Ty) (MField Ty) name w ∧
        (name = "map" → LitsLe (mapLitsB mx mx) w)) ∧
      ∀ p, PtGr Ty Nd exp name p → dn name (keptO name w) p = (dn name (some x) p && !dn name (some y) p) :=
  let ⟨w, run, rest⟩ := xfl_opt_diffU gc ef hKe inty incF monoF fT fN inF oa ops fx fy S; ⟨w, run m hm, rest⟩

end


/-- Types whose literals hold elements of `Ein` and whose map fields have at most `mx` literals. -/
def XCL (Fn : Term → Prop) (Nd : List Term) (Ein : Term → Prop) (mx : Nat) (x : Term) : Prop :=
  XC Fn Nd Ein x ∧ ∀ M, x = .map M → ∀ z, mapLookup M (.atom "map") = some z → LitsLe mx z

/-- Results whose map fields have at most `t` literals. -/
def MapLits (t : Nat) (c : Term) : Prop := ∀ M, c = .map M → ∀ z, mapLookup M (.atom "map") = some z → LitsLe t z

theorem MapLits.mono {t t' : Nat} {c : Term} (h : MapLits t c) (le : t ≤ t') : MapLits t' c :=
  fun M e z hz => (h M e z hz).mono le

section
variable {Fn : Term → Prop} {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X)
  {Ein : Term → Prop} (e0in : ∀ {a}, E0 Nd L N a → Ein a)
  {Ty : Term → Prop} {K : Nat} (gc : GClass Fn Nd Ty exp K)
include g no mfx e0in gc

/-- Types whose map fields have at most `mx` literals, for `mx` above the literals of the group, unfold to maps whose
map fields have at most `mx` literals. -/
theorem xcl_unfT {mx : Nat} (hmx : L.length + 1 ≤ mx) {a : Term} (ha : XCL Fn Nd Ein mx a) (tya : Ty a) :
    ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧ DescrC Fn (TField Ein) (LF Ein) (MFL Ein mx) A ∧
      (∀ w, gdw Ty Nd exp a w ↔ gdw Ty Nd exp (.map A) w) := by
  obtain ⟨A, uA, sA, eA⟩ := xc_unfT g no mfx gc.ftop e0in gc ha.1 tya
  have lits : ∀ z, mapLookup A (.atom "map") = some z → LitsLe mx z := by
    intro z hz
    have fromOM : ∀ {a'}, OM Nd L N a' → (∀ m, 3 ≤ m → Unf (D m) a' A) → LitsLe mx z := fun {a'} h u => by
      obtain ⟨A', uA', sA', hA'⟩ := om_unf g no mfx h
      obtain rfl := unf_det (uA' 3 (Nat.le_refl _)) (u 3 (Nat.le_refl _))
      exact (hashD_mfield_lits (fieldC_map ((omap_descr sA').fields _ z hz))
        (hashD_mapLookup (hashD_map.mp hA') hz)).mono hmx
    rcases ha.1 with rfl | mn | ⟨M, rfl, -⟩
    · exact fromOM ⟨.atom _, Or.inl rfl⟩ uA
    · exact fromOM ⟨(g.nodes _ mn).2.2.1, Or.inr (Or.inl mn)⟩ uA
    · obtain rfl := unf_det (uA 3 (Nat.le_refl _)) (Or.inr (Or.inl rfl))
      exact ha.2 _ rfl z hz
  refine ⟨A, uA, ⟨sA.keys, fun name z hz => ?_⟩, eA⟩
  rcases sA.fields name z hz with ⟨rfl, b⟩ | ⟨rfl, a⟩ | ⟨rfl, f⟩ | ⟨rfl, l⟩ | ⟨rfl, t⟩ | ⟨rfl, m⟩
  · exact Or.inl ⟨rfl, b⟩
  · exact Or.inr (Or.inl ⟨rfl, a⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, f⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, l⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, t⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, m, lits z hz⟩))))

variable {Ke : Nat} (ef : OptBase Ty GW (gdw Ty Nd exp) Ke) (hKe : K + 3 ≤ Ke) (inty : ∀ {a}, Ein a → Ty a)
  {F : Nat → Term → Prop} (incF : ∀ {i a}, F i a → Ty a) (monoF : ∀ {i a}, F i a → F (i + 1) a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map [])) (inF : ∀ {a}, Ein a → F 0 a)
include ef hKe inty incF monoF fT fN inF

/-- Optimized differences of types whose literals hold elements of `Ein` and whose map fields have at most `mx`
literals, given the optimized operations of the literal elements at every seen set and those of the levels the map
differences climb: their results' map fields have a number of literals that only depends on `mx`. -/
theorem xcl_opt_diff {mx : Nat} (hmx : L.length + 1 ≤ mx) (oa : ∀ S, OptAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S)
    (ops : ∀ S, LevelOpsC F GW (gdw Ty Nd exp) Ke (mapClimb mx mx) S) {a b : Term}
    (ha : XCL Fn Nd Ein mx a) (hb : XCL Fn Nd Ein mx b) (tya : Ty a) (tyb : Ty b)
    (S : List (Term × Term)) {m : Nat} (hm : Ke + 5 ≤ m) :
    ∃ c, ResC Fn Ty c ∧ MapLits (mapLitsB mx mx + mx) c ∧
      Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∧ ¬gdw Ty Nd exp b w := by
  have hK := gc.hK
  have tt := fun (w : GW) => gden_term (E := Ty) (exp := exp) (term_notin gc) w.1
  by_cases tb : b = .atom "term"
  · subst tb
    refine ⟨_, Or.inl gc.ops.none, fun M e z hz => ?_, opt_diff_term_r _ _ _,
      fun w => ⟨fun h => absurd h (gdw_none gc w), fun h => absurd (tt w) h.2⟩⟩
    simp only [Term.map.injEq] at e; subst e; simp [mapLookup] at hz
  by_cases nb : Term.compare (Term.fuel b (.map [])) b (.map []) = .eq
  · have e := xc_ne_none no hb.1 tb nb
    subst e
    exact ⟨a, Or.inl tya, fun M e z hz => (ha.2 M e z hz).mono (by omega), opt_diff_none_r _ tb nb,
      fun w => ⟨fun h => ⟨h, gdw_none gc w⟩, fun h => h.1⟩⟩
  obtain ⟨A, uA, sA, eA⟩ := xcl_unfT g no mfx e0in gc hmx ha tya
  obtain ⟨B, uB, sB, eB⟩ := xcl_unfT g no mfx e0in gc hmx hb tyb
  by_cases nB : B = []
  · subst nB
    have nb' : ∀ w, ¬gdw Ty Nd exp b w := fun w h => gdw_none gc w ((eB w).mp h)
    rw [unf_opt_diff_nil _ (uA m (by omega)) (uB m (by omega)) tb nb sA.static]
    by_cases ta : a = .atom "term"
    · subst ta
      refine ⟨_, Or.inl gc.ops.term, (fun M e => by simp at e : MapLits _ (.atom "term")), by simp,
        fun w => ⟨fun h => ⟨h, nb' w⟩, fun h => h.1⟩⟩
    · refine ⟨.map A, Or.inr ⟨A, rfl, descrX_mono inty (by exact ⟨sA.keys, fun name x hx =>
          xfl_xf (sA.fields name x hx)⟩)⟩, fun M e z hz => ?_, by simp [ta],
        fun w => ⟨fun h => ⟨(eA w).mpr h, nb' w⟩, fun h => (eA w).mp h.1⟩⟩
      simp only [Term.map.injEq] at e; subst e
      exact (fieldC_map (sA.fields _ z hz)).2.mono (by omega)
  obtain ⟨n', rfl⟩ : ∃ n', m = n' + 2 := ⟨m - 2, by omega⟩
  obtain ⟨O, fold, kO, fO, semO⟩ := diff_gen2
    (Fc := fun name w => FieldC Fn (TField Ty) (LF Ty) (MField Ty) name w ∧
      (name = "map" → LitsLe (mapLitsB mx mx + mx) w)) sA.keys
    (fun name x hx => ⟨xfl_up inty (sA.fields name x hx), fun h => by
      subst h; exact (fieldC_map (sA.fields _ x hx)).2.mono (by omega)⟩) n' (optDFn (.map S))
    (fun q x y => Elixir.Module.Types.Descr.«opt_difference/4» (D n') q x y (.map S)) sB.keys
    (fun q x y => by
      rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_difference/3-anonymous-0-/3».pure]
      simp only [Elixir.Module.Types.Descr.«-opt_difference/3-anonymous-0-/4»])
    (fun name x y hx hy => by
      obtain ⟨w, run, k, sem⟩ := xfl_opt_diff gc ef hKe inty incF monoF fT fN inF oa ops (sA.fields name x hx)
        (sB.fields name y hy) S (m := n') (by omega)
      exact ⟨w, run, fun kw => ⟨(k kw).1, fun h => ((k kw).2 h).mono (by omega)⟩, sem⟩)
  refine ⟨.map O, Or.inr ⟨O, rfl, ⟨kO, fun name u hu => (fO name u hu).1⟩⟩, fun M e z hz => ?_, ?_, fun w => ?_⟩
  · simp only [Term.map.injEq] at e; subst e
    exact (fO "map" z hz).2 rfl
  · rw [unf_opt_diff _ (uA _ (by omega)) (uB _ (by omega)) tb nb nB sA.static sB.static]
    simp [Erlang.maps.«fold/3»]
    simpa using fold
  · rw [eA, eB, gdw_map_iff gc, gdw_map_iff gc, gdw_map_iff gc, semO _ _ (gptW _ _ _ w).2.2]
    simp [Bool.and_eq_true]

/-- Optimized differences of types whose literals hold elements of `Ein` and whose map fields have at most `mx`
literals, the same at every call depth. -/
theorem xcl_opt_diffU {mx : Nat} (hmx : L.length + 1 ≤ mx) (oa : ∀ S, OptAt Ein Ein Ty GW (gdw Ty Nd exp) Ke S)
    (ops : ∀ S, LevelOpsC F GW (gdw Ty Nd exp) Ke (mapClimb mx mx) S) {a b : Term}
    (ha : XCL Fn Nd Ein mx a) (hb : XCL Fn Nd Ein mx b) (tya : Ty a) (tyb : Ty b)
    (S : List (Term × Term)) :
    ∃ c, ResC Fn Ty c ∧ MapLits (mapLitsB mx mx + mx) c ∧
      (∀ m, Ke + 5 ≤ m → Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c) ∧
      ∀ w, gdw Ty Nd exp c w ↔ gdw Ty Nd exp a w ∧ ¬gdw Ty Nd exp b w := by
  obtain ⟨c, hc, lc, run₀, sem⟩ := xcl_opt_diff g no mfx e0in gc ef hKe inty incF monoF fT fN inF hmx oa ops ha hb
    tya tyb S (Nat.le_refl _)
  refine ⟨c, hc, lc, fun m hm => ?_, sem⟩
  rw [← run₀]
  have hK := gc.hK
  obtain ⟨A, uA, sA, -⟩ := xcl_unfT g no mfx e0in gc hmx ha tya
  obtain ⟨B, uB, sB, -⟩ := xcl_unfT g no mfx e0in gc hmx hb tyb
  let gf : Term → Term → Term → Term := fun q x y =>
    match Elixir.Module.Types.Descr.«opt_difference/4» (D (Ke + 3)) q x y (.map S) with
    | .ok w => w | .error _ => .nil
  refine unf_diff_congr (K := Ke + 3) uA uB sA.static sB.static (.map S) gf (fun k hk q x y hx hy => ?_)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨name, -, rfl⟩ := sA.keys q (by simp [hx])
  obtain ⟨u, r, -⟩ := xfl_opt_diffU gc ef hKe inty incF monoF fT fN inF oa ops (sA.fields name x hx)
    (sB.fields name y hy) S
  rw [r k hk]
  simp [gf, r (Ke + 3) (Nat.le_refl _)]

end

theorem LevelOpsC.fuel {F : Nat → Term → Prop} {V : Type} {den : Term → V → Prop} {K K' M : Nat}
    {S : List (Term × Term)} (h : LevelOpsC F V den K M S) (le : K ≤ K') : LevelOpsC F V den K' M S :=
  fun i hi => let ⟨d, n, u⟩ := h i hi
    ⟨d.restrict id id id le, n.restrict id id id le, u.restrict id id id le⟩

section
variable {Fn : Term → Prop} {Nd L : List Term} {N K₀ : Nat} {exp : Term → Term} (g : GroupOk Nd L N K₀)
  (no : NodesOk FunTop Nd L N exp)
  (mfx : ∀ n ∈ Nd, exp n = .atom "term" ∨ ∃ X, exp n = .map X ∧ OMap Nd L N X) {c₀ : Nat}
  (fo : FnOk Fn Nd L N exp c₀)

include no in
/-- Hashed types of one depth more hold hashed types of their depth, and their map fields have at most as many
literals as the literals of the group, and one more. -/
theorem tdh_xcl {d : Nat} {a : Term}
    (ha : TDHF Fn Nd L N (d + 1) a) : XCL Fn Nd (TDHF Fn Nd L N d) (L.length + 1) a := by
  refine ⟨?_, fun M e z hz => ?_⟩
  · rcases td_xc ha.1 with h | h | ⟨M, rfl, sM⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨M, rfl, descrX_mono (fun h => h) (descrC_hashD sM ha.2)⟩)
  subst e
  rcases td_xc ha.1 with h | h | ⟨M', e, sM⟩
  · cases h
  · obtain ⟨k, x, S, e⟩ := no.shape _ h; cases e
  · simp only [Term.map.injEq] at e; subst e
    exact hashD_mfield_lits (fieldC_map (sM.fields _ z hz)) (hashD_mapLookup (hashD_map.mp ha.2) hz)

include g no mfx fo

/-- One depth more: optimized differences of the hashed nested types run at every seen set, one depth deeper, given
the optimized operations of their (hashed) literal elements at every seen set, and the optimized operations of the
levels of a family of classes above them, at every seen set, as far as their map differences climb (`mapClimb` of the
bound on the literals of hashed map fields). -/
theorem diff_level_map {d C K K' Ke : Nat} (hC : c₀ ≤ C)
    (gc : GClass Fn Nd (TD Fn Nd L N C) exp K) (gc' : GClass Fn Nd (TD Fn Nd L N (C + 1)) exp K')
    (le : d + 1 ≤ C) {F : Nat → Term → Prop} (incF : ∀ {i a}, F i a → TD Fn Nd L N C a)
    (monoF : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
    (inF : ∀ {a}, TDHF Fn Nd L N d a → F 0 a)
    (oa : ∀ S, OptAt (TDHF Fn Nd L N d) (TDHF Fn Nd L N d) (TD Fn Nd L N C) GW
      (gdw (TD Fn Nd L N C) Nd exp) Ke S)
    (ops : ∀ S, LevelOpsC F GW (gdw (TD Fn Nd L N C) Nd exp) Ke (mapClimb (L.length + 1) (L.length + 1)) S)
    (S : List (Term × Term)) :
    OptDAt (TDHF Fn Nd L N (d + 1)) (TDHF Fn Nd L N (d + 1)) (TD Fn Nd L N (C + 1)) GW
      (gdw (TD Fn Nd L N (C + 1)) Nd exp) (max Ke (K + 15) + 5) S where
  opt_diffU := fun {a b} pa pb => by
    have ef := (fo.ob g no hC gc).mono (Nat.le_max_right Ke (K + 15))
    have oa' := fun S => (oa S).restrict id id id (Nat.le_max_left Ke (K + 15))
    have ops' := fun S => (ops S).fuel (Nat.le_max_left Ke (K + 15))
    have inty : ∀ {a}, TDHF Fn Nd L N d a → TD Fn Nd L N C a := fun h => td_mono (by omega) h.1
    have ty : ∀ {a}, TDHF Fn Nd L N (d + 1) a → TD Fn Nd L N C a := fun h => td_mono le h.1
    obtain ⟨c, hc, -, run, sem⟩ := xcl_opt_diffU g no mfx (Ein := TDHF Fn Nd L N d) (fun h => ⟨e0_td h, (e0_om h).1⟩) gc ef
      (by omega) inty incF monoF fT fN inF (Nat.le_refl _) oa' ops' (tdh_xcl no pa) (tdh_xcl no pb)
      (ty pa) (ty pb) S
    have sub : ∀ {x}, TD Fn Nd L N C x → TD Fn Nd L N (C + 1) x := fun h => Or.inl h
    refine ⟨c, (resc_up gc gc' hc).1, run, fun w => ?_⟩
    rw [(resc_up gc gc' hc).2, sem, gdw_transferA gc gc' sub (ty pa) w, gdw_transferA gc gc' sub (ty pb) w]

end

end Elixir.STTDescrProofsTest.Nest

