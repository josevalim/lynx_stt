module

public import Erlang.program
public import RecOptDiff

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Optimized differences of map types whose literals climb levels: the comparison of two map literals whose fields
hold elements of a class `Fin` answers with differences and intersections whose fields hold elements of a class `Fd`,
and with unions whose fields hold elements of a class `Fu`; with `Fin`, `Fd`, `Fu` the levels `i`, `i + 1`, `i` of a
family of classes, `bdd_difference/3` on map BDDs climbs at most as many levels as the size of its second BDD
(`diff3L_ok`). -/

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

/-- Leveled answers from answers with differences one level up and unions at the same level. -/
theorem CmpOkG.toL {Val : (Term → Bool) → Prop} {ok : Nat → Term → Prop} (mono : ∀ {i t}, ok i t → ok (i + 1) t)
    {i : Nat} {a₁ a₂ type res : Term} (h : CmpOkG Val (ok (i + 1)) (ok i) a₁ a₂ type res) :
    Elixir.STTDescrProofsTest.CmpOkL Val ok i a₁ a₂ type res := by
  rcases h with h | h | ⟨ad, at', rfl, had, hn, hu, s₁, s₂, s₃, s₄⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr (Or.inl ⟨ad, at', rfl, had, ?_, hu, s₁, s₂, s₃, s₄⟩))
    by_cases e : type = .atom "union"
    · exact leafOrBot_mono mono (hu e)
    · exact hn e
  · exact Or.inr (Or.inr (Or.inr h))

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
      CmpOkG (ValM E den) (MLit Fd) (MLit Fu) (.tuple #[.integer k₁, tag, fieldsTerm l]) a₂ type res := by
  have iE : ∀ {a}, Fin a → E a := fun h => dE (inD h)
  have v₁ : ∀ w, valM E den w (.tuple #[.integer k₁, tag, fieldsTerm l]) = Bool.true ↔ MSem den tag l w :=
    valM_leaf ef (FieldsV.mono (fun _ h => iE h) sl) (TagV.mono (fun _ h => iE h) g)
  obtain ⟨c, hc, runc, semc⟩ : ∃ c, Fd c ∧ Elixir.Module.Types.Descr.«field_opt_difference/3» (D m)
      (.tuple #[t₁, boolAtom o₁]) (.tuple #[t₂, boolAtom o₂]) (.map S) = .ok (.tuple #[c, boolAtom (o₁ && !o₂)]) ∧
      ∀ x, FieldSem den (.tuple #[c, boolAtom (o₁ && !o₂)]) x ↔
        FieldSem den (.tuple #[t₁, boolAtom o₁]) x ∧ ¬FieldSem den (.tuple #[t₂, boolAtom o₂]) x := by
    obtain ⟨c, hc, run, sem⟩ := od.opt_diff ht₁ ht₂ hm
    refine ⟨c, hc, ?_, fieldSem_diff sem⟩
    simp only [Elixir.Module.Types.Descr.«field_opt_difference/3», run]
    cases o₁ <;> cases o₂ <;> simp [boolAtom, Lynx.Except.andAlso, Erlang.erlang.«not/1»]
  obtain ⟨e, rune, seme⟩ := field_empty1_val ef (m := m) (by omega) (dE hc) (o₁ && !o₂)
  cases e
  rotate_left
  · refine ⟨.atom "subtype", ?_, Or.inr (Or.inl ⟨rfl, fun ρ ⟨w, ew⟩ h => ?_⟩)⟩
    · rw [Elixir.Module.Types.Descr.«opt_map_leaf_one_key_difference/7».eq_def]
      simp only [runc, rune, Lynx.Except.ok_bind]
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
  · refine ⟨_, ?_, Or.inr (Or.inr (Or.inl ⟨_, .atom "bdd_bot", rfl, ad, fun _ => Or.inl rfl, fun h => by simp at h,
      sad, fun h => by simp at h, fun h => by simp at h, fun _ => rfl⟩))⟩
    rw [Elixir.Module.Types.Descr.«opt_map_leaf_one_key_difference/7».eq_def]
    simp only [runc, rune, runS, leafd, Lynx.Except.ok_bind]
    simp [boolAtom, isMember]
  · obtain ⟨ci, hci, runi, semi⟩ : ∃ c, Fd c ∧ Elixir.Module.Types.Descr.«field_opt_intersection/3» (D m)
        (.tuple #[t₁, boolAtom o₁]) (.tuple #[t₂, boolAtom o₂]) (.map S) = .ok (.tuple #[c, boolAtom (o₁ && o₂)]) ∧
        ∀ x, FieldSem den (.tuple #[c, boolAtom (o₁ && o₂)]) x ↔
          FieldSem den (.tuple #[t₁, boolAtom o₁]) x ∧ FieldSem den (.tuple #[t₂, boolAtom o₂]) x := by
      obtain ⟨c, hc, run, sem⟩ := oi.opt_inter ht₁ ht₂ hm
      refine ⟨c, hc, ?_, fieldSem_meet sem⟩
      simp only [Elixir.Module.Types.Descr.«field_opt_intersection/3», run]
      cases o₁ <;> cases o₂ <;> simp [boolAtom, Lynx.Except.andAlso]
    obtain ⟨ei, runei, semei⟩ := field_empty1_val ef (m := m) (by omega) (dE hci) (o₁ && o₂)
    cases ei
    · obtain ⟨ki, li, runSi, leafi, oki, semli⟩ := store_leafL ef dE (TagV.mono (fun _ h => inD h) g)
        (FieldsV.mono (fun _ h => inD h) sl) a (d := .tuple #[ci, boolAtom (o₁ && o₂)]) ⟨ci, _, rfl, hci⟩
      refine ⟨_, ?_, Or.inr (Or.inr (Or.inl ⟨_, _, rfl, ad, fun _ => Or.inr ⟨ki, _, _, rfl, oki⟩,
        fun h => by simp at h, sad, fun _ ρ hρ => ?_, fun h => by simp at h, fun h => by simp at h⟩))⟩
      · rw [Elixir.Module.Types.Descr.«opt_map_leaf_one_key_difference/7».eq_def]
        simp only [runc, rune, runS, leafd, runi, runei, runSi, leafi, Lynx.Except.ok_bind]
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
    · refine ⟨_, ?_, Or.inr (Or.inr (Or.inl ⟨_, .atom "bdd_bot", rfl, ad, fun _ => Or.inl rfl,
        fun h => by simp at h, sad, fun _ ρ hρ => ?_, fun h => by simp at h, fun h => by simp at h⟩))⟩
      · rw [Elixir.Module.Types.Descr.«opt_map_leaf_one_key_difference/7».eq_def]
        simp only [runc, rune, runS, leafd, runi, runei, Lynx.Except.ok_bind]
        simp [boolAtom, isMember]
      · obtain ⟨w, rfl⟩ := hρ
        symm
        apply Bool.eq_false_iff.mpr
        intro h
        rw [Bool.and_eq_true, v₁] at h
        obtain ⟨h₁, h₂⟩ := h
        have f₁ := ((split w).mp h₁).2
        exact (semei.mp rfl) (w (.atom a)) ((semi (w (.atom a))).mpr ⟨f₁, (rel w h₁).mp h₂⟩)
  · obtain ⟨cu, hcu, runu, semu⟩ := field_opt_union_valU (m := m) (o₁ := o₁) (o₂ := o₂) (by omega) rfl rfl ht₁ ht₂ S
      ou
    obtain ⟨ku, lu, runSu, leafu, oku, semlu⟩ := store_leafL ef uE (TagV.mono (fun _ h => inU h) g)
      (FieldsV.mono (fun _ h => inU h) sl) a (d := .tuple #[cu, boolAtom (o₁ || o₂)]) ⟨cu, _, rfl, hcu⟩
    refine ⟨_, ?_, Or.inr (Or.inr (Or.inl ⟨_, _, rfl, ad, fun h => absurd rfl h, fun _ => Or.inr ⟨ku, _, _, rfl, oku⟩,
      sad, fun h => by simp at h, fun _ ρ hρ => ?_, fun h => by simp at h⟩))⟩
    · rw [Elixir.Module.Types.Descr.«opt_map_leaf_one_key_difference/7».eq_def]
      simp only [runc, rune, runS, leafd, runu, runSu, leafu, Lynx.Except.ok_bind]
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

/-- `opt_map_leaf_difference/4` compares map literals soundly, with the fields of the answers in the classes of the
field operations' results. -/
theorem map_leaf_cmpG (fT : Fin (.atom "term")) (fN : Fin (.map [])) {m : Nat} (hm : K ≤ m) (a₁ a₂ type : Term)
    (S : List (Term × Term)) (od : OptDAt Fin Fin Fd V den K S) (oi : OptIAt Fin Fin Fd V den K S)
    (ou : OptUAt Fin Fin Fu V den K S) (ht : TypeOk type) (h₁ : MLit Fin a₁) (h₂ : MLit Fin a₂) :
    ∃ res, Elixir.Module.Types.Descr.«opt_map_leaf_difference/4» (D m) a₁ a₂ type (.map S) = .ok res ∧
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
        refine ⟨.atom "none", ?_, Or.inr (Or.inr (Or.inr rfl))⟩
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
        · refine ⟨.atom "disjoint", ?_, Or.inl ⟨rfl, fun ρ ⟨w, e⟩ => ?_⟩⟩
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
        · refine ⟨.atom "subtype", ?_, Or.inr (Or.inl ⟨rfl, fun ρ ⟨w, e⟩ h => ?_⟩)⟩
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
        obtain ⟨bd, rund, soundd⟩ := field_disj_bool ef hm (f₁ := tagField (fieldsTerm dl))
          ⟨_, Bool.true, rfl, iE _ hu₁⟩ ⟨u₂, o₂, rfl, iE _ hu₂⟩
        have ne : ∀ s, Erlang.erlang.«==/2» (fieldsTerm dl) (.atom s) = .ok (.atom "false") := fun s => by
          simp [Erlang.erlang.«==/2», fieldsTerm_ne_atom, Term.false]
        cases bd
        · obtain ⟨res, run, cmp⟩ := one_key_valG ef inD inU dE uE hm gd s₁ (k₁ := k₁) (o₁ := Bool.true)
            (.tuple #[.integer k₂, .atom "open", fieldsTerm [(.atom b, .tuple #[u₂, boolAtom o₂])]]) hu₁ hu₂ split
            type S od oi ou (by rcases tyc with h | h <;> simp [h]) (fun w _ => rel₂ w) (fun h => absurd h nu)
          refine ⟨res, ?_, cmp⟩
          rw [Elixir.Module.Types.Descr.«opt_map_leaf_difference/4».eq_def]
          simp only [e2]
          simp [tagField, boolAtom] at run rund
          rcases tyc with rfl | rfl <;>
            simp [Erlang.erlang.«/=/2», fnd, ne, Lynx.Except.andAlso, key_tag_field gd, tagField,
              rund, boolAtom, run]
        · refine ⟨.atom "disjoint", ?_, Or.inl ⟨rfl, fun ρ ⟨w, e⟩ => ?_⟩⟩
          · rw [Elixir.Module.Types.Descr.«opt_map_leaf_difference/4».eq_def]
            simp only [e2]
            simp [tagField, boolAtom] at rund
            rcases tyc with rfl | rfl <;>
              simp [Erlang.erlang.«/=/2», fnd, ne, Lynx.Except.andAlso, key_tag_field gd, tagField,
                rund, boolAtom]
          · subst e
            apply Bool.eq_false_iff.mpr
            intro h
            rw [Bool.and_eq_true, v₁, rel₂, split] at h
            exact soundd rfl _ h.1.2 h.2
    | some f₁ =>
      rw [hl] at fnd
      obtain ⟨u₁, o₁, ef₁, hu₁⟩ := lookup_fieldValue s₁ hl
      subst ef₁
      obtain ⟨bd, rund, soundd⟩ := field_disj_bool ef hm ⟨u₁, o₁, rfl, iE _ hu₁⟩ ⟨u₂, o₂, rfl, iE _ hu₂⟩
      cases bd
      · obtain ⟨res, run, cmp⟩ := one_key_valG ef inD inU dE uE hm g₁ s₁ (k₁ := k₁)
          (.tuple #[.integer k₂, .atom "open", fieldsTerm [(.atom b, .tuple #[u₂, boolAtom o₂])]]) hu₁ hu₂
          (msem_split hl) type S od oi ou
          (by rcases tyc with h | h <;> simp [h]) (fun w _ => rel₂ w) (fun h => absurd h nu)
        refine ⟨res, ?_, cmp⟩
        rw [Elixir.Module.Types.Descr.«opt_map_leaf_difference/4».eq_def]
        simp only [e2]
        simp only [boolAtom] at run rund
        rcases g₁ with rfl | rfl | ⟨dl, rfl, -⟩ <;> rcases tyc with rfl | rfl <;>
          simp [Erlang.erlang.«/=/2», fnd, Erlang.erlang.«==/2», Lynx.Except.andAlso,
            Erlang.erlang.«not/1», rund, boolAtom, run, fieldsTerm_ne_atom]
      · refine ⟨.atom "disjoint", ?_, Or.inl ⟨rfl, fun ρ ⟨w, e⟩ => ?_⟩⟩
        · rw [Elixir.Module.Types.Descr.«opt_map_leaf_difference/4».eq_def]
          simp only [e2]
          simp only [boolAtom] at rund
          rcases g₁ with rfl | rfl | ⟨dl, rfl, -⟩ <;> rcases tyc with rfl | rfl <;>
            simp [Erlang.erlang.«/=/2», fnd, Erlang.erlang.«==/2», Lynx.Except.andAlso,
              Erlang.erlang.«not/1», rund, boolAtom, fieldsTerm_ne_atom]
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
    · have hs : Elixir.Module.Types.Descr.«opt_map_difference_strategy/4» (D m) (fieldsTerm l₁) (fieldsTerm l₂) t₁ t₂ =
          .ok (.atom "none") := by
        rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/4».eq_def]
        simp [atoms_guard g₁ g₂ atoms]
      exact ⟨_, leaf_diff_general h hs (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), Or.inr (Or.inr (Or.inr rfl))⟩
    obtain ⟨t₁, t₂, rfl, rfl⟩ := Classical.not_not.mp atoms
    have g₁' := g₁.of_atom
    have g₂' := g₂.of_atom
    obtain ⟨st, hs, dres⟩ := dstrat_val ef hm g₁' g₂' (FieldsV.mono iE s₁) (FieldsV.mono iE s₂)
    rcases dres with ⟨rfl, s, hd⟩ | ⟨a, p₁, p₂, rfl, et, -, -, la₁, la₂, eqv⟩ | ⟨rfl, sub⟩ | rfl
    · refine ⟨_, leaf_diff_general h hs (Or.inl ⟨rfl, rfl⟩), Or.inl ⟨rfl, fun ρ ⟨w, e⟩ => ?_⟩⟩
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
      obtain ⟨res, run, cmp⟩ := one_key_valG ef inD inU dE uE hm g₁ s₁ (k₁ := k₁) _ hu₁ hu₂ (msem_split la₁) type S
        od oi ou ht (fun w hw => by rw [full w, msem_split la₁] at *; exact ⟨fun h => h.2, fun h => ⟨hw.1, h⟩⟩)
        (fun _ => full)
      exact ⟨res, leaf_diff_general h hs (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, run⟩))), cmp⟩
    · refine ⟨_, leaf_diff_general h hs (Or.inr (Or.inl ⟨rfl, rfl⟩)), Or.inr (Or.inl ⟨rfl, fun ρ ⟨w, e⟩ hh => ?_⟩)⟩
      subst e
      rw [v₁] at hh
      rw [v₂]
      obtain ⟨v₀⟩ := ef.inhabited
      exact msem_of_atoms v₀ (fun s o => sub s o) hh
    · exact ⟨_, leaf_diff_general h hs (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), Or.inr (Or.inr (Or.inr rfl))⟩

end

section
variable {E Ein Fr : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

/-- Optimized negations of map types, with the fields of the negated literals in the class of the optimized
differences of the top type and the literals' fields. -/
theorem map_neg_valD (ef : OptBase E V den K) (inR : ∀ {a}, Ein a → Fr a) (rE : ∀ {a}, Fr a → E a) (k₀ : Int)
    {m : Nat} (hm : K + 1 ≤ m) {x : Term} (fx : MField Ein x) (S : List (Term × Term))
    (oe : OptSeen (fun S' => OptDAt (· = .atom "term") Ein Fr V den K S') S "map_difference" (MField Ein)
      (MField Ein)) :
    ∃ w, Elixir.Module.Types.Descr.«opt_map_difference/3» (D m) (.tuple #[.integer k₀, .atom "open", .nil]) x (.map S) = .ok w ∧
      (kept (.atom "map", w) = Bool.true → MField Fr w ∧ ∀ v, denMF E den w v = !denMF E den x v) ∧
      (kept (.atom "map", w) = Bool.false → ∀ v, denMF E den x v = Bool.true) := by
  have inc : ∀ {a}, Ein a → E a := fun h => rE (inR h)
  rcases fx with ⟨k, rfl⟩ | wx
  · exact ⟨.atom "bdd_bot", by unfold Elixir.Module.Types.Descr.«opt_map_difference/3»; rfl,
      fun k => by simp [kept] at k, fun _ v => denMF_top (E := E) (den := den) _ v⟩
  have wE : Bdd (MLit E) x := wx.mono fun _ => MLit.mono fun _ => inc
  have wR : Bdd (MLit Fr) x := wx.mono fun _ => MLit.mono fun _ => inR
  -- plain negations
  have plain : ∀ (arr : Array Term), x = .tuple arr →
      (∀ k key f, x ≠ .tuple #[k, .atom "open", .cons (.tuple #[key, f]) .nil]) →
      ∃ w, Elixir.Module.Types.Descr.«opt_map_difference/3» (D m) (.tuple #[.integer k₀, .atom "open", .nil]) x (.map S) = .ok w ∧
        (kept (.atom "map", w) = Bool.true → MField Fr w ∧ ∀ v, denMF E den w v = !denMF E den x v) ∧
        (kept (.atom "map", w) = Bool.false → ∀ v, denMF E den x v = Bool.true) := by
    intro arr hx none
    obtain ⟨w, run, keep, sem, nl⟩ := neg_okN wE
    have ww := keep _ wE
    refine ⟨w, by rw [opt_neg_plainK k₀ (D m) _ arr hx (not_top_of_ok wE mlit_not) none, run],
      fun _ => ⟨Or.inr (keep _ wR), fun v => by rw [denMF_bdd ww, denMF_bdd wE, sem _ (valM_resp v)]⟩, fun kw v => ?_⟩
    rw [denMF_bdd wE]
    exact neg_drop (sem _ (valM_resp v)) (drop_bdd ww kw _)
  rcases wx.shape with rfl | rfl | ⟨k, a, b, rfl⟩ | ⟨h, lit, c, u, d, rfl⟩
  · refine ⟨.atom "bdd_bot", ?_, fun k => by simp [kept] at k, fun _ v => by simp [denMF_bdd wE]⟩
    rcases opt_bdd_seen_map S (.atom "map_difference") (.tuple #[.integer k₀, .atom "open", .nil]) (.atom "bdd_top") with seen | ⟨S', ok⟩
    · unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
      simp [seen, Elixir.Module.Types.Descr.«map_difference/2», Elixir.Module.Types.Descr.«bdd_difference/2»,
        Erlang.erlang.«=:=/2»]
    · unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
      simp [ok]
      unfold Elixir.Module.Types.Descr.«bdd_difference/3»
      simp [Elixir.Module.Types.Descr.«bdd_difference/2», Erlang.erlang.«=:=/2»]
  · refine ⟨(.tuple #[.integer k₀, .atom "open", .nil]), ?_, fun _ => ⟨Or.inl ⟨_, rfl⟩, fun v => by simp [denMF_top, denMF_bdd wE]⟩,
      fun k => by simp [kept] at k⟩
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
        refine ⟨w, ?_, fun _ => ⟨Or.inr (keep _ wR), fun v => by
          rw [denMF_bdd ww, denMF_bdd wE, sem _ (valM_resp v)]⟩, fun kw v => ?_⟩
        · unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
          simp only [fieldsTerm, List.map, Term.list] at seen ⊢
          simp only [leaf_guard, cons_ne_top3, ite_false]
          simp [seen]
          exact (map_difference_neg (not_top_of_ok wE mlit_not) _ rfl).trans run
        · rw [denMF_bdd wE]
          exact neg_drop (sem _ (valM_resp v)) (drop_bdd ww kw _)
      · obtain ⟨c, hc, runc, semc'⟩ := (oe _ _ S' (Or.inl ⟨_, rfl⟩) (Or.inr wx) ok).opt_diff rfl ht
          (show K ≤ m by omega)
        have semc : ∀ v, den c v ↔ ¬den t v := fun v => by simp [semc' v, ef.den_term]
        have fd : Elixir.Module.Types.Descr.«field_opt_difference/3» (D m) (.tuple #[.atom "term", .atom "true"])
            (.tuple #[t, boolAtom o]) (.map S') = .ok (.tuple #[c, boolAtom (!o)]) := by
          simp only [Elixir.Module.Types.Descr.«field_opt_difference/3», runc]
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
          refine ⟨_, ?_, fun _ => ⟨leafNeg, leafSem⟩, fun kw => by simp [kept] at kw⟩
          unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
          simp only [fieldsTerm, List.map, Term.list] at ok leaf ⊢
          simp only [leaf_guard, cons_ne_top3, ite_false]
          simp [ok, fd, Elixir.Module.Types.Descr.«field_empty?/1», Elixir.Module.Types.Descr.«map_key_tag_to_field/1», boolAtom, isMember, leaf]
        · obtain ⟨b, runb, semb⟩ := ef.empty1 (show K ≤ m by omega) (rE hc)
          simp only [boolAtom, Bool.not_true, ite_true, Bool.false_eq_true, ite_false] at ok leaf fd
          cases b
          · refine ⟨_, ?_, fun _ => ⟨leafNeg, leafSem⟩, fun kw => by simp [kept] at kw⟩
            unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
            simp only [fieldsTerm, List.map, Term.list] at ok leaf ⊢
            simp only [leaf_guard, cons_ne_top3, ite_false]
            simp [ok, fd, Elixir.Module.Types.Descr.«field_empty?/1», Elixir.Module.Types.Descr.«map_key_tag_to_field/1», boolAtom, isMember, leaf,
              runb]
          · refine ⟨.atom "bdd_bot", ?_, fun kw => by simp [kept] at kw, fun _ v => ?_⟩
            · unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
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

/-- The leaf comparisons of the optimized differences of map types whose literals hold elements of the levels of a
family of classes, whose optimized differences and intersections climb one level and whose optimized unions stay at
their level, at the seen sets of the walks. -/
def LevelOps (F : Nat → Term → Prop) (V : Type) (den : Term → V → Prop) (K M : Nat) (S : List (Term × Term)) : Prop :=
  ∀ i, i < M → OptDAt (F i) (F i) (F (i + 1)) V den K S ∧ OptIAt (F i) (F i) (F (i + 1)) V den K S ∧
    OptUAt (F i) (F i) (F i) V den K S

/-- Optimized differences of map types whose literals hold elements of the bottom level of a family of classes: the
literals of the difference hold elements of the level `M`, for a second map type of size at most `M`, when the
optimized differences and intersections of the elements of each level below `M` give elements one level up and their
optimized unions elements of the same level, at the seen sets of the walk. -/
theorem opt_map_diff_valL (ef : OptBase E V den K) {F : Nat → Term → Prop} (inc : ∀ {i a}, F i a → E a)
    (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
    {M n : Nat} (hM : 1 ≤ M) (hn : K ≤ n) {x y : Term} (fx : MField (F 0) x) (fy : MField (F 0) y)
    (sy : sizeOf y ≤ M) (S : List (Term × Term))
    (oe : OptSeen (LevelOps F V den K M) S "map_difference" (MField (F 0)) (MField (F 0))) :
    ∃ w, Elixir.Module.Types.Descr.«opt_map_difference/3» (D (n + 1)) x y (.map S) = .ok w ∧
      (kept (.atom "map", w) = Bool.true →
        MField (F M) w ∧ ∀ v, denMF E den w v = (denMF E den x v && !denMF E den y v)) ∧
      (kept (.atom "map", w) = Bool.false → ∀ v, (denMF E den x v && !denMF E den y v) = Bool.false) := by
  have lift : ∀ {i j a}, i ≤ j → F i a → F j a := fun le h => okL_le (ok := F) mono le h
  rcases fy with ⟨k, rfl⟩ | wy
  · exact ⟨.atom "bdd_bot", by unfold Elixir.Module.Types.Descr.«opt_map_difference/3»; rfl,
      fun kw => by simp [kept] at kw, fun _ v => by rw [denMF_top]; simp⟩
  rcases fx with ⟨k₀, rfl⟩ | wx
  · obtain ⟨w, run, k, d⟩ := map_neg_valD ef (Ein := F 0) (Fr := F M) (fun h => lift (Nat.zero_le _) h) inc k₀
      (m := n + 1) (by omega) (Or.inr wy) S
      (fun a b S' pa pb run => ((oe a b S' pa pb run) 0 (by omega)).1.restrict (fun h => h ▸ fT 0) id
        (fun h => lift hM h) (Nat.le_refl _))
    exact ⟨w, run, fun kw => ⟨(k kw).1, fun v => by rw [(k kw).2 v, denMF_top]; simp⟩,
      fun kw v => by rw [d kw v]; simp⟩
  have wxV : Bdd (MLit E) x := wx.mono fun _ => MLit.mono fun _ => inc
  have wyV : Bdd (MLit E) y := wy.mono fun _ => MLit.mono fun _ => inc
  have wxM : Bdd (MLit (F M)) x := wx.mono fun _ => MLit.mono fun _ h => lift (Nat.zero_le _) h
  have wyM : Bdd (MLit (F M)) y := wy.mono fun _ => MLit.mono fun _ h => lift (Nat.zero_le _) h
  have nx := not_top_of_ok wxV mlit_not
  have ny := not_top_of_ok wyV mlit_not
  by_cases same : ∃ a b c, x = .tuple #[a, b, c] ∧ compareExact (fuel y x) y x = .eq
  · obtain ⟨a, b, c, rfl, e⟩ := same
    exact ⟨_, opt_map_diff_same ny e, fun kw => by simp [kept] at kw, fun _ v => by
      rw [denMF_exact (Or.inr wxV) (Or.inr wyV) e, Bool.and_not_self]⟩
  have ne : ∀ a b c, x = .tuple #[a, b, c] → compareExact (fuel y x) y x ≠ .eq := fun a b c ex e => same ⟨a, b, c, ex, e⟩
  rcases opt_bdd_seen_map S (.atom "map_difference") x y with seen | ⟨S', ok⟩
  · obtain ⟨w, run, fw, sem⟩ := map_diff_val (den := den) (Or.inr wxV) (Or.inr wyV)
    obtain ⟨w', run', fw', -⟩ := map_diff_val (den := den) (Or.inr wxM) (Or.inr wyM)
    have ew : w' = w := by rw [run] at run'; cases run'; rfl
    rw [ew] at fw'
    refine ⟨w, by rw [opt_map_seen nx ny ne seen, run], fun _ => ⟨fw', sem⟩, fun kw v => ?_⟩
    rw [← sem v]
    rcases fw with ⟨k', rfl⟩ | ww
    · simp [kept] at kw
    · rw [denMF_bdd ww]; exact drop_bdd ww kw _
  · have ops := oe _ _ S' (Or.inr wx) (Or.inr wy) ok
    obtain ⟨r, hr, okr, semr⟩ := diff3L_ok (Val := ValM E den) (ok := fun i t => MLit (F i) t) (M := M)
      (d := D (n + 1)) (cmp := .function false "Elixir.Module.Types.Descr" "-opt_map_difference/3-fun-0-" 3 #[.map S'])
      valM_respM (fun h => MLit.mono (fun _ h => mono h) h)
      (fun i hi a₁ a₂ type ht h₁ h₂ => by
        obtain ⟨od, oi, ou⟩ := ops i hi
        obtain ⟨res, run, cmp⟩ := map_leaf_cmpG ef (Fin := F i) (Fd := F (i + 1)) (Fu := F i) (fun h => mono h) id
          (fun h => inc h) (fun h => inc h) (fT i) (fN i) (m := n) hn a₁ a₂ type S' od oi ou ht h₁ h₂
        refine ⟨res, ?_, CmpOkG.toL (ok := fun i t => MLit (F i) t) (fun h => MLit.mono (fun _ h => mono h) h) cmp⟩
        rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_map_difference/3-fun-0-/3».pure]
        simpa [Elixir.Module.Types.Descr.«-opt_map_difference/3-fun-0-/4»] using run)
      _ y wy 0 (by omega) (fun _ h => h) x wx
    have okrE : Bdd (MLit E) r := okr.mono fun _ => MLit.mono fun _ => inc
    have okrM : Bdd (MLit (F M)) r := okr.mono fun _ => MLit.mono fun _ h => lift (by omega) h
    have sem : ∀ v, denMF E den r v = (denMF E den x v && !denMF E den y v) := fun v => by
      rw [denMF_bdd okrE, denMF_bdd wxV, denMF_bdd wyV, semr _ ⟨v, rfl⟩]
    refine ⟨r, by rw [opt_map_ok nx ny ne ok, hr], fun _ => ⟨Or.inr okrM, sem⟩, fun kw v => ?_⟩
    rw [← sem v, denMF_bdd okrE]; exact drop_bdd okrE kw _

end

end Elixir.STTDescrProofsTest.Nest

