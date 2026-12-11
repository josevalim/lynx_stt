module

public import Erlang.program
public import RecGroupKeyGrad

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Putting at any static key type into the static map types of a recursive group: the element steps of
`map_update_box/6` and `map_update_widen/3` (`MapPutDomain`) over leveled classes. Every optimized operation climbs
one class of a family `F`, whose values are given by a semantic class `Ty` above all of them.

* `LB E Ty`: a class `E` inside a semantic class `Ty` with the facts of `OptBase`, holding `term()` and `none()`;
  `LC E E' Ty`: the optimized operations of `E` give elements of `E'`. Their projections have the names of the `LEF`
  ones, so the phase-1 proofs port with the class of each result named.
* `update_field_forceC`, `get_domain1L`, `replace_domainB`, `replace_domain_anyB`, `box_domainsL`: the tag of the box.
-/

/-- A class `E` inside a semantic class `Ty`, with the facts of `OptBase` of `Ty`. -/
structure LB (E Ty : Term → Prop) (V : Type) (den : Term → V → Prop) (K : Nat) : Prop where
  ob : OptBase Ty V den K
  up : ∀ {a}, E a → Ty a
  term : E (.atom "term")
  none : E (.map [])

/-- Optimized operations of `E` giving elements of `E'`. -/
structure LC (E E' Ty : Term → Prop) (V : Type) (den : Term → V → Prop) (K : Nat) : Prop where
  lb : LB E Ty V den K
  lb' : LB E' Ty V den K
  inc : ∀ {a}, E a → E' a
  opt : ∀ S, OptAt E E E' V den K S

section
variable {E E' Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

theorem LB.den_term (ef : LB E Ty V den K) (v : V) : den (.atom "term") v := ef.ob.den_term v
theorem LB.den_none (ef : LB E Ty V den K) (v : V) : ¬den (.map []) v := ef.ob.den_none v
theorem LB.resp (ef : LB E Ty V den K) {e e' : Term} {v : V} (he : E e) (he' : E e')
    (c : compare (fuel e e') e e' = .eq) (d : den e' v) : den e v := ef.ob.resp (ef.up he) (ef.up he') c d
theorem LB.empty1 (ef : LB E Ty V den K) {m : Nat} (hm : K ≤ m) {c : Term} (hc : E c) :
    ∃ b : Bool, Elixir.Module.Types.Descr.«empty?/1» (D m) c = .ok (boolAtom b) ∧ (b = Bool.true ↔ ∀ v, ¬den c v) :=
  ef.ob.empty1 hm (ef.up hc)
theorem LB.sub (ef : LB E Ty V den K) {a b : Term} (ha : E a) (hb : E b) : ∃ s : Bool,
    (∀ m, K ≤ m → Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (boolAtom s)) ∧
    (s = Bool.true → ∀ v, den a v → den b v) := ef.ob.sub (ef.up ha) (ef.up hb)
theorem LB.mono (ef : LB E Ty V den K) {E₂ : Term → Prop} (h : ∀ {a}, E₂ a → E a) (t : E₂ (.atom "term"))
    (n : E₂ (.map [])) : LB E₂ Ty V den K := ⟨ef.ob, fun ha => ef.up (h ha), t, n⟩

theorem LC.term (ef : LC E E' Ty V den K) : E (.atom "term") := ef.lb.term
theorem LC.none (ef : LC E E' Ty V den K) : E (.map []) := ef.lb.none
theorem LC.den_term (ef : LC E E' Ty V den K) (v : V) : den (.atom "term") v := ef.lb.den_term v
theorem LC.den_none (ef : LC E E' Ty V den K) (v : V) : ¬den (.map []) v := ef.lb.den_none v
theorem LC.empty1 (ef : LC E E' Ty V den K) {m : Nat} (hm : K ≤ m) {c : Term} (hc : E c) :
    ∃ b : Bool, Elixir.Module.Types.Descr.«empty?/1» (D m) c = .ok (boolAtom b) ∧ (b = Bool.true ↔ ∀ v, ¬den c v) :=
  ef.lb.empty1 hm hc
theorem LC.optAt (ef : LC E E' Ty V den K) (S : List (Term × Term)) : OptAt E E E' V den K S := ef.opt S
theorem LC.opt_union (ef : LC E E' Ty V den K) {a b : Term} (S : List (Term × Term)) {m : Nat} (ha : E a) (hb : E b)
    (hm : K ≤ m) : ∃ c, E' c ∧
    Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map S) = .ok c ∧ ∀ v, den c v ↔ den a v ∨ den b v :=
  (ef.opt S).opt_union ha hb hm
theorem LC.opt_diff (ef : LC E E' Ty V den K) {a b : Term} (S : List (Term × Term)) {m : Nat} (ha : E a) (hb : E b)
    (hm : K ≤ m) : ∃ c, E' c ∧
    Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c ∧ ∀ v, den c v ↔ den a v ∧ ¬den b v :=
  (ef.opt S).opt_diff ha hb hm

end

/-! The leveled family as classes with climbing operations. -/

section
variable {Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S)

include obT sub fT fN in
theorem lbF (i : Nat) : LB (F i) Ty V den K := ⟨obT, sub, fT i, fN i⟩

include obT mono sub fT fN ops in
theorem lcF {i : Nat} (hi : i < M) : LC (F i) (F (i + 1)) Ty V den K :=
  ⟨lbF obT sub fT fN i, lbF obT sub fT fN (i + 1), fun h => mono h, fun S => ops S i hi⟩

include obT mono sub fT fN ops in
/-- Climbing from a level to a higher one. -/
theorem lcF_le {i j : Nat} (hij : i < j) (hj : j ≤ M) : LC (F i) (F j) Ty V den K :=
  ⟨lbF obT sub fT fN i, lbF obT sub fT fN j, fun h => lvl_le mono (by omega) h,
    fun S => (ops S i (by omega)).restrict id id (fun h => lvl_le mono (by omega) h) (Nat.le_refl _)⟩

end

/-! `map_update_present?/3` and `map_update_field/2` over the classes. -/

section
variable {E E' Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

theorem present_anyB (ef : LB E Ty V den K) {m : Nat} (hm : K ≤ m) (c : Term) (md : String)
    (hmd : md = "force" ∨ md = "reject") (dnf : Term) (ups : List Term)
    (hu : ∀ p ∈ ups, ∃ o n, p = .tuple #[o, n] ∧ E n) :
    ∃ b : Bool, Elixir.Module.Types.Descr.«map_update_present?/3» (D (m + 1)) (.tuple #[c, .atom md]) dnf
        (Term.list ups) = .ok (boolAtom b) ∧ (b = Bool.true ↔ ∃ p ∈ ups, ∃ o n, p = .tuple #[o, n] ∧ ∃ x, den n x) := by
  obtain ⟨b, rb, sb⟩ := any_sem (m := m + 1) "Elixir.Module.Types.Descr" "-map_update_present?/3-fun-5-" #[]
    (fun p => ∃ o n, p = .tuple #[o, n] ∧ ∃ x, den n x) ups (fun p mp => by
      obtain ⟨o, n, rfl, hn⟩ := hu p mp
      obtain ⟨e, re, se⟩ := ef.empty1 (m := m) hm hn
      refine ⟨!e, ?_, ?_⟩
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_present?/3-fun-5-/1».pure]
        cases e <;> simp [Elixir.Module.Types.Descr.«-map_update_present?/3-fun-5-/1», re, Erlang.erlang.«not/1»,
          boolAtom]
      · constructor
        · intro h
          cases e
          · exact ⟨o, n, rfl, Classical.byContradiction fun nx => by
              have := se.mpr fun y hy => nx ⟨y, hy⟩; cases this⟩
          · cases h
        · rintro ⟨o', n', e', x, hx⟩
          obtain ⟨-, rfl⟩ : o' = o ∧ n' = n := by simp at e'; exact ⟨e'.1.symm, e'.2.symm⟩
          cases e
          · rfl
          · exact absurd hx (se.mp rfl x))
  refine ⟨b, ?_, sb⟩
  rcases hmd with rfl | rfl <;> simpa [Elixir.Module.Types.Descr.«map_update_present?/3»] using rb

/-- `map_update_field/2` forcing a constant: the value, when the old field holds a value or may be absent. -/
theorem update_field_forceC (ef : LC E E' Ty V den K) {m : Nat} (hm : K ≤ m) {v : Term} (hv : E v) {old : Term}
    (ho : FieldValue E old) :
    ∃ F, Elixir.Module.Types.Descr.«map_update_field/2» (D m) old (forceOp v) = .ok F ∧ FieldValue E' F ∧
      ∀ o, FieldSem den F o ↔ (∃ x, o = some x ∧ den v x) ∧ ∃ o', FieldSem den old o' := by
  obtain ⟨t, opt, rfl, ht⟩ := ho
  obtain ⟨e, re, se⟩ := ef.empty1 (m := m) hm ht
  -- The present part and the absent part.
  let pt : Term := if e then .map [] else v
  let at' : Term := if opt then v else .map []
  have hpt : E pt := by by_cases h : e = Bool.true <;> simp [pt, h, ef.none, hv]
  have hat : E at' := by by_cases h : opt = Bool.true <;> simp [at', h, ef.none, hv]
  obtain ⟨F, hF, rF, sF⟩ := field_opt_union_val (den := den) (oa := ef.optAt _) (m := m) hm (f₁ := .tuple #[pt, boolAtom Bool.false])
    (f₂ := .tuple #[at', boolAtom Bool.false]) rfl rfl hpt hat []
  refine ⟨_, ?_, ⟨F, Bool.false || Bool.false, rfl, hF⟩, fun o => ?_⟩
  · unfold Elixir.Module.Types.Descr.«map_update_field/2»
    simp only [Elixir.Module.Types.Descr.«map_update_apply_callback/3», re, Lynx.Except.ok_bind]
    cases e <;> cases opt <;>
      simp [Lynx.Term.isMember, boolAtom, Erlang.program.«Elixir.Module.Types.Descr:-map_update_field/2-fun-0-/2».pure,
        Elixir.Module.Types.Descr.«-map_update_field/2-fun-0-/3», pt, at'] at rF ⊢ <;> exact rF
  · rw [sF]; simp only [fieldSem_mk]
    have nn : ∀ x, ¬den (.map []) x := fun x h => ef.den_none x h
    constructor
    · rintro ((⟨-, h⟩ | ⟨x, rfl, hx⟩) | (⟨-, h⟩ | ⟨x, rfl, hx⟩))
      · cases h
      · by_cases h : e = Bool.true
        · simp [pt, h] at hx; exact absurd hx (nn x)
        · simp only [pt, h, Bool.false_eq_true, ↓reduceIte] at hx
          obtain ⟨y, hy⟩ : ∃ y, den t y := Classical.byContradiction fun ne =>
            h (se.mpr fun y hy => ne ⟨y, hy⟩)
          exact ⟨⟨x, rfl, hx⟩, some y, Or.inr ⟨y, rfl, hy⟩⟩
      · cases h
      · by_cases h : opt = Bool.true
        · simp only [at', h, ↓reduceIte] at hx
          exact ⟨⟨x, rfl, hx⟩, none, Or.inl ⟨rfl, h⟩⟩
        · simp [at', h] at hx; exact absurd hx (nn x)
    · rintro ⟨⟨x, rfl, hx⟩, o', ⟨rfl, ho⟩ | ⟨y, rfl, hy⟩⟩
      · exact Or.inr (Or.inr ⟨x, rfl, by simp [at', ho, hx]⟩)
      · refine Or.inl (Or.inr ⟨x, rfl, ?_⟩)
        have : e = Bool.false := by
          cases e
          · rfl
          · exact absurd hy (se.mp rfl y)
        simp [pt, this, hx]

theorem field_empty_valB (ef : LB E Ty V den K) {m : Nat} (hm : K ≤ m) {f : Term} (hf : FieldValue E f) :
    ∃ b : Bool, Elixir.Module.Types.Descr.«field_empty?/1» (D m) f = .ok (boolAtom b) ∧
      (b = Bool.true ↔ ∀ o, ¬FieldSem den f o) := by
  obtain ⟨t, o, rfl, ht⟩ := hf
  exact field_empty1_val ef.ob hm (ef.up ht) o

end

/-! `map_get_domain/3` and `map_replace_domain/3` over the classes. -/

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
include obT mono sub fT fN ops inB

omit sub in
/-- `map_get_domain/3` from no type unites the types the tags of the lines give a kind, one level per line. -/
theorem get_domain1L {n : Nat} (hn : K + 3 ≤ n) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L)
    (hM : lines.length ≤ M) (s : String) :
    ∃ c, Elixir.Module.Types.Descr.«map_get_domain/3» (D n) (Term.list lines) (.atom s) (.map []) = .ok c ∧
      F lines.length c ∧ ∀ x, den c x ↔ ∃ L ∈ lines, LineTag den L s x := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have nn : ∀ x, ¬den (.map []) x := fun x h => obT.den_none x h
  obtain ⟨c, ⟨hc, sc⟩, rc⟩ := foldl_prefix_at (m := k + 1) "Elixir.Module.Types.Descr" "-map_get_domain/3-fun-0-"
    #[.atom s] (fun pre a => F pre.length a ∧ ∀ x, den a x ↔ ∃ L ∈ pre, LineTag den L s x) lines
    (fun pre L rest b e ⟨hb, sb⟩ => by
      have mL : L ∈ lines := by rw [← e]; simp
      have hlt : pre.length < M := by
        have := congrArg List.length e; simp at this; omega
      obtain ⟨tag, l, negs, rfl, g, -, -⟩ := hl L mL
      have hty : F pre.length (tagType tag s) :=
        tagType_valueP (fT _) (fN _) (TagV.mono (fun _ h => lvl_le mono (Nat.zero_le _) (inB h)) g) s
      obtain ⟨c, hc, rc, sc⟩ := (ops [] pre.length hlt).opt_union hty hb (m := k) (by omega)
      refine ⟨c, ⟨by simpa using hc, fun x => ?_⟩, ?_⟩
      · rw [sc, sb]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro (h | ⟨L', m', h⟩)
          · exact ⟨_, Or.inr rfl, tag, l, negs, rfl, h⟩
          · exact ⟨L', Or.inl m', h⟩
        · rintro ⟨L', m' | e, h⟩
          · exact Or.inr ⟨L', m', h⟩
          · subst e
            obtain ⟨tag', l', negs', e', h'⟩ := h
            obtain ⟨rfl, -, -⟩ := tuple3_inj e'
            exact Or.inl h'
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-map_get_domain/3-fun-0-/2».pure,
          tag_type_run g s, Elixir.Module.Types.Descr.«opt_union/2», rc])
    (.map []) ⟨fN 0, fun x => by simp [nn x]⟩
  exact ⟨c, by simpa [Elixir.Module.Types.Descr.«map_get_domain/3»] using rc, hc, sc⟩

end

section
variable {E Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

/-- `map_replace_domain/3` on a tag built before a kind sets the type of the kind. -/
theorem replace_domainB (ef : LB E Ty V den K) {tag : Term} {d : String} (hd : d ∈ domainKinds)
    (ht : LowTag E tag (.atom d)) {type : Term} (hty : E type) (m : Nat) :
    ∃ T, Elixir.Module.Types.Descr.«map_replace_domain/3» (D m) tag (.atom d) type = .ok T ∧
      (∀ d', Term.compare (Term.fuel (.atom d) d') (.atom d) d' = .lt → LowTag E T d') ∧
      ∀ kind x, den (tagType T kind) x ↔ if kind = d then den type x else den (tagType tag kind) x := by
  have nn : ∀ x, ¬den (.map []) x := fun x h => ef.den_none x h
  -- An empty type is dropped.
  have drop : Term.compare (Term.fuel type (.map [])) type (.map []) = .eq → ∀ x, ¬den type x := fun e x h =>
    nn x (ef.resp ef.none hty (Lynx.Term.compare_eq_symm e) h)
  rcases ht with rfl | ⟨dl, rfl, dv, below⟩
  · by_cases e : Term.compare (Term.fuel type (.map [])) type (.map []) = .eq
    · refine ⟨.atom "closed", ?_, fun _ _ => Or.inl rfl, fun kind x => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_replace_domain/3».eq_def]; simp [eqq_val, e, boolAtom]
      · by_cases k : kind = d <;> simp [k, tagType, nn, drop e]
    · refine ⟨fieldsTerm [(.atom d, type)], ?_, fun d' lt => Or.inr ⟨_, rfl, ?_, ?_⟩, fun kind x => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_replace_domain/3».eq_def]
        simp [eqq_val, e, boolAtom, Erlang.lists.«usort/1», Erlang.lists.«map/2», Erlang.lists.«map_1/2», Erlang.erlang.«is_function/2», fieldsTerm, Term.list,
          Erlang.program.«Elixir.Module.Types.Descr:-map_replace_domain/3-anonymous-1-/1».pure,
          Elixir.Module.Types.Descr.«-map_replace_domain/3-anonymous-1-/2»]
      · exact ⟨fun e me => by simp at me; subst me; exact ⟨⟨d, rfl, hd⟩, hty⟩, by simp⟩
      · intro e me; simp at me; subst me; exact lt
      · rw [tagType_dom]
        by_cases k : kind = d
        · subst k; simp [lookup_cons_atom]
        · simp [k, mapLookup, tagType, nn]
  · have keyOf : ∀ e ∈ dl, ∃ s, e.1 = .atom s := fun e me => ⟨_, (dv.1 e me).1.choose_spec.1⟩
    have look_d : mapLookup dl (.atom d) = none := by
      cases h : mapLookup dl (.atom d) with
      | none => rfl
      | some f =>
        exfalso
        unfold mapLookup at h
        simp only [equalExact_eq_decide] at h
        obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp h
        have me := List.mem_of_find?_eq_some he
        have ex := List.find?_some he
        simp only [decide_eq_true_eq] at ex
        have := below e me
        rw [show e.1 = .atom d from (compareExact_eq_atom _ _).mp (compareExact_eq_symm ex)] at this
        exact cmp_lt_ne this rfl
    have notAtom : ∀ a : String, fieldsTerm dl ≠ .atom a := fun a h => fieldsTerm_ne_atom dl a h
    by_cases e : Term.compare (Term.fuel type (.map [])) type (.map []) = .eq
    · refine ⟨fieldsTerm dl, ?_, fun d' lt => Or.inr ⟨dl, rfl, dv, fun e' me => cmp_lt_trans (below e' me) lt⟩,
        fun kind x => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_replace_domain/3».eq_def]
        cases dl with
        | nil =>
          simp [fieldsTerm, Term.list, Erlang.erlang.«is_list/1», eqq_val, e, boolAtom]
          simpa [fieldsTerm, Term.list] using erase_last (.atom d) [] (by simp [KeysBelow])
        | cons hd tl =>
          simp [fieldsTerm, Term.list, Erlang.erlang.«is_list/1», eqq_val, e, boolAtom]
          simpa [fieldsTerm] using erase_last (.atom d) (hd :: tl) below
      · by_cases k : kind = d
        · subst k; rw [tagType_dom, look_d]; simp [nn, drop e]
        · simp [k]
    · refine ⟨fieldsTerm (dl ++ [(.atom d, type)]), ?_, fun d' lt => Or.inr ⟨_, rfl, ?_, ?_⟩, fun kind x => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_replace_domain/3».eq_def]
        cases dl with
        | nil => simp [fieldsTerm, Term.list, Erlang.erlang.«is_list/1», eqq_val, e, boolAtom,
            Erlang.orddict.«store/3».eq_def]
        | cons hd tl =>
          simp [fieldsTerm, Term.list, Erlang.erlang.«is_list/1», eqq_val, e, boolAtom]
          simpa [fieldsTerm] using store_last (.atom d) type (hd :: tl) below
      · refine ⟨fun e' me => ?_, List.pairwise_append.mpr ⟨dv.2, by simp, fun a ma b mb => ?_⟩⟩
        · rcases List.mem_append.mp me with me | me
          · exact dv.1 e' me
          · simp at me; subst me; exact ⟨⟨d, rfl, hd⟩, hty⟩
        · simp at mb; subst mb; exact below a ma
      · intro e' me
        rcases List.mem_append.mp me with me | me
        · exact cmp_lt_trans (below e' me) lt
        · simp at me; subst me; exact lt
      · rw [tagType_dom, tagType_dom, lookup_append]
        by_cases k : kind = d
        · subst k; simp [look_d, lookup_cons_atom]
        · simp [k, mapLookup]

theorem allTerm_domsB (ef : LB E Ty V den K) : DomsV E (domainKinds.map fun k => (.atom k, .atom "term")) := by
  refine ⟨fun e me => ?_, ?_⟩
  · obtain ⟨k, mk, rfl⟩ := List.mem_map.mp me
    exact ⟨⟨k, rfl, mk⟩, ef.term⟩
  · have := kinds_sorted
    simp only [domainKinds, List.map] at this ⊢
    simpa [List.pairwise_map] using this

/-- `map_replace_domain/3` sets the type a tag gives a kind. -/
theorem replace_domain_anyB (ef : LB E Ty V den K) {tag : Term} (g : TagV E tag) {d : String} (hd : d ∈ domainKinds)
    {type : Term} (hty : E type) (m : Nat) :
    ∃ T, Elixir.Module.Types.Descr.«map_replace_domain/3» (D (m + 1)) tag (.atom d) type = .ok T ∧ TagV E T ∧
      ∀ kind ∈ domainKinds, ∀ x, den (tagType T kind) x ↔ if kind = d then den type x else den (tagType tag kind) x := by
  have nn : ∀ x, ¬den (.map []) x := fun x h => ef.den_none x h
  have drop : Term.compare (Term.fuel type (.map [])) type (.map []) = .eq → ∀ x, ¬den type x := fun e x h =>
    nn x (ef.resp ef.none hty (Lynx.Term.compare_eq_symm e) h)
  -- Storing into domains.
  have store : ∀ dl, DomsV E dl → ∃ T, Erlang.orddict.«store/3» (.atom d) type (fieldsTerm dl) = .ok T ∧ TagV E T ∧
      ∀ kind ∈ domainKinds, ∀ x, den (tagType T kind) x ↔
        if kind = d then den type x else den (tagType (fieldsTerm dl) kind) x := fun dl dv => by
    obtain ⟨l', run, sl', -, look⟩ := store_dict (Q := DomQ E) d ⟨⟨d, rfl, hd⟩, hty⟩ (domsV_iff.mp dv)
    refine ⟨_, run, Or.inr (Or.inr ⟨l', rfl, domsV_iff.mpr sl'⟩), fun kind mk x => ?_⟩
    rw [tagType_dom, tagType_dom, look]
    by_cases k : kind = d
    · subst k; simp
    · simp [k, Ne.symm k]
  rcases g with rfl | rfl | ⟨dl, rfl, dv⟩
  · by_cases tt : type = .atom "term"
    · subst tt
      refine ⟨.atom "open", ?_, Or.inl rfl, fun kind _ x => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_replace_domain/3».eq_def]; rfl
      · by_cases k : kind = d <;> simp [k, tagType, ef.den_term x]
    · obtain ⟨T, rT, gT, sT⟩ := store _ (allTerm_domsB ef)
      refine ⟨T, ?_, gT, fun kind mk x => (sT kind mk x).trans ?_⟩
      · have hA := all_term_run "-map_replace_domain/3-anonymous-0-" (Or.inr rfl) m
        simp only [allTerm] at hA rT
        rw [Elixir.Module.Types.Descr.«map_replace_domain/3».eq_def]
        split
        · rename_i h; exact absurd rfl (by cases h; exact tt)
        · simp only [pure_bind] at hA ⊢
          simp only [domainKinds, List.map] at hA rT
          rw [hA, Lynx.Except.ok_bind, rT]
        all_goals simp_all
      · by_cases k : kind = d
        · simp [k]
        · simp only [k, ↓reduceIte, tagType_dom, lookup_term_map mk]
          simp [tagType, ef.den_term x]
  · by_cases e : Term.compare (Term.fuel type (.map [])) type (.map []) = .eq
    · refine ⟨.atom "closed", ?_, Or.inr (Or.inl rfl), fun kind _ x => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_replace_domain/3».eq_def]; simp [eqq_val, e, boolAtom]
      · by_cases k : kind = d <;> simp [k, tagType, nn, drop e]
    · refine ⟨fieldsTerm [(.atom d, type)], ?_, Or.inr (Or.inr ⟨_, rfl, ?_⟩), fun kind mk x => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_replace_domain/3».eq_def]
        simp [eqq_val, e, boolAtom, Erlang.lists.«usort/1», Erlang.lists.«map/2», Erlang.lists.«map_1/2»,
          Erlang.erlang.«is_function/2», fieldsTerm, Term.list,
          Erlang.program.«Elixir.Module.Types.Descr:-map_replace_domain/3-anonymous-1-/1».pure,
          Elixir.Module.Types.Descr.«-map_replace_domain/3-anonymous-1-/2»]
      · exact ⟨fun e me => by simp at me; subst me; exact ⟨⟨d, rfl, hd⟩, hty⟩, by simp⟩
      · rw [tagType_dom]
        by_cases k : kind = d
        · subst k; simp [lookup_cons_atom]
        · simp [k, mapLookup, tagType, nn]
  · have notAtom : ∀ a : String, fieldsTerm dl ≠ .atom a := fun a h => fieldsTerm_ne_atom dl a h
    by_cases e : Term.compare (Term.fuel type (.map [])) type (.map []) = .eq
    · obtain ⟨l', run, sl', -, look⟩ := erase_dict (Q := DomQ E) d (domsV_iff.mp dv)
      refine ⟨fieldsTerm l', ?_, Or.inr (Or.inr ⟨l', rfl, domsV_iff.mpr sl'⟩), fun kind mk x => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_replace_domain/3».eq_def]
        cases dl with
        | nil =>
          simp [fieldsTerm, Term.list, Erlang.erlang.«is_list/1», eqq_val, e, boolAtom]
          simpa [fieldsTerm, Term.list] using run
        | cons hd' tl =>
          simp [fieldsTerm, Term.list, Erlang.erlang.«is_list/1», eqq_val, e, boolAtom]
          simpa [fieldsTerm] using run
      · rw [tagType_dom, tagType_dom, look]
        by_cases k : kind = d
        · subst k; simp [nn, drop e]
        · simp [k, Ne.symm k]
    · obtain ⟨T, rT, gT, sT⟩ := store dl dv
      refine ⟨T, ?_, gT, sT⟩
      rw [Elixir.Module.Types.Descr.«map_replace_domain/3».eq_def]
      cases dl with
      | nil =>
        simp [fieldsTerm, Term.list, Erlang.erlang.«is_list/1», eqq_val, e, boolAtom]
        simpa [fieldsTerm, Term.list] using rT
      | cons hd' tl =>
        simp [fieldsTerm, Term.list, Erlang.erlang.«is_list/1», eqq_val, e, boolAtom]
        simpa [fieldsTerm] using rT

end

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
include obT mono sub fT fN ops inB

/-- The fold of `map_update_box/6` over the kinds of keys: the tag, and the updated domains, two levels above the
lines. -/
theorem box_domainsL {n : Nat} (hn : K + 3 ≤ n) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L) {v : Term} (hv : B v) (Ds : List String)
    (hD : ∀ d ∈ Ds, d ∈ domainKinds) (hM : lines.length + 2 ≤ M) :
    ∃ T U, Erlang.lists.«foldl/3» (D (n + 1))
        (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-7-" 2 #[Term.list lines, Term.list (Ds.map Term.atom), forceOp v])
        (.tuple #[.atom "closed", .nil]) (Term.list (domainKinds.map Term.atom)) = .ok (.tuple #[T, Term.list U]) ∧
      LowTag (F (lines.length + 2)) T (.atom "zzz") ∧ (∀ kind ∈ domainKinds, ∀ x, den (tagType T kind) x ↔ BoxTagD den lines v Ds kind x) ∧
      DomUpdates (F (lines.length + 2)) den U ∧ (U ≠ [] ↔ Ds ≠ [] ∧ ∃ x, den v x) := by
  have nn : ∀ x, ¬den (.map []) x := fun x h => obT.den_none x h
  let R : List Term → Term → Prop := fun pre a => ∃ T U, a = .tuple #[T, Term.list U] ∧
    (∀ d', (∀ p ∈ pre, Term.compare (Term.fuel p d') p d' = .lt) → LowTag (F (lines.length + 2)) T d') ∧
    (∀ kind x, den (tagType T kind) x ↔ .atom kind ∈ pre ∧ BoxTagD den lines v Ds kind x) ∧
    DomUpdates (F (lines.length + 2)) den U ∧ (U ≠ [] ↔ (∃ d ∈ Ds, .atom d ∈ pre) ∧ ∃ x, den v x)
  obtain ⟨r, ⟨T, U, rfl, low, sem, du, ne⟩, run⟩ := foldl_prefix_at (m := n + 1) "Elixir.Module.Types.Descr"
    "-map_update_box/6-fun-7-" #[Term.list lines, Term.list (Ds.map Term.atom), forceOp v] R (domainKinds.map Term.atom)
    (fun pre x rest a e ⟨T, U, ha, low, sem, du, ne⟩ => by
      subst ha
      have mx : x ∈ domainKinds.map Term.atom := by rw [← e]; simp
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp mx
      have before : ∀ p ∈ pre, Term.compare (Term.fuel p (.atom d)) p (.atom d) = .lt := by
        have := kinds_sorted; rw [← e, List.pairwise_append] at this
        exact fun p mp => this.2.2 p mp _ List.mem_cons_self
      obtain ⟨old, rold, hold, sold⟩ := get_domain1L obT mono fT fN ops inB (n := n) (by omega) lines hl (by omega) d
      have pureE : ∀ a, (D (n + 1)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-7-" 2
          #[Term.list lines, Term.list (Ds.map Term.atom), forceOp v]) #[.atom d, a] =
          Elixir.Module.Types.Descr.«-map_update_box/6-fun-7-/5» (D n) (Term.list lines) (Term.list (Ds.map Term.atom)) (forceOp v)
            (.atom d) a := fun a => by
        rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_box/6-fun-7-/2».pure]
      -- The kind's new type and the updates, then the tag.
      have finish : ∀ type U', (F (lines.length + 2)) type → (∀ x, den type x ↔ den old x ∨ (d ∈ Ds ∧ den v x)) →
          DomUpdates (F (lines.length + 2)) den U' → (U' ≠ [] ↔ U ≠ [] ∨ (d ∈ Ds ∧ ∃ x, den v x)) →
          ∃ T', Elixir.Module.Types.Descr.«map_replace_domain/3» (D n) T (.atom d) type = .ok T' ∧
            R (pre ++ [.atom d]) (.tuple #[T', Term.list U']) := fun type U' hty stype du' ne' => by
        obtain ⟨T', rT, low', sT'⟩ := replace_domainB (lbF obT sub fT fN (lines.length + 2)) hd (low _ before) hty n
        refine ⟨T', rT, T', U', rfl, fun d' h => low' d' (h _ (by simp)), fun kind x => ?_, du', ?_⟩
        · rw [sT']
          by_cases k : kind = d
          · subst k
            rw [ite_eq_left rfl, stype, sold]
            simp only [BoxTagD, List.mem_append, List.mem_singleton, or_true, true_and]
          · rw [ite_eq_right k, sem]
            simp [k]
        · rw [ne', ne]
          constructor
          · rintro (⟨⟨d', md, hm⟩, hx⟩ | ⟨md, hx⟩)
            · exact ⟨⟨d', md, List.mem_append_left _ hm⟩, hx⟩
            · exact ⟨⟨d, md, by simp⟩, hx⟩
          · rintro ⟨⟨d', md, hm⟩, hx⟩
            rcases List.mem_append.mp hm with hm | hm
            · exact Or.inl ⟨⟨d', md, hm⟩, hx⟩
            · simp at hm; subst hm; exact Or.inr ⟨md, hx⟩
      have mem := member_atoms d Ds
      by_cases up : d ∈ Ds
      · simp only [up, ↓reduceIte] at mem
        obtain ⟨F, rF, hF, sF⟩ := update_field_forceC (lcF obT mono sub fT fN ops (i := lines.length) (by omega)) (m := n) (by omega)
          (lvl_le mono (Nat.zero_le _) (inB hv)) (old := .tuple #[old, .atom "true"])
          ⟨old, Bool.true, rfl, hold⟩
        obtain ⟨nt, no, rfl, hnt⟩ := hF
        have snt : ∀ x, den nt x ↔ den v x := fun x => by
          have := sF (some x)
          rw [fieldSem_mk] at this
          simp only [reduceCtorEq, false_and, Option.some.injEq, exists_eq_left', false_or] at this
          rw [this]
          have hn : FieldSem den (.tuple #[old, .atom "true"]) none := by
            rw [show (Term.atom "true") = boolAtom Bool.true from rfl, fieldSem_mk]; simp
          exact ⟨fun h => h.1, fun h => ⟨h, none, hn⟩⟩
        obtain ⟨b, rb, sb⟩ := field_empty_valB (lbF obT sub fT fN (lines.length + 1)) (m := n) (by omega) ⟨nt, no, rfl, hnt⟩
        by_cases vx : ∃ x, den v x
        · have bf : b = Bool.false := by
            cases b
            · rfl
            · obtain ⟨x, hx⟩ := vx
              exact absurd ((sF (some x)).mpr ⟨⟨x, rfl, hx⟩, none, by
                rw [show (Term.atom "true") = boolAtom Bool.true from rfl, fieldSem_mk]; simp⟩) (sb.mp rfl _)
          subst bf
          obtain ⟨c, hc, rc, sc⟩ := (lcF obT mono sub fT fN ops (i := lines.length + 1) (by omega)).opt_union [] (mono hold) hnt (m := n)
            (by omega)
          obtain ⟨T', rT, hR⟩ := finish c (.tuple #[.atom d, old, nt] :: U) hc
            (fun x => by rw [sc, snt]; simp [up]) (fun u mu => by
              rcases List.mem_cons.mp mu with rfl | mu
              · obtain ⟨x, hx⟩ := vx; exact ⟨_, _, _, rfl, mono hnt, x, (snt x).mpr hx⟩
              · exact du u mu) (by simp [vx, up])
          refine ⟨_, hR, ?_⟩
          rw [pureE]
          simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-7-/5», rold, mem, Term.true,
            rF, Elixir.Module.Types.Descr.«opt_union/2», rc]
          rw [rb]
          simp [boolAtom, rT]
        · have bt : b = Bool.true := sb.mpr fun o h => vx (by
            obtain ⟨⟨x, -, hx⟩, -⟩ := (sF o).mp h; exact ⟨x, hx⟩)
          subst bt
          obtain ⟨T', rT, hR⟩ := finish old U (lvl_le mono (by omega) hold)
            (fun x => ⟨Or.inl, fun h => h.elim id fun ⟨_, hx⟩ => absurd ⟨x, hx⟩ vx⟩) du
            ⟨Or.inl, fun h => h.elim id fun ⟨_, hx⟩ => absurd hx vx⟩
          refine ⟨_, hR, ?_⟩
          rw [pureE]
          simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-7-/5», rold, mem, Term.true, rF]
          rw [rb]
          simp [boolAtom, rT, Elixir.Module.Types.Descr.«-map_update_box/6-fun-6-/3»]
      · obtain ⟨T', rT, hR⟩ := finish old U (lvl_le mono (by omega) hold)
          (fun x => ⟨Or.inl, fun h => h.elim id fun ⟨a, _⟩ => absurd a up⟩) du
          ⟨Or.inl, fun h => h.elim id fun ⟨a, _⟩ => absurd a up⟩
        refine ⟨_, hR, ?_⟩
        rw [pureE]
        have nm : Erlang.lists.«member/2» (.atom d) (Term.list (Ds.map Term.atom)) = .ok (.atom "false") := by
          simpa [up, Term.false] using mem
        simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-7-/5», rold, nm, rT,
          Elixir.Module.Types.Descr.«-map_update_box/6-fun-6-/3», Erlang.program.«Elixir.Module.Types.Descr:-map_update_box/6-fun-6-/1».pure])
    _ ⟨.atom "closed", [], rfl, fun _ _ => Or.inl rfl, fun kind x => by simp [tagType, nn], fun u mu => by simp at mu,
      by simp⟩
  refine ⟨T, U, run, low _ fun p mp => ?_, fun kind mk x => (sem kind x).trans ?_, du, ne.trans ?_⟩
  · simp only [domainKinds, List.map, List.mem_cons, List.not_mem_nil, or_false] at mp
    rcases mp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp [List.mem_map, mk]
  · constructor
    · rintro ⟨⟨d, md, -⟩, hx⟩; exact ⟨List.ne_nil_of_mem md, hx⟩
    · rintro ⟨ne, hx⟩
      obtain ⟨d, md⟩ := List.exists_mem_of_ne_nil Ds ne
      exact ⟨⟨d, md, List.mem_map_of_mem (hD d md)⟩, hx⟩

end

/-! Types holding only maps over a level, with the values of the semantic class. -/

section
variable {V : Type}

/-- Types holding only maps, given by entries whose map field, over `E`, holds the maps of a set over `Ty`. -/
def MapsDL (E Ty : Term → Prop) (den : Term → V → Prop) (X : List (Term × Term)) (S : MW V → Prop) : Prop :=
  (∀ q, (mapLookup X q).isSome → q = .atom "map") ∧ (∀ c, mapLookup X (.atom "map") = some c → MField E c) ∧
    ∀ w, (∃ c, mapLookup X (.atom "map") = some c ∧ denMF Ty den c w = Bool.true) ↔ S w

theorem MapsDL.mono {E E' Ty : Term → Prop} {den : Term → V → Prop} (h : ∀ {a}, E a → E' a)
    {X : List (Term × Term)} {S : MW V → Prop} (hX : MapsDL E Ty den X S) : MapsDL E' Ty den X S :=
  ⟨hX.1, fun c hc => OField.mono (fun _ ht => MLit.mono (fun _ he => h he) ht) (hX.2.1 c hc), hX.2.2⟩

theorem MapsDL.congr {E Ty : Term → Prop} {den : Term → V → Prop} {X : List (Term × Term)} {S S' : MW V → Prop}
    (hX : MapsDL E Ty den X S) (h : ∀ w, S w ↔ S' w) : MapsDL E Ty den X S' :=
  ⟨hX.1, hX.2.1, fun w => (hX.2.2 w).trans (h w)⟩

theorem mapsDL_static {E Ty : Term → Prop} {den : Term → V → Prop} {X : List (Term × Term)} {S : MW V → Prop}
    (h : MapsDL E Ty den X S) : mapLookup X (.atom "dynamic") = none := by
  cases e : mapLookup X (.atom "dynamic") with
  | none => rfl
  | some c =>
    have := h.1 _ (by rw [e]; rfl)
    injection this with h'
    exact absurd h' (by decide)

theorem mapsDL_field {E Ty : Term → Prop} {den : Term → V → Prop} {r : Term} (fr : MField E r) {S : MW V → Prop}
    (sr : ∀ w, denMF Ty den r w = Bool.true ↔ S w) : MapsDL E Ty den [(.atom "map", r)] S :=
  ⟨fun q hq => by
      by_cases e : q = .atom "map"
      · exact e
      · simp [mapLookup] at hq
        exact absurd hq e,
    fun c hc => by simp [mapLookup] at hc; subst hc; exact fr,
    fun w => by simp [mapLookup, sr]⟩

theorem mapsDL_nil {E Ty : Term → Prop} {den : Term → V → Prop} {S : MW V → Prop} (h : ∀ w, ¬S w) :
    MapsDL E Ty den [] S :=
  ⟨fun q hq => by simp [mapLookup] at hq, fun c hc => by simp [mapLookup] at hc,
    fun w => by simp [mapLookup, h w]⟩

end

end Elixir.STTDescrProofsTest.Nest
