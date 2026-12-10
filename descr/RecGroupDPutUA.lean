module

public import Erlang.program
public import RecGroupDPutE

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The steps of `map_update_box/6` of `RecGroupDPutA` with results fixed at every call depth from a bound on. The
optimized operations and the checks are uniform in the call depth, so the folds over them give one result for all
depths. -/

/-- Booleans exact for one proposition at every call depth from a bound are the same at all of them. -/
theorem bool_unifPK {f : Nat → Except Exception Term} {K : Nat} {Q : Prop}
    (h : ∀ m, K ≤ m → ∃ b : Bool, f m = .ok (boolAtom b) ∧ (b = Bool.true ↔ Q)) :
    ∃ b : Bool, (∀ m, K ≤ m → f m = .ok (boolAtom b)) ∧ (b = Bool.true ↔ Q) := by
  classical
  refine ⟨decide Q, fun m hm => ?_, by simp⟩
  obtain ⟨b, r, s⟩ := h m hm
  rw [r]
  cases b <;> by_cases q : Q <;> simp_all

theorem foldr1_rel_atPK {K : Nat} (f : Term) (R : List Term → Term → Prop) (l : List Term)
    (step : ∀ pre x suf a, pre ++ x :: suf = l → R suf a → ∃ a', R (x :: suf) a' ∧
      ∀ m, K ≤ m → (D m).pure f #[x, a] = .ok a')
    (acc : Term) (h : R [] acc) : ∀ (rest pre : List Term), pre ++ rest = l →
      ∃ r, R rest r ∧ ∀ m, K ≤ m → Erlang.lists.«foldr_1/3» (D m) f acc (Term.list rest) = .ok r := by
  intro rest
  induction rest with
  | nil => intro _ _; exact ⟨acc, h, fun m _ => by simp [Erlang.lists.«foldr_1/3»]⟩
  | cons x xs ih =>
    intro pre e
    obtain ⟨a, ha, run⟩ := ih (pre ++ [x]) (by simpa using e)
    obtain ⟨a', ha', run'⟩ := step pre x xs a e ha
    refine ⟨a', ha', fun m hm => ?_⟩
    have r := run m hm
    rw [Erlang.lists.«foldr_1/3».eq_def]
    simp only at r ⊢
    simp [r, run' m hm]

/-- Right folds whose steps keep a relation, with the same steps at every call depth from `K`. -/
theorem foldr_rel_atPK {K : Nat} (mo nm : String) (caps : Array Term) (R : List Term → Term → Prop) (l : List Term)
    (step : ∀ pre x suf a, pre ++ x :: suf = l → R suf a → ∃ a', R (x :: suf) a' ∧
      ∀ m, K ≤ m → (D m).pure (.function false mo nm 2 caps) #[x, a] = .ok a') (acc : Term) (h : R [] acc) :
    ∃ r, R l r ∧ ∀ m, K ≤ m → Erlang.lists.«foldr/3» (D m) (.function false mo nm 2 caps) acc (Term.list l) = .ok r := by
  obtain ⟨r, hr, run⟩ := foldr1_rel_atPK (.function false mo nm 2 caps) R l step acc h l [] rfl
  exact ⟨r, hr, fun m hm => by simpa [Erlang.lists.«foldr/3», Erlang.erlang.«is_function/2»] using run m hm⟩

section
variable {E E' Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

theorem LB.empty1PK (ef : LB E Ty V den K) {c : Term} (hc : E c) :
    ∃ b : Bool, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) c = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ v, ¬den c v) :=
  ef.ob.empty1U (ef.up hc)

theorem present_anyPK (ef : LB E Ty V den K) (c : Term) (md : String)
    (hmd : md = "force" ∨ md = "reject") (dnf : Term) (ups : List Term)
    (hu : ∀ p ∈ ups, ∃ o n, p = .tuple #[o, n] ∧ E n) :
    ∃ b : Bool, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«map_update_present?/3» (D (m + 1)) (.tuple #[c, .atom md]) dnf
        (Term.list ups) = .ok (boolAtom b)) ∧ (b = Bool.true ↔ ∃ p ∈ ups, ∃ o n, p = .tuple #[o, n] ∧ ∃ x, den n x) :=
  bool_unifPK fun m hm => present_anyB ef hm c md hmd dnf ups hu

/-- `map_update_field/2` forcing a constant, the same at every call depth from `K`. -/
theorem update_field_forcePK (ef : LC E E' Ty V den K) {v : Term} (hv : E v) {old : Term}
    (ho : FieldValue E old) :
    ∃ F, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«map_update_field/2» (D m) old (forceOp v) = .ok F) ∧
      FieldValue E' F ∧ ∀ o, FieldSem den F o ↔ (∃ x, o = some x ∧ den v x) ∧ ∃ o', FieldSem den old o' := by
  obtain ⟨t, opt, rfl, ht⟩ := ho
  obtain ⟨e, re, se⟩ := ef.lb.empty1PK ht
  let pt : Term := if e then .map [] else v
  let at' : Term := if opt then v else .map []
  have hpt : E pt := by by_cases h : e = Bool.true <;> simp [pt, h, ef.none, hv]
  have hat : E at' := by by_cases h : opt = Bool.true <;> simp [at', h, ef.none, hv]
  obtain ⟨F, hF, rF, sF⟩ := field_opt_union_valUni (den := den) (oa := (ef.optAt []).toU)
    (f₁ := .tuple #[pt, boolAtom Bool.false]) (f₂ := .tuple #[at', boolAtom Bool.false]) rfl rfl hpt hat []
  refine ⟨_, fun m hm => ?_, ⟨F, Bool.false || Bool.false, rfl, hF⟩, fun o => ?_⟩
  · have rF := rF m hm
    unfold Elixir.Module.Types.Descr.«map_update_field/2»
    simp only [Elixir.Module.Types.Descr.«map_update_apply_callback/3», re m hm, Lynx.Except.ok_bind]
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

theorem field_empty_valPK (ef : LB E Ty V den K) {f : Term} (hf : FieldValue E f) :
    ∃ b : Bool, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«field_empty?/1» (D m) f = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ o, ¬FieldSem den f o) := by
  obtain ⟨t, o, rfl, ht⟩ := hf
  exact field_empty1_valU ef.ob (ef.up ht) o

end

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
include obT mono sub fT fN ops inB

/-- `map_get_domain/3` from no type, the same at every call depth from `K + 1` (see `get_domain1L`). -/
theorem get_domain1PK (lines : List Term) (hl : ∀ L ∈ lines, MLine B L)
    (hM : lines.length ≤ M) (s : String) :
    ∃ c, (∀ n, K + 1 ≤ n →
        Elixir.Module.Types.Descr.«map_get_domain/3» (D n) (Term.list lines) (.atom s) (.map []) = .ok c) ∧
      F lines.length c ∧ ∀ x, den c x ↔ ∃ L ∈ lines, LineTag den L s x := by
  have nn : ∀ x, ¬den (.map []) x := fun x h => obT.den_none x h
  obtain ⟨c, ⟨hc, sc⟩, rc⟩ := foldl_rel_atBU (K := K + 1) "Elixir.Module.Types.Descr" "-map_get_domain/3-fun-0-"
    #[.atom s] (fun pre a => F pre.length a ∧ ∀ x, den a x ↔ ∃ L ∈ pre, LineTag den L s x) lines
    (fun pre L b ⟨rest, e⟩ ⟨hb, sb⟩ => by
      have mL : L ∈ lines := by rw [← e]; simp
      have hlt : pre.length < M := by
        have := congrArg List.length e; simp at this; omega
      obtain ⟨tag, l, negs, rfl, g, -, -⟩ := hl L mL
      have hty : F pre.length (tagType tag s) :=
        tagType_valueP (fT _) (fN _) (TagV.mono (fun _ h => lvl_le mono (Nat.zero_le _) (inB h)) g) s
      obtain ⟨c, hc, rc, sc⟩ := (ops [] pre.length hlt).opt_unionU hty hb
      refine ⟨c, ⟨by simpa using hc, fun x => ?_⟩, fun m hm => ?_⟩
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
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [Erlang.program.«Elixir.Module.Types.Descr:-map_get_domain/3-fun-0-/2».pure,
          tag_type_run g s, Elixir.Module.Types.Descr.«opt_union/2», rc k (by omega)])
    (.map []) ⟨fN 0, fun x => by simp [nn x]⟩
  exact ⟨c, fun n hn => by simpa [Elixir.Module.Types.Descr.«map_get_domain/3»] using rc n hn, hc, sc⟩

end

section
variable {E Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

/-- `map_replace_domain/3` on a tag built before a kind sets the type of the kind. -/
theorem replace_domainPK (ef : LB E Ty V den K) {tag : Term} {d : String} (hd : d ∈ domainKinds)
    (ht : LowTag E tag (.atom d)) {type : Term} (hty : E type) :
    ∃ T, (∀ m, Elixir.Module.Types.Descr.«map_replace_domain/3» (D m) tag (.atom d) type = .ok T) ∧
      (∀ d', Term.compare (Term.fuel (.atom d) d') (.atom d) d' = .lt → LowTag E T d') ∧
      ∀ kind x, den (tagType T kind) x ↔ if kind = d then den type x else den (tagType tag kind) x := by
  have nn : ∀ x, ¬den (.map []) x := fun x h => ef.den_none x h
  -- An empty type is dropped.
  have drop : Term.compare (Term.fuel type (.map [])) type (.map []) = .eq → ∀ x, ¬den type x := fun e x h =>
    nn x (ef.resp ef.none hty (Lynx.Term.compare_eq_symm e) h)
  rcases ht with rfl | ⟨dl, rfl, dv, below⟩
  · by_cases e : Term.compare (Term.fuel type (.map [])) type (.map []) = .eq
    · refine ⟨.atom "closed", fun m => ?_, fun _ _ => Or.inl rfl, fun kind x => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_replace_domain/3».eq_def]; simp [eqq_val, e, boolAtom]
      · by_cases k : kind = d <;> simp [k, tagType, nn, drop e]
    · refine ⟨fieldsTerm [(.atom d, type)], fun m => ?_, fun d' lt => Or.inr ⟨_, rfl, ?_, ?_⟩, fun kind x => ?_⟩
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
    · refine ⟨fieldsTerm dl, fun m => ?_, fun d' lt => Or.inr ⟨dl, rfl, dv, fun e' me => cmp_lt_trans (below e' me) lt⟩,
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
    · refine ⟨fieldsTerm (dl ++ [(.atom d, type)]), fun m => ?_, fun d' lt => Or.inr ⟨_, rfl, ?_, ?_⟩, fun kind x => ?_⟩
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


/-- `map_replace_domain/3` sets the type a tag gives a kind. -/
theorem replace_domain_anyPK (ef : LB E Ty V den K) {tag : Term} (g : TagV E tag) {d : String} (hd : d ∈ domainKinds)
    {type : Term} (hty : E type) :
    ∃ T, (∀ m, Elixir.Module.Types.Descr.«map_replace_domain/3» (D (m + 1)) tag (.atom d) type = .ok T) ∧ TagV E T ∧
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
      refine ⟨.atom "open", fun m => ?_, Or.inl rfl, fun kind _ x => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_replace_domain/3».eq_def]; rfl
      · by_cases k : kind = d <;> simp [k, tagType, ef.den_term x]
    · obtain ⟨T, rT, gT, sT⟩ := store _ (allTerm_domsB ef)
      refine ⟨T, fun m => ?_, gT, fun kind mk x => (sT kind mk x).trans ?_⟩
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
    · refine ⟨.atom "closed", fun m => ?_, Or.inr (Or.inl rfl), fun kind _ x => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_replace_domain/3».eq_def]; simp [eqq_val, e, boolAtom]
      · by_cases k : kind = d <;> simp [k, tagType, nn, drop e]
    · refine ⟨fieldsTerm [(.atom d, type)], fun m => ?_, Or.inr (Or.inr ⟨_, rfl, ?_⟩), fun kind mk x => ?_⟩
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
      refine ⟨fieldsTerm l', fun m => ?_, Or.inr (Or.inr ⟨l', rfl, domsV_iff.mpr sl'⟩), fun kind mk x => ?_⟩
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
      refine ⟨T, fun m => ?_, gT, sT⟩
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

/-- The fold of `map_update_box/6` over the kinds of keys, the same at every call depth from a bound on (see
`box_domainsL`). -/
theorem box_domainsPK (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L) {v : Term} (hv : B v) (Ds : List String)
    (hD : ∀ d ∈ Ds, d ∈ domainKinds) (hM : lines.length + 2 ≤ M) :
    ∃ T U, (∀ n, K + 1 ≤ n → Erlang.lists.«foldl/3» (D (n + 1))
        (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-7-" 2 #[Term.list lines, Term.list (Ds.map Term.atom), forceOp v])
        (.tuple #[.atom "closed", .nil]) (Term.list (domainKinds.map Term.atom)) = .ok (.tuple #[T, Term.list U])) ∧
      LowTag (F (lines.length + 2)) T (.atom "zzz") ∧ (∀ kind ∈ domainKinds, ∀ x, den (tagType T kind) x ↔ BoxTagD den lines v Ds kind x) ∧
      DomUpdates (F (lines.length + 2)) den U ∧ (U ≠ [] ↔ Ds ≠ [] ∧ ∃ x, den v x) := by
  have nn : ∀ x, ¬den (.map []) x := fun x h => obT.den_none x h
  let R : List Term → Term → Prop := fun pre a => ∃ T U, a = .tuple #[T, Term.list U] ∧
    (∀ d', (∀ p ∈ pre, Term.compare (Term.fuel p d') p d' = .lt) → LowTag (F (lines.length + 2)) T d') ∧
    (∀ kind x, den (tagType T kind) x ↔ .atom kind ∈ pre ∧ BoxTagD den lines v Ds kind x) ∧
    DomUpdates (F (lines.length + 2)) den U ∧ (U ≠ [] ↔ (∃ d ∈ Ds, .atom d ∈ pre) ∧ ∃ x, den v x)
  obtain ⟨r, ⟨T, U, rfl, low, sem, du, ne⟩, run⟩ := foldl_rel_atBU (K := K + 2) "Elixir.Module.Types.Descr"
    "-map_update_box/6-fun-7-" #[Term.list lines, Term.list (Ds.map Term.atom), forceOp v] R (domainKinds.map Term.atom)
    (fun pre x a ⟨rest, e⟩ ⟨T, U, ha, low, sem, du, ne⟩ => by
      subst ha
      have mx : x ∈ domainKinds.map Term.atom := by rw [← e]; simp
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp mx
      have before : ∀ p ∈ pre, Term.compare (Term.fuel p (.atom d)) p (.atom d) = .lt := by
        have := kinds_sorted; rw [← e, List.pairwise_append] at this
        exact fun p mp => this.2.2 p mp _ List.mem_cons_self
      obtain ⟨old, rold, hold, sold⟩ := get_domain1PK obT mono sub fT fN ops inB lines hl (by omega) d
      have pureE : ∀ n a, (D (n + 1)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-7-" 2
          #[Term.list lines, Term.list (Ds.map Term.atom), forceOp v]) #[.atom d, a] =
          Elixir.Module.Types.Descr.«-map_update_box/6-fun-7-/5» (D n) (Term.list lines) (Term.list (Ds.map Term.atom)) (forceOp v)
            (.atom d) a := fun n a => by
        rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_box/6-fun-7-/2».pure]
      -- The kind's new type and the updates, then the tag.
      have finish : ∀ type U', (F (lines.length + 2)) type → (∀ x, den type x ↔ den old x ∨ (d ∈ Ds ∧ den v x)) →
          DomUpdates (F (lines.length + 2)) den U' → (U' ≠ [] ↔ U ≠ [] ∨ (d ∈ Ds ∧ ∃ x, den v x)) →
          ∃ T', (∀ n, Elixir.Module.Types.Descr.«map_replace_domain/3» (D n) T (.atom d) type = .ok T') ∧
            R (pre ++ [.atom d]) (.tuple #[T', Term.list U']) := fun type U' hty stype du' ne' => by
        obtain ⟨T', rT, low', sT'⟩ := replace_domainPK (lbF obT sub fT fN (lines.length + 2)) hd (low _ before) hty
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
        obtain ⟨F, rF, hF, sF⟩ := update_field_forcePK (lcF obT mono sub fT fN ops (i := lines.length) (by omega))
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
        obtain ⟨b, rb, sb⟩ := field_empty_valPK (lbF obT sub fT fN (lines.length + 1)) ⟨nt, no, rfl, hnt⟩
        by_cases vx : ∃ x, den v x
        · have bf : b = Bool.false := by
            cases b
            · rfl
            · obtain ⟨x, hx⟩ := vx
              exact absurd ((sF (some x)).mpr ⟨⟨x, rfl, hx⟩, none, by
                rw [show (Term.atom "true") = boolAtom Bool.true from rfl, fieldSem_mk]; simp⟩) (sb.mp rfl _)
          subst bf
          obtain ⟨c, hc, rc, sc⟩ := ((lcF obT mono sub fT fN ops (i := lines.length + 1) (by omega)).optAt []).opt_unionU
            (mono hold) hnt
          obtain ⟨T', rT, hR⟩ := finish c (.tuple #[.atom d, old, nt] :: U) hc
            (fun x => by rw [sc, snt]; simp [up]) (fun u mu => by
              rcases List.mem_cons.mp mu with rfl | mu
              · obtain ⟨x, hx⟩ := vx; exact ⟨_, _, _, rfl, mono hnt, x, (snt x).mpr hx⟩
              · exact du u mu) (by simp [vx, up])
          refine ⟨_, hR, fun m hm => ?_⟩
          obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
          rw [pureE]
          simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-7-/5», rold n (by omega), mem, Term.true,
            rF n (by omega), Elixir.Module.Types.Descr.«opt_union/2», rc n (by omega)]
          rw [rb n (by omega)]
          simp [boolAtom, rT]
        · have bt : b = Bool.true := sb.mpr fun o h => vx (by
            obtain ⟨⟨x, -, hx⟩, -⟩ := (sF o).mp h; exact ⟨x, hx⟩)
          subst bt
          obtain ⟨T', rT, hR⟩ := finish old U (lvl_le mono (by omega) hold)
            (fun x => ⟨Or.inl, fun h => h.elim id fun ⟨_, hx⟩ => absurd ⟨x, hx⟩ vx⟩) du
            ⟨Or.inl, fun h => h.elim id fun ⟨_, hx⟩ => absurd hx vx⟩
          refine ⟨_, hR, fun m hm => ?_⟩
          obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
          rw [pureE]
          simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-7-/5», rold n (by omega), mem, Term.true,
            rF n (by omega)]
          rw [rb n (by omega)]
          simp [boolAtom, rT, Elixir.Module.Types.Descr.«-map_update_box/6-fun-6-/3»]
      · obtain ⟨T', rT, hR⟩ := finish old U (lvl_le mono (by omega) hold)
          (fun x => ⟨Or.inl, fun h => h.elim id fun ⟨a, _⟩ => absurd a up⟩) du
          ⟨Or.inl, fun h => h.elim id fun ⟨a, _⟩ => absurd a up⟩
        refine ⟨_, hR, fun m hm => ?_⟩
        obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        rw [pureE]
        have nm : Erlang.lists.«member/2» (.atom d) (Term.list (Ds.map Term.atom)) = .ok (.atom "false") := by
          simpa [up, Term.false] using mem
        simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-7-/5», rold n (by omega), nm, rT,
          Elixir.Module.Types.Descr.«-map_update_box/6-fun-6-/3», Erlang.program.«Elixir.Module.Types.Descr:-map_update_box/6-fun-6-/1».pure])
    _ ⟨.atom "closed", [], rfl, fun _ _ => Or.inl rfl, fun kind x => by simp [tagType, nn], fun u mu => by simp at mu,
      by simp⟩
  refine ⟨T, U, fun n hn => run (n + 1) (by omega), low _ fun p mp => ?_, fun kind mk x => (sem kind x).trans ?_, du,
    ne.trans ?_⟩
  · simp only [domainKinds, List.map, List.mem_cons, List.not_mem_nil, or_false] at mp
    rcases mp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp [List.mem_map, mk]
  · constructor
    · rintro ⟨⟨d, md, -⟩, hx⟩; exact ⟨List.ne_nil_of_mem md, hx⟩
    · rintro ⟨ne, hx⟩
      obtain ⟨d, md⟩ := List.exists_mem_of_ne_nil Ds ne
      exact ⟨⟨d, md, List.mem_map_of_mem (hD d md)⟩, hx⟩

end

end Elixir.STTDescrProofsTest.Nest
