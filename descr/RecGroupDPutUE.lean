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

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_dnf_fetch_static/2` over leveled classes (`RecGroupMapFetch`) with results fixed at every call depth from a
bound on. -/

section
variable {B : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4))
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a)
  (ops : ∀ i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K [])
  (resp : ∀ {i j e e' v}, F i e → F j e' → compare (fuel e e') e e' = .eq → den e' v → den e v)
include ob mz mono inB ops resp

omit ob mz resp in
/-- `munion_fieldsL`, the same at every call depth from `K`. -/
theorem munion_fieldsPK (Q : List Term)
    (hQ : ∀ p ∈ Q, ∃ f b, p = .tuple #[f, b] ∧ FieldValue B f) {acc : Term} {j : Nat} (ha : FieldValue (F j) acc)
    (hj : j + Q.length ≤ M) :
    ∃ u, FieldValue (F (j + Q.length)) u ∧ (∀ n, K ≤ n → Erlang.lists.«foldl/3» (D (n + 1))
        (.function false "Elixir.Module.Types.Descr" "-map_split_key_line/5-fun-0-" 2 #[]) acc (Term.list Q) = .ok u) ∧
      ∀ o, FieldSem den u o ↔ FieldSem den acc o ∨ ∃ p ∈ Q, ∃ f b, p = .tuple #[f, b] ∧ FieldSem den f o := by
  obtain ⟨u, ⟨hu, su⟩, run⟩ := foldl_rel_atBU (K := K + 1) "Elixir.Module.Types.Descr" "-map_split_key_line/5-fun-0-" #[]
    (fun pre a => FieldValue (F (j + pre.length)) a ∧ ∀ o, FieldSem den a o ↔ FieldSem den acc o ∨
      ∃ p ∈ pre, ∃ f b, p = .tuple #[f, b] ∧ FieldSem den f o) Q
    (fun pre x a ⟨rst, ex⟩ ⟨ha', sa⟩ => by
      have mx : x ∈ Q := by rw [← ex]; simp
      have len : pre.length + 1 + rst.length = Q.length := by rw [← ex]; simp; omega
      obtain ⟨f, b, rfl, hf⟩ := hQ x mx
      obtain ⟨t₁, o₁, rfl, h₁⟩ := hf
      obtain ⟨t₂, o₂, rfl, h₂⟩ := ha'
      obtain ⟨c, hc, rc, sc⟩ := field_opt_union_valUni (den := den) rfl rfl
        (lvl_le mono (Nat.zero_le (j + pre.length)) (inB h₁)) h₂ [] (ops (j + pre.length) (by omega))
      refine ⟨.tuple #[c, boolAtom (o₁ || o₂)], ⟨⟨c, _, rfl, by simpa [Nat.add_assoc] using hc⟩, fun o => ?_⟩,
        fun m hm => ?_⟩
      · rw [sc, sa]
        constructor
        · rintro (h | h | ⟨p, mp, h⟩)
          · exact Or.inr ⟨_, by simp, _, b, rfl, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨p, by simp [mp], h⟩
        · rintro (h | ⟨p, mp, f', b', e, h⟩)
          · exact Or.inr (Or.inl h)
          · simp only [List.mem_append, List.mem_singleton] at mp
            rcases mp with mp | rfl
            · exact Or.inr (Or.inr ⟨p, mp, f', b', e, h⟩)
            · simp only [Term.tuple.injEq] at e
              obtain ⟨rfl, rfl, -⟩ := e
              exact Or.inl h
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [Erlang.program.«Elixir.Module.Types.Descr:-map_split_key_line/5-fun-0-/2».pure]
        simpa [Elixir.Module.Types.Descr.«-map_split_key_line/5-fun-0-/2»] using rc k (by omega))
    acc ⟨by simpa using ha, fun o => by simp⟩
  exact ⟨u, hu, fun n hn => run (n + 1) (by omega), su⟩

/-- `mproj_valueL`, the same at every call depth from a bound on. -/
theorem mproj_valuePK (P : List Term) (hP : ∀ p ∈ P, MPairOk B p)
    (hPr : ∀ p ∈ P, MRestLit B den p) {field acc : Term} {k : Int} {tag : Term} {l : List (Term × Term)}
    (sl : FieldsV B l) (hr : MField B (.tuple #[.integer k, tag, fieldsTerm l]))
    (sr : ∀ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔ MSem den tag l w)
    (nr : ∃ w, MSem den tag l w) (hv : FieldValue B field) {j : Nat} (ha : FieldValue (F j) acc)
    (hj : j + 2 ^ P.length ≤ M) :
    ∃ full acc', (∀ n, K + 4 ≤ n →
        Elixir.Module.Types.Descr.«field_opt_union/3» (D (n + 2)) field acc (.map []) = .ok full) ∧
      ((Term.compare (Term.fuel full acc) full acc = .eq ∧ acc' = acc) ∨
        (Term.compare (Term.fuel full acc) full acc ≠ .eq ∧ ∃ s : Bool,
          (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_pair_projection_keeps_full_fst?/2» (D (n + 2)) (Term.list P)
            (.tuple #[.integer k, tag, fieldsTerm l]) = .ok (boolAtom s)) ∧
          ((s = Bool.true ∧ acc' = full) ∨ (s = Bool.false ∧ ∃ Q,
            (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_remove_negative/3» (D (n + 2)) (Term.list P) field
              (.tuple #[.integer k, tag, fieldsTerm l]) = .ok (Term.list Q)) ∧
            ∀ n, K + 4 ≤ n → Erlang.lists.«foldl/3» (D (n + 2))
              (.function false "Elixir.Module.Types.Descr" "-map_split_key_line/5-fun-0-" 2 #[])
              acc (Term.list Q) = .ok acc')))) ∧
      FieldValue (F (j + 2 ^ P.length)) acc' ∧
      ∀ o, FieldSem den acc' o ↔ FieldSem den acc o ∨
        ∃ w, FieldSem den field o ∧ denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ∧
          ∀ p ∈ P, ¬MPairIn B den p o w := by
  have one : 1 ≤ 2 ^ P.length := Nat.one_le_two_pow
  have nr' : ∃ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true :=
    let ⟨w, hw⟩ := nr; ⟨w, (sr w).mpr hw⟩
  have hv₀ := hv
  have ha₀ := ha
  obtain ⟨t₁, o₁, rfl, h₁⟩ := hv
  obtain ⟨t₂, o₂, rfl, h₂⟩ := ha
  obtain ⟨c, hc, rc, sc⟩ := field_opt_union_valUni (den := den) rfl rfl
    (lvl_le mono (Nat.zero_le j) (inB h₁)) h₂ [] (ops j (by omega))
  have rc' : ∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«field_opt_union/3» (D (n + 2)) (.tuple #[t₁, boolAtom o₁])
      (.tuple #[t₂, boolAtom o₂]) (.map []) = .ok (.tuple #[c, boolAtom (o₁ || o₂)]) := fun n hn => rc _ (by omega)
  by_cases eq : Term.compare (Term.fuel (.tuple #[c, boolAtom (o₁ || o₂)]) (.tuple #[t₂, boolAtom o₂]))
      (.tuple #[c, boolAtom (o₁ || o₂)]) (.tuple #[t₂, boolAtom o₂]) = .eq
  · refine ⟨_, _, rc', Or.inl ⟨eq, rfl⟩, fv_lvl mono (by omega) ha₀, fun o => ⟨Or.inl, fun h => h.elim id fun ⟨w, hf, _⟩ => ?_⟩⟩
    exact (@fieldSem_cmpL F V den resp (j + 1) j _ _ _ _ hc h₂ eq o).mp ((sc o).mpr (Or.inl hf))
  obtain ⟨s, rs, ss⟩ := bool_unifPK (K := K + 4) fun m hm => mkeeps_fullO (den := den) ob mz (m := m) hm P hP hPr sl hr sr nr
  cases s
  · obtain ⟨Q, rQ, qQ, -, -, lQ, sQ⟩ := mproject_pairsOU ob mz P hP hv₀ hr nr'
    obtain ⟨u, hu, ru, su⟩ := munion_fieldsPK mono inB ops Q (fun p mp => by
      obtain ⟨f, b, e, hf, -⟩ := qQ p mp
      exact ⟨f, b, e, hf⟩) ha₀ (by omega)
    refine ⟨_, u, rc', Or.inr ⟨eq, Bool.false, fun n hn => rs _ (by omega), Or.inr ⟨rfl, Q,
      fun n hn => rQ _ (by omega), fun n hn => ru (n + 1) (by omega)⟩⟩, fv_lvl mono (by omega) hu, fun o => ?_⟩
    rw [su]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨p, mp, f, b, rfl, hy⟩
      obtain ⟨f', b', e, -, -, w, hw⟩ := qQ _ mp
      simp only [Term.tuple.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      exact ⟨w, (sQ o w).mp ⟨_, mp, mpairIn_iff.mpr ⟨hy, hw⟩⟩⟩
    · rintro ⟨w, h⟩
      obtain ⟨p, mp, hp⟩ := (sQ o w).mpr h
      obtain ⟨f, b, rfl, hy, -⟩ := hp
      exact ⟨_, mp, f, b, rfl, hy⟩
  · obtain ⟨w₀, hw₀, out⟩ := ss.mp rfl
    refine ⟨_, _, rc', Or.inr ⟨eq, Bool.true, fun n hn => rs _ (by omega), Or.inl ⟨rfl, rfl⟩⟩,
      ⟨c, _, rfl, lvl_le mono (by omega) hc⟩, fun o => ?_⟩
    rw [sc, or_comm]
    refine or_congr Iff.rfl ⟨fun hy => ⟨w₀, hy, hw₀, fun p mp hp => ?_⟩, fun ⟨_, hy, _⟩ => hy⟩
    obtain ⟨f, nb, rfl, -, hnb⟩ := hp
    rw [out _ mp f nb rfl] at hnb
    cases hnb

/-- `mline_stepL`, the same at every call depth from a bound on. -/
theorem mline_stepPK (a : String) {L : Term} (hL : MLine B L)
    (ne : ∃ w, InMLine den L w) {acc : Term} {j : Nat} (ha : FieldValue (F j) acc) (hj : j + lineCost L ≤ M) :
    ∃ acc', (∀ n, K + 4 ≤ n → (D (n + 3)).pure
        (.function false "Elixir.Module.Types.Descr" "-map_dnf_fetch_static/2-fun-0-" 2 #[.atom a])
        #[L, acc] = .ok acc') ∧ FieldValue (F (j + lineCost L)) acc' ∧
      ∀ o, FieldSem den acc' o ↔ FieldSem den acc o ∨ LongM den L a o := by
  obtain ⟨tag, l, negs, rfl, g, sl, lits⟩ := hL
  rw [lineCost_eq] at hj ⊢
  obtain ⟨w₀, hw₀⟩ := ne
  obtain ⟨hm₀, hn₀⟩ := inMLine_iff.mp hw₀
  obtain ⟨k, run, ⟨f, b, ef', hf, hb⟩, rest, sem⟩ := pop_pairO (den := den) ob g sl a
  simp only [Term.tuple.injEq] at ef'
  obtain ⟨rfl, rfl, -⟩ := ef'
  have split₀ := (msem_atO ob g l a w₀).mp hm₀
  have pureE : ∀ n, (D (n + 3)).pure (.function false "Elixir.Module.Types.Descr" "-map_dnf_fetch_static/2-fun-0-" 2
      #[.atom a]) #[.tuple #[tag, fieldsTerm l, Term.list negs], acc] =
      Elixir.Module.Types.Descr.«-map_dnf_fetch_static/2-fun-0-/3» (D (n + 2)) (.atom a)
        (.tuple #[tag, fieldsTerm l, Term.list negs]) acc := fun n => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_dnf_fetch_static/2-fun-0-/2».pure]
  by_cases nn : negs = []
  · subst nn
    obtain ⟨t₁, o₁, e₁, h₁⟩ := hf
    obtain ⟨t₂, o₂, e₂, h₂⟩ := ha
    obtain ⟨c, hc, rc, sc⟩ := field_opt_union_valUni (den := den) e₁ e₂
      (lvl_le mono (Nat.zero_le j) (inB h₁)) h₂ [] (ops j (by simp at hj; omega))
    refine ⟨.tuple #[c, boolAtom (o₁ || o₂)], fun n hn => ?_, ⟨c, _, rfl, lvl_le mono (by simp) hc⟩, fun o => ?_⟩
    · rw [pureE]
      simp [Elixir.Module.Types.Descr.«-map_dnf_fetch_static/2-fun-0-/3»,
        Elixir.Module.Types.Descr.«map_split_key_line/5», run, rc (n + 2) (by omega)]
    · rw [sc, or_comm]
      refine or_congr Iff.rfl ⟨fun ho => long_of_restO ob a g (P := []) (by simp) (fun w => by simp) ho split₀.2
        (by simp), ?_⟩
      rintro ⟨w, hw, rfl⟩
      exact ((msem_atO ob g l a w).mp (inMLine_iff.mp hw).1).1
  · have nnil : Term.list negs ≠ .nil := by cases negs <;> simp_all [Term.list]
    obtain ⟨r, rr, ⟨rfl, N, mN, hN⟩ | ⟨P, rfl, hP, lP, sP⟩⟩ := msplit_negsO (den := den) ob a negs lits []
    · refine ⟨acc, fun n hn => ?_, fv_lvl mono (Nat.le_add_right _ _) ha, fun o => ⟨fun h => Or.inl h, fun h => h.elim id fun ⟨w, hw, _⟩ =>
        absurd (hN w) ((inMLine_iff.mp hw).2 N mN)⟩⟩
      rw [pureE]
      simp only [Elixir.Module.Types.Descr.«-map_dnf_fetch_static/2-fun-0-/3»]
      rw [Elixir.Module.Types.Descr.«map_split_key_line/5».eq_def]
      split
      · exact absurd ‹_› nnil
      · simp [run, Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr]
    simp only [List.append_nil] at rr
    have hPr : ∀ p ∈ P, MRestLit B den p := fun p mp => by
      obtain ⟨-, f, k, ntag, nl, rfl, -, snl, -, rest⟩ := hP p mp
      exact ⟨f, k, ntag, nl, rfl, snl, rest⟩
    obtain ⟨full, acc', rfull, hrun, hacc, sacc⟩ := mproj_valuePK ob mz mono inB ops resp P (fun p mp => (hP p mp).1)
      hPr (fieldsV_eraseKey (a := a) sl) hb rest ⟨_, split₀.2⟩ hf ha (j := j) (by rw [lP]; omega)
    refine ⟨acc', fun n hn => ?_, fv_lvl mono (by rw [lP]; omega) hacc, fun o => ?_⟩
    · rw [pureE]
      simp only [Elixir.Module.Types.Descr.«-map_dnf_fetch_static/2-fun-0-/3»]
      rw [Elixir.Module.Types.Descr.«map_split_key_line/5».eq_def]
      split
      · exact absurd ‹_› nnil
      · have rfull := rfull n hn
        rcases hrun with ⟨eq, rfl⟩ | ⟨ne, s, rk, ⟨rfl, rfl⟩ | ⟨rfl, Q, rQ, rf⟩⟩
        · cases P with
          | nil => simp [run, Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr, rfull,
              Erlang.erlang.«==/2», eq, Term.list]
          | cons p P => simp [run, Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr, rfull,
              Erlang.erlang.«==/2», eq, Term.list]
        · have rk := rk n hn
          cases P with
          | nil => simp [run, Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr, rfull,
              Erlang.erlang.«==/2», ne, rk, Lynx.Term.isMember, boolAtom, Term.list, Erlang.erlang.«/=/2», Lynx.Except.andAlso]
          | cons p P => simp [run, Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr, rfull,
              Erlang.erlang.«==/2», ne, rk, Lynx.Term.isMember, boolAtom, Term.list, Erlang.erlang.«/=/2», Lynx.Except.andAlso]
        · have rk := rk n hn
          have rQ := rQ n hn
          have rf := rf n hn
          cases P with
          | nil => simp [run, Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr, rfull,
              Erlang.erlang.«==/2», ne, rk, rQ, rf, Lynx.Term.isMember, boolAtom, Term.list, Erlang.erlang.«/=/2», Lynx.Except.andAlso]
          | cons p P => simp [run, Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr, rfull,
              Erlang.erlang.«==/2», ne, rk, rQ, rf, Lynx.Term.isMember, boolAtom, Term.list, Erlang.erlang.«/=/2», Lynx.Except.andAlso]
    · rw [sacc]
      refine or_congr Iff.rfl ⟨fun ⟨w', hf', hr', out⟩ => long_of_restO ob a g hP sP hf' ((rest w').mp hr') out, ?_⟩
      rintro ⟨w, hw, rfl⟩
      obtain ⟨hmw, hnw⟩ := inMLine_iff.mp hw
      obtain ⟨hfw, hrw⟩ := (msem_atO ob g l a w).mp hmw
      exact ⟨eraseK a w, hfw, (rest _).mpr hrw, fun p mp hp => by
        obtain ⟨N, mN, hN⟩ := (sP w).mpr ⟨p, mp, hp⟩
        exact hnw N mN hN⟩

/-- `mdnf_fetchL`, the same at every call depth from a bound on. -/
theorem mdnf_fetchPK (a : String) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hM : fcost lines ≤ M) :
    ∃ Fv, (∀ n, K + 4 ≤ n →
        Elixir.Module.Types.Descr.«map_dnf_fetch_static/2» (D (n + 3)) (Term.list lines) (.atom a) = .ok Fv) ∧
      FieldValue (F (fcost lines)) Fv ∧ ∀ o, FieldSem den Fv o ↔ ∃ L ∈ lines, LongM den L a o := by
  obtain ⟨Fv, ⟨hF, sF⟩, run⟩ := foldl_rel_atBU (K := K + 7) "Elixir.Module.Types.Descr" "-map_dnf_fetch_static/2-fun-0-"
    #[.atom a] (fun pre acc => FieldValue (F (fcost pre)) acc ∧ ∀ o, FieldSem den acc o ↔ ∃ L ∈ pre, LongM den L a o) lines
    (fun pre L acc ⟨rst, ex⟩ ⟨ha, sa⟩ => by
      have mL : L ∈ lines := by rw [← ex]; simp
      have cost : fcost pre + lineCost L + fcost rst = fcost lines := by
        rw [← ex, fcost_append, fcost_cons]; omega
      obtain ⟨acc', run, hacc, sacc⟩ := mline_stepPK ob mz mono inB ops resp a (hl L mL).1 (hl L mL).2 ha (by omega)
      refine ⟨acc', ⟨by rw [fcost_append, fcost_cons, show fcost [] = 0 from rfl, Nat.add_zero]; exact hacc, fun o => ?_⟩,
        fun m hm => ?_⟩
      · rw [sacc, sa]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro (⟨L', mL', h⟩ | h)
          · exact ⟨L', Or.inl mL', h⟩
          · exact ⟨L, Or.inr rfl, h⟩
        · rintro ⟨L', mL' | rfl, h⟩
          · exact Or.inl ⟨L', mL', h⟩
          · exact Or.inr h
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
        exact run k (by omega))
    _ ⟨(let ⟨t, o, e, ht⟩ := (none_fieldO (den := den) ob).1; ⟨t, o, e, inB ht⟩ : FieldValue (F 0) _), fun o => by simp [(none_fieldO (den := den) ob).2 o]⟩
  exact ⟨Fv, fun n hn => by simpa [Elixir.Module.Types.Descr.«map_dnf_fetch_static/2»] using run (n + 3) (by omega),
    hF, sF⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_box/6` over the leveled classes of a group (`RecGroupDPutB`), with results fixed at every call depth
from a bound on. Only the results that are named outside the runs need to be fixed; the runs themselves may use the
per-depth lemmas. -/

/-- Strictly sorted lists with the same elements are equal. -/
theorem sak_uniqPK : ∀ {l₁ l₂ : List Term}, SAK l₁ → SAK l₂ → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, e => absurd ((e b).mpr List.mem_cons_self) (by simp)
  | a :: _, [], _, _, e => absurd ((e a).mp List.mem_cons_self) (by simp)
  | a :: t₁, b :: t₂, h₁, h₂, e => by
    have h₁' := List.pairwise_cons.mp h₁
    have h₂' := List.pairwise_cons.mp h₂
    have ab : a = b := by
      by_cases ne : a = b
      · exact ne
      exfalso
      have ma : a ∈ t₂ := by
        rcases List.mem_cons.mp ((e a).mp List.mem_cons_self) with h | h
        · exact absurd h ne
        · exact h
      have mb : b ∈ t₁ := by
        rcases List.mem_cons.mp ((e b).mpr List.mem_cons_self) with h | h
        · exact absurd h.symm ne
        · exact h
      exact cmp_lt_ne (cmp_lt_trans (h₁'.1 b mb) (h₂'.1 a ma)) rfl
    subst ab
    congr 1
    refine sak_uniqPK h₁'.2 h₂'.2 fun x => ⟨fun m => ?_, fun m => ?_⟩
    · rcases List.mem_cons.mp ((e x).mp (List.mem_cons_of_mem _ m)) with rfl | h
      · exact absurd (h₁'.1 _ m) (fun h => cmp_lt_ne h rfl)
      · exact h
    · rcases List.mem_cons.mp ((e x).mpr (List.mem_cons_of_mem _ m)) with rfl | h
      · exact absurd (h₂'.1 _ m) (fun h => cmp_lt_ne h rfl)
      · exact h

theorem map_atom_injPK : ∀ {A B : List String}, A.map Term.atom = B.map Term.atom → A = B
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: A, b :: B, h => by
    simp only [List.map_cons, List.cons.injEq, Term.atom.injEq] at h
    rw [h.1, map_atom_injPK h.2]

section
variable {E : Term → Prop}

/-- The named keys of `map_update_box/6`, the same at every call depth (see `box_named`). -/
theorem box_namedPK (lines : List Term) (hl : ∀ L ∈ lines, MLine E L) (AK : List String) :
    ∃ NK : List String, NK.Nodup ∧ SAK (NK.map Term.atom) ∧ (∀ s ∈ AK, s ∈ NK) ∧
      (∀ L ∈ lines, ∀ s, LineNames L s → s ∈ NK) ∧ (∀ s ∈ NK, s ∈ AK ∨ ∃ L ∈ lines, LineNames L s) ∧
      ∀ m, ∃ X : List Term, Erlang.lists.«foldl/3» (D (m + 3))
          (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-3-" 2 #[]) (Term.list (AK.map Term.atom))
          (Term.list lines) = .ok (Term.list X) ∧
        Erlang.lists.«usort/1» (Term.list X) = .ok (Term.list (NK.map Term.atom)) := by
  obtain ⟨-, NK, -, -, nd, sa, ak, ln, or⟩ := box_named (E := E) 0 lines hl AK
  refine ⟨NK, nd, sa, ak, ln, or, fun m => ?_⟩
  obtain ⟨X', NK', rX', rNK', -, sa', ak', ln', or'⟩ := box_named (E := E) m lines hl AK
  have e : NK' = NK := map_atom_injPK (sak_uniqPK sa' sa fun x => by
    constructor <;> intro hx <;> obtain ⟨s, ms, rfl⟩ := List.mem_map.mp hx <;> refine List.mem_map_of_mem ?_
    · rcases or' s ms with h | ⟨L, mL, h⟩
      · exact ak s h
      · exact ln L mL s h
    · rcases or s ms with h | ⟨L, mL, h⟩
      · exact ak' s h
      · exact ln' L mL s h)
  subst e
  exact ⟨X', rX', rNK'⟩

end

section
variable {E E' Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

theorem box_filterPK (ef : LB E Ty V den K) {lines : List Term} {v : Term} {ks : List String}
    (Q : List Term) (uQ : ∀ q ∈ Q, ∃ s, s ∈ ks ∧ KeyUpd E den lines v s q) :
    ∃ Q', (∀ m, K ≤ m → Erlang.lists.«filter/2» (D (m + 1)) (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-5-" 1 #[])
        (Term.list Q) = .ok (Term.list Q')) ∧ Q'.Sublist Q ∧
      (∀ q ∈ Q, (∃ o, FieldSem den (updNew q) o) → q ∈ Q') ∧ ∀ q ∈ Q', ∃ o, FieldSem den (updNew q) o := by
  classical
  let res : Term → Bool := fun q => decide (∃ o, FieldSem den (updNew q) o)
  refine ⟨Q.filter res, fun m hm => filter_list _ _ _ _ res Q fun q mq => ?_, List.filter_sublist,
    fun q mq h => List.mem_filter.mpr ⟨mq, by simp [res, h]⟩, fun q mq => by
      have := (List.mem_filter.mp mq).2; simpa [res] using this⟩
  obtain ⟨s, -, old, new, rfl, -, -, hnew, -⟩ := uQ q mq
  obtain ⟨b, rb, sb⟩ := field_empty_valB ef hm hnew
  rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_box/6-fun-5-/1».pure]
  simp only [Elixir.Module.Types.Descr.«-map_update_box/6-fun-5-/1», rb, Lynx.Except.ok_bind]
  cases b
  · have : ∃ o, FieldSem den new o := Classical.byContradiction fun h => by
      have := sb.mpr fun o ho => h ⟨o, ho⟩; cases this
    simp [Erlang.erlang.«not/1», boolAtom, res, updNew, this]
  · have : ¬∃ o, FieldSem den new o := fun ⟨o, ho⟩ => sb.mp rfl o ho
    simp [Erlang.erlang.«not/1», boolAtom, res, updNew, this]




/-- The fold of `map_update_box/6` storing each update, when not replacing: the old field, the field of the key,
united with the new one. -/

theorem box_storePK (ef : LC E E' Ty V den K) {P : List (Term × Term)} (sP : FieldsV E P)
    (Q : List Term) (uQ : ∀ q ∈ Q, ∃ (s : String) (old new : Term), q = .tuple #[.atom s, old, new] ∧
      FieldValue E old ∧ FieldValue E new ∧ ∃ f, mapLookup P (.atom s) = some f ∧ ∀ o, FieldSem den old o ↔ FieldSem den f o)
    (nQ : (Q.map updKey).Nodup) :
    ∃ P2, (∀ m, K ≤ m → Erlang.lists.«foldl/3» (D (m + 1)) (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-11-" 2
        #[.atom "false"]) (fieldsTerm P) (Term.list Q) = .ok (fieldsTerm P2)) ∧ FieldsV E' P2 ∧
      (∀ s, mapLookup P2 (.atom s) = none ↔ mapLookup P (.atom s) = none) ∧
      ∀ s o, (∃ f, mapLookup P2 (.atom s) = some f ∧ FieldSem den f o) ↔
        (∃ f, mapLookup P (.atom s) = some f ∧ FieldSem den f o) ∨
        ∃ q ∈ Q, ∃ old new, q = .tuple #[.atom s, old, new] ∧ FieldSem den new o := by
  obtain ⟨r, ⟨P2, rfl, sP2, keys, look⟩, run⟩ := foldl_rel_atBU (K := K + 1) "Elixir.Module.Types.Descr"
    "-map_update_box/6-fun-11-" #[.atom "false"]
    (fun pre a => ∃ P2, a = fieldsTerm P2 ∧ FieldsV E' P2 ∧
      (∀ s, mapLookup P2 (.atom s) = none ↔ mapLookup P (.atom s) = none) ∧ ∀ s o,
      (∃ f, mapLookup P2 (.atom s) = some f ∧ FieldSem den f o) ↔
        (∃ f, mapLookup P (.atom s) = some f ∧ FieldSem den f o) ∨
        ∃ q ∈ pre, ∃ old new, q = .tuple #[.atom s, old, new] ∧ FieldSem den new o) Q
    (fun pre q a ⟨rest, e⟩ ⟨P2, ha, sP2, keys, look⟩ => by
      subst ha
      have mq : q ∈ Q := by rw [← e]; simp
      obtain ⟨s, old, new, rfl, ⟨t₁, o₁, rfl, h₁⟩, ⟨t₂, o₂, rfl, h₂⟩, f₀, lf₀, sf₀⟩ := uQ _ mq
      -- No update before has the key.
      have fresh : ∀ q' ∈ pre, updKey q' ≠ .atom s := by
        have := nQ; rw [← e, List.map_append, List.map_cons] at this
        intro q' mq' eq
        exact (List.nodup_append.mp this).2.2 _ (List.mem_map_of_mem mq') _ List.mem_cons_self
          (eq.trans (by simp [updKey]))
      obtain ⟨t, ht, rt, st⟩ := field_opt_union_valUni (den := den) (oa := (ef.optAt []).toU) rfl rfl h₁ h₂ []
      obtain ⟨P3, rP3, sP3, -, look3⟩ := store_val s ⟨t, _, rfl, ht⟩ sP2
      refine ⟨_, ⟨P3, rfl, sP3, fun s' => ?_, fun s' o => ?_⟩, fun m hm => ?_⟩
      · rw [look3 s']
        by_cases es : s = s'
        · subst es; simp [lf₀]
        · simp only [es, ↓reduceIte]; exact keys s'
      · rw [look3 s']
        by_cases es : s = s'
        · subst es
          simp only [↓reduceIte, Option.some.injEq, exists_eq_left']
          rw [st, sf₀]
          constructor
          · rintro (h | h)
            · exact Or.inl ⟨f₀, lf₀, h⟩
            · exact Or.inr ⟨.tuple #[.atom s, .tuple #[t₁, boolAtom o₁], .tuple #[t₂, boolAtom o₂]], by simp, _, _, rfl, h⟩
          · rintro (⟨f, lf, h⟩ | ⟨q', mq', old', new', e', h⟩)
            · rw [lf₀] at lf; cases lf; exact Or.inl h
            · rcases List.mem_append.mp mq' with mq' | mq'
              · exact absurd (by rw [e']; simp [updKey]) (fresh q' mq')
              · simp at mq'; subst mq'
                obtain ⟨-, -, e₃⟩ := tuple3_inj e'
                rw [e₃]; exact Or.inr h
        · simp only [es, ↓reduceIte]
          rw [look s' o]
          constructor
          · rintro (h | ⟨q', mq', old', new', e', h⟩)
            · exact Or.inl h
            · exact Or.inr ⟨q', by simp [mq'], old', new', e', h⟩
          · rintro (h | ⟨q', mq', old', new', e', h⟩)
            · exact Or.inl h
            · rcases List.mem_append.mp mq' with mq' | mq'
              · exact Or.inr ⟨q', mq', old', new', e', h⟩
              · simp at mq'; subst mq'
                obtain ⟨e₁, -, -⟩ := tuple3_inj e'
                exact absurd (Term.atom.inj e₁) es
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_box/6-fun-11-/2».pure]
        simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-11-/3», Lynx.Term.isMember, rt k (by omega), rP3])
    (fieldsTerm P) ⟨P, rfl, FieldsV.mono (fun _ h => ef.inc h) sP, fun s => Iff.rfl, fun s o => by simp⟩
  exact ⟨P2, fun m hm => run (m + 1) (by omega), sP2, keys, look⟩




/-- `opt_difference/2` of two types holding only maps: the maps of the first outside the second. -/

theorem unset_fieldsPK (ef : LB E Ty V den K) (ks : List String) {nt : Term} (hnt : E nt) (R : List Term)
    (hR : ∀ r ∈ R, ∃ s, r = .atom s) :
    ∃ l, (∀ m, Erlang.lists.«foldl/3» (D (m + 1)) (.function false "Elixir.Module.Types.Descr" "-map_update_box_unset/4-fun-1-" 2
        #[Term.list (ks.map Term.atom), nt]) .nil (Term.list R) = .ok (fieldsTerm l)) ∧ FieldsV E l ∧
      ∀ s, (.atom s ∈ R → mapLookup l (.atom s) = some (unsetField ks nt s)) ∧
        (.atom s ∉ R → mapLookup l (.atom s) = none) := by
  obtain ⟨r, ⟨l, rfl, sl, look⟩, run⟩ := foldl_rel_atU (K := 0) "Elixir.Module.Types.Descr"
    "-map_update_box_unset/4-fun-1-" #[Term.list (ks.map Term.atom), nt]
    (fun pre a => ∃ l, a = fieldsTerm l ∧ FieldsV E l ∧ ∀ s, (.atom s ∈ pre → mapLookup l (.atom s) = some (unsetField ks nt s)) ∧
        (.atom s ∉ pre → mapLookup l (.atom s) = none)) R
    (fun pre x a mx ⟨l, ha, sl, look⟩ => by
      subst ha
      obtain ⟨s, rfl⟩ := hR x mx
      have hf : FieldValue E (unsetField ks nt s) := by
        unfold unsetField; split
        · exact ⟨nt, Bool.true, rfl, hnt⟩
        · exact ⟨_, Bool.true, rfl, ef.term⟩
      obtain ⟨l', rl', sl', -, look'⟩ := store_val s hf sl
      refine ⟨_, ⟨l', rfl, sl', fun s' => ⟨fun m' => ?_, fun m' => ?_⟩⟩, fun m _ => ?_⟩
      · rw [look' s']
        by_cases e : s = s'
        · subst e; simp
        · rw [ite_eq_right e]
          exact (look s').1 (by
            rcases List.mem_append.mp m' with m' | m'
            · exact m'
            · simp at m'; exact absurd m'.symm e)
      · rw [look' s']
        have e : s ≠ s' := fun h => m' (by simp [h])
        rw [ite_eq_right e]
        exact (look s').2 (fun h => m' (List.mem_append_left _ h))
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_box_unset/4-fun-1-/2».pure]
        have mem := member_atoms s ks
        by_cases sk : s ∈ ks
        · simp [Elixir.Module.Types.Descr.«-map_update_box_unset/4-fun-1-/4», mem, sk, Term.true]
          simpa [unsetField, sk] using rl'
        · simp [Elixir.Module.Types.Descr.«-map_update_box_unset/4-fun-1-/4», mem, sk, Term.false]
          simpa [unsetField, sk] using rl')
    (fieldsTerm []) ⟨[], rfl, ⟨by simp, by simp⟩, fun s => ⟨by simp, fun _ => by simp [mapLookup]⟩⟩
  exact ⟨l, fun m => by simpa [fieldsTerm, Term.list] using run (m + 1) (by omega), sl, look⟩





/-- The tag of `map_update_box_unset/4`: the type at the given domains, anything elsewhere. -/
theorem unset_tagPK (ef : LB E Ty V den K) {nt : Term} (hnt : E nt) (Ds : List String)
    (hD : ∀ d ∈ Ds, d ∈ domainKinds) :
    ∃ T, (∀ m, Erlang.lists.«foldl/3» (D (m + 2))
        (.function false "Elixir.Module.Types.Descr" "-map_update_box_unset/4-fun-0-" 2 #[nt]) (.atom "open")
        (Term.list (Ds.map Term.atom)) = .ok T) ∧ TagV E T ∧
      ∀ kind ∈ domainKinds, ∀ x, den (tagType T kind) x ↔ (kind ∈ Ds → den nt x) := by
  obtain ⟨T, ⟨gT, sT⟩, run⟩ := foldl_rel_atU (K := 2) "Elixir.Module.Types.Descr"
    "-map_update_box_unset/4-fun-0-" #[nt]
    (fun pre a => TagV E a ∧ ∀ kind ∈ domainKinds, ∀ x, den (tagType a kind) x ↔ (.atom kind ∈ pre → den nt x))
    (Ds.map Term.atom)
    (fun pre x a mx ⟨g, sa⟩ => by
      obtain ⟨d, md, rfl⟩ := List.mem_map.mp mx
      obtain ⟨T', rT', gT', sT'⟩ := replace_domain_anyPK ef g (hD d md) hnt
      refine ⟨T', ⟨gT', fun kind mk x => ?_⟩, fun m hm => ?_⟩
      · rw [sT' kind mk x]
        by_cases e : kind = d
        · subst e; simp
        · simp only [e, ↓reduceIte]
          rw [sa kind mk x]
          simp [e]
      · obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
        rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_box_unset/4-fun-0-/2».pure]
        simpa [Elixir.Module.Types.Descr.«-map_update_box_unset/4-fun-0-/3»] using rT' j)
    (.atom "open") ⟨Or.inl rfl, fun kind _ x => by simp [tagType, ef.den_term x]⟩
  exact ⟨T, fun m => run (m + 2) (by omega), gT, fun kind mk x => by rw [sT kind mk x]; simp⟩




/-- `opt_negation/1` of `term()` or a static type of maps, the same at every call depth from `K`. -/
theorem opt_neg_valPK (ef : LC E E' Ty V den K) {v : Term} (hv : E v)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z) :
    ∃ c, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«opt_negation/1» (D m) v = .ok c) ∧ E' c ∧
      ∀ x, den c x ↔ ¬den v x := by
  rcases sv with rfl | ⟨Z, rfl⟩
  · refine ⟨.map [], fun m hm => ?_, ef.lb'.none, fun x => ⟨fun h => absurd h (ef.den_none x), fun h => absurd (ef.den_term x) h⟩⟩
    rw [Elixir.Module.Types.Descr.«opt_negation/1».eq_def]; simp
  · obtain ⟨c, hc, run, sem⟩ := (ef.optAt []).opt_diffU ef.term hv
    refine ⟨c, fun m hm => ?_, hc, fun x => by rw [sem]; simp [ef.den_term x]⟩
    rw [Elixir.Module.Types.Descr.«opt_negation/1».eq_def]
    simpa [Elixir.Module.Types.Descr.«opt_difference/2», Elixir.Module.Types.Descr.«term/0», unfold_map] using run m hm

/-- `map_update_box_unset/4` on the updated keys, the updated domains, and the named atoms. -/
theorem box_unsetPK (ef : LC E E' Ty V den K) (ks AK Ds : List String)
    (hD : ∀ d ∈ Ds, d ∈ domainKinds) {v : Term} (hv : E v) (sv : v = .atom "term" ∨ ∃ Z, v = .map Z) :
    ∃ b, (∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«map_update_box_unset/4» (D (m + 2)) (Term.list (ks.map Term.atom))
        (Term.list (Ds.map Term.atom)) (Term.list (AK.map Term.atom)) v = .ok b) ∧ MField E' b ∧ LitsLe 1 b ∧
      ∀ w, denMF Ty den b w = Bool.true ↔ UnsetSemD den ks AK Ds v w := by
  obtain ⟨nt, rnt, hnt, snt⟩ := opt_neg_valPK ef hv sv
  obtain ⟨T, rT, gT, sT⟩ := unset_tagPK ef.lb' hnt Ds hD
  obtain ⟨R, rR, -, mR⟩ := usort_atoms (ks.map Term.atom ++ AK.map Term.atom) (fun k mk => by
    rcases List.mem_append.mp mk with mk | mk <;> obtain ⟨s, -, rfl⟩ := List.mem_map.mp mk <;> exact ⟨s, rfl⟩)
  obtain ⟨l, rl, sl, look⟩ := unset_fieldsPK ef.lb' ks hnt R (fun r mr => by
    have := (mR r).mp mr
    rcases List.mem_append.mp this with mk | mk <;> obtain ⟨s, -, rfl⟩ := List.mem_map.mp mk <;> exact ⟨s, rfl⟩)
  obtain ⟨b, rb, fb, lb, sb⟩ := map_new_leafB ef.lb' gT sl
  refine ⟨b, fun m hm => ?_, fb, lb, fun w => (sb w).trans ?_⟩
  · simp [Elixir.Module.Types.Descr.«map_update_box_unset/4», rnt (m + 2) (by omega), rT m, append_list, rR, rl (m + 1), rb]
  · have inR : ∀ s, .atom s ∈ R ↔ s ∈ ks ∨ s ∈ AK := fun s => by
      rw [mR]; simp
    rw [msem_keys]
    constructor
    · intro h
      refine ⟨fun s hs => ?_, fun k i dk => ?_⟩
      · have := h (.atom s)
        simp only [KeyAllow, FSem] at this
        by_cases r : .atom s ∈ R
        · rw [(look s).1 r] at this
          have sk : s ∈ ks := by
            rcases hs with hs | ⟨-, hs, ha⟩
            · exact hs
            · exact absurd ((inR s).mp r) (by simp [hs, ha])
          simp only [unsetField, sk, ↓reduceIte] at this
          rw [show (Term.atom "true") = boolAtom Bool.true from rfl, fieldSem_mk] at this
          rcases this with ⟨h, -⟩ | ⟨x, h, hx⟩
          · exact Or.inl h
          · exact Or.inr ⟨x, h, (snt x).mp hx⟩
        · rw [(look s).2 r] at this
          simp only at this
          have ua : "atom" ∈ Ds := by
            rcases hs with hs | ⟨hu, -⟩
            · exact absurd ((inR s).mpr (Or.inl hs)) r
            · exact hu
          rcases (tagSem_iffB ef.lb' gT "atom" _).mp this with h | ⟨x, h, hx⟩
          · exact Or.inl h
          · exact Or.inr ⟨x, h, (snt x).mp ((sT "atom" (by simp [domainKinds]) x).mp hx ua)⟩
      · have := h (.dom k i)
        simp only [KeyAllow] at this
        rcases (tagSem_iffB ef.lb' gT _ _).mp this with h | ⟨x, h, hx⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, h, (snt x).mp ((sT _ (domKind_mem k) x).mp hx dk)⟩
    · intro ⟨h, hd⟩ q
      cases q with
      | atom s =>
        simp only [KeyAllow, FSem]
        by_cases r : .atom s ∈ R
        · rw [(look s).1 r]
          simp only
          unfold unsetField
          by_cases sk : s ∈ ks
          · simp only [sk, ↓reduceIte]
            rw [show (Term.atom "true") = boolAtom Bool.true from rfl, fieldSem_mk]
            rcases h s (Or.inl sk) with h | ⟨x, h, hx⟩
            · exact Or.inl ⟨h, rfl⟩
            · exact Or.inr ⟨x, h, (snt x).mpr hx⟩
          · simp only [sk, ↓reduceIte]
            rw [show (Term.atom "true") = boolAtom Bool.true from rfl, fieldSem_mk]
            cases w (.atom s) with
            | none => exact Or.inl ⟨rfl, rfl⟩
            | some x => exact Or.inr ⟨x, rfl, ef.den_term x⟩
        · rw [(look s).2 r]
          simp only
          rw [tagSem_iffB ef.lb' gT]
          cases o : w (.atom s) with
          | none => exact Or.inl rfl
          | some x =>
            refine Or.inr ⟨x, rfl, (sT "atom" (by simp [domainKinds]) x).mpr fun hu => ?_⟩
            have nk : s ∉ ks ∧ s ∉ AK := by
              constructor <;> intro m' <;> exact r ((inR s).mpr (by simp [m']))
            rcases h s (Or.inr ⟨hu, nk⟩) with h | ⟨y, h, hy⟩
            · rw [o] at h; cases h
            · rw [o] at h; cases h; exact (snt x).mpr hy
      | dom k i =>
        simp only [KeyAllow]
        rw [tagSem_iffB ef.lb' gT]
        cases o : w (.dom k i) with
        | none => exact Or.inl rfl
        | some x =>
          refine Or.inr ⟨x, rfl, (sT _ (domKind_mem k) x).mpr fun dk => ?_⟩
          rcases hd k i dk with h | ⟨y, h, hy⟩
          · rw [o] at h; cases h
          · rw [o] at h; cases h; exact (snt x).mpr hy



end

section
variable {Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S)
include obT mono sub fT fN ops

/-- `map_opt_diff1L`, the same at every call depth from `K + 1`. -/
theorem map_opt_diff1PK {J mx my : Nat} (hJ : J + mapClimb mx my ≤ M) {a b : Term} (fa : MField (F J) a)
    (fb : MField (F J) b) (la : LitsLe mx a) (lb : LitsLe my b) :
    ∃ r, (∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«opt_difference/2» (D (m + 2)) (.map [(.atom "map", a)])
        (.map [(.atom "map", b)]) = .ok r) ∧ ((r = .map [] ∧ ∀ w, (denMF Ty den a w && !denMF Ty den b w) = Bool.false) ∨
        ∃ c, r = .map [(.atom "map", c)] ∧ MField (F (J + mapClimb mx my)) c ∧
          ∀ w, denMF Ty den c w = (denMF Ty den a w && !denMF Ty den b w)) := by
  have oe : OptSeen (LevelOpsC (fun i => F (J + i)) V den K (mapClimb mx my)) [] "map_difference"
      (MField (F (J + 0))) (MField (F (J + 0))) := fun _ _ S' _ _ _ i hi =>
    ⟨(ops S' (J + i) (by omega)).toD, (ops S' (J + i) (by omega)).toI, (ops S' (J + i) (by omega)).toU⟩
  obtain ⟨r, run0, -, k, d⟩ := opt_map_diff_climbU mx my obT (F := fun i => F (J + i)) (fun h => sub h)
    (fun h => mono h) (fun _ => fT _) (fun _ => fN _) fa fb la lb [] oe
  let g : Term → Term → Term → Term := fun _ _ _ => r
  have res : ∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«opt_difference/2» (D (m + 2)) (.map [(.atom "map", a)])
      (.map [(.atom "map", b)]) = .ok (.map (differenceStep g [(.atom "map", a)] (.atom "map", b))) := by
    intro m hm
    have run : Elixir.Module.Types.Descr.«opt_difference/4» (D m) (.atom "map") a b (.map []) = .ok r := by
      obtain ⟨n, rfl, hn⟩ := succ_of_le hm
      simpa [Elixir.Module.Types.Descr.«opt_difference/4»] using run0 n hn
    have step := difference_step m
      (.function false "Elixir.Module.Types.Descr" "-opt_difference/3-anonymous-0-" 3 #[.map []]) g [(.atom "map", a)]
      (.atom "map") b (fun v₁ hv => by
        simp [mapLookup] at hv; subst hv
        rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_difference/3-anonymous-0-/3».pure]
        simpa [Elixir.Module.Types.Descr.«-opt_difference/3-anonymous-0-/4»] using run)
    unfold Elixir.Module.Types.Descr.«opt_difference/2» Elixir.Module.Types.Descr.«opt_difference/3»
    simp [Erlang.erlang.«==/2», unfold_map, Erlang.erlang.«is_map_key/2»]
    unfold Elixir.Module.Types.Descr.«dynamic_difference/3»
    simp [Erlang.erlang.«==/2», Erlang.maps.«fold/3», step]
  refine ⟨_, res, ?_⟩
  cases kr : kept (.atom "map", r)
  · refine Or.inl ⟨by simp [differenceStep, mapLookup, g, kr], d kr⟩
  · obtain ⟨fr, sr⟩ := k kr
    exact Or.inr ⟨r, by simp [differenceStep, mapLookup, g, kr], fr, sr⟩

end

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4))
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
include ob mz obT mono sub fT fN ops inB

/-- The fold of `map_update_box/6` over the named keys: their fields over the lines, and the updates of those
among the updated keys, one level above the fields of the lines. -/
theorem box_fieldsPK (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) {v : Term} (hv : B v) (ks NK : List String)
    (nd : NK.Nodup) (hM : fcost lines + 1 ≤ M) :
    ∃ P Q, (∀ n, K + 4 ≤ n → Erlang.lists.«foldr/3» (D (n + 4))
        (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-4-" 2
          #[Term.list lines, Term.list (ks.map Term.atom), forceOp v])
        (.tuple #[.nil, .nil]) (Term.list (NK.map Term.atom)) = .ok (.tuple #[fieldsTerm P, Term.list Q])) ∧
      P.map Prod.fst = NK.map Term.atom ∧
      (∀ e ∈ P, ∃ s, e.1 = .atom s ∧ FieldValue (F (fcost lines + 1)) e.2 ∧ ∀ o, FieldSem den e.2 o ↔ ∃ L ∈ lines, LongM den L s o) ∧
      (∀ q ∈ Q, ∃ s, s ∈ ks ∧ KeyUpd (F (fcost lines + 1)) den lines v s q) ∧
      (∀ s ∈ NK, s ∈ ks → ∃ q ∈ Q, KeyUpd (F (fcost lines + 1)) den lines v s q) ∧ (Q.map updKey).Nodup ∧
      ∀ q ∈ Q, updKey q ∈ NK.map Term.atom := by
  obtain ⟨r, ⟨P, Q, rfl, hP, fP, uQ, cQ, kQ, nQ⟩, run⟩ := foldr_rel_atPK (K := K + 8) "Elixir.Module.Types.Descr"
    "-map_update_box/6-fun-4-" #[Term.list lines, Term.list (ks.map Term.atom), forceOp v]
    (fun suf a => ∃ P Q, a = .tuple #[fieldsTerm P, Term.list Q] ∧ P.map Prod.fst = suf ∧
      (∀ e ∈ P, ∃ s, e.1 = .atom s ∧ FieldValue (F (fcost lines + 1)) e.2 ∧ ∀ o, FieldSem den e.2 o ↔ ∃ L ∈ lines, LongM den L s o) ∧
      (∀ q ∈ Q, ∃ s, s ∈ ks ∧ KeyUpd (F (fcost lines + 1)) den lines v s q) ∧
      (∀ s, .atom s ∈ suf → s ∈ ks → ∃ q ∈ Q, KeyUpd (F (fcost lines + 1)) den lines v s q) ∧ (∀ q ∈ Q, updKey q ∈ suf) ∧
      (Q.map updKey).Nodup) (NK.map Term.atom)
    (fun pre x suf a e ⟨P, Q, ha, hP, fP, uQ, cQ, kQ, nQ⟩ => by
      subst ha
      have mx : x ∈ NK.map Term.atom := by rw [← e]; simp
      have xs : x ∉ suf := by
        have : (NK.map Term.atom).Nodup := List.pairwise_map.mpr (nd.imp fun h e => h (Term.atom.inj e))
        rw [← e] at this
        exact (List.nodup_cons.mp (List.nodup_append.mp this).2.1).1
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp mx
      obtain ⟨old, rold, hold0, sold⟩ := mdnf_fetchPK ob mz mono inB (fun i hi => (ops [] i hi).toU)
        (fun hi hj c d => obT.resp (sub hi) (sub hj) c d) s lines hl (by omega)
      have hold := fv_lvl mono (Nat.le_succ _) hold0
      have pureE : ∀ n a, (D (n + 4)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-4-" 2
          #[Term.list lines, Term.list (ks.map Term.atom), forceOp v]) #[.atom s, a] =
          Elixir.Module.Types.Descr.«-map_update_box/6-fun-4-/5» (D (n + 3)) (Term.list lines)
            (Term.list (ks.map Term.atom)) (forceOp v) (.atom s) a := fun n a => by
        rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_box/6-fun-4-/2».pure]
      have mem := member_atoms s ks
      by_cases sk : s ∈ ks
      · obtain ⟨F, rF, hF, sF⟩ := update_field_forcePK (lcF obT mono sub fT fN ops (i := fcost lines) (by omega))
          (lvl_le mono (Nat.zero_le _) (inB hv)) hold0
        obtain ⟨ft, fo, rfl, hft⟩ := hF
        refine ⟨_, ⟨(.atom s, old) :: P, .tuple #[.atom s, old, .tuple #[ft, boolAtom fo]] :: Q, rfl, by simp [hP],
          fun e me => ?_, fun q mq => ?_, fun s' ms' hs' => ?_, fun q mq => ?_, ?_⟩, fun m hm => ?_⟩
        · rcases List.mem_cons.mp me with rfl | me
          · exact ⟨s, rfl, hold, sold⟩
          · exact fP e me
        · rcases List.mem_cons.mp mq with rfl | mq
          · exact ⟨s, sk, old, _, rfl, hold, sold, ⟨ft, fo, rfl, hft⟩, sF⟩
          · exact uQ q mq
        · rcases List.mem_cons.mp ms' with e | ms'
          · cases e; exact ⟨_, List.mem_cons_self, old, _, rfl, hold, sold, ⟨ft, fo, rfl, hft⟩, sF⟩
          · obtain ⟨q, mq, hq⟩ := cQ s' ms' hs'
            exact ⟨q, List.mem_cons_of_mem _ mq, hq⟩
        · rcases List.mem_cons.mp mq with rfl | mq
          · simp [updKey]
          · exact List.mem_cons_of_mem _ (kQ q mq)
        · refine List.nodup_cons.mpr ⟨fun m => ?_, nQ⟩
          obtain ⟨q, mq, eq⟩ := List.mem_map.mp m
          obtain ⟨s', -, old', new', rfl, -⟩ := uQ q mq
          have := kQ _ mq
          simp only [updKey] at eq this
          rw [eq] at this
          exact xs this
        · obtain ⟨n, rfl⟩ : ∃ n, m = n + 4 := ⟨m - 4, by omega⟩
          rw [pureE]
          simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-4-/5», rold n (by omega), mem, sk, rF (n + 3) (by omega),
            Term.true, fieldsTerm_cons]
      · refine ⟨_, ⟨(.atom s, old) :: P, Q, rfl, by simp [hP], fun e me => ?_, uQ, fun s' ms' hs' => ?_,
          fun q mq => List.mem_cons_of_mem _ (kQ q mq), nQ⟩, fun m hm => ?_⟩
        · rcases List.mem_cons.mp me with rfl | me
          · exact ⟨s, rfl, hold, sold⟩
          · exact fP e me
        · rcases List.mem_cons.mp ms' with e | ms'
          · cases e; exact absurd hs' sk
          · exact cQ s' ms' hs'
        · obtain ⟨n, rfl⟩ : ∃ n, m = n + 4 := ⟨m - 4, by omega⟩
          rw [pureE]
          simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-4-/5», rold n (by omega), mem, sk, Term.false,
            fieldsTerm_cons])
    (.tuple #[.nil, .nil]) ⟨[], [], by simp [fieldsTerm, Term.list], rfl, by simp, by simp, by simp, by simp, by simp⟩
  exact ⟨P, Q, fun n hn => run (n + 4) (by omega), hP, fP, uQ, fun s ms hs => cQ s (List.mem_map_of_mem ms) hs, nQ, kQ⟩




/-- `map_update_box/6` putting a non-empty static value at the named keys of a type and the domains `Ds`, with atoms. -/
theorem box_runDPK (lines : List Term) (bdd : Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hne : lines ≠ []) {v : Term} (hv : B v)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z) (vne : ∃ x, den v x) (ks AK Ds : List String)
    (hD : ∀ d ∈ Ds, d ∈ domainKinds) (hA : "atom" ∈ Ds) (hL : Ds.length ≠ 12) (hM : boxLvl lines + mapClimb 1 1 ≤ M) :
    ∃ NK res, (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_box/6» (D (n + 4)) bdd (Term.list lines) (Term.list (ks.map Term.atom))
        (Term.list (Ds.map Term.atom)) (forceOp v) (Term.list (AK.map Term.atom)) = .ok res) ∧ (∀ s ∈ AK, s ∈ NK) ∧
      (∀ L ∈ lines, ∀ s, LineNames L s → s ∈ NK) ∧ (∀ s ∈ NK, s ∈ AK ∨ ∃ L ∈ lines, LineNames L s) ∧
      ((res = .map [] ∧ ∀ w, ¬(BoxSynD den lines ks NK Ds v w ∧ ¬UnsetSemD den ks AK Ds v w)) ∨
        ∃ c, res = .map [(.atom "map", c)] ∧ MField (F (boxLvl lines + mapClimb 1 1)) c ∧
          ∀ w, denMF Ty den c w = Bool.true ↔ BoxSynD den lines ks NK Ds v w ∧ ¬UnsetSemD den ks AK Ds v w) := by
  have hl' : ∀ L ∈ lines, MLine B L := fun L m => (hl L m).1
  obtain ⟨NK, ndNK, saNK, akNK, lnNK, orNK, rXN⟩ := box_namedPK (E := B) lines hl' AK
  obtain ⟨P, Q, rPQ, hP, fP, uQ, cQ, nQ, kQ⟩ := box_fieldsPK ob mz obT mono sub fT fN ops inB lines hl hv ks NK ndNK
    (by unfold boxLvl at hM; omega)
  obtain ⟨Q', rQ', subQ', supQ', -⟩ := box_filterPK (lbF obT sub fT fN (fcost lines + 1)) Q uQ
  obtain ⟨T, U, rTU, lowT, semT, duU, neU⟩ := box_domainsPK obT mono sub fT fN ops inB lines hl' hv Ds hD
    (by unfold boxLvl at hM; omega)
  have sP : FieldsV (F (fcost lines + 1)) P := by
    refine ⟨fun e me => ?_, ?_⟩
    · obtain ⟨s, e₁, fe, -⟩ := fP e me; exact ⟨⟨s, e₁⟩, fe⟩
    · have := saNK; rw [← hP] at this; exact List.pairwise_map.mp this
  -- The field of a named key over the lines.
  have lookP : ∀ s ∈ NK, ∃ f, mapLookup P (.atom s) = some f ∧ FieldValue (F (fcost lines + 1)) f ∧
      ∀ o, FieldSem den f o ↔ ∃ L ∈ lines, LongM den L s o := fun s ms => by
    have : Term.atom s ∈ P.map Prod.fst := by rw [hP]; exact List.mem_map_of_mem ms
    obtain ⟨e, me, e₁⟩ := List.mem_map.mp this
    obtain ⟨s', e₁', fe, se⟩ := fP e me
    rw [e₁] at e₁'; cases e₁'
    exact ⟨e.2, lookup_of_mem sP me e₁, fe, se⟩
  obtain ⟨P2, rP2, sP2, keysP2, lookP2⟩ := box_storePK (lcF obT mono sub fT fN ops (i := fcost lines + 1) (by unfold boxLvl at hM; omega))
    sP Q' (fun q mq => by
      obtain ⟨s, -, old, new, rfl, hold, sold, hnew, -⟩ := uQ q (subQ'.subset mq)
      have ms : s ∈ NK := by
        have := kQ _ (subQ'.subset mq); simp only [updKey] at this; simpa using this
      obtain ⟨f, lf, -, sf⟩ := lookP s ms
      exact ⟨s, old, new, rfl, hold, hnew, f, lf, fun o => (sold o).trans (sf o).symm⟩)
    ((subQ'.map updKey).nodup nQ)
  -- The tag, open when every kind holds `term()`.
  have gT := lowTag_tagV lowT
  classical
  let T2 := if Term.compare (Term.fuel T allTerm) T allTerm = .eq then Term.atom "open" else T
  have gT2 : TagV (F (boxLvl lines)) T2 := by
    by_cases e : Term.compare (Term.fuel T allTerm) T allTerm = .eq
    · simp only [T2, e, ↓reduceIte]; exact Or.inl rfl
    · simp only [T2, e, ↓reduceIte]; exact TagV.mono (fun _ h => lvl_le mono (by unfold boxLvl; omega) h) gT
  have semT2 : ∀ kind ∈ domainKinds, ∀ x, den (tagType T2 kind) x ↔ BoxTagD den lines v Ds kind x := by
    intro kind mk x
    rw [← semT kind mk x]
    by_cases e : Term.compare (Term.fuel T allTerm) T allTerm = .eq
    · simp only [T2, e, ↓reduceIte, tagType]
      exact ⟨fun _ => allTerm_fullB (lbF obT sub fT fN (lines.length + 2)) gT e kind mk x, fun _ => obT.den_term x⟩
    · simp only [T2, e, ↓reduceIte]
  obtain ⟨bo, rbo, fbo, lbo, sbo⟩ := map_new_leafB (lbF obT sub fT fN (boxLvl lines)) gT2
    (FieldsV.mono (fun _ h => lvl_le mono (by unfold boxLvl; omega) h) sP2)
  obtain ⟨bu, rbu, fbu, lbu, sbu⟩ := box_unsetPK (lcF obT mono sub fT fN ops (i := 0) (by unfold boxLvl at hM; omega))
    ks AK Ds hD (inB hv) sv
  obtain ⟨r, rr, hr⟩ := map_opt_diff1PK obT mono sub fT fN ops (J := boxLvl lines) hM fbo
    (OField.mono (fun _ h => MLit.mono (fun _ h => lvl_le mono (by unfold boxLvl; omega) h) h) fbu) lbo lbu
  -- The output holds the maps of the box.
  have noneP : ∀ s, s ∉ NK → mapLookup P (.atom s) = none := fun s ns => by
    cases h : mapLookup P (.atom s) with
    | none => rfl
    | some f =>
      obtain ⟨e, me, e₁, -⟩ := lookup_some_mem h
      have : Term.atom s ∈ NK.map Term.atom := by rw [← hP]; exact List.mem_map.mpr ⟨e, me, e₁⟩
      exact absurd (by simpa using this) ns
  -- Each key and line has a value or absence.
  have someOld : ∀ s, ∃ o, ∃ L ∈ lines, LongM den L s o := fun s => by
    obtain ⟨L, mL⟩ := List.exists_mem_of_ne_nil lines hne
    obtain ⟨w, hw⟩ := (hl L mL).2
    exact ⟨_, L, mL, w, hw, rfl⟩
  have semNew : ∀ s ∈ NK, ∀ o, (∃ q ∈ Q', ∃ old new, q = .tuple #[.atom s, old, new] ∧ FieldSem den new o) ↔
      s ∈ ks ∧ ∃ x, o = some x ∧ den v x := fun s ms o => by
    constructor
    · rintro ⟨q, mq, old, new, rfl, hq⟩
      obtain ⟨s', ks', old', new', e', -, sold', -, snew'⟩ := uQ _ (subQ'.subset mq)
      obtain ⟨e₁, rfl, rfl⟩ := tuple3_inj e'
      cases Term.atom.inj e₁
      exact ⟨ks', ((snew' o).mp hq).1⟩
    · rintro ⟨sk, x, rfl, hx⟩
      obtain ⟨q, mq, old, new, rfl, hold, sold, hnew, snew⟩ := cQ s ms sk
      obtain ⟨o', L, mL, hL⟩ := someOld s
      have hn : FieldSem den new (some x) := (snew _).mpr ⟨⟨x, rfl, hx⟩, o', (sold o').mpr ⟨L, mL, hL⟩⟩
      exact ⟨_, supQ' _ mq ⟨_, hn⟩, old, new, rfl, hn⟩
  have semBo : ∀ w, MSem den T2 P2 w ↔ BoxSynD den lines ks NK Ds v w := fun w => by
    rw [msem_keys]
    constructor
    · intro h
      refine ⟨fun s ms => ?_, fun s ns => ?_, fun k i => ?_⟩
      · have := h (.atom s)
        simp only [KeyAllow, FSem] at this
        obtain ⟨f, lf, -, sf⟩ := lookP s ms
        cases l2 : mapLookup P2 (.atom s) with
        | none => exact absurd ((keysP2 s).mp l2) (by simp [lf])
        | some f2 =>
          rw [l2] at this
          rcases (lookP2 s _).mp ⟨f2, l2, this⟩ with ⟨f', lf', h'⟩ | h'
          · rw [lf] at lf'; cases lf'; exact Or.inl ((sf _).mp h')
          · exact Or.inr ((semNew s ms _).mp h')
      · have := h (.atom s)
        simp only [KeyAllow, FSem] at this
        rw [(keysP2 s).mpr (noneP s ns)] at this
        rcases (tagSem_iffB (lbF obT sub fT fN (boxLvl lines)) gT2 _ _).mp this with h' | ⟨x, h', hx⟩
        · exact Or.inl h'
        · exact Or.inr ⟨x, h', (semT2 "atom" (by simp [domainKinds]) x).mp hx⟩
      · have := h (.dom k i)
        simp only [KeyAllow] at this
        rcases (tagSem_iffB (lbF obT sub fT fN (boxLvl lines)) gT2 _ _).mp this with h' | ⟨x, h', hx⟩
        · exact Or.inl h'
        · exact Or.inr ⟨x, h', (semT2 _ (domKind_mem k) x).mp hx⟩
    · rintro ⟨hn, hu, hd⟩ q
      cases q with
      | atom s =>
        simp only [KeyAllow, FSem]
        by_cases ms : s ∈ NK
        · obtain ⟨f, lf, -, sf⟩ := lookP s ms
          have hf : (∃ f', mapLookup P (.atom s) = some f' ∧ FieldSem den f' (w (.atom s))) ∨
              ∃ q ∈ Q', ∃ old new, q = .tuple #[.atom s, old, new] ∧ FieldSem den new (w (.atom s)) := by
            rcases hn s ms with h' | h'
            · exact Or.inl ⟨f, lf, (sf _).mpr h'⟩
            · exact Or.inr ((semNew s ms _).mpr h')
          obtain ⟨f2, l2, h2⟩ := (lookP2 s _).mpr hf
          rw [l2]; exact h2
        · rw [(keysP2 s).mpr (noneP s ms)]
          simp only
          rw [tagSem_iffB (lbF obT sub fT fN (boxLvl lines)) gT2]
          rcases hu s ms with h' | ⟨x, h', hx⟩
          · exact Or.inl h'
          · exact Or.inr ⟨x, h', (semT2 "atom" (by simp [domainKinds]) x).mpr hx⟩
      | dom k i =>
        simp only [KeyAllow]
        rw [tagSem_iffB (lbF obT sub fT fN (boxLvl lines)) gT2]
        rcases hd k i with h' | ⟨x, h', hx⟩
        · exact Or.inl h'
        · exact Or.inr ⟨x, h', (semT2 _ (domKind_mem k) x).mpr hx⟩
  refine ⟨NK, r, fun n hn => ?_, akNK, lnNK, orNK, ?_⟩
  · obtain ⟨X, rX, rNK⟩ := rXN (n + 1)
    have rPQ := rPQ n hn
    have rQ' := rQ' (n + 3) (by omega)
    have rTU := rTU (n + 3) (by omega)
    have rP2 := rP2 (n + 3) (by omega)
    have rbu := rbu (n + 2) (by omega)
    have rr := rr (n + 2) (by omega)
    unfold Elixir.Module.Types.Descr.«map_update_box/6»
    have rTU' := rTU
    simp only [domainKinds, List.map] at rTU'
    have hU : U ≠ [] := neU.mpr ⟨List.ne_nil_of_mem hA, vne⟩
    have eqU : Erlang.erlang.«==/2» (Term.list U) .nil = .ok (.atom "false") := by
      cases U with
      | nil => exact absurd rfl hU
      | cons u us => simp [Term.list, eqq_val, boolAtom]
    -- The pairs of old and new types of the updates, and whether some new type holds a value.
    have rKP := keyPair_eval (n + 4) Q' fun q mq => by
      obtain ⟨s, -, old, new, rfl, ⟨t, o, rfl, -⟩, -, ⟨t', o', rfl, -⟩, -⟩ := uQ q (subQ'.subset mq)
      exact ⟨_, _, _, _, _, rfl⟩
    have rDP := domPair_eval (n + 4) U fun u mu => by
      obtain ⟨d, o, nt, rfl, -⟩ := duU u mu; exact ⟨d, o, nt, rfl⟩
    have rAp := append_list (Q'.map keyPair) (U.map domPair)
    have eqUps : Erlang.erlang.«==/2» (Term.list (Q'.map keyPair ++ U.map domPair)) .nil = .ok (.atom "false") := by
      cases U with
      | nil => exact absurd rfl hU
      | cons u us => cases Q' <;> simp [Term.list, eqq_val, boolAtom]
    obtain ⟨bp, rbp, sbp⟩ := present_anyB (lbF obT sub fT fN (boxLvl lines)) (m := n + 3) (by omega) (.tuple #[.atom "constant", .tuple #[v, .atom "false"]]) "force" (Or.inl rfl)
      (Term.list lines) (Q'.map keyPair ++ U.map domPair) fun p mp => by
        rcases List.mem_append.mp mp with mp | mp
        · obtain ⟨q, mq, rfl⟩ := List.mem_map.mp mp
          obtain ⟨s, -, old, new, rfl, ⟨t, o, rfl, -⟩, -, ⟨t', o', rfl, ht'⟩, -⟩ := uQ q (subQ'.subset mq)
          exact ⟨t, t', by simp [keyPair], lvl_le mono (by unfold boxLvl; omega) ht'⟩
        · obtain ⟨u, mu, rfl⟩ := List.mem_map.mp mp
          obtain ⟨d, o, nt, rfl, hnt, -⟩ := duU u mu
          exact ⟨o, nt, by simp [domPair], lvl_le mono (by unfold boxLvl; omega) hnt⟩
    have bpT : bp = Bool.true := by
      obtain ⟨u, us, rfl⟩ : ∃ u us, U = u :: us := by cases U with | nil => exact absurd rfl hU | cons u us => exact ⟨u, us, rfl⟩
      obtain ⟨d, o, nt, rfl, -, x, hx⟩ := duU _ List.mem_cons_self
      exact sbp.mpr ⟨_, List.mem_append_right _ List.mem_cons_self, o, nt, by simp [domPair], x, hx⟩
    subst bpT
    have neL : Term.list (Q'.map keyPair ++ U.map domPair) ≠ .nil := by
      cases U with
      | nil => exact absurd rfl hU
      | cons u us => cases Q' <;> simp [Term.list]
    have rAll : Erlang.lists.«map/2» (D (n + 4))
        (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-anonymous-0-" 1 #[])
        (Term.list (domainKinds.map Term.atom)) = .ok allTerm := by
      have := all_term_run _ (Or.inl rfl) (n + 3)
      rwa [usort_sorted _ kinds_sa, Lynx.Except.ok_bind] at this
    have uK := usort_sorted _ kinds_sa
    simp only [domainKinds, List.map] at rAll uK
    have rT2 : Erlang.erlang.«==/2» T allTerm = .ok (boolAtom (Term.compare (Term.fuel T allTerm) T allTerm == .eq)) :=
      eqq_val T allTerm
    simp [rX, rNK, rPQ, rQ', rTU', rKP, rDP, rAp, Lynx.Except.andAlso, Erlang.erlang.«element/2», rP2, uK, rAll,
      Erlang.erlang.«==/2»]
    have eQ := eqq_val (Term.list Q') .nil
    have lenD : Erlang.erlang.«length/1» (Term.list (Ds.map Term.atom)) = .ok (.integer (Ds.length : Int)) := by
      simpa using length_list (Ds.map Term.atom)
    have cmpD : Term.compare (Term.fuel (Term.integer (Ds.length : Int)) (.integer 12)) (.integer (Ds.length : Int))
        (.integer 12) ≠ .eq := by
      rw [Lynx.Term.compare_integers]
      intro h
      have := Std.LawfulEqCmp.eq_of_compare h
      omega
    have hL' : ¬((Ds.length : Int) = 12) := by omega
    by_cases e : Term.compare (Term.fuel T allTerm) T allTerm = .eq <;>
      simp only [T2, e, ↓reduceIte] at rbo <;>
      simp [e, boolAtom, rbo, Erlang.erlang.«/=/2», rbp, Erlang.erlang.«=:=/2», rbu, rr]
    all_goals by_cases q : Term.list Q' = .nil <;> simp [lenD, hL', neL]
  · rcases hr with ⟨rfl, emp⟩ | ⟨c, rfl, fc, sc⟩
    · refine Or.inl ⟨rfl, fun w ⟨hb, hu⟩ => ?_⟩
      have := emp w
      rw [(sbo w).mpr ((semBo w).mpr hb)] at this
      cases h : denMF Ty den bu w
      · rw [h] at this; cases this
      · exact hu ((sbu w).mp h)
    · refine Or.inr ⟨c, rfl, fc, fun w => ?_⟩
      rw [sc, Bool.and_eq_true, Bool.not_eq_true', sbo, semBo]
      constructor
      · rintro ⟨hb, hu⟩; exact ⟨hb, fun h => by rw [(sbu w).mpr h] at hu; cases hu⟩
      · rintro ⟨hb, hu⟩
        refine ⟨hb, ?_⟩
        cases h : denMF Ty den bu w
        · rfl
        · exact absurd ((sbu w).mp h) hu



/-- `map_update_box/6` putting an empty value updates nothing. -/
theorem box_run_emptyPK {n : Nat} (hn : K + 4 ≤ n) (lines : List Term) (bdd : Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) {v : Term} (hv : B v) (nv : ¬∃ x, den v x)
    (ks AK Ds : List String) (hD : ∀ d ∈ Ds, d ∈ domainKinds) (hM : boxLvl lines ≤ M) :
    Elixir.Module.Types.Descr.«map_update_box/6» (D (n + 4)) bdd (Term.list lines) (Term.list (ks.map Term.atom))
      (Term.list (Ds.map Term.atom)) (forceOp v) (Term.list (AK.map Term.atom)) = .ok (.map []) := by
  have hl' : ∀ L ∈ lines, MLine B L := fun L m => (hl L m).1
  obtain ⟨NK, ndNK, -, -, -, -, rXN⟩ := box_namedPK (E := B) lines hl' AK
  obtain ⟨X, rX, rNK⟩ := rXN (n + 1)
  obtain ⟨P, Q, rPQ, -, -, uQ, -, -, -⟩ := box_fieldsL ob mz obT mono sub fT fN ops inB hn lines hl hv ks NK ndNK
    (by unfold boxLvl at hM; omega)
  obtain ⟨Q', rQ', subQ', -, newQ'⟩ := box_filterB (lbF obT sub fT fN (fcost lines + 1)) (m := n + 3) (by omega) Q uQ
  obtain ⟨T, U, rTU, -, -, -, neU⟩ := box_domainsL obT mono sub fT fN ops inB (n := n + 3) (by omega) lines hl' hv Ds hD
    (by unfold boxLvl at hM; omega)
  have q0 : Q' = [] := by
    cases Q' with
    | nil => rfl
    | cons q _ =>
      exfalso
      obtain ⟨o, ho⟩ := newQ' q List.mem_cons_self
      obtain ⟨s, -, old, new, rfl, -, -, -, snew⟩ := uQ q (subQ'.subset List.mem_cons_self)
      obtain ⟨⟨x, -, hx⟩, -⟩ := (snew o).mp (by simpa [updNew] using ho)
      exact nv ⟨x, hx⟩
  have u0 : U = [] := Classical.byContradiction fun h => nv (neU.mp h).2
  subst q0 u0
  unfold Elixir.Module.Types.Descr.«map_update_box/6»
  have rTU' := rTU
  simp only [domainKinds, List.map] at rTU'
  have m9 := keyPair_eval (n + 4) [] (by simp)
  have m8 := domPair_eval (n + 4) [] (by simp)
  simp only [List.map_nil] at m9 m8
  simp [rX, rNK, rPQ, rQ', rTU', m9, m8, Erlang.erlang.«++/2», Term.list, Erlang.erlang.«==/2»]



end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_widen/3` over the leveled classes of a group (`RecGroupDPutW`) with results fixed at every call depth
from a bound on. The maps the unions of `opt_union/2` give are only known through their lookups, so the types holding
only maps are tracked by their map field, which is the same at every depth. -/

theorem mapsDL_nonePK {V : Type} {E Ty : Term → Prop} {den : Term → V → Prop} {R : List (Term × Term)}
    {S : MW V → Prop} (h : MapsDL E Ty den R S) (e : mapLookup R (.atom "map") = none) : R = [] := by
  cases R with
  | nil => rfl
  | cons p R =>
    have := h.1 p.1 (by simp [mapLookup, compareExact_self])
    obtain ⟨k, c⟩ := p
    simp only at this; subst this
    simp [mapLookup, compareExact_self] at e

section
variable {Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S)
include obT mono sub fT fN ops

/-- `mapsD_unionL`, with the map field of the union. -/
theorem mapsD_union_lookPK {j : Nat} (hj : j < M) {m : Nat} (hm : K + 2 ≤ m) {L R : List (Term × Term)}
    {S₁ S₂ : MW V → Prop} (hL : MapsDL (F j) Ty den L S₁) (hR : MapsDL (F j) Ty den R S₂) :
    ∃ U, Elixir.Module.Types.Descr.«opt_union/2» (D (m + 1)) (.map L) (.map R) = .ok (.map U) ∧
      MapsDL (F (j + 1)) Ty den U (fun w => S₁ w ∨ S₂ w) ∧
      (mapLookup R (.atom "map") = none → mapLookup U (.atom "map") = mapLookup L (.atom "map")) ∧
      (∀ y, mapLookup R (.atom "map") = some y → mapLookup L (.atom "map") = none →
        mapLookup U (.atom "map") = some y) ∧
      (∀ x y u, mapLookup L (.atom "map") = some x → mapLookup R (.atom "map") = some y →
        Elixir.Module.Types.Descr.«opt_union/4» (D m) (.atom "map") x y (.map []) = .ok u →
        mapLookup U (.atom "map") = some u) := by
  obtain ⟨U, run, look, keysU⟩ := opt_union_lookup m L R (.map []) (mapsDL_static hL) (mapsDL_static hR)
    fun q x y hx hy => by
      have := hL.1 q (by simp [hx]); subst this
      obtain ⟨u, ru, -, -⟩ := mfield_unionL obT mono sub fT fN ops hj (hL.2.1 x hx) (hR.2.1 y hy)
      exact ⟨u, ru m hm⟩
  refine ⟨U, by simpa [Elixir.Module.Types.Descr.«opt_union/2»] using run, ⟨fun q hq => ?_, ?_, fun w => ?_⟩,
    (look "map").1, (look "map").2.1, (look "map").2.2⟩
  · rcases keysU q hq with h | h
    · exact hL.1 q h
    · exact hR.1 q h
  · obtain ⟨l₁, l₂, l₃⟩ := look "map"
    intro c hc
    cases hx : mapLookup L (.atom "map") with
    | none =>
      cases hy : mapLookup R (.atom "map") with
      | none => rw [l₁ hy, hx] at hc; cases hc
      | some y => rw [l₂ y hy hx] at hc; cases hc; exact mfield_lvl mono (Nat.le_succ _) (hR.2.1 _ hy)
    | some x =>
      cases hy : mapLookup R (.atom "map") with
      | none => rw [l₁ hy, hx] at hc; cases hc; exact mfield_lvl mono (Nat.le_succ _) (hL.2.1 _ hx)
      | some y =>
        obtain ⟨u, ru, fu, -⟩ := mfield_unionL obT mono sub fT fN ops hj (hL.2.1 x hx) (hR.2.1 y hy)
        rw [l₃ x y u hx hy (ru m hm)] at hc; cases hc; exact fu
  · obtain ⟨l₁, l₂, l₃⟩ := look "map"
    show _ ↔ S₁ w ∨ S₂ w
    rw [← hL.2.2 w, ← hR.2.2 w]
    cases hx : mapLookup L (.atom "map") with
    | none =>
      cases hy : mapLookup R (.atom "map") with
      | none => simp [l₁ hy, hx]
      | some y => simp [l₂ y hy hx]
    | some x =>
      cases hy : mapLookup R (.atom "map") with
      | none => simp [l₁ hy, hx]
      | some y =>
        obtain ⟨u, ru, fu, su⟩ := mfield_unionL obT mono sub fT fN ops hj (hL.2.1 x hx) (hR.2.1 y hy)
        simp [l₃ x y u hx hy (ru m hm), su]

/-- Unions of types holding only maps with given map fields have a map field fixed at every call depth from
`K + 2`. -/
theorem mapsD_unionPK {j : Nat} (hj : j < M) (oL oR : Option Term) (hoL : ∀ x, oL = some x → MField (F j) x)
    (hoR : ∀ y, oR = some y → MField (F j) y) :
    ∃ oU : Option Term, ∀ m, K + 2 ≤ m → ∀ {L R : List (Term × Term)} {S₁ S₂ : MW V → Prop},
      MapsDL (F j) Ty den L S₁ → MapsDL (F j) Ty den R S₂ →
      mapLookup L (.atom "map") = oL → mapLookup R (.atom "map") = oR →
      ∃ U, Elixir.Module.Types.Descr.«opt_union/2» (D (m + 1)) (.map L) (.map R) = .ok (.map U) ∧
        MapsDL (F (j + 1)) Ty den U (fun w => S₁ w ∨ S₂ w) ∧ mapLookup U (.atom "map") = oU := by
  cases oL with
  | none =>
    refine ⟨oR, fun m hm L R S₁ S₂ hL hR eL eR => ?_⟩
    obtain ⟨U, run, mU, l₁, l₂, -⟩ := mapsD_union_lookPK obT mono sub fT fN ops hj hm hL hR
    refine ⟨U, run, mU, ?_⟩
    cases h : oR with
    | none => rw [l₁ (eR.trans h), eL]
    | some y => exact l₂ y (eR.trans h) eL
  | some x =>
    cases oR with
    | none =>
      refine ⟨some x, fun m hm L R S₁ S₂ hL hR eL eR => ?_⟩
      obtain ⟨U, run, mU, l₁, -, -⟩ := mapsD_union_lookPK obT mono sub fT fN ops hj hm hL hR
      exact ⟨U, run, mU, by rw [l₁ eR, eL]⟩
    | some y =>
      obtain ⟨u, ru, -, -⟩ := mfield_unionL obT mono sub fT fN ops hj (hoL x rfl) (hoR y rfl)
      refine ⟨some u, fun m hm L R S₁ S₂ hL hR eL eR => ?_⟩
      obtain ⟨U, run, mU, -, -, l₃⟩ := mapsD_union_lookPK obT mono sub fT fN ops hj hm hL hR
      exact ⟨U, run, mU, l₃ x y u eL eR (ru m hm)⟩

/-- `domains_resultL`, with a map field fixed at every call depth from `K + 1`. -/
theorem domains_resultPK {j nU T : Nat} (hM : j + nU + mapClimb (T + 1) 1 + 1 ≤ M)
    (Up Un : List Term) (fUp : ∀ b ∈ Up, MField (F j) b) (fUn : ∀ b ∈ Un, MField (F j) b)
    (lUp : Up.length ≤ nU) (lUn : Un.length ≤ nU) (Us : List Term) (hUs : Us.length + Up.length ≤ T)
    (oUp : ∀ b ∈ Up, OField (· ∈ Us) b) :
    ∃ oR : Option Term, ∀ m, K + 1 ≤ m → ∃ R, Elixir.Module.Types.Descr.«map_update_domains_result/1» (D (m + 2))
        (.tuple #[Term.list Up, Term.list Un]) = .ok (.map R) ∧ MapsDL (F (j + nU + mapClimb (T + 1) 1 + 1)) Ty den R
          (fun w => ((∃ b ∈ Up, denMF Ty den b w = Bool.true) ∧ w ≠ wNone) ∨
            ∃ b ∈ Un, denMF Ty den b w = Bool.true) ∧ mapLookup R (.atom "map") = oR := by
  obtain ⟨u, ru, fu, lu, su⟩ := munion_allLL obT mono sub fT fN ops nU j Up lUp (by omega) fUp T Us hUs oUp
  obtain ⟨c, rc, fc, -, sc⟩ := munion_allLU obT mono sub (fun S i hi => (ops S i hi).toU) (ok := fun _ => True)
    (mergeOk_true obT) nU j Un lUn (by omega) (fun b mb => ⟨fUn b mb, OField.mono (fun _ _ => trivial) (fUn b mb)⟩)
  have semU : ∀ w, (denMF Ty den u w && !denMF Ty den emptyLeaf w) = Bool.true ↔
      (∃ b ∈ Up, denMF Ty den b w = Bool.true) ∧ w ≠ wNone := fun w => by
    rw [Bool.and_eq_true, Bool.not_eq_true', su]
    constructor
    · rintro ⟨h, he⟩; exact ⟨h, fun e => by rw [(emptyLeaf_semW obT w).mpr e] at he; cases he⟩
    · rintro ⟨h, he⟩
      refine ⟨h, ?_⟩
      cases h' : denMF Ty den emptyLeaf w
      · rfl
      · exact absurd ((emptyLeaf_semW obT w).mp h') he
  -- The updated part, as a type of maps.
  have upd : u ≠ .atom "bdd_bot" → ∃ R4, (∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«opt_difference/2» (D (m + 2))
      (.map [(.atom "map", u)]) emptyMapT = .ok (.map R4)) ∧
      MapsDL (F (j + nU + mapClimb (T + 1) 1)) Ty den R4
        (fun w => (∃ b ∈ Up, denMF Ty den b w = Bool.true) ∧ w ≠ wNone) := fun bot => by
    obtain ⟨r, rr, hr⟩ := map_opt_diff1PK obT mono sub fT fN ops (J := j + nU) (mx := T + 1) (my := 1) (by omega)
      fu emptyLeaf_field lu (litsLe_leaf _ _ _)
    rcases hr with ⟨rfl, emp⟩ | ⟨c', rfl, fc', sc'⟩
    · exact ⟨[], fun m hm => by simpa [emptyMapT] using rr m hm,
        mapsDL_nil fun w h => by have := (semU w).mpr h; rw [emp w] at this; cases this⟩
    · refine ⟨[(.atom "map", c')], fun m hm => by simpa [emptyMapT] using rr m hm, fun q hq => ?_, fun c hc => ?_,
        fun w => ?_⟩
      · by_cases e : q = .atom "map"
        · exact e
        · simp [mapLookup] at hq; exact hq
      · simp [mapLookup] at hc; subst hc; exact fc'
      · simp only [mapLookup, List.find?_cons, compareExact_self, decide_true, Option.map_some, Option.some.injEq,
          exists_eq_left', equalExact_eq_decide]
        rw [sc', semU]
  have noneU : u = .atom "bdd_bot" → ∀ w, ¬((∃ b ∈ Up, denMF Ty den b w = Bool.true) ∧ w ≠ wNone) := by
    rintro rfl w ⟨⟨b, mb, hb⟩, _⟩
    have := (su w).mpr ⟨b, mb, hb⟩; simp [denMF_bot] at this
  have mUn : MapsDL (F (j + nU + mapClimb (T + 1) 1)) Ty den [(.atom "map", c)]
      (fun w => ∃ b ∈ Un, denMF Ty den b w = Bool.true) :=
    (mapsDL_field fc sc).mono fun h => lvl_le mono (by omega) h
  have lUn : mapLookup [(Term.atom "map", c)] (.atom "map") = some c := by simp [mapLookup, compareExact_self]
  have noneC : c = .atom "bdd_bot" → ∀ w, ¬∃ b ∈ Un, denMF Ty den b w = Bool.true := by
    rintro rfl w ⟨b, mb, hb⟩
    have := (sc w).mpr ⟨b, mb, hb⟩; simp [denMF_bot] at this
  have rEmpty : Elixir.Module.Types.Descr.«empty_map/0» = .ok emptyMapT := rfl
  by_cases bu : u = .atom "bdd_bot" <;> by_cases bc : c = .atom "bdd_bot"
  · refine ⟨none, fun m hm => ⟨[], ?_, mapsDL_nil fun w h => h.elim (noneU bu w) (noneC bc w), rfl⟩⟩
    have ru := ru (m + 2) (by omega)
    have rc := rc (m + 2) (by omega)
    subst bu bc
    simp [Elixir.Module.Types.Descr.«map_update_domains_result/1», ru, rc]
  · obtain ⟨oU, hU⟩ := mapsD_unionPK obT mono sub fT fN ops (j := j + nU + mapClimb (T + 1) 1) (by omega) (some c) none
      (fun x e => by cases e; exact mUn.2.1 c lUn) (by simp)
    refine ⟨oU, fun m hm => ?_⟩
    obtain ⟨U, rU, mU, lU⟩ := hU (m + 1) (by omega) mUn
      (mapsDL_nil (S := fun w => (∃ b ∈ Up, denMF Ty den b w = Bool.true) ∧ w ≠ wNone) (noneU bu)) lUn
      (by simp [mapLookup])
    refine ⟨U, ?_, ⟨mU.1, mU.2.1, fun w => (mU.2.2 w).trans ⟨fun h => h.symm, fun h => h.symm⟩⟩, lU⟩
    have ru := ru (m + 2) (by omega)
    have rc := rc (m + 2) (by omega)
    subst bu
    simp only [Elixir.Module.Types.Descr.«map_update_domains_result/1», ru, rc, Lynx.Except.ok_bind]
    simpa using rU
  · obtain ⟨R4, r4, m4⟩ := upd bu
    have m4 := m4.mono fun h => mono h
    refine ⟨mapLookup R4 (.atom "map"), fun m hm => ⟨R4, ?_, ⟨m4.1, m4.2.1, fun w => (m4.2.2 w).trans
      ⟨Or.inl, fun h => h.elim id fun h' => absurd h' (noneC bc w)⟩⟩, rfl⟩⟩
    have ru := ru (m + 2) (by omega)
    have rc := rc (m + 2) (by omega)
    subst bc
    simp only [Elixir.Module.Types.Descr.«map_update_domains_result/1», ru, rc, Lynx.Except.ok_bind]
    simp [rEmpty, r4 m hm]
  · obtain ⟨R4, r4, m4⟩ := upd bu
    obtain ⟨oU, hU⟩ := mapsD_unionPK obT mono sub fT fN ops (j := j + nU + mapClimb (T + 1) 1) (by omega) (some c)
      (mapLookup R4 (.atom "map")) (fun x e => by cases e; exact mUn.2.1 c lUn) (fun y e => m4.2.1 y e)
    refine ⟨oU, fun m hm => ?_⟩
    obtain ⟨U, rU, mU, lU⟩ := hU (m + 1) (by omega) mUn m4 lUn rfl
    refine ⟨U, ?_, ⟨mU.1, mU.2.1, fun w => (mU.2.2 w).trans ⟨fun h => h.symm, fun h => h.symm⟩⟩, lU⟩
    have ru := ru (m + 2) (by omega)
    have rc := rc (m + 2) (by omega)
    simp only [Elixir.Module.Types.Descr.«map_update_domains_result/1», ru, rc, Lynx.Except.ok_bind]
    simp [rEmpty, r4 m hm]
    simpa using rU

end

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
  (ob : OptBase B V den K)
  (subcB : ∀ {a b}, B a → B b → (∀ v, den a v → den b v) → ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true"))
include obT mono sub fT fN ops inB ob subcB

theorem widen_updatePK (h0 : 0 < M) {v : Term} (hv : B v) (vne : ∃ x, den v x)
    {tag : Term} (g : TagV B tag) (d : String) :
    ∃ nt, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«-map_update_widen/3-fun-0-/3» (D m) (forceOp v) tag (.atom d) =
        .ok (Term.list [.tuple #[.atom d, tagType tag d, nt]])) ∧ F 1 nt ∧ ∀ x, den nt x ↔ den v x := by
  obtain ⟨Fv, rF, hF, sF⟩ := update_field_forcePK (lcF obT mono sub fT fN ops (i := 0) h0) (inB hv) (old := .tuple #[tagType tag d, .atom "true"])
    ⟨_, Bool.true, rfl, tagType_valueP (fT 0) (fN 0) (TagV.mono (fun _ h => inB h) g) d⟩
  obtain ⟨nt, no, rfl, hnt⟩ := hF
  have hn : FieldSem den (.tuple #[tagType tag d, .atom "true"]) none := by
    rw [show (Term.atom "true") = boolAtom Bool.true from rfl, fieldSem_mk]; simp
  have snt : ∀ x, den nt x ↔ den v x := fun x => by
    have := sF (some x)
    rw [fieldSem_mk] at this
    simp only [reduceCtorEq, false_and, Option.some.injEq, exists_eq_left', false_or] at this
    rw [this]
    exact ⟨fun h => h.1, fun h => ⟨h, none, hn⟩⟩
  obtain ⟨b, rb, sb⟩ := field_empty_valPK (lbF obT sub fT fN 1) ⟨nt, no, rfl, hnt⟩
  have bf : b = Bool.false := by
    cases b
    · rfl
    · obtain ⟨x, hx⟩ := vne
      exact absurd ((sF (some x)).mpr ⟨⟨x, rfl, hx⟩, none, hn⟩) (sb.mp rfl _)
  subst bf
  refine ⟨nt, fun m hm => ?_, hnt, snt⟩
  have rF := rF m hm
  have rb := rb m hm
  rcases g with rfl | rfl | ⟨dl, rfl, dv⟩
  · simp only [tagType, ↓reduceIte] at rF ⊢
    simp [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-0-/3», rF]
    rw [rb]; simp [boolAtom, Term.list]
  · have tc : tagType (.atom "closed") d = .map [] := by simp [tagType]
    rw [tc] at rF ⊢
    simp [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-0-/3», rF]
    rw [rb]; simp [boolAtom, Term.list]
  · have fd := find_dom d dv
    have ne := fieldsTerm_ne_atom dl
    have il := is_list_fieldsTerm dl
    have gt : Elixir.Module.Types.Descr.«fields_get/3» (fieldsTerm dl) (.atom d) (.map []) = .ok (tagType (fieldsTerm dl) d) := by
      rw [tagType_dom]
      simp [Elixir.Module.Types.Descr.«fields_get/3», fd]
      cases mapLookup dl (.atom d) <;> rfl
    generalize tagType (fieldsTerm dl) d = TT at gt rF ⊢
    generalize fieldsTerm dl = T at fd ne il gt
    rw [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-0-/3».eq_def]
    simp only
    split
    · exact absurd rfl (ne _)
    · exact absurd rfl (ne _)
    · simp [il, gt, rF]
      rw [rb]; simp [boolAtom, Term.list]




theorem widen_updatesPK (h0 : 0 < M) {v : Term} (hv : B v) (vne : ∃ x, den v x)
    {tag : Term} (g : TagV B tag) :
    ∀ Ds : List String, ∃ U : List Term, (∀ m, K ≤ m → Erlang.lists.«flatmap_1/2» (D (m + 1))
        (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-0-" 1 #[forceOp v, tag])
        (Term.list (Ds.map Term.atom)) = .ok (Term.list U)) ∧ U.length = Ds.length ∧
      ∀ p ∈ Ds.zip U, DomUpd (F 1) den tag v p.1 p.2
  | [] => ⟨[], fun m _ => by simp [Erlang.lists.«flatmap_1/2», Term.list], rfl, by simp⟩
  | d :: Ds => by
    obtain ⟨nt, rnt, hnt, snt⟩ := widen_updatePK obT mono sub fT fN ops inB ob subcB h0 hv vne g d
    obtain ⟨U, rU, lU, fU⟩ := widen_updatesPK h0 hv vne g Ds
    refine ⟨.tuple #[.atom d, tagType tag d, nt] :: U, fun m hm => ?_, by simp [lU], fun p mp => ?_⟩
    rotate_left
    · rcases List.mem_cons.mp mp with rfl | mp
      · exact ⟨nt, rfl, hnt, snt⟩
      · exact fU p mp
    have rU := rU m hm
    have rnt := rnt m hm
    rw [Erlang.lists.«flatmap_1/2».eq_def]
    simp only [Term.list, List.map] at rU rnt ⊢
    simp [Erlang.program.«Elixir.Module.Types.Descr:-map_update_widen/3-fun-0-/1».pure, rnt, rU]




theorem widen_stepPK (h1 : 1 < M) {tag0 tagL acc : Term} (g0 : TagV B tag0)
    (gL : TagV B tagL) (gA : TagV (F 2) acc) {d : String} (hd : d ∈ domainKinds) {v nt : Term} (hnt : F 1 nt)
    (snt : ∀ x, den nt x ↔ den v x) (neg : Bool) :
    (neg = Bool.true ∧ ¬SubAt den tagL tag0 d ∧ ∀ m, K ≤ m →
      (D (m + 2)).pure (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg])
        #[.tuple #[.atom d, tagType tagL d, nt], acc] = .error (.throw (.atom "discard"))) ∨
    ((neg = Bool.true → SubAt den tagL tag0 d) ∧ ∃ A, (∀ m, K ≤ m → (D (m + 2)).pure
        (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg])
        #[.tuple #[.atom d, tagType tagL d, nt], acc] = .ok A) ∧ TagV (F 2) A ∧
      ∀ kind ∈ domainKinds, ∀ x, den (tagType A kind) x ↔
        if kind = d then den (tagType tag0 d) x ∨ den v x else den (tagType acc kind) x) := by
  have pureE : ∀ m a, (D (m + 2)).pure (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2
      #[tag0, boolAtom neg]) #[.tuple #[.atom d, tagType tagL d, nt], a] =
      Elixir.Module.Types.Descr.«-map_widen_domains/3-fun-0-/4» (D (m + 1)) tag0 (boolAtom neg)
        (Term.tuple #[.atom d, tagType tagL d, nt]) a := fun m a => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_widen_domains/3-fun-0-/2».pure]
  obtain ⟨sb, rsb, hsb⟩ := ob.sub (tagType_value ob.mopsE gL d) (tagType_value ob.mopsE g0 d)
  have sbI : sb = Bool.true ↔ SubAt den tagL tag0 d := ⟨hsb, fun h => by
    have := subcB (tagType_value ob.mopsE gL d) (tagType_value ob.mopsE g0 d) h (K + 1) (by omega)
    rw [rsb (K + 1) (by omega)] at this; cases sb <;> simp_all [boolAtom]⟩
  obtain ⟨c, hc, rc, sc⟩ := ((lcF obT mono sub fT fN ops (i := 1) h1).optAt []).opt_unionU (mono (inB (tagType_value ob.mopsE g0 d))) hnt
  obtain ⟨A, rA, gA', sA⟩ := replace_domain_anyPK (lbF obT sub fT fN 2) gA hd hc
  by_cases bad : neg = Bool.true ∧ sb = Bool.false
  · obtain ⟨rfl, rfl⟩ := bad
    refine Or.inl ⟨rfl, fun h => absurd (sbI.mpr h) (by simp), fun m hm => ?_⟩
    rw [pureE, widen_dom_eval g0]
    simp [Lynx.Except.andAlso, boolAtom, rsb (m + 1) (by omega), Erlang.erlang.«not/1», Lynx.Term.isMember]
  · refine Or.inr ⟨fun hn => sbI.mp (by cases sb <;> simp_all), A, fun m hm => ?_, gA', fun kind mk x => ?_⟩
    · have rc' := rc (m + 1) (by omega)
      have rA' := rA m
      have rsb' := rsb (m + 1) (by omega)
      clear rc rA rsb sbI hsb
      rw [pureE]
      rw [widen_dom_eval g0]
      cases neg <;> cases sb <;> simp_all [Lynx.Except.andAlso, boolAtom, Erlang.erlang.«not/1»,
        Lynx.Term.isMember, Elixir.Module.Types.Descr.«opt_union/2»]
    · rw [sA kind mk x]
      by_cases k : kind = d
      · subst k; simp [sc, snt]
      · simp [k]




theorem widen_foldPK (h1 : 1 < M) {tag0 tagL : Term} (g0 : TagV B tag0)
    (gL : TagV B tagL) {v : Term} (neg : Bool) :
    ∀ (Ds : List String) (U : List Term) (done : List String) (acc : Term), U.length = Ds.length →
      (∀ p ∈ Ds.zip U, DomUpd (F 1) den tagL v p.1 p.2) → (∀ d ∈ Ds, d ∈ domainKinds) → TagV (F 2) acc →
      (∀ kind ∈ domainKinds, ∀ x, den (tagType acc kind) x ↔
        if kind ∈ done then den (tagType tag0 kind) x ∨ den v x else den (tagType tag0 kind) x) →
      ((neg = Bool.true ∧ ∃ d ∈ Ds, ¬SubAt den tagL tag0 d) ∧ ∀ m, K ≤ m → Erlang.lists.«foldl_1/3» (D (m + 2))
          (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg]) acc
          (Term.list U) = .error (.throw (.atom "discard"))) ∨
      ((neg = Bool.true → ∀ d ∈ Ds, SubAt den tagL tag0 d) ∧ ∃ r, (∀ m, K ≤ m → Erlang.lists.«foldl_1/3» (D (m + 2))
          (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg]) acc
          (Term.list U) = .ok r) ∧ TagV (F 2) r ∧
        ∀ kind ∈ domainKinds, ∀ x, den (tagType r kind) x ↔
          if kind ∈ done ++ Ds then den (tagType tag0 kind) x ∨ den v x else den (tagType tag0 kind) x)
  | [], U, done, acc, lU, _, _, gA, sA => by
    obtain rfl : U = [] := List.eq_nil_of_length_eq_zero (by simpa using lU)
    exact Or.inr ⟨by simp, acc, fun m _ => by simp [Erlang.lists.«foldl_1/3»], gA, by simpa using sA⟩
  | d :: Ds, [], _, _, lU, _, _, _, _ => by simp at lU
  | d :: Ds, u :: U, done, acc, lU, fU, hD, gA, sA => by
    obtain ⟨nt, eu, hnt, snt⟩ := fU (d, u) (by simp)
    simp only at eu
    subst eu
    have hd := hD d (by simp)
    have fU' : ∀ p ∈ Ds.zip U, DomUpd (F 1) den tagL v p.1 p.2 := fun p mp => fU p (by simp [mp])
    have hD' : ∀ d ∈ Ds, d ∈ domainKinds := fun d' md => hD d' (by simp [md])
    rcases widen_stepPK obT mono sub fT fN ops inB ob subcB h1 g0 gL gA hd hnt snt neg with ⟨hn, hs, run⟩ | ⟨hs, A, run, gA', sA'⟩
    · refine Or.inl ⟨⟨hn, d, by simp, hs⟩, fun m hm => ?_⟩
      have run := run m hm
      rw [Erlang.lists.«foldl_1/3».eq_def]
      simp only at run ⊢
      simp [run]
    · have sA'' : ∀ kind ∈ domainKinds, ∀ x, den (tagType A kind) x ↔
          if kind ∈ done ++ [d] then den (tagType tag0 kind) x ∨ den v x else den (tagType tag0 kind) x := by
        intro kind mk x
        rw [sA' kind mk x]
        by_cases k : kind = d
        · subst k; simp
        · rw [sA kind mk x]; simp [k]
      rcases widen_foldPK h1 g0 gL neg Ds U (done ++ [d]) A (by simpa using lU) fU' hD' gA' sA'' with
        ⟨⟨hn, d', md', hs'⟩, rr⟩ | ⟨hs', r, rr, gr, sr⟩
      · refine Or.inl ⟨⟨hn, d', by simp [md'], hs'⟩, fun m hm => ?_⟩
        have run := run m hm
        have rr := rr m hm
        rw [Erlang.lists.«foldl_1/3».eq_def]
        simp only at run rr ⊢
        simp [run, rr]
      · refine Or.inr ⟨fun hn d' md' => ?_, r, fun m hm => ?_, gr, fun kind mk x => by simpa using sr kind mk x⟩
        · rcases List.mem_cons.mp md' with rfl | md'
          · exact hs hn
          · exact hs' hn d' md'
        · have run := run m hm
          have rr := rr m hm
          rw [Erlang.lists.«foldl_1/3».eq_def]
          simp only at run rr ⊢
          simp [run, rr]




theorem widen_tagPK (h1 : 1 < M) {tag0 tagL : Term} (g0 : TagV B tag0)
    (gL : TagV B tagL) {v : Term} (neg : Bool) (Ds : List String) (U : List Term) (lU : U.length = Ds.length)
    (fU : ∀ p ∈ Ds.zip U, DomUpd (F 1) den tagL v p.1 p.2) (hD : ∀ d ∈ Ds, d ∈ domainKinds) :
    ∃ r, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«map_widen_domains/3» (D (m + 2)) tag0 (Term.list U) (boolAtom neg) = .ok r) ∧
      ((neg = Bool.true ∧ (∃ d ∈ Ds, ¬SubAt den tagL tag0 d) ∧ r = .atom "discard") ∨
       ((neg = Bool.true → ∀ d ∈ Ds, SubAt den tagL tag0 d) ∧ TagV (F 2) r ∧
        ∀ kind ∈ domainKinds, ∀ x, den (tagType r kind) x ↔
          if kind ∈ Ds then den (tagType tag0 kind) x ∨ den v x else den (tagType tag0 kind) x)) := by
  -- `lists:foldl/3` from `lists:foldl_1/3`.
  have toFoldl : ∀ m res, Erlang.lists.«foldl_1/3» (D (m + 2))
      (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg]) tag0 (Term.list U) =
        res → Erlang.lists.«foldl/3» (D (m + 2))
      (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg]) tag0 (Term.list U) =
        res := fun m res run => by
    cases U with
    | nil =>
      have e : res = .ok tag0 := by simpa [Term.list, Erlang.lists.«foldl_1/3», pure, Except.pure] using run.symm
      subst e
      simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
    | cons x xs =>
      rw [Erlang.lists.«foldl_1/3».eq_def] at run
      simpa [Erlang.lists.«foldl/3», Lynx.Except.guard, Erlang.erlang.«is_function/2», Term.list] using run
  rcases widen_foldPK obT mono sub fT fN ops inB ob subcB h1 g0 gL neg Ds U [] tag0 lU fU hD
    (TagV.mono (fun _ h => lvl_le mono (Nat.zero_le _) (inB h)) g0) (fun kind _ x => by simp) with
    ⟨⟨hn, hs⟩, rr⟩ | ⟨hs, r, rr, gr, sr⟩
  · refine ⟨.atom "discard", fun m hm => ?_, Or.inl ⟨hn, hs, rfl⟩⟩
    simp only [Elixir.Module.Types.Descr.«map_widen_domains/3», pure_bind, toFoldl m _ (rr m hm)]
    simp [Lynx.Except.tryWith, Lynx.Exception.classTerm, Lynx.Exception.reason]
  · refine ⟨r, fun m hm => ?_, Or.inr ⟨hs, gr, fun kind mk x => by simpa using sr kind mk x⟩⟩
    simp only [Elixir.Module.Types.Descr.«map_widen_domains/3», pure_bind, toFoldl m _ (rr m hm)]
    simp




/-- The fold of `map_update_widen/3` over the negations of a line: kept negations, widened, are removed; the literals
of the output are those of the input and one per negation. -/
theorem widen_negsPK (h1 : 1 < M) {tagL : Term} (gL : TagV B tagL) {v : Term}
    (Ds : List String) (hA : "atom" ∉ Ds) (U : List Term) (lU : U.length = Ds.length)
    (fU : ∀ p ∈ Ds.zip U, DomUpd (F 1) den tagL v p.1 p.2) (hD : ∀ d ∈ Ds, d ∈ domainKinds) :
    ∀ (negs : List Term), (∀ N ∈ negs, MapLitV B N) → ∀ (out : Term), MField (F 2) out → ∀ (Us : List Term),
      OField (· ∈ Us) out →
      ∃ out', (∀ n, K ≤ n → Erlang.lists.«foldl/3» (D (n + 3))
          (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-1-" 2 #[Term.list U]) out (Term.list negs) =
          .ok out') ∧ MField (F 2) out' ∧ (∃ Us' : List Term, Us'.length ≤ Us.length + negs.length ∧ OField (· ∈ Us') out') ∧
        ∀ w, denMF Ty den out' w = Bool.true ↔ denMF Ty den out w = Bool.true ∧
          ∀ N ∈ negs, KeptNeg den tagL Ds N → ¬NWide den Ds v N w := by
  intro negs lits out fo Us oo
  obtain ⟨r, ⟨o', eo, fo', ⟨Us', lUs', oUs'⟩, so'⟩, run⟩ := foldl_rel_atU (K := K + 3) "Elixir.Module.Types.Descr"
    "-map_update_widen/3-fun-1-" #[Term.list U]
    (fun pre a => ∃ o', a = o' ∧ MField (F 2) o' ∧
      (∃ Us' : List Term, Us'.length ≤ Us.length + pre.length ∧ OField (· ∈ Us') o') ∧
      ∀ w, denMF Ty den o' w = Bool.true ↔ denMF Ty den out w = Bool.true ∧
      ∀ N ∈ pre, KeptNeg den tagL Ds N → ¬NWide den Ds v N w) negs
    (fun pre N acc mN ⟨o', ea, fo', ⟨Us₁, lUs₁, oUs₁⟩, so'⟩ => by
      subst ea
      obtain ⟨k, nt, nl, rfl, gn, snl⟩ := lits _ mN
      obtain ⟨r, rr, hr⟩ := widen_tagPK obT mono sub fT fN ops inB ob subcB h1 gn gL Bool.true Ds U lU fU hD
      have rr : ∀ n, K ≤ n → Elixir.Module.Types.Descr.«map_widen_domains/3» (D (n + 2)) nt (Term.list U) (.atom "true") = .ok r := rr
      have pureE : ∀ n, (D (n + 3)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-1-" 2
          #[Term.list U]) #[.tuple #[.integer k, nt, fieldsTerm nl], acc] =
          Elixir.Module.Types.Descr.«-map_update_widen/3-fun-1-/3» (D (n + 2)) (Term.list U)
            (.tuple #[.integer k, nt, fieldsTerm nl]) acc := fun n => by
        rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_widen/3-fun-1-/2».pure]
      rcases hr with ⟨-, ⟨d, md, hs⟩, rfl⟩ | ⟨hs, gr, sr⟩
      · -- Discarded: unchanged.
        refine ⟨acc, ⟨acc, rfl, fo', ⟨Us₁, by simp; omega, oUs₁⟩, fun w => ?_⟩, fun m hm => ?_⟩
        · rw [so']
          constructor
          · rintro ⟨h, hn'⟩
            refine ⟨h, fun N mN kN => ?_⟩
            rcases List.mem_append.mp mN with mN | mN
            · exact hn' N mN kN
            · simp at mN; subst mN
              obtain ⟨k', nt', nl', e, ks⟩ := kN
              obtain ⟨-, rfl, -⟩ := tuple3_inj e
              exact absurd (ks d md) hs
          · rintro ⟨h, hn'⟩; exact ⟨h, fun N mN => hn' N (List.mem_append_left _ mN)⟩
        · obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
          rw [pureE]
          simp [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-1-/3», rr n (by omega)]
      · obtain ⟨nb, rnb, fnb, ⟨kb, enb⟩, snb⟩ := map_new_leafW obT (E := F 2) (fun h => sub h) gr
          (FieldsV.mono (fun _ h => lvl_le mono (Nat.zero_le _) (inB h)) snl)
        obtain ⟨d', rd, fd, -, -⟩ := map_diff_lh (den := den) fo' fnb
        obtain ⟨d'', rd', -, sd, -⟩ := map_diff_lh (den := den) (E := Ty)
          (OField.mono (fun _ h => MLit.mono (fun _ h => sub h) h) fo') (OField.mono (fun _ h => MLit.mono (fun _ h => sub h) h) fnb)
        rw [rd] at rd'
        cases rd'
        have od : OField (· ∈ nb :: Us₁) d' := map_diff_keepW fo' fnb rd _
          (OField.mono (fun t h => List.mem_cons_of_mem _ h) oUs₁)
          (by rw [enb]; exact ofield_leaf (by rw [← enb]; exact List.mem_cons_self))
        refine ⟨d', ⟨d', rfl, fd, ⟨nb :: Us₁, by simp; omega, od⟩, fun w => ?_⟩, fun m hm => ?_⟩
        · rw [sd, Bool.and_eq_true, so', Bool.not_eq_true']
          have nw : NWide den Ds v (.tuple #[.integer k, nt, fieldsTerm nl]) w ↔ denMF Ty den nb w = Bool.true := by
            rw [snb, msem_widenW obT (TagV.mono (fun _ h => sub (inB h)) gn) (TagV.mono (fun _ h => sub h) gr) hA sr]
            constructor
            · rintro ⟨k', nt', nl', e, h⟩
              obtain ⟨-, rfl, e₃⟩ := tuple3_inj e
              rw [fieldsTerm_inj e₃]; exact h
            · intro h; exact ⟨k, nt, nl, rfl, h⟩
          constructor
          · rintro ⟨⟨h, hn'⟩, hb⟩
            refine ⟨h, fun N mN kN hN => ?_⟩
            rcases List.mem_append.mp mN with mN | mN
            · exact hn' N mN kN hN
            · simp at mN; subst mN
              rw [nw, hb] at hN; cases hN
          · rintro ⟨h, hn'⟩
            refine ⟨⟨h, fun N mN => hn' N (List.mem_append_left _ mN)⟩, ?_⟩
            cases hb : denMF Ty den nb w
            · rfl
            · exact absurd ((nw).mpr hb) (hn' _ (by simp) ⟨k, nt, nl, rfl, hs rfl⟩)
        · obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
          rw [pureE]
          have ne : r ≠ .atom "discard" := by
            rcases gr with rfl | rfl | ⟨dl, rfl, -⟩
            · simp
            · simp
            · exact fieldsTerm_ne_atom dl "discard"
          simp only [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-1-/3», rr n (by omega), Lynx.Except.ok_bind]
          simp [rnb, rd])
    out ⟨out, rfl, fo, ⟨Us, by simp, oo⟩, fun w => by simp⟩
  subst eo
  exact ⟨r, fun n hn => run (n + 3) (by omega), fo', ⟨Us', lUs', oUs'⟩, so'⟩



theorem widen_linePK (h1 : 1 < M) {v : Term} (hv : B v) (vne : ∃ x, den v x)
    (Ds : List String) (hA : "atom" ∉ Ds) (hD : ∀ d ∈ Ds, d ∈ domainKinds) (neD : Ds ≠ []) {L : Term}
    (hL : MLine B L) (Up Un : List Term) :
    ∃ out, MField (F 2) out ∧ (∃ Us : List Term, Us.length ≤ lineCost L ∧ OField (· ∈ Us) out) ∧
      (∀ w, denMF Ty den out w = Bool.true ↔ WLine den L Ds v w) ∧
      (((∀ n, K ≤ n → (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-3-" 2
          #[Term.list (Ds.map Term.atom), forceOp v]) #[L, .tuple #[Term.list Up, Term.list Un]] =
          .ok (.tuple #[Term.list Up, Term.list (out :: Un)])) ∧
          ∃ tag l negs, L = .tuple #[tag, fieldsTerm l, Term.list negs] ∧ HasReq l) ∨
      (∀ n, K ≤ n → (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-3-" 2
          #[Term.list (Ds.map Term.atom), forceOp v]) #[L, .tuple #[Term.list Up, Term.list Un]] =
          .ok (.tuple #[Term.list (out :: Up), Term.list Un]))) := by
  obtain ⟨tag, l, negs, rfl, g, sl, lits⟩ := hL
  obtain ⟨U, rU, lU, fU⟩ := widen_updatesPK obT mono sub fT fN ops inB ob subcB (by omega) hv vne g Ds
  obtain ⟨T, rT, hT⟩ := widen_tagPK obT mono sub fT fN ops inB ob subcB h1 g g Bool.false Ds U lU fU hD
  rcases hT with ⟨h, -⟩ | ⟨-, gT, sT⟩
  · cases h
  have rT : ∀ n, K ≤ n → Elixir.Module.Types.Descr.«map_widen_domains/3» (D (n + 4)) tag (Term.list U) (.atom "false") = .ok T :=
    fun n hn => rT (n + 2) (by omega)
  obtain ⟨b0, rb0, fb0, ⟨k0, eb0⟩, sb0⟩ := map_new_leafW obT (E := F 2) (fun h => sub h) gT
    (FieldsV.mono (fun _ h => lvl_le mono (Nat.zero_le _) (inB h)) sl)
  obtain ⟨out, rout, fout, ⟨Us, lUs, oUs⟩, sout⟩ := widen_negsPK obT mono sub fT fN ops inB ob subcB h1 g Ds hA U lU fU hD
    negs lits b0 fb0 [b0] (by rw [eb0]; exact ofield_leaf (by simp))
  have semOut : ∀ w, denMF Ty den out w = Bool.true ↔ WLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) Ds v w := by
    intro w
    rw [sout, sb0, msem_widenW obT (TagV.mono (fun _ h => sub (inB h)) g) (TagV.mono (fun _ h => sub h) gT) hA sT]
    constructor
    · rintro ⟨h, hn'⟩; exact ⟨tag, l, negs, rfl, h, hn'⟩
    · rintro ⟨tag', l', negs', e, h, hn'⟩
      obtain ⟨rfl, e₂, e₃⟩ := tuple3_inj e
      obtain rfl := fieldsTerm_inj e₂
      obtain rfl := list_inj e₃
      exact ⟨h, hn'⟩
  -- Some updated kind gets a value.
  have shapeU : ∀ u ∈ U, ∃ d nt, u = .tuple #[.atom d, tagType tag d, nt] ∧ F 1 nt ∧ ∀ x, den nt x ↔ den v x :=
    fun u mu => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mu
      obtain ⟨nt, eu, hnt, snt⟩ := fU (Ds[i]'(by omega), U[i]) (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)
      exact ⟨_, nt, eu, hnt, snt⟩
  have neU : Erlang.erlang.«==/2» (Term.list U) .nil = .ok (.atom "false") := by
    cases U with
    | nil =>
      cases Ds with
      | nil => exact absurd rfl neD
      | cons _ _ => simp at lU
    | cons u U' => simp [Term.list, eqq_val, boolAtom]
  have pureE : ∀ n a, (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-3-" 2
      #[Term.list (Ds.map Term.atom), forceOp v]) #[.tuple #[tag, fieldsTerm l, Term.list negs], a] =
      Elixir.Module.Types.Descr.«-map_update_widen/3-fun-3-/4» (D (n + 4)) (Term.list (Ds.map Term.atom)) (forceOp v)
        (.tuple #[tag, fieldsTerm l, Term.list negs]) a := fun n a => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_widen/3-fun-3-/2».pure]
  have flat : ∀ n, K ≤ n → Erlang.lists.«flatmap/2» (D (n + 4))
      (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-0-" 1 #[forceOp v, tag])
      (Term.list (Ds.map Term.atom)) = .ok (Term.list U) := fun n hn => by
    simpa [Erlang.lists.«flatmap/2», Erlang.erlang.«is_function/2»] using rU (n + 3) (by omega)
  have runAt : ∀ n, K ≤ n → ∀ res, Elixir.Module.Types.Descr.«map_update_domains_add/3» (D (n + 4)) out (fieldsTerm l)
      (.tuple #[Term.list Up, Term.list Un]) = .ok res →
      (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-3-" 2
        #[Term.list (Ds.map Term.atom), forceOp v]) #[.tuple #[tag, fieldsTerm l, Term.list negs],
          .tuple #[Term.list Up, Term.list Un]] = .ok res := by
    intro n hn res ra
    have rWP := widenPair_eval (n + 4) U fun u mu => by
      obtain ⟨d, nt, e, -⟩ := shapeU u mu; exact ⟨_, _, _, e⟩
    obtain ⟨bp, rbp, sbp⟩ := present_anyB (lbF obT sub fT fN 1) (m := n + 3) (by omega)
      (.tuple #[.atom "constant", .tuple #[v, .atom "false"]]) "force" (Or.inl rfl)
      (Term.list [.tuple #[tag, fieldsTerm l, Term.list negs]]) (U.map domPair) fun p mp => by
        obtain ⟨u, mu, rfl⟩ := List.mem_map.mp mp
        obtain ⟨d, nt, rfl, hnt, -⟩ := shapeU u mu
        exact ⟨tagType tag d, nt, by simp [domPair], hnt⟩
    have bpT : bp = Bool.true := by
      obtain ⟨u, mu⟩ : ∃ u, u ∈ U := by
        cases U with
        | nil => cases Ds with
          | nil => exact absurd rfl neD
          | cons _ _ => simp at lU
        | cons u _ => exact ⟨u, List.mem_cons_self⟩
      obtain ⟨d, nt, rfl, -, snt⟩ := shapeU u mu
      obtain ⟨x, hx⟩ := vne
      exact sbp.mpr ⟨_, List.mem_map_of_mem mu, tagType tag d, nt, by simp [domPair], x, (snt x).mpr hx⟩
    subst bpT
    rw [pureE]
    simp [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-3-/4», flat n hn, neU, rT n hn, rb0, rout (n + 1) (by omega),
      rWP, rbp, Lynx.Term.isMember, ra, boolAtom]
  have cost : Us.length ≤ lineCost (.tuple #[tag, fieldsTerm l, Term.list negs]) :=
    Nat.le_trans lUs (by rw [lineCost_eq]; have : [b0].length = 1 := rfl; have := Nat.zero_le (2 ^ negs.length); omega)
  by_cases hr : HasReq l
  · refine ⟨out, fout, ⟨Us, cost, oUs⟩, semOut, Or.inl ⟨fun n hn => runAt n hn _ ?_, tag, l, negs, rfl, hr⟩⟩
    rcases domains_add (n + 3) out sl Up Un with ⟨ra, -⟩ | ⟨-, hr'⟩
    · exact ra
    · exact absurd hr hr'
  · refine ⟨out, fout, ⟨Us, cost, oUs⟩, semOut, Or.inr fun n hn => runAt n hn _ ?_⟩
    rcases domains_add (n + 3) out sl Up Un with ⟨-, hr'⟩ | ⟨ra, -⟩
    · exact absurd hr' hr
    · exact ra

/-- `map_update_widen/3` putting a non-empty static value at several kinds other than atoms, at level `wlev lines`. -/
theorem widen_runPK {v : Term} (hv : B v) (vne : ∃ x, den v x)
    (Ds : List String) (hA : "atom" ∉ Ds) (hD : ∀ d ∈ Ds, d ∈ domainKinds) (neD : Ds ≠ []) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L) (hM : wlev lines ≤ M) :
    ∃ oR : Option Term, ∀ n, K ≤ n → ∃ R, Elixir.Module.Types.Descr.«map_update_widen/3» (D (n + 5)) (Term.list lines)
        (Term.list (Ds.map Term.atom)) (forceOp v) = .ok (.map R) ∧
      MapsDL (F (wlev lines)) Ty den R (fun w => (∃ L ∈ lines, WLine den L Ds v w) ∧ w ≠ wNone) ∧
      mapLookup R (.atom "map") = oR := by
  have hM' : 2 + lines.length + mapClimb (fcost lines + lines.length + 1) 1 + 1 ≤ M := hM
  obtain ⟨r, ⟨Up, Un, rfl, fUp, fUn, lUpn, ⟨Us, lUs, oUs⟩, sU, nU⟩, run⟩ := foldl_rel_atU (K := K + 5)
    "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-3-" #[Term.list (Ds.map Term.atom), forceOp v]
    (fun pre a => ∃ Up Un, a = .tuple #[Term.list Up, Term.list Un] ∧ (∀ b ∈ Up, MField (F 2) b) ∧
      (∀ b ∈ Un, MField (F 2) b) ∧ Up.length + Un.length = pre.length ∧
      (∃ Us : List Term, Us.length ≤ fcost pre ∧ ∀ b ∈ Up, OField (· ∈ Us) b) ∧
      (∀ w, ((∃ b ∈ Up, denMF Ty den b w = Bool.true) ∨ ∃ b ∈ Un, denMF Ty den b w = Bool.true) ↔
        ∃ L ∈ pre, WLine den L Ds v w) ∧
      ∀ b ∈ Un, ∀ w, denMF Ty den b w = Bool.true → w ≠ wNone) lines
    (fun pre L a mL ⟨Up, Un, ea, fUp, fUn, lUpn, ⟨Us, lUs, oUs⟩, sU, nU⟩ => by
      subst ea
      obtain ⟨out, fout, ⟨UsL, lUsL, oUsL⟩, sout, h⟩ := widen_linePK obT mono sub fT fN ops inB ob subcB
        (by unfold wlev at hM; omega) hv vne Ds hA hD neD (hl L mL) Up Un
      have fc : fcost (pre ++ [L]) = fcost pre + lineCost L := by simp [fcost]
      rcases h with ⟨run, tag, l, negs, rfl, hr⟩ | run
      · obtain ⟨tag', l', negs', e, -, sl, -⟩ := hl _ mL
        obtain ⟨-, e₂, -⟩ := tuple3_inj e
        obtain rfl := fieldsTerm_inj e₂
        refine ⟨_, ⟨Up, out :: Un, rfl, fUp, fun b mb => ?_, by simp; omega, ⟨Us, by omega, oUs⟩, fun w => ?_,
          fun b mb w hb => ?_⟩, fun m hm => ?_⟩
        · rcases List.mem_cons.mp mb with rfl | mb
          · exact fout
          · exact fUn b mb
        · constructor
          · rintro (⟨b, mb, hb⟩ | ⟨b, mb, hb⟩)
            · obtain ⟨L, mL, hL⟩ := (sU w).mp (Or.inl ⟨b, mb, hb⟩)
              exact ⟨L, List.mem_append_left _ mL, hL⟩
            · rcases List.mem_cons.mp mb with rfl | mb
              · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), (sout w).mp hb⟩
              · obtain ⟨L, mL, hL⟩ := (sU w).mp (Or.inr ⟨b, mb, hb⟩)
                exact ⟨L, List.mem_append_left _ mL, hL⟩
          · rintro ⟨L, mL, hL⟩
            rcases List.mem_append.mp mL with mL | mL
            · rcases (sU w).mpr ⟨L, mL, hL⟩ with h | ⟨b, mb, hb⟩
              · exact Or.inl h
              · exact Or.inr ⟨b, List.mem_cons_of_mem _ mb, hb⟩
            · simp at mL; subst mL
              exact Or.inr ⟨out, List.mem_cons_self, (sout w).mpr hL⟩
        · rcases List.mem_cons.mp mb with rfl | mb
          · obtain ⟨tag', l', negs', e', hw, -⟩ := (sout w).mp hb
            obtain ⟨rfl, e₂, -⟩ := tuple3_inj e'
            obtain rfl := fieldsTerm_inj e₂
            exact wmsem_ne_none sl hr hw
          · exact nU b mb w hb
        · obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
          exact run k (by omega)
      · refine ⟨_, ⟨out :: Up, Un, rfl, fun b mb => ?_, fUn, by simp; omega,
          ⟨Us ++ UsL, by simp; omega, fun b mb => ?_⟩, fun w => ?_, nU⟩, fun m hm => ?_⟩
        · rcases List.mem_cons.mp mb with rfl | mb
          · exact fout
          · exact fUp b mb
        · rcases List.mem_cons.mp mb with rfl | mb
          · exact OField.mono (fun t h => List.mem_append_right _ h) oUsL
          · exact OField.mono (fun t h => List.mem_append_left _ h) (oUs b mb)
        · constructor
          · rintro (⟨b, mb, hb⟩ | ⟨b, mb, hb⟩)
            · rcases List.mem_cons.mp mb with rfl | mb
              · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), (sout w).mp hb⟩
              · obtain ⟨L', mL', hL⟩ := (sU w).mp (Or.inl ⟨b, mb, hb⟩)
                exact ⟨L', List.mem_append_left _ mL', hL⟩
            · obtain ⟨L', mL', hL⟩ := (sU w).mp (Or.inr ⟨b, mb, hb⟩)
              exact ⟨L', List.mem_append_left _ mL', hL⟩
          · rintro ⟨L', mL', hL⟩
            rcases List.mem_append.mp mL' with mL' | mL'
            · rcases (sU w).mpr ⟨L', mL', hL⟩ with ⟨b, mb, hb⟩ | h
              · exact Or.inl ⟨b, List.mem_cons_of_mem _ mb, hb⟩
              · exact Or.inr h
            · simp at mL'; subst mL'
              exact Or.inl ⟨out, List.mem_cons_self, (sout w).mpr hL⟩
        · obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
          exact run k (by omega))
    (.tuple #[.nil, .nil]) ⟨[], [], rfl, by simp, by simp, rfl, ⟨[], by simp, by simp⟩, fun w => by simp, by simp⟩
  obtain ⟨oR, hR⟩ := domains_resultPK obT mono sub fT fN ops (j := 2) (nU := lines.length)
    (T := fcost lines + lines.length) hM' Up Un fUp fUn (by omega) (by omega) Us (by omega) oUs
  refine ⟨oR, fun n hn => ?_⟩
  obtain ⟨R, rR, mR, lR⟩ := hR (n + 3) (by omega)
  refine ⟨R, ?_, ⟨mR.1, mR.2.1, fun w => (mR.2.2 w).trans ?_⟩, lR⟩
  · simp [Elixir.Module.Types.Descr.«map_update_widen/3», run (n + 5) (by omega)]
    simpa [Term.list] using rR
  · constructor
    · rintro (⟨h, hn'⟩ | ⟨b, mb, hb⟩)
      · exact ⟨(sU w).mp (Or.inl h), hn'⟩
      · exact ⟨(sU w).mp (Or.inr ⟨b, mb, hb⟩), nU b mb w hb⟩
    · rintro ⟨h, hn'⟩
      rcases (sU w).mpr h with h' | h'
      · exact Or.inl ⟨h', hn'⟩
      · exact Or.inr h'



/-- `map_update_widen/3` with an empty value updates no line. -/
theorem widen_run_emptyPK {v : Term} (hv : B v)
    (nv : ¬∃ x, den v x) (Ds : List String) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L)
    (hM : wlev lines ≤ M) :
    ∃ oR : Option Term, ∀ n, K ≤ n → ∃ R, Elixir.Module.Types.Descr.«map_update_widen/3» (D (n + 5)) (Term.list lines)
        (Term.list (Ds.map Term.atom)) (forceOp v) = .ok (.map R) ∧ MapsDL (F (wlev lines)) Ty den R (fun _ => False) ∧
      mapLookup R (.atom "map") = oR := by
  have hM' : 2 + lines.length + mapClimb (fcost lines + lines.length + 1) 1 + 1 ≤ M := hM
  have flat : ∀ n, K ≤ n → ∀ tag, TagV B tag → Erlang.lists.«flatmap/2» (D (n + 4))
      (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-0-" 1 #[forceOp v, tag])
      (Term.list (Ds.map Term.atom)) = .ok .nil := fun n hn tag g => by
    have : ∀ Ds : List String, Erlang.lists.«flatmap_1/2» (D (n + 4))
        (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-0-" 1 #[forceOp v, tag])
        (Term.list (Ds.map Term.atom)) = .ok .nil := by
      intro Ds
      induction Ds with
      | nil => simp [Erlang.lists.«flatmap_1/2», Term.list]
      | cons d Ds ih =>
        rw [Erlang.lists.«flatmap_1/2».eq_def]
        simp only [List.map_cons, Term.list] at ih ⊢
        simp [Erlang.program.«Elixir.Module.Types.Descr:-map_update_widen/3-fun-0-/1».pure,
          widen_update_emptyL obT mono sub fT fN ops inB ob subcB (by omega) (m := n + 3) (by omega) hv nv g d, ih]
    simpa [Erlang.lists.«flatmap/2», Erlang.erlang.«is_function/2»] using this Ds
  obtain ⟨r, rfl, run⟩ := foldl_rel_atU (K := K + 5) "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-3-"
    #[Term.list (Ds.map Term.atom), forceOp v] (fun _ a => a = .tuple #[.nil, .nil]) lines
    (fun pre L a mL ha => by
      subst ha
      obtain ⟨tag, l, negs, rfl, g, -, -⟩ := hl L mL
      refine ⟨_, rfl, fun m hm => ?_⟩
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 5 := ⟨m - 5, by omega⟩
      rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_widen/3-fun-3-/2».pure]
      simp [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-3-/4», flat n (by omega) tag g, Erlang.erlang.«==/2»])
    _ rfl
  obtain ⟨oR, hR⟩ := domains_resultPK obT mono sub fT fN ops (j := 2) (nU := lines.length)
    (T := fcost lines + lines.length) hM' [] [] (by simp) (by simp) (by simp) (by simp) []
    (by simp) (by simp)
  refine ⟨oR, fun n hn => ?_⟩
  obtain ⟨R, rR, mR, lR⟩ := hR (n + 3) (by omega)
  refine ⟨R, ?_, ⟨mR.1, mR.2.1, fun w => (mR.2.2 w).trans (by simp)⟩, lR⟩
  simp [Elixir.Module.Types.Descr.«map_update_widen/3», run (n + 5) (by omega)]
  simpa [Term.list] using rR



end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Puts at finite atom keys over the leveled classes of a group (`RecGroupDPutP`), with results fixed at every call
depth from a bound on. -/

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4)) (obT : OptBase Ty V den K)
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a) (subB : ∀ {a}, B a → Ty a)
  (sub : ∀ {i a}, F i a → Ty a) (ops : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K S)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
include ob mz obT mono inB subB sub ops cv

/-- The force clause of `map_update_named_key/5` putting a value of `B` at an atom of lines over `B`: map fields of
the level of the popped lines holding, over `Ty`, the maps of the lines with the key set to a value of the type. -/
theorem put_linesPK (a : String) {v : Term} (hv : B v) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : fcost lines ≤ M) :
    ∃ bdds : List Term, (∀ n, K + 4 ≤ n → ∀ (ow : Bool) (Fo : Term),
        (ow = Bool.true → Elixir.Module.Types.Descr.«map_dnf_fetch_static/2» (D (n + 3)) (Term.list lines) (.atom a) =
          .ok Fo) →
        Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3)) (Term.list lines) (.atom a)
          (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], .atom "force"]) (.atom "true")
          (boolAtom ow) = .ok (.tuple #[Term.list bdds, if ow then Fo else .atom "nil"])) ∧ bdds.length ≤ 1 ∧
      (∀ b ∈ bdds, MField (F (fcost lines)) b) ∧
      ∀ w, (∃ b ∈ bdds, denMF Ty den b w = Bool.true) ↔
        PutAt den v a w ∧ ∃ L ∈ lines, ∃ o, InMLine den L (setK a o w) := by
  have lp := leafPut_putO obT a (subB hv)
  have hvF : F (fcost lines) v := lvl_le mono (Nat.zero_le _) (inB hv)
  have incF : ∀ {x}, F (fcost lines) x → Ty x := fun h => sub h
  obtain ⟨r, rr, fr, kr, sr⟩ := mdnf_popLU ob mz obT mono inB subB sub ops cv a lines hl hc
  rcases kr with ⟨k, rfl⟩ | wr
  · obtain ⟨lit', run, ml', il', sem⟩ := lp.top k
    obtain ⟨lit'', run', ml'', -⟩ := put_topM (den := den) obT incF a hvF k
    rw [run] at run'; cases run'
    refine ⟨[lit'], fun n hn ow Fo hF => ?_, by simp, fun b mb => by
      rw [List.mem_singleton] at mb; subst mb; obtain ⟨k', x, y, rfl⟩ := il'; exact Or.inr (Bdd.leaf_iff.mpr ml''),
      fun w => ?_⟩
    · cases ow
      · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», rr (n + 3) (by omega), Elixir.Module.Types.Descr.«map_put_key_bdd/5»,
          run, Lynx.Term.isMember, Term.list, boolAtom]
      · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», rr (n + 3) (by omega), Elixir.Module.Types.Descr.«map_put_key_bdd/5»,
          run, Lynx.Term.isMember, Term.list, boolAtom, hF rfl]
    · obtain ⟨k', x, y, rfl⟩ := il'
      have top := (sr w).mp (by simp [denMF_top])
      simp only [List.mem_singleton, exists_eq_left]
      rw [denMF_bdd (Bdd.leaf_iff.mpr ml'), eval_leaf, sem, bp_true]
      exact ⟨fun h => ⟨h, top⟩, fun h => h.1⟩
  obtain ⟨r', run, wr', sem⟩ := put_bdd a lp _ r wr (fun _ h => h) Bool.false
  -- The literals of the popped field lie in the level.
  have wF : Bdd (MLit (F (fcost lines))) r := by
    rcases fr with ⟨k, rfl⟩ | wF
    · exact absurd ⟨_, rfl⟩ (mlit_not _ (Bdd.leaf_iff.mp wr).1)
    · exact wF
  obtain ⟨r'', run', wr''⟩ := put_bdd_mem (den := den) obT incF a hvF _ r (bdd_and wF wr)
    (fun t h => ⟨h.1, h.2.2⟩) Bool.false
  rw [run] at run'; cases run'
  have wr₀ : Bdd (MLit Ty) r := wr.mono fun _ h => h.1
  by_cases bot : r = .atom "bdd_bot"
  · subst bot
    refine ⟨[], fun n hn ow Fo hF => ?_, by simp, by simp, fun w => ?_⟩
    · cases ow
      · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», rr (n + 3) (by omega), Lynx.Term.isMember, Term.list, boolAtom]
      · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», rr (n + 3) (by omega), Lynx.Term.isMember, Term.list, boolAtom, hF rfl]
    · simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and]
      intro _ h
      have := (sr w).mpr h
      simp [denMF_bot] at this
  refine ⟨[r'], fun n hn ow Fo hF => ?_, by simp, fun b mb => by rw [List.mem_singleton] at mb; subst mb; exact Or.inr wr'',
    fun w => ?_⟩
  · have run' : Elixir.Module.Types.Descr.«map_put_key_bdd/5» r (.atom a) v (.atom "false") (.atom "false") = .ok r' := run
    rcases wr₀.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h, lit, c, u, d, rfl⟩
    · cases ow
      · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», rr (n + 3) (by omega), run', Lynx.Term.isMember, Term.list, boolAtom]
      · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», rr (n + 3) (by omega), run', Lynx.Term.isMember, Term.list, boolAtom,
          hF rfl]
    · exact absurd rfl bot
    all_goals
      cases ow
      · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», rr (n + 3) (by omega), run', Lynx.Term.isMember, Term.list, boolAtom]
      · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», rr (n + 3) (by omega), run', Lynx.Term.isMember, Term.list, boolAtom,
          hF rfl]
  · simp only [List.mem_singleton, exists_eq_left]
    rw [denMF_bdd (wr'.mono fun _ h => h), ← sr, denMF_bdd wr₀]
    by_cases hp : PutAt den v a w
    · rw [(sem w).1 hp]; simp [hp]
    · rw [(sem w).2 rfl hp]; simp [hp]



/-- `map_update_named_keys/8` forcing a value of `B` at a list of atoms of lines over `B`: the puts at each atom, map
fields of the level of the popped lines. -/
theorem union_namedPK {v : Term} (hv : B v) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : fcost lines ≤ M) :
    ∀ (A : List String) (Y : List Term) (f : Bool), ∃ bdds : List Term,
      (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 4)) (.tuple #[.map [], Term.list Y, .nil, boolAtom f])
        (Term.list lines) (Term.list (A.map Term.atom)) (forceOp v) (.atom "true") (.atom "true") (.atom "false")
        (.atom "true") = .ok (.tuple #[.map [], Term.list (bdds ++ Y), .nil, boolAtom (f || !A.isEmpty)])) ∧
      (∀ b ∈ bdds, MField (F (fcost lines)) b) ∧ bdds.length ≤ A.length ∧
      ∀ w, (∃ b ∈ bdds, denMF Ty den b w = Bool.true) ↔
        ∃ a ∈ A, PutAt den v a w ∧ ∃ L ∈ lines, ∃ o, InMLine den L (setK a o w) := by
  -- The fold over the keys.
  have loop : ∀ (A : List String) (Y : List Term) (f : Bool), ∃ bdds : List Term,
      (∀ n, K + 4 ≤ n → Erlang.lists.«foldl_1/3» (D (n + 4))
        (.function false "Elixir.Module.Types.Descr" "-map_update_named_keys/8-fun-0-" 2
          #[Term.list lines, forceOp v, .atom "true", .atom "true", .atom "true", .atom "false", .atom "true"])
        (.tuple #[.map [], Term.list Y, .nil, boolAtom f]) (Term.list (A.map Term.atom)) =
        .ok (.tuple #[.map [], Term.list (bdds ++ Y), .nil, boolAtom (f || !A.isEmpty)])) ∧
      (∀ b ∈ bdds, MField (F (fcost lines)) b) ∧ bdds.length ≤ A.length ∧
      ∀ w, (∃ b ∈ bdds, denMF Ty den b w = Bool.true) ↔
        ∃ a ∈ A, PutAt den v a w ∧ ∃ L ∈ lines, ∃ o, InMLine den L (setK a o w) := by
    intro A
    induction A with
    | nil => intro Y f; exact ⟨[], fun n _ => by simp [Erlang.lists.«foldl_1/3», Term.list], by simp, by simp, by simp⟩
    | cons a rest ih =>
      intro Y f
      obtain ⟨ba, rba, lba, fba, sba⟩ := put_linesPK ob mz obT mono inB subB sub ops cv a hv lines hl hc
      have rba : ∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3)) (Term.list lines) (.atom a)
          (forceOp v) (.atom "true") (.atom "false") = .ok (.tuple #[Term.list ba, .atom "nil"]) := by
        intro n hn; simpa [boolAtom] using rba n hn Bool.false .nil (by simp)
      obtain ⟨br, rbr, fbr, lbr, sbr⟩ := ih (ba ++ Y) Bool.true
      refine ⟨br ++ ba, fun n hn => ?_, fun b mb => ?_, by simp; omega, fun w => ?_⟩
      · have rbr := rbr n hn
        rw [Erlang.lists.«foldl_1/3».eq_def]
        simp only [Term.list, List.map] at rbr ⊢
        simp [Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_keys/8-fun-0-/2».pure,
          Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9», rba n hn,
          append_list]
        simpa [boolAtom, Term.list] using rbr
      · rcases List.mem_append.mp mb with mb | mb
        · exact fbr b mb
        · exact fba b mb
      · constructor
        · rintro ⟨b, mb, hb⟩
          rcases List.mem_append.mp mb with mb | mb
          · obtain ⟨a', ma', h⟩ := (sbr w).mp ⟨b, mb, hb⟩
            exact ⟨a', List.mem_cons_of_mem _ ma', h⟩
          · exact ⟨a, List.mem_cons_self, (sba w).mp ⟨b, mb, hb⟩⟩
        · rintro ⟨a', ma', h⟩
          rcases List.mem_cons.mp ma' with rfl | ma'
          · obtain ⟨b, mb, hb⟩ := (sba w).mpr h
            exact ⟨b, List.mem_append_right _ mb, hb⟩
          · obtain ⟨b, mb, hb⟩ := (sbr w).mpr ⟨a', ma', h⟩
            exact ⟨b, List.mem_append_left _ mb, hb⟩
  intro A Y f
  obtain ⟨bdds, run, fb, lb, sb⟩ := loop A Y f
  refine ⟨bdds, fun n hn => ?_, fb, lb, sb⟩
  have run := run n hn
  simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
    Erlang.erlang.«not/1», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», Lynx.Except.orElse]
  cases A with
  | nil =>
    simp [Term.list, Erlang.lists.«foldl_1/3»] at run
    obtain rfl : bdds = [] := by simpa using (list_inj run).symm
    simp [Term.list]
  | cons a t => simp only [Term.list, List.map] at run ⊢; rw [Erlang.lists.«foldl_1/3».eq_def] at run; simpa using run



end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_static_dnf/6` forcing a static value at a split of static keys over the leveled classes of a group
(`RecGroupDPutD`), with results fixed at every call depth from a bound on. -/

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4))
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
include ob mz obT mono sub fT fN ops inB

/-- `map_update_box/6` putting a non-empty static value at the named keys of a type and every domain. -/
theorem box_runAllPK (lines : List Term) (bdd : Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hne : lines ≠ []) {v : Term} (hv : B v)
    (vne : ∃ x, den v x) (ks AK Ds : List String)
    (hD : ∀ d ∈ Ds, d ∈ domainKinds) (hA : "atom" ∈ Ds) (hL : Ds.length = 12) (hM : boxLvl lines + 1 + mapClimb 3 1 + 1 ≤ M) :
    ∃ (NK : List String) (oR : Option Term), (∀ n, K + 4 ≤ n → ∃ R, Elixir.Module.Types.Descr.«map_update_box/6» (D (n + 4))
        bdd (Term.list lines) (Term.list (ks.map Term.atom)) (Term.list (Ds.map Term.atom)) (forceOp v)
        (Term.list (AK.map Term.atom)) = .ok (.map R) ∧
      MapsDL (F (boxLvl lines + 1 + mapClimb 3 1 + 1)) Ty den R (fun w => BoxSynD den lines ks NK Ds v w ∧ w ≠ wNone) ∧
      mapLookup R (.atom "map") = oR) ∧ (∀ s ∈ AK, s ∈ NK) ∧
      (∀ L ∈ lines, ∀ s, LineNames L s → s ∈ NK) ∧ (∀ s ∈ NK, s ∈ AK ∨ ∃ L ∈ lines, LineNames L s) := by
  have hl' : ∀ L ∈ lines, MLine B L := fun L m => (hl L m).1
  obtain ⟨NK, ndNK, saNK, akNK, lnNK, orNK, rXN⟩ := box_namedPK (E := B) lines hl' AK
  obtain ⟨P, Q, rPQ, hP, fP, uQ, cQ, nQ, kQ⟩ := box_fieldsPK ob mz obT mono sub fT fN ops inB lines hl hv ks NK ndNK
    (by unfold boxLvl at hM; omega)
  obtain ⟨Q', rQ', subQ', supQ', -⟩ := box_filterPK (lbF obT sub fT fN (fcost lines + 1)) Q uQ
  obtain ⟨T, U, rTU, lowT, semT, duU, neU⟩ := box_domainsPK obT mono sub fT fN ops inB lines hl' hv Ds hD
    (by unfold boxLvl at hM; omega)
  have sP : FieldsV (F (fcost lines + 1)) P := by
    refine ⟨fun e me => ?_, ?_⟩
    · obtain ⟨s, e₁, fe, -⟩ := fP e me; exact ⟨⟨s, e₁⟩, fe⟩
    · have := saNK; rw [← hP] at this; exact List.pairwise_map.mp this
  -- The field of a named key over the lines.
  have lookP : ∀ s ∈ NK, ∃ f, mapLookup P (.atom s) = some f ∧ FieldValue (F (fcost lines + 1)) f ∧
      ∀ o, FieldSem den f o ↔ ∃ L ∈ lines, LongM den L s o := fun s ms => by
    have : Term.atom s ∈ P.map Prod.fst := by rw [hP]; exact List.mem_map_of_mem ms
    obtain ⟨e, me, e₁⟩ := List.mem_map.mp this
    obtain ⟨s', e₁', fe, se⟩ := fP e me
    rw [e₁] at e₁'; cases e₁'
    exact ⟨e.2, lookup_of_mem sP me e₁, fe, se⟩
  obtain ⟨P2, rP2, sP2, keysP2, lookP2⟩ := box_storePK (lcF obT mono sub fT fN ops (i := fcost lines + 1) (by unfold boxLvl at hM; omega))
    sP Q' (fun q mq => by
      obtain ⟨s, -, old, new, rfl, hold, sold, hnew, -⟩ := uQ q (subQ'.subset mq)
      have ms : s ∈ NK := by
        have := kQ _ (subQ'.subset mq); simp only [updKey] at this; simpa using this
      obtain ⟨f, lf, -, sf⟩ := lookP s ms
      exact ⟨s, old, new, rfl, hold, hnew, f, lf, fun o => (sold o).trans (sf o).symm⟩)
    ((subQ'.map updKey).nodup nQ)
  -- The tag, open when every kind holds `term()`.
  have gT := lowTag_tagV lowT
  classical
  let T2 := if Term.compare (Term.fuel T allTerm) T allTerm = .eq then Term.atom "open" else T
  have gT2 : TagV (F (boxLvl lines)) T2 := by
    by_cases e : Term.compare (Term.fuel T allTerm) T allTerm = .eq
    · simp only [T2, e, ↓reduceIte]; exact Or.inl rfl
    · simp only [T2, e, ↓reduceIte]; exact TagV.mono (fun _ h => lvl_le mono (by unfold boxLvl; omega) h) gT
  have semT2 : ∀ kind ∈ domainKinds, ∀ x, den (tagType T2 kind) x ↔ BoxTagD den lines v Ds kind x := by
    intro kind mk x
    rw [← semT kind mk x]
    by_cases e : Term.compare (Term.fuel T allTerm) T allTerm = .eq
    · simp only [T2, e, ↓reduceIte, tagType]
      exact ⟨fun _ => allTerm_fullB (lbF obT sub fT fN (lines.length + 2)) gT e kind mk x, fun _ => obT.den_term x⟩
    · simp only [T2, e, ↓reduceIte]
  obtain ⟨bo, rbo, fbo, -, sbo⟩ := map_new_leafB (lbF obT sub fT fN (boxLvl lines)) gT2
    (FieldsV.mono (fun _ h => lvl_le mono (by unfold boxLvl; omega) h) sP2)
  have obo : OField (· ∈ [bo]) bo := by
    obtain ⟨kb, ebo⟩ := map_new_shape gT2 rbo
    rw [ebo]; exact Or.inr (Bdd.leaf_iff.mpr (List.mem_singleton_self _))
  -- The box joins the updated maps, without the empty map unless some key is required.
  obtain ⟨Up, Un, ra, fUp, fUn, lUp, lUn, oUp, sU⟩ : ∃ Up Un, (∀ n, Elixir.Module.Types.Descr.«map_update_domains_add/3»
      (D (n + 4)) bo (fieldsTerm P2) (.tuple #[.nil, .nil]) = .ok (.tuple #[Term.list Up, Term.list Un])) ∧
      (∀ b ∈ Up, MField (F (boxLvl lines)) b) ∧ (∀ b ∈ Un, MField (F (boxLvl lines)) b) ∧ Up.length ≤ 1 ∧ Un.length ≤ 1 ∧
      (∀ b ∈ Up, OField (· ∈ [bo]) b) ∧
      ∀ w, (((∃ b ∈ Up, denMF Ty den b w = Bool.true) ∧ w ≠ wNone) ∨ ∃ b ∈ Un, denMF Ty den b w = Bool.true) ↔
        denMF Ty den bo w = Bool.true ∧ w ≠ wNone := by
    by_cases hreq : HasReq P2
    · refine ⟨[], [bo], fun n => ?_, by simp, by simpa using fbo, by simp, by simp, by simp, fun w => ?_⟩
      · rcases domains_add (n + 3) bo sP2 [] [] with ⟨ra, -⟩ | ⟨-, h⟩
        · simpa [Term.list] using ra
        · exact absurd hreq h
      simp only [List.not_mem_nil, false_and, exists_false, false_or, List.mem_singleton, exists_eq_left]
      refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
      have := (sbo w).mp h
      exact msem_req_ne_none sP2 hreq this
    · refine ⟨[bo], [], fun n => ?_, by simpa using fbo, by simp, by simp, by simp,
        fun b mb => by simp at mb; subst mb; exact obo, fun w => ?_⟩
      · rcases domains_add (n + 3) bo sP2 [] [] with ⟨-, h⟩ | ⟨ra, -⟩
        · exact absurd h hreq
        · simpa [Term.list] using ra
      simp
  obtain ⟨oR, hRU⟩ := domains_resultPK obT mono sub fT fN ops (j := boxLvl lines) (nU := 1) (T := 2) hM
    Up Un fUp fUn lUp lUn [bo] (by simp; omega) oUp
  -- The output holds the maps of the box.
  have noneP : ∀ s, s ∉ NK → mapLookup P (.atom s) = none := fun s ns => by
    cases h : mapLookup P (.atom s) with
    | none => rfl
    | some f =>
      obtain ⟨e, me, e₁, -⟩ := lookup_some_mem h
      have : Term.atom s ∈ NK.map Term.atom := by rw [← hP]; exact List.mem_map.mpr ⟨e, me, e₁⟩
      exact absurd (by simpa using this) ns
  -- Each key and line has a value or absence.
  have someOld : ∀ s, ∃ o, ∃ L ∈ lines, LongM den L s o := fun s => by
    obtain ⟨L, mL⟩ := List.exists_mem_of_ne_nil lines hne
    obtain ⟨w, hw⟩ := (hl L mL).2
    exact ⟨_, L, mL, w, hw, rfl⟩
  have semNew : ∀ s ∈ NK, ∀ o, (∃ q ∈ Q', ∃ old new, q = .tuple #[.atom s, old, new] ∧ FieldSem den new o) ↔
      s ∈ ks ∧ ∃ x, o = some x ∧ den v x := fun s ms o => by
    constructor
    · rintro ⟨q, mq, old, new, rfl, hq⟩
      obtain ⟨s', ks', old', new', e', -, sold', -, snew'⟩ := uQ _ (subQ'.subset mq)
      obtain ⟨e₁, rfl, rfl⟩ := tuple3_inj e'
      cases Term.atom.inj e₁
      exact ⟨ks', ((snew' o).mp hq).1⟩
    · rintro ⟨sk, x, rfl, hx⟩
      obtain ⟨q, mq, old, new, rfl, hold, sold, hnew, snew⟩ := cQ s ms sk
      obtain ⟨o', L, mL, hL⟩ := someOld s
      have hn : FieldSem den new (some x) := (snew _).mpr ⟨⟨x, rfl, hx⟩, o', (sold o').mpr ⟨L, mL, hL⟩⟩
      exact ⟨_, supQ' _ mq ⟨_, hn⟩, old, new, rfl, hn⟩
  have semBo : ∀ w, MSem den T2 P2 w ↔ BoxSynD den lines ks NK Ds v w := fun w => by
    rw [msem_keys]
    constructor
    · intro h
      refine ⟨fun s ms => ?_, fun s ns => ?_, fun k i => ?_⟩
      · have := h (.atom s)
        simp only [KeyAllow, FSem] at this
        obtain ⟨f, lf, -, sf⟩ := lookP s ms
        cases l2 : mapLookup P2 (.atom s) with
        | none => exact absurd ((keysP2 s).mp l2) (by simp [lf])
        | some f2 =>
          rw [l2] at this
          rcases (lookP2 s _).mp ⟨f2, l2, this⟩ with ⟨f', lf', h'⟩ | h'
          · rw [lf] at lf'; cases lf'; exact Or.inl ((sf _).mp h')
          · exact Or.inr ((semNew s ms _).mp h')
      · have := h (.atom s)
        simp only [KeyAllow, FSem] at this
        rw [(keysP2 s).mpr (noneP s ns)] at this
        rcases (tagSem_iffB (lbF obT sub fT fN (boxLvl lines)) gT2 _ _).mp this with h' | ⟨x, h', hx⟩
        · exact Or.inl h'
        · exact Or.inr ⟨x, h', (semT2 "atom" (by simp [domainKinds]) x).mp hx⟩
      · have := h (.dom k i)
        simp only [KeyAllow] at this
        rcases (tagSem_iffB (lbF obT sub fT fN (boxLvl lines)) gT2 _ _).mp this with h' | ⟨x, h', hx⟩
        · exact Or.inl h'
        · exact Or.inr ⟨x, h', (semT2 _ (domKind_mem k) x).mp hx⟩
    · rintro ⟨hn, hu, hd⟩ q
      cases q with
      | atom s =>
        simp only [KeyAllow, FSem]
        by_cases ms : s ∈ NK
        · obtain ⟨f, lf, -, sf⟩ := lookP s ms
          have hf : (∃ f', mapLookup P (.atom s) = some f' ∧ FieldSem den f' (w (.atom s))) ∨
              ∃ q ∈ Q', ∃ old new, q = .tuple #[.atom s, old, new] ∧ FieldSem den new (w (.atom s)) := by
            rcases hn s ms with h' | h'
            · exact Or.inl ⟨f, lf, (sf _).mpr h'⟩
            · exact Or.inr ((semNew s ms _).mpr h')
          obtain ⟨f2, l2, h2⟩ := (lookP2 s _).mpr hf
          rw [l2]; exact h2
        · rw [(keysP2 s).mpr (noneP s ms)]
          simp only
          rw [tagSem_iffB (lbF obT sub fT fN (boxLvl lines)) gT2]
          rcases hu s ms with h' | ⟨x, h', hx⟩
          · exact Or.inl h'
          · exact Or.inr ⟨x, h', (semT2 "atom" (by simp [domainKinds]) x).mpr hx⟩
      | dom k i =>
        simp only [KeyAllow]
        rw [tagSem_iffB (lbF obT sub fT fN (boxLvl lines)) gT2]
        rcases hd k i with h' | ⟨x, h', hx⟩
        · exact Or.inl h'
        · exact Or.inr ⟨x, h', (semT2 _ (domKind_mem k) x).mpr hx⟩
  refine ⟨NK, oR, fun n hn => ?_, akNK, lnNK, orNK⟩
  obtain ⟨R, rR, mR, lR⟩ := hRU (n + 2) (by omega)
  refine ⟨R, ?_, ⟨mR.1, mR.2.1, fun w => (mR.2.2 w).trans ((sU w).trans (by rw [sbo, semBo]))⟩, lR⟩
  · obtain ⟨X, rX, rNK⟩ := rXN (n + 1)
    have rPQ := rPQ n hn
    have rQ' := rQ' (n + 3) (by omega)
    have rTU := rTU (n + 3) (by omega)
    have rP2 := rP2 (n + 3) (by omega)
    have ra := ra n
    unfold Elixir.Module.Types.Descr.«map_update_box/6»
    have rTU' := rTU
    simp only [domainKinds, List.map] at rTU'
    have hU : U ≠ [] := neU.mpr ⟨List.ne_nil_of_mem hA, vne⟩
    have eqU : Erlang.erlang.«==/2» (Term.list U) .nil = .ok (.atom "false") := by
      cases U with
      | nil => exact absurd rfl hU
      | cons u us => simp [Term.list, eqq_val, boolAtom]
    -- The pairs of old and new types of the updates, and whether some new type holds a value.
    have rKP := keyPair_eval (n + 4) Q' fun q mq => by
      obtain ⟨s, -, old, new, rfl, ⟨t, o, rfl, -⟩, -, ⟨t', o', rfl, -⟩, -⟩ := uQ q (subQ'.subset mq)
      exact ⟨_, _, _, _, _, rfl⟩
    have rDP := domPair_eval (n + 4) U fun u mu => by
      obtain ⟨d, o, nt, rfl, -⟩ := duU u mu; exact ⟨d, o, nt, rfl⟩
    have rAp := append_list (Q'.map keyPair) (U.map domPair)
    obtain ⟨bp, rbp, sbp⟩ := present_anyB (lbF obT sub fT fN (boxLvl lines)) (m := n + 3) (by omega)
      (.tuple #[.atom "constant", .tuple #[v, .atom "false"]]) "force" (Or.inl rfl)
      (Term.list lines) (Q'.map keyPair ++ U.map domPair) fun p mp => by
        rcases List.mem_append.mp mp with mp | mp
        · obtain ⟨q, mq, rfl⟩ := List.mem_map.mp mp
          obtain ⟨s, -, old, new, rfl, ⟨t, o, rfl, -⟩, -, ⟨t', o', rfl, ht'⟩, -⟩ := uQ q (subQ'.subset mq)
          exact ⟨t, t', by simp [keyPair], lvl_le mono (by unfold boxLvl; omega) ht'⟩
        · obtain ⟨u, mu, rfl⟩ := List.mem_map.mp mp
          obtain ⟨d, o, nt, rfl, hnt, -⟩ := duU u mu
          exact ⟨o, nt, by simp [domPair], lvl_le mono (by unfold boxLvl; omega) hnt⟩
    have bpT : bp = Bool.true := by
      obtain ⟨u, us, rfl⟩ : ∃ u us, U = u :: us := by cases U with | nil => exact absurd rfl hU | cons u us => exact ⟨u, us, rfl⟩
      obtain ⟨d, o, nt, rfl, -, x, hx⟩ := duU _ List.mem_cons_self
      exact sbp.mpr ⟨_, List.mem_append_right _ List.mem_cons_self, o, nt, by simp [domPair], x, hx⟩
    subst bpT
    have neL : Term.list (Q'.map keyPair ++ U.map domPair) ≠ .nil := by
      cases U with
      | nil => exact absurd rfl hU
      | cons u us => cases Q' <;> simp [Term.list]
    have rAll : Erlang.lists.«map/2» (D (n + 4))
        (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-anonymous-0-" 1 #[])
        (Term.list (domainKinds.map Term.atom)) = .ok allTerm := by
      have := all_term_run _ (Or.inl rfl) (n + 3)
      rwa [usort_sorted _ kinds_sa, Lynx.Except.ok_bind] at this
    have uK := usort_sorted _ kinds_sa
    simp only [domainKinds, List.map] at rAll uK
    have rT2 : Erlang.erlang.«==/2» T allTerm = .ok (boolAtom (Term.compare (Term.fuel T allTerm) T allTerm == .eq)) :=
      eqq_val T allTerm
    simp [rX, rNK, rPQ, rQ', rTU', rKP, rDP, rAp, Lynx.Except.andAlso, Erlang.erlang.«element/2», rP2, uK, rAll,
      Erlang.erlang.«==/2»]
    have eQ := eqq_val (Term.list Q') .nil
    have lenD : Erlang.erlang.«length/1» (Term.list (Ds.map Term.atom)) = .ok (.integer (Ds.length : Int)) := by
      simpa using length_list (Ds.map Term.atom)
    have hL' : ((Ds.length : Int) = 12) := by omega
    by_cases e : Term.compare (Term.fuel T allTerm) T allTerm = .eq <;>
      simp only [T2, e, ↓reduceIte] at rbo <;>
      simp [e, boolAtom, rbo, Erlang.erlang.«/=/2», rbp, Erlang.erlang.«=:=/2», neL]
    all_goals by_cases q : Term.list Q' = .nil <;> simp [lenD, hL', ra, rR]



omit ob mz obT mono fT fN ops inB in
/-- The result type of a put whose maps a family of map types gives through a map field fixed at every call depth:
`none()` or the single map field, the same for every member of the family. -/
theorem finYPK {j : Nat} {S : MW V → Prop} (oc : Option Term)
    (h₀ : ∃ R, MapsDL (F j) Ty den R S ∧ mapLookup R (.atom "map") = oc) :
    ∃ Y : Term, ((Y = .map [] ∧ ∀ w, ¬S w) ∨ ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧
        ∀ w, denMF Ty den r w = Bool.true ↔ S w) ∧
      ∀ R, MapsDL (F j) Ty den R S → mapLookup R (.atom "map") = oc →
        ((R = [] ∧ Y = .map []) ∨ ∃ c, R ≠ [] ∧ mapLookup R (.atom "map") = some c ∧
          ((c = .atom "bdd_bot" ∧ Y = .map []) ∨ (c ≠ .atom "bdd_bot" ∧ Y = .map [(.atom "map", c)]))) := by
  have fty : ∀ {j : Nat} {c : Term}, MField (F j) c → MField Ty c := fun h =>
    OField.mono (fun _ h => MLit.mono (fun _ h => sub h) h) h
  obtain ⟨R₀, m₀, l₀⟩ := h₀
  rcases mapsD_casesL m₀ with ⟨rfl, emp⟩ | ⟨c, ne, lc, fc, sc⟩
  · refine ⟨.map [], Or.inl ⟨rfl, emp⟩, fun R mR lR => Or.inl ⟨mapsDL_nonePK mR (by rw [lR, ← l₀]; rfl), rfl⟩⟩
  · have tail : ∀ Y : Term, (c = .atom "bdd_bot" → Y = .map []) → (c ≠ .atom "bdd_bot" → Y = .map [(.atom "map", c)]) →
        ∀ R, MapsDL (F j) Ty den R S → mapLookup R (.atom "map") = oc →
        ((R = [] ∧ Y = .map []) ∨ ∃ c, R ≠ [] ∧ mapLookup R (.atom "map") = some c ∧
          ((c = .atom "bdd_bot" ∧ Y = .map []) ∨ (c ≠ .atom "bdd_bot" ∧ Y = .map [(.atom "map", c)]))) := by
      intro Y h1 h2 R mR lR
      rcases mapsD_casesL mR with ⟨rfl, -⟩ | ⟨c', ne', lc', -, -⟩
      · rw [← l₀, lc] at lR; simp [mapLookup] at lR
      · have e : c' = c := by rw [lR, ← l₀, lc] at lc'; exact (Option.some.inj lc').symm
        subst e
        refine Or.inr ⟨c', ne', lc', ?_⟩
        by_cases bot : c' = .atom "bdd_bot"
        · exact Or.inl ⟨bot, h1 bot⟩
        · exact Or.inr ⟨bot, h2 bot⟩
    by_cases bot : c = .atom "bdd_bot"
    · subst bot
      refine ⟨.map [], Or.inl ⟨rfl, fun w h => ?_⟩, tail _ (fun _ => rfl) (fun h => absurd rfl h)⟩
      have := (sc w).mpr h; simp [denMF_bot] at this
    · exact ⟨.map [(.atom "map", c)], Or.inr ⟨c, rfl, fty fc, sc⟩, tail _ (fun h => absurd h bot) (fun _ => rfl)⟩

variable (subcB : ∀ {a b}, B a → B b → (∀ v, den a v → den b v) → ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true"))
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
include subcB cv

/-- `neg_static_dnfL`, the same at every call depth from a bound on. -/
theorem neg_static_dnfPK (bdd : Term) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hne : lines ≠ []) {v : Term} (hv : B v)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z) (vne : ∃ x, den v x) (N : List (Term × Term))
    (hNa : ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) (ks : List String)
    (hR : ∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) bdd =
      .ok (Term.list (ks.map Term.atom)))
    (hks : ∀ s ∈ ks, mapLookup N (.atom s) = none)
    (lnKS : ∀ L ∈ lines, ∀ s, LineNames L s → mapLookup N (.atom s) ≠ none ∨ s ∈ ks)
    (ds : List Term) (hds : ∀ d ∈ ds, ∃ s ∈ domainKinds, d = .atom s) (hat : .atom "atom" ∈ ds) (hM : negLvl lines ≤ M) :
    ∃ Y, (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (splitT [] (.map N) ds) (forceOp v) (.atom "false") (.atom "true") =
        .ok (.tuple #[.map [], Y, .nil, .atom "true"])) ∧
      ((Y = .map [] ∧ ∀ w, ¬NegSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) ds v w) ∨
        ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.true ↔
          NegSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) ds v w) := by
  have keysN := setStrs_keys hNa
  obtain ⟨R', rR', -, mR'⟩ := usort_atoms (ks.map Term.atom ++ (setStrs N).map Term.atom) (fun k mk => by
    rcases List.mem_append.mp mk with mk | mk <;> obtain ⟨s, -, rfl⟩ := List.mem_map.mp mk <;> exact ⟨s, rfl⟩)
  obtain ⟨AK, rfl⟩ : ∃ AK : List String, R' = AK.map Term.atom := by
    have aR : ∀ r ∈ R', ∃ s, r = .atom s := fun r mr => by
      rcases List.mem_append.mp ((mR' r).mp mr) with mk | mk <;> obtain ⟨s, -, rfl⟩ := List.mem_map.mp mk <;>
        exact ⟨s, rfl⟩
    clear rR' mR'
    induction R' with
    | nil => exact ⟨[], rfl⟩
    | cons r rs ih =>
      obtain ⟨s, rfl⟩ := aR r List.mem_cons_self
      obtain ⟨B, rfl⟩ := ih fun x mx => aR x (List.mem_cons_of_mem _ mx)
      exact ⟨s :: B, rfl⟩
  have hAK : ∀ s, s ∈ AK ↔ s ∈ ks ∨ s ∈ setStrs N := fun s => by
    have := mR' (.atom s); simp at this; exact this
  obtain ⟨Ks, rKs, mKs, ndKs, subKs, lenKs⟩ := kinds_usort ds hds
  have appNil : ∀ a : List Term, Erlang.erlang.«++/2» (Term.list a) .nil = .ok (Term.list a) := fun a => by
    simpa using append_list a []
  have dsNe : Erlang.erlang.«/=/2» (Term.list ds) .nil = .ok (.atom "true") := by
    cases ds with
    | nil => simp at hat
    | cons d ds => simp [Term.list, Erlang.erlang.«/=/2»]
  have dsCmp : Term.compare ((Term.list ds).fuel .nil) (Term.list ds) .nil ≠ .eq := by
    cases ds with
    | nil => simp at hat
    | cons d ds => rw [Lynx.Term.compare_step]; simp [Lynx.Term.Compare.compareStep]
  have lenK : Erlang.erlang.«length/1» (Term.list (Ks.map Term.atom)) = .ok (.integer (Ks.length : Int)) := by
    simpa using length_list (Ks.map Term.atom)
  have aK : "atom" ∈ Ks := (mKs _).mpr hat
  have none0 : ∀ n acc, Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) acc
      (Term.list lines) (Term.list []) (forceOp v) (.atom "true") (.atom "true") (.atom "false") (.atom "true") =
      .ok acc := fun n acc => by
    simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
      Erlang.erlang.«not/1», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»,
      Lynx.Except.orElse]
  have hks' : ∀ s ∈ ks, s ∉ setStrs N := fun s m h => setStrs_mem.mp h (hks s m)
  have lnKS' : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ setStrs N ∨ s ∈ ks := fun L mL s h =>
    (lnKS L mL s h).imp setStrs_mem.mpr id
  by_cases full : FullDs ds
  · have hL : Ks.length = 12 := lenKs.mpr full
    have hL' : ((Ks.length : Int) = 12) := by omega
    obtain ⟨NK, oR, hRb, akNK, lnNK, orNK⟩ := box_runAllPK ob mz obT mono sub fT fN ops inB lines bdd hl hne hv vne ks AK Ks
      subKs aK hL (by unfold negLvl at hM; omega)
    have bridge : ∀ w, (BoxSynD den lines ks NK Ks v w ∧ w ≠ wNone) ↔
        NegSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) ds v w := fun w => by
      rw [boxSynD_iffO ob lines hl hne v (setStrs N) ks AK NK Ks aK hks' hAK akNK lnNK orNK lnKS' w]
      have eq : (fun d => d ∈ Ks) = (fun d => Term.atom d ∈ ds) := funext fun d => propext (mKs d)
      simp only [NegSem, full, true_and, not_true_eq_false, false_and, or_false, eq]
    obtain ⟨Y, hY, tail⟩ := finYPK (F := F) sub oR (let ⟨R, _, mR, lR⟩ := hRb (K + 4) (Nat.le_refl _); ⟨R, mR, lR⟩)
    refine ⟨Y, fun n hn => ?_, ?_⟩
    · obtain ⟨R, rR, mR, lR⟩ := hRb (n + 2) (by omega)
      have runs := named_keys_skip (n + 5) lines (ks.map Term.atom) (v := v)
      unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
      simp [splitT, hR n hn, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«--/2»,
        Erlang.erlang.«not/1», Term.properList?, Erlang.sets.«to_list/1»,
        Erlang.maps.«keys/1», keysN, appNil, append_list, rR', rKs]
      simp [dsCmp, lenK]
      simp [hL', rR, Erlang.erlang.«element/2»]
      rcases tail R mR lR with ⟨rfl, rfl⟩ | ⟨c, ne, lc, ⟨rfl, rfl⟩ | ⟨bot, rfl⟩⟩
      · simp [none0, runs, Elixir.Module.Types.Descr.«map_union_all/1», Term.list]
      · simp [ne, getMapKeys_single, lc, none0, runs, Elixir.Module.Types.Descr.«map_union_all/1», Term.list]
      · simp [ne, getMapKeys_single, lc, none0, runs, Elixir.Module.Types.Descr.«map_union_all/1», Term.list, bot]
    · rcases hY with ⟨rfl, emp⟩ | ⟨r, rfl, fr, sr⟩
      · exact Or.inl ⟨rfl, fun w h => emp w ((bridge w).mpr h)⟩
      · exact Or.inr ⟨r, rfl, fr, fun w => (sr w).trans (bridge w)⟩
  · have hL : Ks.length ≠ 12 := fun h => full (lenKs.mp h)
    have hL' : ¬((Ks.length : Int) = 12) := by omega
    let Ws := Ks.filter (· ≠ "atom")
    have mWs : ∀ s, s ∈ Ws ↔ s ∈ Ks ∧ s ≠ "atom" := fun s => by simp [Ws]
    obtain ⟨NK, res, rres, akNK, lnNK, orNK, hres⟩ := box_runDPK ob mz obT mono sub fT fN ops inB lines bdd hl hne hv sv vne ks AK
      ["atom"] (by simp [domainKinds]) (by simp) (by simp) (by unfold negLvl at hM; omega)
    obtain ⟨R₁, rfl, m₁⟩ := mapsD_boxL hres
    -- The box at atoms is the box updating no other kind.
    have semBox : ∀ w, (BoxSynD den lines ks NK ["atom"] v w ∧ ¬UnsetSemD den ks AK ["atom"] v w) ↔
        BoxP den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) (fun _ => False) v w := fun w => by
      rw [boxSynD_iffO ob lines hl hne v (setStrs N) ks AK NK ["atom"] (by simp) hks' hAK akNK lnNK orNK lnKS' w,
        unsetSemD_iff den v (setStrs N) ks AK ["atom"] (by simp) hks' hAK w]
      have nk : ∀ k : Fin 11, (domKind k ∈ ["atom"]) ↔ False := fun k => by simp [domKind_ne_atom k]
      simp only [BoxP, BoxD, UnsetD, nk]
    have kindsWs : ∀ k : Fin 11, domKind k ∈ Ws ↔ domKind k ∈ dsStrs ds := fun k => by
      rw [mWs, mKs, dsStrs_mem]; simp [domKind_ne_atom k]
    by_cases wn : Ws = []
    · have noK : ¬∃ k, .atom (domKind k) ∈ ds := fun ⟨k, hk⟩ => by
        have := (kindsWs k).mpr (dsStrs_mem.mpr hk); rw [wn] at this; simp at this
      have wn' : List.filter (fun x => !decide (x = "atom")) Ks = [] := by
        have := wn; simp only [Ws] at this; simpa using this
      have bridge : ∀ w, (BoxSynD den lines ks NK ["atom"] v w ∧ ¬UnsetSemD den ks AK ["atom"] v w) ↔
          NegSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) ds v w := fun w => by
        rw [semBox w]; simp [NegSem, full, noK]
      obtain ⟨Y, hY, tail⟩ := finYPK (F := F) sub (mapLookup R₁ (.atom "map")) ⟨R₁, m₁, rfl⟩
      refine ⟨Y, fun n hn => ?_, ?_⟩
      · have rres := rres (n + 2) (by omega)
        simp only [List.map, Term.list] at rres
        have part := partition_atom (n + 5) Ks
        rw [filter_eq_single ndKs aK] at part
        have runs := named_keys_skip (n + 5) lines (ks.map Term.atom) (v := v)
        unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
        simp [splitT, hR n hn, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«--/2»,
          Erlang.erlang.«not/1», Term.properList?, Erlang.sets.«to_list/1»,
          Erlang.maps.«keys/1», keysN, appNil, append_list, rR', rKs]
        simp [dsCmp, lenK]
        simp [hL', part, rres, wn', Erlang.erlang.«element/2»]
        rcases tail R₁ m₁ rfl with ⟨rfl, rfl⟩ | ⟨c, ne, lc, ⟨rfl, rfl⟩ | ⟨bot, rfl⟩⟩
        · simp [none0, runs, Elixir.Module.Types.Descr.«map_union_all/1», Term.list]
        · simp [ne, getMapKeys_single, lc, none0, runs, Elixir.Module.Types.Descr.«map_union_all/1», Term.list]
        · simp [ne, getMapKeys_single, lc, none0, runs, Elixir.Module.Types.Descr.«map_union_all/1», Term.list, bot]
      · rcases hY with ⟨rfl, emp⟩ | ⟨r, rfl, fr, sr⟩
        · exact Or.inl ⟨rfl, fun w h => emp w ((bridge w).mpr h)⟩
        · exact Or.inr ⟨r, rfl, fr, fun w => (sr w).trans (bridge w)⟩
    · have hD' : ∀ d ∈ Ws, d ∈ domainKinds := fun d md => subKs d ((mWs d).mp md).1
      have hA' : "atom" ∉ Ws := fun m => ((mWs _).mp m).2 rfl
      obtain ⟨oW, hW⟩ := widen_runPK obT mono sub fT fN ops inB ob subcB hv vne Ws hA' hD' wn lines
        (fun L mL => (hl L mL).1) (by unfold negLvl at hM; omega)
      have j₁ : ∀ x, mapLookup R₁ (.atom "map") = some x →
          MField (F (boxLvl lines + mapClimb 1 1 + wlev lines)) x := fun x e =>
        (m₁.mono fun h => lvl_le mono (by omega) h).2.1 x e
      have j₂ : ∀ y, oW = some y → MField (F (boxLvl lines + mapClimb 1 1 + wlev lines)) y := fun y e => by
        obtain ⟨R, -, mR, lR⟩ := hW K (Nat.le_refl _)
        exact (mR.mono fun h => lvl_le mono (by omega) h).2.1 y (lR.trans e)
      obtain ⟨oU, hU⟩ := mapsD_unionPK obT mono sub fT fN ops (j := boxLvl lines + mapClimb 1 1 + wlev lines)
        (by unfold negLvl at hM; omega) _ oW j₁ j₂
      have wsCmp : Term.compare ((Term.list (Ws.map Term.atom)).fuel .nil) (Term.list (Ws.map Term.atom)) .nil ≠ .eq := by
        cases h : Ws with
        | nil => exact absurd h wn
        | cons d ds => rw [Lynx.Term.compare_step]; simp [Term.list, Lynx.Term.Compare.compareStep]
      have someK : ∃ k, .atom (domKind k) ∈ ds := by
        obtain ⟨d, md⟩ := List.exists_mem_of_ne_nil _ wn
        obtain ⟨k, rfl⟩ := domKind_of (hD' d md) ((mWs d).mp md).2
        exact ⟨k, dsStrs_mem.mp ((kindsWs k).mp md)⟩
      have bridge : ∀ w, ((BoxSynD den lines ks NK ["atom"] v w ∧ ¬UnsetSemD den ks AK ["atom"] v w) ∨
          ((∃ L ∈ lines, WLine den L Ws v w) ∧ w ≠ wNone)) ↔
          NegSem den (fun u => ∃ L ∈ lines, InMLine den L u) (setStrs N) ds v w := fun w => by
        rw [semBox w, wlines_domcW obT (fun h => sub (inB h)) (fun L mL => (hl L mL).1) hA' hD' w]
        simp only [NegSem, full, false_and, false_or, not_false_eq_true, true_and, someK]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (domC_mono_k (fun u h => h) (fun k m => (kindsWs k).mp m) (fun x h => h) h)
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (domC_mono_k (fun u h => h) (fun k m => (kindsWs k).mpr m) (fun x h => h) h)
      have atN : ∀ n, K + 4 ≤ n → ∃ R₂ U, Elixir.Module.Types.Descr.«map_update_widen/3» (D (n + 6))
          (Term.list lines) (Term.list (Ws.map Term.atom)) (forceOp v) = .ok (.map R₂) ∧
          Elixir.Module.Types.Descr.«opt_union/2» (D (n + 6)) (.map R₁) (.map R₂) = .ok (.map U) ∧
          MapsDL (F (boxLvl lines + mapClimb 1 1 + wlev lines + 1)) Ty den U
            (fun w => (BoxSynD den lines ks NK ["atom"] v w ∧ ¬UnsetSemD den ks AK ["atom"] v w) ∨
              ((∃ L ∈ lines, WLine den L Ws v w) ∧ w ≠ wNone)) ∧ mapLookup U (.atom "map") = oU := by
        intro n hn
        obtain ⟨R₂, rW, m₂, l₂⟩ := hW (n + 1) (by omega)
        obtain ⟨U, rU, MM, lU⟩ := hU (n + 5) (by omega) (m₁.mono fun h => lvl_le mono (by omega) h)
          (m₂.mono fun h => lvl_le mono (by omega) h) rfl l₂
        exact ⟨R₂, U, rW, rU, MM, lU⟩
      obtain ⟨Y, hY, tail⟩ := finYPK (F := F) sub oU
        (let ⟨_, U, _, _, MM, lU⟩ := atN (K + 4) (Nat.le_refl _); ⟨U, MM, lU⟩)
      refine ⟨Y, fun n hn => ?_, ?_⟩
      · obtain ⟨R₂, U, rW, rU, MM, lU⟩ := atN n hn
        have rres := rres (n + 2) (by omega)
        simp only [List.map, Term.list] at rres
        have part := partition_atom (n + 5) Ks
        rw [filter_eq_single ndKs aK] at part
        have runs := named_keys_skip (n + 5) lines (ks.map Term.atom) (v := v)
        have wsCmp := wsCmp
        unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
        simp [splitT, hR n hn, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«--/2»,
          Erlang.erlang.«not/1», Term.properList?, Erlang.sets.«to_list/1»,
          Erlang.maps.«keys/1», keysN, appNil, append_list, rR', rKs]
        simp [dsCmp, lenK]
        simp [hL', part, rres, Erlang.erlang.«element/2»]
        simp [Ws] at wsCmp rW
        simp [wsCmp, rW, rU]
        rcases tail U MM lU with ⟨rfl, rfl⟩ | ⟨c, ne, lc, ⟨rfl, rfl⟩ | ⟨bot, rfl⟩⟩
        · simp [none0, runs, Elixir.Module.Types.Descr.«map_union_all/1», Term.list]
        · simp [ne, getMapKeys_single, lc, none0, runs, Elixir.Module.Types.Descr.«map_union_all/1», Term.list]
        · simp [ne, getMapKeys_single, lc, none0, runs, Elixir.Module.Types.Descr.«map_union_all/1», Term.list, bot]
      · rcases hY with ⟨rfl, emp⟩ | ⟨r, rfl, fr, sr⟩
        · exact Or.inl ⟨rfl, fun w h => emp w ((bridge w).mpr h)⟩
        · exact Or.inr ⟨r, rfl, fr, fun w => (sr w).trans (bridge w)⟩


/-- `neg_static_dnf_emptyL`, the same at every call depth from a bound on. -/
theorem neg_static_dnf_emptyPK (bdd : Term) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) {v : Term} (hv : B v) (nv : ¬∃ x, den v x)
    (N : List (Term × Term)) (hNa : ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) (ks : List String)
    (hR : ∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) bdd =
      .ok (Term.list (ks.map Term.atom)))
    (ds : List Term) (hds : ∀ d ∈ ds, ∃ s ∈ domainKinds, d = .atom s) (hat : .atom "atom" ∈ ds) (hM : negLvl lines ≤ M) :
    ∃ Y, (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (splitT [] (.map N) ds) (forceOp v) (.atom "false") (.atom "true") =
        .ok (.tuple #[.map [], Y, .nil, .atom "true"])) ∧
      (Y = .map [] ∨ ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.false) := by
  have keysN := setStrs_keys hNa
  obtain ⟨R', rR', -, mR'⟩ := usort_atoms (ks.map Term.atom ++ (setStrs N).map Term.atom) (fun k mk => by
    rcases List.mem_append.mp mk with mk | mk <;> obtain ⟨s, -, rfl⟩ := List.mem_map.mp mk <;> exact ⟨s, rfl⟩)
  obtain ⟨AK, rfl⟩ : ∃ AK : List String, R' = AK.map Term.atom := by
    have aR : ∀ r ∈ R', ∃ s, r = .atom s := fun r mr => by
      rcases List.mem_append.mp ((mR' r).mp mr) with mk | mk <;> obtain ⟨s, -, rfl⟩ := List.mem_map.mp mk <;>
        exact ⟨s, rfl⟩
    clear rR' mR'
    induction R' with
    | nil => exact ⟨[], rfl⟩
    | cons r rs ih =>
      obtain ⟨s, rfl⟩ := aR r List.mem_cons_self
      obtain ⟨B, rfl⟩ := ih fun x mx => aR x (List.mem_cons_of_mem _ mx)
      exact ⟨s :: B, rfl⟩
  obtain ⟨Ks, rKs, mKs, ndKs, subKs, lenKs⟩ := kinds_usort ds hds
  have appNil : ∀ a : List Term, Erlang.erlang.«++/2» (Term.list a) .nil = .ok (Term.list a) := fun a => by
    simpa using append_list a []
  have dsCmp : Term.compare ((Term.list ds).fuel .nil) (Term.list ds) .nil ≠ .eq := by
    cases ds with
    | nil => simp at hat
    | cons d ds => rw [Lynx.Term.compare_step]; simp [Lynx.Term.Compare.compareStep]
  have lenK : Erlang.erlang.«length/1» (Term.list (Ks.map Term.atom)) = .ok (.integer (Ks.length : Int)) := by
    simpa using length_list (Ks.map Term.atom)
  have none0 : ∀ n acc, Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) acc
      (Term.list lines) (Term.list []) (forceOp v) (.atom "true") (.atom "true") (.atom "false") (.atom "true") =
      .ok acc := fun n acc => by
    simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
      Erlang.erlang.«not/1», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»,
      Lynx.Except.orElse]
  have box := fun n (hn : K + 4 ≤ n) Ds hD => box_run_emptyL ob mz obT mono sub fT fN ops inB (n := n + 2) (by omega)
    lines bdd hl hv nv ks AK Ds hD (by unfold negLvl at hM; omega)
  by_cases full : FullDs ds
  · have hL' : ((Ks.length : Int) = 12) := by have := lenKs.mpr full; omega
    refine ⟨.map [], fun n hn => ?_, Or.inl rfl⟩
    have runs := named_keys_skip (n + 5) lines (ks.map Term.atom) (v := v)
    unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
    simp [splitT, hR n hn, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«--/2»,
      Erlang.erlang.«not/1», Term.properList?, Erlang.sets.«to_list/1»,
      Erlang.maps.«keys/1», keysN, appNil, append_list, rR', rKs]
    simp [dsCmp, lenK]
    simp [hL', box n hn Ks subKs, Erlang.erlang.«element/2»]
    simp [none0, runs, Elixir.Module.Types.Descr.«map_union_all/1», Term.list]
  · have hL' : ¬((Ks.length : Int) = 12) := by
      intro h; exact full (lenKs.mp (by omega))
    let Ws := Ks.filter (· ≠ "atom")
    by_cases wn : Ws = []
    · have wn' : List.filter (fun x => !decide (x = "atom")) Ks = [] := by
        have := wn; simp only [Ws] at this; simpa using this
      refine ⟨.map [], fun n hn => ?_, Or.inl rfl⟩
      have runs := named_keys_skip (n + 5) lines (ks.map Term.atom) (v := v)
      have part := partition_atom (n + 5) Ks
      rw [filter_eq_single ndKs ((mKs _).mpr hat)] at part
      have rb := box n hn ["atom"] (by simp [domainKinds])
      simp only [List.map, Term.list] at rb
      unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
      simp [splitT, hR n hn, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«--/2»,
        Erlang.erlang.«not/1», Term.properList?, Erlang.sets.«to_list/1»,
        Erlang.maps.«keys/1», keysN, appNil, append_list, rR', rKs]
      simp [dsCmp, lenK]
      simp [hL', part, rb, wn', Erlang.erlang.«element/2»]
      simp [none0, runs, Elixir.Module.Types.Descr.«map_union_all/1», Term.list]
    · obtain ⟨oW, hW⟩ := widen_run_emptyPK obT mono sub fT fN ops inB ob subcB hv nv Ws lines
        (fun L mL => (hl L mL).1) (by unfold negLvl at hM; omega)
      obtain ⟨oU, hU⟩ := mapsD_unionPK obT mono sub fT fN ops (j := wlev lines) (by unfold negLvl at hM; omega) none oW
        (fun x e => by cases e) (fun y e => by
          obtain ⟨R, -, mR, lR⟩ := hW K (Nat.le_refl _)
          exact mR.2.1 y (lR.trans e))
      have atN : ∀ n, K + 4 ≤ n → ∃ R₂ U, Elixir.Module.Types.Descr.«map_update_widen/3» (D (n + 6))
          (Term.list lines) (Term.list (Ws.map Term.atom)) (forceOp v) = .ok (.map R₂) ∧
          Elixir.Module.Types.Descr.«opt_union/2» (D (n + 6)) (.map []) (.map R₂) = .ok (.map U) ∧
          MapsDL (F (wlev lines + 1)) Ty den U (fun w => False ∨ False) ∧ mapLookup U (.atom "map") = oU := by
        intro n hn
        obtain ⟨R₂, rW, m₂, l₂⟩ := hW (n + 1) (by omega)
        obtain ⟨U, rU, MM, lU⟩ := hU (n + 5) (by omega) (mapsDL_nil (S := fun _ => False) fun _ h => h) m₂
          (by simp [mapLookup]) l₂
        exact ⟨R₂, U, rW, rU, MM, lU⟩
      obtain ⟨Y, hY, tail⟩ := finYPK (F := F) sub oU
        (let ⟨_, U, _, _, MM, lU⟩ := atN (K + 4) (Nat.le_refl _); ⟨U, MM, lU⟩)
      have wsCmp : Term.compare ((Term.list (Ws.map Term.atom)).fuel .nil) (Term.list (Ws.map Term.atom)) .nil ≠ .eq := by
        cases h : Ws with
        | nil => exact absurd h wn
        | cons d ds => rw [Lynx.Term.compare_step]; simp [Term.list, Lynx.Term.Compare.compareStep]
      refine ⟨Y, fun n hn => ?_, ?_⟩
      · obtain ⟨R₂, U, rW, rU, MM, lU⟩ := atN n hn
        have runs := named_keys_skip (n + 5) lines (ks.map Term.atom) (v := v)
        have part := partition_atom (n + 5) Ks
        rw [filter_eq_single ndKs ((mKs _).mpr hat)] at part
        have rb := box n hn ["atom"] (by simp [domainKinds])
        simp only [List.map, Term.list] at rb
        have wsCmp := wsCmp
        unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
        simp [splitT, hR n hn, Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Term.isMember, Erlang.erlang.«--/2»,
          Erlang.erlang.«not/1», Term.properList?, Erlang.sets.«to_list/1»,
          Erlang.maps.«keys/1», keysN, appNil, append_list, rR', rKs]
        simp [dsCmp, lenK]
        simp [hL', part, rb, Erlang.erlang.«element/2»]
        simp [Ws] at wsCmp rW
        simp [wsCmp, rW, rU]
        rcases tail U MM lU with ⟨rfl, rfl⟩ | ⟨c, ne, lc, ⟨rfl, rfl⟩ | ⟨bot, rfl⟩⟩
        · simp [none0, runs, Elixir.Module.Types.Descr.«map_union_all/1», Term.list]
        · simp [ne, getMapKeys_single, lc, none0, runs, Elixir.Module.Types.Descr.«map_union_all/1», Term.list]
        · simp [ne, getMapKeys_single, lc, none0, runs, Elixir.Module.Types.Descr.«map_union_all/1», Term.list, bot]
      · rcases hY with ⟨rfl, -⟩ | ⟨r, rfl, fr, sr⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨r, rfl, fr, fun w => Bool.eq_false_iff.mpr fun h => by simpa using (sr w).mp h⟩

/-- `fin_static_dnfL`, the same at every call depth from a bound on. -/
theorem fin_static_dnfPK {v : Term} (hv : B v)
    (vne : ∃ x, den v x) (A : List String) (bdd : Term)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w)
    (ds : List Term) (hds : ∀ d ∈ ds, ∃ s ∈ domainKinds, d = .atom s) (hna : .atom "atom" ∉ ds)
    (hM : finLvl lines A ≤ M) :
    ∃ Y f, (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (splitT (A.map Term.atom) (.atom "nil") ds) (forceOp v) (.atom "false") (.atom "true") =
        .ok (.tuple #[.map [], Y, .nil, f])) ∧
      (f = .atom "true" ∨ ∀ w, ¬FinSem den (fun u => ∃ L ∈ lines, InMLine den L u) A ds v w) ∧
      ((Y = .map [] ∧ ∀ w, ¬FinSem den (fun u => ∃ L ∈ lines, InMLine den L u) A ds v w) ∨
        ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.true ↔
          FinSem den (fun u => ∃ L ∈ lines, InMLine den L u) A ds v w) := by
  have fty : ∀ {j : Nat} {c : Term}, MField (F j) c → MField Ty c := fun h =>
    OField.mono (fun _ h => MLit.mono (fun _ h => sub h) h) h
  have nk₂ : ∀ n acc, Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) acc (Term.list lines) .nil
      (forceOp v) (.atom "false") (.atom "true") (.atom "false") (.atom "true") = .ok acc := fun n acc => by
    simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
      Erlang.erlang.«not/1», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  have appNil0 : Erlang.erlang.«++/2» Term.nil Term.nil = .ok .nil := by simp [Erlang.erlang.«++/2»]
  have e0 : ∀ L : List Term, List.foldl (fun acc y => List.eraseP (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc)
      ([] : List Term) L = [] := fun L => by induction L <;> simp_all
  have nil' : Term.list ([] : List Term) = .nil := rfl
  have M : ∀ (bs : List Term), bs.length ≤ A.length + 1 → (∀ b ∈ bs, MField (F (fcost lines + wlev lines)) b) →
      ∃ r, (∀ n, Elixir.Module.Types.Descr.«map_union_all/1» (D (n + K + 6))
      (Term.list bs) = .ok r) ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.true ↔ ∃ b ∈ bs, denMF Ty den b w = Bool.true :=
    fun bs lb fb => by
      obtain ⟨r, rr, fr, -, sr⟩ := munion_allLU obT mono sub (fun S i hi => (ops S i hi).toU) (ok := fun _ => True)
        (mergeOk_true obT) (A.length + 1) (fcost lines + wlev lines) bs lb (by unfold finLvl at hM; omega)
        (fun b mb => ⟨fb b mb, OField.mono (fun _ _ => trivial) (fb b mb)⟩)
      exact ⟨r, fun n => rr (n + K + 6) (by omega), fty fr, sr⟩
  -- The puts at the atoms.
  have unionSem : ∀ w, (∃ a ∈ A, PutAt den v a w ∧ ∃ L ∈ lines, ∃ o, InMLine den L (setK a o w)) ↔
      UnionS den (fun u => ∃ L ∈ lines, InMLine den L u) (fun a => .atom a ∈ A.map Term.atom) v w := fun w => by
    simp only [UnionS, List.mem_map, Term.atom.injEq, exists_eq_right]
    constructor
    · rintro ⟨a, ma, p, L, mL, o, h⟩; exact ⟨a, ma, p, o, L, mL, h⟩
    · rintro ⟨a, ma, p, o, L, mL, h⟩; exact ⟨a, ma, p, L, mL, o, h⟩
  have appDs : Erlang.erlang.«++/2» (Term.list ds) .nil = .ok (Term.list ds) := by simpa using append_list ds []
  have UN := union_namedPK ob mz obT mono inB (fun h => sub (inB h)) sub (fun S i hi => (ops S i hi).toU) cv
    hv lines hl (by unfold finLvl at hM; omega) A
  by_cases dn : ds = []
  · subst dn
    obtain ⟨bs, rbs, fbs, lbs, sbs⟩ := UN [] Bool.false
    simp only [List.append_nil] at rbs
    obtain ⟨r, rr, fr, sr⟩ := M bs (by omega) (fun b mb => mfield_lvl mono (Nat.le_add_right _ _) (fbs b mb))
    have sem : ∀ w, denMF Ty den r w = Bool.true ↔ FinSem den (fun u => ∃ L ∈ lines, InMLine den L u) A [] v w :=
      fun w => by rw [sr, sbs, unionSem]; simp [FinSem]
    have fF : boolAtom (!A.isEmpty) = .atom "true" ∨
        ∀ w, ¬FinSem den (fun u => ∃ L ∈ lines, InMLine den L u) A [] v w := by
      cases A with
      | nil =>
        right; intro w h
        rcases h with ⟨a, ha, -⟩ | ⟨⟨k, hk⟩, -⟩
        · simp at ha
        · simp at hk
      | cons a A => left; rfl
    have run : ∀ n, K + 4 ≤ n → ∀ Y, (r = .atom "bdd_bot" → Y = .map []) → (r ≠ .atom "bdd_bot" → Y = .map [(.atom "map", r)]) →
        Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (splitT (A.map Term.atom) (.atom "nil") []) (forceOp v) (.atom "false") (.atom "true") =
        .ok (.tuple #[.map [], Y, .nil, boolAtom (!A.isEmpty)]) := by
      intro n hn Y hY₁ hY₂
      have rbs' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[.map [], .nil, .nil,
          .atom "false"]) (Term.list lines) (Term.list (A.map Term.atom)) (forceOp v) (.atom "true") (.atom "true")
          (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Term.list bs, .nil, boolAtom (!A.isEmpty)]) := by
        simpa [Term.list, boolAtom] using rbs (n + 2) (by omega)
      have rr : Elixir.Module.Types.Descr.«map_union_all/1» (D (n + 6)) (Term.list bs) = .ok r := by
        have := rr (n - K); rwa [show n - K + K + 6 = n + 6 by omega] at this
      unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
      simp [splitT, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», Erlang.erlang.«==/2», Erlang.erlang.«/=/2»,
        Lynx.Term.isMember, Erlang.erlang.«--/2», Erlang.erlang.«not/1», Term.properList?]
      simp only [e0, nil', appNil0, Lynx.Except.ok_bind]
      simp [appDs, Term.list, rbs', nk₂, rr]
      by_cases bot : r = .atom "bdd_bot"
      · obtain rfl := hY₁ bot; subst bot; rfl
      · obtain rfl := hY₂ bot
        split
        · exact absurd rfl bot
        · rfl
    by_cases bot : r = .atom "bdd_bot"
    · refine ⟨.map [], _, fun n hn => run n hn _ (fun _ => rfl) (fun h => absurd bot h), fF, Or.inl ⟨rfl, fun w h => ?_⟩⟩
      have := (sem w).mpr h; rw [bot] at this; simp [denMF_bot] at this
    · exact ⟨.map [(.atom "map", r)], _, fun n hn => run n hn _ (fun h => absurd h bot) (fun _ => rfl), fF, Or.inr ⟨r, rfl, fr, sem⟩⟩
  · obtain ⟨Ks, rKs, mKs, ndKs, subKs, -⟩ := kinds_usort ds hds
    have hA : "atom" ∉ Ks := fun m => hna ((mKs _).mp m)
    have neK : Ks ≠ [] := by
      obtain ⟨d, md⟩ := List.exists_mem_of_ne_nil _ dn
      obtain ⟨s, -, rfl⟩ := hds d md
      exact List.ne_nil_of_mem ((mKs s).mpr md)
    have someK : ∃ k, Term.atom (domKind k) ∈ ds := by
      obtain ⟨d, md⟩ := List.exists_mem_of_ne_nil _ dn
      obtain ⟨s, ms, rfl⟩ := hds d md
      obtain ⟨k, rfl⟩ := domKind_of ms fun e => hna (e ▸ md)
      exact ⟨k, md⟩
    have kindsK : ∀ k : Fin 11, domKind k ∈ Ks ↔ domKind k ∈ dsStrs ds := fun k => by rw [mKs, dsStrs_mem]
    obtain ⟨oW, hW⟩ := widen_runPK obT mono sub fT fN ops inB ob subcB hv vne Ks hA subKs neK lines
      (fun L mL => (hl L mL).1) (by unfold finLvl at hM; omega)
    have dsCmp : Term.compare ((Term.list ds).fuel .nil) (Term.list ds) .nil ≠ .eq := by
      cases ds with
      | nil => exact absurd rfl dn
      | cons d ds => rw [Lynx.Term.compare_step]; simp [Lynx.Term.Compare.compareStep]
    have domSem : ∀ w, ((∃ L ∈ lines, WLine den L Ks v w) ∧ w ≠ wNone) ↔
        DomC den (fun u => ∃ L ∈ lines, InMLine den L u) (dsStrs ds) v w := fun w => by
      rw [wlines_domcW obT (fun h => sub (inB h)) (fun L mL => (hl L mL).1) hA subKs w]
      exact ⟨domC_mono_k (fun u h => h) (fun k m => (kindsK k).mp m) (fun x h => h),
        domC_mono_k (fun u h => h) (fun k m => (kindsK k).mpr m) (fun x h => h)⟩
    rcases hoW : oW with _ | c
    · obtain ⟨bs, rbs, fbs, lbs, sbs⟩ := UN [] Bool.true
      simp only [List.append_nil] at rbs
      obtain ⟨r, rr, fr, sr⟩ := M bs (by omega) (fun b mb => mfield_lvl mono (Nat.le_add_right _ _) (fbs b mb))
      have emp : ∀ w, ¬((∃ L ∈ lines, WLine den L Ks v w) ∧ w ≠ wNone) := fun w h => by
        obtain ⟨R, -, mR, lR⟩ := hW K (Nat.le_refl _)
        obtain rfl := mapsDL_nonePK mR (lR.trans hoW)
        obtain ⟨c, hc, -⟩ := (mR.2.2 w).mpr h
        simp [mapLookup] at hc
      have sem : ∀ w, denMF Ty den r w = Bool.true ↔ FinSem den (fun u => ∃ L ∈ lines, InMLine den L u) A ds v w :=
        fun w => by
          rw [sr, sbs, unionSem]
          simp only [FinSem, someK, true_and]
          exact ⟨Or.inl, fun h => h.elim id fun h' => absurd ((domSem w).mpr h') (emp w)⟩
      have run : ∀ n, K + 4 ≤ n → ∀ Y, (r = .atom "bdd_bot" → Y = .map []) → (r ≠ .atom "bdd_bot" → Y = .map [(.atom "map", r)]) →
          Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
          (splitT (A.map Term.atom) (.atom "nil") ds) (forceOp v) (.atom "false") (.atom "true") =
          .ok (.tuple #[.map [], Y, .nil, .atom "true"]) := by
        intro n hn Y hY₁ hY₂
        obtain ⟨R, rW, mR, lR⟩ := hW (n + 1) (by omega)
        obtain rfl := mapsDL_nonePK mR (lR.trans hoW)
        have rbs' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[.map [], .nil, .nil,
            .atom "true"]) (Term.list lines) (Term.list (A.map Term.atom)) (forceOp v) (.atom "true") (.atom "true")
            (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Term.list bs, .nil, .atom "true"]) := by
          simpa [Term.list, boolAtom] using rbs (n + 2) (by omega)
        have rr : Elixir.Module.Types.Descr.«map_union_all/1» (D (n + 6)) (Term.list bs) = .ok r := by
          have := rr (n - K); rwa [show n - K + K + 6 = n + 6 by omega] at this
        unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
        simp [splitT, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», Erlang.erlang.«==/2», Erlang.erlang.«/=/2»,
          Lynx.Term.isMember, Erlang.erlang.«--/2», Erlang.erlang.«not/1», Term.properList?]
        simp only [e0, nil', appNil0, Lynx.Except.ok_bind]
        simp [appDs, dsCmp, rKs, rW]
        simp [rbs', nk₂, rr]
        by_cases bot : r = .atom "bdd_bot"
        · obtain rfl := hY₁ bot; subst bot; rfl
        · obtain rfl := hY₂ bot
          split
          · exact absurd rfl bot
          · rfl
      by_cases bot : r = .atom "bdd_bot"
      · refine ⟨.map [], .atom "true", fun n hn => run n hn _ (fun _ => rfl) (fun h => absurd bot h), Or.inl rfl, Or.inl ⟨rfl, fun w h => ?_⟩⟩
        have := (sem w).mpr h; rw [bot] at this; simp [denMF_bot] at this
      · exact ⟨.map [(.atom "map", r)], .atom "true", fun n hn => run n hn _ (fun h => absurd h bot) (fun _ => rfl), Or.inl rfl,
          Or.inr ⟨r, rfl, fr, sem⟩⟩
    · -- The widened maps hold a map field.
      obtain ⟨fc, sc⟩ : MField (F (wlev lines)) c ∧ ∀ w, denMF Ty den c w = Bool.true ↔
          (∃ L ∈ lines, WLine den L Ks v w) ∧ w ≠ wNone := by
        obtain ⟨R, -, mR, lR⟩ := hW K (Nat.le_refl _)
        rcases mapsD_casesL mR with ⟨rfl, -⟩ | ⟨c', -, lc, fc, sc⟩
        · rw [hoW] at lR; simp [mapLookup] at lR
        · rw [lR, hoW] at lc; cases lc; exact ⟨fc, sc⟩
      obtain ⟨bs, rbs, fbs, lbs, sbs⟩ := UN [c] Bool.true
      obtain ⟨r, rr, fr, sr⟩ := M (bs ++ [c]) (by simp; omega) fun b mb => by
        rcases List.mem_append.mp mb with mb | mb
        · exact mfield_lvl mono (Nat.le_add_right _ _) (fbs b mb)
        · simp at mb; subst mb; exact mfield_lvl mono (Nat.le_add_left _ _) fc
      have sem : ∀ w, denMF Ty den r w = Bool.true ↔ FinSem den (fun u => ∃ L ∈ lines, InMLine den L u) A ds v w :=
        fun w => by
          rw [sr]
          simp only [FinSem, someK, true_and, List.mem_append, List.mem_singleton]
          rw [← unionSem, ← sbs, ← domSem, ← sc]
          constructor
          · rintro ⟨b, mb | rfl, hb⟩
            · exact Or.inl ⟨b, mb, hb⟩
            · exact Or.inr hb
          · rintro (⟨b, mb, hb⟩ | hb)
            · exact ⟨b, Or.inl mb, hb⟩
            · exact ⟨c, Or.inr rfl, hb⟩
      have run : ∀ n, K + 4 ≤ n → ∀ Y, (r = .atom "bdd_bot" → Y = .map []) → (r ≠ .atom "bdd_bot" → Y = .map [(.atom "map", r)]) →
          Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
          (splitT (A.map Term.atom) (.atom "nil") ds) (forceOp v) (.atom "false") (.atom "true") =
          .ok (.tuple #[.map [], Y, .nil, .atom "true"]) := by
        intro n hn Y hY₁ hY₂
        obtain ⟨R, rW, mR, lR⟩ := hW (n + 1) (by omega)
        obtain ⟨c', ne, lc, -, -⟩ : ∃ c', R ≠ [] ∧ mapLookup R (.atom "map") = some c' ∧ True ∧ True := by
          rcases mapsD_casesL mR with ⟨rfl, -⟩ | ⟨c', ne, lc, -, -⟩
          · rw [hoW] at lR; simp [mapLookup] at lR
          · exact ⟨c', ne, lc, trivial, trivial⟩
        have e : c' = c := by rw [lR, hoW] at lc; exact (Option.some.inj lc).symm
        subst e
        have rbs' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[.map [], Term.list [c'],
            .nil, .atom "true"]) (Term.list lines) (Term.list (A.map Term.atom)) (forceOp v) (.atom "true") (.atom "true")
            (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Term.list (bs ++ [c']), .nil, .atom "true"]) := by
          simpa [boolAtom] using rbs (n + 2) (by omega)
        have rr : Elixir.Module.Types.Descr.«map_union_all/1» (D (n + 6)) (Term.list (bs ++ [c'])) = .ok r := by
          have := rr (n - K); rwa [show n - K + K + 6 = n + 6 by omega] at this
        have ne' : Term.compare ((Term.map R).fuel (.map [])) (.map R) (.map []) ≠ .eq := by
          rw [ne_eq, Lynx.Term.compare_map_empty]; simpa using ne
        unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
        simp [splitT, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», Erlang.erlang.«==/2», Erlang.erlang.«/=/2»,
          Lynx.Term.isMember, Erlang.erlang.«--/2», Erlang.erlang.«not/1», Term.properList?]
        simp only [e0, nil', appNil0, Lynx.Except.ok_bind]
        simp [appDs, dsCmp, rKs, rW]
        simp [ne, getMapKeys_single, lc, rbs', nk₂, rr]
        by_cases bot : r = .atom "bdd_bot"
        · obtain rfl := hY₁ bot; subst bot; rfl
        · obtain rfl := hY₂ bot
          split
          · exact absurd rfl bot
          · rfl
      by_cases bot : r = .atom "bdd_bot"
      · refine ⟨.map [], .atom "true", fun n hn => run n hn _ (fun _ => rfl) (fun h => absurd bot h), Or.inl rfl, Or.inl ⟨rfl, fun w h => ?_⟩⟩
        have := (sem w).mpr h; rw [bot] at this; simp [denMF_bot] at this
      · exact ⟨.map [(.atom "map", r)], .atom "true", fun n hn => run n hn _ (fun h => absurd h bot) (fun _ => rfl), Or.inl rfl,
          Or.inr ⟨r, rfl, fr, sem⟩⟩

/-- `fin_static_dnf_emptyL`, the same at every call depth from a bound on. -/
theorem fin_static_dnf_emptyPK {v : Term} (hv : B v)
    (nv : ¬∃ x, den v x) (A : List String) (bdd : Term)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w)
    (ds : List Term) (hds : ∀ d ∈ ds, ∃ s ∈ domainKinds, d = .atom s) (hM : finLvl lines A ≤ M) :
    ∃ Y f, (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (splitT (A.map Term.atom) (.atom "nil") ds) (forceOp v) (.atom "false") (.atom "true") =
        .ok (.tuple #[.map [], Y, .nil, f])) ∧
      (Y = .map [] ∨ ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.false) := by
  have fty : ∀ {j : Nat} {c : Term}, MField (F j) c → MField Ty c := fun h =>
    OField.mono (fun _ h => MLit.mono (fun _ h => sub h) h) h
  have nk₂ : ∀ n acc, Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) acc (Term.list lines) .nil
      (forceOp v) (.atom "false") (.atom "true") (.atom "false") (.atom "true") = .ok acc := fun n acc => by
    simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
      Erlang.erlang.«not/1», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  have appNil0 : Erlang.erlang.«++/2» Term.nil Term.nil = .ok .nil := by simp [Erlang.erlang.«++/2»]
  have e0 : ∀ L : List Term, List.foldl (fun acc y => List.eraseP (fun x => decide (compareExact (x.fuel y) x y = .eq)) acc)
      ([] : List Term) L = [] := fun L => by induction L <;> simp_all
  have nil' : Term.list ([] : List Term) = .nil := rfl
  have M : ∀ (bs : List Term), bs.length ≤ A.length + 1 → (∀ b ∈ bs, MField (F (fcost lines + wlev lines)) b) →
      ∃ r, (∀ n, Elixir.Module.Types.Descr.«map_union_all/1» (D (n + K + 6))
      (Term.list bs) = .ok r) ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.true ↔ ∃ b ∈ bs, denMF Ty den b w = Bool.true :=
    fun bs lb fb => by
      obtain ⟨r, rr, fr, -, sr⟩ := munion_allLU obT mono sub (fun S i hi => (ops S i hi).toU) (ok := fun _ => True)
        (mergeOk_true obT) (A.length + 1) (fcost lines + wlev lines) bs lb (by unfold finLvl at hM; omega)
        (fun b mb => ⟨fb b mb, OField.mono (fun _ _ => trivial) (fb b mb)⟩)
      exact ⟨r, fun n => rr (n + K + 6) (by omega), fty fr, sr⟩
  have appDs : Erlang.erlang.«++/2» (Term.list ds) .nil = .ok (Term.list ds) := by simpa using append_list ds []
  have UN := union_namedPK ob mz obT mono inB (fun h => sub (inB h)) sub (fun S i hi => (ops S i hi).toU) cv
    hv lines hl (by unfold finLvl at hM; omega) A
  have noPut : ∀ w, ¬∃ a ∈ A, PutAt den v a w ∧ ∃ L ∈ lines, ∃ o, InMLine den L (setK a o w) :=
    fun w h => by obtain ⟨a, -, ⟨x, -, hx⟩, -⟩ := h; exact nv ⟨x, hx⟩
  by_cases dn : ds = []
  · subst dn
    obtain ⟨bs, rbs, fbs, lbs, sbs⟩ := UN [] Bool.false
    simp only [List.append_nil] at rbs
    obtain ⟨r, rr, fr, sr⟩ := M bs (by omega) (fun b mb => mfield_lvl mono (Nat.le_add_right _ _) (fbs b mb))
    have emp : ∀ w, denMF Ty den r w = Bool.false := fun w =>
      Bool.eq_false_iff.mpr fun h => noPut w ((sbs w).mp ((sr w).mp h))
    have run : ∀ n, K + 4 ≤ n → ∀ Y, (r = .atom "bdd_bot" → Y = .map []) →
        (r ≠ .atom "bdd_bot" → Y = .map [(.atom "map", r)]) →
        Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (splitT (A.map Term.atom) (.atom "nil") []) (forceOp v) (.atom "false") (.atom "true") =
        .ok (.tuple #[.map [], Y, .nil, boolAtom (!A.isEmpty)]) := by
      intro n hn Y hY₁ hY₂
      have rbs' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[.map [], .nil, .nil,
          .atom "false"]) (Term.list lines) (Term.list (A.map Term.atom)) (forceOp v) (.atom "true") (.atom "true")
          (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Term.list bs, .nil, boolAtom (!A.isEmpty)]) := by
        simpa [Term.list, boolAtom] using rbs (n + 2) (by omega)
      have rr : Elixir.Module.Types.Descr.«map_union_all/1» (D (n + 6)) (Term.list bs) = .ok r := by
        have := rr (n - K); rwa [show n - K + K + 6 = n + 6 by omega] at this
      unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
      simp [splitT, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», Erlang.erlang.«==/2», Erlang.erlang.«/=/2»,
        Lynx.Term.isMember, Erlang.erlang.«--/2», Erlang.erlang.«not/1», Term.properList?]
      simp only [e0, nil', appNil0, Lynx.Except.ok_bind]
      simp [appDs, Term.list, rbs', nk₂, rr]
      by_cases bot : r = .atom "bdd_bot"
      · obtain rfl := hY₁ bot; subst bot; rfl
      · obtain rfl := hY₂ bot
        split
        · exact absurd rfl bot
        · rfl
    by_cases bot : r = .atom "bdd_bot"
    · exact ⟨.map [], _, fun n hn => run n hn _ (fun _ => rfl) (fun h => absurd bot h), Or.inl rfl⟩
    · exact ⟨.map [(.atom "map", r)], _, fun n hn => run n hn _ (fun h => absurd h bot) (fun _ => rfl),
        Or.inr ⟨r, rfl, fr, emp⟩⟩
  · obtain ⟨Ks, rKs, -, -, -, -⟩ := kinds_usort ds hds
    obtain ⟨oW, hW⟩ := widen_run_emptyPK obT mono sub fT fN ops inB ob subcB hv nv Ks lines
      (fun L mL => (hl L mL).1) (by unfold finLvl at hM; omega)
    have dsCmp : Term.compare ((Term.list ds).fuel .nil) (Term.list ds) .nil ≠ .eq := by
      cases ds with
      | nil => exact absurd rfl dn
      | cons d ds => rw [Lynx.Term.compare_step]; simp [Lynx.Term.Compare.compareStep]
    rcases hoW : oW with _ | c
    · obtain ⟨bs, rbs, fbs, lbs, sbs⟩ := UN [] Bool.true
      simp only [List.append_nil] at rbs
      obtain ⟨r, rr, fr, sr⟩ := M bs (by omega) (fun b mb => mfield_lvl mono (Nat.le_add_right _ _) (fbs b mb))
      have emp : ∀ w, denMF Ty den r w = Bool.false := fun w =>
        Bool.eq_false_iff.mpr fun h => noPut w ((sbs w).mp ((sr w).mp h))
      have run : ∀ n, K + 4 ≤ n → ∀ Y, (r = .atom "bdd_bot" → Y = .map []) →
          (r ≠ .atom "bdd_bot" → Y = .map [(.atom "map", r)]) →
          Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
          (splitT (A.map Term.atom) (.atom "nil") ds) (forceOp v) (.atom "false") (.atom "true") =
          .ok (.tuple #[.map [], Y, .nil, .atom "true"]) := by
        intro n hn Y hY₁ hY₂
        obtain ⟨R, rW, mR, lR⟩ := hW (n + 1) (by omega)
        obtain rfl := mapsDL_nonePK mR (lR.trans hoW)
        have rbs' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[.map [], .nil, .nil,
            .atom "true"]) (Term.list lines) (Term.list (A.map Term.atom)) (forceOp v) (.atom "true") (.atom "true")
            (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Term.list bs, .nil, .atom "true"]) := by
          simpa [Term.list, boolAtom] using rbs (n + 2) (by omega)
        have rr : Elixir.Module.Types.Descr.«map_union_all/1» (D (n + 6)) (Term.list bs) = .ok r := by
          have := rr (n - K); rwa [show n - K + K + 6 = n + 6 by omega] at this
        unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
        simp [splitT, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», Erlang.erlang.«==/2», Erlang.erlang.«/=/2»,
          Lynx.Term.isMember, Erlang.erlang.«--/2», Erlang.erlang.«not/1», Term.properList?]
        simp only [e0, nil', appNil0, Lynx.Except.ok_bind]
        simp [appDs, dsCmp, rKs, rW]
        simp [rbs', nk₂, rr]
        by_cases bot : r = .atom "bdd_bot"
        · obtain rfl := hY₁ bot; subst bot; rfl
        · obtain rfl := hY₂ bot
          split
          · exact absurd rfl bot
          · rfl
      by_cases bot : r = .atom "bdd_bot"
      · exact ⟨.map [], .atom "true", fun n hn => run n hn _ (fun _ => rfl) (fun h => absurd bot h), Or.inl rfl⟩
      · exact ⟨.map [(.atom "map", r)], .atom "true", fun n hn => run n hn _ (fun h => absurd h bot) (fun _ => rfl),
          Or.inr ⟨r, rfl, fr, emp⟩⟩
    · obtain ⟨fc, sc⟩ : MField (F (wlev lines)) c ∧ ∀ w, denMF Ty den c w = Bool.true ↔ False := by
        obtain ⟨R, -, mR, lR⟩ := hW K (Nat.le_refl _)
        rcases mapsD_casesL mR with ⟨rfl, -⟩ | ⟨c', -, lc, fc, sc⟩
        · rw [hoW] at lR; simp [mapLookup] at lR
        · rw [lR, hoW] at lc; cases lc; exact ⟨fc, sc⟩
      obtain ⟨bs, rbs, fbs, lbs, sbs⟩ := UN [c] Bool.true
      obtain ⟨r, rr, fr, sr⟩ := M (bs ++ [c]) (by simp; omega) fun b mb => by
        rcases List.mem_append.mp mb with mb | mb
        · exact mfield_lvl mono (Nat.le_add_right _ _) (fbs b mb)
        · simp at mb; subst mb; exact mfield_lvl mono (Nat.le_add_left _ _) fc
      have emp : ∀ w, denMF Ty den r w = Bool.false := fun w => Bool.eq_false_iff.mpr fun h => by
        obtain ⟨b, mb, hb⟩ := (sr w).mp h
        rcases List.mem_append.mp mb with mb | mb
        · exact noPut w ((sbs w).mp ⟨b, mb, hb⟩)
        · simp at mb; subst mb; exact (sc w).mp hb
      have run : ∀ n, K + 4 ≤ n → ∀ Y, (r = .atom "bdd_bot" → Y = .map []) →
          (r ≠ .atom "bdd_bot" → Y = .map [(.atom "map", r)]) →
          Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
          (splitT (A.map Term.atom) (.atom "nil") ds) (forceOp v) (.atom "false") (.atom "true") =
          .ok (.tuple #[.map [], Y, .nil, .atom "true"]) := by
        intro n hn Y hY₁ hY₂
        obtain ⟨R, rW, mR, lR⟩ := hW (n + 1) (by omega)
        obtain ⟨c', ne, lc, -, -⟩ : ∃ c', R ≠ [] ∧ mapLookup R (.atom "map") = some c' ∧ True ∧ True := by
          rcases mapsD_casesL mR with ⟨rfl, -⟩ | ⟨c', ne, lc, -, -⟩
          · rw [hoW] at lR; simp [mapLookup] at lR
          · exact ⟨c', ne, lc, trivial, trivial⟩
        have e : c' = c := by rw [lR, hoW] at lc; exact (Option.some.inj lc).symm
        subst e
        have rbs' : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 6)) (.tuple #[.map [], Term.list [c'],
            .nil, .atom "true"]) (Term.list lines) (Term.list (A.map Term.atom)) (forceOp v) (.atom "true") (.atom "true")
            (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Term.list (bs ++ [c']), .nil, .atom "true"]) := by
          simpa [boolAtom] using rbs (n + 2) (by omega)
        have rr : Elixir.Module.Types.Descr.«map_union_all/1» (D (n + 6)) (Term.list (bs ++ [c'])) = .ok r := by
          have := rr (n - K); rwa [show n - K + K + 6 = n + 6 by omega] at this
        unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
        simp [splitT, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», Erlang.erlang.«==/2», Erlang.erlang.«/=/2»,
          Lynx.Term.isMember, Erlang.erlang.«--/2», Erlang.erlang.«not/1», Term.properList?]
        simp only [e0, nil', appNil0, Lynx.Except.ok_bind]
        simp [appDs, dsCmp, rKs, rW]
        simp [ne, getMapKeys_single, lc, rbs', nk₂, rr]
        by_cases bot : r = .atom "bdd_bot"
        · obtain rfl := hY₁ bot; subst bot; rfl
        · obtain rfl := hY₂ bot
          split
          · exact absurd rfl bot
          · rfl
      by_cases bot : r = .atom "bdd_bot"
      · exact ⟨.map [], .atom "true", fun n hn => run n hn _ (fun _ => rfl) (fun h => absurd bot h), Or.inl rfl⟩
      · exact ⟨.map [(.atom "map", r)], .atom "true", fun n hn => run n hn _ (fun h => absurd h bot) (fun _ => rfl),
          Or.inr ⟨r, rfl, fr, emp⟩⟩

/-- `map_update_static_dnf/6` putting a static value at a split of keys, on non-empty lines over the levels. -/
theorem dnf_putPK (bdd : Term) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hne : lines ≠ []) {v : Term} (hv : B v)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z) {rs : List Term} {neg : Term} {ds : List Term}
    (ok : SplitOk rs neg ds) (nr : ∀ N, neg = .map N → rs = [])
    (hneg : ∀ N, neg = .map N → (∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧ ∃ ks : List String,
      (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) bdd =
        .ok (Term.list (ks.map Term.atom))) ∧ (∀ s ∈ ks, mapLookup N (.atom s) = none) ∧
      ∀ L ∈ lines, ∀ s, LineNames L s → mapLookup N (.atom s) ≠ none ∨ s ∈ ks) (hM : dputLvl lines rs ≤ M) :
    ∃ Y f, (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) bdd (Term.list lines)
        (splitT rs neg ds) (forceOp v) (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Y, .nil, f])) ∧
      (f = .atom "true" ∨ ∀ w, ¬PutSem den (fun u => ∃ L ∈ lines, InMLine den L u) rs neg ds v w) ∧
      ((Y = .map [] ∧ ∀ w, ¬PutSem den (fun u => ∃ L ∈ lines, InMLine den L u) rs neg ds v w) ∨
        ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.true ↔
          PutSem den (fun u => ∃ L ∈ lines, InMLine den L u) rs neg ds v w) := by
  rcases ok.hneg with rfl | ⟨N, rfl⟩
  · obtain ⟨A, rfl⟩ : ∃ A : List String, rs = A.map Term.atom := by
      have := ok.hrs
      clear ok nr hneg hM
      induction rs with
      | nil => exact ⟨[], rfl⟩
      | cons r rs ih =>
        obtain ⟨s, rfl⟩ := this r List.mem_cons_self
        obtain ⟨B, rfl⟩ := ih fun x mx => this x (List.mem_cons_of_mem _ mx)
        exact ⟨s :: B, rfl⟩
    have hna : .atom "atom" ∉ ds := fun m => by obtain ⟨N, e⟩ := ok.hatom.mp m; cases e
    by_cases vne : ∃ x, den v x
    · obtain ⟨Y, f, run, hf, h⟩ := fin_static_dnfPK ob mz obT mono sub fT fN ops inB subcB cv hv vne A bdd lines hl ds ok.hds hna
        (by unfold dputLvl negLvl at hM; unfold finLvl; simp at hM; omega)
      refine ⟨Y, f, run, hf.imp id fun e w h => e w ((putSem_fin vne w).mp h), ?_⟩
      rcases h with ⟨rfl, emp⟩ | ⟨r, rfl, fr, sr⟩
      · exact Or.inl ⟨rfl, fun w h => emp w ((putSem_fin vne w).mp h)⟩
      · exact Or.inr ⟨r, rfl, fr, fun w => (sr w).trans (putSem_fin vne w).symm⟩
    · obtain ⟨Y, f, run, h⟩ := fin_static_dnf_emptyPK ob mz obT mono sub fT fN ops inB subcB cv hv vne A bdd lines hl ds ok.hds
        (by unfold dputLvl negLvl at hM; unfold finLvl; simp at hM; omega)
      refine ⟨Y, f, run, Or.inr (putSem_empty vne), ?_⟩
      rcases h with rfl | ⟨r, rfl, fr, sr⟩
      · exact Or.inl ⟨rfl, putSem_empty vne⟩
      · exact Or.inr ⟨r, rfl, fr, fun w => by rw [sr w]; simp [putSem_empty vne w]⟩
  · obtain rfl := nr N rfl
    have hat : .atom "atom" ∈ ds := ok.hatom.mpr ⟨N, rfl⟩
    obtain ⟨hNa, ks, hR, hks, lnKS⟩ := hneg N rfl
    by_cases vne : ∃ x, den v x
    · obtain ⟨Y, run, h⟩ := neg_static_dnfPK ob mz obT mono sub fT fN ops inB subcB cv bdd lines hl hne hv sv vne N hNa ks hR hks lnKS ds
        ok.hds hat (by unfold dputLvl at hM; omega)
      refine ⟨Y, _, run, Or.inl rfl, ?_⟩
      rcases h with ⟨rfl, emp⟩ | ⟨r, rfl, fr, sr⟩
      · exact Or.inl ⟨rfl, fun w h => emp w ((putSem_neg vne w).mp h)⟩
      · exact Or.inr ⟨r, rfl, fr, fun w => (sr w).trans (putSem_neg vne w).symm⟩
    · obtain ⟨Y, run, h⟩ := neg_static_dnf_emptyPK ob mz obT mono sub fT fN ops inB subcB cv bdd lines hl hv vne N hNa ks hR ds ok.hds
        hat (by unfold dputLvl at hM; omega)
      refine ⟨Y, _, run, Or.inl rfl, ?_⟩
      rcases h with rfl | ⟨r, rfl, fr, sr⟩
      · exact Or.inl ⟨rfl, putSem_empty vne⟩
      · exact Or.inr ⟨r, rfl, fr, fun w => by rw [sr w]; simp [putSem_empty vne w]⟩




end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_put/3` at any static key type on the static map types of a recursive group, with a result fixed at every call
depth from a bound on (`g_dputSPK`, the uniform form of `g_dputS`). A second deep invariant can then cover the result
of a put. -/

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}
  (ob : OptBase B V den K) (esem : ElemSemS B K V den (fun S => S = [])) (jops : ElemDisj B K)
  (jsem : ElemDisjSem B K V den (fun S => S = []))
include ob esem jops jsem

/-- `map_update_static/5` putting a static value at a split of keys, given the puts of `map_update_static_dnf/6` on
the lines of the map field: `:badmap` when the field is empty, otherwise the puts over the semantic class. -/
theorem dput_update_staticPK {s neg : Term} {P : (MW V → Prop) → MW V → Prop}
    (hNa : ∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) {v : Term}
    {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b) (fb : MField B b)
    (hP : ∀ lines : List Term, (∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) → lines ≠ [] →
      fcost lines ≤ sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 →
      (∀ N, neg = .map N → (∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧ ∃ ks : List String,
        (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) b =
          .ok (Term.list (ks.map Term.atom))) ∧ (∀ s ∈ ks, mapLookup N (.atom s) = none) ∧
        ∀ L ∈ lines, ∀ s, LineNames L s → mapLookup N (.atom s) ≠ none ∨ s ∈ ks) →
      ∃ Y f, (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) b (Term.list lines) s
          (forceOp v) (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Y, .nil, f])) ∧
        (f = .atom "true" ∨ ∀ w, ¬P (fun u => ∃ L ∈ lines, InMLine den L u) w) ∧
        ((Y = .map [] ∧ ∀ w, ¬P (fun u => ∃ L ∈ lines, InMLine den L u) w) ∨
          ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.true ↔
            P (fun u => ∃ L ∈ lines, InMLine den L u) w)) :
    ∃ res, (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X) s
        (forceOp v) (.atom "false") (.atom "true") = .ok res) ∧
      ((res = .atom "badmap" ∧ ∀ w, denMF B den b w = Bool.false) ∨
        ∃ Y f, res = .tuple #[.map [], Y, .nil, f] ∧ (∃ w, denMF B den b w = Bool.true) ∧
          (f = .atom "true" ∨ ∀ w, ¬P (fun u => denMF B den b u = Bool.true) w) ∧
          ((Y = .map [] ∧ ∀ w, ¬P (fun u => denMF B den b u = Bool.true) w) ∨
            ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.true ↔
              P (fun u => denMF B den b u = Bool.true) w)) := by
  -- For negated sets, the keys outside the set, and the literals of the field naming only those or the set's.
  have negInfo : ∀ N, neg = .map N → ∃ ks : List String,
      (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) b =
        .ok (Term.list (ks.map Term.atom))) ∧ (∀ s ∈ ks, mapLookup N (.atom s) = none) ∧
      ∀ wb : Bdd (MLit B) b, Bdd (fun t => MLit B t ∧ LitIn (fun s => mapLookup N (.atom s) ≠ none ∨ s ∈ ks) t) b := by
    intro N _
    obtain ⟨R, rR0, hR, -⟩ := neg_keysU ob N fb
    obtain ⟨ks, rfl⟩ : ∃ ks : List String, R = ks.map Term.atom := by
      clear rR0
      induction R with
      | nil => exact ⟨[], rfl⟩
      | cons r rs ih =>
        obtain ⟨s, rfl, -⟩ := hR r List.mem_cons_self
        obtain ⟨B, rfl⟩ := ih fun x mx => hR x (List.mem_cons_of_mem _ mx)
        exact ⟨s :: B, rfl⟩
    refine ⟨ks, fun n hn => rR0 (n + 5), fun s ms => ?_, fun wb => ?_⟩
    · obtain ⟨s', e, h⟩ := hR _ (List.mem_map_of_mem ms); cases e; exact h
    · obtain ⟨R', rR', -, lits, -⟩ := neg_keys_litsO ob N 0 wb
      have e : R' = ks.map Term.atom := list_inj (Except.ok.inj (rR'.symm.trans (rR0 0)))
      subst e
      exact lits.mono fun t ⟨lt, it⟩ => ⟨lt, fun k tag l et s ms => (it k tag l et s ms).imp id (by simp)⟩
  -- The semantics over the field.
  have conv : ∀ {lines : List Term}, (∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) →
      (fun u => ∃ L ∈ lines, InMLine den L u) = (fun u => denMF B den b u = Bool.true) := fun h =>
    funext fun u => propext (h u).symm
  by_cases three : ∃ k x y, b = .tuple #[k, x, y]
  · obtain ⟨k₀, x₀, y₀, e₀⟩ := three
    obtain ⟨k, tag, l, rfl, g, sl⟩ := mfield_three fb e₀
    have sem : ∀ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔ MSem den tag l w :=
      fun w => denMF_leaf ob sl g w
    obtain ⟨e, run⟩ := init_total ob.mopsE ob.mdopsE jops [] g.plain (fun e me => (sl.1 e me).2) (negs := []) (by simp)
    have run : ∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_line_empty?/4» (D (n + 6)) tag (fieldsTerm l) .nil
        (.map []) = .ok (boolAtom e) := fun n hn => run (n + 6) (by omega)
    cases e
    · have ne : ∃ w, MSem den tag l w := Classical.byContradiction fun none => by
        have := (run (K + 4) (Nat.le_refl _)).symm.trans (init_val ob.mopsE ob.mdopsE esem jops jsem (m := K + 4 + 6) (by omega) rfl g sl
          (negs := []) (by simp) fun w hw => absurd ⟨w, hw⟩ none)
        simp [boolAtom] at this
      obtain ⟨w₀, h₀⟩ := ne
      have hl : ∀ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], MLine B L ∧ ∃ w, InMLine den L w := by
        intro L mL
        rw [List.mem_singleton] at mL; subst mL
        exact ⟨⟨tag, l, [], rfl, g, sl, by simp⟩, w₀, inMLine_iff.mpr ⟨h₀, fun N mN => by simp at mN⟩⟩
      have inB : ∀ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔
          ∃ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], InMLine den L w := fun w => by
        rw [sem]
        simp only [List.mem_singleton, exists_eq_left]
        exact ⟨fun h => inMLine_iff.mpr ⟨h, fun N mN => by simp at mN⟩, fun h => (inMLine_iff.mp h).1⟩
      have hneg : ∀ N, neg = .map N → (∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧ ∃ ks : List String,
          (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N)
            (.tuple #[.integer k, tag, fieldsTerm l]) = .ok (Term.list (ks.map Term.atom))) ∧
          (∀ s ∈ ks, mapLookup N (.atom s) = none) ∧ ∀ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], ∀ s,
            LineNames L s → mapLookup N (.atom s) ≠ none ∨ s ∈ ks := by
        intro N eN
        obtain ⟨ks, hR, hks, litsQ⟩ := negInfo N eN
        have names : ∀ s ∈ keyStrs l, mapLookup N (.atom s) ≠ none ∨ s ∈ ks := by
          rcases fb with ⟨k', e'⟩ | wb
          · intro s ms
            obtain ⟨-, -, e₃⟩ := tuple3_inj e'
            have : l = [] := fieldsTerm_inj (l' := []) e₃
            subst this; simp [keyStrs] at ms
          · exact (Bdd.leaf_iff.mp (litsQ wb)).2 k tag l rfl
        refine ⟨hNa N eN, ks, hR, hks, fun L mL s ⟨tag', l', negs', e', h⟩ => ?_⟩
        rw [List.mem_singleton] at mL; subst mL
        obtain ⟨-, e₂, e₃⟩ := tuple3_inj e'
        rw [← fieldsTerm_inj e₂] at h
        rcases h with h | ⟨N', mN', -⟩
        · exact names s h
        · rw [← list_inj e₃] at mN'; simp at mN'
      obtain ⟨Y, f, rY, hf, hY⟩ := hP _ hl (by simp)
        (by rw [fcost_cons, lineCost_eq]; simp only [fcost, List.map_nil, List.sum_nil, List.length_nil, Nat.pow_zero]; omega)
        hneg
      rw [conv inB] at hY hf
      refine ⟨_, fun n hn => ?_, Or.inr ⟨Y, f, rfl, ⟨w₀, (sem w₀).mpr h₀⟩, hf, hY⟩⟩
      unfold Elixir.Module.Types.Descr.«map_update_static/5»
      simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
        Elixir.Module.Types.Descr.«map_line_empty?/3», run n hn, Lynx.Term.isMember, boolAtom]
      simpa [Term.list] using rY n hn
    · refine ⟨.atom "badmap", fun n hn => ?_, Or.inl ⟨rfl, fun w => ?_⟩⟩
      · unfold Elixir.Module.Types.Descr.«map_update_static/5»
        simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
          Elixir.Module.Types.Descr.«map_line_empty?/3», run n hn, Lynx.Term.isMember, boolAtom]
      · cases h : denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w
        · rfl
        · obtain ⟨N', mN, -⟩ := init_sound ob.mopsE ob.mdopsE esem.soundS jops (m := K + 4 + 6) (by omega) rfl g sl
            (negs := []) (by simp) (run (K + 4) (Nat.le_refl _)) w ((sem w).mp h)
          simp at mN
  · have wb : Bdd (MLit B) b := by
      rcases fb with ⟨k, rfl⟩ | wb
      · exact absurd ⟨_, _, _, rfl⟩ three
      · exact wb
    obtain ⟨lines, rl, hl, sl⟩ := dnf_neg_mapU (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl wb
    have inB : ∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w := fun w => by
      rw [denMF_bdd wb]; exact sl w
    have hneg : ∀ N, neg = .map N → (∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧ ∃ ks : List String,
        (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) b =
          .ok (Term.list (ks.map Term.atom))) ∧ (∀ s ∈ ks, mapLookup N (.atom s) = none) ∧
        ∀ L ∈ lines, ∀ s, LineNames L s → mapLookup N (.atom s) ≠ none ∨ s ∈ ks := by
      intro N eN
      obtain ⟨ks, hR, hks, litsQ⟩ := negInfo N eN
      obtain ⟨lines', rl', nl'⟩ := dnf_neg_names (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl
        (m := K + 4) (Nat.le_refl _) _ (litsQ wb)
      have e : lines' = lines := list_inj (Except.ok.inj (rl'.symm.trans (rl (K + 4) (Nat.le_refl _))))
      subst e
      exact ⟨hNa N eN, ks, hR, hks, nl'⟩
    cases lines with
    | nil =>
      refine ⟨.atom "badmap", fun n hn => ?_, Or.inl ⟨rfl, fun w => ?_⟩⟩
      · have rl := rl (n + 6) (by omega)
        unfold Elixir.Module.Types.Descr.«map_update_static/5»
        rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
        · simp [getMapKeys_single, hb, rl, Term.list]
        · simp [getMapKeys_single, hb, rl, Term.list]
        · exact absurd ⟨_, _, _, rfl⟩ three
        · simp [getMapKeys_single, hb, rl, Term.list]
      · cases h : denMF B den b w
        · rfl
        · simpa using (inB w).mp h
    | cons L rest =>
      obtain ⟨Y, f, rY, hf, hY⟩ := hP (L :: rest) hl (by simp)
        (by have := (dnf_neg_map_fcost (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl (m := K + 4) (Nat.le_refl _) wb (rl (K + 4) (Nat.le_refl _))).1; omega)
        hneg
      rw [conv inB] at hY hf
      obtain ⟨w₀, h₀⟩ := (hl L List.mem_cons_self).2
      refine ⟨_, fun n hn => ?_, Or.inr ⟨Y, f, rfl, ⟨w₀, (inB w₀).mpr ⟨L, List.mem_cons_self, h₀⟩⟩, hf, hY⟩⟩
      have rl := rl (n + 6) (by omega)
      have rY := rY n hn
      unfold Elixir.Module.Types.Descr.«map_update_static/5»
      rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
      · simpa [getMapKeys_single, hb, rl, Term.list] using rY
      · simpa [getMapKeys_single, hb, rl, Term.list] using rY
      · exact absurd ⟨_, _, _, rfl⟩ three
      · simpa [getMapKeys_single, hb, rl, Term.list] using rY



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

/-- `map_update_unchecked/4` forcing a static value at a split of keys of a static map type of a group: `:badmap` on
types not only of maps, otherwise the puts on its map field over `Ty`, or an error holding no map. -/
theorem g_dput_mapPK {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) {s neg v : Term} {P : (MW GW → Prop) → MW GW → Prop}
    (hNa : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hP : ∀ b, mapLookup X (.atom "map") = some b → MField (TDA Nd L N n) b →
      ∀ lines : List Term,
      (∀ Ln ∈ lines, MLine (TDA Nd L N n) Ln ∧ ∃ w, InMLine (TDen Nd Ty) Ln w) → lines ≠ [] →
      fcost lines ≤ sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 →
      (∀ N', neg = .map N' → (∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s) ∧ ∃ ks : List String,
        (∀ n', K₀ + K₀ + 3 + Kp + Kl + K + Kb + 4 ≤ n' → Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n' + 6)) (.map N') b =
          .ok (Term.list (ks.map Term.atom))) ∧ (∀ s ∈ ks, mapLookup N' (.atom s) = none) ∧
        ∀ Ln ∈ lines, ∀ s, LineNames Ln s → mapLookup N' (.atom s) ≠ none ∨ s ∈ ks) →
      ∃ Y f, (∀ n', K₀ + K₀ + 3 + Kp + Kl + K + Kb + 4 ≤ n' → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n' + 6)) b (Term.list lines) s (forceOp v)
          (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Y, .nil, f])) ∧
        (f = .atom "true" ∨ ∀ w, ¬P (fun u => ∃ Ln ∈ lines, InMLine (TDen Nd Ty) Ln u) w) ∧
        ((Y = .map [] ∧ ∀ w, ¬P (fun u => ∃ Ln ∈ lines, InMLine (TDen Nd Ty) Ln u) w) ∨
          ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty (TDen Nd Ty) r w = Bool.true ↔
            P (fun u => ∃ Ln ∈ lines, InMLine (TDen Nd Ty) Ln u) w))
 :
    ∃ res, (∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m →
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) s (forceOp v) (.atom "false") = .ok res) ∧
      ((res = .atom "badmap" ∧ ¬MOnlyT Nd Tp X) ∨
        ∃ Y b, (res = .tuple #[.map [], Y, .nil] ∨ (∃ er, res = .tuple #[.atom "error", er]) ∧ Y = .map []) ∧
          MOnlyT Nd Tp X ∧ mapLookup X (.atom "map") = some b ∧ MField (TDA Nd L N n) b ∧
          DPut Ty (TDen Nd Ty) (P (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true)) Y) := by
  obtain ⟨ob, -, -, -, -⟩ := fetch_base pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have inB : ∀ {a}, TDA Nd L N n a → F 0 a := fun h => inF (tda_mono (Nat.le_succ n) h)
  have hKB : Kp + 3 ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 := by omega
  have opsB := ob.mopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have dopsB := ob.mdopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have mz : MapEx (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb + 4) := fun fx =>
    let ⟨b, r, e⟩ := mapEx_up sp' up tr subB ob.none hKB opsB dopsB mapC fx
    ⟨b, fun m hm => r m (by omega), e⟩
  have cI : ∀ {a b c : Term} {m : Nat}, TDA Nd L N n a → TDA Nd L N n b → K₀ ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c → TDA Nd L N n c := fun ha hb hm run => by
    obtain ⟨c', hc', run'⟩ := pl.gc.inter ha hb
    rw [run' _ hm] at run; cases run; exact hc'
  have cD : ∀ {a b c : Term} {m : Nat}, TDA Nd L N n a → TDA Nd L N n b → K₀ ≤ m →
      Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c → TDA Nd L N n c := fun ha hb hm run => by
    obtain ⟨c', hc', run'⟩ := pl.gc.diff ha hb
    rw [run' _ hm] at run; cases run; exact hc'
  have esem : ElemSemS (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) GW (TDen Nd Ty) (· = []) :=
    (((pl.pk.ex.1.restrict fun h => tda_mono (Nat.le_succ n) h).congrDen
      fun he v => lift_down pl lift he v) (tda_term n) cI cD).mono (by omega)
  have jsem : ElemDisjSem (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) GW (TDen Nd Ty) (· = []) :=
    ElemDisjSem.mono (ElemDisjSem.congrDen (ElemDisjSem.restrict pl.pk.ex.2.1 fun h => tda_mono (Nat.le_succ n) h)
      fun he v => lift_down pl lift he v) (by omega)
  have jops : ElemDisj (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := pl.gc.jops.mono (by omega)
  have ob' : OptBase (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := ob.mono (by omega)
  have obT' : OptBase Ty GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := obT.mono (by omega)
  have ops' : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => ⟨fun ha hb => let ⟨c, hc, run, sem⟩ := (ops S i hi).opt_unionU ha hb
      ⟨c, hc, fun m hm => run m (by omega), sem⟩⟩
  have cv : ∀ {x}, MField (TDA Nd L N n) x → ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) x w = denMF Ty (TDen Nd Ty) x w :=
    fun fx w => denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N n) K₀).mono (by omega)) fx w
  have sX : DescrT Nd L N n X := tda_succ_fields pl.pk.gc.shape hX
  have bad : ∀ k r, Lynx.Dispatcher.pure (D (k + 10))
      (.function false "Elixir.Module.Types.Descr" "-map_update_unchecked/4-fun-0-" 1 #[]) #[r] =
        Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1» r := fun k r => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-0-/1».pure]
  cases hb : mapLookup X (.atom "map") with
  | none =>
    refine ⟨.atom "badmap", fun m hm => ?_, Or.inl ⟨rfl, fun ⟨h₁, w, hw⟩ => ?_⟩⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
      rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
      simp only [Erlang.maps.«take/2», sD]
      simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Lynx.Except.andAlso,
        bad k, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»]
    · have hn := h₁ w hw
      rw [TDen, gdw_map_iff sp'.gc, hn, hb, dn_none] at hw
      cases hw
  | some b =>
    have fb : MField (TDA Nd L N n) b := fieldC_map (sX.fields "map" b hb)
    have hR : TDA Nd L N (n + 1) (.map (rmM X)) := tda_map (descrC_rmM sX) (hashD_rmM (tda_hashD hX))
    have sR : ∀ w, TDen Nd Tp (.map (rmM X)) w ↔
        TDen Nd Tp (.map X) w ∧ (gptW Tp Nd nodeExp w).1.1 ≠ "map" := fun w => by
      rw [TDen, TDen, gdw_map_iff sp'.gc, gdw_map_iff sp'.gc, lookup_rmM]
      by_cases h : (gptW Tp Nd nodeExp w).1.1 = "map"
      · simp [h, dn_none]
      · simp [h]
    have only : MOnlyT Nd Tp X ↔ (∀ w, ¬TDen Nd Tp (.map (rmM X)) w) ∧
        ∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true := by
      constructor
      · rintro ⟨h₁, w, hw⟩
        refine ⟨fun v hv => ((sR v).mp hv).2 (h₁ v ((sR v).mp hv).1), ?_⟩
        have hn := h₁ w hw
        obtain ⟨w', hw'⟩ := pt_up sp' up tr subB ob.none hKB opsB dopsB hn
        rw [TDen, gdw_map_iff sp'.gc, hn, hb, hw' b fb] at hw
        exact ⟨w', hw⟩
      · rintro ⟨h₁, w, hw⟩
        refine ⟨fun v hv => Classical.byContradiction fun ne => h₁ v ((sR v).mpr ⟨hv, ne⟩), ?_⟩
        obtain ⟨fs, hfs⟩ := fin_up sp' up tr subB ob.none hKB opsB dopsB w [b] (by simpa using fb)
        refine ⟨gwMp fs, ?_⟩
        have hn : (gptW Tp Nd nodeExp (gwMp fs)).1.1 = "map" := by rw [gptW_mp]
        rw [TDen, gdw_map_iff sp'.gc, hn, hb, hfs b (by simp)]
        exact hw
    have key : Elixir.Module.Types.Descr.«descr_key?/2» (.map X) (.atom "map") = .ok (.atom "true") := by
      simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Term.true]
    have mo : ∀ k, K₀ + K₀ + 3 + Kp + Kl + K + Kb ≤ k → Elixir.Module.Types.Descr.«map_only?/1» (D (k + 10)) (.map X) =
        .ok (boolAtom (bp (∀ w, ¬TDen Nd Tp (.map (rmM X)) w))) := fun k hk => by
      simp only [Elixir.Module.Types.Descr.«map_only?/1», Erlang.maps.«remove/2», Lynx.Except.ok_bind,
        equalExact_eq_decide]
      exact g_empty1T sp' (up (sub (inF hR))) (m := k + 10) (by omega)
    by_cases restE : ∀ w, ¬TDen Nd Tp (.map (rmM X)) w
    · simp only [bp_true.mpr restE] at mo
      have cvb : (fun u => denMF (TDA Nd L N n) (TDen Nd Ty) b u = Bool.true) =
          (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) := funext fun u => by rw [cv fb u]
      obtain ⟨res, run, ⟨rfl, emp⟩ | ⟨Y, f, rfl, ⟨w₀, hw₀⟩, hf, hY⟩⟩ := dput_update_staticPK ob' esem jops jsem (Ty := Ty)
        (P := P) hNa (v := v) hb fb (hP b hb fb)
      · refine ⟨.atom "badmap", fun m hm => ?_, Or.inl ⟨rfl, fun h => ?_⟩⟩
        · obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
          rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
          simp only [Erlang.maps.«take/2», sD]
          simp [key, mo k (by omega), run (k + 4) (by omega), Lynx.Except.andAlso, bad k,
            Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»]
        · obtain ⟨-, w, hw⟩ := only.mp h
          rw [emp w] at hw; cases hw
      rw [cvb] at hf hY
      have mOnly := only.mpr ⟨restE, w₀, hw₀⟩
      by_cases fe : f = .atom "false" ∨ f = .atom "nil"
      · have emp : ∀ w, ¬P (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) w := by
          rcases hf with rfl | h
          · rcases fe with h | h <;> simp at h
          · exact h
        refine ⟨.tuple #[.atom "error", .nil], fun m hm => ?_, Or.inr ⟨.map [], b, Or.inr ⟨⟨_, rfl⟩, rfl⟩, mOnly, rfl, fb,
          Or.inl ⟨rfl, emp⟩⟩⟩
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
        rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
        simp only [Erlang.maps.«take/2», sD]
        rcases fe with rfl | rfl <;>
          simp [key, mo k (by omega), run (k + 4) (by omega), Lynx.Except.andAlso, Lynx.Term.isMember]
      · have fe' := not_or.mp fe
        have fm : Lynx.Term.isMember f [.atom "false", .atom "nil"] = .atom "false" := by
          simp [Lynx.Term.isMember, compareExact_eq_atom, fe'.1, fe'.2]
        exact ⟨_, fun m hm => by
          obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
          rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
          simp only [Erlang.maps.«take/2», sD]
          simp [key, mo k (by omega), run (k + 4) (by omega), Lynx.Except.andAlso, fm], Or.inr ⟨Y, b, Or.inl rfl, mOnly, rfl, fb, hY⟩⟩
    · simp only [bp_false.mpr restE] at mo
      refine ⟨.atom "badmap", fun m hm => ?_, Or.inl ⟨rfl, fun h => restE (only.mp h).1⟩⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
      rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
      simp only [Erlang.maps.«take/2», sD]
      simp [key, mo k (by omega), Lynx.Except.andAlso, bad k, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1», boolAtom]




/-- `map_put/3` forcing a static value at a static key type split into `rs`, `neg` and `ds`, on a static map type of
a group: `:badmap` on types not only of maps, otherwise the puts on its map field over `Ty`. -/
theorem g_dputPK {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) {key v : Term} {rs : List Term} {neg : Term} {ds : List Term}
    {P : (MW GW → Prop) → MW GW → Prop}
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (hNa : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hP : ∀ b, mapLookup X (.atom "map") = some b → MField (TDA Nd L N n) b →
      ∀ lines : List Term,
      (∀ Ln ∈ lines, MLine (TDA Nd L N n) Ln ∧ ∃ w, InMLine (TDen Nd Ty) Ln w) → lines ≠ [] →
      fcost lines ≤ sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 →
      (∀ N', neg = .map N' → (∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s) ∧ ∃ ks : List String,
        (∀ n', K₀ + K₀ + 3 + Kp + Kl + K + Kb + 4 ≤ n' → Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n' + 6)) (.map N') b =
          .ok (Term.list (ks.map Term.atom))) ∧ (∀ s ∈ ks, mapLookup N' (.atom s) = none) ∧
        ∀ Ln ∈ lines, ∀ s, LineNames Ln s → mapLookup N' (.atom s) ≠ none ∨ s ∈ ks) →
      ∃ Y f, (∀ n', K₀ + K₀ + 3 + Kp + Kl + K + Kb + 4 ≤ n' → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n' + 6)) b (Term.list lines) (splitT rs neg ds)
          (forceOp v) (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Y, .nil, f])) ∧
        (f = .atom "true" ∨ ∀ w, ¬P (fun u => ∃ Ln ∈ lines, InMLine (TDen Nd Ty) Ln u) w) ∧
        ((Y = .map [] ∧ ∀ w, ¬P (fun u => ∃ Ln ∈ lines, InMLine (TDen Nd Ty) Ln u) w) ∨
          ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty (TDen Nd Ty) r w = Bool.true ↔
            P (fun u => ∃ Ln ∈ lines, InMLine (TDen Nd Ty) Ln u) w))
    (hk : ∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m →
      Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok (splitT rs neg ds)) :
    ∃ res, (∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m → Elixir.Module.Types.Descr.«map_put/3» (D m) (.map X) key v = .ok res) ∧
      ((res = .atom "badmap" ∧ ¬MOnlyT Nd Tp X) ∨
        ∃ Y b, res = .tuple #[.atom "ok", Y] ∧ MOnlyT Nd Tp X ∧ mapLookup X (.atom "map") = some b ∧
          MField (TDA Nd L N n) b ∧ DPut Ty (TDen Nd Ty) (P (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true)) Y) := by
  have shared : ∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m → Elixir.Module.Types.Descr.«map_put/3» (D m) (.map X) key v =
      (do
        let r ← Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X) (splitT rs neg ds)
          (forceOp v) (.atom "false")
        match r with
        | .tuple ⟨[_, d, _]⟩ => pure (.tuple #[.atom "ok", d])
        | .tuple ⟨[.atom "error", _]⟩ => pure (.tuple #[.atom "ok", .map []])
        | .atom "badmap" => pure (.atom "badmap")
        | x => .error (.error (.tuple #[.atom "case_clause", x]))) := by
    intro m hm
    have hk := hk m hm
    unfold Elixir.Module.Types.Descr.«map_put/3» Elixir.Module.Types.Descr.«map_put_shared/3»
    rcases sv with rfl | ⟨Z, rfl, sZ⟩
    · simp [hk]
      rfl
    · simp [hk, getMapKeys_single, sZ]
      rfl
  obtain ⟨res, run, ⟨rfl, h⟩ | ⟨Y, b, hr, h⟩⟩ :=
    g_dput_mapPK pl sp sp' up tr mapC mono inF sub ops lift obT hX sD (v := v) hNa hP
  · exact ⟨_, fun m hm => by rw [shared m hm, run m hm]; rfl, Or.inl ⟨rfl, h⟩⟩
  · rcases hr with rfl | ⟨⟨er, rfl⟩, rfl⟩
    · exact ⟨_, fun m hm => by rw [shared m hm, run m hm]; rfl, Or.inr ⟨Y, b, rfl, h⟩⟩
    · exact ⟨_, fun m hm => by rw [shared m hm, run m hm]; rfl, Or.inr ⟨.map [], b, rfl, h⟩⟩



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
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
include pl sp sp' up tr mapC mono inF sub ops lift obT fT fN

/-- `map_put/3` of a static value at a static key type split into `rs`, `neg` and `ds`, on a static map type of a
group: `:badmap` on types not only of maps, otherwise the puts at the split of the maps of its map field, over
`Ty`, once the levels cover the size of the field and the atoms of the split. -/
theorem g_dputSPK {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) {key v : Term} {rs : List Term} {neg : Term} {ds : List Term}
    (hv : TDA Nd L N n v) (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (ok : SplitOk rs neg ds) (nr : ∀ N', neg = .map N' → rs = [])
    (hNa : ∀ N', neg = .map N' → ∀ e ∈ mapEntries N', ∃ s, e.1 = .atom s)
    (hMb : ∀ b, mapLookup X (.atom "map") = some b →
      dputBound (sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2) rs.length ≤ M)
    (hk : ∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m →
      Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D m) key = .ok (splitT rs neg ds)) :
    ∃ res, (∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kb + 10 ≤ m → Elixir.Module.Types.Descr.«map_put/3» (D m) (.map X) key v = .ok res) ∧
      ((res = .atom "badmap" ∧ ¬MOnlyT Nd Tp X) ∨
        ∃ Y b, res = .tuple #[.atom "ok", Y] ∧ MOnlyT Nd Tp X ∧ mapLookup X (.atom "map") = some b ∧
          MField (TDA Nd L N n) b ∧ DPut Ty (TDen Nd Ty)
            (PutSem (TDen Nd Ty) (fun u => denMF Ty (TDen Nd Ty) b u = Bool.true) rs neg ds v) Y) := by
  obtain ⟨ob, -, -, -, -⟩ := fetch_base pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have inB : ∀ {a}, TDA Nd L N n a → F 0 a := fun h => inF (tda_mono (Nat.le_succ n) h)
  have hKB : Kp + 3 ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 := by omega
  have opsB := ob.mopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have dopsB := ob.mdopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have mz : MapEx (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb + 4) := fun fx =>
    let ⟨b, r, e⟩ := mapEx_up sp' up tr subB ob.none hKB opsB dopsB mapC fx
    ⟨b, fun m hm => r m (by omega), e⟩
  have cI : ∀ {a b c : Term} {m : Nat}, TDA Nd L N n a → TDA Nd L N n b → K₀ ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c → TDA Nd L N n c := fun ha hb hm run => by
    obtain ⟨c', hc', run'⟩ := pl.gc.inter ha hb
    rw [run' _ hm] at run; cases run; exact hc'
  have cD : ∀ {a b c : Term} {m : Nat}, TDA Nd L N n a → TDA Nd L N n b → K₀ ≤ m →
      Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c → TDA Nd L N n c := fun ha hb hm run => by
    obtain ⟨c', hc', run'⟩ := pl.gc.diff ha hb
    rw [run' _ hm] at run; cases run; exact hc'
  have esem : ElemSemS (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) GW (TDen Nd Ty) (· = []) :=
    (((pl.pk.ex.1.restrict fun h => tda_mono (Nat.le_succ n) h).congrDen
      fun he v => lift_down pl lift he v) (tda_term n) cI cD).mono (by omega)
  have jsem : ElemDisjSem (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) GW (TDen Nd Ty) (· = []) :=
    ElemDisjSem.mono (ElemDisjSem.congrDen (ElemDisjSem.restrict pl.pk.ex.2.1 fun h => tda_mono (Nat.le_succ n) h)
      fun he v => lift_down pl lift he v) (by omega)
  have jops : ElemDisj (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := pl.gc.jops.mono (by omega)
  have ob' : OptBase (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := ob.mono (by omega)
  have obT' : OptBase Ty GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := obT.mono (by omega)
  have ops' : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => ⟨fun ha hb => let ⟨c, hc, run, sem⟩ := (ops S i hi).opt_unionU ha hb
      ⟨c, hc, fun m hm => run m (by omega), sem⟩⟩
  have cv : ∀ {x}, MField (TDA Nd L N n) x → ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) x w = denMF Ty (TDen Nd Ty) x w :=
    fun fx w => denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N n) K₀).mono (by omega)) fx w
  have opsA : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => (ops S i hi).restrict id id id (by omega)
  have subcB : ∀ {a b}, TDA Nd L N n a → TDA Nd L N n b → (∀ v, TDen Nd Ty a v → TDen Nd Ty b v) →
      ∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kb ≤ m →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true") := by
    intro a b ha hb incl m hm
    rw [sub2_eq, g_sub3T sp (subB ha) (subB hb) (by omega), bp_true.mpr (show TSub Nd Ty a b from incl)]
    rfl
  have sv' : v = .atom "term" ∨ ∃ Z, v = .map Z := sv.imp id fun ⟨Z, e, _⟩ => ⟨Z, e⟩
  exact g_dputPK pl sp sp' up tr mapC mono inF sub ops lift obT hX sD
    (P := fun Ms w => PutSem (TDen Nd Ty) Ms rs neg ds v w) sv hNa
    (fun b hb fb lines hl hne hc hneg => dnf_putPK ob' mz obT' mono sub fT fN opsA inB subcB cv b lines hl
      hne hv sv' ok nr hneg (Nat.le_trans (dputLvl_le (fun Ln mL => (hl Ln mL).1) hc rs) (hMb b hb))) hk



end

end Elixir.STTDescrProofsTest.Nest
