module

public import Erlang.program
public import RecGroupDPutE

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_box/6` for any constant update (`cOp nt nopt md`: keeping, rejecting, forcing or deleting) over the
leveled classes of a recursive group: the phase-1 `update_field_gen`, `present_gen`, `box_filter_gen`,
`box_domains_gen`, `box_fields_gen` and `box_runG` with the class of each result named. -/

section
variable {E E' Ty C : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

theorem update_field_genBW (ef : LC E E' Ty V den K) {m : Nat} (hm : K ≤ m) {nt : Term} (hnt : E nt) (nopt : Bool)
    {md : String} (hmd : Mode md) {old : Term} (ho : FieldValue E old) :
    ∃ F, Elixir.Module.Types.Descr.«map_update_field/2» (D m) old (cOp nt nopt md) = .ok F ∧ FieldValue E' F ∧
      ∀ o, FieldSem den F o ↔ NewF den nt nopt md (FieldSem den old) o := by
  obtain ⟨t, opt, rfl, ht⟩ := ho
  obtain ⟨e, re, se⟩ := ef.empty1 (m := m) hm ht
  have nn : ∀ x, ¬den (.map []) x := fun x h => ef.den_none x h
  -- The present part and the absent part.
  let pt : Term := if e then .map [] else nt
  let po : Bool := if e then Bool.false else nopt
  let at' : Term := if opt ∧ md = "force" then nt else .map []
  let ao : Bool := if opt ∧ md = "force" then nopt else if opt ∧ md = "keep" then Bool.true else Bool.false
  have hpt : E pt := by by_cases h : e = Bool.true <;> simp [pt, h, ef.none, hnt]
  have hat : E at' := by by_cases h : opt = Bool.true ∧ md = "force" <;> simp only [at', h] <;> simp [ef.none, hnt]
  obtain ⟨F, hF, rF, sF⟩ := field_opt_union_val (den := den) (oa := ef.optAt _) (m := m) hm (f₁ := .tuple #[pt, boolAtom po])
    (f₂ := .tuple #[at', boolAtom ao]) rfl rfl hpt hat []
  refine ⟨_, ?_, ⟨F, po || ao, rfl, hF⟩, fun o => ?_⟩
  · unfold Elixir.Module.Types.Descr.«map_update_field/2»
    simp only [Elixir.Module.Types.Descr.«map_update_apply_callback/3», re, Lynx.Except.ok_bind]
    rcases hmd with rfl | rfl | rfl <;> cases e <;> cases opt <;> cases nopt <;>
      simp [Lynx.Term.isMember, boolAtom, Erlang.program.«Elixir.Module.Types.Descr:-map_update_field/2-fun-0-/2».pure,
        Elixir.Module.Types.Descr.«-map_update_field/2-fun-0-/3», pt, at', po, ao] at rF ⊢ <;> exact rF
  · have ne : (∃ x, FieldSem den (.tuple #[t, boolAtom opt]) (some x)) ↔ e = Bool.false := by
      simp only [fieldSem_mk, reduceCtorEq, false_and, Option.some.injEq, exists_eq_left', false_or]
      constructor
      · rintro ⟨x, hx⟩; cases e; rfl; exact absurd hx (se.mp rfl x)
      · intro h; subst h
        exact Classical.byContradiction fun nx => by
          have := se.mpr fun y hy => nx ⟨y, hy⟩; cases this
    have abs : FieldSem den (.tuple #[t, boolAtom opt]) none ↔ opt = Bool.true := by simp [fieldSem_mk]
    rw [sF, NewF, ne, abs]
    simp only [fieldSem_mk]
    rcases hmd with rfl | rfl | rfl <;> cases e <;> cases opt <;> cases nopt <;>
      simp [pt, po, at', ao, nn]


/-- `map_update_present?/3` for any constant update: when keeping, whether no update removes all values and no line
holds the empty map; otherwise, whether some update gives a value. -/
theorem present_genBW (ef : LB E Ty V den K) {m : Nat} (hm : K ≤ m) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine C L) (nt : Term) (nopt : Bool) {md : String} (hmd : Mode md) (ups : List Term)
    (hu : ∀ p ∈ ups, ∃ o n, p = .tuple #[o, n] ∧ E o ∧ E n) :
    ∃ b : Bool, Elixir.Module.Types.Descr.«map_update_present?/3» (D (m + 3)) (cOp nt nopt md) (Term.list lines)
        (Term.list ups) = .ok (boolAtom b) ∧
      (b = Bool.true ↔ (md = "keep" → (¬∃ p ∈ ups, ∃ o n, p = .tuple #[o, n] ∧ (∀ x, ¬den n x) ∧ ∃ x, den o x) ∧
          ∀ L ∈ lines, ¬InMLine den L wNone) ∧ (md ≠ "keep" → ∃ p ∈ ups, ∃ o n, p = .tuple #[o, n] ∧ ∃ x, den n x)) := by
  by_cases mk : md = "keep"
  · subst mk
    obtain ⟨a, ra, sa⟩ := any_sem (m := m + 3) "Elixir.Module.Types.Descr" "-map_update_present?/3-fun-0-" #[]
      (fun p => ∃ o n, p = .tuple #[o, n] ∧ (∀ x, ¬den n x) ∧ ∃ x, den o x) ups (fun p mp => by
        obtain ⟨o, n, rfl, ho, hn⟩ := hu p mp
        obtain ⟨en, ren, sen⟩ := ef.empty1 (m := m + 2) (by omega) hn
        obtain ⟨eo, reo, seo⟩ := ef.empty1 (m := m + 2) (by omega) ho
        have neo : eo = Bool.false ↔ ∃ x, den o x := by
          constructor
          · intro h; subst h
            exact Classical.byContradiction fun nx => by have := seo.mpr fun y hy => nx ⟨y, hy⟩; cases this
          · rintro ⟨x, hx⟩; cases eo; rfl; exact absurd hx (seo.mp rfl x)
        refine ⟨en && !eo, ?_, ?_⟩
        · rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_present?/3-fun-0-/1».pure]
          cases en <;> cases eo <;>
            simp [Elixir.Module.Types.Descr.«-map_update_present?/3-fun-0-/1», ren, reo, Lynx.Except.andAlso,
              Erlang.erlang.«not/1», boolAtom]
        · rw [Bool.and_eq_true, Bool.not_eq_true', neo, sen]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨o, n, rfl, h1, h2⟩
          · rintro ⟨o', n', e', h1, h2⟩
            obtain ⟨rfl, rfl⟩ : o' = o ∧ n' = n := by simp at e'; exact ⟨e'.1.symm, e'.2.symm⟩
            exact ⟨h1, h2⟩)
    obtain ⟨b, rb, sb⟩ := allNE_gen (den := den) (m := m) lines hl
    cases a
    · refine ⟨b, ?_, ?_⟩
      · simp [Elixir.Module.Types.Descr.«map_update_present?/3», ra, boolAtom, rb]
      · rw [sb]
        have : ¬∃ p ∈ ups, ∃ o n, p = .tuple #[o, n] ∧ (∀ x, ¬den n x) ∧ ∃ x, den o x := fun h => by
          have := sa.mpr h; cases this
        simp [this]
    · refine ⟨Bool.false, ?_, ?_⟩
      · simp [Elixir.Module.Types.Descr.«map_update_present?/3», ra, boolAtom]
      · constructor
        · intro h; cases h
        · intro h; exact absurd (sa.mp rfl) (h.1 rfl).1
  · have hmd' : md = "force" ∨ md = "reject" := by
      rcases hmd with h | h | h
      · exact Or.inl h
      · exact absurd h mk
      · exact Or.inr h
    obtain ⟨b, rb, sb⟩ := present_anyB ef (m := m + 2) (by omega)
      (.tuple #[.atom "constant", .tuple #[nt, boolAtom nopt]]) md hmd' (Term.list lines) ups
      (fun p mp => let ⟨o, n, e, _, hn⟩ := hu p mp; ⟨o, n, e, hn⟩)
    refine ⟨b, rb, ?_⟩
    rw [sb]
    simp [mk]

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

theorem box_filter_genBW (ef : LB E Ty V den K) {m : Nat} (hm : K ≤ m) {lines : List Term} {nt : Term} {nopt : Bool} {md : String} {ks : List String}
    (Q : List Term) (uQ : ∀ q ∈ Q, ∃ s, s ∈ ks ∧ KeyUpdG E den lines nt nopt md s q) :
    ∃ Q', Erlang.lists.«filter/2» (D (m + 1)) (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-5-" 1 #[])
        (Term.list Q) = .ok (Term.list Q') ∧ Q'.Sublist Q ∧
      (∀ q ∈ Q, (∃ o, FieldSem den (updNew q) o) → q ∈ Q') ∧ ∀ q ∈ Q', ∃ o, FieldSem den (updNew q) o := by
  classical
  let res : Term → Bool := fun q => decide (∃ o, FieldSem den (updNew q) o)
  refine ⟨Q.filter res, filter_list _ _ _ _ res Q fun q mq => ?_, List.filter_sublist,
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


end


section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
include obT mono sub fT fN ops inB

/-- The fold of `map_update_box/6` over the kinds of keys, for any constant update: the tag, and the updated
domains. -/
theorem box_domains_genBW {n : Nat} (hn : K + 3 ≤ n) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L) {nt : Term} (hnt : B nt) (nopt : Bool) {md : String} (hmd : Mode md)
    (Ds : List String) (hD : ∀ d ∈ Ds, d ∈ domainKinds) (hM : lines.length + 2 ≤ M) :
    ∃ T U, Erlang.lists.«foldl/3» (D (n + 1))
        (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-7-" 2
          #[Term.list lines, Term.list (Ds.map Term.atom), cOp nt nopt md])
        (.tuple #[.atom "closed", .nil]) (Term.list (domainKinds.map Term.atom)) = .ok (.tuple #[T, Term.list U]) ∧
      LowTag (F (lines.length + 2)) T (.atom "zzz") ∧
      (∀ kind ∈ domainKinds, ∀ x, den (tagType T kind) x ↔ BoxTagG den lines nt md Ds kind x) ∧
      (∀ u ∈ U, ∃ d o t, u = .tuple #[d, o, t] ∧ F (lines.length + 2) t) ∧
      ((∃ u ∈ U, ∃ d o t, u = .tuple #[d, o, t] ∧ ∃ x, den t x) ↔ ∃ d ∈ Ds, ∃ x, NewDom den lines nt md d x) ∧
      (U ≠ [] ↔ ∃ d ∈ Ds, DomNE den lines nt nopt md d) ∧ (∀ u ∈ U, DomUpdG (F (lines.length + 2)) den lines nt nopt md Ds u) ∧
      (∀ d ∈ Ds, DomNE den lines nt nopt md d → ∃ u ∈ U, ∃ o t, u = .tuple #[.atom d, o, t]) := by
  have nn : ∀ x, ¬den (.map []) x := fun x h => obT.den_none x h
  let R : List Term → Term → Prop := fun pre a => ∃ T U, a = .tuple #[T, Term.list U] ∧
    (∀ d', (∀ p ∈ pre, Term.compare (Term.fuel p d') p d' = .lt) → LowTag (F (lines.length + 2)) T d') ∧
    (∀ kind x, den (tagType T kind) x ↔ .atom kind ∈ pre ∧ BoxTagG den lines nt md Ds kind x) ∧
    (∀ u ∈ U, ∃ d o t, u = .tuple #[d, o, t] ∧ F (lines.length + 2) t) ∧
    ((∃ u ∈ U, ∃ d o t, u = .tuple #[d, o, t] ∧ ∃ x, den t x) ↔
      ∃ d ∈ Ds, .atom d ∈ pre ∧ ∃ x, NewDom den lines nt md d x) ∧
    (U ≠ [] ↔ ∃ d ∈ Ds, .atom d ∈ pre ∧ DomNE den lines nt nopt md d) ∧
    (∀ u ∈ U, DomUpdG (F (lines.length + 2)) den lines nt nopt md Ds u) ∧
    (∀ d ∈ Ds, .atom d ∈ pre → DomNE den lines nt nopt md d → ∃ u ∈ U, ∃ o t, u = .tuple #[.atom d, o, t])
  obtain ⟨r, ⟨T, U, rfl, low, sem, du, pu, ne, dg, cv⟩, run⟩ := foldl_prefix_at (m := n + 1) "Elixir.Module.Types.Descr"
    "-map_update_box/6-fun-7-" #[Term.list lines, Term.list (Ds.map Term.atom), cOp nt nopt md] R
    (domainKinds.map Term.atom)
    (fun pre x rest a e ⟨T, U, ha, low, sem, du, pu, ne, dg, cv⟩ => by
      subst ha
      have mx : x ∈ domainKinds.map Term.atom := by rw [← e]; simp
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp mx
      have before : ∀ p ∈ pre, Term.compare (Term.fuel p (.atom d)) p (.atom d) = .lt := by
        have := kinds_sorted; rw [← e, List.pairwise_append] at this
        exact fun p mp => this.2.2 p mp _ List.mem_cons_self
      have notPre : Term.atom d ∉ pre := fun m => by
        have := before _ m
        rw [Lynx.Term.compare_self] at this
        cases this
      obtain ⟨old, rold, hold, sold⟩ := get_domain1L obT mono fT fN ops inB (n := n) (by omega) lines hl (by omega) d
      have pureE : ∀ a, (D (n + 1)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-7-" 2
          #[Term.list lines, Term.list (Ds.map Term.atom), cOp nt nopt md]) #[.atom d, a] =
          Elixir.Module.Types.Descr.«-map_update_box/6-fun-7-/5» (D n) (Term.list lines) (Term.list (Ds.map Term.atom))
            (cOp nt nopt md) (.atom d) a := fun a => by
        rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_box/6-fun-7-/2».pure]
      -- The kind's new type and the updates, then the tag.
      have finish : ∀ type U', F (lines.length + 2) type → (∀ x, den type x ↔ den old x ∨ (d ∈ Ds ∧ NewDom den lines nt md d x)) →
          (∀ u ∈ U', ∃ d o t, u = .tuple #[d, o, t] ∧ F (lines.length + 2) t) →
          ((∃ u ∈ U', ∃ d o t, u = .tuple #[d, o, t] ∧ ∃ x, den t x) ↔
            (∃ u ∈ U, ∃ d o t, u = .tuple #[d, o, t] ∧ ∃ x, den t x) ∨ (d ∈ Ds ∧ ∃ x, NewDom den lines nt md d x)) →
          (U' ≠ [] ↔ U ≠ [] ∨ (d ∈ Ds ∧ DomNE den lines nt nopt md d)) →
          (∀ u ∈ U', DomUpdG (F (lines.length + 2)) den lines nt nopt md Ds u) →
          (∀ d' ∈ Ds, .atom d' ∈ pre ++ [.atom d] → DomNE den lines nt nopt md d' →
            ∃ u ∈ U', ∃ o t, u = .tuple #[.atom d', o, t]) →
          ∃ T', Elixir.Module.Types.Descr.«map_replace_domain/3» (D n) T (.atom d) type = .ok T' ∧
            R (pre ++ [.atom d]) (.tuple #[T', Term.list U']) := fun type U' hty stype du' pu' ne' dg' cv' => by
        obtain ⟨T', rT, low', sT'⟩ := replace_domainB (lbF obT sub fT fN (lines.length + 2)) hd (low _ before) hty n
        refine ⟨T', rT, T', U', rfl, fun d' h => low' d' (h _ (by simp)), fun kind x => ?_, du', ?_, ?_, dg', cv'⟩
        · rw [sT']
          by_cases k : kind = d
          · subst k
            rw [ite_eq_left rfl, stype, sold]
            simp only [BoxTagG, List.mem_append, List.mem_singleton, or_true, true_and]
          · rw [ite_eq_right k, sem]
            simp [k]
        · rw [pu', pu]
          constructor
          · rintro (⟨d', md', hm, hx⟩ | ⟨md', hx⟩)
            · exact ⟨d', md', List.mem_append_left _ hm, hx⟩
            · exact ⟨d, md', by simp, hx⟩
          · rintro ⟨d', md', hm, hx⟩
            rcases List.mem_append.mp hm with hm | hm
            · exact Or.inl ⟨d', md', hm, hx⟩
            · simp at hm; subst hm; exact Or.inr ⟨md', hx⟩
        · rw [ne', ne]
          constructor
          · rintro (⟨d', md', hm, hx⟩ | ⟨md', hx⟩)
            · exact ⟨d', md', List.mem_append_left _ hm, hx⟩
            · exact ⟨d, md', by simp, hx⟩
          · rintro ⟨d', md', hm, hx⟩
            rcases List.mem_append.mp hm with hm | hm
            · exact Or.inl ⟨d', md', hm, hx⟩
            · simp at hm; subst hm; exact Or.inr ⟨md', hx⟩
      have mem := member_atoms d Ds
      by_cases up : d ∈ Ds
      · simp only [up, ↓reduceIte] at mem
        obtain ⟨F, rF, hF, sF⟩ := update_field_genBW (lcF obT mono sub fT fN ops (i := lines.length) (by omega)) (m := n) (by omega) (lvl_le mono (Nat.zero_le _) (inB hnt)) nopt hmd
          (old := .tuple #[old, .atom "true"]) ⟨old, Bool.true, rfl, hold⟩
        obtain ⟨ft, fo, rfl, hft⟩ := hF
        have hn : FieldSem den (.tuple #[old, .atom "true"]) none := by
          rw [show (Term.atom "true") = boolAtom Bool.true from rfl, fieldSem_mk]; simp
        have sOld : (∃ x, FieldSem den (.tuple #[old, .atom "true"]) (some x)) ↔ ∃ L ∈ lines, ∃ y, LineTag den L d y := by
          rw [show (Term.atom "true") = boolAtom Bool.true from rfl]
          simp only [fieldSem_mk, reduceCtorEq, false_and, Option.some.injEq, exists_eq_left', false_or]
          exact ⟨fun ⟨y, hy⟩ => let ⟨L, mL, h⟩ := (sold y).mp hy; ⟨L, mL, y, h⟩,
            fun ⟨L, mL, y, h⟩ => ⟨y, (sold y).mpr ⟨L, mL, h⟩⟩⟩
        have sft : ∀ x, den ft x ↔ NewDom den lines nt md d x := fun x => by
          have := sF (some x)
          rw [fieldSem_mk] at this
          simp only [reduceCtorEq, false_and, Option.some.injEq, exists_eq_left', false_or] at this
          rw [this, NewF, NewDom, sOld]
          simp only [reduceCtorEq, false_and, Option.some.injEq, exists_eq_left', false_or]
          constructor
          · rintro (⟨ho, hx⟩ | ⟨-, (⟨rfl, hx⟩ | ⟨-, h⟩)⟩)
            · exact ⟨hx, Or.inr ho⟩
            · exact ⟨hx, Or.inl rfl⟩
            · cases h
          · rintro ⟨hx, rfl | ho⟩
            · exact Or.inr ⟨hn, Or.inl ⟨rfl, hx⟩⟩
            · exact Or.inl ⟨ho, hx⟩
        obtain ⟨b, rb, sb⟩ := field_empty_valB (lbF obT sub fT fN (lines.length + 1)) (m := n) (by omega) ⟨ft, fo, rfl, hft⟩
        have neF : b = Bool.false ↔ DomNE den lines nt nopt md d := by
          rw [← Bool.not_eq_true, sb, DomNE]
          simp only [Classical.not_forall, Classical.not_not]
          constructor
          · rintro ⟨o, ho⟩
            rcases (sF o).mp ho with ⟨hold', hv'⟩ | ⟨-, (⟨rfl, hv'⟩ | ⟨rfl, -⟩)⟩
            · rcases hv' with ⟨-, h⟩ | ⟨x, -, hx⟩
              · exact Or.inr ⟨Or.inr (sOld.mp hold'), Or.inl h⟩
              · exact Or.inr ⟨Or.inr (sOld.mp hold'), Or.inr ⟨x, hx⟩⟩
            · rcases hv' with ⟨-, h⟩ | ⟨x, -, hx⟩
              · exact Or.inr ⟨Or.inl rfl, Or.inl h⟩
              · exact Or.inr ⟨Or.inl rfl, Or.inr ⟨x, hx⟩⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨hf, hv'⟩)
            · exact ⟨none, (sF none).mpr (Or.inr ⟨hn, Or.inr ⟨rfl, rfl⟩⟩)⟩
            · rcases hv' with h | ⟨x, hx⟩
              · rcases hf with rfl | ho
                · exact ⟨none, (sF none).mpr (Or.inr ⟨hn, Or.inl ⟨rfl, Or.inl ⟨rfl, h⟩⟩⟩)⟩
                · exact ⟨none, (sF none).mpr (Or.inl ⟨sOld.mpr ho, Or.inl ⟨rfl, h⟩⟩)⟩
              · rcases hf with rfl | ho
                · exact ⟨some x, (sF _).mpr (Or.inr ⟨hn, Or.inl ⟨rfl, Or.inr ⟨x, rfl, hx⟩⟩⟩)⟩
                · exact ⟨some x, (sF _).mpr (Or.inl ⟨sOld.mpr ho, Or.inr ⟨x, rfl, hx⟩⟩)⟩
        cases b
        · obtain ⟨c, hc, rc, sc⟩ := (lcF obT mono sub fT fN ops (i := lines.length + 1) (by omega)).opt_union [] (mono hold) hft (m := n) (by omega)
          obtain ⟨T', rT, hR⟩ := finish c (.tuple #[.atom d, old, ft] :: U) hc
            (fun x => by rw [sc, sft]; simp [up]) (fun u mu => by
              rcases List.mem_cons.mp mu with rfl | mu
              · exact ⟨_, _, _, rfl, mono hft⟩
              · exact du u mu)
            (by
              constructor
              · rintro ⟨u, mu, d', o, t, rfl, x, hx⟩
                rcases List.mem_cons.mp mu with e | mu
                · obtain ⟨-, -, rfl⟩ := tuple3_inj e; exact Or.inr ⟨up, x, (sft x).mp hx⟩
                · exact Or.inl ⟨_, mu, d', o, t, rfl, x, hx⟩
              · rintro (⟨u, mu, h⟩ | ⟨-, x, hx⟩)
                · exact ⟨u, List.mem_cons_of_mem _ mu, h⟩
                · exact ⟨_, List.mem_cons_self, _, _, _, rfl, x, (sft x).mpr hx⟩)
            (by simp [up, neF.mp rfl])
            (fun u mu => by
              rcases List.mem_cons.mp mu with rfl | mu
              · exact ⟨d, old, ft, rfl, up, neF.mp rfl, lvl_le mono (by omega) hold, mono hft, sold, sft⟩
              · exact dg u mu)
            (fun d' md' hp hne => by
              rcases List.mem_append.mp hp with hp | hp
              · obtain ⟨u, mu, h⟩ := cv d' md' hp hne; exact ⟨u, List.mem_cons_of_mem _ mu, h⟩
              · simp at hp; subst hp; exact ⟨_, List.mem_cons_self, _, _, rfl⟩)
          refine ⟨_, hR, ?_⟩
          rw [pureE]
          simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-7-/5», rold, mem, Term.true,
            rF, Elixir.Module.Types.Descr.«opt_union/2», rc]
          rw [rb]
          simp [boolAtom, rT]
        · have nF : ¬DomNE den lines nt nopt md d := fun h => by have := neF.mpr h; cases this
          have nNew : ∀ x, ¬NewDom den lines nt md d x := fun x hx => by
            have := (sb.mp rfl) (some x)
            exact this ((sF _).mpr (by
              rcases hx.2 with rfl | ho
              · exact Or.inr ⟨hn, Or.inl ⟨rfl, Or.inr ⟨x, rfl, hx.1⟩⟩⟩
              · exact Or.inl ⟨sOld.mpr ho, Or.inr ⟨x, rfl, hx.1⟩⟩))
          obtain ⟨T', rT, hR⟩ := finish old U (lvl_le mono (by omega) hold)
            (fun x => ⟨Or.inl, fun h => h.elim id fun ⟨_, hx⟩ => absurd hx (nNew x)⟩) du
            ⟨Or.inl, fun h => h.elim id fun ⟨_, x, hx⟩ => absurd hx (nNew x)⟩
            ⟨Or.inl, fun h => h.elim id fun ⟨_, hx⟩ => absurd hx nF⟩ dg
            (fun d' md' hp hne => by
              rcases List.mem_append.mp hp with hp | hp
              · exact cv d' md' hp hne
              · simp at hp; subst hp; exact absurd hne nF)
          refine ⟨_, hR, ?_⟩
          rw [pureE]
          simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-7-/5», rold, mem, Term.true, rF]
          rw [rb]
          simp [boolAtom, rT, Elixir.Module.Types.Descr.«-map_update_box/6-fun-6-/3»]
      · obtain ⟨T', rT, hR⟩ := finish old U (lvl_le mono (by omega) hold)
          (fun x => ⟨Or.inl, fun h => h.elim id fun ⟨a, _⟩ => absurd a up⟩) du
          ⟨Or.inl, fun h => h.elim id fun ⟨a, _⟩ => absurd a up⟩
          ⟨Or.inl, fun h => h.elim id fun ⟨a, _⟩ => absurd a up⟩ dg
          (fun d' md' hp hne => by
            rcases List.mem_append.mp hp with hp | hp
            · exact cv d' md' hp hne
            · simp at hp; subst hp; exact absurd md' up)
        refine ⟨_, hR, ?_⟩
        rw [pureE]
        have nm : Erlang.lists.«member/2» (.atom d) (Term.list (Ds.map Term.atom)) = .ok (.atom "false") := by
          simpa [up, Term.false] using mem
        simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-7-/5», rold, nm, rT,
          Elixir.Module.Types.Descr.«-map_update_box/6-fun-6-/3»,
          Erlang.program.«Elixir.Module.Types.Descr:-map_update_box/6-fun-6-/1».pure])
    _ ⟨.atom "closed", [], rfl, fun _ _ => Or.inl rfl, fun kind x => by simp [tagType, nn], fun u mu => by simp at mu,
      by simp, by simp, by simp, by simp⟩
  have allIn : ∀ d ∈ Ds, Term.atom d ∈ domainKinds.map Term.atom := fun d md => List.mem_map_of_mem (hD d md)
  refine ⟨T, U, run, low _ fun p mp => ?_, fun kind mk x => (sem kind x).trans ?_, du, pu.trans ?_, ne.trans ?_, dg,
    fun d md h => cv d md (allIn d md) h⟩
  · simp only [domainKinds, List.map, List.mem_cons, List.not_mem_nil, or_false] at mp
    rcases mp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp [List.mem_map, mk]
  · exact ⟨fun ⟨d, md, _, h⟩ => ⟨d, md, h⟩, fun ⟨d, md, h⟩ => ⟨d, md, allIn d md, h⟩⟩
  · exact ⟨fun ⟨d, md, _, h⟩ => ⟨d, md, h⟩, fun ⟨d, md, h⟩ => ⟨d, md, allIn d md, h⟩⟩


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
theorem box_fields_genBW {n : Nat} (hn : K + 4 ≤ n) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) {nt : Term} (hnt : B nt) (nopt : Bool) {md : String} (hmd : Mode md) (ks NK : List String)
    (nd : NK.Nodup) (hM : fcost lines + 1 ≤ M) :
    ∃ P Q, Erlang.lists.«foldr/3» (D (n + 4))
        (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-4-" 2
          #[Term.list lines, Term.list (ks.map Term.atom), cOp nt nopt md])
        (.tuple #[.nil, .nil]) (Term.list (NK.map Term.atom)) = .ok (.tuple #[fieldsTerm P, Term.list Q]) ∧
      P.map Prod.fst = NK.map Term.atom ∧
      (∀ e ∈ P, ∃ s, e.1 = .atom s ∧ FieldValue (F (fcost lines + 1)) e.2 ∧ ∀ o, FieldSem den e.2 o ↔ ∃ L ∈ lines, LongM den L s o) ∧
      (∀ q ∈ Q, ∃ s, s ∈ ks ∧ KeyUpdG (F (fcost lines + 1)) den lines nt nopt md s q) ∧
      (∀ s ∈ NK, s ∈ ks → ∃ q ∈ Q, KeyUpdG (F (fcost lines + 1)) den lines nt nopt md s q) ∧ (Q.map updKey).Nodup ∧
      ∀ q ∈ Q, updKey q ∈ NK.map Term.atom := by
  obtain ⟨r, ⟨P, Q, rfl, hP, fP, uQ, cQ, kQ, nQ⟩, run⟩ := foldr_rel_at (m := n + 4) "Elixir.Module.Types.Descr"
    "-map_update_box/6-fun-4-" #[Term.list lines, Term.list (ks.map Term.atom), cOp nt nopt md]
    (fun suf a => ∃ P Q, a = .tuple #[fieldsTerm P, Term.list Q] ∧ P.map Prod.fst = suf ∧
      (∀ e ∈ P, ∃ s, e.1 = .atom s ∧ FieldValue (F (fcost lines + 1)) e.2 ∧ ∀ o, FieldSem den e.2 o ↔ ∃ L ∈ lines, LongM den L s o) ∧
      (∀ q ∈ Q, ∃ s, s ∈ ks ∧ KeyUpdG (F (fcost lines + 1)) den lines nt nopt md s q) ∧
      (∀ s, .atom s ∈ suf → s ∈ ks → ∃ q ∈ Q, KeyUpdG (F (fcost lines + 1)) den lines nt nopt md s q) ∧ (∀ q ∈ Q, updKey q ∈ suf) ∧
      (Q.map updKey).Nodup) (NK.map Term.atom)
    (fun pre x suf a e ⟨P, Q, ha, hP, fP, uQ, cQ, kQ, nQ⟩ => by
      subst ha
      have mx : x ∈ NK.map Term.atom := by rw [← e]; simp
      have xs : x ∉ suf := by
        have : (NK.map Term.atom).Nodup := List.pairwise_map.mpr (nd.imp fun h e => h (Term.atom.inj e))
        rw [← e] at this
        exact (List.nodup_cons.mp (List.nodup_append.mp this).2.1).1
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp mx
      obtain ⟨old, rold, hold0, sold⟩ := mdnf_fetchL ob mz mono inB (fun i hi => (ops [] i hi).toU)
        (fun hi hj c d => obT.resp (sub hi) (sub hj) c d) hn s lines hl (by omega)
      have hold := fv_lvl mono (Nat.le_succ _) hold0
      have pureE : ∀ a, (D (n + 4)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-4-" 2
          #[Term.list lines, Term.list (ks.map Term.atom), cOp nt nopt md]) #[.atom s, a] =
          Elixir.Module.Types.Descr.«-map_update_box/6-fun-4-/5» (D (n + 3)) (Term.list lines)
            (Term.list (ks.map Term.atom)) (cOp nt nopt md) (.atom s) a := fun a => by
        rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_box/6-fun-4-/2».pure]
      have mem := member_atoms s ks
      by_cases sk : s ∈ ks
      · obtain ⟨F, rF, hF, sF⟩ := update_field_genBW (lcF obT mono sub fT fN ops (i := fcost lines) (by omega)) (m := n + 3) (by omega)
          (lvl_le mono (Nat.zero_le _) (inB hnt)) nopt hmd hold0
        obtain ⟨ft, fo, rfl, hft⟩ := hF
        refine ⟨_, ⟨(.atom s, old) :: P, .tuple #[.atom s, old, .tuple #[ft, boolAtom fo]] :: Q, rfl, by simp [hP],
          fun e me => ?_, fun q mq => ?_, fun s' ms' hs' => ?_, fun q mq => ?_, ?_⟩, ?_⟩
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
        · rw [pureE]
          simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-4-/5», rold, mem, sk, rF, Term.true, fieldsTerm_cons]
      · refine ⟨_, ⟨(.atom s, old) :: P, Q, rfl, by simp [hP], fun e me => ?_, uQ, fun s' ms' hs' => ?_,
          fun q mq => List.mem_cons_of_mem _ (kQ q mq), nQ⟩, ?_⟩
        · rcases List.mem_cons.mp me with rfl | me
          · exact ⟨s, rfl, hold, sold⟩
          · exact fP e me
        · rcases List.mem_cons.mp ms' with e | ms'
          · cases e; exact absurd hs' sk
          · exact cQ s' ms' hs'
        · rw [pureE]
          simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-4-/5», rold, mem, sk, Term.false, fieldsTerm_cons])
    (.tuple #[.nil, .nil]) ⟨[], [], by simp [fieldsTerm, Term.list], rfl, by simp, by simp, by simp, by simp, by simp⟩
  exact ⟨P, Q, run, hP, fP, uQ, fun s ms hs => cQ s (List.mem_map_of_mem ms) hs, nQ, kQ⟩



/-- The level of the results of `map_update_box/6` for any constant update. -/
noncomputable def boxGLvlBW (lines : List Term) : Nat := boxLvl lines + mapClimb 1 1 + mapClimb (2 + 1) 1 + 2

/-- `map_update_box/6` for any constant update, over the levels. -/
theorem box_runGBW {n : Nat} (hn : K + 4 ≤ n) (lines : List Term) (bdd : Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (fbd : MField B bdd)
    (sbd : ∀ w, denMF Ty den bdd w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) {nt : Term} (hnt : B nt)
    (snt : nt = .atom "term" ∨ ∃ Z, nt = .map Z) (nopt : Bool) {md : String} (hmd : Mode md)
    (ks AK Ds : List String) (hD : ∀ d ∈ Ds, d ∈ domainKinds) (hM : boxGLvlBW lines ≤ M) :
    ∃ (NK : List String) (R : String → Prop) (res : Term), Elixir.Module.Types.Descr.«map_update_box/6» (D (n + 4)) bdd (Term.list lines)
        (Term.list (ks.map Term.atom)) (Term.list (Ds.map Term.atom)) (cOp nt nopt md) (Term.list (AK.map Term.atom)) =
        .ok res ∧ (∀ s ∈ AK, s ∈ NK) ∧
      (∀ L ∈ lines, ∀ s, LineNames L s → s ∈ NK) ∧ (∀ s ∈ NK, s ∈ AK ∨ ∃ L ∈ lines, LineNames L s) ∧
      (∀ s, R s ↔ md = "reject" ∧ (∀ d ∈ Ds, ¬DomNE den lines nt nopt md d) ∧ KeyNE den lines ks NK nt nopt md s ∧
        ∀ s', KeyNE den lines ks NK nt nopt md s' → s' = s) ∧
      ∃ X, res = .map X ∧ MapsDL (F (boxGLvlBW lines)) Ty den X (BoxRes den lines ks AK NK R nt nopt md Ds) := by
  classical
  have hl' : ∀ L ∈ lines, MLine B L := fun L m => (hl L m).1
  obtain ⟨X, NK, rX, rNK, ndNK, saNK, akNK, lnNK, orNK⟩ := box_named (E := B) (n + 1) lines hl' AK
  obtain ⟨P, Q, rPQ, hP, fP, uQ, cQ, nQ, kQ⟩ := box_fields_genBW ob mz obT mono sub fT fN ops inB hn lines hl hnt nopt hmd ks NK ndNK (by unfold boxGLvlBW boxLvl at hM; omega)
  obtain ⟨Q', rQ', subQ', supQ', neQ'⟩ := box_filter_genBW (lbF obT sub fT fN (fcost lines + 1)) (m := n + 3) (by omega) Q uQ
  obtain ⟨T, U, rTU, lowT, semT, duU, puU, neU, dgU, cvU⟩ := box_domains_genBW obT mono sub fT fN ops inB (n := n + 3) (by omega) lines hl' hnt nopt hmd Ds hD (by unfold boxGLvlBW boxLvl at hM; omega)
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
  have noneP : ∀ s, s ∉ NK → mapLookup P (.atom s) = none := fun s ns => by
    cases h : mapLookup P (.atom s) with
    | none => rfl
    | some f =>
      obtain ⟨e, me, e₁, -⟩ := lookup_some_mem h
      have : Term.atom s ∈ NK.map Term.atom := by rw [← hP]; exact List.mem_map.mpr ⟨e, me, e₁⟩
      exact absurd (by simpa using this) ns
  -- The filtered updates are those of the keys whose update gives some field.
  have uQ' : ∀ q ∈ Q', ∃ s, s ∈ ks ∧ s ∈ NK ∧ KeyUpdG (F (fcost lines + 1)) den lines nt nopt md s q := fun q mq => by
    obtain ⟨s, sk, hq⟩ := uQ q (subQ'.subset mq)
    have := kQ q (subQ'.subset mq)
    obtain ⟨old, new, e, rest⟩ := hq
    subst e
    simp only [updKey, List.mem_map, Term.atom.injEq, exists_eq_right] at this
    exact ⟨s, sk, this, old, new, rfl, rest⟩
  have memQ' : ∀ s, (∃ q ∈ Q', ∃ old new, q = .tuple #[.atom s, old, new]) ↔ KeyNE den lines ks NK nt nopt md s := by
    intro s
    constructor
    · rintro ⟨q, mq, old, new, rfl⟩
      obtain ⟨s', sk, ms, old', new', e', -, sold, -, snew⟩ := uQ' _ mq
      obtain ⟨e₁, e₂, e₃⟩ := tuple3_inj e'
      cases Term.atom.inj e₁
      subst e₂ e₃
      obtain ⟨o, ho⟩ := neQ' _ mq
      refine ⟨ms, sk, o, ?_⟩
      have := (snew o).mp ho
      have eqF : FieldSem den old = fun o => ∃ L ∈ lines, LongM den L s o := funext fun o => propext (sold o)
      rwa [eqF] at this
    · rintro ⟨ms, sk, o, ho⟩
      obtain ⟨q, mq, old, new, rfl, -, sold, -, snew⟩ := cQ s ms sk
      have eqF : FieldSem den old = fun o => ∃ L ∈ lines, LongM den L s o := funext fun o => propext (sold o)
      have hn : FieldSem den new o := (snew o).mpr (by rw [eqF]; exact ho)
      exact ⟨_, supQ' _ mq ⟨o, hn⟩, old, new, rfl⟩
  have ndQ' : (Q'.map updKey).Nodup := (subQ'.map updKey).nodup nQ
  -- Replacing: rejecting with a single key update and no domain update.
  let rep : Prop := md = "reject" ∧ U = [] ∧ ∃ q, Q' = [q]
  let R : String → Prop := fun s => rep ∧ ∃ old new, Q' = [.tuple #[.atom s, old, new]]
  have hR : ∀ s, R s ↔ md = "reject" ∧ (∀ d ∈ Ds, ¬DomNE den lines nt nopt md d) ∧
      KeyNE den lines ks NK nt nopt md s ∧ ∀ s', KeyNE den lines ks NK nt nopt md s' → s' = s := by
    intro s
    have eU : U = [] ↔ ∀ d ∈ Ds, ¬DomNE den lines nt nopt md d := by
      exact ⟨fun h d md hd => (neU.mpr ⟨d, md, hd⟩) h,
        fun h => Classical.byContradiction fun ne => let ⟨d, md, hd⟩ := neU.mp ne; h d md hd⟩
    constructor
    · rintro ⟨⟨hr, hU, -⟩, old, new, hq⟩
      refine ⟨hr, eU.mp hU, (memQ' s).mp ⟨_, by rw [hq]; simp, old, new, rfl⟩, fun s' h' => ?_⟩
      obtain ⟨q, mq, old', new', rfl⟩ := (memQ' s').mpr h'
      rw [hq, List.mem_singleton] at mq
      obtain ⟨e₁, -, -⟩ := tuple3_inj mq
      exact Term.atom.inj e₁
    · rintro ⟨hr, hU, hs, uniq⟩
      obtain ⟨q, mq, old, new, rfl⟩ := (memQ' s).mpr hs
      have single : Q' = [.tuple #[.atom s, old, new]] := by
        have all : ∀ q' ∈ Q', q' = .tuple #[.atom s, old, new] → True := fun _ _ _ => trivial
        clear all
        obtain ⟨pre, suf, rfl⟩ := List.append_of_mem mq
        have keyOf : ∀ q' ∈ pre ++ suf, updKey q' = .atom s := fun q' m' => by
          have m'' : q' ∈ pre ++ Term.tuple #[.atom s, old, new] :: suf := by
            rcases List.mem_append.mp m' with h | h
            · exact List.mem_append_left _ h
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
          obtain ⟨s', -, -, old', new', rfl, -⟩ := uQ' _ m''
          have := uniq s' ((memQ' s').mp ⟨_, m'', old', new', rfl⟩)
          simp [updKey, this]
        have nd := ndQ'
        simp only [List.map_append, List.map_cons] at nd
        have hpre : pre = [] := by
          cases pre with
          | nil => rfl
          | cons p ps =>
            exfalso
            have := (List.nodup_append.mp nd).2.2 (updKey p) (by simp) (updKey (.tuple #[.atom s, old, new]))
              List.mem_cons_self
            exact this (by rw [keyOf p (by simp)]; simp [updKey])
        have hsuf : suf = [] := by
          cases suf with
          | nil => rfl
          | cons p ps =>
            exfalso
            subst hpre
            have := (List.nodup_cons.mp nd).1
            exact this (by rw [show updKey (.tuple #[.atom s, old, new]) = updKey p by
              rw [keyOf p (by simp)]; simp [updKey]]; simp)
        subst hpre hsuf; rfl
      exact ⟨⟨hr, eU.mpr hU, _, single⟩, old, new, single⟩
  -- The fields of the box, with the updates.
  obtain ⟨P2, rP2, sP2, keysP2, lookP2⟩ : ∃ P2, Erlang.lists.«foldl/3» (D (n + 4))
      (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-11-" 2 #[boolAtom (decide rep)])
      (fieldsTerm P) (Term.list Q') = .ok (fieldsTerm P2) ∧ FieldsV (F (fcost lines + 2)) P2 ∧
      (∀ s, mapLookup P2 (.atom s) = none ↔ mapLookup P (.atom s) = none) ∧
      ∀ s o, (∃ f, mapLookup P2 (.atom s) = some f ∧ FieldSem den f o) ↔
        ((¬R s ∧ ∃ f, mapLookup P (.atom s) = some f ∧ FieldSem den f o) ∨
          ∃ q ∈ Q', ∃ old new, q = .tuple #[.atom s, old, new] ∧ FieldSem den new o) := by
    by_cases hrep : rep
    · have hrep' := hrep
      obtain ⟨-, -, q, hq⟩ := hrep
      obtain ⟨s₀, -, ms₀, old, new, rfl, -, sold, fnew, -⟩ := uQ' q (by rw [hq]; simp)
      obtain ⟨P2, rP2, sP2, l₀, lo⟩ := box_store_rep (m := n + 3) sP (s := s₀) (old := old) fnew
      refine ⟨P2, by rw [decide_eq_true hrep', hq]; exact rP2, FieldsV.mono (fun _ h => mono h) sP2, fun s => ?_,
        fun s o => ?_⟩
      · by_cases e : s = s₀
        · subst e; obtain ⟨f, lf, -⟩ := lookP s ms₀; simp [l₀, lf]
        · rw [lo s e]
      · have Rs : R s ↔ s = s₀ := ⟨fun ⟨_, old', new', h⟩ => by
            rw [hq] at h; simp at h; exact h.1.symm,
          fun e => ⟨hrep', old, new, by rw [hq, e]⟩⟩
        by_cases e : s = s₀
        · subst e
          rw [l₀]
          simp only [Option.some.injEq, exists_eq_left', hq, List.mem_singleton]
          constructor
          · intro h; exact Or.inr ⟨_, rfl, old, new, rfl, h⟩
          · rintro (⟨nr, -⟩ | ⟨q', rfl, old', new', e', h⟩)
            · exact absurd (Rs.mpr rfl) nr
            · obtain ⟨-, -, rfl⟩ := tuple3_inj e'; exact h
        · rw [lo s e, Rs]
          simp only [e, not_false_eq_true, true_and, hq, List.mem_singleton]
          constructor
          · exact Or.inl
          · rintro (h | ⟨q', rfl, old', new', e', -⟩)
            · exact h
            · obtain ⟨e₁, -, -⟩ := tuple3_inj e'; exact absurd (Term.atom.inj e₁).symm e
    · obtain ⟨P2, rP2, sP2, keysP2, lookP2⟩ := box_storeC (lcF obT mono sub fT fN ops (i := fcost lines + 1) (by unfold boxGLvlBW boxLvl at hM; omega)) (m := n + 3) (by omega) sP Q' (fun q mq => by
          obtain ⟨s, -, ms, old, new, rfl, hold, sold, hnew, -⟩ := uQ' q mq
          obtain ⟨f, lf, -, sf⟩ := lookP s ms
          exact ⟨s, old, new, rfl, hold, hnew, f, lf, fun o => (sold o).trans (sf o).symm⟩) ndQ'
      have nR : ∀ s, ¬R s := fun s h => hrep h.1
      refine ⟨P2, by rw [decide_eq_false hrep]; exact rP2, sP2, keysP2, fun s o => ?_⟩
      rw [lookP2]
      simp [nR s]
  -- The tag, open when every kind holds `term()`.
  have gT := lowTag_tagV lowT
  let T2 := if Term.compare (Term.fuel T allTerm) T allTerm = .eq then Term.atom "open" else T
  have gT2 : TagV (F (boxLvl lines)) T2 := by
    by_cases e : Term.compare (Term.fuel T allTerm) T allTerm = .eq
    · simp only [T2, e, ↓reduceIte]; exact Or.inl rfl
    · simp only [T2, e, ↓reduceIte]; exact TagV.mono (fun _ h => lvl_le mono (by unfold boxLvl; omega) h) gT
  have semT2 : ∀ kind ∈ domainKinds, ∀ x, den (tagType T2 kind) x ↔ BoxTagG den lines nt md Ds kind x := by
    intro kind mk x
    rw [← semT kind mk x]
    by_cases e : Term.compare (Term.fuel T allTerm) T allTerm = .eq
    · simp only [T2, e, ↓reduceIte, tagType]
      exact ⟨fun _ => allTerm_fullB (lbF obT sub fT fN (lines.length + 2)) gT e kind mk x, fun _ => obT.den_term x⟩
    · simp only [T2, e, ↓reduceIte]
  obtain ⟨bo, rbo, fbo, lbo, sbo⟩ := map_new_leafB (lbF obT sub fT fN (boxLvl lines)) gT2
    (FieldsV.mono (fun _ h => lvl_le mono (by unfold boxLvl; omega) h) sP2)
  have obo : OField (· ∈ [bo]) bo := by
    obtain ⟨kb, ebo⟩ := map_new_shape gT2 rbo
    rw [ebo]; exact Or.inr (Bdd.leaf_iff.mpr (List.mem_singleton_self _))
  have semNew : ∀ s ∈ NK, ∀ o, (∃ q ∈ Q', ∃ old new, q = .tuple #[.atom s, old, new] ∧ FieldSem den new o) ↔
      s ∈ ks ∧ NewF den nt nopt md (fun o => ∃ L ∈ lines, LongM den L s o) o := fun s ms o => by
    constructor
    · rintro ⟨q, mq, old, new, rfl, hq⟩
      obtain ⟨s', ks', -, old', new', e', -, sold', -, snew'⟩ := uQ' _ mq
      obtain ⟨e₁, e₂, e₃⟩ := tuple3_inj e'
      cases Term.atom.inj e₁
      subst e₂ e₃
      have eqF : FieldSem den old = fun o => ∃ L ∈ lines, LongM den L s o := funext fun o => propext (sold' o)
      exact ⟨ks', by rw [← eqF]; exact (snew' o).mp hq⟩
    · rintro ⟨sk, ho⟩
      obtain ⟨q, mq, old, new, rfl, -, sold, -, snew⟩ := cQ s ms sk
      have eqF : FieldSem den old = fun o => ∃ L ∈ lines, LongM den L s o := funext fun o => propext (sold o)
      have hn : FieldSem den new o := (snew o).mpr (by rw [eqF]; exact ho)
      exact ⟨_, supQ' _ mq ⟨o, hn⟩, old, new, rfl, hn⟩
  have semBo : ∀ w, MSem den T2 P2 w ↔ BoxSynG den lines ks NK R nt nopt md Ds w := fun w => by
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
          rcases (lookP2 s _).mp ⟨f2, l2, this⟩ with ⟨nr, f', lf', h'⟩ | h'
          · rw [lf] at lf'; cases lf'; exact Or.inl ⟨nr, (sf _).mp h'⟩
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
          have hf : (¬R s ∧ ∃ f', mapLookup P (.atom s) = some f' ∧ FieldSem den f' (w (.atom s))) ∨
              ∃ q ∈ Q', ∃ old new, q = .tuple #[.atom s, old, new] ∧ FieldSem den new (w (.atom s)) := by
            rcases hn s ms with ⟨nr, h'⟩ | h'
            · exact Or.inl ⟨nr, f, lf, (sf _).mpr h'⟩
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
  -- The pairs of old and new types of the updates.
  have shQ : ∀ q ∈ Q', ∃ s ot oo t' o', q = .tuple #[.atom s, .tuple #[ot, oo], .tuple #[t', o']] ∧
      KeyNE den lines ks NK nt nopt md s ∧ F (fcost lines + 1) ot ∧ F (fcost lines + 1) t' ∧ (∀ x, den ot x ↔ ∃ L ∈ lines, LongM den L s (some x)) ∧
      ∀ x, den t' x ↔ NewF den nt nopt md (fun o => ∃ L ∈ lines, LongM den L s o) (some x) := by
    intro q mq
    obtain ⟨s, -, -, old, new, rfl, ⟨ot, oo, rfl, hot⟩, sold, ⟨t', o', rfl, ht'⟩, snew⟩ := uQ' q mq
    have eqF : FieldSem den (.tuple #[ot, boolAtom oo]) = fun o => ∃ L ∈ lines, LongM den L s o :=
      funext fun o => propext (sold o)
    refine ⟨s, ot, boolAtom oo, t', boolAtom o', rfl, (memQ' s).mp ⟨_, mq, _, _, rfl⟩, hot, ht', fun x => ?_,
      fun x => ?_⟩
    · rw [← sold (some x), fieldSem_mk]; simp
    · have := snew (some x)
      rw [eqF] at this
      rw [← this, fieldSem_mk]; simp
  have rKP := keyPair_eval (n + 4) Q' fun q mq => by
    obtain ⟨s, ot, oo, t', o', e, -⟩ := shQ q mq; exact ⟨_, _, _, _, _, e⟩
  have rDP := domPair_eval (n + 4) U fun u mu => by
    obtain ⟨d, o, t, e, -⟩ := dgU u mu; exact ⟨_, _, _, e⟩
  have rAp := append_list (Q'.map keyPair) (U.map domPair)
  have upsE : ∀ p ∈ Q'.map keyPair ++ U.map domPair, ∃ o n', p = .tuple #[o, n'] ∧ F (boxLvl lines) o ∧ F (boxLvl lines) n' := by
    intro p mp
    rcases List.mem_append.mp mp with mp | mp
    · obtain ⟨q, mq, rfl⟩ := List.mem_map.mp mp
      obtain ⟨s, ot, oo, t', o', rfl, -, hot, ht', -⟩ := shQ q mq
      exact ⟨ot, t', by simp [keyPair], lvl_le mono (by unfold boxLvl; omega) hot,
        lvl_le mono (by unfold boxLvl; omega) ht'⟩
    · obtain ⟨u, mu, rfl⟩ := List.mem_map.mp mp
      obtain ⟨d, o, t, rfl, -, -, ho, ht, -⟩ := dgU u mu
      exact ⟨o, t, by simp [domPair], lvl_le mono (by unfold boxLvl; omega) ho,
        lvl_le mono (by unfold boxLvl; omega) ht⟩
  -- The pairs hold what the named keys and kinds updated hold.
  have upsHas : ∀ A : Prop → Prop → Prop, (∃ p ∈ Q'.map keyPair ++ U.map domPair, ∃ o n', p = .tuple #[o, n'] ∧
      A (∃ x, den o x) (∃ x, den n' x)) ↔ UpdHas den lines ks NK nt nopt md Ds A := by
    intro A
    constructor
    · rintro ⟨p, mp, o, n', e, h⟩
      rcases List.mem_append.mp mp with mp | mp
      · obtain ⟨q, mq, rfl⟩ := List.mem_map.mp mp
        obtain ⟨s, ot, oo, t', o', rfl, hk, -, -, so, sn⟩ := shQ q mq
        simp only [keyPair, Term.tuple.injEq, List.cons.injEq, and_true, Array.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        rw [propext (exists_congr so), propext (exists_congr sn)] at h
        exact Or.inl ⟨s, hk, h⟩
      · obtain ⟨u, mu, rfl⟩ := List.mem_map.mp mp
        obtain ⟨d, o', t, rfl, md', hne, -, -, so, sn⟩ := dgU u mu
        simp only [domPair, Term.tuple.injEq, List.cons.injEq, and_true, Array.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        rw [propext (exists_congr so), propext (exists_congr sn)] at h
        exact Or.inr ⟨d, md', hne, h⟩
    · rintro (⟨s, hk, h⟩ | ⟨d, md', hne, h⟩)
      · obtain ⟨q, mq, old, new, rfl⟩ := (memQ' s).mpr hk
        obtain ⟨s', ot, oo, t', o', e, -, -, -, so, sn⟩ := shQ _ mq
        obtain ⟨e1, rfl, rfl⟩ := tuple3_inj e
        cases Term.atom.inj e1
        rw [← propext (exists_congr so), ← propext (exists_congr sn)] at h
        exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem mq), ot, t', by simp [keyPair], h⟩
      · obtain ⟨u, mu, o, t, rfl⟩ := cvU d md' hne
        obtain ⟨d', o', t', e, -, -, -, -, so, sn⟩ := dgU _ mu
        obtain ⟨e1, rfl, rfl⟩ := tuple3_inj e
        cases Term.atom.inj e1
        rw [← propext (exists_congr so), ← propext (exists_congr sn)] at h
        exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem mu), o, t, by simp [domPair], h⟩
  -- Keeping with no old or new values: unchanged.
  obtain ⟨ba, ra, sa⟩ : ∃ ba : Bool, Erlang.lists.«all/2» (D (n + 4))
      (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-10-" 1 #[])
      (Term.list (Q'.map keyPair ++ U.map domPair)) = .ok (boolAtom ba) ∧
      (ba = Bool.true ↔ ¬UpdHas den lines ks NK nt nopt md Ds (fun o n => o ∨ n)) := by
    classical
    let res : Term → Bool := fun p => decide (∃ o n', p = .tuple #[o, n'] ∧ ¬((∃ x, den o x) ∨ ∃ x, den n' x))
    refine ⟨_, all_list _ _ _ _ res _ fun p mp => ?_, ?_⟩
    · obtain ⟨o, n', rfl, ho, hn'⟩ := upsE p mp
      obtain ⟨eo, reo, seo⟩ := (lbF obT sub fT fN (boxLvl lines)).empty1 (m := n + 3) (by omega) ho
      obtain ⟨en, ren, sen⟩ := (lbF obT sub fT fN (boxLvl lines)).empty1 (m := n + 3) (by omega) hn'
      rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_box/6-fun-10-/1».pure]
      have hP : (∃ o' n'', Term.tuple #[o, n'] = .tuple #[o', n''] ∧ ¬((∃ x, den o' x) ∨ ∃ x, den n'' x)) ↔
          (eo = Bool.true ∧ en = Bool.true) := by
        constructor
        · rintro ⟨o', n'', e, h⟩
          obtain ⟨rfl, rfl⟩ : o = o' ∧ n' = n'' := by simpa using e
          exact ⟨seo.mpr fun x hx => h (Or.inl ⟨x, hx⟩), sen.mpr fun x hx => h (Or.inr ⟨x, hx⟩)⟩
        · rintro ⟨h1, h2⟩
          exact ⟨o, n', rfl, fun h => h.elim (fun ⟨x, hx⟩ => seo.mp h1 x hx) (fun ⟨x, hx⟩ => sen.mp h2 x hx)⟩
      have dec : res (.tuple #[o, n']) = (eo && en) := by
        cases h : (eo && en)
        · exact decide_eq_false fun hh => by
            have := hP.mp hh; rw [this.1, this.2] at h; cases h
        · exact decide_eq_true (hP.mpr (by cases eo <;> cases en <;> simp_all))
      rw [dec]
      cases eo <;> cases en <;>
        simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-10-/1», reo, ren, Lynx.Except.andAlso, boolAtom]
    · rw [List.all_eq_true, ← upsHas]
      constructor
      · rintro h ⟨p, mp, o, n', e, hh⟩
        obtain ⟨o', n'', e', hn⟩ := of_decide_eq_true (h p mp)
        rw [e] at e'
        obtain ⟨rfl, rfl⟩ : o = o' ∧ n' = n'' := by simpa using e'
        exact hn hh
      · intro h p mp
        apply decide_eq_true
        obtain ⟨o, n', rfl, -, -⟩ := upsE p mp
        exact ⟨o, n', rfl, fun hh => h ⟨_, mp, o, n', rfl, hh⟩⟩
  obtain ⟨bp, rbp, sbp⟩ := present_genBW (lbF obT sub fT fN (boxLvl lines)) (m := n + 1) (by omega) lines hl' nt nopt hmd
    (Q'.map keyPair ++ U.map domPair) upsE
  have present : bp = Bool.true ↔ BoxPresent den lines ks NK nt nopt md Ds := by
    rw [sbp]
    unfold BoxPresent
    have k1 := upsHas (fun o n => o ∧ ¬n)
    have k2 := upsHas (fun _ n => n)
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun hk => ⟨fun hu => (h1 hk).1 ?_, (h1 hk).2⟩, fun hk => k2.mp (h2 hk)⟩
      obtain ⟨p, mp, o, n', e, ho, hn⟩ := k1.mpr hu
      exact ⟨p, mp, o, n', e, fun x hx => hn ⟨x, hx⟩, ho⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun hk => ⟨fun ⟨p, mp, o, n', e, hn, ho⟩ => (h1 hk).1 (k1.mp ⟨p, mp, o, n', e, ho, fun ⟨x, hx⟩ => hn x hx⟩),
        (h1 hk).2⟩, fun hk => k2.mpr (h2 hk)⟩
  obtain ⟨bu, rbu, fbu, lbu, sbu⟩ := box_unsetC (lcF obT mono sub fT fN ops (i := 0) (by unfold boxGLvlBW boxLvl at hM; omega)) (m := n + 2) (by omega) ks AK Ds hD (inB hnt) snt
  obtain ⟨r, rr, hr⟩ := map_opt_diff1L obT mono sub fT fN ops (J := boxLvl lines) (by unfold boxGLvlBW at hM; omega) fbo
    (OField.mono (fun _ h => MLit.mono (fun _ h => lvl_le mono (by unfold boxLvl; omega) h) h) fbu) lbo lbu (m := n + 2)
    (by omega)
  have rTU' := rTU
  simp only [domainKinds, List.map] at rTU'
  have rAll : Erlang.lists.«map/2» (D (n + 4))
      (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-anonymous-0-" 1 #[])
      (Term.list (domainKinds.map Term.atom)) = .ok allTerm := by
    have := all_term_run _ (Or.inl rfl) (n + 3)
    rwa [usort_sorted _ kinds_sa, Lynx.Except.ok_bind] at this
  have uK := usort_sorted _ kinds_sa
  simp only [domainKinds, List.map] at rAll uK
  have rT2 : Erlang.erlang.«==/2» T allTerm = .ok (boolAtom (Term.compare (Term.fuel T allTerm) T allTerm == .eq)) :=
    eqq_val T allTerm
  have eQ := eqq_val (Term.list Q') .nil
  have eU := eqq_val (Term.list U) .nil
  have Q0 : Q' = [] ↔ ¬∃ s, KeyNE den lines ks NK nt nopt md s := by
    constructor
    · rintro e ⟨s, hs⟩
      obtain ⟨q, mq, -⟩ := (memQ' s).mpr hs
      rw [e] at mq; cases mq
    · intro h
      cases hq : Q' with
      | nil => rfl
      | cons q qs =>
        obtain ⟨s, -, -, old, new, rfl, -⟩ := uQ' q (by rw [hq]; simp)
        exact absurd ⟨s, (memQ' s).mp ⟨_, by rw [hq]; simp, old, new, rfl⟩⟩ h
  have U0 : U = [] ↔ ¬∃ d ∈ Ds, DomNE den lines nt nopt md d := by
    constructor
    · intro e h; exact (neU.mpr h) e
    · intro h; exact Classical.byContradiction fun ne => h (neU.mp ne)
  -- The run, given its result.
  have run : ∀ res, (Q' = [] ∧ U = [] → res = .map []) →
      (¬(Q' = [] ∧ U = []) → BoxSame den lines ks NK nt nopt md Ds → res = .map [(.atom "map", bdd)]) →
      (¬(Q' = [] ∧ U = []) → ¬BoxSame den lines ks NK nt nopt md Ds → ¬BoxPresent den lines ks NK nt nopt md Ds →
        res = .map [(.atom "map", bo)]) →
      (¬(Q' = [] ∧ U = []) → ¬BoxSame den lines ks NK nt nopt md Ds → BoxPresent den lines ks NK nt nopt md Ds →
        nopt = Bool.false ∧ md ≠ "keep" ∧ Ds.length ≠ 12 → .ok res = Elixir.Module.Types.Descr.«opt_difference/2» (D (n + 4))
          (.map [(.atom "map", bo)]) (.map [(.atom "map", bu)])) →
      (¬(Q' = [] ∧ U = []) → ¬BoxSame den lines ks NK nt nopt md Ds → BoxPresent den lines ks NK nt nopt md Ds →
        ¬(nopt = Bool.false ∧ md ≠ "keep" ∧ Ds.length ≠ 12) → .ok res = (do
          let a ← Elixir.Module.Types.Descr.«map_update_domains_add/3» (D (n + 4)) bo (fieldsTerm P2)
            (.tuple #[.nil, .nil])
          Elixir.Module.Types.Descr.«map_update_domains_result/1» (D (n + 4)) a)) →
      Elixir.Module.Types.Descr.«map_update_box/6» (D (n + 4)) bdd (Term.list lines) (Term.list (ks.map Term.atom))
        (Term.list (Ds.map Term.atom)) (cOp nt nopt md) (Term.list (AK.map Term.atom)) = .ok res := by
    intro res c0 cS c1 c2 c3
    have lenD : Erlang.erlang.«length/1» (Term.list (Ds.map Term.atom)) = .ok (.integer (Ds.length : Int)) := by
      simpa using length_list (Ds.map Term.atom)
    have cmpNil : ∀ l : List Term, (Term.compare ((Term.list l).fuel .nil) (Term.list l) .nil == .eq) =
        decide (l = []) := fun l => by
      cases l with
      | nil => simp [Term.list, Lynx.Term.compare_self]
      | cons x xs => rw [Lynx.Term.compare_step]; simp [Lynx.Term.Compare.compareStep]
    unfold Elixir.Module.Types.Descr.«map_update_box/6»
    simp [rX, rNK, rPQ, rQ', rTU', rKP, rDP, rAp, Lynx.Except.andAlso, Erlang.erlang.«element/2», uK, rAll, rT2,
      cmpNil, eqq_val]
    have same : BoxSame den lines ks NK nt nopt md Ds ↔ md = "keep" ∧ ba = Bool.true := by
      rw [BoxSame, sa]
    by_cases h0 : Q' = [] ∧ U = []
    · rw [c0 h0]; obtain ⟨rfl, rfl⟩ := h0; simp [boolAtom]
    have hd : (decide (Q' = []) && decide (U = [])) = Bool.false := by
      cases h : (decide (Q' = []) && decide (U = []))
      · rfl
      · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
        exact absurd h h0
    rw [hd]
    simp only [boolAtom, Bool.false_eq_true, ↓reduceIte]
    by_cases hS : BoxSame den lines ks NK nt nopt md Ds
    · rw [cS h0 hS]
      obtain ⟨rfl, rfl⟩ := same.mp hS
      simp [ra, boolAtom, Erlang.erlang.«/=/2»]
    · have ba_f : md = "keep" → ba = Bool.false := fun hk => by
        cases h : ba
        · rfl
        · exact absurd (same.mpr ⟨hk, h⟩) hS
      rcases hmd with rfl | rfl | rfl
      · simp [Erlang.erlang.«/=/2», Lynx.Except.tryWith]
        have dr : decide rep = Bool.false := decide_eq_false fun ⟨h, _⟩ => by simp at h
        rw [dr] at rP2
        simp only [boolAtom, Bool.false_eq_true, ↓reduceIte] at rP2
        by_cases e : Term.compare (Term.fuel T allTerm) T allTerm = .eq <;>
          simp only [T2, e, ↓reduceIte] at rbo <;>
          simp [e, rP2, rbo, rbp] <;> cases bp <;> simp [boolAtom, Erlang.erlang.«=:=/2»]
        all_goals first
          | exact (c1 h0 hS fun hp => by have := present.mpr hp; simp at this).symm
          | (have hp := present.mp (by simp)
             by_cases hu : nopt = Bool.false ∧ "force" ≠ "keep" ∧ Ds.length ≠ 12
             · have c2' := c2 h0 hS hp hu
               obtain ⟨rfl, hk, hL⟩ := hu
               first
                 | exact absurd rfl hk
                 | (have hL' : ¬((Ds.length : Int) = 12) := by omega
                    simpa [cOp, boolAtom, Erlang.erlang.«/=/2», lenD, hL', rbu] using c2'.symm)
             · have c3' := c3 h0 hS hp hu
               cases nopt <;> simp [cOp, boolAtom, lenD] at hu ⊢ <;>
                 first | exact c3'.symm | (have hL' : ¬((Ds.length : Int) = 12) := by omega
                                           simp [hL'] at hu) | simp [hu] <;> exact c3'.symm)
        all_goals done
      · rw [ba_f rfl] at ra
        simp [ra, boolAtom, Erlang.erlang.«/=/2», Lynx.Except.tryWith]
        have dr : decide rep = Bool.false := decide_eq_false fun ⟨h, _⟩ => by simp at h
        rw [dr] at rP2
        simp only [boolAtom, Bool.false_eq_true, ↓reduceIte] at rP2
        by_cases e : Term.compare (Term.fuel T allTerm) T allTerm = .eq <;>
          simp only [T2, e, ↓reduceIte] at rbo <;>
          simp [e, rP2, rbo, rbp] <;> cases bp <;> simp [boolAtom, Erlang.erlang.«=:=/2»]
        all_goals first
          | exact (c1 h0 hS fun hp => by have := present.mpr hp; simp at this).symm
          | (have hp := present.mp (by simp)
             by_cases hu : nopt = Bool.false ∧ "keep" ≠ "keep" ∧ Ds.length ≠ 12
             · have c2' := c2 h0 hS hp hu
               obtain ⟨rfl, hk, hL⟩ := hu
               first
                 | exact absurd rfl hk
                 | (have hL' : ¬((Ds.length : Int) = 12) := by omega
                    simpa [cOp, boolAtom, Erlang.erlang.«/=/2», lenD, hL', rbu] using c2'.symm)
             · have c3' := c3 h0 hS hp hu
               cases nopt <;> simp [cOp, boolAtom] at hu ⊢ <;>
                 first | exact c3'.symm | (have hL' : ¬((Ds.length : Int) = 12) := by omega
                                           simp [hL'] at hu) | simp [hu] <;> exact c3'.symm)
        all_goals done
      · simp [Erlang.erlang.«/=/2», Lynx.Except.tryWith]
        split
        · rename_i q₀ e₁ e₂ _
          have eQ1 : Q' = [q₀] := list_inj (e₁.trans rfl)
          have eU1 : U = [] := list_inj (e₂.trans rfl)
          have dr : decide rep = Bool.true := decide_eq_true ⟨rfl, eU1, q₀, eQ1⟩
          rw [dr] at rP2
          simp only [boolAtom, ↓reduceIte] at rP2
          by_cases e : Term.compare (Term.fuel T allTerm) T allTerm = .eq <;>
            simp only [T2, e, ↓reduceIte] at rbo <;>
            simp [e, rP2, rbo, rbp] <;> cases bp <;> simp [boolAtom, Erlang.erlang.«=:=/2»]
          all_goals first
            | exact (c1 h0 hS fun hp => by have := present.mpr hp; simp at this).symm
            | (have hp := present.mp (by simp)
               by_cases hu : nopt = Bool.false ∧ "reject" ≠ "keep" ∧ Ds.length ≠ 12
               · have c2' := c2 h0 hS hp hu
                 obtain ⟨rfl, hk, hL⟩ := hu
                 first
                   | exact absurd rfl hk
                   | (have hL' : ¬((Ds.length : Int) = 12) := by omega
                      simpa [cOp, boolAtom, Erlang.erlang.«/=/2», lenD, hL', rbu] using c2'.symm)
               · have c3' := c3 h0 hS hp hu
                 cases nopt <;> simp [cOp, boolAtom, lenD] at hu ⊢ <;>
                   first | exact c3'.symm | (have hL' : ¬((Ds.length : Int) = 12) := by omega
                                             simp [hL'] at hu) | simp [hu] <;> exact c3'.symm)
          all_goals done

        · rename_i hnot
          have dr : decide rep = Bool.false := decide_eq_false fun ⟨_, eU1, q, eQ1⟩ =>
            hnot q (by rw [eQ1]) (by rw [eU1]) rfl
          rw [dr] at rP2
          simp only [boolAtom, Bool.false_eq_true, ↓reduceIte] at rP2
          by_cases e : Term.compare (Term.fuel T allTerm) T allTerm = .eq <;>
            simp only [T2, e, ↓reduceIte] at rbo <;>
            simp [e, rP2, rbo, rbp] <;> cases bp <;> simp [boolAtom, Erlang.erlang.«=:=/2»]
          all_goals first
            | exact (c1 h0 hS fun hp => by have := present.mpr hp; simp at this).symm
            | (have hp := present.mp (by simp)
               by_cases hu : nopt = Bool.false ∧ "reject" ≠ "keep" ∧ Ds.length ≠ 12
               · have c2' := c2 h0 hS hp hu
                 obtain ⟨rfl, hk, hL⟩ := hu
                 first
                   | exact absurd rfl hk
                   | (have hL' : ¬((Ds.length : Int) = 12) := by omega
                      simpa [cOp, boolAtom, Erlang.erlang.«/=/2», lenD, hL', rbu] using c2'.symm)
               · have c3' := c3 h0 hS hp hu
                 cases nopt <;> simp [cOp, boolAtom, lenD] at hu ⊢ <;>
                   first | exact c3'.symm | (have hL' : ¬((Ds.length : Int) = 12) := by omega
                                             simp [hL'] at hu) | simp [hu] <;> exact c3'.symm)
          all_goals done
  have congr : ∀ {X : List (Term × Term)} {S S' : MW V → Prop}, MapsDL (F (boxGLvlBW lines)) Ty den X S → (∀ w, S w ↔ S' w) →
      MapsDL (F (boxGLvlBW lines)) Ty den X S' := fun h e => ⟨h.1, h.2.1, fun w => (h.2.2 w).trans (e w)⟩
  have upd : ¬(Q' = [] ∧ U = []) → ((∃ s, KeyNE den lines ks NK nt nopt md s) ∨ ∃ d ∈ Ds, DomNE den lines nt nopt md d) :=
    fun h0 => Classical.byContradiction fun h => h0 ⟨Q0.mpr fun e => h (Or.inl e), U0.mpr fun e => h (Or.inr e)⟩
  by_cases h0 : Q' = [] ∧ U = []
  · refine ⟨NK, R, .map [], run _ (fun _ => rfl) (fun h => absurd h0 h) (fun h => absurd h0 h) (fun h => absurd h0 h)
      (fun h => absurd h0 h), akNK, lnNK, orNK, hR, [], rfl, mapsDL_nil fun w hw => ?_⟩
    rcases hw.1 with h | h
    · exact (Q0.mp h0.1) h
    · exact (U0.mp h0.2) h
  have up := upd h0
  by_cases hS : BoxSame den lines ks NK nt nopt md Ds
  · refine ⟨NK, R, _, run _ (fun h => absurd h h0) (fun _ _ => rfl) (fun _ h => absurd hS h) (fun _ h => absurd hS h)
      (fun _ h => absurd hS h), akNK, lnNK, orNK, hR, _, rfl, mapsDL_field (OField.mono (fun _ h => MLit.mono (fun _ h => lvl_le mono (Nat.zero_le _) (inB h)) h) fbd) fun w => ?_⟩
    rw [sbd]
    exact ⟨fun h => ⟨up, fun _ => h, fun h' => absurd hS h'⟩, fun h => h.2.1 hS⟩
  by_cases hp : BoxPresent den lines ks NK nt nopt md Ds
  · by_cases hu : nopt = Bool.false ∧ md ≠ "keep" ∧ Ds.length ≠ 12
    · obtain ⟨X', eX, mX⟩ := mapsD_boxL (E := F (boxLvl lines + mapClimb 1 1)) (Ty := Ty) (den := den) (res := r) (S := BoxRes den lines ks AK NK R nt nopt md Ds) (by
        rcases hr with ⟨rfl, emp⟩ | ⟨c, rfl, fc, sc⟩
        · refine Or.inl ⟨rfl, fun w ⟨_, _, hq⟩ => ?_⟩
          have := emp w
          rw [(sbo w).mpr ((semBo w).mpr (hq hS).1)] at this
          cases h : denMF Ty den bu w
          · rw [h] at this; cases this
          · exact ((hq hS).2 hp).1 hu ((sbu w).mp h)
        · refine Or.inr ⟨c, rfl, fc, fun w => ?_⟩
          rw [sc, Bool.and_eq_true, Bool.not_eq_true', sbo, semBo]
          constructor
          · rintro ⟨hb, hu'⟩
            refine ⟨up, fun h => absurd h hS, fun _ => ⟨hb, fun _ => ⟨fun _ h => ?_, fun h => absurd hu h⟩⟩⟩
            rw [(sbu w).mpr h] at hu'
            simp at hu'
          · rintro ⟨-, -, hq⟩
            refine ⟨(hq hS).1, ?_⟩
            cases h : denMF Ty den bu w
            · rfl
            · exact absurd ((sbu w).mp h) (((hq hS).2 hp).1 hu))
      exact ⟨NK, R, r, run r (fun h => absurd h h0) (fun _ h => absurd h hS) (fun _ _ h => absurd hp h)
        (fun _ _ _ _ => rr.symm) (fun _ _ _ h => absurd hu h), akNK, lnNK, orNK, hR, X', eX,
        MapsDL.mono (fun h => lvl_le mono (by unfold boxGLvlBW; omega) h) mX⟩
    · rcases domains_add (n + 3) bo sP2 [] [] with ⟨rda, req⟩ | ⟨rda, nreq⟩
      · obtain ⟨X', rX', mX⟩ := domains_resultL obT mono sub fT fN ops (j := boxLvl lines) (nU := 1) (T := 2)
          (by unfold boxGLvlBW at hM; omega) (m := n + 2) (by omega) [] [bo] (by simp) (by simpa using fbo) (by simp)
          (by simp) [bo] (by simp) (by simp)
        replace mX := MapsDL.mono (E' := F (boxGLvlBW lines)) (fun h => lvl_le mono (by unfold boxGLvlBW; omega) h) mX
        refine ⟨NK, R, _, run _ (fun h => absurd h h0) (fun _ h => absurd h hS) (fun _ _ h => absurd hp h)
          (fun _ _ _ h => absurd h hu) (fun _ _ _ _ => by rw [rda]; simpa using rX'.symm), akNK, lnNK, orNK, hR, X',
          rfl, congr mX fun w => ?_⟩
        simp only [List.not_mem_nil, false_and, exists_false, false_or, List.mem_singleton, exists_eq_left]
        rw [sbo, semBo]
        exact ⟨fun hb => ⟨up, fun h => absurd h hS, fun _ => ⟨hb, fun _ => ⟨fun h => absurd h hu, fun _ =>
          msem_req_ne_none sP2 req ((semBo w).mpr hb)⟩⟩⟩, fun h => (h.2.2 hS).1⟩
      · obtain ⟨X', rX', mX⟩ := domains_resultL obT mono sub fT fN ops (j := boxLvl lines) (nU := 1) (T := 2)
          (by unfold boxGLvlBW at hM; omega) (m := n + 2) (by omega) [bo] [] (by simpa using fbo) (by simp) (by simp)
          (by simp) [bo] (by simp) (fun b mb => by simp at mb; subst mb; exact obo)
        replace mX := MapsDL.mono (E' := F (boxGLvlBW lines)) (fun h => lvl_le mono (by unfold boxGLvlBW; omega) h) mX
        refine ⟨NK, R, _, run _ (fun h => absurd h h0) (fun _ h => absurd h hS) (fun _ _ h => absurd hp h)
          (fun _ _ _ h => absurd h hu) (fun _ _ _ _ => by rw [rda]; simpa using rX'.symm), akNK, lnNK, orNK, hR, X',
          rfl, congr mX fun w => ?_⟩
        simp only [List.mem_singleton, exists_eq_left, List.not_mem_nil, false_and, exists_false, or_false]
        rw [sbo, semBo]
        exact ⟨fun ⟨hb, hn⟩ => ⟨up, fun h => absurd h hS, fun _ => ⟨hb, fun _ => ⟨fun h => absurd h hu, fun _ => hn⟩⟩⟩,
          fun ⟨_, _, hq⟩ => ⟨(hq hS).1, ((hq hS).2 hp).2 hu⟩⟩
  · refine ⟨NK, R, _, run _ (fun h => absurd h h0) (fun _ h => absurd h hS) (fun _ _ _ => rfl) (fun _ _ h => absurd h hp)
      (fun _ _ h => absurd h hp), akNK, lnNK, orNK, hR, _, rfl, mapsDL_field (OField.mono (fun _ h => MLit.mono (fun _ h => lvl_le mono (by unfold boxGLvlBW; omega) h) h) fbo) fun w => ?_⟩
    rw [sbo, semBo]
    exact ⟨fun hb => ⟨up, fun h => absurd h hS, fun _ => ⟨hb, fun h => absurd h hp⟩⟩, fun h => (h.2.2 hS).1⟩

end

end Elixir.STTDescrProofsTest.Nest

end

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_widen/3` for any constant update (`cOp nt nopt md`) over the leveled classes of a recursive group: the
phase-1 `widen_update_gen`, `widen_updates_gen`, `widen_stepP`, `widen_foldP`, `widen_tagP`, `msem_widenP`,
`widen_negsP`, `widen_line_gen` and `widen_run_gen`, with the class of each result named (the new types one level
above the lines, the widened tags and outputs two levels above, the union `wlev` levels above). -/

section
variable {Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

/-- A tag widened at kinds other than atoms holds the maps of the widened literal. -/
theorem msem_widenPBW (obT : OptBase Ty V den K) {tag r : Term} (g : TagV Ty tag) (gr : TagV Ty r) {Ds : List String}
    (hA : "atom" ∉ Ds) {P : String → V → Prop}
    (sr : ∀ kind ∈ domainKinds, ∀ x, den (tagType r kind) x ↔
      if kind ∈ Ds then den (tagType tag kind) x ∨ P kind x else den (tagType tag kind) x)
    (l : List (Term × Term)) (w : MW V) : MSem den r l w ↔ WMSemP den tag l Ds P w := by
  have atomT : ∀ o, TagSem den r "atom" o ↔ TagSem den tag "atom" o := fun o => by
    rw [tagSem_iffW obT gr, tagSem_iffW obT g]
    have := sr "atom" (by simp [domainKinds])
    simp only [hA, ↓reduceIte] at this
    simp [this]
  have domT : ∀ k o, TagSem den r (domKind k) o ↔ WTagP den tag Ds P (domKind k) o := fun k o => by
    rw [tagSem_iffW obT gr, WTagP]
    have := sr (domKind k) (domKind_mem k)
    by_cases dk : domKind k ∈ Ds
    · simp only [dk, ↓reduceIte, true_and] at this ⊢; simp [this]
    · simp only [dk, ↓reduceIte, false_and, or_false] at this ⊢; simp [this]
  constructor
  · intro h
    refine ⟨fun s => ?_, fun k i => (domT k _).mp (h.doms k i)⟩
    have := h.atoms s
    unfold FSem at this ⊢
    split at this
    · exact this
    · exact (atomT _).mp this
  · rintro ⟨ha, hd⟩
    refine ⟨fun s => ?_, fun k i => (domT k _).mpr (hd k i)⟩
    have := ha s
    unfold FSem at this ⊢
    split at this
    · exact this
    · exact (atomT _).mpr this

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

omit ob subcB in
/-- The update of one domain by `map_update_widen/3`, for any constant update: nothing when the new field is empty,
otherwise the kind, the tag's type there, and the new type. -/
theorem widen_update_genBW (h0 : 0 < M) {m : Nat} (hm : K ≤ m) {nt : Term} (hnt : B nt) (nopt : Bool)
    {md : String} (hmd : Mode md) {tag : Term} (g : TagV B tag) (d : String) :
    ∃ r, Elixir.Module.Types.Descr.«-map_update_widen/3-fun-0-/3» (D m) (cOp nt nopt md) tag (.atom d) = .ok r ∧
      ((¬UpdNE den nt nopt md tag d ∧ r = .nil) ∨
        (UpdNE den nt nopt md tag d ∧ ∃ u, r = Term.list [u] ∧ DomUpdP (F 1) den tag (NewP den nt md tag) d u)) := by
  obtain ⟨Fv, rF, hF, sF⟩ := update_field_genBW (lcF obT mono sub fT fN ops (i := 0) h0) hm (inB hnt) nopt hmd (old := .tuple #[tagType tag d, .atom "true"])
    ⟨_, Bool.true, rfl, tagType_valueP (fT 0) (fN 0) (TagV.mono (fun _ h => inB h) g) d⟩
  obtain ⟨t, o, rfl, ht⟩ := hF
  obtain ⟨b, rb, sb⟩ := field_empty_valB (lbF obT sub fT fN 1) hm ⟨t, o, rfl, ht⟩
  have o1 : ∀ x, FieldSem den (.tuple #[tagType tag d, .atom "true"]) (some x) ↔ den (tagType tag d) x := fun x => by
    rw [show (Term.atom "true") = boolAtom Bool.true from rfl, fieldSem_mk]; simp
  have o0 : FieldSem den (.tuple #[tagType tag d, .atom "true"]) none := by
    rw [show (Term.atom "true") = boolAtom Bool.true from rfl, fieldSem_mk]; simp
  have st : ∀ x, den t x ↔ NewP den nt md tag d x := fun x => by
    have := sF (some x)
    rw [fieldSem_mk, NewF] at this
    simp only [o1, o0, true_and] at this
    simp only [reduceCtorEq, false_and, Option.some.injEq, exists_eq_left', false_or] at this
    rw [this, NewP]
    grind
  have ne : (∃ o', NewF den nt nopt md (FieldSem den (.tuple #[tagType tag d, .atom "true"])) o') ↔
      UpdNE den nt nopt md tag d := by
    simp only [NewF, o1, o0, true_and, UpdNE]
    constructor
    · rintro ⟨o', h⟩
      grind
    · rintro (rfl | ⟨hf, hn⟩)
      · exact ⟨none, by simp⟩
      · have val : ∃ o', (o' = none ∧ nopt = Bool.true) ∨ ∃ x, o' = some x ∧ den nt x := by
          rcases hn with hn | ⟨x, hx⟩
          · exact ⟨none, Or.inl ⟨rfl, hn⟩⟩
          · exact ⟨some x, Or.inr ⟨x, rfl, hx⟩⟩
        obtain ⟨o', ho'⟩ := val
        exact ⟨o', by grind⟩
  have bI : b = Bool.true ↔ ¬UpdNE den nt nopt md tag d := by
    rw [sb, ← ne]
    simp only [sF, not_exists]
  have ev : Elixir.Module.Types.Descr.«-map_update_widen/3-fun-0-/3» (D m) (cOp nt nopt md) tag (.atom d) =
      .ok (if b = Bool.true then .nil else Term.list [.tuple #[.atom d, tagType tag d, t]]) := by
    rcases g with rfl | rfl | ⟨dl, rfl, dv⟩
    · simp only [tagType, ↓reduceIte] at rF ⊢
      simp [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-0-/3», rF]
      rw [rb]; cases b <;> simp [boolAtom, Term.list]
    · have tc : tagType (.atom "closed") d = .map [] := by simp [tagType]
      rw [tc] at rF ⊢
      simp [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-0-/3», rF]
      rw [rb]; cases b <;> simp [boolAtom, Term.list]
    · have fd := find_dom d dv
      have ne := fieldsTerm_ne_atom dl
      have il := is_list_fieldsTerm dl
      have gt : Elixir.Module.Types.Descr.«fields_get/3» (fieldsTerm dl) (.atom d) (.map []) =
          .ok (tagType (fieldsTerm dl) d) := by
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
        rw [rb]; cases b <;> simp [boolAtom, Term.list]
  refine ⟨_, ev, ?_⟩
  by_cases hb : b = Bool.true
  · exact Or.inl ⟨bI.mp hb, by simp [hb]⟩
  · refine Or.inr ⟨Classical.not_not.mp fun h => hb (bI.mpr h), _, by simp [hb], t, rfl, ht, st⟩

omit ob subcB in
/-- The domain updates of a line, by `lists:flatmap/2` over the domains, for any constant update: the kinds whose new
field is not empty. -/
theorem widen_updates_genBW (h0 : 0 < M) {m : Nat} (hm : K ≤ m) {nt : Term} (hnt : B nt) (nopt : Bool)
    {md : String} (hmd : Mode md) {tag : Term} (g : TagV B tag) :
    ∀ Ds : List String, ∃ (Ds' : List String) (U : List Term), Erlang.lists.«flatmap_1/2» (D (m + 1))
        (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-0-" 1 #[cOp nt nopt md, tag])
        (Term.list (Ds.map Term.atom)) = .ok (Term.list U) ∧ U.length = Ds'.length ∧
      (∀ p ∈ Ds'.zip U, DomUpdP (F 1) den tag (NewP den nt md tag) p.1 p.2) ∧
      ∀ d, d ∈ Ds' ↔ d ∈ Ds ∧ UpdNE den nt nopt md tag d
  | [] => ⟨[], [], by simp [Erlang.lists.«flatmap_1/2», Term.list], rfl, by simp, by simp⟩
  | d :: Ds => by
    obtain ⟨r, rr, hr⟩ := widen_update_genBW obT mono sub fT fN ops inB h0 hm hnt nopt hmd g d
    obtain ⟨Ds', U, rU, lU, fU, mU⟩ := widen_updates_genBW h0 hm hnt nopt hmd g Ds
    have step : ∀ r', (r' = [] ∨ ∃ u, r' = [u]) → r = Term.list r' → Erlang.lists.«flatmap_1/2» (D (m + 1))
        (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-0-" 1 #[cOp nt nopt md, tag])
        (Term.list ((d :: Ds).map Term.atom)) = .ok (Term.list (r' ++ U)) := fun r' hr' e => by
      subst e
      rw [Erlang.lists.«flatmap_1/2».eq_def]
      rcases hr' with rfl | ⟨u, rfl⟩
      · simp only [Term.list, List.map] at rU rr ⊢
        simp [Erlang.program.«Elixir.Module.Types.Descr:-map_update_widen/3-fun-0-/1».pure, rr, rU]
      · simp only [Term.list, List.map] at rU rr ⊢
        simp [Erlang.program.«Elixir.Module.Types.Descr:-map_update_widen/3-fun-0-/1».pure, rr, rU]
    rcases hr with ⟨nu, rfl⟩ | ⟨hu, u, rfl, du⟩
    · refine ⟨Ds', U, by simpa using step [] (Or.inl rfl) rfl, lU, fU, fun d' => ?_⟩
      rw [mU d']
      constructor
      · rintro ⟨m', h⟩; exact ⟨List.mem_cons_of_mem _ m', h⟩
      · rintro ⟨m', h⟩
        rcases List.mem_cons.mp m' with rfl | m'
        · exact absurd h nu
        · exact ⟨m', h⟩
    · refine ⟨d :: Ds', u :: U, by simpa using step [u] (Or.inr ⟨u, rfl⟩) rfl, by simp [lU], fun p mp => ?_, fun d' => ?_⟩
      · rcases List.mem_cons.mp mp with rfl | mp
        · exact du
        · exact fU p mp
      · rw [List.mem_cons, mU d', List.mem_cons]
        constructor
        · rintro (rfl | ⟨m', h⟩)
          · exact ⟨Or.inl rfl, hu⟩
          · exact ⟨Or.inr m', h⟩
        · rintro ⟨rfl | m', h⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨m', h⟩

theorem widen_stepPBW (h1 : 1 < M) {m : Nat} (hm : K ≤ m) {tag0 tagL acc : Term} (g0 : TagV B tag0)
    (gL : TagV B tagL) (gA : TagV (F 2) acc) {d : String} (hd : d ∈ domainKinds) {P : String → V → Prop} {nt : Term} (hnt : F 1 nt)
    (snt : ∀ x, den nt x ↔ P d x) (neg : Bool) :
    (neg = Bool.true ∧ ¬SubAt den tagL tag0 d ∧
      (D (m + 2)).pure (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg])
        #[.tuple #[.atom d, tagType tagL d, nt], acc] = .error (.throw (.atom "discard"))) ∨
    ((neg = Bool.true → SubAt den tagL tag0 d) ∧ ∃ A, (D (m + 2)).pure
        (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg])
        #[.tuple #[.atom d, tagType tagL d, nt], acc] = .ok A ∧ TagV (F 2) A ∧
      ∀ kind ∈ domainKinds, ∀ x, den (tagType A kind) x ↔
        if kind = d then den (tagType tag0 d) x ∨ P d x else den (tagType acc kind) x) := by
  have pureE : ∀ a, (D (m + 2)).pure (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2
      #[tag0, boolAtom neg]) #[.tuple #[.atom d, tagType tagL d, nt], a] =
      Elixir.Module.Types.Descr.«-map_widen_domains/3-fun-0-/4» (D (m + 1)) tag0 (boolAtom neg)
        (Term.tuple #[.atom d, tagType tagL d, nt]) a := fun a => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_widen_domains/3-fun-0-/2».pure]
  obtain ⟨sb, rsb, hsb⟩ := ob.sub (tagType_value ob.mopsE gL d) (tagType_value ob.mopsE g0 d)
  have sbI : sb = Bool.true ↔ SubAt den tagL tag0 d := ⟨hsb, fun h => by
    have := subcB (tagType_value ob.mopsE gL d) (tagType_value ob.mopsE g0 d) h (m + 1) (by omega)
    rw [rsb (m + 1) (by omega)] at this; cases sb <;> simp_all [boolAtom]⟩
  obtain ⟨c, hc, rc, sc⟩ := (lcF obT mono sub fT fN ops (i := 1) h1).opt_union [] (mono (inB (tagType_value ob.mopsE g0 d))) hnt (m := m + 1) (by omega)
  obtain ⟨A, rA, gA', sA⟩ := replace_domain_anyB (lbF obT sub fT fN 2) gA hd hc m
  by_cases bad : neg = Bool.true ∧ sb = Bool.false
  · obtain ⟨rfl, rfl⟩ := bad
    refine Or.inl ⟨rfl, fun h => absurd (sbI.mpr h) (by simp), ?_⟩
    rw [pureE, widen_dom_eval g0]
    simp [Lynx.Except.andAlso, boolAtom, rsb (m + 1) (by omega), Erlang.erlang.«not/1», Lynx.Term.isMember]
  · refine Or.inr ⟨fun hn => sbI.mp (by cases sb <;> simp_all), A, ?_, gA', fun kind mk x => ?_⟩
    · rw [pureE]
      rw [widen_dom_eval g0]
      cases neg <;> cases sb <;> simp_all [Lynx.Except.andAlso, boolAtom, rsb (m + 1) (by omega), Erlang.erlang.«not/1»,
        Lynx.Term.isMember, Elixir.Module.Types.Descr.«opt_union/2»]
    · rw [sA kind mk x]
      by_cases k : kind = d
      · subst k; simp [sc, snt]
      · simp [k]


theorem widen_foldPBW (h1 : 1 < M) {m : Nat} (hm : K ≤ m) {tag0 tagL : Term} (g0 : TagV B tag0)
    (gL : TagV B tagL) {P : String → V → Prop} (neg : Bool) :
    ∀ (Ds : List String) (U : List Term) (done : List String) (acc : Term), U.length = Ds.length →
      (∀ p ∈ Ds.zip U, DomUpdP (F 1) den tagL P p.1 p.2) → (∀ d ∈ Ds, d ∈ domainKinds) → TagV (F 2) acc →
      (∀ kind ∈ domainKinds, ∀ x, den (tagType acc kind) x ↔
        if kind ∈ done then den (tagType tag0 kind) x ∨ P kind x else den (tagType tag0 kind) x) →
      ((neg = Bool.true ∧ ∃ d ∈ Ds, ¬SubAt den tagL tag0 d) ∧ Erlang.lists.«foldl_1/3» (D (m + 2))
          (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg]) acc
          (Term.list U) = .error (.throw (.atom "discard"))) ∨
      ((neg = Bool.true → ∀ d ∈ Ds, SubAt den tagL tag0 d) ∧ ∃ r, Erlang.lists.«foldl_1/3» (D (m + 2))
          (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg]) acc
          (Term.list U) = .ok r ∧ TagV (F 2) r ∧
        ∀ kind ∈ domainKinds, ∀ x, den (tagType r kind) x ↔
          if kind ∈ done ++ Ds then den (tagType tag0 kind) x ∨ P kind x else den (tagType tag0 kind) x)
  | [], U, done, acc, lU, _, _, gA, sA => by
    obtain rfl : U = [] := List.eq_nil_of_length_eq_zero (by simpa using lU)
    exact Or.inr ⟨by simp, acc, by simp [Erlang.lists.«foldl_1/3»], gA, by simpa using sA⟩
  | d :: Ds, [], _, _, lU, _, _, _, _ => by simp at lU
  | d :: Ds, u :: U, done, acc, lU, fU, hD, gA, sA => by
    obtain ⟨nt, eu, hnt, snt⟩ := fU (d, u) (by simp)
    simp only at eu
    subst eu
    have hd := hD d (by simp)
    have fU' : ∀ p ∈ Ds.zip U, DomUpdP (F 1) den tagL P p.1 p.2 := fun p mp => fU p (by simp [mp])
    have hD' : ∀ d ∈ Ds, d ∈ domainKinds := fun d' md => hD d' (by simp [md])
    rcases widen_stepPBW obT mono sub fT fN ops inB ob subcB h1 hm g0 gL gA hd hnt snt neg with ⟨hn, hs, run⟩ | ⟨hs, A, run, gA', sA'⟩
    · refine Or.inl ⟨⟨hn, d, by simp, hs⟩, ?_⟩
      rw [Erlang.lists.«foldl_1/3».eq_def]
      simp only at run ⊢
      simp [run]
    · have sA'' : ∀ kind ∈ domainKinds, ∀ x, den (tagType A kind) x ↔
          if kind ∈ done ++ [d] then den (tagType tag0 kind) x ∨ P kind x else den (tagType tag0 kind) x := by
        intro kind mk x
        rw [sA' kind mk x]
        by_cases k : kind = d
        · subst k; simp
        · rw [sA kind mk x]; simp [k]
      rcases widen_foldPBW h1 hm g0 gL neg Ds U (done ++ [d]) A (by simpa using lU) fU' hD' gA' sA'' with
        ⟨⟨hn, d', md', hs'⟩, rr⟩ | ⟨hs', r, rr, gr, sr⟩
      · refine Or.inl ⟨⟨hn, d', by simp [md'], hs'⟩, ?_⟩
        rw [Erlang.lists.«foldl_1/3».eq_def]
        simp only at run rr ⊢
        simp [run, rr]
      · refine Or.inr ⟨fun hn d' md' => ?_, r, ?_, gr, fun kind mk x => by simpa using sr kind mk x⟩
        · rcases List.mem_cons.mp md' with rfl | md'
          · exact hs hn
          · exact hs' hn d' md'
        · rw [Erlang.lists.«foldl_1/3».eq_def]
          simp only at run rr ⊢
          simp [run, rr]


theorem widen_tagPBW (h1 : 1 < M) {m : Nat} (hm : K ≤ m) {tag0 tagL : Term} (g0 : TagV B tag0)
    (gL : TagV B tagL) {P : String → V → Prop} (neg : Bool) (Ds : List String) (U : List Term) (lU : U.length = Ds.length)
    (fU : ∀ p ∈ Ds.zip U, DomUpdP (F 1) den tagL P p.1 p.2) (hD : ∀ d ∈ Ds, d ∈ domainKinds) :
    ∃ r, Elixir.Module.Types.Descr.«map_widen_domains/3» (D (m + 2)) tag0 (Term.list U) (boolAtom neg) = .ok r ∧
      ((neg = Bool.true ∧ (∃ d ∈ Ds, ¬SubAt den tagL tag0 d) ∧ r = .atom "discard") ∨
       ((neg = Bool.true → ∀ d ∈ Ds, SubAt den tagL tag0 d) ∧ TagV (F 2) r ∧
        ∀ kind ∈ domainKinds, ∀ x, den (tagType r kind) x ↔
          if kind ∈ Ds then den (tagType tag0 kind) x ∨ P kind x else den (tagType tag0 kind) x)) := by
  -- `lists:foldl/3` from `lists:foldl_1/3`.
  have toFoldl : ∀ res, Erlang.lists.«foldl_1/3» (D (m + 2))
      (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg]) tag0 (Term.list U) =
        res → Erlang.lists.«foldl/3» (D (m + 2))
      (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg]) tag0 (Term.list U) =
        res := fun res run => by
    cases U with
    | nil =>
      have e : res = .ok tag0 := by simpa [Term.list, Erlang.lists.«foldl_1/3», pure, Except.pure] using run.symm
      subst e
      simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
    | cons x xs =>
      rw [Erlang.lists.«foldl_1/3».eq_def] at run
      simpa [Erlang.lists.«foldl/3», Lynx.Except.guard, Erlang.erlang.«is_function/2», Term.list] using run
  rcases widen_foldPBW obT mono sub fT fN ops inB ob subcB h1 hm g0 gL neg Ds U [] tag0 lU fU hD
    (TagV.mono (fun _ h => lvl_le mono (Nat.zero_le _) (inB h)) g0) (fun kind _ x => by simp) with
    ⟨⟨hn, hs⟩, rr⟩ | ⟨hs, r, rr, gr, sr⟩
  · refine ⟨.atom "discard", ?_, Or.inl ⟨hn, hs, rfl⟩⟩
    simp only [Elixir.Module.Types.Descr.«map_widen_domains/3», pure_bind, toFoldl _ rr]
    simp [Lynx.Except.tryWith, Lynx.Exception.classTerm, Lynx.Exception.reason]
  · refine ⟨r, ?_, Or.inr ⟨hs, gr, fun kind mk x => by simpa using sr kind mk x⟩⟩
    simp only [Elixir.Module.Types.Descr.«map_widen_domains/3», pure_bind, toFoldl _ rr]
    simp




/-- The fold of `map_update_widen/3` over the negations of a line: kept negations, widened, are removed; the literals
of the output are those of the input and one per negation. -/
theorem widen_negsPBW (h1 : 1 < M) {n : Nat} (hn : K ≤ n) {tagL : Term} (gL : TagV B tagL) {P : String → V → Prop}
    (Ds : List String) (hA : "atom" ∉ Ds) (U : List Term) (lU : U.length = Ds.length)
    (fU : ∀ p ∈ Ds.zip U, DomUpdP (F 1) den tagL P p.1 p.2) (hD : ∀ d ∈ Ds, d ∈ domainKinds) :
    ∀ (negs : List Term), (∀ N ∈ negs, MapLitV B N) → ∀ (out : Term), MField (F 2) out → ∀ (Us : List Term),
      OField (· ∈ Us) out →
      ∃ out', Erlang.lists.«foldl/3» (D (n + 3))
          (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-1-" 2 #[Term.list U]) out (Term.list negs) =
          .ok out' ∧ MField (F 2) out' ∧ (∃ Us' : List Term, Us'.length ≤ Us.length + negs.length ∧ OField (· ∈ Us') out') ∧
        ∀ w, denMF Ty den out' w = Bool.true ↔ denMF Ty den out w = Bool.true ∧
          ∀ N ∈ negs, KeptNeg den tagL Ds N → ¬NWideP den Ds P N w := by
  intro negs lits out fo Us oo
  obtain ⟨r, ⟨o', eo, fo', ⟨Us', lUs', oUs'⟩, so'⟩, run⟩ := foldl_rel_at (m := n + 3) "Elixir.Module.Types.Descr"
    "-map_update_widen/3-fun-1-" #[Term.list U]
    (fun pre a => ∃ o', a = o' ∧ MField (F 2) o' ∧
      (∃ Us' : List Term, Us'.length ≤ Us.length + pre.length ∧ OField (· ∈ Us') o') ∧
      ∀ w, denMF Ty den o' w = Bool.true ↔ denMF Ty den out w = Bool.true ∧
      ∀ N ∈ pre, KeptNeg den tagL Ds N → ¬NWideP den Ds P N w) negs
    (fun pre N acc mN ⟨o', ea, fo', ⟨Us₁, lUs₁, oUs₁⟩, so'⟩ => by
      subst ea
      obtain ⟨k, nt, nl, rfl, gn, snl⟩ := lits _ mN
      obtain ⟨r, rr, hr⟩ := widen_tagPBW obT mono sub fT fN ops inB ob subcB h1 (m := n) hn gn gL Bool.true Ds U lU fU hD
      replace rr : Elixir.Module.Types.Descr.«map_widen_domains/3» (D (n + 2)) nt (Term.list U) (.atom "true") = .ok r := rr
      have pureE : (D (n + 3)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-1-" 2
          #[Term.list U]) #[.tuple #[.integer k, nt, fieldsTerm nl], acc] =
          Elixir.Module.Types.Descr.«-map_update_widen/3-fun-1-/3» (D (n + 2)) (Term.list U)
            (.tuple #[.integer k, nt, fieldsTerm nl]) acc := by
        rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_widen/3-fun-1-/2».pure]
      rcases hr with ⟨-, ⟨d, md, hs⟩, rfl⟩ | ⟨hs, gr, sr⟩
      · -- Discarded: unchanged.
        refine ⟨acc, ⟨acc, rfl, fo', ⟨Us₁, by simp; omega, oUs₁⟩, fun w => ?_⟩, ?_⟩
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
        · rw [pureE]
          simp [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-1-/3», rr]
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
        refine ⟨d', ⟨d', rfl, fd, ⟨nb :: Us₁, by simp; omega, od⟩, fun w => ?_⟩, ?_⟩
        · rw [sd, Bool.and_eq_true, so', Bool.not_eq_true']
          have nw : NWideP den Ds P (.tuple #[.integer k, nt, fieldsTerm nl]) w ↔ denMF Ty den nb w = Bool.true := by
            rw [snb, msem_widenPBW obT (TagV.mono (fun _ h => sub (inB h)) gn) (TagV.mono (fun _ h => sub h) gr) hA sr]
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
        · rw [pureE]
          have ne : r ≠ .atom "discard" := by
            rcases gr with rfl | rfl | ⟨dl, rfl, -⟩
            · simp
            · simp
            · exact fieldsTerm_ne_atom dl "discard"
          simp only [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-1-/3», rr, Lynx.Except.ok_bind]
          simp [rnb, rd])
    out ⟨out, rfl, fo, ⟨Us, by simp, oo⟩, fun w => by simp⟩
  subst eo
  exact ⟨r, run, fo', ⟨Us', lUs', oUs'⟩, so'⟩


/-- A line of `map_update_widen/3`, for any constant update, over the levels: the output two levels up, with at most
`lineCost` literals. -/
theorem widen_line_genBW (h1 : 1 < M) {n : Nat} (hn : K ≤ n) {nt : Term} (hnt : B nt) (nopt : Bool)
    {md : String} (hmd : Mode md) (Ds : List String) (hA : "atom" ∉ Ds) (hD : ∀ d ∈ Ds, d ∈ domainKinds)
    {tag : Term} {l : List (Term × Term)} {negs : List Term} (hL : MLine B (.tuple #[tag, fieldsTerm l, Term.list negs]))
    (Up Un : List Term) :
    ∃ Ds' : List String, (∀ d, d ∈ Ds' ↔ d ∈ Ds ∧ UpdNE den nt nopt md tag d) ∧
      ((Ds' = [] ∧ (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-3-" 2
          #[Term.list (Ds.map Term.atom), cOp nt nopt md]) #[.tuple #[tag, fieldsTerm l, Term.list negs],
            .tuple #[Term.list Up, Term.list Un]] = .ok (.tuple #[Term.list Up, Term.list Un])) ∨
       (Ds' ≠ [] ∧ ∃ out, MField (F 2) out ∧
        (∃ Us : List Term, Us.length ≤ lineCost (.tuple #[tag, fieldsTerm l, Term.list negs]) ∧ OField (· ∈ Us) out) ∧
        (∀ w, denMF Ty den out w = Bool.true ↔
          WLineP den (.tuple #[tag, fieldsTerm l, Term.list negs]) Ds' (NewP den nt md tag) w) ∧
        (((D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-3-" 2
          #[Term.list (Ds.map Term.atom), cOp nt nopt md]) #[.tuple #[tag, fieldsTerm l, Term.list negs],
            .tuple #[Term.list Up, Term.list Un]] = .ok (.tuple #[Term.list Up, Term.list (out :: Un)]) ∧
          (¬WPres den (.tuple #[tag, fieldsTerm l, Term.list negs]) tag Ds' (NewP den nt md tag) md ∨ HasReq l)) ∨
         ((D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-3-" 2
          #[Term.list (Ds.map Term.atom), cOp nt nopt md]) #[.tuple #[tag, fieldsTerm l, Term.list negs],
            .tuple #[Term.list Up, Term.list Un]] = .ok (.tuple #[Term.list (out :: Up), Term.list Un]) ∧
          WPres den (.tuple #[tag, fieldsTerm l, Term.list negs]) tag Ds' (NewP den nt md tag) md ∧ ¬HasReq l)))) := by
  have hL' := hL
  obtain ⟨tag', l', negs', e, g, sl, lits⟩ := hL'
  obtain ⟨rfl, e₂, e₃⟩ := tuple3_inj e
  obtain rfl := fieldsTerm_inj e₂
  obtain rfl := list_inj e₃
  obtain ⟨Ds', U, rU, lU, fU, mU⟩ := widen_updates_genBW obT mono sub fT fN ops inB (by omega) (m := n + 3)
    (by omega) hnt nopt hmd g Ds
  have hD' : ∀ d ∈ Ds', d ∈ domainKinds := fun d m' => hD d ((mU d).mp m').1
  have hA' : "atom" ∉ Ds' := fun m' => hA ((mU _).mp m').1
  have pureE : ∀ a, (D (n + 5)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-3-" 2
      #[Term.list (Ds.map Term.atom), cOp nt nopt md]) #[.tuple #[tag, fieldsTerm l, Term.list negs], a] =
      Elixir.Module.Types.Descr.«-map_update_widen/3-fun-3-/4» (D (n + 4)) (Term.list (Ds.map Term.atom))
        (cOp nt nopt md) (.tuple #[tag, fieldsTerm l, Term.list negs]) a := fun a => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_widen/3-fun-3-/2».pure]
  have flat : Erlang.lists.«flatmap/2» (D (n + 4))
      (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-0-" 1 #[cOp nt nopt md, tag])
      (Term.list (Ds.map Term.atom)) = .ok (Term.list U) := by
    simpa [Erlang.lists.«flatmap/2», Erlang.erlang.«is_function/2»] using rU
  refine ⟨Ds', mU, ?_⟩
  by_cases e0 : Ds' = []
  · subst e0
    obtain rfl : U = [] := List.eq_nil_of_length_eq_zero lU
    refine Or.inl ⟨rfl, ?_⟩
    rw [pureE]
    simp [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-3-/4», flat, Term.list, Erlang.erlang.«==/2»]
  refine Or.inr ⟨e0, ?_⟩
  obtain ⟨T, rT, hT⟩ := widen_tagPBW obT mono sub fT fN ops inB ob subcB h1 (m := n + 2) (by omega) g g Bool.false Ds' U
    lU fU hD'
  rcases hT with ⟨h, -⟩ | ⟨-, gT, sT⟩
  · cases h
  replace rT : Elixir.Module.Types.Descr.«map_widen_domains/3» (D (n + 4)) tag (Term.list U) (.atom "false") = .ok T := rT
  obtain ⟨b0, rb0, fb0, ⟨k0, eb0⟩, sb0⟩ := map_new_leafW obT (E := F 2) (fun h => sub h) gT
    (FieldsV.mono (fun _ h => lvl_le mono (Nat.zero_le _) (inB h)) sl)
  obtain ⟨out, rout, fout, ⟨Us, lUs, oUs⟩, sout⟩ := widen_negsPBW obT mono sub fT fN ops inB ob subcB h1 (n := n + 1)
    (by omega) g Ds' hA' U lU fU hD' negs lits b0 fb0 [b0] (by rw [eb0]; exact ofield_leaf (by simp))
  have semOut : ∀ w, denMF Ty den out w = Bool.true ↔
      WLineP den (.tuple #[tag, fieldsTerm l, Term.list negs]) Ds' (NewP den nt md tag) w := by
    intro w
    rw [sout, sb0, msem_widenPBW obT (TagV.mono (fun _ h => sub (inB h)) g) (TagV.mono (fun _ h => sub h) gT) hA' sT]
    constructor
    · rintro ⟨h, hn'⟩; exact ⟨tag, l, negs, rfl, h, hn'⟩
    · rintro ⟨tag', l', negs', e, h, hn'⟩
      obtain ⟨rfl, e₂, e₃⟩ := tuple3_inj e
      obtain rfl := fieldsTerm_inj e₂
      obtain rfl := list_inj e₃
      exact ⟨h, hn'⟩
  have lit : ∃ Us : List Term, Us.length ≤ lineCost (.tuple #[tag, fieldsTerm l, Term.list negs]) ∧ OField (· ∈ Us) out :=
    ⟨Us, Nat.le_trans lUs (by rw [lineCost_eq]; have : [b0].length = 1 := rfl; have := Nat.zero_le (2 ^ negs.length); omega),
      oUs⟩
  -- Whether the line is among the updated maps.
  have rWP := widenPair_eval (n + 4) U fun u mu => by
    obtain ⟨d, -, mp⟩ := (zip_cover lU).1 u mu
    obtain ⟨nt', eu, -, -⟩ := fU _ mp
    exact ⟨_, _, _, eu⟩
  obtain ⟨bp, rbp, sbp⟩ := present_genBW (lbF obT sub fT fN 1) (m := n + 1) (by omega)
    [.tuple #[tag, fieldsTerm l, Term.list negs]] (by simpa using hL) nt nopt hmd (U.map domPair) fun p mp => by
      obtain ⟨u, mu, rfl⟩ := List.mem_map.mp mp
      obtain ⟨d, -, mpz⟩ := (zip_cover lU).1 u mu
      obtain ⟨nt', eu, hnt', -⟩ := fU _ mpz
      simp only at eu
      subst eu
      exact ⟨_, nt', by simp [domPair], mono (inB (tagType_value ob.mopsE g d)), hnt'⟩
  -- The pairs are the kinds' old types and new values.
  have pairsI : ∀ (A : Prop → Prop → Prop), (∃ p ∈ U.map domPair, ∃ o n', p = .tuple #[o, n'] ∧
      A (∃ x, den o x) (∃ x, den n' x)) ↔ ∃ d ∈ Ds', A (∃ y, den (tagType tag d) y) (∃ x, NewP den nt md tag d x) := by
    intro A
    constructor
    · rintro ⟨p, mp, o, n', e, h⟩
      obtain ⟨u, mu, rfl⟩ := List.mem_map.mp mp
      obtain ⟨d, md', mpz⟩ := (zip_cover lU).1 u mu
      obtain ⟨nt', eu, -, snt⟩ := fU _ mpz
      simp only at eu
      subst eu
      simp only [domPair, Term.tuple.injEq, List.cons.injEq, and_true, Array.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [propext (exists_congr snt)] at h
      exact ⟨d, md', h⟩
    · rintro ⟨d, md', h⟩
      obtain ⟨u, mu, mpz⟩ := (zip_cover lU).2 d md'
      obtain ⟨nt', eu, -, snt⟩ := fU _ mpz
      simp only at eu
      subst eu
      rw [← propext (exists_congr snt)] at h
      exact ⟨_, List.mem_map_of_mem mu, _, nt', by simp [domPair], h⟩
  have presI : bp = Bool.true ↔
      WPres den (.tuple #[tag, fieldsTerm l, Term.list negs]) tag Ds' (NewP den nt md tag) md := by
    rw [sbp, WPres]
    have k1 := pairsI (fun o n => o ∧ ¬n)
    have k2 := pairsI (fun _ n => n)
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun hk => ⟨fun hu => (h1 hk).1 ?_, (h1 hk).2 _ (List.mem_singleton_self _)⟩, fun hk => k2.mp (h2 hk)⟩
      obtain ⟨p, mp, o, n', e, ho, hn⟩ := k1.mpr hu
      exact ⟨p, mp, o, n', e, fun x hx => hn ⟨x, hx⟩, ho⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun hk => ⟨fun ⟨p, mp, o, n', e, hn, ho⟩ => (h1 hk).1 (k1.mp ⟨p, mp, o, n', e, ho, fun ⟨x, hx⟩ => hn x hx⟩),
        fun L' mL' => by simp at mL'; subst mL'; exact (h1 hk).2⟩, fun hk => k2.mpr (h2 hk)⟩
  have neU : Erlang.erlang.«==/2» (Term.list U) .nil = .ok (.atom "false") := by
    cases U with
    | nil => cases Ds' with
      | nil => exact absurd rfl e0
      | cons _ _ => simp at lU
    | cons u U' => simp [Term.list, eqq_val, boolAtom]
  refine ⟨out, fout, lit, semOut, ?_⟩
  cases bp
  · refine Or.inl ⟨?_, Or.inl fun h => by have := presI.mpr h; cases this⟩
    rw [pureE]
    simp only [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-3-/4», flat, neU, rT, rb0, rout, rWP, rbp,
      Lynx.Except.ok_bind, pure_bind]
    simp [boolAtom, Lynx.Term.isMember]
  · rcases domains_add (n + 3) out sl Up Un with ⟨ra, hr⟩ | ⟨ra, hr⟩
    · refine Or.inl ⟨?_, Or.inr hr⟩
      rw [pureE]
      simp only [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-3-/4», flat, neU, rT, rb0, rout, rWP, rbp,
        Lynx.Except.ok_bind, pure_bind]
      simp [boolAtom, Lynx.Term.isMember, ra]
    · refine Or.inr ⟨?_, presI.mp rfl, hr⟩
      rw [pureE]
      simp only [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-3-/4», flat, neU, rT, rb0, rout, rWP, rbp,
        Lynx.Except.ok_bind, pure_bind]
      simp [boolAtom, Lynx.Term.isMember, ra]

/-- `map_update_widen/3` for any constant update at kinds other than atoms, over the levels, at level `wlev lines`. -/
theorem widen_run_genBW {n : Nat} (hn : K ≤ n) {nt : Term} (hnt : B nt) (nopt : Bool)
    {md : String} (hmd : Mode md) (Ds : List String) (hA : "atom" ∉ Ds) (hD : ∀ d ∈ Ds, d ∈ domainKinds)
    (lines : List Term) (hl : ∀ L ∈ lines, MLine B L) (hM : wlev lines ≤ M) :
    ∃ R, Elixir.Module.Types.Descr.«map_update_widen/3» (D (n + 5)) (Term.list lines) (Term.list (Ds.map Term.atom))
        (cOp nt nopt md) = .ok (.map R) ∧
      MapsDL (F (wlev lines)) Ty den R (fun w => ∃ L ∈ lines, WLG den nt nopt md Ds L w) := by
  have hM' : 2 + lines.length + mapClimb (fcost lines + lines.length + 1) 1 + 1 ≤ M := hM
  obtain ⟨r, ⟨Up, Un, rfl, fUp, fUn, lUp, lUn, ⟨Us, lUs, oUs⟩, sU⟩, run⟩ := foldl_rel_at (m := n + 5)
    "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-3-" #[Term.list (Ds.map Term.atom), cOp nt nopt md]
    (fun pre a => ∃ Up Un, a = .tuple #[Term.list Up, Term.list Un] ∧ (∀ b ∈ Up, MField (F 2) b) ∧
      (∀ b ∈ Un, MField (F 2) b) ∧ Up.length ≤ pre.length ∧ Un.length ≤ pre.length ∧
      (∃ Us : List Term, Us.length ≤ fcost pre ∧ ∀ b ∈ Up, OField (· ∈ Us) b) ∧
      ∀ w, (((∃ b ∈ Up, denMF Ty den b w = Bool.true) ∧ w ≠ wNone) ∨ ∃ b ∈ Un, denMF Ty den b w = Bool.true) ↔
        ∃ L ∈ pre, WLG den nt nopt md Ds L w) lines
    (fun pre L a mL ⟨Up, Un, ea, fUp, fUn, lUp, lUn, ⟨Us, lUs, oUs⟩, sU⟩ => by
      subst ea
      obtain ⟨tag, l, negs, rfl, g, sl, lits⟩ := hl L mL
      obtain ⟨Ds', mD, h⟩ := widen_line_genBW obT mono sub fT fN ops inB ob subcB (by unfold wlev at hM; omega) hn hnt
        nopt hmd Ds hA hD (hl _ mL) Up Un
      have fc : fcost (pre ++ [.tuple #[tag, fieldsTerm l, Term.list negs]]) =
          fcost pre + lineCost (.tuple #[tag, fieldsTerm l, Term.list negs]) := by simp [fcost]
      have lp : (pre ++ [Term.tuple #[tag, fieldsTerm l, Term.list negs]]).length = pre.length + 1 := by simp
      -- The maps the new line gives.
      have wlg : ∀ w, WLG den nt nopt md Ds (.tuple #[tag, fieldsTerm l, Term.list negs]) w ↔
          Ds' ≠ [] ∧ WLineP den (.tuple #[tag, fieldsTerm l, Term.list negs]) Ds' (NewP den nt md tag) w ∧
            (WPres den (.tuple #[tag, fieldsTerm l, Term.list negs]) tag Ds' (NewP den nt md tag) md → w ≠ wNone) := by
        intro w
        constructor
        · rintro ⟨tag', l', negs', e, Ds'', mD'', ne'', hw, hp⟩
          obtain ⟨rfl, e₂, e₃⟩ := tuple3_inj e
          obtain rfl := fieldsTerm_inj e₂
          obtain rfl := list_inj e₃
          have eq : ∀ d, d ∈ Ds'' ↔ d ∈ Ds' := fun d => (mD'' d).trans (mD d).symm
          refine ⟨fun e0 => ne'' ?_, (wlineP_congr eq).mp hw, fun p => hp ((wPres_congr eq).mpr p)⟩
          cases Ds'' with
          | nil => rfl
          | cons d _ => exact absurd ((eq d).mp List.mem_cons_self) (by simp [e0])
        · rintro ⟨ne', hw, hp⟩
          exact ⟨tag, l, negs, rfl, Ds', mD, ne', hw, hp⟩
      have grow : ∀ (X : MW V → Prop), (∀ w, (((∃ b ∈ Up, denMF Ty den b w = Bool.true) ∧ w ≠ wNone) ∨
          ∃ b ∈ Un, denMF Ty den b w = Bool.true) ↔ ∃ L ∈ pre, WLG den nt nopt md Ds L w) →
          (∀ w, X w ↔ WLG den nt nopt md Ds (.tuple #[tag, fieldsTerm l, Term.list negs]) w) →
          ∀ w, ((∃ L ∈ pre, WLG den nt nopt md Ds L w) ∨ X w) ↔
            ∃ L ∈ pre ++ [.tuple #[tag, fieldsTerm l, Term.list negs]], WLG den nt nopt md Ds L w := by
        intro X _ hX w
        rw [hX]
        constructor
        · rintro (⟨L', mL', h'⟩ | h')
          · exact ⟨L', List.mem_append_left _ mL', h'⟩
          · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), h'⟩
        · rintro ⟨L', mL', h'⟩
          rcases List.mem_append.mp mL' with mL' | mL'
          · exact Or.inl ⟨L', mL', h'⟩
          · simp at mL'; subst mL'; exact Or.inr h'
      rcases h with ⟨rfl, run⟩ | ⟨ne', out, fout, ⟨UsL, lUsL, oUsL⟩, sout, ⟨run, hp⟩ | ⟨run, hp, hr⟩⟩
      · refine ⟨_, ⟨Up, Un, rfl, fUp, fUn, by omega, by omega, ⟨Us, by omega, oUs⟩, fun w => ?_⟩, run⟩
        rw [sU w, ← grow (fun _ => False) sU (fun w => by rw [wlg]; simp) w]
        simp
      · refine ⟨_, ⟨Up, out :: Un, rfl, fUp, fun b mb => ?_, by omega, by simp; omega, ⟨Us, by omega, oUs⟩,
          fun w => ?_⟩, run⟩
        · rcases List.mem_cons.mp mb with rfl | mb
          · exact fout
          · exact fUn b mb
        · rw [← grow (fun w => denMF Ty den out w = Bool.true) sU (fun w => by
            rw [wlg, sout]
            constructor
            · intro hw
              refine ⟨ne', hw, fun p => ?_⟩
              rcases hp with np | hr
              · exact absurd p np
              · obtain ⟨tag', l', negs', e, hm, -⟩ := hw
                obtain ⟨rfl, e₂, -⟩ := tuple3_inj e
                obtain rfl := fieldsTerm_inj e₂
                exact wmsemP_ne_none sl hr hm
            · rintro ⟨-, hw, -⟩; exact hw) w, ← sU w]
          simp only [List.mem_cons, exists_eq_or_imp]
          constructor
          · rintro (h | h | h)
            · exact Or.inl (Or.inl h)
            · exact Or.inr h
            · exact Or.inl (Or.inr h)
          · rintro ((h | h) | h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
            · exact Or.inr (Or.inl h)
      · refine ⟨_, ⟨out :: Up, Un, rfl, fun b mb => ?_, fUn, by simp; omega, by omega,
          ⟨Us ++ UsL, by simp; omega, fun b mb => ?_⟩, fun w => ?_⟩, run⟩
        · rcases List.mem_cons.mp mb with rfl | mb
          · exact fout
          · exact fUp b mb
        · rcases List.mem_cons.mp mb with rfl | mb
          · exact OField.mono (fun t h => List.mem_append_right _ h) oUsL
          · exact OField.mono (fun t h => List.mem_append_left _ h) (oUs b mb)
        · rw [← grow (fun w => denMF Ty den out w = Bool.true ∧ w ≠ wNone) sU (fun w => by
            rw [wlg, sout]
            constructor
            · rintro ⟨hw, nw⟩; exact ⟨ne', hw, fun _ => nw⟩
            · rintro ⟨-, hw, hn'⟩; exact ⟨hw, hn' hp⟩) w, ← sU w]
          simp only [List.mem_cons, exists_eq_or_imp]
          constructor
          · rintro (⟨h | h, nw⟩ | h)
            · exact Or.inr ⟨h, nw⟩
            · exact Or.inl (Or.inl ⟨h, nw⟩)
            · exact Or.inl (Or.inr h)
          · rintro ((h | h) | h)
            · exact Or.inl ⟨Or.inr h.1, h.2⟩
            · exact Or.inr h
            · exact Or.inl ⟨Or.inl h.1, h.2⟩)
    (.tuple #[.nil, .nil]) ⟨[], [], rfl, by simp, by simp, by simp, by simp, ⟨[], by simp, by simp⟩, fun w => by simp⟩
  obtain ⟨R, rR, mR⟩ := domains_resultL obT mono sub fT fN ops (j := 2) (nU := lines.length)
    (T := fcost lines + lines.length) hM' (m := n + 3) (by omega) Up Un fUp fUn lUp lUn Us (by omega) oUs
  refine ⟨R, ?_, mR.1, mR.2.1, fun w => (mR.2.2 w).trans (sU w)⟩
  simp [Elixir.Module.Types.Descr.«map_update_widen/3», run]
  simpa [Term.list] using rR

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The semantics of `map_update_box/6` and `map_update_widen/3` for any constant update, from the maps of a type (the
phase-1 `wlg_sem` and `box_sem_iff` with their helpers), for lines over any class with the facts of `OptBase` instead
of `LEF`, so they apply to the lines of the static map types of a recursive group. -/

section
variable {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

theorem wline_witnessPBW (ef : OptBase E V den K) {L : Term} (hL : MLine E L) {Ds : List String} (hA : "atom" ∉ Ds)
    (hD : ∀ d ∈ Ds, d ∈ domainKinds) {P : String → V → Prop} {w : MW V} (hw : WLineP den L Ds P w) (F : List MKey) :
    ∃ u, InMLine den L u ∧ (∀ s, w (.atom s) = u (.atom s)) ∧ (∀ k i, domKind k ∉ Ds → w (.dom k i) = u (.dom k i)) ∧
      ∀ k i, .dom k i ∈ F → domKind k ∈ Ds →
        (w (.dom k i) = none ∨ w (.dom k i) = u (.dom k i) ∨ ∃ x, w (.dom k i) = some x ∧ P (domKind k) x) := by
  classical
  obtain ⟨tag, l, negs, rfl, hwm, hkn⟩ := hw
  obtain ⟨tag', l', negs', e, g, sl, lits⟩ := hL
  obtain ⟨rfl, e₂, e₃⟩ := tuple3_inj e
  obtain rfl := fieldsTerm_inj e₂
  obtain rfl := list_inj e₃
  -- What escapes a dropped negation.
  let Esc : Term → Fin 11 × V → Prop := fun N p => domKind p.1 ∈ Ds ∧ den (tagType tag (domKind p.1)) p.2 ∧
    ∀ (kN : Int) (nt : Term) (nl : List (Term × Term)), N = .tuple #[.integer kN, nt, fieldsTerm nl] →
      ¬den (tagType nt (domKind p.1)) p.2
  let pick : Term → Option (Fin 11 × V) := fun N => if h : ∃ p, Esc N p then some h.choose else none
  have exDrop : ∀ N ∈ negs, ¬KeptNeg den tag Ds N → ∃ p, Esc N p := by
    intro N mN nk
    obtain ⟨kN, nt, nl, rfl, -, -⟩ := lits N mN
    have : ¬∀ d ∈ Ds, SubAt den tag nt d := fun h => nk ⟨kN, nt, nl, rfl, h⟩
    obtain ⟨d, hd⟩ := Classical.not_forall.mp this
    obtain ⟨md, hd⟩ := Classical.not_imp.mp hd
    obtain ⟨y, hy⟩ := Classical.not_forall.mp hd
    obtain ⟨hy₁, hy₂⟩ := Classical.not_imp.mp hy
    have dA : d ≠ "atom" := fun h => hA (h ▸ md)
    obtain ⟨k, rfl⟩ := domKind_of (hD _ md) dA
    refine ⟨(k, y), md, hy₁, fun kN' nt' nl' e' => ?_⟩
    obtain ⟨-, rfl, -⟩ := tuple3_inj e'
    exact hy₂
  let J := freshIdx F
  let isOld : Fin 11 → Option V → Prop := fun k o => ∃ x, o = some x ∧ den (tagType tag (domKind k)) x
  let u : MW V := fun κ => match κ with
    | .atom s => w (.atom s)
    | .dom k i => if domKind k ∈ Ds then
        (if MKey.dom k i ∈ F then (if isOld k (w (.dom k i)) then w (.dom k i) else none)
         else if J ≤ i then (match negs[i - J]? with
             | some N => (match pick N with | some p => if p.1 = k then some p.2 else none | none => none)
             | none => none)
         else none)
      else w (.dom k i)
  have pickOk : ∀ N p, pick N = some p → Esc N p := by
    intro N p hp
    simp only [pick] at hp
    split at hp
    · rename_i h; cases hp; exact h.choose_spec
    · cases hp
  have uA : ∀ s, u (.atom s) = w (.atom s) := fun s => rfl
  have uN : ∀ k i, domKind k ∉ Ds → u (.dom k i) = w (.dom k i) := fun k i h => by simp [u, h]
  have uF : ∀ k i, MKey.dom k i ∈ F → domKind k ∈ Ds →
      u (.dom k i) = if isOld k (w (.dom k i)) then w (.dom k i) else none := fun k i m h => by simp [u, h, m]
  -- Every value of the witness at a domain key is allowed by the tag.
  have allowed : ∀ k i, TagSem den tag (domKind k) (u (.dom k i)) := by
    intro k i
    rw [tagSem_iffW ef g]
    by_cases dk : domKind k ∈ Ds
    · by_cases mF : MKey.dom k i ∈ F
      · rw [uF k i mF dk]
        split
        · rename_i h; obtain ⟨x, e, hx⟩ := h; exact Or.inr ⟨x, e, hx⟩
        · exact Or.inl rfl
      · simp only [u, dk, ↓reduceIte, mF]
        split
        · cases hN : negs[i - J]? with
          | none => exact Or.inl rfl
          | some N =>
            simp only
            cases hp : pick N with
            | none => exact Or.inl rfl
            | some p =>
              simp only
              by_cases e : p.1 = k
              · obtain ⟨-, hy, -⟩ := pickOk N p hp
                rw [e] at hy
                simp only [e, ↓reduceIte]
                exact Or.inr ⟨_, rfl, hy⟩
              · simp [e]
        · exact Or.inl rfl
    · rw [uN k i dk]
      rcases hwm.2 k i with h | ⟨x, e, h | ⟨h, -⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨x, e, h⟩
      · exact absurd h dk
  refine ⟨u, ⟨tag, l, negs, rfl, ⟨fun s => by rw [uA]; exact hwm.1 s, allowed⟩, fun N mN hN => ?_⟩, fun s => (uA s).symm,
    fun k i h => (uN k i h).symm, fun k i mF dk => ?_⟩
  · obtain ⟨kN, nt, nl, rfl, gN, slN⟩ := lits N mN
    obtain ⟨kN', nt', nl', e', hm⟩ := hN
    obtain ⟨-, rfl, e₃⟩ := tuple3_inj e'
    obtain rfl := fieldsTerm_inj e₃
    by_cases kept : KeptNeg den tag Ds (.tuple #[.integer kN, nt, fieldsTerm nl])
    · -- A kept negation already excludes the line's maps on their non-updated part.
      refine hkn _ mN kept ⟨kN, nt, nl, rfl, fun s => by rw [← uA]; exact hm.atoms s, fun k i => ?_⟩
      obtain ⟨kN'', nt'', nl'', e'', sub⟩ := kept
      obtain ⟨-, rfl, -⟩ := tuple3_inj e''
      by_cases dk : domKind k ∈ Ds
      · rcases hwm.2 k i with h | ⟨x, e, h | ⟨_, h⟩⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, e, Or.inl (sub _ dk x h)⟩
        · exact Or.inr ⟨x, e, Or.inr ⟨dk, h⟩⟩
      · have := hm.doms k i
        rw [uN k i dk, tagSem_iffW ef gN] at this
        rcases this with h | ⟨x, e, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, e, Or.inl h⟩
    · -- A dropped negation misses the fresh key holding its escape value.
      obtain ⟨p, hp⟩ := exDrop _ mN kept
      have hpick : ∃ q, pick (.tuple #[.integer kN, nt, fieldsTerm nl]) = some q :=
        ⟨_, by simp only [pick, show ∃ p, Esc (.tuple #[.integer kN, nt, fieldsTerm nl]) p from ⟨p, hp⟩, ↓reduceDIte]; rfl⟩
      obtain ⟨q, hq⟩ := hpick
      obtain ⟨dq, -, nq⟩ := pickOk _ q hq
      obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp mN
      have fresh : MKey.dom q.1 (J + idx) ∉ F := freshIdx_not_mem (by omega)
      have uq : u (.dom q.1 (J + idx)) = some q.2 := by
        simp [u, dq, fresh, hidx, hq]
      have := hm.doms q.1 (J + idx)
      rw [uq, tagSem_iffW ef gN] at this
      rcases this with h | ⟨x, e, h⟩
      · cases h
      · cases e; exact nq kN nt nl rfl h
  · rw [uF k i mF dk]
    rcases hwm.2 k i with h | ⟨x, e, h | ⟨_, h⟩⟩
    · exact Or.inl h
    · right; left
      simp only [show isOld k (w (.dom k i)) from ⟨x, e, h⟩, ↓reduceIte]
    · exact Or.inr (Or.inr ⟨x, e, h⟩)


/-- A map agreeing, on every finite set of keys, with some map of a line is a map of the widened line. -/
theorem wline_of_agreePBW (ef : OptBase E V den K) {L : Term} (hL : MLine E L) {Ds : List String} {P : String → V → Prop} {w : MW V}
    (h : ∀ F, ∃ u, InMLine den L u ∧ AgreeP Ds P F w u) : WLineP den L Ds P w := by
  obtain ⟨tag, l, negs, rfl, g, sl, lits⟩ := hL
  obtain ⟨u₀, hu₀, a₀⟩ := h []
  obtain ⟨m₀, n₀⟩ := inMLine_iff.mp hu₀
  refine ⟨tag, l, negs, rfl, ⟨fun s => by rw [a₀.1 s]; exact m₀.atoms s, fun k i => ?_⟩, fun N mN kept hN => ?_⟩
  · obtain ⟨u, hu, a⟩ := h [.dom k i]
    have t := (inMLine_iff.mp hu).1.doms k i
    rw [tagSem_iffW ef g] at t
    by_cases dk : domKind k ∈ Ds
    · rcases a.2.2 k i (List.mem_singleton_self _) dk with e | e | ⟨x, e, hx⟩
      · exact Or.inl e
      · rw [e]
        rcases t with t | ⟨x, t, hx⟩
        · exact Or.inl t
        · exact Or.inr ⟨x, t, Or.inl hx⟩
      · exact Or.inr ⟨x, e, Or.inr ⟨dk, hx⟩⟩
    · rw [a.2.1 k i dk]
      rcases t with t | ⟨x, t, hx⟩
      · exact Or.inl t
      · exact Or.inr ⟨x, t, Or.inl hx⟩
  · -- `u₀` would be a map of the kept negation.
    obtain ⟨kN, nt, nl, rfl, sub⟩ := kept
    obtain ⟨kN', nt', nl', e', hw⟩ := hN
    obtain ⟨-, rfl, e₃⟩ := tuple3_inj e'
    obtain rfl := fieldsTerm_inj e₃
    obtain ⟨kN'', nt'', nl'', e'', gN, -⟩ := lits _ mN
    obtain ⟨-, rfl, -⟩ := tuple3_inj e''
    refine n₀ _ mN ⟨kN, nt, nl, rfl, fun s => by rw [← a₀.1 s]; exact hw.1 s, fun k i => ?_⟩
    rw [tagSem_iffW ef gN]
    by_cases dk : domKind k ∈ Ds
    · have t := m₀.doms k i
      rw [tagSem_iffW ef g] at t
      rcases t with t | ⟨x, t, hx⟩
      · exact Or.inl t
      · exact Or.inr ⟨x, t, sub _ dk x hx⟩
    · rw [← a₀.2.1 k i dk]
      rcases hw.2 k i with t | ⟨x, t, hx | ⟨hd, _⟩⟩
      · exact Or.inl t
      · exact Or.inr ⟨x, t, hx⟩
      · exact absurd hd dk



/-- A value of a map of a line at a key of a kind is a value of the line's tag there. -/
theorem inline_tagBW (ef : OptBase E V den K) {tag : Term} (g : TagV E tag) {l : List (Term × Term)}
    {negs : List Term} {u : MW V} (hu : InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) u) {k : Fin 11}
    {i : Nat} {x : V} (e : u (.dom k i) = some x) : den (tagType tag (domKind k)) x := by
  have t := (inMLine_iff.mp hu).1.doms k i
  rw [tagSem_iffW ef g, e] at t
  rcases t with t | ⟨y, t, hy⟩
  · cases t
  · cases t; exact hy

theorem inline_hasKindBW (ef : OptBase E V den K) {tag : Term} (g : TagV E tag) {l : List (Term × Term)}
    {negs : List Term} {u : MW V} (hu : InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) u) {d : String}
    (h : HasKind u d) : ∃ y, den (tagType tag d) y := by
  obtain ⟨k, i, rfl, ne⟩ := h
  cases e : u (.dom k i) with
  | none => exact absurd e ne
  | some x => exact ⟨x, inline_tagBW ef g hu e⟩

/-- A map of a line gives one holding a key of each kind the tag gives a value, agreeing elsewhere and on a finite
set of keys. -/
theorem line_extendBW (ef : OptBase E V den K) {tag : Term} (g : TagV E tag) {l : List (Term × Term)}
    {negs : List Term} {u : MW V} (hu : InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) u)
    (SK : Fin 11 → Prop) (hS : ∀ k, SK k → ∃ y, den (tagType tag (domKind k)) y) (F : List MKey) :
    ∃ u', InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) u' ∧ (∀ s, u' (.atom s) = u (.atom s)) ∧
      (∀ κ ∈ F, u' κ = u κ) ∧ (∀ k i, ¬SK k → u' (.dom k i) = u (.dom k i)) ∧ ∀ k, SK k → ∃ i, u' (.dom k i) ≠ none := by
  classical
  let J := freshIdx F
  let u' : MW V := fun κ => match κ with
    | .atom s => u (.atom s)
    | .dom k i => if h : SK k ∧ (∀ i', u (.dom k i') = none) ∧ i = J then some (hS k h.1).choose else u (.dom k i)
  have uD : ∀ k i, ¬(SK k ∧ (∀ i', u (.dom k i') = none) ∧ i = J) → u' (.dom k i) = u (.dom k i) := fun k i h => by
    simp only [u']; rw [dite_eq_right h]
  have uS : ∀ k i (h : SK k ∧ (∀ i', u (.dom k i') = none) ∧ i = J), u' (.dom k i) = some (hS k h.1).choose :=
    fun k i h => by simp only [u']; rw [dite_eq_left h]
  obtain ⟨m, nn⟩ := inMLine_iff.mp hu
  refine ⟨u', inMLine_iff.mpr ⟨⟨fun s => m.atoms s, fun k i => ?_⟩, fun N mN hN => ?_⟩, fun s => rfl,
    fun κ mκ => ?_, fun k i nk => uD k i (fun h => nk h.1), fun k sk => ?_⟩
  · by_cases h : SK k ∧ (∀ i', u (.dom k i') = none) ∧ i = J
    · rw [uS k i h, tagSem_iffW ef g]; exact Or.inr ⟨_, rfl, (hS k h.1).choose_spec⟩
    · rw [uD k i h]; exact m.doms k i
  · obtain ⟨kN, tN, lN, rfl, hm⟩ := hN
    refine nn _ mN ⟨kN, tN, lN, rfl, ⟨fun s => hm.atoms s, fun k i => ?_⟩⟩
    by_cases h : SK k ∧ (∀ i', u (.dom k i') = none) ∧ i = J
    · rw [h.2.1 i]; exact tagSem_none _ _
    · rw [← uD k i h]; exact hm.doms k i
  · cases κ with
    | atom s => rfl
    | dom k i => exact uD k i fun h => freshIdx_not_mem (k := k) (Nat.le_of_eq h.2.2.symm) mκ
  · by_cases ex : ∃ i, u (.dom k i) ≠ none
    · obtain ⟨i, hi⟩ := ex
      refine ⟨i, ?_⟩
      rw [uD k i fun h => hi (h.2.1 i)]; exact hi
    · have h : SK k ∧ (∀ i', u (.dom k i') = none) ∧ J = J :=
        ⟨sk, fun i' => Classical.not_not.mp fun hh => ex ⟨i', hh⟩, rfl⟩
      exact ⟨J, by rw [uS k J h]; simp⟩

/-- The maps of a line are maps of the widened line. -/
theorem inline_wlineBW (ef : OptBase E V den K) {L : Term} (hL : MLine E L) {Ds : List String}
    {P : String → V → Prop} {u : MW V} (hu : InMLine den L u) : WLineP den L Ds P u :=
  wline_of_agreePBW ef hL fun _ => ⟨u, hu, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => Or.inr (Or.inl rfl)⟩

/-- A line whose tag gives no value at the widened kinds, widened by no value, is the line. -/
theorem wline_staticBW (ef : OptBase E V den K) {tag : Term} {l : List (Term × Term)} {negs : List Term}
    (hL : MLine E (.tuple #[tag, fieldsTerm l, Term.list negs])) {Ds : List String}
    (hT : ∀ d ∈ Ds, ∀ y, ¬den (tagType tag d) y) {P : String → V → Prop} (hP : ∀ d ∈ Ds, ∀ x, ¬P d x) {w : MW V}
    (hw : WLineP den (.tuple #[tag, fieldsTerm l, Term.list negs]) Ds P w) :
    InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) w := by
  obtain ⟨tag', l', negs', e, g, sl, lits⟩ := hL
  obtain ⟨rfl, e₂, e₃⟩ := tuple3_inj e
  obtain rfl := fieldsTerm_inj e₂
  obtain rfl := list_inj e₃
  obtain ⟨tag', l', negs', e, hm, hn⟩ := hw
  obtain ⟨rfl, e₂, e₃⟩ := tuple3_inj e
  obtain rfl := fieldsTerm_inj e₂
  obtain rfl := list_inj e₃
  refine inMLine_iff.mpr ⟨⟨hm.1, fun k i => ?_⟩, fun N mN hN => ?_⟩
  · rw [tagSem_iffW ef g]
    rcases hm.2 k i with h | ⟨x, h, hx | ⟨dk, hx⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨x, h, hx⟩
    · exact absurd hx (hP _ dk x)
  · obtain ⟨kN, tN, lN, rfl, gN, -⟩ := lits N mN
    obtain ⟨kN', tN', lN', e', hm'⟩ := hN
    obtain ⟨-, rfl, e₃⟩ := tuple3_inj e'
    obtain rfl := fieldsTerm_inj e₃
    refine hn _ mN ⟨kN, tN, lN, rfl, fun d md y hy => absurd hy (hT d md y)⟩
      ⟨kN, tN, lN, rfl, fun s => hm'.atoms s, fun k i => ?_⟩
    have := hm'.doms k i
    rw [tagSem_iffW ef gN] at this
    rcases this with h | ⟨x, h, hx⟩
    · exact Or.inl h
    · exact Or.inr ⟨x, h, Or.inl hx⟩

/-- On finitely many lines, a property every finite set of keys meets on some line, antitone in the set, holds for
every finite set on one line. -/
theorem pigeon_linesBW {lines : List Term} {Q : Term → List MKey → Prop}
    (mono : ∀ L F G, Q L G → (∀ κ ∈ F, κ ∈ G) → Q L F) (h : ∀ F, ∃ L ∈ lines, Q L F) :
    ∃ L ∈ lines, ∀ F, Q L F := by
  classical
  let FL : Term → List MKey := fun L => if hr : ∃ F, ¬Q L F then hr.choose else []
  obtain ⟨L, mL, hq⟩ := h (lines.flatMap FL)
  refine ⟨L, mL, Classical.byContradiction fun nq => ?_⟩
  have hr : ∃ F, ¬Q L F := Classical.not_forall.mp nq
  have hF : FL L = hr.choose := by simp only [FL, hr, ↓reduceDIte]
  exact hr.choose_spec (mono L _ _ hq fun κ m => List.mem_flatMap.mpr ⟨L, mL, hF ▸ m⟩)




theorem updNE_iffBW {nt : Term} {nopt : Bool} (hne : nopt = Bool.true ∨ ∃ x, den nt x) {md : String} (hmd : Mode md)
    {tag : Term} {d : String} : UpdNE den nt nopt md tag d ↔ (md = "reject" → ∃ y, den (tagType tag d) y) := by
  unfold UpdNE
  rcases hmd with rfl | rfl | rfl
  · simp [hne]
  · simp
  · simp [hne]

/-- The widened lines of a type hold the maps `WRes` describes. -/
theorem wlg_semBW (ef : OptBase E V den K) {lines : List Term} (hl : ∀ L ∈ lines, MLine E L) {nt : Term} (nopt : Bool)
    (hne : nopt = Bool.true ∨ ∃ x, den nt x) {md : String} (hmd : Mode md) {Ds : List String} (hA : "atom" ∉ Ds)
    (hD : ∀ d ∈ Ds, d ∈ domainKinds) (neD : Ds ≠ []) (w : MW V) :
    (∃ L ∈ lines, WLG den nt nopt md Ds L w) ↔ WRes den (fun u => ∃ L ∈ lines, InMLine den L u) nt md Ds w := by
  classical
  constructor
  · rintro ⟨L, mL, tag, l, negs, rfl, Ds', mD, ne', hw, hp⟩
    obtain ⟨tag', l', negs', e, g, sl, lits⟩ := hl _ mL
    obtain ⟨rfl, e₂, e₃⟩ := tuple3_inj e
    obtain rfl := fieldsTerm_inj e₂
    obtain rfl := list_inj e₃
    have hD' : ∀ d ∈ Ds', d ∈ domainKinds := fun d m' => hD d ((mD d).mp m').1
    have hA' : "atom" ∉ Ds' := fun m' => hA ((mD _).mp m').1
    refine ⟨fun F => ?_, fun hnt => ⟨?_, ?_⟩⟩
    · obtain ⟨u, hu, a1, a2, a3⟩ := wline_witnessPBW ef (hl _ mL) hA' hD' hw F
      obtain ⟨u', hu', b1, bF, bS, bK⟩ := line_extendBW ef g hu
        (fun k => domKind k ∈ Ds' ∧ ∃ y, den (tagType tag (domKind k)) y) (fun _ h => h.2) F
      refine ⟨u', ⟨_, mL, hu'⟩, fun hr => ?_, fun s => (a1 s).trans (b1 s).symm, fun k i nk => ?_,
        fun k i mF dk => ?_⟩
      · obtain ⟨d, md'⟩ := List.exists_mem_of_ne_nil Ds' ne'
        obtain ⟨dD, up⟩ := (mD d).mp md'
        have tne := (updNE_iffBW hne hmd).mp up hr
        obtain ⟨k, rfl⟩ := domKind_of (hD _ dD) (fun h => hA (h ▸ dD))
        obtain ⟨i, hi⟩ := bK k ⟨md', tne⟩
        exact ⟨_, dD, k, i, rfl, hi⟩
      · have nk' : domKind k ∉ Ds' := fun m' => nk ((mD _).mp m').1
        rw [a2 k i nk', bS k i (fun h => nk' h.1)]
      · by_cases dk' : domKind k ∈ Ds'
        · rcases a3 k i mF dk' with h | h | ⟨x, h, hx⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl (h.trans (bF _ mF).symm))
          · refine Or.inr (Or.inr ⟨x, h, hx.1, ?_⟩)
            rcases hx.2 with hf | tne
            · exact Or.inl hf
            · obtain ⟨i', hi'⟩ := bK k ⟨dk', tne⟩
              exact Or.inr ⟨k, i', rfl, hi'⟩
        · exact Or.inr (Or.inl ((a2 k i dk').trans (bF _ mF).symm))
    · rintro rfl rfl
      by_cases inL : InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) wNone
      · exact ⟨_, mL, inL⟩
      obtain ⟨x, hx⟩ := hnt
      exact absurd rfl (hp ⟨fun _ => ⟨fun ⟨d, md', ⟨y, hy⟩, hn⟩ => hn ⟨x, hx, Or.inr ⟨y, hy⟩⟩, inL⟩,
        fun hk => absurd rfl hk⟩)
    · intro nk
      obtain ⟨d, md'⟩ := List.exists_mem_of_ne_nil Ds' ne'
      obtain ⟨x, hx⟩ := hnt
      refine hp ⟨fun hk => absurd hk nk, fun _ => ⟨d, md', x, hx, ?_⟩⟩
      rcases hmd with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd rfl nk
      · exact Or.inr ((updNE_iffBW hne (Or.inr (Or.inr rfl))).mp ((mD d).mp md').2 rfl)
  · rintro ⟨hs, he⟩
    by_cases special : md = "keep" ∧ (∃ x, den nt x) ∧ w = wNone
    · obtain ⟨rfl, hnt, rfl⟩ := special
      obtain ⟨L, mL, hL⟩ := (he hnt).1 rfl rfl
      obtain ⟨tag, l, negs, rfl, g, sl, lits⟩ := hl L mL
      exact ⟨_, mL, tag, l, negs, rfl, Ds, fun d => ⟨fun m' => ⟨m', Or.inl rfl⟩, fun h => h.1⟩, neD,
        inline_wlineBW ef (hl _ mL) hL, fun p => absurd hL (p.1 rfl).2⟩
    obtain ⟨L, mL, hQ⟩ := pigeon_linesBW (lines := lines)
      (Q := fun L F => ∃ u, InMLine den L u ∧ (md = "reject" → ∃ d ∈ Ds, HasKind u d) ∧
        AgreeP Ds (NewU den nt md u) F w u)
      (fun L F G ⟨u, hu, hr, a⟩ sub => ⟨u, hu, hr, a.mono sub⟩)
      (fun F => by
        obtain ⟨u, ⟨L, mL, hu⟩, hr, a⟩ := hs F
        exact ⟨L, mL, u, hu, hr, a⟩)
    obtain ⟨tag, l, negs, rfl, g, sl, lits⟩ := hl L mL
    let Ds' := Ds.filter (fun d => decide (UpdNE den nt nopt md tag d))
    have mD : ∀ d, d ∈ Ds' ↔ d ∈ Ds ∧ UpdNE den nt nopt md tag d := fun d => by simp [Ds']
    have hk : ∀ d, d ∈ Ds → d ∉ Ds' → md = "reject" ∧ ∀ y, ¬den (tagType tag d) y := fun d dD nD => by
      have : ¬UpdNE den nt nopt md tag d := fun h => nD ((mD d).mpr ⟨dD, h⟩)
      rw [updNE_iffBW hne hmd] at this
      obtain ⟨hr, hy⟩ := Classical.not_imp.mp this
      exact ⟨hr, fun y h => hy ⟨y, h⟩⟩
    have noKey : ∀ k i, domKind k ∈ Ds → domKind k ∉ Ds' → w (.dom k i) = none ∧
        ∀ u, InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) u → u (.dom k i) = none := by
      intro k i dD nD
      obtain ⟨hr, hy⟩ := hk _ dD nD
      have uN : ∀ u, InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) u → u (.dom k i) = none := by
        intro u hu
        cases e : u (.dom k i) with
        | none => rfl
        | some x => exact absurd (inline_tagBW ef g hu e) (hy x)
      refine ⟨?_, uN⟩
      obtain ⟨u, hu, -, a⟩ := hQ [.dom k i]
      rcases a.2.2 k i (List.mem_singleton_self _) dD with h | h | ⟨x, h, hx⟩
      · exact h
      · exact h.trans (uN u hu)
      · rcases hx.2 with hf | hK
        · rw [hr] at hf; simp at hf
        · obtain ⟨y, hy'⟩ := inline_hasKindBW ef g hu hK
          exact absurd hy' (hy y)
    have ne' : Ds' ≠ [] := by
      by_cases hr : md = "reject"
      · obtain ⟨u, hu, hk', -⟩ := hQ []
        obtain ⟨d, dD, hK⟩ := hk' hr
        have := inline_hasKindBW ef g hu hK
        intro e
        have m' := (mD d).mpr ⟨dD, (updNE_iffBW hne hmd).mpr fun _ => this⟩
        rw [e] at m'; cases m'
      · obtain ⟨d, dD⟩ := List.exists_mem_of_ne_nil Ds neD
        intro e
        have m' := (mD d).mpr ⟨dD, (updNE_iffBW hne hmd).mpr fun h => absurd h hr⟩
        rw [e] at m'; cases m'
    have hw : WLineP den (.tuple #[tag, fieldsTerm l, Term.list negs]) Ds' (NewP den nt md tag) w :=
      wline_of_agreePBW ef (hl _ mL) fun F => by
        obtain ⟨u, hu, -, a⟩ := hQ F
        refine ⟨u, hu, a.1, fun k i nD => ?_, fun k i mF dk => ?_⟩
        · by_cases dD : domKind k ∈ Ds
          · obtain ⟨hw, hu'⟩ := noKey k i dD nD
            rw [hw, hu' u hu]
          · exact a.2.1 k i dD
        · rcases a.2.2 k i mF ((mD _).mp dk).1 with h | h | ⟨x, h, hx⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · refine Or.inr (Or.inr ⟨x, h, hx.1, ?_⟩)
            rcases hx.2 with hf | hK
            · exact Or.inl hf
            · exact Or.inr (inline_hasKindBW ef g hu hK)
    refine ⟨_, mL, tag, l, negs, rfl, Ds', mD, ne', hw, fun p => ?_⟩
    rintro rfl
    by_cases mk : md = "keep"
    · subst mk
      by_cases hnt : ∃ x, den nt x
      · exact special ⟨rfl, hnt, rfl⟩
      · -- Deleting: no kind gets a value, so every updated kind lacks values and the line is unchanged.
        have tE : ∀ d ∈ Ds', ∀ y, ¬den (tagType tag d) y := fun d md' y hy =>
          (p.1 rfl).1 ⟨d, md', ⟨y, hy⟩, fun ⟨x, hx⟩ => hnt ⟨x, hx.1⟩⟩
        exact (p.1 rfl).2 (wline_staticBW ef (hl _ mL) tE (fun d _ x hx => hnt ⟨x, hx.1⟩) hw)
    · obtain ⟨d, -, x, hx, -⟩ := p.2 mk
      exact (he ⟨x, hx⟩).2 mk rfl


end

section
variable {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

/-- The new field of a key some map lacks, holding a value. -/
theorem newF_someBW {nt : Term} {nopt : Bool} {md : String} {Old : Option V → Prop} (h0 : Old none) (x : V) :
    NewF den nt nopt md Old (some x) ↔ den nt x ∧ (md = "force" ∨ ∃ y, Old (some y)) := by
  unfold NewF
  constructor
  · rintro (⟨ho, (⟨h, -⟩ | ⟨z, h, hz⟩)⟩ | ⟨-, (⟨rfl, (⟨h, -⟩ | ⟨z, h, hz⟩)⟩ | ⟨-, h⟩)⟩)
    · cases h
    · cases h; exact ⟨hz, Or.inr ho⟩
    · cases h
    · cases h; exact ⟨hz, Or.inl rfl⟩
    · cases h
  · rintro ⟨hx, rfl | ho⟩
    · exact Or.inr ⟨h0, Or.inl ⟨rfl, Or.inr ⟨x, rfl, hx⟩⟩⟩
    · exact Or.inl ⟨ho, Or.inr ⟨x, rfl, hx⟩⟩

/-- Whether the new field of a key some map lacks is not empty. -/
theorem newF_exBW {nt : Term} {nopt : Bool} {md : String} {Old : Option V → Prop} (h0 : Old none) :
    (∃ o, NewF den nt nopt md Old o) ↔
      md = "keep" ∨ ((md = "force" ∨ ∃ y, Old (some y)) ∧ (nopt = Bool.true ∨ ∃ x, den nt x)) := by
  unfold NewF
  constructor
  · rintro ⟨o, (⟨ho, (⟨-, hn⟩ | ⟨z, -, hz⟩)⟩ | ⟨-, (⟨rfl, (⟨-, hn⟩ | ⟨z, -, hz⟩)⟩ | ⟨hk, -⟩)⟩)⟩
    · exact Or.inr ⟨Or.inr ho, Or.inl hn⟩
    · exact Or.inr ⟨Or.inr ho, Or.inr ⟨z, hz⟩⟩
    · exact Or.inr ⟨Or.inl rfl, Or.inl hn⟩
    · exact Or.inr ⟨Or.inl rfl, Or.inr ⟨z, hz⟩⟩
    · exact Or.inl hk
  · rintro (hk | ⟨hf, hn⟩)
    · exact ⟨none, Or.inr ⟨h0, Or.inr ⟨hk, rfl⟩⟩⟩
    · have val : ∃ o, (o = none ∧ nopt = Bool.true) ∨ ∃ x, o = some x ∧ den nt x := by
        rcases hn with hn | ⟨x, hx⟩
        · exact ⟨none, Or.inl ⟨rfl, hn⟩⟩
        · exact ⟨some x, Or.inr ⟨x, rfl, hx⟩⟩
      obtain ⟨o, ho⟩ := val
      rcases hf with rfl | hy
      · exact ⟨o, Or.inr ⟨h0, Or.inl ⟨rfl, ho⟩⟩⟩
      · exact ⟨o, Or.inl ⟨hy, ho⟩⟩

section lines
variable (ef : OptBase E V den K) {lines : List Term} (hl : ∀ L ∈ lines, MLine E L ∧ ∃ w, InMLine den L w)
include ef hl

/-- Atoms no line names hold absence or what the tags of the lines allow at atoms. -/
theorem unnamed_oldBW (hne : lines ≠ []) {NK : List String} (lnNK : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ NK)
    {s : String} (ns : s ∉ NK) (o : Option V) :
    Old (fun u => ∃ L ∈ lines, InMLine den L u) (.atom s) o ↔
      o = none ∨ ∃ x, o = some x ∧ ∃ L ∈ lines, LineTag den L "atom" x := by
  have notIn : ∀ L ∈ lines, ¬LineNames L s := fun L mL h => ns (lnNK L mL s h)
  constructor
  · rintro ⟨u, ⟨L, mL, hu⟩, rfl⟩
    cases ho : u (.atom s) with
    | none => exact Or.inl rfl
    | some x =>
      refine Or.inr ⟨x, rfl, L, mL, ?_⟩
      obtain ⟨tag, l, negs, rfl, g, -, -⟩ := (hl L mL).1
      have sl : s ∉ keyStrs l := fun m => notIn _ mL ⟨tag, l, negs, rfl, Or.inl m⟩
      have := (inMLine_iff.mp hu).1.atoms s
      simp only [FSem, lookup_fresh' sl, ho] at this
      exact ⟨tag, l, negs, rfl, (tagSem_someO ef g "atom" x).mp this⟩
  · intro h
    obtain ⟨L, mL, hx⟩ : ∃ L ∈ lines, (o = none ∨ ∃ x, o = some x ∧ LineTag den L "atom" x) := by
      rcases h with rfl | ⟨x, rfl, L, mL, hL⟩
      · obtain ⟨L, mL⟩ := List.exists_mem_of_ne_nil lines hne
        exact ⟨L, mL, Or.inl rfl⟩
      · exact ⟨L, mL, Or.inr ⟨x, rfl, hL⟩⟩
    obtain ⟨⟨tag, l, negs, rfl, g, -, lits⟩, w₀, h₀⟩ := hl L mL
    have sl : s ∉ keyStrs l := fun m => notIn _ mL ⟨tag, l, negs, rfl, Or.inl m⟩
    have sn : s ∉ negStrs negs := fun m => by
      obtain ⟨N, mN, ms⟩ := List.mem_flatMap.mp m
      obtain ⟨k, t, l', rfl, -, -⟩ := lits N mN
      simp only [litStrs, domFields_fieldsTerm] at ms
      exact notIn _ mL ⟨tag, l, negs, rfl, Or.inr ⟨_, mN, k, t, l', rfl, ms⟩⟩
    have ho : TagSem den tag "atom" o := by
      rcases hx with rfl | ⟨x, rfl, tag', l', negs', e, hx⟩
      · exact tagSem_none tag "atom"
      · obtain ⟨rfl, -, -⟩ := tuple3_inj e
        exact (tagSem_someO ef g "atom" x).mpr hx
    obtain ⟨u, hu, e⟩ := line_at h₀ lits sl sn ho
    exact ⟨u, ⟨_, mL, hu⟩, e⟩

/-- Keys of kinds other than atoms hold what the tags of the lines allow at their kind. -/
theorem dom_valBW (k : Fin 11) (x : V) :
    (∃ L ∈ lines, LineTag den L (domKind k) x) ↔ KindVal (fun u => ∃ L ∈ lines, InMLine den L u) (domKind k) x := by
  constructor
  · rintro ⟨L, mL, hx⟩
    obtain ⟨u, hu, κ, hκ, e⟩ := tag_witnessO ef (hl L mL).1 (hl L mL).2 (domKind_mem k) hx []
    rcases hκ with ⟨h, -⟩ | ⟨k', j, ek, rfl⟩
    · exact absurd h (domKind_ne_atom k)
    · exact ⟨u, k', j, ⟨L, mL, hu⟩, ek.symm, e⟩
  · rintro ⟨u, k', j, ⟨L, mL, hu⟩, ek, e⟩
    obtain rfl : k' = k := domKind_inj ek
    obtain ⟨tag, l, negs, rfl, g, -, -⟩ := (hl L mL).1
    have := (inMLine_iff.mp hu).1.doms k' j
    rw [e] at this
    exact ⟨_, mL, tag, l, negs, rfl, (tagSem_someO ef g _ x).mp this⟩

/-- The kinds other than atoms whose keys the maps hold are those some line's tag allows. -/
theorem kind_held_neBW {d : String} (hd : d ∈ domainKinds) (da : d ≠ "atom") :
    KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d ↔ ∃ L ∈ lines, ∃ y, LineTag den L d y := by
  obtain ⟨k, rfl⟩ := domKind_of hd da
  constructor
  · intro h
    obtain ⟨u, hu, k', i, ek, hi⟩ := h.2 da
    cases e : u (.dom k' i) with
    | none => exact absurd e hi
    | some x =>
      obtain rfl : k' = k := domKind_inj ek
      obtain ⟨L, mL, hL⟩ := (dom_valBW ef hl k' x).mpr ⟨u, k', i, hu, rfl, e⟩
      exact ⟨L, mL, x, hL⟩
  · rintro ⟨L, mL, y, hy⟩
    obtain ⟨u, k', j, hu, ek, e⟩ := (dom_valBW ef hl k y).mp ⟨L, mL, hy⟩
    exact ⟨fun h => absurd h da, fun _ => ⟨u, hu, k', j, ek, by rw [e]; simp⟩⟩

/-- The maps hold atom keys outside every finite set when some line's tag allows atoms. -/
theorem atoms_infBW (hne : lines ≠ []) {NK : List String} (lnNK : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ NK) :
    AtomsInf (fun u => ∃ L ∈ lines, InMLine den L u) ↔ ∃ L ∈ lines, ∃ x, LineTag den L "atom" x := by
  constructor
  · intro h
    obtain ⟨u, hu, s, ns, hs⟩ := h NK
    cases e : u (.atom s) with
    | none => exact absurd e hs
    | some x =>
      rcases (unnamed_oldBW ef hl hne lnNK ns (some x)).mp ⟨u, hu, e⟩ with h | ⟨y, h, L, mL, hy⟩
      · cases h
      · obtain rfl : x = y := Option.some.inj h
        exact ⟨L, mL, x, hy⟩
  · rintro ⟨L, mL, x, hx⟩ F
    obtain ⟨s, hs⟩ := fresh_str (F ++ NK)
    obtain ⟨u, hu, e⟩ := (unnamed_oldBW ef hl hne lnNK (fun m => hs (List.mem_append_right _ m)) (some x)).mpr
      (Or.inr ⟨x, rfl, L, mL, hx⟩)
    exact ⟨u, hu, s, fun m => hs (List.mem_append_left _ m), by rw [e]; simp⟩

/-- The kinds whose keys the maps hold are those some line's tag allows. -/
theorem kind_heldBW (hne : lines ≠ []) {NK : List String} (lnNK : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ NK)
    {d : String} (hd : d ∈ domainKinds) :
    KindHeld (fun u => ∃ L ∈ lines, InMLine den L u) d ↔ ∃ L ∈ lines, ∃ y, LineTag den L d y := by
  by_cases da : d = "atom"
  · subst da
    rw [← atoms_infBW ef hl hne lnNK]
    exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun h' => absurd rfl h'⟩⟩
  · obtain ⟨k, rfl⟩ := domKind_of hd da
    constructor
    · intro h
      obtain ⟨u, hu, k', i, ek, hi⟩ := h.2 da
      cases e : u (.dom k' i) with
      | none => exact absurd e hi
      | some x =>
        obtain rfl : k' = k := domKind_inj ek
        obtain ⟨L, mL, hL⟩ := (dom_valBW ef hl k' x).mpr ⟨u, k', i, hu, rfl, e⟩
        exact ⟨L, mL, x, hL⟩
    · rintro ⟨L, mL, y, hy⟩
      obtain ⟨u, k', j, hu, ek, e⟩ := (dom_valBW ef hl k y).mp ⟨L, mL, hy⟩
      exact ⟨fun h => absurd h da, fun _ => ⟨u, hu, k', j, ek, by rw [e]; simp⟩⟩

/-- `BoxRes` on the lines of a type is `BoxSem` on its maps. -/
theorem box_sem_iffBW (hne : lines ≠ []) {nt : Term} {nopt : Bool} {md : String}
    (S ks AK NK Ds : List String) (hD : ∀ d ∈ Ds, d ∈ domainKinds) (hks : ∀ s ∈ ks, s ∉ S)
    (hAK : ∀ s, s ∈ AK ↔ s ∈ ks ∨ s ∈ S) (akNK : ∀ s ∈ AK, s ∈ NK)
    (lnNK : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ NK) (orNK : ∀ s ∈ NK, s ∈ AK ∨ ∃ L ∈ lines, LineNames L s)
    (lnKS : ∀ L ∈ lines, ∀ s, LineNames L s → s ∈ S ∨ s ∈ ks)
    (hAt : "atom" ∈ Ds ∨ (md = "reject" ∧ ∀ L ∈ lines, ∀ x, ¬LineTag den L "atom" x))
    (hlen : Ds.length = 12 ↔ ∀ d ∈ domainKinds, d ∈ Ds)
    {R : String → Prop} (hR : ∀ s, R s ↔ md = "reject" ∧ (∀ d ∈ Ds, ¬DomNE den lines nt nopt md d) ∧
      KeyNE den lines ks NK nt nopt md s ∧ ∀ s', KeyNE den lines ks NK nt nopt md s' → s' = s) (w : MW V) :
    BoxRes den lines ks AK NK R nt nopt md Ds w ↔
      BoxSem den (fun u => ∃ L ∈ lines, InMLine den L u) S nt nopt md Ds w := by
  classical
  let M : MW V → Prop := fun u => ∃ L ∈ lines, InMLine den L u
  have named : ∀ s o, (∃ L ∈ lines, LongM den L s o) ↔ Old M (.atom s) o := fun s o =>
    ⟨fun ⟨L, mL, u, hu, e⟩ => ⟨u, ⟨L, mL, hu⟩, e⟩, fun ⟨u, ⟨L, mL, hu⟩, e⟩ => ⟨L, mL, u, hu, e⟩⟩
  have eOld : ∀ s, (fun o => ∃ L ∈ lines, LongM den L s o) = Old M (.atom s) := fun s =>
    funext fun o => propext (named s o)
  have eSome : ∀ s, (∃ x, ∃ L ∈ lines, LongM den L s (some x)) = ∃ x, Old M (.atom s) (some x) := fun s =>
    propext (exists_congr fun x => named s (some x))
  have ksS : ∀ s ∈ NK, (s ∈ ks ↔ s ∉ S) := fun s ms => ⟨hks s, fun nS => by
    rcases orNK s ms with h | ⟨L, mL, hL⟩
    · exact ((hAK s).mp h).resolve_right nS
    · exact (lnKS L mL s hL).resolve_left nS⟩
  have SNK : ∀ s ∈ S, s ∈ NK := fun s m => akNK s ((hAK s).mpr (Or.inr m))
  have kh : ∀ d ∈ domainKinds, KindHeld M d ↔ ∃ L ∈ lines, ∃ y, LineTag den L d y :=
    fun d hd => kind_heldBW ef hl hne lnNK hd
  have newDom : ∀ d ∈ domainKinds, ∀ x, NewDom den lines nt md d x ↔ NewDomS den M nt md d x := by
    intro d hd x; simp only [NewDom, NewDomS, kh d hd]
  have domNE : ∀ d ∈ domainKinds, DomNE den lines nt nopt md d ↔ DomNES den M nt nopt md d := by
    intro d hd; simp only [DomNE, DomNES, kh d hd]
  have atomK : "atom" ∈ domainKinds := by simp [domainKinds]
  -- Atoms no line names.
  have un0 : ∀ s, s ∉ NK → Old M (.atom s) none := fun s ns =>
    (unnamed_oldBW ef hl hne lnNK ns none).mpr (Or.inl rfl)
  have unNE : ∀ s, s ∉ NK → ((∃ x, Old M (.atom s) (some x)) ↔ ∃ L ∈ lines, ∃ x, LineTag den L "atom" x) := by
    intro s ns
    constructor
    · rintro ⟨x, h⟩
      rcases (unnamed_oldBW ef hl hne lnNK ns (some x)).mp h with h | ⟨y, h, L, mL, hy⟩
      · cases h
      · exact ⟨L, mL, y, hy⟩
    · rintro ⟨L, mL, x, hx⟩
      exact ⟨x, (unnamed_oldBW ef hl hne lnNK ns (some x)).mpr (Or.inr ⟨x, rfl, L, mL, hx⟩)⟩
  have unNew : ∀ s, s ∉ NK → ∀ x, NewF den nt nopt md (Old M (.atom s)) (some x) ↔ NewDom den lines nt md "atom" x := by
    intro s ns x
    rw [newF_someBW (un0 s ns), NewDom, unNE s ns]
  have unNewE : ∀ s, s ∉ NK → (∃ x, NewF den nt nopt md (Old M (.atom s)) (some x)) = ∃ x, NewDom den lines nt md "atom" x :=
    fun s ns => propext (exists_congr (unNew s ns))
  have unKey : ∀ s, s ∉ NK → (KeyNES den M S nt nopt md s ↔ "atom" ∈ Ds ∧ DomNE den lines nt nopt md "atom") := by
    intro s ns
    have nS : s ∉ S := fun m => ns (SNK s m)
    rw [KeyNES, newF_exBW (un0 s ns), unNE s ns]
    constructor
    · rintro ⟨-, h⟩
      refine ⟨?_, h⟩
      rcases hAt with h' | ⟨hr, nt'⟩
      · exact h'
      · exfalso
        rcases h with h | ⟨h | ⟨L, mL, y, hy⟩, -⟩
        · rw [hr] at h; simp at h
        · rw [hr] at h; simp at h
        · exact nt' L mL y hy
    · rintro ⟨-, h⟩
      exact ⟨nS, h⟩
  have nameKey : ∀ s ∈ NK, (KeyNE den lines ks NK nt nopt md s ↔ KeyNES den M S nt nopt md s) := by
    intro s ms
    rw [KeyNE, KeyNES, eOld s, ksS s ms]
    simp [ms]
  have two : ∃ s₁ s₂, s₁ ∉ NK ∧ s₂ ∉ NK ∧ s₁ ≠ s₂ := by
    obtain ⟨s₁, h₁⟩ := fresh_str NK
    obtain ⟨s₂, h₂⟩ := fresh_str (s₁ :: NK)
    exact ⟨s₁, s₂, h₁, fun m => h₂ (List.mem_cons_of_mem _ m), fun e => h₂ (e ▸ List.mem_cons_self)⟩
  have swapE : (∃ x, ∃ L ∈ lines, LineTag den L "atom" x) = (∃ L ∈ lines, ∃ x, LineTag den L "atom" x) :=
    propext ⟨fun ⟨x, L, mL, h⟩ => ⟨L, mL, x, h⟩, fun ⟨L, mL, x, h⟩ => ⟨x, L, mL, h⟩⟩
  -- The updated keys and kinds.
  have updHas : ∀ A, UpdHas den lines ks NK nt nopt md Ds A ↔ UpdHasS den M S nt nopt md Ds A := by
    intro A
    constructor
    · rintro (⟨s, hk, h⟩ | ⟨d, md', hne', h⟩)
      · rw [eSome s, eOld s] at h
        exact Or.inl ⟨s, (nameKey s hk.1).mp hk, h⟩
      · by_cases da : d = "atom"
        · subst da
          obtain ⟨s, ns⟩ := fresh_str NK
          rw [swapE, ← propext (unNE s ns), ← unNewE s ns] at h
          exact Or.inl ⟨s, (unKey s ns).mpr ⟨md', hne'⟩, h⟩
        · obtain ⟨k, rfl⟩ := domKind_of (hD _ md') da
          rw [propext (exists_congr (dom_valBW ef hl k)), propext (exists_congr (newDom _ (domKind_mem k)))] at h
          exact Or.inr ⟨_, md', da, (domNE _ (domKind_mem k)).mp hne', h⟩
    · rintro (⟨s, hk, h⟩ | ⟨d, md', da, hne', h⟩)
      · by_cases ms : s ∈ NK
        · rw [← eSome s, ← eOld s] at h
          exact Or.inl ⟨s, (nameKey s ms).mpr hk, h⟩
        · obtain ⟨ha, hd⟩ := (unKey s ms).mp hk
          rw [propext (unNE s ms), unNewE s ms, ← swapE] at h
          exact Or.inr ⟨"atom", ha, hd, h⟩
      · obtain ⟨k, rfl⟩ := domKind_of (hD _ md') da
        rw [← propext (exists_congr (dom_valBW ef hl k)), ← propext (exists_congr (newDom _ (domKind_mem k)))] at h
        exact Or.inr ⟨_, md', (domNE _ (domKind_mem k)).mpr hne', h⟩
  -- Replacing.
  have noA : ∀ {s}, RS den M S nt nopt md Ds s → ¬("atom" ∈ Ds ∧ DomNE den lines nt nopt md "atom") := by
    rintro s ⟨-, -, -, uq⟩ h
    obtain ⟨s₁, s₂, n₁, n₂, ne⟩ := two
    exact ne ((uq s₁ ((unKey s₁ n₁).mpr h)).trans (uq s₂ ((unKey s₂ n₂).mpr h)).symm)
  have rIff : ∀ s, R s ↔ RS den M S nt nopt md Ds s := by
    intro s
    rw [hR]
    constructor
    · rintro ⟨hr, nd, hk, uq⟩
      refine ⟨hr, fun d md' _ h => nd d md' ((domNE d (hD d md')).mpr h), (nameKey s hk.1).mp hk, fun s' hk' => ?_⟩
      by_cases ms' : s' ∈ NK
      · exact uq s' ((nameKey s' ms').mpr hk')
      · obtain ⟨ha, hd⟩ := (unKey s' ms').mp hk'
        exact absurd hd (nd _ ha)
    · intro h
      have nA := noA h
      obtain ⟨hr, nd, hk, uq⟩ := h
      have ms : s ∈ NK := Classical.byContradiction fun ns => nA ((unKey s ns).mp hk)
      refine ⟨hr, fun d md' hd => ?_, (nameKey s ms).mpr hk, fun s' hk' => uq s' ((nameKey s' hk'.1).mp hk')⟩
      by_cases da : d = "atom"
      · subst da; exact nA ⟨md', hd⟩
      · exact nd d md' da ((domNE d (hD d md')).mp hd)
  have unR : ∀ s, s ∉ NK → ¬RS den M S nt nopt md Ds s := fun s ns h =>
    noA h ((unKey s ns).mp h.2.2.1)
  have atomIn : ∀ x, NewDom den lines nt md "atom" x → "atom" ∈ Ds := fun x hx => by
    rcases hAt with h | ⟨hr, nt'⟩
    · exact h
    · exfalso
      rcases hx.2 with h | ⟨L, mL, y, hy⟩
      · rw [hr] at h; simp at h
      · exact nt' L mL y hy
  -- The box.
  have syn : BoxSynG den lines ks NK R nt nopt md Ds w ↔ SynS den M S nt nopt md Ds w := by
    constructor
    · rintro ⟨hn, hu, hd⟩
      refine ⟨fun s => ?_, fun k i => ?_⟩
      · by_cases ms : s ∈ NK
        · by_cases sS : s ∈ S
          · refine Or.inl ⟨sS, ?_⟩
            rcases hn s ms with ⟨-, h⟩ | ⟨sk, -⟩
            · exact (named s _).mp h
            · exact absurd sS (hks s sk)
          · refine Or.inr ⟨sS, ?_⟩
            rcases hn s ms with ⟨nr, h⟩ | ⟨-, h⟩
            · exact Or.inl ⟨fun h' => nr ((rIff s).mpr h'), (named s _).mp h⟩
            · rw [eOld s] at h; exact Or.inr h
        · have sS : s ∉ S := fun m => ms (SNK s m)
          refine Or.inr ⟨sS, ?_⟩
          rcases hu s ms with h | ⟨x, h, hx | ⟨-, hx⟩⟩
          · exact Or.inl ⟨unR s ms, by rw [h]; exact un0 s ms⟩
          · exact Or.inl ⟨unR s ms, (unnamed_oldBW ef hl hne lnNK ms _).mpr (Or.inr ⟨x, h, hx⟩)⟩
          · rw [h]; exact Or.inr ((unNew s ms x).mpr hx)
      · rcases hd k i with h | ⟨x, h, hx | ⟨dk, hx⟩⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, h, Or.inl ((dom_valBW ef hl k x).mp hx)⟩
        · exact Or.inr ⟨x, h, Or.inr ⟨dk, (newDom _ (domKind_mem k) x).mp hx⟩⟩
    · rintro ⟨ha, hd⟩
      refine ⟨fun s ms => ?_, fun s ms => ?_, fun k i => ?_⟩
      · rcases ha s with ⟨sS, h⟩ | ⟨sS, ⟨nr, h⟩ | h⟩
        · refine Or.inl ⟨fun hr => ?_, (named s _).mpr h⟩
          obtain ⟨-, -, hk, -⟩ := (hR s).mp hr
          exact hks s hk.2.1 sS
        · exact Or.inl ⟨fun hr => nr ((rIff s).mp hr), (named s _).mpr h⟩
        · refine Or.inr ⟨(ksS s ms).mpr sS, ?_⟩
          rw [eOld s]; exact h
      · rcases ha s with ⟨sS, -⟩ | ⟨-, ⟨-, h⟩ | h⟩
        · exact absurd (SNK s sS) ms
        · rcases (unnamed_oldBW ef hl hne lnNK ms _).mp h with h' | ⟨x, h', hx⟩
          · exact Or.inl h'
          · exact Or.inr ⟨x, h', Or.inl hx⟩
        · cases e : w (.atom s) with
          | none => exact Or.inl rfl
          | some x =>
            rw [e] at h
            have hx := (unNew s ms x).mp h
            exact Or.inr ⟨x, rfl, Or.inr ⟨atomIn x hx, hx⟩⟩
      · rcases hd k i with h | ⟨x, h, hx | ⟨dk, hx⟩⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, h, Or.inl ((dom_valBW ef hl k x).mpr hx)⟩
        · exact Or.inr ⟨x, h, Or.inr ⟨dk, (newDom _ (domKind_mem k) x).mpr hx⟩⟩
  have unset : SynS den M S nt nopt md Ds w → (UnsetSemD den ks AK Ds nt w ↔ UnsetS den S Ds nt w) := by
    intro hs
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun s sS => ?_, h2⟩
      by_cases sk : s ∈ ks
      · exact h1 s (Or.inl sk)
      have sAK : s ∉ AK := fun m => ((hAK s).mp m).elim sk sS
      by_cases ha : "atom" ∈ Ds
      · exact h1 s (Or.inr ⟨ha, sk, sAK⟩)
      have ms : s ∉ NK := fun ms => sk ((ksS s ms).mpr sS)
      obtain ⟨hr, nt'⟩ := hAt.resolve_left ha
      rcases hs.1 s with ⟨sS', -⟩ | ⟨-, ⟨-, h⟩ | h⟩
      · exact absurd sS' sS
      · rcases (unnamed_oldBW ef hl hne lnNK ms _).mp h with h' | ⟨x, -, L, mL, hx⟩
        · exact Or.inl h'
        · exact absurd hx (nt' L mL x)
      · cases e : w (.atom s) with
        | none => exact Or.inl rfl
        | some x =>
          rw [e] at h
          exact absurd (atomIn x ((unNew s ms x).mp h)) ha
    · rintro ⟨h1, h2⟩
      refine ⟨fun s hs' => ?_, h2⟩
      rcases hs' with sk | ⟨-, -, sAK⟩
      · exact h1 s (hks s sk)
      · exact h1 s fun m => sAK ((hAK s).mpr (Or.inr m))
  have eM : (∀ L ∈ lines, ¬InMLine den L wNone) ↔ ¬M wNone :=
    ⟨fun h ⟨L, mL, hL⟩ => h L mL hL, fun h L mL hL => h ⟨L, mL, hL⟩⟩
  have present : BoxPresent den lines ks NK nt nopt md Ds ↔ PresentS den M S nt nopt md Ds := by
    unfold BoxPresent PresentS
    rw [updHas, updHas, eM]
  have same : BoxSame den lines ks NK nt nopt md Ds ↔ SameS den M S nt nopt md Ds := by
    unfold BoxSame SameS
    rw [updHas]
  have pre : ((∃ s, KeyNE den lines ks NK nt nopt md s) ∨ ∃ d ∈ Ds, DomNE den lines nt nopt md d) ↔
      UpdHasS den M S nt nopt md Ds (fun _ _ => True) := by
    rw [← updHas]
    simp [UpdHas]
  have hlen' : (Ds.length ≠ 12) ↔ ¬∀ d ∈ domainKinds, d ∈ Ds := not_congr hlen
  unfold BoxRes BoxSem
  rw [pre, same, present, hlen']
  constructor
  · rintro ⟨hp, hs, hn⟩
    refine ⟨hp, hs, fun ns => ?_⟩
    obtain ⟨hb, hq⟩ := hn ns
    have hb' := syn.mp hb
    exact ⟨hb', fun hpr => ⟨fun hc hu => (hq hpr).1 hc ((unset hb').mpr hu), (hq hpr).2⟩⟩
  · rintro ⟨hp, hs, hn⟩
    refine ⟨hp, hs, fun ns => ?_⟩
    obtain ⟨hb, hq⟩ := hn ns
    exact ⟨syn.mpr hb, fun hpr => ⟨fun hc hu => (hq hpr).1 hc ((unset hb).mp hu), (hq hpr).2⟩⟩

end lines

end

end Elixir.STTDescrProofsTest.Nest
