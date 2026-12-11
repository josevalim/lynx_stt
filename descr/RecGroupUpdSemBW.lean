module

public import Erlang.program
public import RecGroupDPutE

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_update_box/6` for any constant update (`cOp nt nopt md`: keeping, rejecting, forcing or deleting) over the
leveled classes of a recursive group: the phase-1 `box_domains_gen`, `box_fields_gen` and `box_runG` with the class of
each result named. -/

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
        obtain ⟨F, rF, hF, sF⟩ := update_field_gen (lcF obT mono sub fT fN ops (i := lines.length) (by omega)) (m := n) (by omega) (lvl_le mono (Nat.zero_le _) (inB hnt)) nopt hmd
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
      · obtain ⟨F, rF, hF, sF⟩ := update_field_gen (lcF obT mono sub fT fN ops (i := fcost lines) (by omega)) (m := n + 3) (by omega)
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
  obtain ⟨Q', rQ', subQ', supQ', neQ'⟩ := box_filter_gen (lbF obT sub fT fN (fcost lines + 1)) (m := n + 3) (by omega) Q uQ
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
  obtain ⟨bp, rbp, sbp⟩ := present_gen (lbF obT sub fT fN (boxLvl lines)) (m := n + 1) (by omega) lines hl' nt nopt hmd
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
phase-1 `widen_update_gen`, `widen_updates_gen`, `widen_stepP`, `widen_foldP`, `widen_tagP`,
`widen_negsP`, `widen_line_gen` and `widen_run_gen`, with the class of each result named (the new types one level
above the lines, the widened tags and outputs two levels above, the union `wlev` levels above). -/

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
  obtain ⟨Fv, rF, hF, sF⟩ := update_field_gen (lcF obT mono sub fT fN ops (i := 0) h0) hm (inB hnt) nopt hmd (old := .tuple #[tagType tag d, .atom "true"])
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
            rw [snb, msem_widenP obT (TagV.mono (fun _ h => sub (inB h)) gn) (TagV.mono (fun _ h => sub h) gr) hA sr]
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
    rw [sout, sb0, msem_widenP obT (TagV.mono (fun _ h => sub (inB h)) g) (TagV.mono (fun _ h => sub h) gT) hA' sT]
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
  obtain ⟨bp, rbp, sbp⟩ := present_gen (lbF obT sub fT fN 1) (m := n + 1) (by omega)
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
