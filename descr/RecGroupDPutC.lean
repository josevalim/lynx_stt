module

public import Erlang.program
public import RecGroupDPutB
public import RecGroupDPutP

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_put/3` at any static key type on the static map types of a recursive group: the DNF of the map field of the
input is split into lines over the element types of the input, the puts of `map_update_static_dnf/6` run on the
lines over the leveled classes (`RecGroupDPutB`, `RecGroupDPutW`, `RecGroupDPutP`), and the result is a map type over
the semantic class above the levels. -/

section
variable {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

theorem neg_keys_litsO (ob : OptBase E V den K) (N : List (Term × Term)) (m : Nat) {b : Term} (wb : Bdd (MLit E) b) :
    ∃ R, Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) (.map N) b = .ok (Term.list R) ∧
      (∀ r ∈ R, ∃ s, r = .atom s ∧ mapLookup N (.atom s) = none) ∧
      Bdd (fun t => MLit E t ∧ LitIn (fun s => mapLookup N (.atom s) ≠ none ∨ .atom s ∈ R) t) b ∧
      ∀ s c, mapLookup N (.atom s) = none → mapLookup N (.atom c) = none → .atom s ∉ R → .atom c ∉ R →
        ∀ w, denMF E den b (swapW s c w) = denMF E den b w := by
  obtain ⟨R, run0, hR, swap⟩ := neg_keysU ob N (Or.inr wb)
  have run := run0 m
  obtain ⟨new, run', hn, hk⟩ := neg_reduce (E := E) N m wb []
  have e : R = (mapEntries (mapPutAll [] new)).map Prod.fst := by
    have r2 : Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (m + 1)) (.map N) b =
        .ok (Term.list ((mapEntries (mapPutAll [] new)).map Prod.fst)) := by
      simp [Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», run', Erlang.maps.«keys/1»]
    exact list_inj (Except.ok.inj (run.symm.trans r2))
  refine ⟨R, run, hR, hk.mono fun t ⟨lt, nt⟩ => ⟨lt, fun k tag l et s ms => ?_⟩, swap⟩
  by_cases sN : mapLookup N (.atom s) = none
  · right; rw [e]; exact neg_entries_atom (nt k tag l et s ms sN)
  · exact Or.inl sN

end

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}
  (ob : OptBase B V den K) (esem : ElemSemS B K V den (fun S => S = [])) (jops : ElemDisj B K)
  (jsem : ElemDisjSem B K V den (fun S => S = []))
include ob esem jops jsem

/-- `map_update_static/5` putting a static value at a split of keys, given the puts of `map_update_static_dnf/6` on
the lines of the map field: `:badmap` when the field is empty, otherwise the puts over the semantic class. -/
theorem dput_update_staticL {s neg : Term} {P : (MW V → Prop) → MW V → Prop}
    (hNa : ∀ N, neg = .map N → ∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) {n : Nat} (hn : K + 4 ≤ n) {v : Term}
    {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b) (fb : MField B b)
    (hP : ∀ lines : List Term, (∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) → lines ≠ [] →
      fcost lines ≤ sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 →
      (∀ N, neg = .map N → (∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧ ∃ ks : List String,
        Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) b =
          .ok (Term.list (ks.map Term.atom)) ∧ (∀ s ∈ ks, mapLookup N (.atom s) = none) ∧
        ∀ L ∈ lines, ∀ s, LineNames L s → mapLookup N (.atom s) ≠ none ∨ s ∈ ks) →
      ∃ Y f, Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 6)) b (Term.list lines) s (forceOp v)
          (.atom "false") (.atom "true") = .ok (.tuple #[.map [], Y, .nil, f]) ∧
        (f = .atom "true" ∨ ∀ w, ¬P (fun u => ∃ L ∈ lines, InMLine den L u) w) ∧
        ((Y = .map [] ∧ ∀ w, ¬P (fun u => ∃ L ∈ lines, InMLine den L u) w) ∨
          ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.true ↔
            P (fun u => ∃ L ∈ lines, InMLine den L u) w)) :
    ∃ res, Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 6)) (.map X) s
        (forceOp v) (.atom "false") (.atom "true") = .ok res ∧
      ((res = .atom "badmap" ∧ ∀ w, denMF B den b w = Bool.false) ∨
        ∃ Y f, res = .tuple #[.map [], Y, .nil, f] ∧ (∃ w, denMF B den b w = Bool.true) ∧
          (f = .atom "true" ∨ ∀ w, ¬P (fun u => denMF B den b u = Bool.true) w) ∧
          ((Y = .map [] ∧ ∀ w, ¬P (fun u => denMF B den b u = Bool.true) w) ∨
            ∃ r, Y = .map [(.atom "map", r)] ∧ MField Ty r ∧ ∀ w, denMF Ty den r w = Bool.true ↔
              P (fun u => denMF B den b u = Bool.true) w)) := by
  -- For negated sets, the keys outside the set, and the literals of the field naming only those or the set's.
  have negInfo : ∀ N, neg = .map N → ∃ ks : List String,
      Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) b =
        .ok (Term.list (ks.map Term.atom)) ∧ (∀ s ∈ ks, mapLookup N (.atom s) = none) ∧
      ∀ wb : Bdd (MLit B) b, Bdd (fun t => MLit B t ∧ LitIn (fun s => mapLookup N (.atom s) ≠ none ∨ s ∈ ks) t) b := by
    intro N _
    obtain ⟨R, rR0, hR, -⟩ := neg_keysU ob N fb
    have rR := rR0 (n + 5)
    obtain ⟨ks, rfl⟩ : ∃ ks : List String, R = ks.map Term.atom := by
      clear rR rR0
      induction R with
      | nil => exact ⟨[], rfl⟩
      | cons r rs ih =>
        obtain ⟨s, rfl, -⟩ := hR r List.mem_cons_self
        obtain ⟨B, rfl⟩ := ih fun x mx => hR x (List.mem_cons_of_mem _ mx)
        exact ⟨s :: B, rfl⟩
    refine ⟨ks, rR, fun s ms => ?_, fun wb => ?_⟩
    · obtain ⟨s', e, h⟩ := hR _ (List.mem_map_of_mem ms); cases e; exact h
    · obtain ⟨R', rR', -, lits, -⟩ := neg_keys_litsO ob N (n + 5) wb
      have e : R' = ks.map Term.atom := list_inj (Except.ok.inj (rR'.symm.trans rR))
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
    have run : Elixir.Module.Types.Descr.«map_line_empty?/4» (D (n + 6)) tag (fieldsTerm l) .nil (.map []) =
        .ok (boolAtom e) := run (n + 6) (by omega)
    cases e
    · have ne : ∃ w, MSem den tag l w := Classical.byContradiction fun none => by
        have := run.symm.trans (init_val ob.mopsE ob.mdopsE esem jops jsem (m := n + 6) (by omega) rfl g sl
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
          Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N)
            (.tuple #[.integer k, tag, fieldsTerm l]) = .ok (Term.list (ks.map Term.atom)) ∧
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
      refine ⟨_, ?_, Or.inr ⟨Y, f, rfl, ⟨w₀, (sem w₀).mpr h₀⟩, hf, hY⟩⟩
      unfold Elixir.Module.Types.Descr.«map_update_static/5»
      simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
        Elixir.Module.Types.Descr.«map_line_empty?/3», run, Lynx.Term.isMember, boolAtom]
      simpa [Term.list] using rY
    · refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun w => ?_⟩⟩
      · unfold Elixir.Module.Types.Descr.«map_update_static/5»
        simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
          Elixir.Module.Types.Descr.«map_line_empty?/3», run, Lynx.Term.isMember, boolAtom]
      · cases h : denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w
        · rfl
        · obtain ⟨N', mN, -⟩ := init_sound ob.mopsE ob.mdopsE esem.soundS jops (m := n + 6) (by omega) rfl g sl
            (negs := []) (by simp) run w ((sem w).mp h)
          simp at mN
  · have wb : Bdd (MLit B) b := by
      rcases fb with ⟨k, rfl⟩ | wb
      · exact absurd ⟨_, _, _, rfl⟩ three
      · exact wb
    obtain ⟨lines, rl, hl, sl⟩ := dnf_neg_map (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl
      (m := n + 6) (by omega) wb
    have inB : ∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w := fun w => by
      rw [denMF_bdd wb]; exact sl w
    have hneg : ∀ N, neg = .map N → (∀ e ∈ mapEntries N, ∃ s, e.1 = .atom s) ∧ ∃ ks : List String,
        Elixir.Module.Types.Descr.«map_keys_from_negated_set/2» (D (n + 6)) (.map N) b =
          .ok (Term.list (ks.map Term.atom)) ∧ (∀ s ∈ ks, mapLookup N (.atom s) = none) ∧
        ∀ L ∈ lines, ∀ s, LineNames L s → mapLookup N (.atom s) ≠ none ∨ s ∈ ks := by
      intro N eN
      obtain ⟨ks, hR, hks, litsQ⟩ := negInfo N eN
      obtain ⟨lines', rl', nl'⟩ := dnf_neg_names (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl
        (m := n + 6) (by omega) _ (litsQ wb)
      have e : lines' = lines := list_inj (Except.ok.inj (rl'.symm.trans rl))
      subst e
      exact ⟨hNa N eN, ks, hR, hks, nl'⟩
    cases lines with
    | nil =>
      refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun w => ?_⟩⟩
      · unfold Elixir.Module.Types.Descr.«map_update_static/5»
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
        (by have := (dnf_neg_map_fcost (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl (m := n + 6) (by omega) wb rl).1; omega)
        hneg
      rw [conv inB] at hY hf
      obtain ⟨w₀, h₀⟩ := (hl L List.mem_cons_self).2
      refine ⟨_, ?_, Or.inr ⟨Y, f, rfl, ⟨w₀, (inB w₀).mpr ⟨L, List.mem_cons_self, h₀⟩⟩, hf, hY⟩⟩
      unfold Elixir.Module.Types.Descr.«map_update_static/5»
      rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
      · simpa [getMapKeys_single, hb, rl, Term.list] using rY
      · simpa [getMapKeys_single, hb, rl, Term.list] using rY
      · exact absurd ⟨_, _, _, rfl⟩ three
      · simpa [getMapKeys_single, hb, rl, Term.list] using rY

end

end Elixir.STTDescrProofsTest.Nest
