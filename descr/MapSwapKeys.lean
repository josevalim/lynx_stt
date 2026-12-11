module

public import Erlang.program
public import ListsRukeymerge

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {E : Term → Prop}

theorem dom_lookup_of_mem : ∀ {dl : List (Term × Term)}, DomsV E dl → ∀ {d : String} {v : Term},
    (Term.atom d, v) ∈ dl → mapLookup dl (.atom d) = some v
  | [], _, _, _, me => by simp at me
  | x :: xs, dv, d, v, me => by
    obtain ⟨⟨a, ha, -⟩, -⟩ := dv.1 x List.mem_cons_self
    obtain ⟨k, f⟩ := x
    simp only at ha
    subst ha
    have dv' : DomsV E xs := ⟨fun e me => dv.1 e (List.mem_cons_of_mem _ me), (List.pairwise_cons.mp dv.2).2⟩
    rcases List.mem_cons.mp me with e | me
    · simp only [Prod.mk.injEq, Term.atom.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp [lookup_cons_atom]
    · have lt := (List.pairwise_cons.mp dv.2).1 _ me
      have ne : a ≠ d := fun h => by subst h; exact cmp_lt_ne lt rfl
      rw [lookup_cons_atom, ite_eq_right ne]
      exact dom_lookup_of_mem dv' me

theorem dom_mem_of_lookup {dl : List (Term × Term)} {d : String} {v : Term} (h : mapLookup dl (.atom d) = some v) :
    (Term.atom d, v) ∈ dl := by
  rw [mapLookup] at h
  simp only [equalExact_eq_decide] at h
  cases e : dl.find? (fun entry => decide (compareExact (fuel (.atom d) entry.1) (.atom d) entry.1 = .eq)) with
  | none => rw [e] at h; cases h
  | some r =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have mr := List.mem_of_find?_eq_some e
    have := List.find?_some e
    simp only [decide_eq_true_eq] at this
    have e₁ : r.1 = .atom d := (compareExact_eq_atom _ _).mp (Lynx.Term.compareExact_eq_symm this)
    rw [show r = (r.1, r.2) from rfl, e₁, h] at mr
    exact mr

end



end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

theorem any1_sem {m : Nat} (f : Term) (P : Term → Prop) : ∀ (l : List Term),
    (∀ x ∈ l, ∃ b : Bool, (D m).pure f #[x] = .ok (boolAtom b) ∧ (b = Bool.true ↔ P x)) →
    ∃ b : Bool, Erlang.lists.«any_1/2» (D m) f (Term.list l) = .ok (boolAtom b) ∧ (b = Bool.true ↔ ∃ x ∈ l, P x)
  | [], _ => ⟨Bool.false, by rw [Erlang.lists.«any_1/2».eq_def]; simp [boolAtom], by simp⟩
  | x :: rest, each => by
    obtain ⟨b, rb, sb⟩ := each x List.mem_cons_self
    obtain ⟨c, rc, sc⟩ := any1_sem f P rest fun y my => each y (List.mem_cons_of_mem _ my)
    rw [Erlang.lists.«any_1/2».eq_def]
    cases b
    · refine ⟨c, by simpa [rb, boolAtom] using rc, ?_⟩
      rw [sc]
      simp only [List.mem_cons, exists_eq_or_imp]
      exact ⟨Or.inr, fun h => h.elim (fun hx => absurd (sb.mpr hx) (by simp)) id⟩
    · exact ⟨Bool.true, by simp [rb, boolAtom], by simp only [true_iff]; exact ⟨x, List.mem_cons_self, sb.mp rfl⟩⟩

theorem any_sem {m : Nat} (mo nm : String) (caps : Array Term) (P : Term → Prop) (l : List Term)
    (each : ∀ x ∈ l, ∃ b : Bool, (D m).pure (.function false mo nm 1 caps) #[x] = .ok (boolAtom b) ∧ (b = Bool.true ↔ P x)) :
    ∃ b : Bool, Erlang.lists.«any/2» (D m) (.function false mo nm 1 caps) (Term.list l) = .ok (boolAtom b) ∧
      (b = Bool.true ↔ ∃ x ∈ l, P x) := by
  obtain ⟨b, rb, sb⟩ := any1_sem (m := m) (.function false mo nm 1 caps) P l each
  refine ⟨b, ?_, sb⟩
  cases l with
  | nil => simpa [Erlang.lists.«any/2», Erlang.erlang.«is_function/2», Term.list, Erlang.lists.«any_1/2»] using rb
  | cons x rest =>
    rw [Erlang.lists.«any_1/2».eq_def] at rb
    simpa [Erlang.lists.«any/2», Erlang.erlang.«is_function/2», Term.list] using rb

section
variable {E : Term → Prop} {V : Type} {den : Term → V → Prop}

/-- Fields that allow the key to be absent. -/
def OptFields (l : List (Term × Term)) : Prop := ∀ e ∈ l, ∃ ty, e.2 = .tuple #[ty, .atom "true"]

theorem opt_fields_all (name : String) (hname : name = "-has_empty_map?/1-fun-0-" ∨ name = "-has_empty_map?/1-fun-1-")
    {l : List (Term × Term)} (hl : ∀ e ∈ l, FieldValue E e.2) {m : Nat} :
    ∃ b : Bool, Erlang.lists.«all/2» (D (m + 1)) (.function false "Elixir.Module.Types.Descr" name 1 #[]) (fieldsTerm l) =
      .ok (boolAtom b) ∧ (b = Bool.true ↔ OptFields l) := by
  obtain ⟨b, rb, sb⟩ := all_sem (K' := 0) "Elixir.Module.Types.Descr" name #[] (l.map fun e => .tuple #[e.1, e.2])
    (m := m + 1) (by omega) (fun x => ∃ k ty, x = .tuple #[k, .tuple #[ty, .atom "true"]])
    (fun _ x => Elixir.Module.Types.Descr.«-has_empty_map?/1-fun-0-/1» x)
    (fun m x => by
      rcases hname with rfl | rfl
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-has_empty_map?/1-fun-0-/1».pure]
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-has_empty_map?/1-fun-1-/1».pure]
        simp [Elixir.Module.Types.Descr.«-has_empty_map?/1-fun-0-/1», Elixir.Module.Types.Descr.«-has_empty_map?/1-fun-1-/1»])
    (fun x mx => by
      obtain ⟨e, me, rfl⟩ := List.mem_map.mp mx
      obtain ⟨ty, o, he, -⟩ := hl e me
      refine ⟨o, fun _ _ => by simp [Elixir.Module.Types.Descr.«-has_empty_map?/1-fun-0-/1», he], ?_⟩
      cases o <;> simp [he, boolAtom])
  refine ⟨b, rb, ?_⟩
  rw [sb]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, OptFields]
  constructor
  · intro h e me
    obtain ⟨k, ty, he⟩ := h e me
    simp only [Term.tuple.injEq] at he
    have := congrArg (fun a : Array Term => a[1]?) he
    simp at this
    exact ⟨ty, this⟩
  · intro h e me
    obtain ⟨ty, he⟩ := h e me
    exact ⟨e.1, ty, by rw [he]⟩

end

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- The empty map of values. -/
def wNone : MW V := fun _ => none

theorem msem_none {tag : Term} {l : List (Term × Term)} (sl : FieldsV E l) :
    MSem den tag l (wNone (V := V)) ↔ OptFields l := by
  constructor
  · intro h e me
    obtain ⟨⟨s, es⟩, ty, o, he, -⟩ := sl.1 e me
    have hs := h.atoms s
    unfold FSem at hs
    rw [lookup_of_mem sl me es, he] at hs
    simp only at hs
    rw [fieldSem_mk] at hs
    rcases hs with ⟨-, rfl⟩ | ⟨x, h, -⟩
    · exact ⟨ty, he⟩
    · cases h
  · intro h
    refine ⟨fun s => ?_, fun k i => tagSem_none _ _⟩
    unfold FSem
    cases hf : mapLookup l (.atom s) with
    | none => exact tagSem_none _ _
    | some f =>
      obtain ⟨e, me, rfl⟩ := entry_of_lookup hf
      obtain ⟨ty, hty⟩ := h e (mem_of_mem_mapEntries me)
      simp only
      rw [hty, show Term.atom "true" = boolAtom Bool.true from rfl, fieldSem_mk]
      exact Or.inl ⟨rfl, rfl⟩

end

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- `has_empty_map?/1` holds exactly when a line holds the empty map. -/
theorem has_empty (lines : List Term) (hl : ∀ L ∈ lines, MLine E L) (m : Nat) :
    ∃ b : Bool, Elixir.Module.Types.Descr.«has_empty_map?/1» (D (m + 3)) (Term.list lines) = .ok (boolAtom b) ∧
      (b = Bool.true ↔ ∃ L ∈ lines, InMLine den L (wNone (V := V))) := by
  obtain ⟨b, rb, sb⟩ := any_sem (m := m + 3) "Elixir.Module.Types.Descr" "-has_empty_map?/1-fun-3-" #[]
    (fun L => InMLine den L (wNone (V := V))) lines (fun L mL => by
      obtain ⟨tag, l, negs, rfl, g, sl, lits⟩ := hl L mL
      obtain ⟨b₁, r₁, s₁⟩ := opt_fields_all (E := E) "-has_empty_map?/1-fun-0-" (Or.inl rfl) (l := l)
        (fun e me => (sl.1 e me).2) (m := m + 1)
      obtain ⟨b₂, r₂, s₂⟩ := all_sem (K' := 1) "Elixir.Module.Types.Descr" "-has_empty_map?/1-fun-2-" #[] negs
        (m := m + 2) (by omega) (fun N => ¬NSem den N (wNone (V := V)))
        (fun m x => Elixir.Module.Types.Descr.«-has_empty_map?/1-fun-2-/1» (D m) x)
        (fun m x => by rw [Erlang.program.«Elixir.Module.Types.Descr:-has_empty_map?/1-fun-2-/1».pure])
        (fun N mN => by
          obtain ⟨k, ntag, nl, rfl, -, snl⟩ := lits N mN
          refine ⟨!bp (OptFields nl), fun m' hm' => ?_, ?_⟩
          · obtain ⟨m'', rfl⟩ : ∃ m'', m' = m'' + 1 := ⟨m' - 1, by omega⟩
            obtain ⟨c, rc, sc⟩ := opt_fields_all (E := E) "-has_empty_map?/1-fun-1-" (Or.inr rfl) (l := nl)
              (fun e me => (snl.1 e me).2) (m := m'')
            have ec : c = bp (OptFields nl) := by
              cases c
              · exact (bp_false.mpr fun h => absurd (sc.mpr h) (by simp)).symm
              · exact (bp_true.mpr (sc.mp rfl)).symm
            subst ec
            cases h : bp (OptFields nl) <;>
              simp [Elixir.Module.Types.Descr.«-has_empty_map?/1-fun-2-/1», rc, h, Erlang.erlang.«not/1», boolAtom]
          · rw [nsem_lit, msem_none snl]
            cases h : bp (OptFields nl)
            · simp only [Bool.not_false, true_iff]; exact bp_false.mp h
            · simp only [Bool.not_true, Bool.false_eq_true, false_iff, Classical.not_not]; exact bp_true.mp h)
      refine ⟨b₁ && b₂, ?_, ?_⟩
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-has_empty_map?/1-fun-3-/1».pure]
        cases b₁ <;> cases b₂ <;>
          simp [Elixir.Module.Types.Descr.«-has_empty_map?/1-fun-3-/1», r₁, r₂, boolAtom, Lynx.Except.andAlso]
      · rw [inMLine_iff, msem_none sl, Bool.and_eq_true, s₁, s₂])
  exact ⟨b, by simpa [Elixir.Module.Types.Descr.«has_empty_map?/1»] using rb, sb⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {E : Term → Prop} {K : Nat} {V : Type} {den : Term → V → Prop} {Safe : List (Term × Term) → Prop}

/-- `map_bdd_to_dnf_remove_empty/1` lists the non-empty lines of a map BDD of any literals. -/
theorem dnf_lit_map (ops : ElemOk E K) (dops : ElemDiff E K) (sem : ElemSemS E K V den Safe) (jops : ElemDisj E K)
    (jsem : ElemDisjSem E K V den Safe) (hS : Safe []) {m : Nat}
    (hm : K + 4 ≤ m) {r : Term} (wr : Bdd (MapLitV E) r) :
    ∃ lines : List Term, Elixir.Module.Types.Descr.«map_bdd_to_dnf_remove_empty/1» (D m) r =
        .ok (Term.list lines) ∧ (∀ L ∈ lines, MLine E L ∧ ∃ w, InMLine den L w) ∧
      ∀ w, eval (valM E den w) r = Bool.true ↔ ∃ L ∈ lines, InMLine den L w := by
  obtain ⟨all, run, tl, sl⟩ := dnf_map (den := den) ops dops sem.toElemSem hS wr (fun t h => h) []
    (.tuple #[.atom "open", .nil]) [] ⟨.atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩ (by simp)
  have run := run m (by omega)
  have keeps : ∀ L ∈ all, ∃ keep : Bool, (∀ m acc, K + 4 ≤ m →
      (D m).pure (.function false "Elixir.Module.Types.Descr" "-map_bdd_to_dnf_remove_empty/1-fun-0-" 2 #[]) #[L, acc] =
        .ok (if keep then .cons L acc else acc)) ∧ (keep = Bool.true ↔ ∃ w, InMLine den L w) :=
    fun L mL => mline_keep ops dops sem jops jsem hS (tl L mL)
  classical
  let keep : Term → Bool := fun L => if h : L ∈ all then Classical.choose (keeps L h) else Bool.false
  have hk : ∀ L ∈ all, (∀ m acc, K + 4 ≤ m →
      (D m).pure (.function false "Elixir.Module.Types.Descr" "-map_bdd_to_dnf_remove_empty/1-fun-0-" 2 #[]) #[L, acc] =
        .ok (if keep L then .cons L acc else acc)) ∧ (keep L = Bool.true ↔ ∃ w, InMLine den L w) := by
    intro L mL
    simp only [keep, dite_eq_left mL]
    exact Classical.choose_spec (keeps L mL)
  have fold := foldl_det (K := K + 4) "Elixir.Module.Types.Descr" "-map_bdd_to_dnf_remove_empty/1-fun-0-" #[]
    (fun x a => if keep x then .cons x a else a) all (fun x mx a m hm => (hk x mx).1 m a hm) .nil hm
  have e := foldl_filter keep all []
  simp only [List.append_nil] at e
  simp only [Term.list] at e
  refine ⟨(all.filter keep).reverse, ?_, fun L mL => ?_, fun w => ?_⟩
  · unfold Elixir.Module.Types.Descr.«map_bdd_to_dnf_remove_empty/1»
    have run' : Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6» (D m) (.atom "map") .nil (.tuple #[.atom "open", .nil]) .nil r (.map []) =
        .ok (Term.list all) := by simpa using run
    simp only [run', Lynx.Except.ok_bind]
    rw [show (do
        let f ← (pure (Term.function false "Elixir.Module.Types.Descr" "-map_bdd_to_dnf_remove_empty/1-fun-0-" 2 #[]) :
          Except Exception Term)
        Erlang.lists.«foldl/3» (D m) f .nil (Term.list all)) =
        Erlang.lists.«foldl/3» (D m) (.function false "Elixir.Module.Types.Descr" "-map_bdd_to_dnf_remove_empty/1-fun-0-" 2 #[])
          .nil (Term.list all) from rfl, fold, e]
  · simp only [List.mem_reverse, List.mem_filter] at mL
    exact ⟨tl L mL.1, (hk L mL.1).2.mp mL.2⟩
  · have hp : InPosM den (.tuple #[.atom "open", .nil]) w := ⟨.atom "open", [], rfl, ⟨fun s => by
      simp [FSem, TagSem, mapLookup], fun k i => by simp [TagSem]⟩⟩
    rw [← (by simpa [hp] using sl w : (∃ L ∈ all, InMLine den L w) ↔ eval (valM E den w) r = Bool.true)]
    constructor
    · rintro ⟨L, mL, hL⟩
      exact ⟨L, by simp [mL, (hk L mL).2.mpr ⟨w, hL⟩], hL⟩
    · rintro ⟨L, mL, hL⟩
      simp only [List.mem_reverse, List.mem_filter] at mL
      exact ⟨L, mL.1, hL⟩

end



end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs


end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

theorem tolist_one (d : Dispatcher) (x : Term) :
    Elixir.Module.Types.Descr.«map_to_list/1» d x = Elixir.Module.Types.Descr.«map_to_list/2» d x mtlF := by
  simp [Elixir.Module.Types.Descr.«map_to_list/1», mtlF]

theorem tolist_term (d : Dispatcher) (f : Term) :
    Elixir.Module.Types.Descr.«map_to_list/2» d (.atom "term") f = .ok (.atom "badmap") := by
  rw [Elixir.Module.Types.Descr.«map_to_list/2».eq_def]
  rfl

section
variable {t : Term} {n : Nat}

/-- The empty map type, as `empty_map/0` builds it. -/
def emptyMapT : Term := .map [(.atom "map", .tuple #[.integer (-288230376038284242), .atom "closed", .nil])]

theorem emptyMap_run : Elixir.Module.Types.Descr.«empty_map/0» = .ok emptyMapT := rfl

/-- `map_split_keys_and_domains/1` on `term()` selects every key. -/
theorem term_split {m : Nat} (hm : (level t n).K + 23 ≤ m) :
    ∃ rs neg ds, Elixir.Module.Types.Descr.«map_split_keys_and_domains/1» (D (m + 1)) (.atom "term") =
        .ok (splitT rs neg ds) ∧ SplitOk rs neg ds ∧ ∀ κ, SplitKey rs neg ds κ := by
  obtain ⟨T, rT, sT, -, allT⟩ := termT (level t n)
  have dT : DE (level t n).E (.map T) := Or.inr ⟨T, rfl, sT⟩
  have hU : ∀ S, mapLookup T (.atom "atom") = some (.tuple #[.atom "union", .map S]) →
      ∀ q, (mapLookup S q).isSome → ∃ s, q = .atom s := by
    intro S hS q hq
    obtain ⟨T', rT', -, hat, -, -⟩ := unfolded_term_fields
    rw [rT] at rT'; cases rT'
    rw [hat] at hS; simp at hS
  obtain ⟨rs, neg, ds, run, ok, -, -, sa, sd⟩ := split_map dT hU hm
  refine ⟨rs, neg, ds, ?_, ok, fun κ => ?_⟩
  · rw [Elixir.Module.Types.Descr.«map_split_keys_and_domains/1».eq_def]
    simp [rT, run]
  · cases κ with
    | atom s => exact (sa s).mpr (allT _)
    | dom kk i =>
      obtain ⟨K₀, -, kT⟩ := kind_run (t := t) (n := n) (domKind_mem kk) (m := (level t n).K + 23) (Nat.le_refl _)
      obtain ⟨v, -, pv⟩ := kT.wit (domKind_ne_atom kk)
      exact (sd kk i).mpr ⟨v, allT v, pv⟩

end

end Elixir.STTDescrProofsTest.Nest
