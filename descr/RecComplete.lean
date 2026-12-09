module

public import Erlang.program
public import RecSound

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Emptiness checks of a recursive group are complete at seen sets whose keys hold no values: the walk of an empty
type only puts keys of empty types, under which elements are exact. Valuations of the walks become values of the
group; map valuations first keep only finitely many keys. -/

/-- BDDs read finitely many of their literals. -/
theorem bdd_finite {ok : Term → Prop} {x : Term} (wx : Bdd ok x) :
    ∃ Ts : List Term, (∀ t ∈ Ts, ok t) ∧ ∀ ρ ρ' : Term → Bool, (∀ t ∈ Ts, ρ t = ρ' t) → eval ρ x = eval ρ' x := by
  refine Bdd.induction (P := fun ok x => ∃ Ts : List Term, (∀ t ∈ Ts, ok t) ∧
    ∀ ρ ρ' : Term → Bool, (∀ t ∈ Ts, ρ t = ρ' t) → eval ρ x = eval ρ' x) ?_ ?_ ?_ ?_ ok x wx
  · intro ok; exact ⟨[], by simp, fun _ _ _ => rfl⟩
  · intro ok; exact ⟨[], by simp, fun _ _ _ => rfl⟩
  · intro ok k x y okl
    exact ⟨[.tuple #[.integer k, x, y]], by simpa using okl, fun ρ ρ' h => by simp [eval_leaf, h]⟩
  · intro ok h lit c u d isl okl hc hu hd ic iu idd
    obtain ⟨Tc, oc, ec⟩ := ic
    obtain ⟨Tu, ou, eu⟩ := iu
    obtain ⟨Td, od, ed⟩ := idd
    refine ⟨lit :: Tc ++ Tu ++ Td, fun t mt => ?_, fun ρ ρ' e => ?_⟩
    · simp only [List.mem_append, List.mem_cons] at mt
      rcases mt with ((rfl | m) | m) | m
      · exact okl
      · exact (oc t m).1
      · exact (ou t m).1
      · exact (od t m).1
    · rw [eval_node, eval_node, e lit (by simp), ec ρ ρ' fun t m => e t (by simp [m]),
        eu ρ ρ' fun t m => e t (by simp [m]), ed ρ ρ' fun t m => e t (by simp [m])]

section
variable {V : Type} {den : Term → V → Prop}

/-- A map valuation keeping only the given keys. -/
def restrictMW (w : MW V) (Q : List MKey) : MW V := fun q => if q ∈ Q then w q else Option.none

/-- Map literals hold, of a map, what they hold of its restriction to finitely many keys: the keys of their fields and
one key where each literal it misses fails. -/
theorem finite_nsem {E : Term → Prop} (Ts : List Term) (hT : ∀ t ∈ Ts, MapLitV E t) (w : MW V) :
    ∃ Q : List MKey, ∀ t ∈ Ts, NSem den t (restrictMW w Q) ↔ NSem den t w := by
  classical
  have keyOf : ∀ t ∈ Ts, ∃ Qt : List MKey, ∀ (k : Int) (tag : Term) (l : List (Term × Term)),
      t = .tuple #[.integer k, tag, fieldsTerm l] →
      (∀ s, (mapLookup l (.atom s)).isSome → MKey.atom s ∈ Qt) ∧
      (¬MSem den tag l w → ∃ q ∈ Qt, ¬KeyAllow den tag l q (w q)) := by
    intro t mt
    obtain ⟨k, tag, l, rfl, -, sl⟩ := hT t mt
    have keys : ∃ Ql : List MKey, ∀ s, (mapLookup l (.atom s)).isSome → MKey.atom s ∈ Ql := by
      refine ⟨l.filterMap fun e => match e.1 with | .atom s => some (MKey.atom s) | _ => Option.none, fun s h => ?_⟩
      obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨e, me, ek, -⟩ := lookup_mem_key hf
      have es : e.1 = .atom s := (atom_compareExact_eq s e.1).mp ek
      exact List.mem_filterMap.mpr ⟨e, me, by rw [es]⟩
    obtain ⟨Ql, hQl⟩ := keys
    by_cases ms : MSem den tag l w
    · refine ⟨Ql, fun k' tag' l' e => ?_⟩
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.integer.injEq, and_true] at e
      obtain ⟨rfl, rfl, el⟩ := e
      obtain rfl := fieldsTerm_inj el
      exact ⟨hQl, fun h => absurd ms h⟩
    · obtain ⟨q, hq⟩ : ∃ q, ¬KeyAllow den tag l q (w q) := by
        refine Classical.byContradiction fun h => ms (msem_keys.mpr fun q => ?_)
        exact Classical.byContradiction fun h' => h ⟨q, h'⟩
      refine ⟨q :: Ql, fun k' tag' l' e => ?_⟩
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.integer.injEq, and_true] at e
      obtain ⟨rfl, rfl, el⟩ := e
      obtain rfl := fieldsTerm_inj el
      exact ⟨fun s h => List.mem_cons_of_mem _ (hQl s h), fun _ => ⟨q, List.mem_cons_self, hq⟩⟩
  let Q : List MKey := Ts.attach.flatMap fun t => Classical.choose (keyOf t.1 t.2)
  have sub : ∀ t (mt : t ∈ Ts), ∀ q ∈ Classical.choose (keyOf t mt), q ∈ Q := fun t mt q mq =>
    List.mem_flatMap.mpr ⟨⟨t, mt⟩, List.mem_attach _ _, mq⟩
  refine ⟨Q, fun t mt => ?_⟩
  obtain ⟨k, tag, l, rfl, -, -⟩ := hT t mt
  obtain ⟨fields, miss⟩ := Classical.choose_spec (keyOf _ mt) k tag l rfl
  rw [nsem_lit, nsem_lit, msem_keys, msem_keys]
  constructor
  · intro h
    refine msem_keys.mp (Classical.byContradiction fun ms => ?_)
    obtain ⟨q, mq, nq⟩ := miss ms
    have := h q
    simp only [restrictMW, if_pos (sub _ mt q mq)] at this
    exact nq this
  · intro h q
    by_cases mq : q ∈ Q
    · simp only [restrictMW, if_pos mq]; exact h q
    · simp only [restrictMW, if_neg mq]
      cases q with
      | atom s =>
        cases hl : mapLookup l (.atom s) with
        | none => simp only [KeyAllow, FSem, hl]; exact tagSem_none _ _
        | some f => exact absurd (sub _ mt _ (fields s (by rw [hl]; rfl))) mq
      | dom k i => exact tagSem_none _ _

end

end Elixir.STTDescrProofsTest.Nest
