module

public import Erlang.program
public import ValidTypesBase

@[expose] public section

namespace Elixir.STTDescrProofsTest
open Lynx Lynx.Term BddProofs

/-- The bitmap of a type, which is zero when the field is absent. -/
def bits (X : List (Term × Term)) : Nat :=
  match mapLookup X (.atom "bitmap") with
  | some (.integer b) => b.toNat
  | _ => 0

/-- The top values of the function, list, tuple, and map fields. -/
def topValue : String → Option Term
  | "fun" => some (.tuple #[.atom "negation", .map []])
  | "list" => some (.tuple #[.integer 46675407, .atom "term", .atom "term"])
  | "tuple" => some (.tuple #[.integer 61102469, .atom "open", .nil])
  | "map" => some (.tuple #[.integer 61102469, .atom "open", .nil])
  | _ => none

/-- Whether the atom field of a type holds the term `q`. -/
def amemV : Option Term → Term → Bool
  | some (.tuple ⟨[.atom "union", .map S]⟩), q => (mapLookup S q).isSome
  | some (.tuple ⟨[.atom "negation", .map S]⟩), q => !(mapLookup S q).isSome
  | _, _ => false

def amem (M : List (Term × Term)) (q : Term) : Bool := amemV (mapLookup M (.atom "atom")) q

theorem amemV_field (pos : Bool) (S : List (Term × Term)) (q : Term) :
    amemV (some (.tuple #[.atom (if pos then "union" else "negation"), .map S])) q =
      (pos == (mapLookup S q).isSome) := by
  cases pos <;> cases h : (mapLookup S q).isSome <;> simp [amemV, h]

/-- The fields of basic types. -/
def FieldOk (name : String) (w : Term) : Prop :=
  (name = "bitmap" ∧ ∃ b : Nat, w = .integer b ∧ 1 ≤ b ∧ b ≤ 255) ∨
  (name = "atom" ∧ AtomField w ∧ ∃ q, amemV (some w) q = Bool.true) ∨
  (name ≠ "bitmap" ∧ name ≠ "atom" ∧ topValue name = some w)

/-- Whether a type has the field `name`. -/
def has (M : List (Term × Term)) (name : String) : Bool := (mapLookup M (.atom name)).isSome

structure Basic (M : List (Term × Term)) : Prop where
  keys : ∀ q, (mapLookup M q).isSome → q = .atom "bitmap" ∨ q = .atom "atom" ∨ q = .atom "fun" ∨
    q = .atom "list" ∨ q = .atom "tuple" ∨ q = .atom "map"
  bitmap : ∀ w, mapLookup M (.atom "bitmap") = some w → ∃ b : Nat, w = .integer b ∧ 1 ≤ b ∧ b ≤ 255
  atom : ∀ w, mapLookup M (.atom "atom") = some w → AtomField w ∧ ∃ q, amem M q = Bool.true
  top : ∀ name w, name ≠ "bitmap" → name ≠ "atom" → mapLookup M (.atom name) = some w → topValue name = some w

/-- Seen sets that never hold the top tuple and map literals, whose emptiness is then computed. -/
def SeenOk (S : Term) : Prop :=
  ∃ L : List (Term × Term), S = .map L ∧ ∀ e ∈ L, ∀ kind : String,
    compareExact (fuel (.cons (.atom kind) (.tuple #[.integer 61102469, .atom "open", .nil])) e.1) (.cons (.atom kind) (.tuple #[.integer 61102469, .atom "open", .nil])) e.1 ≠ .eq

theorem seen_absent {S : Term} (ok : SeenOk S) (kind : String) :
    ∃ L, S = .map L ∧ L.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom kind) (.tuple #[.integer 61102469, .atom "open", .nil])) e.1) (.cons (.atom kind) (.tuple #[.integer 61102469, .atom "open", .nil])) e.1 = .eq)) = Bool.false := by
  obtain ⟨L, rfl, all⟩ := ok
  refine ⟨L, rfl, ?_⟩
  simp only [List.any_eq_false]
  intro e member hit
  exact all e member kind (of_decide_eq_true hit)

theorem line_inter_open (d : Dispatcher) (k : Int) (fs S : Term) :
    Elixir.Module.Types.Descr.«map_line_intersection/3» d (.tuple #[.atom "open", .nil])
      (.tuple #[.integer k, .atom "open", fs]) S = .ok (.tuple #[.atom "open", fs]) := by
  simp [Elixir.Module.Types.Descr.«map_line_intersection/3», Elixir.Module.Types.Descr.«map_literal_intersection/6»]
  rw [Erlang.orddict.«merge/3».eq_def]
  simp [Erlang.erlang.«is_function/2»]

theorem tuple_top_nonempty (d : Dispatcher) {S : Term} (ok : SeenOk S) :
    Elixir.Module.Types.Descr.«tuple_empty?/2» d (.tuple #[.integer 61102469, .atom "open", .nil]) S =
      .ok (.atom "false") := by
  obtain ⟨L, rfl, fresh⟩ := seen_absent ok "tuple"
  unfold Elixir.Module.Types.Descr.«tuple_empty?/2» Elixir.Module.Types.Descr.«bdd_empty?/3»
      Elixir.Module.Types.Descr.«bdd_line_top/1»
  simp [Elixir.Module.Types.Descr.«empty_bdd_seen_key/2», Erlang.erlang.«is_map_key/2», mapLookup_isSome_any, fresh,
    Term.false, Erlang.maps.«put/3»]
  simp [Elixir.Module.Types.Descr.«bdd_lines_empty?/6», Elixir.Module.Types.Descr.«bdd_line_intersection/4»,
    Elixir.Module.Types.Descr.«bdd_line_empty?/4», Elixir.Module.Types.Descr.«tuple_line_intersection/3»,
    Erlang.erlang.«length/1», Elixir.Module.Types.Descr.«tuple_sizes_strategy/4»,
    Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Except.andAlso, Elixir.Module.Types.Descr.«zip_intersection/4»,
    Erlang.lists.«reverse/2», Elixir.Module.Types.Descr.«tuple_line_empty?/4»,
    Elixir.Module.Types.Descr.«tuple_line_elements_empty?/2», any_nil, Erlang.erlang.«>=/2»]

theorem map_top_nonempty (d : Dispatcher) {S : Term} (ok : SeenOk S) :
    Elixir.Module.Types.Descr.«map_empty?/2» d (.tuple #[.integer 61102469, .atom "open", .nil]) S =
      .ok (.atom "false") := by
  obtain ⟨L, rfl, fresh⟩ := seen_absent ok "map"
  unfold Elixir.Module.Types.Descr.«map_empty?/2» Elixir.Module.Types.Descr.«bdd_empty?/3»
      Elixir.Module.Types.Descr.«bdd_line_top/1»
  simp [Elixir.Module.Types.Descr.«empty_bdd_seen_key/2», Erlang.erlang.«is_map_key/2», mapLookup_isSome_any, fresh,
    Term.false, Erlang.maps.«put/3»]
  rw [Elixir.Module.Types.Descr.«bdd_lines_empty?/6».eq_def]
  have line := line_inter_open d 61102469 .nil
  simp [line, Elixir.Module.Types.Descr.«bdd_line_intersection/4», Elixir.Module.Types.Descr.«bdd_lines_empty?/6»,
    Elixir.Module.Types.Descr.«bdd_line_empty?/4», Elixir.Module.Types.Descr.«map_line_empty?/4»,
    Elixir.Module.Types.Descr.«map_line_avoids_negs?/2», any_nil]
  rw [Elixir.Module.Types.Descr.«map_line_negs_empty?/4».eq_def]
  simp

theorem list_top_nonempty (d : Dispatcher) (S : Term) :
    Elixir.Module.Types.Descr.«list_empty?/2» d (.tuple #[.integer 46675407, .atom "term", .atom "term"]) S =
      .ok (.atom "false") := by
  unfold Elixir.Module.Types.Descr.«list_empty?/2» Elixir.Module.Types.Descr.«bdd_empty?/3»
      Elixir.Module.Types.Descr.«bdd_line_top/1»
  simp

theorem fun_top_nonempty (d : Dispatcher) (S : Term) :
    Elixir.Module.Types.Descr.«fun_empty?/2» d (.tuple #[.atom "negation", .map []]) S = .ok (.atom "false") := by
  unfold Elixir.Module.Types.Descr.«fun_empty?/2»
  simp

theorem empty_none_seen (d : Dispatcher) (S : Term) :
    Elixir.Module.Types.Descr.«empty_seen?/2» d (.map []) S = .ok (.atom "true") := by
  unfold Elixir.Module.Types.Descr.«empty_seen?/2»
  simp [getMapKeys, Erlang.erlang.«==/2»]

/-- Basic types are empty exactly when they have no fields. -/
theorem empty_basic (d : Dispatcher) {M : List (Term × Term)} (basic : Basic M) {S : Term} (ok : SeenOk S)
    (nonempty : M ≠ []) : Elixir.Module.Types.Descr.«empty_seen?/2» d (.map M) S = .ok (.atom "false") := by
  have static : mapLookup M (.atom "dynamic") = Option.none := by
    cases h : mapLookup M (.atom "dynamic") with
    | none => rfl
    | some w =>
      rcases basic.keys _ (by rw [h]; rfl) with e | e | e | e | e | e <;> simp at e
  have top : ∀ name, name ≠ "bitmap" → name ≠ "atom" → ∀ w, mapLookup M (.atom name) = some w →
      topValue name = some w := fun name n₁ n₂ w h => basic.top name w n₁ n₂ h
  unfold Elixir.Module.Types.Descr.«empty_seen?/2»
  simp [getMapKeys_single, static, Erlang.erlang.«==/2», nonempty]
  have tupleV := top "tuple" (by decide) (by decide)
  have mapV := top "map" (by decide) (by decide)
  have listV := top "list" (by decide) (by decide)
  have funV := top "fun" (by decide) (by decide)
  simp only [topValue] at tupleV mapV listV funV
  cases ha : mapLookup M (.atom "atom") with
  | some _ => simp [Erlang.erlang.«is_map_key/2», ha, Lynx.Except.andAlso]
  | none =>
  cases hb : mapLookup M (.atom "bitmap") with
  | some _ => simp [Erlang.erlang.«is_map_key/2», ha, hb, Erlang.erlang.«not/1», Lynx.Except.andAlso]
  | none =>
  have nT := tuple_top_nonempty d ok
  have nM := map_top_nonempty d ok
  have nL := list_top_nonempty d S
  have nF := fun_top_nonempty d S
  cases ht : mapLookup M (.atom "tuple") <;> cases hm : mapLookup M (.atom "map") <;>
    cases hl : mapLookup M (.atom "list") <;> cases hf : mapLookup M (.atom "fun") <;>
    simp_all [Erlang.erlang.«is_map_key/2», Erlang.erlang.«not/1», Lynx.Except.andAlso]
  apply nonempty
  apply nil_of_lookup_none
  intro q
  cases h : mapLookup M q with
  | none => rfl
  | some w =>
    rcases basic.keys q (by rw [h]; rfl) with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

theorem le_sum_of_mem : ∀ (l : List Nat) (x : Nat), x ∈ l → x ≤ l.sum
  | [], _, h => by simp at h
  | y :: ys, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := le_sum_of_mem ys x h; simp; omega

/-- A non-empty atom type: a non-empty union, or any negation, as some atom is not in a set. -/
theorem fresh_atom (E : List (Term × Term)) : ∃ q, mapLookup E q = Option.none := by
  let n : Nat := (E.map fun e => match e.1 with | .atom m => m.length | _ => 0).sum + 1
  refine ⟨.atom (String.ofList (List.replicate n 'a')), ?_⟩
  simp only [mapLookup, Option.map_eq_none_iff, List.find?_eq_none, equalExact_eq_decide]
  intro e member hit
  have same := (compareExact_eq_atom _ _).mp (Lynx.Term.compareExact_eq_symm (of_decide_eq_true hit))
  have le : (match e.1 with | .atom m => m.length | _ => 0) ≤
      (E.map fun e => match e.1 with | .atom m => m.length | _ => 0).sum :=
    le_sum_of_mem _ _ (List.mem_map_of_mem member)
  rw [same] at le
  simp at le
  omega

/-- Atom types from set operations are non-empty unless they are `0`. -/
theorem atom_nonempty (p : Bool) (E : List (Term × Term)) (ne : p = Bool.true → E ≠ []) :
    ∃ q, amemV (some (.tuple #[.atom (if p then "union" else "negation"), .map E])) q = Bool.true := by
  cases p
  · obtain ⟨q, hq⟩ := fresh_atom E
    exact ⟨q, by simp [amemV, hq]⟩
  · cases E with
    | nil => exact absurd rfl (ne rfl)
    | cons e rest => exact ⟨e.1, by simp [amemV, mapLookup]⟩

theorem top_cases {name : String} {w : Term} (h : topValue name = some w) :
    (name = "fun" ∧ w = .tuple #[.atom "negation", .map []]) ∨
    (name = "list" ∧ w = .tuple #[.integer 46675407, .atom "term", .atom "term"]) ∨
    (name = "tuple" ∧ w = .tuple #[.integer 61102469, .atom "open", .nil]) ∨
    (name = "map" ∧ w = .tuple #[.integer 61102469, .atom "open", .nil]) := by
  unfold topValue at h
  split at h <;> simp_all

/-- The difference of two fields of basic types at the same key. -/
theorem diff_key (name : String) (x y : Term) (hx : FieldOk name x) (hy : FieldOk name y) :
    ∃ r, (∀ d, Elixir.Module.Types.Descr.«bare_difference/3» d (.atom name) x y = .ok r) ∧
      (kept (.atom name, r) = Bool.true → FieldOk name r) ∧
      (name = "bitmap" → ∃ a b : Nat, x = .integer a ∧ y = .integer b ∧ r = .integer ↑(a - (a &&& b))) ∧
      (name = "atom" → ∀ q, amemV (if kept (.atom name, r) then some r else Option.none) q =
        (amemV (some x) q && !amemV (some y) q)) ∧
      (name ≠ "bitmap" → name ≠ "atom" → kept (.atom name, r) = Bool.false) := by
  rcases hx with ⟨rfl, a, rfl, a₁, a₂⟩ | ⟨rfl, ⟨p₁, S₁, rfl, set₁⟩, -⟩ | ⟨n₁, n₂, tx⟩
  · rcases hy with ⟨-, b, rfl, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · have le : a &&& b ≤ a := Nat.and_le_left
      refine ⟨.integer ↑(a - (a &&& b)), fun d => ?_, fun k => ?_, fun _ => ⟨a, b, rfl, rfl, rfl⟩, by simp, by simp⟩
      · simp [Elixir.Module.Types.Descr.«bare_difference/3», Erlang.erlang.«band/2»]; omega
      · simp [kept] at k
        exact Or.inl ⟨rfl, _, rfl, by omega, by omega⟩
    · simp at e
    · simp at e
  · rcases hy with ⟨e, -⟩ | ⟨-, ⟨p₂, S₂, rfl, set₂⟩, -⟩ | ⟨-, e, -⟩
    · simp at e
    · rcases atom_difference p₁ S₁ p₂ S₂ set₁ set₂ with ⟨p, E, hE, setE, -, ne, mE⟩ | ⟨hE, mE⟩
      · have keep : kept (.atom "atom", .tuple #[.atom (if p then "union" else "negation"), .map E]) = Bool.true := by
          simp [kept]
        refine ⟨_, fun d => by simp [Elixir.Module.Types.Descr.«bare_difference/3», hE],
          fun _ => Or.inr (Or.inl ⟨rfl, ⟨p, E, rfl, setE⟩, atom_nonempty p E ne⟩), by simp, fun _ q => ?_, by simp⟩
        rw [keep]; simp only [ite_true, amemV_field, mE]
      · refine ⟨.integer 0, fun d => by simp [Elixir.Module.Types.Descr.«bare_difference/3», hE],
          fun k => by simp [kept] at k,
          by simp, fun _ q => ?_, by simp⟩
        have := mE q
        simp only [kept, amemV_field] at this ⊢
        simp [amemV, this]
    · simp at e
  · rcases hy with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, -, ty⟩
    · exact absurd e n₁
    · exact absurd e n₂
    rw [tx] at ty; cases ty
    refine ?_
    rcases top_cases tx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have keep : ∀ d, Elixir.Module.Types.Descr.«fun_repr_difference/2» d (.map []) (.map []) = .ok (.map []) := by
        intro d; simp [Elixir.Module.Types.Descr.«fun_repr_difference/2», Erlang.maps.«fold/3»]
      refine ⟨.integer 0, fun d => ?_, fun k => by simp [kept] at k, by simp, by simp, fun _ _ => by simp [kept]⟩
      simp [Elixir.Module.Types.Descr.«bare_difference/3», Elixir.Module.Types.Descr.«fun_difference/2», keep,
        Erlang.erlang.«==/2», Erlang.erlang.«map_size/1», Lynx.Except.andAlso]
    · refine ⟨.atom "bdd_bot", fun d => ?_, fun k => by simp [kept] at k, by simp, by simp, fun _ _ => by simp [kept]⟩
      simp [Elixir.Module.Types.Descr.«bare_difference/3», Elixir.Module.Types.Descr.«list_difference/2»]
    · refine ⟨.atom "bdd_bot", fun d => ?_, fun k => by simp [kept] at k, by simp, by simp, fun _ _ => by simp [kept]⟩
      simp [Elixir.Module.Types.Descr.«bare_difference/3», Elixir.Module.Types.Descr.«tuple_difference/2»]
    · refine ⟨.atom "bdd_bot", fun d => ?_, fun k => by simp [kept] at k, by simp, by simp, fun _ _ => by simp [kept]⟩
      simp [Elixir.Module.Types.Descr.«bare_difference/3», Elixir.Module.Types.Descr.«map_difference/2»]

theorem Basic.static {M : List (Term × Term)} (basic : Basic M) : mapLookup M (.atom "dynamic") = Option.none := by
  cases h : mapLookup M (.atom "dynamic") with
  | none => rfl
  | some w => rcases basic.keys _ (by rw [h]; rfl) with e | e | e | e | e | e <;> simp at e

theorem Basic.field {M : List (Term × Term)} (basic : Basic M) {name : String} {w : Term}
    (h : mapLookup M (.atom name) = some w) : FieldOk name w := by
  by_cases b : name = "bitmap"
  · subst b; exact Or.inl ⟨rfl, basic.bitmap w h⟩
  by_cases a : name = "atom"
  · subst a
    obtain ⟨field, q, hq⟩ := basic.atom w h
    exact Or.inr (Or.inl ⟨rfl, field, q, by simpa [amem, h] using hq⟩)
  exact Or.inr (Or.inr ⟨b, a, basic.top name w b a h⟩)

theorem Basic.atomKey {M : List (Term × Term)} (basic : Basic M) {q w : Term} (h : mapLookup M q = some w) :
    ∃ name, q = .atom name := by
  rcases basic.keys q (by rw [h]; rfl) with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem basic_of {M : List (Term × Term)}
    (keys : ∀ q, (mapLookup M q).isSome → q = .atom "bitmap" ∨ q = .atom "atom" ∨ q = .atom "fun" ∨
      q = .atom "list" ∨ q = .atom "tuple" ∨ q = .atom "map")
    (fields : ∀ name w, mapLookup M (.atom name) = some w → FieldOk name w) : Basic M := by
  refine ⟨keys, fun w h => ?_, fun w h => ?_, fun name w b a h => ?_⟩
  · rcases fields _ w h with ⟨-, ok⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> first | exact ok | simp at e
  · rcases fields _ w h with ⟨e, -⟩ | ⟨-, field, q, hq⟩ | ⟨-, e, -⟩
    · simp at e
    · exact ⟨field, q, by simpa [amem, h] using hq⟩
    · simp at e
  · rcases fields name w h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, -, top⟩
    · exact absurd e b
    · exact absurd e a
    · exact top

/-- Folding the difference of basic types gives the basic type of the differences of their fields. -/
theorem fold_basic (A B C : List (Term × Term)) (bA : Basic A) (bB : Basic B) (g : Term → Term → Term → Term)
    (lookC : ∀ q, mapLookup C q =
      match (mapEntries B).find? (fun e => decide (compareExact (fuel q e.1) q e.1 = .eq)) with
      | some e => (mapLookup A e.1).bind fun v₁ =>
          if kept (e.1, g e.1 v₁ e.2) then some (g e.1 v₁ e.2) else Option.none
      | none => mapLookup A q)
    (dk : ∀ name x y, mapLookup A (.atom name) = some x → mapLookup B (.atom name) = some y →
      (∃ r, g (.atom name) x y = r ∧
          (kept (.atom name, r) = Bool.true → FieldOk name r) ∧
          (name = "bitmap" → ∃ a b : Nat, x = .integer a ∧ y = .integer b ∧ r = .integer ↑(a - (a &&& b))) ∧
          (name = "atom" → ∀ q, amemV (if kept (.atom name, r) then some r else Option.none) q =
            (amemV (some x) q && !amemV (some y) q)) ∧
          (name ≠ "bitmap" → name ≠ "atom" → kept (.atom name, r) = Bool.false))) :
    Basic C ∧ bits C = bits A - (bits A &&& bits B) ∧ (∀ q, amem C q = (amem A q && !amem B q)) ∧
      ∀ name, name ≠ "bitmap" → name ≠ "atom" → has C name = (has A name && !has B name) := by
  have look : ∀ name, mapLookup C (.atom name) =
      match mapLookup B (.atom name) with
      | some y => (mapLookup A (.atom name)).bind fun x =>
          if kept (.atom name, g (.atom name) x y) then some (g (.atom name) x y) else Option.none
      | none => mapLookup A (.atom name) := by
    intro name
    rw [lookC, find_atom]
    cases mapLookup B (.atom name) <;> rfl
  have keys : ∀ q, (mapLookup C q).isSome → (mapLookup A q).isSome := by
    intro q some
    rw [lookC] at some
    split at some
    · rename_i e hit
      have same : compareExact (fuel q e.1) q e.1 = .eq := by simpa using List.find?_some hit
      rw [mapLookup_congr same]
      cases h : mapLookup A e.1 <;> simp_all
    · exact some
  refine ⟨basic_of (fun q h => bA.keys q (keys q h)) fun name w h => ?_, ?_, fun q => ?_, fun name b a => ?_⟩
  · rw [look] at h
    cases hy : mapLookup B (.atom name) with
    | none => rw [hy] at h; exact bA.field h
    | some y =>
      rw [hy] at h
      cases hx : mapLookup A (.atom name) with
      | none => rw [hx] at h; cases h
      | some x =>
        rw [hx] at h
        obtain ⟨r, run, ok, -⟩ := dk name x y hx hy
        simp only [run, Option.bind_some] at h
        split at h
        · rename_i k; cases h; exact ok k
        · cases h
  · simp only [bits]
    rw [look]
    cases hy : mapLookup B (.atom "bitmap") with
    | none =>
      cases hx : mapLookup A (.atom "bitmap") with
      | none => simp
      | some x => obtain ⟨a, rfl, -⟩ := bA.bitmap x hx; simp
    | some y =>
      obtain ⟨b, rfl, -⟩ := bB.bitmap _ hy
      cases hx : mapLookup A (.atom "bitmap") with
      | none => simp
      | some x =>
        obtain ⟨a, rfl, -⟩ := bA.bitmap x hx
        obtain ⟨r, run, -, bm, -⟩ := dk "bitmap" _ _ hx hy
        obtain ⟨a', b', ea, eb, rfl⟩ := bm rfl
        simp only [Term.integer.injEq] at ea eb
        have ea' : a' = a := by omega
        have eb' : b' = b := by omega
        rw [ea', eb'] at run
        simp only [run, Option.bind_some]
        by_cases z : a - (a &&& b) = 0 <;> simp [kept, z]
  · simp only [amem]
    rw [look]
    cases hy : mapLookup B (.atom "atom") with
    | none => simp [amemV]
    | some y =>
      cases hx : mapLookup A (.atom "atom") with
      | none => simp [amemV]
      | some x =>
        obtain ⟨r, run, -, -, am, -⟩ := dk "atom" _ _ hx hy
        have := am rfl q
        simp only [run, Option.bind_some]
        rw [← this]
  · simp only [has]
    rw [look]
    cases hy : mapLookup B (.atom name) with
    | none => simp
    | some y =>
      cases hx : mapLookup A (.atom name) with
      | none => simp
      | some x =>
        obtain ⟨r, run, -, -, -, gone⟩ := dk name _ _ hx hy
        simp [run, gone b a]

/-- Differences of basic types are basic types of the differences of their fields. -/
theorem diff_basic (depth : Nat) (left : Term) (A B : List (Term × Term)) (bA : Basic A) (bB : Basic B)
    (hleft : left = .map A ∨ (left = .atom "term" ∧ B ≠ [] ∧
      Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map A))) :
    ∃ C, Elixir.Module.Types.Descr.«bare_difference/2» (Dispatcher.ofTable Erlang.program.fun_table (depth + 2))
        left (.map B) = .ok (.map C) ∧ Basic C ∧
      bits C = bits A - (bits A &&& bits B) ∧ (∀ q, amem C q = (amem A q && !amem B q)) ∧
      ∀ name, name ≠ "bitmap" → name ≠ "atom" → has C name = (has A name && !has B name) := by
  by_cases emptyB : B = []
  · subst emptyB
    rcases hleft with rfl | ⟨-, ne, -⟩
    rotate_left
    · exact absurd rfl ne
    refine ⟨A, ?_, bA, by simp [bits, mapLookup], fun q => by simp [amem, amemV, mapLookup],
      fun name _ _ => by simp [has, mapLookup]⟩
    unfold Elixir.Module.Types.Descr.«bare_difference/2»
    simp [Erlang.erlang.«==/2»]
  let g : Term → Term → Term → Term := fun k₀ v₁ v₂ =>
    match Elixir.Module.Types.Descr.«bare_difference/3» (Dispatcher.ofTable Erlang.program.fun_table depth) k₀ v₁ v₂ with
    | .ok w => w
    | .error _ => .nil
  obtain ⟨C, fold, lookC, -⟩ := difference_fold depth (.function false "Elixir.Module.Types.Descr" "bare_difference" 3 #[])
    g (mapEntries B) A (mapEntries_distinct B) (by
      intro e member v₁ found
      have hy := mapLookup_of_mem_mapEntries member
      obtain ⟨name, key⟩ := bA.atomKey found
      rw [key] at found hy ⊢
      obtain ⟨r, run, -⟩ := diff_key name v₁ e.2
        (bA.field found) (bB.field hy)
      rw [Erlang.program.«Elixir.Module.Types.Descr:bare_difference/3».pure, run]
      simp [g, run])
  have run : Elixir.Module.Types.Descr.«bare_difference/2» (Dispatcher.ofTable Erlang.program.fun_table (depth + 2))
      left (.map B) = .ok (.map C) := by
    rcases hleft with rfl | ⟨rfl, -, term⟩
    · unfold Elixir.Module.Types.Descr.«bare_difference/2»
      simp [Erlang.erlang.«==/2», unfold_map, static_map bA.static, static_map bB.static, emptyB]
      unfold Elixir.Module.Types.Descr.«dynamic_difference/3»
      simp [Erlang.erlang.«==/2», emptyB, Erlang.maps.«fold/3»]
      simpa using fold
    · unfold Elixir.Module.Types.Descr.«bare_difference/2»
      simp [Erlang.erlang.«==/2», unfold_map, static_map bB.static, emptyB]
      unfold Elixir.Module.Types.Descr.«dynamic_difference/3»
      simp [Erlang.erlang.«==/2», emptyB, Erlang.maps.«fold/3», term]
      simpa using fold
  have gval : ∀ name x y r, Elixir.Module.Types.Descr.«bare_difference/3»
      (Dispatcher.ofTable Erlang.program.fun_table depth) (.atom name) x y = .ok r → g (.atom name) x y = r := by
    intro name x y r h; simp [g, h]
  exact ⟨C, run, fold_basic A B C bA bB g lookC fun name x y hx hy => by
    obtain ⟨r, run, rest⟩ := diff_key name x y
      (bA.field hx) (bB.field hy)
    exact ⟨r, gval _ _ _ _ (run _), rest⟩⟩

/-- The intersection of two fields of basic types at the same key. -/
theorem inter_key (name : String) (x y : Term) (hx : FieldOk name x) (hy : FieldOk name y) :
    ∃ r, (∀ d, Elixir.Module.Types.Descr.«bare_intersection/3» d (.atom name) x y = .ok r) ∧
      (kept (.atom name, r) = Bool.true → FieldOk name r) ∧
      (name = "bitmap" → ∃ a b : Nat, x = .integer a ∧ y = .integer b ∧ r = .integer ↑(a &&& b)) ∧
      (name = "atom" → ∀ q, amemV (if kept (.atom name, r) then some r else Option.none) q =
        (amemV (some x) q && amemV (some y) q)) ∧
      (name ≠ "bitmap" → name ≠ "atom" → kept (.atom name, r) = Bool.true) := by
  rcases hx with ⟨rfl, a, rfl, a₁, a₂⟩ | ⟨rfl, ⟨p₁, S₁, rfl, set₁⟩, -⟩ | ⟨n₁, n₂, tx⟩
  · rcases hy with ⟨-, b, rfl, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · have le : a &&& b ≤ a := Nat.and_le_left
      refine ⟨.integer ↑(a &&& b), fun d => ?_, fun k => ?_, fun _ => ⟨a, b, rfl, rfl, rfl⟩, by simp, by simp⟩
      · simp [Elixir.Module.Types.Descr.«bare_intersection/3», Erlang.erlang.«band/2»]
      · simp [kept] at k
        exact Or.inl ⟨rfl, _, rfl, by omega, by omega⟩
    · simp at e
    · simp at e
  · rcases hy with ⟨e, -⟩ | ⟨-, ⟨p₂, S₂, rfl, set₂⟩, -⟩ | ⟨-, e, -⟩
    · simp at e
    · rcases atom_intersection p₁ S₁ p₂ S₂ set₁ set₂ with ⟨p, E, hE, setE, -, ne, mE⟩ | ⟨hE, mE⟩
      · have keep : kept (.atom "atom", .tuple #[.atom (if p then "union" else "negation"), .map E]) = Bool.true := by
          simp [kept]
        refine ⟨_, fun d => by simp [Elixir.Module.Types.Descr.«bare_intersection/3», hE],
          fun _ => Or.inr (Or.inl ⟨rfl, ⟨p, E, rfl, setE⟩, atom_nonempty p E ne⟩), by simp, fun _ q => ?_, by simp⟩
        rw [keep]; simp only [ite_true, amemV_field, mE]
      · refine ⟨.integer 0, fun d => by simp [Elixir.Module.Types.Descr.«bare_intersection/3», hE],
          fun k => by simp [kept] at k,
          by simp, fun _ q => ?_, by simp⟩
        have := mE q
        simp only [kept, amemV_field] at this ⊢
        simp [amemV, this]
    · simp at e
  · rcases hy with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, -, ty⟩
    · exact absurd e n₁
    · exact absurd e n₂
    rw [tx] at ty; cases ty
    refine ⟨x, fun d => ?_, fun _ => Or.inr (Or.inr ⟨n₁, n₂, tx⟩), fun e => absurd e n₁, fun e => absurd e n₂,
      fun _ _ => ?_⟩
    · rcases top_cases tx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have union : Elixir.Module.Types.Descr.«fun_repr_union/2» d (.map []) (.map []) = .ok (.map []) := by
          simp [Elixir.Module.Types.Descr.«fun_repr_union/2», Elixir.Module.Types.Descr.«symmetrical_merge/3»,
            Erlang.maps.«merge_with/3»]
        simp [Elixir.Module.Types.Descr.«bare_intersection/3», Elixir.Module.Types.Descr.«fun_intersection/2», union,
          Erlang.erlang.«==/2», Lynx.Except.andAlso]
      · simp [Elixir.Module.Types.Descr.«bare_intersection/3», Elixir.Module.Types.Descr.«list_intersection/2»]
      · simp [Elixir.Module.Types.Descr.«bare_intersection/3», Elixir.Module.Types.Descr.«tuple_intersection/2»]
      · simp [Elixir.Module.Types.Descr.«bare_intersection/3», Elixir.Module.Types.Descr.«map_intersection/2»]
    · rcases top_cases tx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [kept]

/-- Intersections of basic types are basic types of the intersections of their fields. -/
theorem find_isSome (M : List (Term × Term)) (q : Term) {e : Term × Term}
    (hit : (mapEntries M).find? (fun e => decide (compareExact (fuel q e.1) q e.1 = .eq)) = some e) :
    (mapLookup M q).isSome := by
  rw [← mapLookup_mapEntries]
  simp [mapLookup, hit]

theorem inter_basic (depth : Nat) (A B : List (Term × Term)) (bA : Basic A) (bB : Basic B) :
    ∃ C, Elixir.Module.Types.Descr.«bare_intersection/2» (Dispatcher.ofTable Erlang.program.fun_table (depth + 1))
        (.map A) (.map B) = .ok (.map C) ∧ Basic C ∧
      bits C = bits A &&& bits B ∧ (∀ q, amem C q = (amem A q && amem B q)) ∧
      ∀ name, name ≠ "bitmap" → name ≠ "atom" → has C name = (has A name && has B name) := by
  let g : Term → Term → Term → Term := fun k₀ v₁ v₂ =>
    match Elixir.Module.Types.Descr.«bare_intersection/3» (Dispatcher.ofTable Erlang.program.fun_table depth)
      k₀ v₁ v₂ with
    | .ok w => w
    | .error _ => .nil
  have gval : ∀ name x y r, Elixir.Module.Types.Descr.«bare_intersection/3»
      (Dispatcher.ofTable Erlang.program.fun_table depth) (.atom name) x y = .ok r → g (.atom name) x y = r := by
    intro name x y r h; simp [g, h]
  have ik := fun name x y (hx : mapLookup A (.atom name) = some x) (hy : mapLookup B (.atom name) = some y) =>
    inter_key name x y (bA.field hx) (bB.field hy)
  obtain ⟨I, runI, lookI⟩ := Erlang.maps.intersect_with_lookup
    (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) false "Elixir.Module.Types.Descr" "bare_intersection" #[] A B g (by
      intro e me y hy
      have hx := mapLookup_of_mem_mapEntries me
      obtain ⟨name, key⟩ := bA.atomKey hx
      rw [key] at hx hy ⊢
      obtain ⟨r, run, -⟩ := ik name e.2 y hx hy
      rw [Erlang.program.«Elixir.Module.Types.Descr:bare_intersection/3».pure, run, gval _ _ _ _ (run _)])
  obtain ⟨C, runC, lookC⟩ := Erlang.maps.filter_lookup
    (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) false "Elixir.Module.Types.Descr"
    "-symmetrical_intersection/3-fun-0-" #[] I kept (by
      intro e _
      rw [Erlang.program.«Elixir.Module.Types.Descr:-symmetrical_intersection/3-fun-0-/2».pure, keep_field])
  have run : Elixir.Module.Types.Descr.«bare_intersection/2»
      (Dispatcher.ofTable Erlang.program.fun_table (depth + 1)) (.map A) (.map B) = .ok (.map C) := by
    unfold Elixir.Module.Types.Descr.«bare_intersection/2»
    simp [getMapKeys_single, bA.static, bB.static]
    unfold Elixir.Module.Types.Descr.«symmetrical_intersection/3»
    simp [runI, runC]
  have look : ∀ name, mapLookup C (.atom name) =
      match mapLookup A (.atom name), mapLookup B (.atom name) with
      | some x, some y => if kept (.atom name, g (.atom name) x y) then some (g (.atom name) x y) else Option.none
      | _, _ => Option.none := by
    intro name
    rw [lookC, find_atom, lookI, find_atom]
    cases mapLookup A (.atom name) <;> cases hR : mapLookup B (.atom name) <;> simp [hR]
  have keys : ∀ q, (mapLookup C q).isSome → (mapLookup A q).isSome := by
    intro q some
    rw [lookC] at some
    split at some
    · rename_i e hit
      have hI := find_isSome I q hit
      rw [lookI] at hI
      split at hI
      · rename_i e' hit'
        exact find_isSome A q hit'
      · simp at hI
    · simp at some
  refine ⟨C, run, basic_of (fun q h => bA.keys q (keys q h)) fun name w h => ?_, ?_, fun q => ?_, fun name b a => ?_⟩
  · rw [look] at h
    cases hx : mapLookup A (.atom name) <;> cases hy : mapLookup B (.atom name) <;> rw [hx, hy] at h <;>
      try simp at h
    rename_i x y
    obtain ⟨r, run, ok, -⟩ := ik name x y hx hy
    simp only [gval _ _ _ _ (run _)] at h
    obtain ⟨k, rfl⟩ := h
    exact ok k
  · simp only [bits]
    rw [look]
    cases hx : mapLookup A (.atom "bitmap") with
    | none => simp
    | some x =>
      obtain ⟨a, rfl, -⟩ := bA.bitmap x hx
      cases hy : mapLookup B (.atom "bitmap") with
      | none => simp
      | some y =>
        obtain ⟨b, rfl, -⟩ := bB.bitmap _ hy
        obtain ⟨r, run, -, bm, -⟩ := ik "bitmap" _ _ hx hy
        obtain ⟨a', b', ea, eb, rfl⟩ := bm rfl
        simp only [Term.integer.injEq] at ea eb
        have ea' : a' = a := by omega
        have eb' : b' = b := by omega
        rw [ea', eb'] at run
        simp only [gval _ _ _ _ (run _)]
        by_cases z : a &&& b = 0 <;> simp [kept, z]
  · simp only [amem]
    rw [look]
    cases hx : mapLookup A (.atom "atom") with
    | none => simp [amemV]
    | some x =>
      cases hy : mapLookup B (.atom "atom") with
      | none => simp [amemV]
      | some y =>
        obtain ⟨r, run, -, -, am, -⟩ := ik "atom" _ _ hx hy
        have := am rfl q
        simp only [gval _ _ _ _ (run _)]
        rw [← this]
  · simp only [has]
    rw [look]
    cases hx : mapLookup A (.atom name) with
    | none => simp
    | some x =>
      cases hy : mapLookup B (.atom name) with
      | none => simp
      | some y =>
        obtain ⟨r, run, -, -, -, stay⟩ := ik name _ _ hx hy
        simp [gval _ _ _ _ (run _), stay b a]

/-- The top type is the basic type of every field. -/
theorem term_basic {T : List (Term × Term)} (term : Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T)) :
    Basic T ∧ bits T = 255 ∧ (∀ q, amem T q = Bool.true) ∧
      ∀ name, name ≠ "bitmap" → name ≠ "atom" → has T name = (topValue name).isSome := by
  have keyed := fun q t (h : mapLookup T q = some t) => term_keys term h
  have eqT := term
  simp only [Elixir.Module.Types.Descr.«unfolded_term/0»] at eqT
  cases eqT
  refine ⟨basic_of (fun q h => ?_) fun name w h => ?_, by simp [bits, mapLookup], fun q => ?_, fun name b a => ?_⟩
  · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
    rcases keyed q t ht with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  · rcases keyed _ w h with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ <;>
      simp only [Term.atom.injEq] at e <;> subst e
    · exact Or.inl ⟨rfl, 255, rfl, by omega, by omega⟩
    · obtain ⟨q, hq⟩ := fresh_atom []
      exact Or.inr (Or.inl ⟨rfl, ⟨false, [], rfl, by simp [Lynx.Sets.elements?]⟩, q, by simp [amemV, mapLookup]⟩)
    all_goals exact Or.inr (Or.inr ⟨by decide, by decide, rfl⟩)
  · simp [amem, amemV, mapLookup]
  · simp only [has]
    cases h : mapLookup _ (.atom name) with
    | none =>
      unfold topValue
      split <;> simp_all [mapLookup]
    | some t =>
      rcases keyed _ t h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;>
        simp only [Term.atom.injEq] at e <;> subst e <;> simp_all [topValue]

theorem bits_le {M : List (Term × Term)} (basic : Basic M) : bits M ≤ 255 := by
  simp only [bits]
  cases h : mapLookup M (.atom "bitmap") with
  | none => simp
  | some w => obtain ⟨b, rfl, -, le⟩ := basic.bitmap w h; simp; omega

/-- Basic types without bits, atoms, or top fields have no fields. -/
theorem basic_empty {M : List (Term × Term)} (basic : Basic M) (noBits : bits M = 0)
    (noAtoms : ∀ q, amem M q = Bool.false) (noTops : ∀ name, name ≠ "bitmap" → name ≠ "atom" → has M name = Bool.false) :
    M = [] := by
  apply nil_of_lookup_none
  intro q
  cases h : mapLookup M q with
  | none => rfl
  | some w =>
    obtain ⟨name, rfl⟩ := basic.atomKey h
    by_cases b : name = "bitmap"
    · subst b
      obtain ⟨n, rfl, n₁, -⟩ := basic.bitmap w h
      simp [bits, h] at noBits; omega
    by_cases a : name = "atom"
    · subst a
      obtain ⟨-, q', hq⟩ := basic.atom w h
      rw [noAtoms q'] at hq; cases hq
    · have := noTops name b a
      simp [has, h] at this

/-- The guard of the clauses that return a leaf when both operands are that leaf. -/
theorem leaf_guard {α : Type} (x y : Term) (body next : Unit → Except Exception α) :
    Lynx.Except.guard (Erlang.erlang.«=:=/2» y x) body next = if compareExact (fuel y x) y x = .eq then body () else next () := by
  by_cases h : compareExact (fuel y x) y x = .eq <;> simp [Erlang.erlang.«=:=/2», h, Term.true, Term.false]

/-- Terms exactly equal to a tuple of three elements are tuples of three exactly equal elements. -/
theorem exact_tuple3 {w a b c : Term} (h : compareExact (fuel w (.tuple #[a, b, c])) w (.tuple #[a, b, c]) = .eq) :
    ∃ a' b' c', w = .tuple #[a', b', c'] ∧ compareExact (fuel a' a) a' a = .eq ∧ compareExact (fuel b' b) b' b = .eq ∧
      compareExact (fuel c' c) c' c = .eq := by
  rw [compareExact_step] at h
  cases w <;> simp [Compare.compareStep] at h
  rename_i ws
  obtain ⟨l⟩ := ws
  match l, h with
  | [a', b', c'], h =>
    simp only [List.compareLex_cons_cons, List.compareLex_nil_nil, Ordering.then_eq_eq] at h
    exact ⟨a', b', c', rfl, h.2.1, h.2.2.1, h.2.2.2.1⟩
  | [], h => simp [List.compareLex] at h
  | [_], h => simp [List.compareLex] at h
  | [_, _], h => simp [List.compareLex] at h
  | _ :: _ :: _ :: _ :: _, h => simp [List.compareLex] at h

theorem exact_ne3 {y : Term} (h : ∀ a b c, y ≠ .tuple #[a, b, c]) {a b c : Term} :
    compareExact (fuel y (.tuple #[a, b, c])) y (.tuple #[a, b, c]) ≠ .eq := fun e =>
  let ⟨_, _, _, e', _⟩ := exact_tuple3 e
  h _ _ _ e'

theorem node_ne3 (h l c u d a b e : Term) :
    (compareExact (fuel (.tuple #[h, l, c, u, d]) (.tuple ⟨[a, b, e]⟩)) (.tuple #[h, l, c, u, d]) (.tuple ⟨[a, b, e]⟩) = .eq) = False :=
  eq_false (exact_ne3 (by simp))

theorem inter_term_right (d : Dispatcher) (e : Term) :
    Elixir.Module.Types.Descr.«bare_intersection/2» d e (.atom "term") = .ok e := by
  unfold Elixir.Module.Types.Descr.«bare_intersection/2»
  split <;> simp_all

theorem diff_term_right (d : Dispatcher) (e : Term) :
    Elixir.Module.Types.Descr.«bare_difference/2» d e (.atom "term") = .ok (.map []) := by
  unfold Elixir.Module.Types.Descr.«bare_difference/2»
  rfl

/-- Element types of lines: the top type or basic types. -/
def LElem (e : Term) : Prop := e = .atom "term" ∨ ∃ M, e = .map M ∧ Basic M

theorem tuple_top_bool (L : List (Term × Term)) : ∃ b, ∀ d,
    Elixir.Module.Types.Descr.«tuple_empty?/2» d (.tuple #[.integer 61102469, .atom "open", .nil]) (.map L) =
      .ok (boolAtom b) := by
  by_cases seen : L.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom "tuple") (.tuple #[.integer 61102469, .atom "open", .nil])) e.1) (.cons (.atom "tuple") (.tuple #[.integer 61102469, .atom "open", .nil])) e.1 = .eq)) = Bool.true
  · refine ⟨Bool.true, fun d => ?_⟩
    unfold Elixir.Module.Types.Descr.«tuple_empty?/2» Elixir.Module.Types.Descr.«bdd_empty?/3»
      Elixir.Module.Types.Descr.«bdd_line_top/1»
    simp [Elixir.Module.Types.Descr.«empty_bdd_seen_key/2», Erlang.erlang.«is_map_key/2», mapLookup_isSome_any, seen,
      Term.true, boolAtom]
  · have fresh : L.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom "tuple") (.tuple #[.integer 61102469, .atom "open", .nil])) e.1) (.cons (.atom "tuple") (.tuple #[.integer 61102469, .atom "open", .nil])) e.1 = .eq)) = Bool.false := by
      simpa using seen
    refine ⟨Bool.false, fun d => ?_⟩
    unfold Elixir.Module.Types.Descr.«tuple_empty?/2» Elixir.Module.Types.Descr.«bdd_empty?/3»
      Elixir.Module.Types.Descr.«bdd_line_top/1»
    simp [Elixir.Module.Types.Descr.«empty_bdd_seen_key/2», Erlang.erlang.«is_map_key/2», mapLookup_isSome_any, fresh,
      Term.false, Erlang.maps.«put/3»]
    simp [Elixir.Module.Types.Descr.«bdd_lines_empty?/6», Elixir.Module.Types.Descr.«bdd_line_intersection/4»,
    Elixir.Module.Types.Descr.«bdd_line_empty?/4», Elixir.Module.Types.Descr.«tuple_line_intersection/3»,
      Erlang.erlang.«length/1», Elixir.Module.Types.Descr.«tuple_sizes_strategy/4»,
      Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Except.andAlso, Elixir.Module.Types.Descr.«zip_intersection/4»,
      Erlang.lists.«reverse/2», Elixir.Module.Types.Descr.«tuple_line_empty?/4»,
      Elixir.Module.Types.Descr.«tuple_line_elements_empty?/2», any_nil, Erlang.erlang.«>=/2», boolAtom]

theorem map_top_bool (L : List (Term × Term)) : ∃ b, ∀ d,
    Elixir.Module.Types.Descr.«map_empty?/2» d (.tuple #[.integer 61102469, .atom "open", .nil]) (.map L) =
      .ok (boolAtom b) := by
  by_cases seen : L.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom "map") (.tuple #[.integer 61102469, .atom "open", .nil])) e.1) (.cons (.atom "map") (.tuple #[.integer 61102469, .atom "open", .nil])) e.1 = .eq)) = Bool.true
  · refine ⟨Bool.true, fun d => ?_⟩
    unfold Elixir.Module.Types.Descr.«map_empty?/2» Elixir.Module.Types.Descr.«bdd_empty?/3»
      Elixir.Module.Types.Descr.«bdd_line_top/1»
    simp [Elixir.Module.Types.Descr.«empty_bdd_seen_key/2», Erlang.erlang.«is_map_key/2», mapLookup_isSome_any, seen,
      Term.true, boolAtom]
  · have fresh : L.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom "map") (.tuple #[.integer 61102469, .atom "open", .nil])) e.1) (.cons (.atom "map") (.tuple #[.integer 61102469, .atom "open", .nil])) e.1 = .eq)) = Bool.false := by
      simpa using seen
    refine ⟨Bool.false, fun d => ?_⟩
    unfold Elixir.Module.Types.Descr.«map_empty?/2» Elixir.Module.Types.Descr.«bdd_empty?/3»
      Elixir.Module.Types.Descr.«bdd_line_top/1»
    simp [Elixir.Module.Types.Descr.«empty_bdd_seen_key/2», Erlang.erlang.«is_map_key/2», mapLookup_isSome_any, fresh,
      Term.false, Erlang.maps.«put/3»]
    rw [Elixir.Module.Types.Descr.«bdd_lines_empty?/6».eq_def]
    have line := line_inter_open d 61102469 .nil
    simp [line, Elixir.Module.Types.Descr.«bdd_line_intersection/4», Elixir.Module.Types.Descr.«bdd_lines_empty?/6»,
      Elixir.Module.Types.Descr.«bdd_line_empty?/4», Elixir.Module.Types.Descr.«map_line_empty?/4»,
      Elixir.Module.Types.Descr.«map_line_avoids_negs?/2», any_nil]
    rw [Elixir.Module.Types.Descr.«map_line_negs_empty?/4».eq_def]
    simp [boolAtom]

/-- The general clause of `tuple_line_empty?/4`: it computes the meets of the elements first, and skips the
negation when one of them is empty. -/
theorem line_cons (d : Dispatcher) (tag : String) (l : List Term) (k : Int) (ntag : String) (nl rest : List Term)
    (S : Term) (notTop : ¬(ntag = "open" ∧ nl = [])) (notLast : ¬(tag = "open" ∧ ntag = "closed" ∧ rest = [])) :
    Elixir.Module.Types.Descr.«tuple_line_negs_empty?/4» d (.atom tag) (Term.list l)
        (.cons (.tuple #[.integer k, .atom ntag, Term.list nl]) (Term.list rest)) S =
      if (tag = "closed" ∧ l.length < nl.length) ∨ (ntag = "closed" ∧ nl.length < l.length) then
        Elixir.Module.Types.Descr.«tuple_line_negs_empty?/4» d (.atom tag) (Term.list l) (Term.list rest) S
      else (Elixir.Module.Types.Descr.«tuple_elements_meets/4» d (Term.list l) (Term.list nl) .nil S).bind
        fun meets => match meets with
        | .atom "disjoint" =>
          Elixir.Module.Types.Descr.«tuple_line_negs_empty?/4» d (.atom tag) (Term.list l) (Term.list rest) S
        | meets => Lynx.Except.andAlso
          (Elixir.Module.Types.Descr.«tuple_elements_empty?/7» d .nil (.atom tag) (Term.list l) (Term.list nl) meets
            (Term.list rest) S)
          (Elixir.Module.Types.Descr.«tuple_empty_arity?/7» d (.integer l.length) (.integer nl.length) (.atom tag)
            (Term.list l) (.atom ntag) (Term.list rest) S) true := by
  rw [Elixir.Module.Types.Descr.«tuple_line_negs_empty?/4».eq_def]
  have listNil : ∀ xs : List Term, Term.list xs = .nil ↔ xs = [] := by
    intro xs; cases xs <;> simp [Term.list]
  split
  · rename_i heq; simp at heq
  · rename_i heq
    simp [listNil] at heq
    exact absurd ⟨heq.1.2.1, heq.1.2.2⟩ notTop
  · rename_i htag heq
    simp [listNil] at heq htag
    exact absurd ⟨htag, heq.1.2.1, heq.2⟩ notLast
  · rename_i heq _
    simp at heq
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := heq
    simp [Erlang.erlang.«==/2», Erlang.erlang.«</2», Erlang.erlang.«>/2», Lynx.Except.orElse,
      Lynx.Except.andAlso]
    by_cases tc : tag = "closed" <;> by_cases nc : ntag = "closed" <;>
      rcases Nat.lt_trichotomy l.length nl.length with h | h | h <;>
      simp [tc, nc, h, Int.compare_eq_lt, Int.compare_eq_gt, Nat.lt_irrefl, Nat.lt_asymm] <;>
      first | rfl | omega
  · rename_i h₄ _
    exact (h₄ _ _ _ _ rfl).elim

/-- `tuple_line_empty?/4` skips a negation of another size. -/
theorem line_size (d : Dispatcher) (tag : String) (l : List Term) (k : Int) (ntag : String) (nl rest : List Term)
    (S : Term) (notTop : ¬(ntag = "open" ∧ nl = [])) (notLast : ¬(tag = "open" ∧ ntag = "closed" ∧ rest = []))
    (cond : (tag = "closed" ∧ l.length < nl.length) ∨ (ntag = "closed" ∧ nl.length < l.length)) :
    Elixir.Module.Types.Descr.«tuple_line_negs_empty?/4» d (.atom tag) (Term.list l)
        (.cons (.tuple #[.integer k, .atom ntag, Term.list nl]) (Term.list rest)) S =
      Elixir.Module.Types.Descr.«tuple_line_negs_empty?/4» d (.atom tag) (Term.list l) (Term.list rest) S := by
  rw [line_cons d tag l k ntag nl rest S notTop notLast, ite_eq_left_of_eq_true _ _ (eq_true cond)]

/-- `tuple_line_empty?/4` skips a negation disjoint from the line. -/
theorem line_disjoint (d : Dispatcher) (tag : String) (l : List Term) (k : Int) (ntag : String) (nl rest : List Term)
    (S : Term) (notTop : ¬(ntag = "open" ∧ nl = [])) (notLast : ¬(tag = "open" ∧ ntag = "closed" ∧ rest = []))
    (cond : ¬((tag = "closed" ∧ l.length < nl.length) ∨ (ntag = "closed" ∧ nl.length < l.length)))
    (hms : Elixir.Module.Types.Descr.«tuple_elements_meets/4» d (Term.list l) (Term.list nl) .nil S =
      .ok (.atom "disjoint")) :
    Elixir.Module.Types.Descr.«tuple_line_negs_empty?/4» d (.atom tag) (Term.list l)
        (.cons (.tuple #[.integer k, .atom ntag, Term.list nl]) (Term.list rest)) S =
      Elixir.Module.Types.Descr.«tuple_line_negs_empty?/4» d (.atom tag) (Term.list l) (Term.list rest) S := by
  rw [line_cons d tag l k ntag nl rest S notTop notLast, ite_eq_right_of_eq_false _ _ (eq_false cond), hms]
  rfl

/-- `tuple_line_empty?/4` checks the elements of the line against a negation that meets it in each element. -/
theorem line_meets (d : Dispatcher) (tag : String) (l : List Term) (k : Int) (ntag : String) (nl rest : List Term)
    (S : Term) (notTop : ¬(ntag = "open" ∧ nl = [])) (notLast : ¬(tag = "open" ∧ ntag = "closed" ∧ rest = []))
    (cond : ¬((tag = "closed" ∧ l.length < nl.length) ∨ (ntag = "closed" ∧ nl.length < l.length))) (ms : Term)
    (hms : Elixir.Module.Types.Descr.«tuple_elements_meets/4» d (Term.list l) (Term.list nl) .nil S = .ok ms)
    (nd : ms ≠ .atom "disjoint") :
    Elixir.Module.Types.Descr.«tuple_line_negs_empty?/4» d (.atom tag) (Term.list l)
        (.cons (.tuple #[.integer k, .atom ntag, Term.list nl]) (Term.list rest)) S =
      Lynx.Except.andAlso
        (Elixir.Module.Types.Descr.«tuple_elements_empty?/7» d .nil (.atom tag) (Term.list l) (Term.list nl) ms
          (Term.list rest) S)
        (Elixir.Module.Types.Descr.«tuple_empty_arity?/7» d (.integer l.length) (.integer nl.length) (.atom tag)
          (Term.list l) (.atom ntag) (Term.list rest) S) true := by
  rw [line_cons d tag l k ntag nl rest S notTop notLast, ite_eq_right_of_eq_false _ _ (eq_false cond), hms]
  dsimp only [Except.bind]
  split
  · exact absurd rfl nd
  · rfl

theorem reverse_list (l t : List Term) :
    Erlang.lists.«reverse/2» (Term.list l) (Term.list t) = .ok (Term.list (l.reverse ++ t)) := by
  induction l generalizing t with
  | nil => simp [Erlang.lists.«reverse/2»]
  | cons h rest ih =>
    have := ih (h :: t)
    simp [Term.list, Erlang.lists.«reverse/2»] at this ⊢
    exact this

theorem reverse_tail (l : List Term) (t : Term) :
    Erlang.lists.«reverse/2» (Term.list l) t = .ok (l.foldl (fun a x => .cons x a) t) := by
  induction l generalizing t with
  | nil => simp [Erlang.lists.«reverse/2»]
  | cons h rest ih =>
    have := ih (.cons h t)
    simp [Erlang.lists.«reverse/2»] at this ⊢
    exact this

theorem list_reverse_append (l t : List Term) :
    Term.list (l.reverse ++ t) = l.foldl (fun a x => .cons x a) (Term.list t) := by
  induction l generalizing t with
  | nil => simp
  | cons h rest ih => simp [ih (h :: t), Term.list]

theorem reverse1_list (l : List Term) : Erlang.lists.«reverse/1» (Term.list l) = .ok (Term.list l.reverse) := by
  match l with
  | [] => rfl
  | [a] => rfl
  | [a, b] => rfl
  | a :: b :: c :: rest =>
    have := reverse_list (c :: rest) [b, a]
    simp only [Term.list] at this ⊢
    simp [Erlang.lists.«reverse/1», this, Term.list]

theorem meets_done (d : Dispatcher) (l S : Term) (acc : List Term) :
    Elixir.Module.Types.Descr.«tuple_elements_meets/4» d l .nil (Term.list acc) S = .ok (Term.list acc.reverse) := by
  rw [Elixir.Module.Types.Descr.«tuple_elements_meets/4».eq_def]
  exact reverse1_list acc

/-- One step of `tuple_elements_meets/4`, which meets the element `ty` with the negated element `nt`. -/
theorem meets_step (d : Dispatcher) (acc : List Term) (l : List Term) (nt : Term) (nl : List Term) (S ty : Term)
    (es : List Term) (hl : (l = [] ∧ ty = .atom "term" ∧ es = []) ∨ l = ty :: es) (meet : Term)
    (hmeet : Elixir.Module.Types.Descr.«bare_intersection/2» d ty nt = .ok meet) :
    (Elixir.Module.Types.Descr.«empty_seen?/2» d meet S = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«tuple_elements_meets/4» d (Term.list l) (.cons nt (Term.list nl)) (Term.list acc) S =
        .ok (.atom "disjoint")) ∧
    (Elixir.Module.Types.Descr.«empty_seen?/2» d meet S = .ok (.atom "false") →
      Elixir.Module.Types.Descr.«tuple_elements_meets/4» d (Term.list l) (.cons nt (Term.list nl)) (Term.list acc) S =
        Elixir.Module.Types.Descr.«tuple_elements_meets/4» d (Term.list es) (Term.list nl) (Term.list (meet :: acc))
          S) := by
  refine ⟨fun empty => ?_, fun full => ?_⟩ <;>
    rw [Elixir.Module.Types.Descr.«tuple_elements_meets/4».eq_def] <;>
    rcases hl with ⟨rfl, rfl, rfl⟩ | rfl
  all_goals simp [Term.list, isMember, *]

/-- One step of `tuple_elements_empty?/7`, which checks the element `ty` against the negated element `nt`, given
their meet. -/
theorem elements_step (d : Dispatcher) (acc : List Term) (tag : Term) (l : List Term) (nt : Term)
    (nl : List Term) (meet ms rest S ty : Term) (es : List Term)
    (hl : (l = [] ∧ ty = .atom "term" ∧ es = []) ∨ l = ty :: es) (diff : Term)
    (hdiff : Elixir.Module.Types.Descr.«bare_difference/2» d ty nt = .ok diff) :
    (Elixir.Module.Types.Descr.«empty_seen?/2» d diff S = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«tuple_elements_empty?/7» d (Term.list acc) tag (Term.list l)
        (.cons nt (Term.list nl)) (.cons meet ms) rest S =
      Elixir.Module.Types.Descr.«tuple_elements_empty?/7» d (Term.list (ty :: acc)) tag (Term.list es)
        (Term.list nl) ms rest S) ∧
    (Elixir.Module.Types.Descr.«empty_seen?/2» d diff S = .ok (.atom "false") →
      Elixir.Module.Types.Descr.«tuple_elements_empty?/7» d (Term.list acc) tag (Term.list l)
        (.cons nt (Term.list nl)) (.cons meet ms) rest S =
      Lynx.Except.andAlso
        (Elixir.Module.Types.Descr.«tuple_line_negs_empty?/4» d tag (Term.list (acc.reverse ++ diff :: es)) rest S)
        (Elixir.Module.Types.Descr.«tuple_elements_empty?/7» d (Term.list (meet :: acc)) tag (Term.list es)
          (Term.list nl) ms rest S) true) := by
  refine ⟨fun emptyD => ?_, fun fullD => ?_⟩ <;>
    rw [Elixir.Module.Types.Descr.«tuple_elements_empty?/7».eq_def] <;>
    rcases hl with ⟨rfl, rfl, rfl⟩ | rfl
  all_goals simp [Term.list, isMember, reverse_tail, list_reverse_append, *]

theorem dup_list (x : Term) : ∀ (n : Nat) (t : List Term),
    Erlang.lists.«duplicate/3» (Term.integer n) x (Term.list t) = .ok (Term.list (List.replicate n x ++ t)) := by
  intro n
  induction n with
  | zero => intro t; rw [Erlang.lists.«duplicate/3».eq_def]; simp
  | succ n ih =>
    intro t
    rw [Erlang.lists.«duplicate/3».eq_def]
    have := ih (x :: t)
    simp only [Term.list] at this
    split
    · rename_i h; simp at h; omega
    · simp [this, List.replicate_succ', List.append_assoc]

theorem dup_nat (x : Term) (n : Nat) :
    Erlang.lists.«duplicate/2» (.integer n) x = .ok (Term.list (List.replicate n x)) := by
  have := dup_list x n []
  simp only [List.append_nil, Term.list] at this
  simp [Erlang.lists.«duplicate/2», Erlang.erlang.«>=/2», Erlang.erlang.«and/2», this,
    Int.isGE_compare]

theorem fill_list (l : List Term) (k : Nat) (h : l.length ≤ k) :
    Elixir.Module.Types.Descr.«tuple_fill/2» (Term.list l) (.integer k) =
      .ok (Term.list (l ++ List.replicate (k - l.length) (Term.atom "term"))) := by
  have pad : ((k : Int) - (l.length : Int)) = ((k - l.length : Nat) : Int) := by omega
  have nonneg : ¬((k - l.length : Nat) : Int) < 0 := by omega
  simp [Elixir.Module.Types.Descr.«tuple_fill/2», pad, nonneg, dup_nat]

/-- `tuple_empty_sizes?/5` checks the closed tuples of each size from `i` below `m`. -/
theorem sizes_all (d : Dispatcher) (l : List Term) (m : Nat) (rest S : Term)
    (lines : ∀ i, l.length ≤ i → i < m → Elixir.Module.Types.Descr.«tuple_line_negs_empty?/4» d (.atom "closed")
      (Term.list (l ++ List.replicate (i - l.length) (Term.atom "term"))) rest S = .ok (Term.atom "true")) :
    ∀ i, l.length ≤ i → Elixir.Module.Types.Descr.«tuple_empty_sizes?/5» d (.integer i) (.integer m)
      (Term.list l) rest S = .ok (.atom "true") := by
  intro i le
  induction h : m - i generalizing i with
  | zero =>
    rw [Elixir.Module.Types.Descr.«tuple_empty_sizes?/5».eq_def]
    have : ¬(i : Int) < m := by omega
    simp [this]
  | succ k ih =>
    rw [Elixir.Module.Types.Descr.«tuple_empty_sizes?/5».eq_def]
    have lt : (i : Int) < m := by omega
    have next := ih (i + 1) (by omega) (by omega)
    simp only [Int.natCast_add, Int.natCast_one] at next
    simp [lt, fill_list l i le, lines i le (by omega), Lynx.Except.andAlso, next]

/-- `tuple_empty_arity?/7` holds for closed lines, or when the sizes and the larger open tuples are empty. -/
theorem arity_true (d : Dispatcher) (n m : Nat) (tag : String) (l : List Term) (ntag : String) (rest S : Term)
    (ok : tag = "closed" ∨ (Elixir.Module.Types.Descr.«tuple_empty_sizes?/5» d (.integer n) (.integer m)
      (Term.list l) rest S = .ok (.atom "true") ∧ (ntag = "open" ∨ (l.length ≤ m + 1 ∧
        Elixir.Module.Types.Descr.«tuple_line_negs_empty?/4» d (.atom "open")
          (Term.list (l ++ List.replicate (m + 1 - l.length) (Term.atom "term"))) rest S = .ok (Term.atom "true"))))) :
    Elixir.Module.Types.Descr.«tuple_empty_arity?/7» d (.integer n) (.integer m) (.atom tag) (Term.list l)
      (.atom ntag) rest S = .ok (.atom "true") := by
  rw [Elixir.Module.Types.Descr.«tuple_empty_arity?/7».eq_def]
  rcases ok with rfl | ⟨sizes, rfl | ⟨le, line⟩⟩
  · simp [Erlang.erlang.«==/2», Lynx.Except.orElse]
  · by_cases c : tag = "closed"
    · simp [Erlang.erlang.«==/2», Lynx.Except.orElse, c]
    · simp [Erlang.erlang.«==/2», Lynx.Except.orElse, c, sizes, Lynx.Except.andAlso]
  · by_cases c : tag = "closed"
    · simp [Erlang.erlang.«==/2», Lynx.Except.orElse, c]
    · have fill := fill_list l (m + 1) le
      simp only [Int.natCast_add, Int.natCast_one] at fill
      by_cases o : ntag = "open"
      · simp [Erlang.erlang.«==/2», Lynx.Except.orElse, c, sizes, Lynx.Except.andAlso, o]
      · simp [Erlang.erlang.«==/2», Lynx.Except.orElse, c, sizes, Lynx.Except.andAlso, o, fill, line]

/-- A negated top literal empties any line. -/
theorem line_top (d : Dispatcher) (tag l : Term) (k : Int) (rest S : Term) :
    Elixir.Module.Types.Descr.«tuple_line_negs_empty?/4» d tag l
      (.cons (.tuple #[.integer k, .atom "open", .nil]) rest) S = .ok (.atom "true") := by
  rw [Elixir.Module.Types.Descr.«tuple_line_negs_empty?/4».eq_def]
  split <;> simp_all

/-- Elements of lines that are not empty, at every call depth from `K`. -/
def Full (E : Term → Prop) (K : Nat) (S : List (Term × Term)) (e : Term) : Prop :=
  E e ∧ ∀ m, K ≤ m → Elixir.Module.Types.Descr.«empty_seen?/2» (D m) e (.map S) = .ok (.atom "false")

theorem full_term (ops : ElemOk E K P) (S : List (Term × Term)) [SeenP P S] : Full E K S (.atom "term") :=
  ⟨ops.term, fun m _ => by rw [Elixir.Module.Types.Descr.«empty_seen?/2».eq_def]; rfl⟩

theorem list_cons (x : Term) (xs : List Term) : Term.list (x :: xs) = .cons x (Term.list xs) := rfl

/-- Elements of lines and their meets with a negated literal, starting from `acc`: either some meet is empty at every
call depth from `K`, or all of them are full. -/
theorem meets_cases (ops : ElemOk E K P) (S : List (Term × Term)) [SeenP P S] : ∀ nl : List Term, (∀ e ∈ nl, E e) →
    ∀ acc l : List Term, (∀ e ∈ l, Full E K S e) →
    (∀ m, K ≤ m → Elixir.Module.Types.Descr.«tuple_elements_meets/4» (D m) (Term.list l) (Term.list nl)
      (Term.list acc) (.map S) = .ok (.atom "disjoint")) ∨
    ∃ ms : List Term, ms.length = nl.length ∧ (∀ e ∈ ms, Full E K S e) ∧ ∀ m, K ≤ m →
      Elixir.Module.Types.Descr.«tuple_elements_meets/4» (D m) (Term.list l) (Term.list nl) (Term.list acc)
        (.map S) = .ok (Term.list (acc.reverse ++ ms)) := by
  intro nl
  induction nl with
  | nil => intro _ acc l _; exact Or.inr ⟨[], rfl, by simp, fun m _ => by simpa using meets_done (D m) _ _ acc⟩
  | cons nt nl ih =>
    intro hnl acc l hl
    obtain ⟨ty, es, hshape, hty, hes⟩ : ∃ ty es, ((l = [] ∧ ty = .atom "term" ∧ es = []) ∨ l = ty :: es) ∧
        Full E K S ty ∧ ∀ e ∈ es, Full E K S e := by
      cases l with
      | nil => exact ⟨_, _, Or.inl ⟨rfl, rfl, rfl⟩, full_term ops S, by simp⟩
      | cons x xs => exact ⟨x, xs, Or.inr rfl, hl x List.mem_cons_self, fun e m => hl e (List.mem_cons_of_mem _ m)⟩
    have hnt := hnl nt List.mem_cons_self
    have hnl' : ∀ e ∈ nl, E e := fun e m => hnl e (List.mem_cons_of_mem _ m)
    obtain ⟨meet, lmeet, hmeet⟩ := ops.inter hty.1 hnt
    have step := fun m (hm : K ≤ m) => meets_step (D m) acc l nt nl (.map S) ty es hshape meet (hmeet m hm)
    rw [list_cons nt nl]
    obtain ⟨bm, em⟩ := ops.empty lmeet S
    cases bm
    · have fullMeet : Full E K S meet := ⟨lmeet, fun m' h' => by simpa [boolAtom] using em m' h'⟩
      rcases ih hnl' (meet :: acc) es hes with h | ⟨ms, hlen, hms, h⟩
      · exact Or.inl fun m hm => by rw [(step m hm).2 (fullMeet.2 m hm)]; exact h m hm
      · refine Or.inr ⟨meet :: ms, by simp [hlen], fun e me => ?_, fun m hm => ?_⟩
        · rcases List.mem_cons.mp me with rfl | me
          · exact fullMeet
          · exact hms e me
        · rw [(step m hm).2 (fullMeet.2 m hm), h m hm]
          simp
    · exact Or.inl fun m hm => (step m hm).1 (by simpa [boolAtom] using em m hm)

def Disj (t₁ t₂ : String) (n₁ n₂ : Nat) : Prop :=
  (t₁ = "closed" ∧ t₂ = "closed" ∧ n₁ ≠ n₂) ∨ (t₁ = "closed" ∧ t₂ = "open" ∧ n₁ < n₂) ∨
    (t₁ = "open" ∧ t₂ = "closed" ∧ n₂ < n₁)

theorem strategy_spec (t₁ t₂ : String) (g₁ : t₁ = "open" ∨ t₁ = "closed") (g₂ : t₂ = "open" ∨ t₂ = "closed")
    (n₁ n₂ : Nat) : ∃ v, Elixir.Module.Types.Descr.«tuple_sizes_strategy/4» (.atom t₁) (.integer n₁) (.atom t₂)
      (.integer n₂) = .ok v ∧ (v = .atom "disjoint" ↔ Disj t₁ t₂ n₁ n₂) := by
  unfold Elixir.Module.Types.Descr.«tuple_sizes_strategy/4»
  rcases g₁ with rfl | rfl <;> rcases g₂ with rfl | rfl <;> rcases Nat.lt_trichotomy n₁ n₂ with h | h | h <;>
    simp [Erlang.erlang.«/=/2», Erlang.erlang.«==/2», Disj, h, Int.compare_eq_lt,
      Int.compare_eq_gt, Erlang.erlang.«>=/2», Erlang.erlang.«</2», Erlang.erlang.«>/2», Int.isGE_compare] <;>
    first | omega | (have := Nat.le_of_lt h; have := Nat.not_lt.mpr (Nat.le_of_lt h); simp [*]) |
      (have : (n₁ : Int) ≠ n₂ := by omega
       have : n₁ ≠ n₂ := by omega
       simp [*])

end Elixir.STTDescrProofsTest

namespace Elixir.STTDescrProofsTest
open Lynx Lynx.Term BddProofs
open Classical in

/-- Lines check first whether some element is empty. -/
theorem elements_check (ops : ElemOk E K P) (S : List (Term × Term)) [SeenP P S] (l : List Term) (hl : ∀ e ∈ l, E e) :
    ∃ b, (∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«tuple_line_elements_empty?/2» (D m) (Term.list l) (.map S) =
      .ok (boolAtom b)) ∧ (b = Bool.false → ∀ e ∈ l, Full E K S e) := by
  have each : ∀ e ∈ l, ∃ b, ∀ m', K ≤ m' →
      Elixir.Module.Types.Descr.«empty_seen?/2» (D m') e (.map S) = .ok (boolAtom b) :=
    fun e me => ops.empty (hl e me) S
  classical
  let res : Term → Bool := fun e => if h : e ∈ l then Classical.choose (each e h) else Bool.false
  have hres : ∀ e ∈ l, ∀ m', K ≤ m' →
      Elixir.Module.Types.Descr.«empty_seen?/2» (D m') e (.map S) = .ok (boolAtom (res e)) := by
    intro e me m' h
    simp only [res, dite_eq_left me]
    exact Classical.choose_spec (each e me) m' h
  refine ⟨l.any res, fun m hm => ?_, fun no e me => ⟨hl e me, fun m' h => ?_⟩⟩
  · obtain ⟨n, rfl, hn⟩ := succ_of_le hm
    simp only [Elixir.Module.Types.Descr.«tuple_line_elements_empty?/2»]
    refine any_list _ _ _ _ res l fun x mx => ?_
    rw [Erlang.program.«Elixir.Module.Types.Descr:-tuple_line_elements_empty?/2-fun-0-/1».pure]
    simp only [Elixir.Module.Types.Descr.«-tuple_line_elements_empty?/2-fun-0-/2»]
    exact hres x mx n hn
  · have := List.any_eq_false.mp no e me
    rw [hres e me m' h]
    simp_all [boolAtom]

/-- Computations returning the same Boolean at every call depth from `K`. -/
def BoolAt (K : Nat) (f : Nat → Except Exception Term) : Prop :=
  ∃ b : Bool, ∀ m, K ≤ m → f m = .ok (boolAtom b)

@[simp] theorem andAlso_bool (a b : Bool) :
    Lynx.Except.andAlso (.ok (boolAtom a)) (.ok (boolAtom b)) Bool.true = .ok (boolAtom (a && b)) := by
  cases a <;> cases b <;> simp [boolAtom, Lynx.Except.andAlso]

/-- `subtype_static?/3` returns what `empty_difference_subtype?/3` does, unless both sides are the same. -/
theorem static_of_edsub {K : Nat} {a b Sm : Term}
    (h : BoolAt K (fun m => Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a b Sm)) :
    BoolAt K (fun m => Elixir.Module.Types.Descr.«subtype_static?/3» (D m) a b Sm) := by
  obtain ⟨s, hs⟩ := h
  by_cases same : compareExact (fuel b a) b a = .eq
  · refine ⟨Bool.true, fun m _ => ?_⟩
    dsimp only
    rw [Elixir.Module.Types.Descr.«subtype_static?/3».eq_def]
    simp [Erlang.erlang.«=:=/2», same, boolAtom]
  · refine ⟨s, fun m hm => ?_⟩
    dsimp only
    rw [Elixir.Module.Types.Descr.«subtype_static?/3».eq_def]
    simp [Erlang.erlang.«=:=/2», same]
    exact hs m hm

@[simp] theorem not_boolAtom (b : Bool) : Erlang.erlang.«not/1» (boolAtom b) = .ok (boolAtom !b) := by
  cases b <;> rfl

/-- `field_empty_seen?/3` of an element type returns a Boolean. -/
theorem field_empty_total (ops : ElemOk E K P) (S : List (Term × Term)) [SeenP P S] {t : Term} (ht : E t) (o : Bool) :
    ∃ b, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«field_empty_seen?/3» (D m) t (boolAtom o) (.map S) =
      .ok (boolAtom b)) := by
  cases o
  · obtain ⟨b, hb⟩ := ops.empty ht S
    exact ⟨b, fun m hm => by
      rw [Elixir.Module.Types.Descr.«field_empty_seen?/3».eq_def]
      simpa [boolAtom] using hb m hm⟩
  · exact ⟨Bool.false, fun m _ => by
      rw [Elixir.Module.Types.Descr.«field_empty_seen?/3».eq_def]
      simp [boolAtom]⟩

/-- `orddict:store/3` keeps fields. -/
theorem store_total (key f : Term) (hf : FieldValue E f) : ∀ l : List (Term × Term), (∀ e ∈ l, FieldValue E e.2) →
    ∃ l' : List (Term × Term), Erlang.orddict.«store/3» key f (fieldsTerm l) = .ok (fieldsTerm l') ∧
      ∀ e ∈ l', FieldValue E e.2
  | [], _ => ⟨[(key, f)], by rw [Erlang.orddict.«store/3».eq_def]; simp [fieldsTerm, Term.list],
      fun e me => by rw [List.mem_singleton.mp me]; exact hf⟩
  | (k, v) :: t, hl => by
    have ht : ∀ e ∈ t, FieldValue E e.2 := fun e me => hl e (List.mem_cons_of_mem _ me)
    rcases cmp : Term.compare (Term.fuel key k) key k
    · exact ⟨(key, f) :: (k, v) :: t, by
        rw [Erlang.orddict.«store/3».eq_def]; simp [fieldsTerm, Term.list, Erlang.erlang.«</2», cmp],
        fields_cons hf hl⟩
    · exact ⟨(key, f) :: t, by
        rw [Erlang.orddict.«store/3».eq_def]
        simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp],
        fields_cons hf ht⟩
    · obtain ⟨l', run, hl'⟩ := store_total key f hf t ht
      refine ⟨(k, v) :: l', ?_, fields_cons (hl _ List.mem_cons_self) hl'⟩
      have r := run
      simp only [fieldsTerm] at r
      rw [Erlang.orddict.«store/3».eq_def]
      simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp, r]

/-- `map_line_fields_empty_recur?/7` returns a Boolean: the field difference is empty, or the line with it is. -/
theorem recur_total (ops : ElemOk E K P) (dops : ElemDiff E K) (S : List (Term × Term)) [SeenP P S] (tag key negs : Term)
    {f₁ f₂ : Term} (h₁ : FieldValue E f₁) (h₂ : FieldValue E f₂) (fields : List (Term × Term))
    (hfs : ∀ e ∈ fields, FieldValue E e.2)
    (lineOk : ∀ l, (∀ e ∈ l, FieldValue E e.2) →
      BoolAt K (fun m => Elixir.Module.Types.Descr.«map_line_negs_empty?/4» (D m) tag (fieldsTerm l) negs (.map S))) :
    BoolAt K (fun m => Elixir.Module.Types.Descr.«map_line_fields_empty_recur?/7» (D m) key f₁ f₂ tag
      (fieldsTerm fields) negs (.map S)) := by
  obtain ⟨t₁, o₁, rfl, ht₁⟩ := h₁
  obtain ⟨t₂, o₂, rfl, ht₂⟩ := h₂
  obtain ⟨diff, ldiff, hdiff⟩ := dops.diff ht₁ ht₂
  obtain ⟨bd, ed⟩ := field_empty_total ops S ldiff (o₁ && !o₂)
  obtain ⟨l', store, hl'⟩ := store_total key (.tuple #[diff, boolAtom (o₁ && !o₂)]) ⟨diff, _, rfl, ldiff⟩ fields hfs
  obtain ⟨bl, hbl⟩ := lineOk l' hl'
  refine ⟨bd || bl, fun m hm => ?_⟩
  have hb := hbl m hm
  dsimp only at hb ⊢
  have flag : Lynx.Except.andAlso (pure (boolAtom o₁)) (Erlang.erlang.«not/1» (boolAtom o₂)) Bool.true =
      .ok (boolAtom (o₁ && !o₂)) := by
    cases o₁ <;> cases o₂ <;> simp [boolAtom, Lynx.Except.andAlso, Erlang.erlang.«not/1»]
  have e := ed m hm
  generalize (o₁ && !o₂) = od at e store flag
  rw [Elixir.Module.Types.Descr.«map_line_fields_empty_recur?/7».eq_def]
  simp only [hdiff m hm, flag]
  simp [e, store, hb]
  cases bd <;> cases bl <;> simp [boolAtom, Lynx.Except.orElse]

/-- A field of the left type that the right type covers: their difference is empty, or the right type
lacks the field and the field is empty. -/
def KeySub (d : Dispatcher) (B : List (Term × Term)) (q a : Term) (S : Term := .map []) : Prop :=
  (∃ b w, mapLookup B q = some b ∧ Elixir.Module.Types.Descr.«bare_difference/3» d q a b = .ok w ∧
    (w = .integer 0 ∨ w = .atom "bdd_bot" ∨
      Elixir.Module.Types.Descr.«empty_key?/3» d q w S = .ok (.atom "true"))) ∨
  (mapLookup B q = Option.none ∧ Elixir.Module.Types.Descr.«empty_key?/3» d q a S = .ok (.atom "true"))

theorem iterator_subS (d : Dispatcher) (B : List (Term × Term)) (S : Term) :
    ∀ es : List (Term × Term), (∀ e ∈ es, KeySub d B e.1 e.2 S) →
      (do
        let it ← Erlang.maps.«next/1» (Term.list (es.map fun (e : Term × Term) => .tuple #[e.1, e.2]))
        Elixir.Module.Types.Descr.«iterator_empty_difference_subtype?/3» d it (.map B) S) =
        .ok (.atom "true") := by
  intro es
  induction es with
  | nil =>
    intro _
    simp [Term.list, Erlang.maps.«next/1»]
    unfold Elixir.Module.Types.Descr.«iterator_empty_difference_subtype?/3»
    rfl
  | cons e rest ih =>
    intro all
    have tail := ih (fun e' m => all e' (by simp [m]))
    simp only [List.map, Term.list] at tail ⊢
    simp only [Erlang.maps.«next/1», Lynx.Except.ok_bind]
    rw [Elixir.Module.Types.Descr.«iterator_empty_difference_subtype?/3».eq_def]
    rcases all e (by simp) with ⟨b, w, hb, run, empty⟩ | ⟨hb, empty⟩
    · simp [getMapKeys_single, hb, run]
      rcases empty with h | h | h
      · simpa [h] using tail
      · simpa [h] using tail
      · refine ⟨?_, tail⟩
        by_cases h₀ : w = .integer 0
        · simp [h₀]
        · by_cases h₁ : w = .atom "bdd_bot"
          · simp [h₁]
          · right
            simp [h₀, h₁, h]
    · simp [getMapKeys_single, hb, empty, tail]

theorem find_entry {L : List (Term × Term)} {a : Term} {e : Term × Term}
    (hit : (mapEntries L).find? (fun e => decide (compareExact (fuel a e.1) a e.1 = .eq)) = some e) :
    compareExact (fuel a e.1) a e.1 = .eq ∧ mapLookup L a = some e.2 := by
  have qe : compareExact (fuel a e.1) a e.1 = .eq := by simpa using List.find?_some hit
  refine ⟨qe, ?_⟩
  rw [← mapLookup_mapEntries]
  simp [mapLookup, hit]

theorem find_none {L : List (Term × Term)} {a : Term}
    (hit : (mapEntries L).find? (fun e => decide (compareExact (fuel a e.1) a e.1 = .eq)) = none) : mapLookup L a = none := by
  rw [← mapLookup_mapEntries]
  simp [mapLookup, hit]

def isOpenTop : Term → Bool
  | .tuple ⟨[_, .atom "open", .nil]⟩ => Bool.true
  | _ => Bool.false

def arityOf : Term → Term → (Term → Bool) → Bool
  | .tuple ⟨[.atom "union", .map R]⟩, a, ρ => (mapLookup R a).elim Bool.false (eval ρ)
  | .tuple ⟨[.atom "negation", .map R]⟩, a, ρ => !(mapLookup R a).elim Bool.false (eval ρ)
  | _, _, _ => Bool.false

def OField (ok : Term → Prop) (x : Term) : Prop := (∃ k : Int, x = .tuple #[.integer k, .atom "open", .nil]) ∨ Bdd ok x

def denO (x : Term) (ρ : Term → Bool) : Bool := isOpenTop x || eval ρ x

theorem openTop_bdd {ok : Term → Prop} (okNot : ∀ t, ok t → ¬IsTop t) {x : Term} (wx : Bdd ok x) :
    isOpenTop x = Bool.false := by
  cases h : isOpenTop x
  · rfl
  · unfold isOpenTop at h
    split at h
    · exact absurd rfl (not_top_of_ok wx okNot _)
    · cases h

theorem denO_bdd {ok : Term → Prop} (okNot : ∀ t, ok t → ¬IsTop t) {x : Term} (wx : Bdd ok x) (ρ : Term → Bool) :
    denO x ρ = eval ρ x := by
  simp [denO, openTop_bdd okNot wx]

theorem denO_top (k : Term) (ρ : Term → Bool) : denO (.tuple #[k, .atom "open", .nil]) ρ = Bool.true := by
  simp [denO, isOpenTop]

theorem leaf_int {ok : Term → Prop} {k a b : Term} (w : Bdd ok (.tuple #[k, a, b])) : ∃ k' : Int, k = .integer k' := by
  rcases w.shape with e | e | ⟨k', a', b', e⟩ | ⟨h, l, c, u, d, e⟩
  · simp at e
  · simp at e
  · simp at e; exact ⟨k', e.1⟩
  · simp at e

/-- Exactly equal open fields mean the same. -/
theorem denO_exact {ok : Term → Prop} (okNot : ∀ t, ok t → ¬IsTop t) {x y : Term} (fx : OField ok x)
    (fy : OField ok y) (e : compareExact (fuel y x) y x = .eq) {ρ : Term → Bool} (resp : Resp ρ) : denO y ρ = denO x ρ := by
  have top : ∀ {a b k : Term}, compareExact (fuel a (.tuple #[k, .atom "open", .nil])) a (.tuple #[k, .atom "open", .nil]) = .eq → IsTop a := fun e' => by
    obtain ⟨a, b, c, rfl, -, e₂, e₃⟩ := exact_tuple3 e'
    simp only [compareExact_eq_atom, compareExact_eq_nil] at e₂ e₃
    subst e₂ e₃
    exact ⟨a, rfl⟩
  rcases fx with ⟨k, rfl⟩ | wx
  · obtain ⟨k', rfl⟩ := top (b := y) e
    rw [denO_top, denO_top]
  rcases fy with ⟨k, rfl⟩ | wy
  · obtain ⟨k', rfl⟩ := top (b := x) (Lynx.Term.compareExact_eq_symm e)
    obtain ⟨k'', rfl⟩ := leaf_int wx
    exact absurd ⟨_, rfl⟩ (okNot _ (Bdd.leaf_iff.mp wx))
  rw [denO_bdd okNot wx, denO_bdd okNot wy]
  exact (eval_congr_cmp wx resp (compare_eq_of_compareExact_eq _ _ (Lynx.Term.compareExact_eq_symm e))).symm

theorem bdd_ne_zero {ok : Term → Prop} {x : Term} (wx : Bdd ok x) : x ≠ .integer 0 := by
  rintro rfl; simp [Bdd] at wx

theorem drop_bdd {ok : Term → Prop} {q w : Term} (ww : Bdd ok w) (k : kept (q, w) = Bool.false) (ρ : Term → Bool) :
    eval ρ w = Bool.false := by
  rcases dropped k with h | h
  · exact absurd h (bdd_ne_zero ww)
  · rw [h]; rfl

theorem small_bit {b i : Nat} (le : b ≤ 255) (h : b.testBit i = Bool.true) : i < 8 := by
  refine Classical.byContradiction fun hi => ?_
  have : b < 2 ^ i := Nat.lt_of_lt_of_le (by omega : b < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_lt_two_pow this] at h
  cases h

theorem repr_diff_step (g : Term → Term → Term → Term) (acc : List (Term × Term)) (key v₂ : Term)
    (calls : ∀ v₁, mapLookup acc key = some v₁ →
      Elixir.Module.Types.Descr.«bdd_difference/2» v₁ v₂ = .ok (g key v₁ v₂)) :
    Elixir.Module.Types.Descr.«-fun_repr_difference/2-fun-0-/3» key v₂ (.map acc) =
      .ok (.map (differenceStep g acc (key, v₂))) := by
  unfold Elixir.Module.Types.Descr.«-fun_repr_difference/2-fun-0-/3»
  cases found : mapLookup acc key with
  | none => simp [getMapKeys_single, found, differenceStep]
  | some v₁ =>
    simp only [getMapKeys_single, found, Option.toList_some, calls v₁ found, Lynx.Except.ok_bind, member_dropped key,
      differenceStep]
    obtain ⟨e, member, same⟩ := (mapLookup_isSome acc key).mp (by simp [found])
    by_cases keep : kept (key, g key v₁ v₂) <;> simp [keep, Erlang.erlang.«is_map/1», Erlang.maps.«update/3»,
      Erlang.maps.«remove/2»]
    exact ⟨e.1, ⟨e.2, member⟩, same⟩

theorem repr_diff_fold (n : Nat) (g : Term → Term → Term → Term) (es acc : List (Term × Term))
    (distinct : es.Pairwise (fun a b => compareExact (fuel a.1 b.1) a.1 b.1 ≠ .eq))
    (calls : ∀ e ∈ es, ∀ v₁, mapLookup acc e.1 = some v₁ →
      Elixir.Module.Types.Descr.«bdd_difference/2» v₁ e.2 = .ok (g e.1 v₁ e.2)) :
    ∃ M, es.foldlM (fun acc entry =>
        (Dispatch.dispatch (D n) (.function false "Elixir.Module.Types.Descr" "-fun_repr_difference/2-fun-0-" 3 #[])
          #[entry.1, entry.2, acc] : Except Exception Term)) (.map acc) = .ok (.map M) ∧
      (∀ q, mapLookup M q =
        match es.find? (fun e => decide (compareExact (fuel q e.1) q e.1 = .eq)) with
        | some e => (mapLookup acc e.1).bind fun v₁ =>
            if kept (e.1, g e.1 v₁ e.2) then some (g e.1 v₁ e.2) else none
        | none => mapLookup acc q) ∧ M = es.foldl (differenceStep g) acc := by
  induction es generalizing acc with
  | nil => exact ⟨acc, rfl, fun q => rfl, rfl⟩
  | cons e rest ih =>
    have apart := List.pairwise_cons.mp distinct
    have step : (Dispatch.dispatch (D n) (.function false "Elixir.Module.Types.Descr" "-fun_repr_difference/2-fun-0-" 3 #[])
        #[e.1, e.2, .map acc] : Except Exception Term) = .ok (.map (differenceStep g acc e)) := by
      rw [dispatch_except, Erlang.program.«Elixir.Module.Types.Descr:-fun_repr_difference/2-fun-0-/3».pure,
        repr_diff_step g acc e.1 e.2 (calls e (List.mem_cons_self ..))]
    obtain ⟨M, run, look, explicit⟩ := ih (differenceStep g acc e) apart.2 (by
      intro e' member v₁ found
      rw [step_other g acc e e'.1 (fun same => apart.1 e' member (Lynx.Term.compareExact_eq_symm same))] at found
      exact calls e' (List.mem_cons_of_mem _ member) v₁ found)
    refine ⟨M, by simp only [List.foldlM_cons, step, Lynx.Except.ok_bind]; exact run, fun q => ?_,
      by rw [explicit]; rfl⟩
    rw [look q]
    by_cases same : compareExact (fuel q e.1) q e.1 = .eq
    · have absent : rest.find? (fun p => decide (compareExact (fuel q p.1) q p.1 = .eq)) = none := by
        rw [List.find?_eq_none]
        intro p member hit
        exact apart.1 p member (Lynx.Term.compareExact_eq_trans (Lynx.Term.compareExact_eq_symm same) (of_decide_eq_true hit))
      simp only [absent, List.find?_cons, same, decide_true]
      exact step_same g acc e q same
    · simp only [List.find?_cons, same, decide_false]
      cases hit : rest.find? (fun p => decide (compareExact (fuel q p.1) q p.1 = .eq)) with
      | none => exact step_other g acc e q same
      | some e' =>
        have qe' : compareExact (fuel q e'.1) q e'.1 = .eq := by simpa using List.find?_some hit
        have other : compareExact (fuel e'.1 e.1) e'.1 e.1 ≠ .eq := fun same' => same (Lynx.Term.compareExact_eq_trans qe' same')
        simp only
        rw [step_other g acc e e'.1 other]

def evalR (R : List (Term × Term)) (a : Term) (ρ : Term → Bool) : Bool := (mapLookup R a).elim Bool.false (eval ρ)

/-- Maps whose values are BDDs, with literals of each key satisfying `P`. -/
def AllBddP (P : Term → Term → Prop) (R : List (Term × Term)) : Prop :=
  ∀ q v, mapLookup R q = some v → Bdd (P q) v

abbrev AllBdd (R : List (Term × Term)) : Prop := AllBddP (fun _ _ => True) R

theorem repr_union_sem (n : Nat) {P : Term → Term → Prop} {R₁ R₂ : List (Term × Term)} (b₁ : AllBddP P R₁) (b₂ : AllBddP P R₂) :
    ∃ M, Elixir.Module.Types.Descr.«fun_repr_union/2» (D (n + 1)) (.map R₁) (.map R₂) = .ok (.map M) ∧ AllBddP P M ∧
      (∀ a ρ, Resp ρ → evalR M a ρ = (evalR R₁ a ρ || evalR R₂ a ρ)) ∧
      (∀ a, (mapLookup R₁ a).isSome → (mapLookup M a).isSome) ∧
      ∀ a, (mapLookup M a).isSome → (mapLookup R₁ a).isSome ∨ (mapLookup R₂ a).isSome := by
  let g : Term → Term → Term → Term := fun _ v₁ v₂ =>
    match Elixir.Module.Types.Descr.«bdd_union/2» v₁ v₂ with | .ok w => w | .error _ => .nil
  have gspec : ∀ k v₁ v₂, Bdd (P k) v₁ → Bdd (P k) v₂ →
      Elixir.Module.Types.Descr.«bdd_union/2» v₁ v₂ = .ok (g k v₁ v₂) ∧ Bdd (P k) (g k v₁ v₂) ∧
        ∀ ρ, Resp ρ → eval ρ (g k v₁ v₂) = (eval ρ v₁ || eval ρ v₂) := by
    intro k v₁ v₂ w₁ w₂
    obtain ⟨r, run, keep, sem⟩ := union_ok w₁ w₂
    have : g k v₁ v₂ = r := by simp [g, run]
    rw [this]
    exact ⟨run, keep _ w₁ w₂, sem⟩
  obtain ⟨out, run, look⟩ := Erlang.maps.merge_with_lookup (D (n + 1)) false "Elixir.Module.Types.Descr"
    "-fun_repr_union/2-fun-0-" #[] R₁ R₂ g (by
      intro e me v hv
      rw [Erlang.program.«Elixir.Module.Types.Descr:-fun_repr_union/2-fun-0-/3».pure]
      simp only [Elixir.Module.Types.Descr.«-fun_repr_union/2-fun-0-/3»]
      exact (gspec e.1 _ _ (b₁ _ _ hv) (b₂ _ _ (mapLookup_of_mem_mapEntries me))).1)
  have shape : ∀ a, (∃ v₁ v₂, mapLookup R₁ a = some v₁ ∧ mapLookup R₂ a = some v₂ ∧
      mapLookup out a = some (g a v₁ v₂)) ∨ (mapLookup R₂ a = none ∧ mapLookup out a = mapLookup R₁ a) ∨
      (mapLookup R₁ a = none ∧ mapLookup out a = mapLookup R₂ a) := by
    intro a
    rw [look a]
    cases hit : (mapEntries R₂).find? (fun e => decide (compareExact (fuel a e.1) a e.1 = .eq)) with
    | none => exact Or.inr (Or.inl ⟨find_none hit, rfl⟩)
    | some e =>
      obtain ⟨qe, h₂⟩ := find_entry hit
      cases h₁ : mapLookup R₁ e.1 with
      | none =>
        refine Or.inr (Or.inr ⟨by rw [mapLookup_congr qe]; exact h₁, by simp [h₁, h₂]⟩)
      | some v₁ =>
        exact Or.inl ⟨v₁, e.2, by rw [mapLookup_congr qe]; exact h₁, h₂, by simp [h₁]; rfl⟩
  refine ⟨out, by simp [Elixir.Module.Types.Descr.«fun_repr_union/2», Elixir.Module.Types.Descr.«symmetrical_merge/3», run],
    fun q v h => ?_, fun a ρ resp => ?_, fun a h => ?_, fun a h => ?_⟩
  rotate_left 2
  · rcases shape a with ⟨v₁, v₂, h₁, h₂, h₃⟩ | ⟨-, h₃⟩ | ⟨h₁, h₃⟩ <;> rw [h₃]
    · rfl
    · exact h
    · rw [h₁] at h; cases h
  · rcases shape a with ⟨v₁, v₂, h₁, h₂, h₃⟩ | ⟨-, h₃⟩ | ⟨-, h₃⟩ <;> rw [h₃] at h
    · simp [h₁]
    · exact Or.inl h
    · exact Or.inr h
  · rcases shape q with ⟨v₁, v₂, h₁, h₂, h₃⟩ | ⟨-, h₃⟩ | ⟨-, h₃⟩ <;> rw [h₃] at h
    · cases h; exact (gspec q _ _ (b₁ _ _ h₁) (b₂ _ _ h₂)).2.1
    · exact b₁ _ _ h
    · exact b₂ _ _ h
  · rcases shape a with ⟨v₁, v₂, h₁, h₂, h₃⟩ | ⟨h₂, h₃⟩ | ⟨h₁, h₃⟩ <;> simp only [evalR, h₃]
    · simp [h₁, h₂, (gspec a _ _ (b₁ _ _ h₁) (b₂ _ _ h₂)).2.2 ρ resp]
    · simp [h₂]
    · simp [h₁]

theorem repr_inter_sem (n : Nat) {P : Term → Term → Prop} {R₁ R₂ : List (Term × Term)} (b₁ : AllBddP P R₁) (b₂ : AllBddP P R₂) :
    ∃ M, Elixir.Module.Types.Descr.«fun_repr_intersection/2» (D (n + 1)) (.map R₁) (.map R₂) = .ok (.map M) ∧
      AllBddP P M ∧ (∀ a ρ, Resp ρ → evalR M a ρ = (evalR R₁ a ρ && evalR R₂ a ρ)) ∧
      ∀ a, (mapLookup M a).isSome → (mapLookup R₁ a).isSome := by
  let g : Term → Term → Term → Term := fun _ v₁ v₂ =>
    match Elixir.Module.Types.Descr.«bdd_intersection/2» v₁ v₂ with | .ok w => w | .error _ => .nil
  have gspec : ∀ k v₁ v₂, Bdd (P k) v₁ → Bdd (P k) v₂ →
      Elixir.Module.Types.Descr.«bdd_intersection/2» v₁ v₂ = .ok (g k v₁ v₂) ∧ Bdd (P k) (g k v₁ v₂) ∧
        ∀ ρ, Resp ρ → eval ρ (g k v₁ v₂) = (eval ρ v₁ && eval ρ v₂) := by
    intro k v₁ v₂ w₁ w₂
    obtain ⟨r, run, keep, sem⟩ := inter_ok w₁ w₂
    have : g k v₁ v₂ = r := by simp [g, run]
    rw [this]
    exact ⟨run, keep _ w₁ w₂, sem⟩
  obtain ⟨I, runI, lookI⟩ := Erlang.maps.intersect_with_lookup (D (n + 1)) false "Elixir.Module.Types.Descr"
    "-fun_repr_intersection/2-fun-0-" #[] R₁ R₂ g (by
      intro e me v hv
      rw [Erlang.program.«Elixir.Module.Types.Descr:-fun_repr_intersection/2-fun-0-/3».pure]
      simp only [Elixir.Module.Types.Descr.«-fun_repr_intersection/2-fun-0-/3»]
      exact (gspec e.1 _ _ (b₁ _ _ (mapLookup_of_mem_mapEntries me)) (b₂ _ _ hv)).1)
  obtain ⟨out, runO, lookO⟩ := Erlang.maps.filter_lookup (D (n + 1)) false "Elixir.Module.Types.Descr"
    "-symmetrical_intersection/3-fun-0-" #[] I kept (by
      intro e _
      rw [Erlang.program.«Elixir.Module.Types.Descr:-symmetrical_intersection/3-fun-0-/2».pure, keep_field])
  have shape : ∀ a, (∃ v₁ v₂, mapLookup R₁ a = some v₁ ∧ mapLookup R₂ a = some v₂ ∧
      mapLookup out a = if kept (a, g a v₁ v₂) then some (g a v₁ v₂) else none) ∨
      ((mapLookup R₁ a = none ∨ mapLookup R₂ a = none) ∧ mapLookup out a = none) := by
    intro a
    rw [lookO a]
    cases hitI : (mapEntries I).find? (fun e => decide (compareExact (fuel a e.1) a e.1 = .eq)) with
    | none =>
      have hI := find_none hitI
      rw [lookI a] at hI
      refine Or.inr ⟨?_, rfl⟩
      cases hit : (mapEntries R₁).find? (fun e => decide (compareExact (fuel a e.1) a e.1 = .eq)) with
      | none => exact Or.inl (find_none hit)
      | some e =>
        rw [hit] at hI
        obtain ⟨qe, -⟩ := find_entry hit
        right
        rw [mapLookup_congr qe]
        simpa using hI
    | some eI =>
      obtain ⟨qI, hI⟩ := find_entry hitI
      rw [lookI a] at hI
      cases hit : (mapEntries R₁).find? (fun e => decide (compareExact (fuel a e.1) a e.1 = .eq)) with
      | none => rw [hit] at hI; cases hI
      | some e =>
        rw [hit] at hI
        obtain ⟨qe, h₁⟩ := find_entry hit
        obtain ⟨v₂, h₂, value⟩ := Option.map_eq_some_iff.mp hI
        refine Or.inl ⟨e.2, v₂, h₁, by rw [mapLookup_congr qe]; exact h₂, ?_⟩
        have : kept eI = kept (a, g a e.2 v₂) := by unfold kept; rw [← value]
        show (if kept eI = Bool.true then some eI.2 else none) = _
        rw [this, ← value]
  refine ⟨out, ?_, fun q v h => ?_, fun a ρ resp => ?_, fun a h => ?_⟩
  rotate_left 3
  · rcases shape a with ⟨v₁, v₂, h₁, h₂, h₃⟩ | ⟨-, h₃⟩ <;> rw [h₃] at h
    · simp [h₁]
    · cases h
  · simp [Elixir.Module.Types.Descr.«fun_repr_intersection/2»]
    unfold Elixir.Module.Types.Descr.«symmetrical_intersection/3»
    simp [runI, runO]
  · rcases shape q with ⟨v₁, v₂, h₁, h₂, h₃⟩ | ⟨-, h₃⟩ <;> rw [h₃] at h
    · split at h
      · cases h; exact (gspec q _ _ (b₁ _ _ h₁) (b₂ _ _ h₂)).2.1
      · cases h
    · cases h
  · rcases shape a with ⟨v₁, v₂, h₁, h₂, h₃⟩ | ⟨h₁₂, h₃⟩
    · have sem := (gspec a _ _ (b₁ _ _ h₁) (b₂ _ _ h₂)).2.2 ρ resp
      by_cases k : kept (a, g a v₁ v₂) = Bool.true
      · simp [evalR, h₁, h₂, h₃, k, sem]
      · have := drop_bdd (ok := P a) (gspec a _ _ (b₁ _ _ h₁) (b₂ _ _ h₂)).2.1 (by simpa using k) ρ
        simp [evalR, h₁, h₂, h₃, k, ← sem, this]
    · rcases h₁₂ with h | h <;> simp [evalR, h, h₃]

theorem repr_diff_sem (n : Nat) {P : Term → Term → Prop} {R₁ R₂ : List (Term × Term)} (b₁ : AllBddP P R₁) (b₂ : AllBddP P R₂) :
    ∃ M, Elixir.Module.Types.Descr.«fun_repr_difference/2» (D n) (.map R₁) (.map R₂) = .ok (.map M) ∧
      AllBddP P M ∧ (∀ a ρ, Resp ρ → evalR M a ρ = (evalR R₁ a ρ && !evalR R₂ a ρ)) ∧
      ∀ a, (mapLookup M a).isSome → (mapLookup R₁ a).isSome := by
  let g : Term → Term → Term → Term := fun _ v₁ v₂ =>
    match Elixir.Module.Types.Descr.«bdd_difference/2» v₁ v₂ with | .ok w => w | .error _ => .nil
  have gspec : ∀ k v₁ v₂, Bdd (P k) v₁ → Bdd (P k) v₂ →
      Elixir.Module.Types.Descr.«bdd_difference/2» v₁ v₂ = .ok (g k v₁ v₂) ∧ Bdd (P k) (g k v₁ v₂) ∧
        ∀ ρ, Resp ρ → eval ρ (g k v₁ v₂) = (eval ρ v₁ && !eval ρ v₂) := by
    intro k v₁ v₂ w₁ w₂
    obtain ⟨r, run, keep, sem⟩ := diff_ok w₁ w₂
    have : g k v₁ v₂ = r := by simp [g, run]
    rw [this]
    exact ⟨run, keep _ w₁ w₂, sem⟩
  obtain ⟨M, run, look, -⟩ := repr_diff_fold n g (mapEntries R₂) R₁ (mapEntries_distinct R₂) (by
    intro e me v hv
    exact (gspec e.1 _ _ (b₁ _ _ hv) (b₂ _ _ (mapLookup_of_mem_mapEntries me))).1)
  have shape : ∀ a, (∃ v₁ v₂, mapLookup R₁ a = some v₁ ∧ mapLookup R₂ a = some v₂ ∧
      mapLookup M a = if kept (a, g a v₁ v₂) then some (g a v₁ v₂) else none) ∨
      (mapLookup R₁ a = none ∧ mapLookup M a = none) ∨ (mapLookup R₂ a = none ∧ mapLookup M a = mapLookup R₁ a) := by
    intro a
    rw [look a]
    cases hit : (mapEntries R₂).find? (fun e => decide (compareExact (fuel a e.1) a e.1 = .eq)) with
    | none => exact Or.inr (Or.inr ⟨find_none hit, rfl⟩)
    | some e =>
      obtain ⟨qe, h₂⟩ := find_entry hit
      cases h₁ : mapLookup R₁ e.1 with
      | none => exact Or.inr (Or.inl ⟨by rw [mapLookup_congr qe]; exact h₁, by simp [h₁]⟩)
      | some v₁ =>
        refine Or.inl ⟨v₁, e.2, by rw [mapLookup_congr qe]; exact h₁, h₂, ?_⟩
        simp only [h₁, Option.bind_some]
        rfl
  refine ⟨M, ?_, fun q v h => ?_, fun a ρ resp => ?_, fun a h => ?_⟩
  rotate_left 3
  · rcases shape a with ⟨v₁, v₂, h₁, h₂, h₃⟩ | ⟨-, h₃⟩ | ⟨-, h₃⟩ <;> rw [h₃] at h
    · simp [h₁]
    · cases h
    · exact h
  · simp only [Elixir.Module.Types.Descr.«fun_repr_difference/2», Erlang.maps.«fold/3»]
    simpa using run
  · rcases shape q with ⟨v₁, v₂, h₁, h₂, h₃⟩ | ⟨-, h₃⟩ | ⟨-, h₃⟩ <;> rw [h₃] at h
    · split at h
      · cases h; exact (gspec q _ _ (b₁ _ _ h₁) (b₂ _ _ h₂)).2.1
      · cases h
    · cases h
    · exact b₁ _ _ h
  · rcases shape a with ⟨v₁, v₂, h₁, h₂, h₃⟩ | ⟨h₁, h₃⟩ | ⟨h₂, h₃⟩
    · have sem := (gspec a _ _ (b₁ _ _ h₁) (b₂ _ _ h₂)).2.2 ρ resp
      by_cases k : kept (a, g a v₁ v₂) = Bool.true
      · simp [evalR, h₁, h₂, h₃, k, sem]
      · have := drop_bdd (ok := P a) (gspec a _ _ (b₁ _ _ h₁) (b₂ _ _ h₂)).2.1 (by simpa using k) ρ
        simp [evalR, h₁, h₂, h₃, k, ← sem, this]
    · simp [evalR, h₁, h₃]
    · simp [evalR, h₂, h₃]

def FunF (x : Term) : Prop :=
  ∃ (pos : Bool) (R : List (Term × Term)), x = .tuple #[.atom (if pos then "union" else "negation"), .map R] ∧ AllBdd R

theorem arity_tag (pos : Bool) (R : List (Term × Term)) (a : Term) (ρ : Term → Bool) :
    arityOf (.tuple #[.atom (if pos then "union" else "negation"), .map R]) a ρ = (pos == evalR R a ρ) := by
  cases pos <;> cases h : evalR R a ρ <;> simp_all [arityOf, evalR]

theorem size_cases (M : List (Term × Term)) :
    (Erlang.erlang.«map_size/1» (.map M) = .ok (.integer 0) ∧ ∀ q, mapLookup M q = none) ∨
      (∃ s : Nat, s ≠ 0 ∧ Erlang.erlang.«map_size/1» (.map M) = .ok (.integer s)) := by
  cases M with
  | nil => exact Or.inl ⟨rfl, fun q => by simp [mapLookup]⟩
  | cons e rest =>
    right
    refine ⟨_, ?_, rfl⟩
    simp [List.eraseDupsBy, List.eraseDupsBy.loop]
    exact fun h => loop_ne_nil _ _ _ [] h

theorem arity_union (R : List (Term × Term)) (a : Term) (ρ : Term → Bool) :
    arityOf (.tuple #[.atom "union", .map R]) a ρ = evalR R a ρ := by simp [arityOf, evalR]

theorem arity_neg (R : List (Term × Term)) (a : Term) (ρ : Term → Bool) :
    arityOf (.tuple #[.atom "negation", .map R]) a ρ = !evalR R a ρ := by simp [arityOf, evalR]

theorem size_cons (e : Term × Term) (rest : List (Term × Term)) :
    ∃ s : Nat, s ≠ 0 ∧ Erlang.erlang.«map_size/1» (.map (e :: rest)) = .ok (.integer s) := by
  rcases size_cases (e :: rest) with ⟨_, none⟩ | h
  · have := none e.1
    simp [mapLookup, Std.ReflCmp.compare_self] at this
  · exact h

/-- Function results: unions whose maps of arities are empty become `0`. -/
theorem fun_finish (pos : Bool) (M : List (Term × Term)) (bM : AllBdd M) (target : Term → (Term → Bool) → Bool)
    (sem : ∀ a ρ, Resp ρ → (pos == evalR M a ρ) = target a ρ) (e : Except Exception Term)
    (he₁ : pos = Bool.false → e = .ok (.tuple #[.atom "negation", .map M]))
    (he₂ : pos = Bool.true → M = [] → e = .ok (.integer 0))
    (he₃ : pos = Bool.true → M ≠ [] → e = .ok (.tuple #[.atom "union", .map M])) :
    ∃ w, e = .ok w ∧ (kept (.atom "fun", w) = Bool.true → FunF w ∧ ∀ a ρ, Resp ρ → arityOf w a ρ = target a ρ) ∧
      (kept (.atom "fun", w) = Bool.false → ∀ a ρ, Resp ρ → target a ρ = Bool.false) := by
  cases pos
  · exact ⟨_, he₁ rfl, fun _ => ⟨⟨Bool.false, M, rfl, bM⟩, fun a ρ resp => by
      rw [arity_neg, ← sem a ρ resp]; cases evalR M a ρ <;> rfl⟩, fun k => by simp [kept] at k⟩
  · cases M with
    | nil => exact ⟨_, he₂ rfl rfl, fun k => by simp [kept] at k, fun _ a ρ resp => by
        rw [← sem a ρ resp]; simp [evalR, mapLookup]⟩
    | cons x xs => exact ⟨_, he₃ rfl (by simp), fun _ => ⟨⟨Bool.true, _, rfl, bM⟩, fun a ρ resp => by
        rw [arity_union, ← sem a ρ resp]; cases evalR _ a ρ <;> rfl⟩, fun k => by simp [kept] at k⟩

/-- List literals whose element and tail types are `E`, including the top list literal. -/
def LLit (E : Term → Prop) (t : Term) : Prop :=
  ∃ (k : Int) (a b : Term), t = .tuple #[.integer k, a, b] ∧ E a ∧ E b

@[simp] theorem orElse_bool (a b : Bool) :
    Lynx.Except.orElse (.ok (boolAtom a)) (.ok (boolAtom b)) Bool.true = .ok (boolAtom (a || b)) := by
  cases a <;> cases b <;> simp [boolAtom, Lynx.Except.orElse]

def litsFun : Term := .function false "Elixir.Module.Types.Descr" "-non_empty_list_literals_intersection/2-fun-0-" 2 #[]

/-- Types whose list part `list_tail_unfold/1` removes stay element types. -/
def TailOk (E : Term → Prop) : Prop :=
  ∀ e, E e → ∃ e', (∀ m, 3 ≤ m → Elixir.Module.Types.Descr.«list_tail_unfold/1» (D m) e = .ok e') ∧ E e'

/-- Negated list literals remove what they cover of the tail of a line. -/
theorem negs_total (ops : ElemOk E K P) (dops : ElemDiff E K) (tail : TailOk E) (S : List (Term × Term)) [SeenP P S]
    {list : Term} (hlist : E list) :
    ∀ negs : List Term, (∀ t ∈ negs, LLit E t) → ∀ last, E last →
      BoolAt (K + 2) (fun m => Elixir.Module.Types.Descr.«list_line_negs_empty?/4» (D m) (Term.list negs) list last
        (.map S)) := by
  have pos := ops.pos
  intro negs
  induction negs with
  | nil =>
    intro _ last _
    exact ⟨Bool.false, fun m _ => by
      dsimp only
      rw [Elixir.Module.Types.Descr.«list_line_negs_empty?/4».eq_def]
      simp [boolAtom]⟩
  | cons N rest ih =>
    intro lits last hlast
    obtain ⟨k, nt, nl, rfl, hnt, hnl⟩ := lits _ List.mem_cons_self
    have ih' := ih fun t m => lits t (List.mem_cons_of_mem _ m)
    obtain ⟨bs, hbs⟩ := static_of_edsub (ops.sub hlist hnt S)
    cases bs
    · obtain ⟨b, hb⟩ := ih' last hlast
      refine ⟨b, fun m hm => ?_⟩
      have h₁ := hb m hm
      dsimp only at h₁ ⊢
      rw [Elixir.Module.Types.Descr.«list_line_negs_empty?/4».eq_def]
      simp [hbs m (by omega), boolAtom, isMember] at h₁ ⊢
      exact h₁
    · obtain ⟨t, ht, ht'⟩ := tail nl hnl
      obtain ⟨dd, hdd, rdd⟩ := dops.diff hlast ht'
      obtain ⟨be, hbe⟩ := ops.empty hdd S
      obtain ⟨b, hb⟩ := ih' dd hdd
      refine ⟨be || b, fun m hm => ?_⟩
      have h₁ := hb m hm
      have h₂ := hbe m (by omega)
      dsimp only at h₁ ⊢
      rw [Elixir.Module.Types.Descr.«list_line_negs_empty?/4».eq_def]
      simp only [] at h₁ ⊢
      simp [hbs m (by omega), boolAtom, isMember, ht m (by omega), rdd m (by omega)]
      rw [h₂, h₁, orElse_bool]
      cases be <;> cases b <;> rfl

@[simp] theorem boolAtom_true : boolAtom Bool.true = .atom "true" := rfl

@[simp] theorem boolAtom_false : boolAtom Bool.false = .atom "false" := rfl

theorem replace1_list (l : List Term) : ∀ (i : Nat) (v : Term), i < l.length →
    Elixir.List.«do_replace_at/3» (Term.list l) (.integer i) v = .ok (Term.list (l.set i v)) := by
  induction l with
  | nil => intro i v h; simp at h
  | cons x xs ih =>
    intro i v h
    cases i with
    | zero => simp [Term.list, Elixir.List.«do_replace_at/3»]
    | succ i =>
      have rest := ih i v (by have h' : i + 1 < xs.length + 1 := h; omega)
      have sub : Erlang.erlang.«-/2» (.integer ((i + 1 : Nat) : Int)) (.integer 1) = .ok (.integer (i : Int)) := by
        rw [Erlang.erlang.«-/2_integers»]; congr 2; omega
      rw [Elixir.List.«do_replace_at/3».eq_def]
      simp only [Term.list] at rest ⊢
      simp [rest, Term.list]

theorem replace_list (l : List Term) (i : Nat) (v : Term) (h : i < l.length) :
    Elixir.List.«replace_at/3» (Term.list l) (.integer i) v = .ok (Term.list (l.set i v)) := by
  have := replace1_list l i v h
  unfold Elixir.List.«replace_at/3»
  cases l with
  | nil => simp at h
  | cons x xs =>
    simp [Erlang.erlang.«is_list/1», Erlang.erlang.«is_integer/1», Lynx.Except.andAlso,
      Erlang.erlang.«</2», this, Term.list]
    have nlt : compare (i : Int) 0 ≠ .lt := fun e => by have := Int.compare_eq_lt.mp e; omega
    simp [nlt]

/-- Terms of the shape of recursive nodes, `{key, term, equations}`. -/
def IsNode (e : Term) : Prop := ∃ (k : Int) (x : Term) (S : List (Term × Term)), e = .tuple #[.integer k, x, .map S]

/-- Static types: the top type, maps without a dynamic part, or recursive nodes. -/
def Static (e : Term) : Prop :=
  e = .atom "term" ∨ (∃ X, e = .map X ∧ mapLookup X (.atom "dynamic") = Option.none) ∨ IsNode e

theorem bsl27 (x : Int) : Erlang.erlang.«bsl/2» (.integer x) (.integer 27) = .ok (.integer (x <<< (27 : Nat))) := rfl

theorem leaf_closed (l : List Term) : ∃ k : Int,
    Elixir.Module.Types.Descr.«bdd_leaf_new/2» (.atom "closed") (Term.list l) =
      .ok (.tuple #[.integer k, .atom "closed", Term.list l]) := by
  obtain ⟨hash, hrun, -⟩ := Erlang.erlang.phash2_range (Term.list l)
  have len := length_list l
  obtain ⟨v, key⟩ : ∃ v : Int, Elixir.Module.Types.Descr.«bdd_leaf_key/2» (Term.list l) (.integer hash) =
      .ok (.integer v) := by
    unfold Elixir.Module.Types.Descr.«bdd_leaf_key/2»
    cases l <;> simp only [Term.list] at len ⊢ <;>
      simp [Erlang.erlang.«is_list/1», len, bsl27]
  simp [Elixir.Module.Types.Descr.«bdd_leaf_new/2», hrun, key, Erlang.erlang.«-/2_integers»]

theorem edsub_term_right (d : Dispatcher) {a : Term} (Sm : Term)
    (ha : a = .atom "term" ∨ ∃ A, a = .map A ∧ mapLookup A (.atom "dynamic") = Option.none) :
    Elixir.Module.Types.Descr.«empty_difference_subtype?/3» d a (.atom "term") Sm = .ok (.atom "true") := by
  rw [Elixir.Module.Types.Descr.«empty_difference_subtype?/3».eq_def]
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · simp [getMapKeys]
  · simp [getMapKeys_single, sA]

/-- `empty_difference_subtype?/3` of a static map walks the fields of the left map. -/
theorem edsub_walk (d : Dispatcher) (A B : List (Term × Term)) (Sm : Term)
    (sA : mapLookup A (.atom "dynamic") = Option.none) :
    Elixir.Module.Types.Descr.«empty_difference_subtype?/3» d (.map A) (.map B) Sm = (do
      let it ← Erlang.maps.«next/1» (Term.list ((mapEntries A).map fun (e : Term × Term) => .tuple #[e.1, e.2]))
      Elixir.Module.Types.Descr.«iterator_empty_difference_subtype?/3» d it (.map B) Sm) := by
  rw [Elixir.Module.Types.Descr.«empty_difference_subtype?/3».eq_def]
  simp [getMapKeys_single, sA, Erlang.maps.«iterator/1»]

/-- `empty_difference_subtype?/3` of `term()` walks the fields of its unfolding. -/
theorem edsub_walk_term (d : Dispatcher) {T : List (Term × Term)} (B : List (Term × Term)) (Sm : Term)
    (term : Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T)) :
    Elixir.Module.Types.Descr.«empty_difference_subtype?/3» d (.atom "term") (.map B) Sm = (do
      let it ← Erlang.maps.«next/1» (Term.list ((mapEntries T).map fun (e : Term × Term) => .tuple #[e.1, e.2]))
      Elixir.Module.Types.Descr.«iterator_empty_difference_subtype?/3» d it (.map B) Sm) := by
  rw [Elixir.Module.Types.Descr.«empty_difference_subtype?/3».eq_def]
  simp [getMapKeys, term, Erlang.maps.«iterator/1»]

/-- `list_tail_unfold/1` of the top type: the top type without lists. -/
def tailTerm : List (Term × Term) :=
  [(.atom "bitmap", .integer 255), (.atom "tuple", .tuple #[.integer 61102469, .atom "open", .nil]),
    (.atom "fun", .tuple #[.atom "negation", .map []]),
    (.atom "map", .tuple #[.integer 61102469, .atom "open", .nil]),
    (.atom "atom", .tuple #[.atom "negation", .map []])]

theorem tailTerm_basic : Basic tailTerm := by
  refine basic_of (fun q h => ?_) fun name w h => ?_
  · obtain ⟨e, me, qe⟩ := (mapLookup_isSome _ _).mp h
    simp only [tailTerm, List.mem_cons, List.mem_nil_iff, or_false] at me
    rcases me with rfl | rfl | rfl | rfl | rfl <;> rw [(compareExact_eq_atom _ _).mp qe] <;> simp
  · have look : ∀ n, mapLookup tailTerm (.atom n) =
        if n = "bitmap" then some (.integer 255) else if n = "tuple" then
          some (.tuple #[.integer 61102469, .atom "open", .nil]) else if n = "fun" then
          some (.tuple #[.atom "negation", .map []]) else if n = "map" then
          some (.tuple #[.integer 61102469, .atom "open", .nil]) else if n = "atom" then
          some (.tuple #[.atom "negation", .map []]) else none := by
      intro n
      simp only [tailTerm, mapLookup, List.find?, equalExact_eq_decide]
      by_cases b : n = "bitmap" <;> by_cases t : n = "tuple" <;> by_cases f : n = "fun" <;>
        by_cases m : n = "map" <;> by_cases a : n = "atom" <;> simp_all
    rw [look] at h
    split at h
    · rename_i e; subst e; cases h; exact Or.inl ⟨rfl, 255, rfl, by decide, by decide⟩
    split at h
    · rename_i e; subst e; cases h; exact Or.inr (Or.inr ⟨by decide, by decide, rfl⟩)
    split at h
    · rename_i e; subst e; cases h; exact Or.inr (Or.inr ⟨by decide, by decide, rfl⟩)
    split at h
    · rename_i e; subst e; cases h; exact Or.inr (Or.inr ⟨by decide, by decide, rfl⟩)
    split at h
    · rename_i e; subst e; cases h
      exact Or.inr (Or.inl ⟨rfl, ⟨Bool.false, [], rfl, by simp [Lynx.Sets.elements?]⟩,
        atom_nonempty Bool.false [] (by simp)⟩)
    · cases h

def noList (M : List (Term × Term)) : List (Term × Term) :=
  M.filter fun e => !decide (compareExact (fuel (.atom "list") e.1) (.atom "list") e.1 = .eq)

theorem tail_map (d : Dispatcher) (M : List (Term × Term)) :
    Elixir.Module.Types.Descr.«list_tail_unfold/1» d (.map M) = .ok (.map (noList M)) := by
  unfold Elixir.Module.Types.Descr.«list_tail_unfold/1»
  simp [Erlang.maps.«remove/2», noList]

theorem noList_lookup (M : List (Term × Term)) (q : Term) (h : (mapLookup (noList M) q).isSome) :
    mapLookup (noList M) q = mapLookup M q := by
  simp only [noList, mapLookup_remove] at h ⊢
  split at h
  · simp at h
  · rename_i n; simp [n]

theorem Basic.noList {M : List (Term × Term)} (basic : Basic M) : Basic (noList M) := by
  refine basic_of (fun q h => basic.keys q (by rw [← noList_lookup M q h]; exact h)) fun name w h => ?_
  have := noList_lookup M (.atom name) (by rw [h]; rfl)
  rw [this] at h
  exact basic.field h

/-- Types with the fields of `tailTerm`, in any order, are basic. -/
theorem basic_of_lookup {T : List (Term × Term)} (h : ∀ q, mapLookup T q = mapLookup tailTerm q) : Basic T := by
  have b := tailTerm_basic
  refine ⟨fun q hq => b.keys q (by rw [← h]; exact hq), fun w hw => b.bitmap w (by rw [← h]; exact hw),
    fun w hw => ?_, fun name w nb na hw => b.top name w nb na (by rw [← h]; exact hw)⟩
  obtain ⟨af, q, hq⟩ := b.atom w (by rw [← h]; exact hw)
  exact ⟨af, q, by simpa [amem, h] using hq⟩

theorem lookup_tail_perm {T : List (Term × Term)}
    (h : ∀ name, mapLookup T (.atom name) = mapLookup tailTerm (.atom name))
    (keys : ∀ q, (mapLookup T q).isSome → ∃ name : String, q = .atom name) :
    ∀ q, mapLookup T q = mapLookup tailTerm q := by
  intro q
  by_cases a : ∃ name : String, q = .atom name
  · obtain ⟨name, rfl⟩ := a; exact h name
  · have n₁ : mapLookup T q = Option.none := by
      cases e : mapLookup T q with
      | none => rfl
      | some _ => exact absurd (keys q (by simp [e])) a
    have n₂ : mapLookup tailTerm q = Option.none := by
      cases e : mapLookup tailTerm q with
      | none => rfl
      | some w => exact absurd (tailTerm_basic.atomKey e) a
    rw [n₁, n₂]

end Elixir.STTDescrProofsTest
