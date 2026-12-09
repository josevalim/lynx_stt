module

public import Erlang.program
public import RecursiveNode

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

variable {E : Term → Prop} {K : Nat} {V : Type} {den : Term → V → Prop} {Safe : List (Term × Term) → Prop}

/-! Maps of values: keys to values, absent at the other keys. Keys are atoms, or keys of the other kinds that
map domains name, of which a map has any number. -/

/-- The kinds of keys of map domains, other than atoms. -/
def domKind (k : Fin 11) : String :=
  ["binary", "bitstring_no_binary", "float", "fun", "integer", "list", "map", "pid", "port", "reference",
    "tuple"][k]

inductive MKey where
  | atom (s : String)
  | dom (k : Fin 11) (i : Nat)
deriving DecidableEq

abbrev MW (V : Type) : Type := MKey → Option V

/-- The values a field allows at its key: absent when optional, or a value of its type. -/
def FieldSem (den : Term → V → Prop) (f : Term) (o : Option V) : Prop :=
  ∃ (t : Term) (opt : Bool), f = .tuple #[t, boolAtom opt] ∧ ((o = Option.none ∧ opt = Bool.true) ∨ ∃ x, o = some x ∧ den t x)

/-- The pairs of a list of domains. -/
def domFields : Term → List (Term × Term)
  | .cons (.tuple ⟨[k, t]⟩) rest => (k, t) :: domFields rest
  | _ => []

/-- The values a tag allows at the keys of a kind outside the fields of a literal: anything for open literals,
nothing for closed ones, and those of the domain of the kind, if any, for domains. -/
def TagSem (den : Term → V → Prop) (tag : Term) (kind : String) (o : Option V) : Prop :=
  match tag with
  | .atom t => t = "open" ∨ o = Option.none
  | t => FieldSem den (.tuple #[(mapLookup (domFields t) (.atom kind)).getD (.map []), .atom "true"]) o

/-- The values a map literal allows at an atom key: those of its field, or what its tag allows. -/
def FSem (den : Term → V → Prop) (tag : Term) (l : List (Term × Term)) (s : String) (o : Option V) : Prop :=
  match mapLookup l (.atom s) with
  | some f => FieldSem den f o
  | Option.none => TagSem den tag "atom" o

/-- Maps in a map literal of a tag and fields: atom keys hold what the literal allows, and the keys of other kinds
what its tag allows. -/
structure MSem (den : Term → V → Prop) (tag : Term) (l : List (Term × Term)) (w : (MW V)) : Prop where
  atoms : ∀ s, FSem den tag l s (w (.atom s))
  doms : ∀ k i, TagSem den tag (domKind k) (w (.dom k i))

instance {den : Term → V → Prop} {tag : Term} {l : List (Term × Term)} {w : MW V} :
    CoeFun (MSem den tag l w) (fun _ => ∀ s, FSem den tag l s (w (.atom s))) := ⟨MSem.atoms⟩

theorem tagSem_atom {tag kind : String} (o : Option V) :
    TagSem den (.atom tag) kind o ↔ (tag = "open" ∨ o = Option.none) := Iff.rfl

theorem MSem.of_atoms {tag : Term} {l l' : List (Term × Term)} {w : MW V} (m : MSem den tag l w)
    (h : ∀ s, FSem den tag l s (w (.atom s)) → FSem den tag l' s (w (.atom s))) : MSem den tag l' w :=
  ⟨fun s => h s (m s), m.doms⟩

theorem msem_congr {tag : Term} {l l' : List (Term × Term)} {w : MW V}
    (h : ∀ s, FSem den tag l s (w (.atom s)) ↔ FSem den tag l' s (w (.atom s))) : MSem den tag l w ↔ MSem den tag l' w :=
  ⟨fun m => m.of_atoms fun s => (h s).mp, fun m => m.of_atoms fun s => (h s).mpr⟩

theorem fieldSem_mk {t : Term} {opt : Bool} {o : Option V} :
    FieldSem den (.tuple #[t, boolAtom opt]) o ↔ ((o = Option.none ∧ opt = Bool.true) ∨ ∃ x, o = some x ∧ den t x) := by
  constructor
  · rintro ⟨t', opt', e, h⟩
    simp only [Term.tuple.injEq] at e
    have e₀ := congrArg (fun a : Array Term => a[0]?) e
    have e₁ := congrArg (fun a : Array Term => a[1]?) e
    simp at e₀ e₁
    subst e₀
    have : opt = opt' := by cases opt <;> cases opt' <;> simp_all [boolAtom]
    subst this
    exact h
  · intro h; exact ⟨t, opt, rfl, h⟩

/-- Meets of fields allow what both allow. -/
theorem fieldSem_meet {t₁ t₂ t : Term} {o₁ o₂ : Bool} (sem : ∀ x, den t x ↔ den t₁ x ∧ den t₂ x) (o : Option V) :
    FieldSem den (.tuple #[t, boolAtom (o₁ && o₂)]) o ↔
      FieldSem den (.tuple #[t₁, boolAtom o₁]) o ∧ FieldSem den (.tuple #[t₂, boolAtom o₂]) o := by
  simp only [fieldSem_mk]
  cases o with
  | none => cases o₁ <;> cases o₂ <;> simp
  | some x => simp [sem x]

/-- Differences of fields allow what the first allows and the second does not. -/
theorem fieldSem_diff {t₁ t₂ t : Term} {o₁ o₂ : Bool} (sem : ∀ x, den t x ↔ den t₁ x ∧ ¬den t₂ x) (o : Option V) :
    FieldSem den (.tuple #[t, boolAtom (o₁ && !o₂)]) o ↔
      FieldSem den (.tuple #[t₁, boolAtom o₁]) o ∧ ¬FieldSem den (.tuple #[t₂, boolAtom o₂]) o := by
  simp only [fieldSem_mk]
  cases o with
  | none => cases o₁ <;> cases o₂ <;> simp
  | some x => simp [sem x]

/-- `field_empty_seen?/3` finds fields that allow nothing. -/
theorem field_empty_sem (_ops : ElemOk E K) (_dops : ElemDiff E K) (esem : ElemSem E K V den Safe) {t : Term} (ht : E t) {o : Bool} {S : List (Term × Term)}
    (hS : Safe S) {m : Nat} (hm : K ≤ m) {b : Bool}
    (run : Elixir.Module.Types.Descr.«field_empty_seen?/3» (D m) t (boolAtom o) (.map S) = .ok (boolAtom b)) :
    b = Bool.true ↔ ∀ x, ¬FieldSem den (.tuple #[t, boolAtom o]) x := by
  cases o
  · simp only [boolAtom, Bool.false_eq_true, ite_false] at run
    rw [Elixir.Module.Types.Descr.«field_empty_seen?/3».eq_def] at run
    simp only at run
    rw [esem.empty ht hS hm run]
    simp only [fieldSem_mk]
    constructor
    · intro h x hx
      rcases hx with ⟨-, h'⟩ | ⟨y, -, hy⟩
      · cases h'
      · exact h y hy
    · intro h y hy
      exact h (some y) (Or.inr ⟨y, rfl, hy⟩)
  · simp only [boolAtom, ite_true] at run
    rw [Elixir.Module.Types.Descr.«field_empty_seen?/3».eq_def] at run
    simp at run
    have : b = Bool.false := by cases b <;> simp_all
    subst this
    simp only [Bool.false_eq_true, false_iff]
    exact fun h => h Option.none ((fieldSem_mk (opt := Bool.true)).mpr (Or.inl ⟨rfl, rfl⟩))


/-- `field_empty_seen?/3` answers true only for fields that allow nothing, under sound element checks. -/
theorem field_empty_sound (esem : ElemSound E K V den Safe) {t : Term} (ht : E t) {o : Bool} {S : List (Term × Term)}
    (hS : Safe S) {m : Nat} (hm : K ≤ m)
    (run : Elixir.Module.Types.Descr.«field_empty_seen?/3» (D m) t (boolAtom o) (.map S) = .ok (.atom "true")) :
    ∀ x, ¬FieldSem den (.tuple #[t, boolAtom o]) x := by
  cases o
  · simp only [boolAtom, Bool.false_eq_true, ite_false] at run
    rw [Elixir.Module.Types.Descr.«field_empty_seen?/3».eq_def] at run
    simp only at run
    have h := esem.sound ht hS hm run
    simp only [fieldSem_mk]
    intro x hx
    rcases hx with ⟨-, h'⟩ | ⟨y, -, hy⟩
    · cases h'
    · exact h y hy
  · simp only [boolAtom, ite_true] at run
    rw [Elixir.Module.Types.Descr.«field_empty_seen?/3».eq_def] at run
    simp at run

theorem fresh_name (names : List String) : ∃ s : String, s ∉ names := by
  have le : ∀ (names : List String), ∀ n ∈ names, n.length ≤ (names.map String.length).sum := by
    intro names
    induction names with
    | nil => simp
    | cons x xs ih =>
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · simp
      · have := ih n hn; simp; omega
  refine ⟨String.ofList (List.replicate (names.map String.length).sum.succ 'a'), fun h => ?_⟩
  have := le names _ h
  simp at this
  omega

theorem atoms_cmp (a b : String) : Term.compare (Term.fuel (.atom a) (.atom b)) (.atom a) (.atom b) = compare a b :=
  Term.compare_atoms a b

/-- Fields of value maps: atom keys in increasing order, holding fields of element types. -/
def FieldsV (E : Term → Prop) (l : List (Term × Term)) : Prop :=
  (∀ e ∈ l, (∃ s : String, e.1 = .atom s) ∧ FieldValue E e.2) ∧
    l.Pairwise (fun a b => Term.compare (Term.fuel a.1 b.1) a.1 b.1 = .lt)

/-- Fields that allow some value at their key. -/
def Inhabited (den : Term → V → Prop) (l : List (Term × Term)) : Prop := ∀ e ∈ l, ∃ o, FieldSem den e.2 o

theorem lookup_cons_atom (a s : String) (f : Term) (t : List (Term × Term)) :
    mapLookup ((.atom a, f) :: t) (.atom s) = if a = s then some f else mapLookup t (.atom s) := by
  unfold mapLookup
  simp only [equalExact_eq_decide]
  by_cases h : a = s
  · subst h; simp
  · have : ¬compare s a = .eq := fun e => h (Std.compare_eq_iff_eq.mp e).symm
    simp [this, h]

theorem lookup_append (A B : List (Term × Term)) (k : Term) :
    mapLookup (A ++ B) k = (mapLookup A k).or (mapLookup B k) := by
  unfold mapLookup
  simp only [equalExact_eq_decide]
  rw [List.find?_append]
  cases A.find? (fun entry => decide (compareExact (fuel k entry.1) k entry.1 = .eq)) <;> simp

theorem lookup_mem {l : List (Term × Term)} {k f : Term} (h : mapLookup l k = some f) : ∃ e ∈ l, e.2 = f := by
  unfold mapLookup at h
  simp only [equalExact_eq_decide] at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨e, List.mem_of_find?_eq_some he, rfl⟩

theorem lookup_none {l : List (Term × Term)} {s : String} (h : ∀ e ∈ l, e.1 ≠ .atom s) :
    mapLookup l (.atom s) = Option.none := by
  unfold mapLookup
  simp only [equalExact_eq_decide]
  simp only [Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]
  intro e he eq
  exact h e he ((atom_compareExact_eq s e.1).mp eq)

theorem fsem_cons_self (tag : Term) (a : String) (f : Term) (t : List (Term × Term)) (o : Option V) :
    FSem den tag ((.atom a, f) :: t) a o ↔ FieldSem den f o := by
  simp [FSem, lookup_cons_atom]

theorem fsem_cons_ne {tag : Term} {a s : String} (h : a ≠ s) (f : Term) (t : List (Term × Term)) (o : Option V) :
    FSem den tag ((.atom a, f) :: t) s o ↔ FSem den tag t s o := by
  simp [FSem, lookup_cons_atom, h]

theorem fsem_none {tag s : String} {l : List (Term × Term)} (h : mapLookup l (.atom s) = Option.none) (o : Option V) :
    FSem den (.atom tag) l s o ↔ (tag = "open" ∨ o = Option.none) := by
  simp [FSem, TagSem, h]

/-- Tags allow keys outside fields to be absent. -/
theorem tagSem_none (tag : Term) (kind : String) : TagSem den tag kind Option.none := by
  unfold TagSem
  split
  · exact Or.inr rfl
  · exact ⟨_, Bool.true, rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- Element types hold the empty type, which has no values. -/
theorem sem_none (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) :
    E (.map []) ∧ ∀ v, ¬den (.map []) v := by
  obtain ⟨c, hc, run⟩ := dops.diff ops.term ops.term
  have e := run K (Nat.le_refl K)
  rw [diff_term_right] at e
  cases e
  exact ⟨hc, fun v h => by have := (esem.diff ops.term ops.term (Nat.le_refl K) (diff_term_right _ _) v).mp h; exact this.2 this.1⟩

/-- The type a tag gives the keys of a kind outside the fields of a literal. -/
def tagType (tag : Term) (kind : String) : Term :=
  match tag with
  | .atom t => if t = "open" then .atom "term" else .map []
  | t => (mapLookup (domFields t) (.atom kind)).getD (.map [])

/-- The field a tag gives the atom keys outside a map literal. -/
def tagField (tag : Term) : Term := .tuple #[tagType tag "atom", .atom "true"]

/-- The kinds of keys that map domains name. -/
def domainKinds : List String :=
  ["atom", "binary", "bitstring_no_binary", "float", "fun", "integer", "list", "map", "pid", "port", "reference",
    "tuple"]

/-- Domains of value maps: kinds of keys in increasing order, holding element types. -/
def DomsV (E : Term → Prop) (dl : List (Term × Term)) : Prop :=
  (∀ e ∈ dl, (∃ s, e.1 = .atom s ∧ s ∈ domainKinds) ∧ E e.2) ∧
    dl.Pairwise (fun a b => Term.compare (Term.fuel a.1 b.1) a.1 b.1 = .lt)

/-- Tags of value maps: open, closed, or domains. -/
def TagV (E : Term → Prop) (tag : Term) : Prop :=
  tag = .atom "open" ∨ tag = .atom "closed" ∨ ∃ dl, tag = fieldsTerm dl ∧ DomsV E dl

theorem domFields_fieldsTerm : ∀ dl : List (Term × Term), domFields (fieldsTerm dl) = dl
  | [] => by simp [fieldsTerm, Term.list, domFields]
  | (a, b) :: t => by
    simp only [fieldsTerm_cons, domFields]
    rw [domFields_fieldsTerm t]

theorem tagType_dom (dl : List (Term × Term)) (kind : String) :
    tagType (fieldsTerm dl) kind = (mapLookup dl (.atom kind)).getD (.map []) := by
  have h := domFields_fieldsTerm dl
  have ne := fieldsTerm_ne_atom dl
  generalize fieldsTerm dl = T at h ne
  unfold tagType
  split
  · exact absurd rfl (ne _)
  · rw [h]

theorem tagSem_dom (dl : List (Term × Term)) (kind : String) (o : Option V) :
    TagSem den (fieldsTerm dl) kind o ↔ FieldSem den (.tuple #[(mapLookup dl (.atom kind)).getD (.map []), .atom "true"]) o := by
  have h := domFields_fieldsTerm dl
  have ne := fieldsTerm_ne_atom dl
  generalize fieldsTerm dl = T at h ne
  unfold TagSem
  split
  · exact absurd rfl (ne _)
  · rw [h]

theorem fieldSem_tag (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {tag : String}
    (g : tag = "open" ∨ tag = "closed") (o : Option V) :
    FieldSem den (tagField (.atom tag)) o ↔ (tag = "open" ∨ o = Option.none) := by
  have hterm := esem.term
  have hnone := (sem_none ops dops esem).2
  have e : tagField (.atom tag) = .tuple #[if tag = "open" then .atom "term" else .map [], boolAtom Bool.true] := rfl
  rw [e, fieldSem_mk]
  rcases g with rfl | rfl
  · cases o <;> simp [hterm]
  · cases o <;> simp [hnone]

/-- The default field of a tag holds what the tag allows at atom keys outside the fields of a literal. -/
theorem fieldSem_tagV (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {tag : Term}
    (g : TagV E tag) (o : Option V) : FieldSem den (tagField tag) o ↔ TagSem den tag "atom" o := by
  rcases g with rfl | rfl | ⟨dl, rfl, -⟩
  · exact (fieldSem_tag ops dops esem (Or.inl rfl) o).trans (tagSem_atom o).symm
  · exact (fieldSem_tag ops dops esem (Or.inr rfl) o).trans (tagSem_atom o).symm
  · rw [tagField, tagType_dom, tagSem_dom]

/-- The types of the keys of a tag are of a class with the top type and the empty type. -/
theorem tagType_valueP {P : Term → Prop} (pT : P (.atom "term")) (pN : P (.map [])) {tag : Term} (g : TagV P tag)
    (kind : String) : P (tagType tag kind) := by
  rcases g with rfl | rfl | ⟨dl, rfl, dv⟩
  · exact pT
  · exact pN
  · rw [tagType_dom]
    cases h : mapLookup dl (.atom kind) with
    | none => exact pN
    | some t =>
      obtain ⟨e, me, rfl⟩ := lookup_mem h
      exact (dv.1 e me).2

theorem tagType_value (ops : ElemOk E K) {tag : Term} (g : TagV E tag) (kind : String) : E (tagType tag kind) :=
  tagType_valueP ops.term ops.none g kind

theorem tagFieldV_value (ops : ElemOk E K) {tag : Term} (g : TagV E tag) : FieldValue E (tagField tag) :=
  ⟨_, Bool.true, rfl, tagType_value ops g "atom"⟩

theorem find_dom (a : String) : ∀ {dl : List (Term × Term)}, DomsV E dl →
    Erlang.orddict.«find/2» (.atom a) (fieldsTerm dl) =
      match mapLookup dl (.atom a) with
      | some f => .ok (.tuple #[.atom "ok", f])
      | none => .ok (.atom "error")
  | [], _ => by rw [Erlang.orddict.«find/2».eq_def]; simp [fieldsTerm, Term.list, mapLookup]
  | (k, v) :: t, dv => by
    obtain ⟨⟨b, rfl, -⟩, -⟩ := dv.1 _ List.mem_cons_self
    have st : DomsV E t := ⟨fun e me => dv.1 e (List.mem_cons_of_mem _ me), (List.pairwise_cons.mp dv.2).2⟩
    have hd := (List.pairwise_cons.mp dv.2).1
    rcases cmp : Term.compare (Term.fuel (.atom a) (.atom b)) (.atom a) (.atom b)
    · have ne : b ≠ a := by
        rintro rfl; rw [compare_self] at cmp; cases cmp
      have none : mapLookup t (.atom a) = Option.none := lookup_none fun e me eq => by
        have := Lynx.Term.compare_lt_trans cmp (hd e me)
        rw [eq, compare_self] at this; cases this
      rw [Erlang.orddict.«find/2».eq_def, lookup_cons_atom, ite_eq_right ne, none]
      simp [fieldsTerm, Term.list, Erlang.erlang.«</2», cmp]
    · have ab : a = b := Std.compare_eq_iff_eq.mp (by rw [← atoms_cmp]; exact cmp)
      subst ab
      rw [Erlang.orddict.«find/2».eq_def, lookup_cons_atom, ite_eq_left rfl]
      simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2»]
    · have ne : b ≠ a := by
        rintro rfl; rw [compare_self] at cmp; cases cmp
      have ih := find_dom a st
      rw [Erlang.orddict.«find/2».eq_def, lookup_cons_atom, ite_eq_right ne, ← ih]
      simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp]

/-- `map_key_tag_to_field/1` gives the default field of a tag. -/
theorem key_tag_field {tag : Term} (g : TagV E tag) :
    Elixir.Module.Types.Descr.«map_key_tag_to_field/1» tag = .ok (tagField tag) := by
  rcases g with rfl | rfl | ⟨dl, rfl, dv⟩
  · simp [Elixir.Module.Types.Descr.«map_key_tag_to_field/1», tagField, tagType]
  · simp [Elixir.Module.Types.Descr.«map_key_tag_to_field/1», tagField, tagType]
  · have f := find_dom "atom" dv
    have ne := fieldsTerm_ne_atom dl
    rw [tagField, tagType_dom]
    generalize fieldsTerm dl = T at f ne
    rw [Elixir.Module.Types.Descr.«map_key_tag_to_field/1».eq_def]
    split
    · exact absurd rfl (ne _)
    · exact absurd rfl (ne _)
    · rw [f]; cases mapLookup dl (.atom "atom") <;> rfl

/-- Fields that allow values have maps of every tag. -/
theorem msem_witness {l : List (Term × Term)} (h : Inhabited den l) (tag : Term) : ∃ w, MSem den tag l w := by
  classical
  have each : ∀ s, ∃ o, FSem den tag l s o := by
    intro s
    unfold FSem
    cases e : mapLookup l (.atom s) with
    | none => exact ⟨Option.none, tagSem_none tag "atom"⟩
    | some f =>
      obtain ⟨x, hx, rfl⟩ := lookup_mem e
      exact h x hx
  refine ⟨fun k => match k with | .atom s => Classical.choose (each s) | .dom _ _ => Option.none,
    fun s => Classical.choose_spec (each s), fun k i => tagSem_none tag _⟩

/-- The atom names of keys. -/
def keyNames (l : List (Term × Term)) : List String :=
  l.filterMap fun e => match e.1 with | .atom s => some s | _ => Option.none

theorem lookup_fresh {l : List (Term × Term)} {s : String} (h : s ∉ keyNames l) : mapLookup l (.atom s) = Option.none := by
  refine lookup_none fun e he eq => h ?_
  simp only [keyNames, List.mem_filterMap]
  exact ⟨e, he, by rw [eq]⟩

/-- Inclusions of open or closed literals at their atom keys hold at the keys of other kinds: a fresh atom key
shows that the first is closed or the second open. -/
theorem tagSem_of_atoms {t₁ t₂ : String} {l₁ l₂ : List (Term × Term)} (v : V)
    (sub : ∀ s o, FSem den (.atom t₁) l₁ s o → FSem den (.atom t₂) l₂ s o) (kind : String) (o : Option V)
    (h : TagSem den (.atom t₁) kind o) : TagSem den (.atom t₂) kind o := by
  obtain ⟨s, hs⟩ := fresh_name (keyNames l₁ ++ keyNames l₂)
  simp only [List.mem_append, not_or] at hs
  have := sub s (some v)
  rw [fsem_none (lookup_fresh hs.1), fsem_none (lookup_fresh hs.2)] at this
  simp only [tagSem_atom] at h ⊢
  rcases h with h | h
  · exact Or.inl (by simpa using this (Or.inl h))
  · exact Or.inr h

theorem msem_of_atoms {t₁ t₂ : String} {l₁ l₂ : List (Term × Term)} (v : V)
    (sub : ∀ s o, FSem den (.atom t₁) l₁ s o → FSem den (.atom t₂) l₂ s o) {w : MW V}
    (h : MSem den (.atom t₁) l₁ w) : MSem den (.atom t₂) l₂ w :=
  ⟨fun s => sub s _ (h s), fun k i => tagSem_of_atoms v sub _ _ (h.doms k i)⟩

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

variable {E : Term → Prop} {K : Nat} {V : Type} {den : Term → V → Prop} {Safe : List (Term × Term) → Prop}

/-! Completeness of map line emptiness on values. -/

/-- Maps in a negated map literal. -/
def NSem (den : Term → V → Prop) (N : Term) (w : (MW V)) : Prop :=
  ∃ (k : Int) (tag : Term) (l : List (Term × Term)), N = .tuple #[.integer k, tag, fieldsTerm l] ∧ MSem den tag l w

def CovM (den : Term → V → Prop) (negs : List Term) (w : (MW V)) : Prop := ∃ N ∈ negs, NSem den N w

/-- Results of `map_line_meet_empty?`: `true`, or `:closed` thrown when the line and the negated literal are
disjoint. -/
def MeetVal (r : Except Exception Term) (disj : Prop) : Prop :=
  r = .ok (.atom "true") ∨ (disj ∧ r = .error (Exception.throw (.atom "closed")))

/-- Replacing a field by a larger one keeps the maps of a literal. -/
theorem msem_mono {tag : Term} {a : String} {A B : List (Term × Term)} (_hA : mapLookup A (.atom a) = Option.none)
    {f g : Term} (fg : ∀ o, FieldSem den f o → FieldSem den g o) {w : (MW V)}
    (h : MSem den tag (A ++ (Term.atom a, f) :: B) w) : MSem den tag (A ++ (Term.atom a, g) :: B) w := by
  refine h.of_atoms fun s hs => ?_
  unfold FSem TagSem at hs ⊢
  rw [lookup_append] at hs ⊢
  cases e : mapLookup A (.atom s) with
  | some x => simpa [e] using hs
  | none =>
    simp only [e, Option.none_or] at hs ⊢
    rw [lookup_cons_atom] at hs ⊢
    by_cases as : a = s
    · subst as; simp at hs ⊢; exact fg _ hs
    · simpa [as] using hs

theorem fieldsV_mid {A B : List (Term × Term)} {k f g : Term} (h : FieldsV E (A ++ (k, f) :: B))
    (hg : FieldValue E g) : FieldsV E (A ++ (k, g) :: B) := by
  obtain ⟨he, hp⟩ := h
  refine ⟨fun e me => ?_, ?_⟩
  · rcases List.mem_append.mp me with me | me
    · exact he e (List.mem_append_left _ me)
    · rcases List.mem_cons.mp me with rfl | me
      · exact ⟨(he (k, f) (by simp)).1, hg⟩
      · exact he e (List.mem_append_right _ (List.mem_cons_of_mem _ me))
  · rw [List.pairwise_append, List.pairwise_cons] at hp ⊢
    obtain ⟨pA, ⟨pk, pB⟩, cross⟩ := hp
    refine ⟨pA, ⟨pk, pB⟩, fun a ma b mb => ?_⟩
    rcases List.mem_cons.mp mb with rfl | mb
    · exact cross a ma (k, f) List.mem_cons_self
    · exact cross a ma b (List.mem_cons_of_mem _ mb)

theorem inhabited_mid {A B : List (Term × Term)} {k f g : Term} (h : Inhabited den (A ++ (k, f) :: B))
    (hg : ∃ o, FieldSem den g o) : Inhabited den (A ++ (k, g) :: B) := by
  intro e me
  rcases List.mem_append.mp me with me | me
  · exact h e (List.mem_append_left _ me)
  · rcases List.mem_cons.mp me with rfl | me
    · exact hg
    · exact h e (List.mem_append_right _ (List.mem_cons_of_mem _ me))

theorem cmp_lt_ne {x y : Term} (h : Term.compare (Term.fuel x y) x y = .lt) : x ≠ y := by
  rintro rfl
  have := Lynx.Term.compare_self x
  rw [h] at this
  cases this

theorem cmp_lt_trans {x y z : Term} (h₁ : Term.compare (Term.fuel x y) x y = .lt) (h₂ : Term.compare (Term.fuel y z) y z = .lt) :
    Term.compare (Term.fuel x z) x z = .lt := Lynx.Term.compare_lt_trans h₁ h₂

theorem lookup_below {A : List (Term × Term)} {a : String} (h : ∀ e ∈ A, Term.compare (Term.fuel e.1 (.atom a)) e.1 (.atom a) = .lt) :
    mapLookup A (.atom a) = Option.none :=
  lookup_none fun e he => cmp_lt_ne (h e he)

theorem lookup_above {A : List (Term × Term)} {a : String} (h : ∀ e ∈ A, Term.compare (Term.fuel (.atom a) e.1) (.atom a) e.1 = .lt) :
    mapLookup A (.atom a) = Option.none :=
  lookup_none fun e he eq => cmp_lt_ne (h e he) eq.symm

/-- The default field of a tag at a key outside a map literal adds nothing. -/
theorem msem_defaultV (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {tag : Term}
    (g : TagV E tag) {a : String} {A B : List (Term × Term)} (hB : mapLookup B (.atom a) = Option.none) (w : (MW V)) :
    MSem den tag (A ++ (Term.atom a, tagField tag) :: B) w ↔ MSem den tag (A ++ B) w := by
  refine msem_congr fun s => ?_
  unfold FSem
  rw [lookup_append, lookup_append]
  cases e : mapLookup A (.atom s) with
  | some x => simp
  | none =>
    simp only [Option.none_or]
    rw [lookup_cons_atom]
    by_cases as : a = s
    · subst as; simp [hB, fieldSem_tagV ops dops esem g]
    · simp [as]

theorem fieldsV_insert {A B : List (Term × Term)} {k g : Term} (h : FieldsV E (A ++ B))
    (hA : ∀ e ∈ A, Term.compare (Term.fuel e.1 k) e.1 k = .lt) (hB : ∀ e ∈ B, Term.compare (Term.fuel k e.1) k e.1 = .lt) (hk : ∃ s : String, k = .atom s)
    (hg : FieldValue E g) : FieldsV E (A ++ (k, g) :: B) := by
  obtain ⟨he, hp⟩ := h
  refine ⟨fun e me => ?_, ?_⟩
  · rcases List.mem_append.mp me with me | me
    · exact he e (List.mem_append_left _ me)
    · rcases List.mem_cons.mp me with rfl | me
      · exact ⟨hk, hg⟩
      · exact he e (List.mem_append_right _ me)
  · rw [List.pairwise_append] at hp
    rw [List.pairwise_append, List.pairwise_cons]
    obtain ⟨pA, pB, cross⟩ := hp
    refine ⟨pA, ⟨hB, pB⟩, fun a ma b mb => ?_⟩
    rcases List.mem_cons.mp mb with rfl | mb
    · exact hA a ma
    · exact cross a ma b mb

theorem fieldsV_tail {x : Term × Term} {l : List (Term × Term)} (h : FieldsV E (x :: l)) : FieldsV E l :=
  ⟨fun e me => h.1 e (List.mem_cons_of_mem _ me), (List.pairwise_cons.mp h.2).2⟩

theorem fieldsV_head {x : Term × Term} {l : List (Term × Term)} (h : FieldsV E (x :: l)) :
    ∀ e ∈ l, Term.compare (Term.fuel x.1 e.1) x.1 e.1 = .lt := (List.pairwise_cons.mp h.2).1

theorem fieldsV_suffix {A B : List (Term × Term)} (h : FieldsV E (A ++ B)) : FieldsV E B :=
  ⟨fun e me => h.1 e (List.mem_append_right _ me), (List.pairwise_append.mp h.2).2.1⟩

theorem fieldsV_cons {k f : Term} {l : List (Term × Term)} (hk : ∃ s : String, k = .atom s) (hf : FieldValue E f)
    (hl : FieldsV E l) (lt : ∀ e ∈ l, Term.compare (Term.fuel k e.1) k e.1 = .lt) : FieldsV E ((k, f) :: l) := by
  refine ⟨fun e me => ?_, List.pairwise_cons.mpr ⟨lt, hl.2⟩⟩
  rcases List.mem_cons.mp me with rfl | me
  · exact ⟨hk, hf⟩
  · exact hl.1 e me

theorem lookup_of_mem : ∀ {l : List (Term × Term)}, FieldsV E l → ∀ {e : Term × Term} {s : String}, e ∈ l →
    e.1 = .atom s → mapLookup l (.atom s) = some e.2
  | [], _, _, _, me, _ => by simp at me
  | x :: xs, sl, e, s, me, ek => by
    obtain ⟨a, ha⟩ := (sl.1 x List.mem_cons_self).1
    obtain ⟨k, f⟩ := x
    simp only at ha
    subst ha
    rcases List.mem_cons.mp me with rfl | me
    · simp only at ek
      simp [lookup_cons_atom, (Term.atom.inj ek)]
    · have lt := fieldsV_head sl e me
      rw [ek] at lt
      have ne : a ≠ s := fun h => by subst h; exact cmp_lt_ne lt rfl
      rw [lookup_cons_atom, ite_eq_right ne]
      exact lookup_of_mem (fieldsV_tail sl) me ek

/-- `orddict:store/3` on sorted fields sets the field of a key. -/
theorem store_val (a : String) {f : Term} (hf : FieldValue E f) :
    ∀ {l : List (Term × Term)}, FieldsV E l → ∃ l', Erlang.orddict.«store/3» (.atom a) f (fieldsTerm l) = .ok (fieldsTerm l') ∧
      FieldsV E l' ∧ (∀ e ∈ l', e = (.atom a, f) ∨ e ∈ l) ∧
      ∀ s, mapLookup l' (.atom s) = if a = s then some f else mapLookup l (.atom s)
  | [], _ => by
    refine ⟨[(.atom a, f)], ?_, fieldsV_cons ⟨a, rfl⟩ hf ⟨by simp, by simp⟩ (by simp), by simp, fun s => ?_⟩
    · rw [Erlang.orddict.«store/3».eq_def]; simp [fieldsTerm, Term.list]
    · by_cases e : a = s
      · subst e; simp [lookup_cons_atom]
      · rw [lookup_cons_atom, ite_eq_right e]
  | (k, v) :: t, sl => by
    obtain ⟨b, rfl⟩ := (sl.1 _ List.mem_cons_self).1
    have hv := (sl.1 _ List.mem_cons_self).2
    have st := fieldsV_tail sl
    have hd := fieldsV_head sl
    rcases cmp : Term.compare (Term.fuel (.atom a) (.atom b)) (.atom a) (.atom b)
    · refine ⟨(.atom a, f) :: (.atom b, v) :: t, ?_, fieldsV_cons ⟨a, rfl⟩ hf sl fun e me => ?_,
        fun e me => ?_, fun s => ?_⟩
      · rw [Erlang.orddict.«store/3».eq_def]
        simp [fieldsTerm, Term.list, Erlang.erlang.«</2», cmp]
      · rcases List.mem_cons.mp me with rfl | me
        · exact cmp
        · exact cmp_lt_trans cmp (hd e me)
      · rcases List.mem_cons.mp me with rfl | me
        · exact Or.inl rfl
        · exact Or.inr me
      · by_cases e : a = s
        · subst e; simp [lookup_cons_atom]
        · rw [lookup_cons_atom, ite_eq_right e]
    · have ab : a = b := Std.compare_eq_iff_eq.mp (by rw [← atoms_cmp]; exact cmp)
      subst ab
      refine ⟨(.atom a, f) :: t, ?_, fieldsV_cons ⟨a, rfl⟩ hf st hd, fun e me => ?_, fun s => ?_⟩
      · rw [Erlang.orddict.«store/3».eq_def]
        have notLt : ¬(Term.compare (Term.fuel (.atom a) (.atom a)) (.atom a) (.atom a)).isLT = Bool.true := by simp
        have notGt : ¬(Term.compare (Term.fuel (.atom a) (.atom a)) (.atom a) (.atom a)).isGT = Bool.true := by simp
        simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2»]
      · rcases List.mem_cons.mp me with rfl | me
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ me)
      · by_cases e : a = s
        · subst e; simp [lookup_cons_atom]
        · simp [lookup_cons_atom, e]
    · obtain ⟨l', run, sl', mem, look⟩ := store_val a hf st
      have cmp' : Term.compare (Term.fuel (.atom b) (.atom a)) (.atom b) (.atom a) = .lt := Lynx.Term.compare_gt_iff_lt.mp cmp
      refine ⟨(.atom b, v) :: l', ?_, fieldsV_cons ⟨b, rfl⟩ hv sl' fun e me => ?_, fun e me => ?_, fun s => ?_⟩
      · rw [Erlang.orddict.«store/3».eq_def]
        simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp] at run ⊢
        simp [run]
      · rcases mem e me with rfl | me
        · exact cmp'
        · exact hd e me
      · rcases List.mem_cons.mp me with rfl | me
        · exact Or.inr List.mem_cons_self
        · rcases mem e me with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)
      · rw [lookup_cons_atom, lookup_cons_atom, look s]
        by_cases e : a = s
        · subst e
          have : b ≠ a := fun h => by subst h; exact cmp_lt_ne cmp' rfl
          simp [this]
        · simp [e]

theorem inhabited_insert {A B : List (Term × Term)} {k g : Term} (h : Inhabited den (A ++ B)) (hg : ∃ o, FieldSem den g o) :
    Inhabited den (A ++ (k, g) :: B) := by
  intro e me
  rcases List.mem_append.mp me with me | me
  · exact h e (List.mem_append_left _ me)
  · rcases List.mem_cons.mp me with rfl | me
    · exact hg
    · exact h e (List.mem_append_right _ me)

theorem lookup_head {A : List (Term × Term)} {a : String} {f : Term} {B : List (Term × Term)}
    (hA : mapLookup A (Term.atom a) = Option.none) : mapLookup (A ++ (Term.atom a, f) :: B) (Term.atom a) = some f := by
  rw [lookup_append, hA, lookup_cons_atom]; simp

/-- Element types whose disjointness, as `disjoint_seen?/3` decides it, is exact when the seen BDDs are safe. -/
structure ElemDisjSem (E : Term → Prop) (K : Nat) (V : Type) (den : Term → V → Prop)
    (Safe : List (Term × Term) → Prop) : Prop where
  disj : ∀ {a b : Term} {S : List (Term × Term)} {m : Nat} {s : Bool}, E a → E b → Safe S → K ≤ m →
    Elixir.Module.Types.Descr.«disjoint_seen?/3» (D m) a b (.map S) = .ok (boolAtom s) →
      (s = Bool.true ↔ ∀ v, den a v → den b v → False)

/-- Fields not both optional whose types are disjoint share no value; other fields share one. -/
theorem field_disj_sem (jsem : ElemDisjSem E K V den Safe) {ty nt : Term} (hty : E ty) (hnt : E nt)
    {S : List (Term × Term)} (hS : Safe S) {m : Nat} (hm : K ≤ m) {bd : Bool}
    (run : Elixir.Module.Types.Descr.«disjoint_seen?/3» (D m) ty nt (.map S) = .ok (boolAtom bd)) (o₁ o₂ : Bool) :
    ((!(o₁ && o₂) && bd) = Bool.true → ∀ o, FieldSem den (.tuple #[ty, boolAtom o₁]) o →
      ¬FieldSem den (.tuple #[nt, boolAtom o₂]) o) ∧
    ((!(o₁ && o₂) && bd) = Bool.false → ∃ o, FieldSem den (.tuple #[ty, boolAtom o₁]) o ∧
      FieldSem den (.tuple #[nt, boolAtom o₂]) o) := by
  have sem := jsem.disj hty hnt hS hm run
  constructor
  · intro h o h₁ h₂
    have hb : bd = Bool.true := by cases bd <;> simp_all
    have no : ¬(o₁ = Bool.true ∧ o₂ = Bool.true) := by
      rintro ⟨rfl, rfl⟩; simp at h
    subst hb
    rw [fieldSem_mk] at h₁ h₂
    rcases h₁ with ⟨rfl, e₁⟩ | ⟨x, rfl, hx⟩
    · rcases h₂ with ⟨-, e₂⟩ | ⟨x, h, -⟩
      · exact no ⟨e₁, e₂⟩
      · cases h
    · rcases h₂ with ⟨h, -⟩ | ⟨y, h, hy⟩
      · cases h
      · simp only [Option.some.injEq] at h
        subst h
        exact sem.mp rfl x hx hy
  · intro h
    by_cases both : o₁ = Bool.true ∧ o₂ = Bool.true
    · obtain ⟨rfl, rfl⟩ := both
      exact ⟨Option.none, fieldSem_mk.mpr (Or.inl ⟨rfl, rfl⟩), fieldSem_mk.mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · have hb : bd = Bool.false := by
        cases o₁ <;> cases o₂ <;> cases bd <;> simp_all
      subst hb
      obtain ⟨v, h₁, h₂⟩ : ∃ v, den ty v ∧ den nt v := Classical.byContradiction fun hn =>
        absurd (sem.mpr fun v a b => hn ⟨v, a, b⟩) (by simp)
      exact ⟨some v, fieldSem_mk.mpr (Or.inr ⟨v, rfl, h₁⟩), fieldSem_mk.mpr (Or.inr ⟨v, rfl, h₂⟩)⟩

theorem meet_nil {m : Nat} {S : List (Term × Term)} (tag acc negs : Term) :
    Elixir.Module.Types.Descr.«map_line_meet_empty?/5» (D m) (entriesTerm []) tag acc negs (.map S) =
      .ok (.atom "true") := by
  rw [Elixir.Module.Types.Descr.«map_line_meet_empty?/5».eq_def]; simp [entriesTerm]

/-- Fields the negated literal covers are kept as they are. -/
theorem meet_covered {m : Nat} {S : List (Term × Term)} (tag : Term) (negs : List Term) (a f₁ : Term)
    (t₁ acc : List (Term × Term)) (es : List Entry) :
    Elixir.Module.Types.Descr.«map_line_meet_empty?/5» (D m) (entriesTerm ((a, f₁, Option.none, t₁) :: es)) tag
      (fieldsTerm acc) (Term.list negs) (.map S) =
    Elixir.Module.Types.Descr.«map_line_meet_empty?/5» (D m) (entriesTerm es) tag (fieldsTerm ((a, f₁) :: acc))
      (Term.list negs) (.map S) := by
  rw [entriesTerm_cons, Elixir.Module.Types.Descr.«map_line_meet_empty?/5».eq_def]
  simp [entryTerm, fieldsTerm_cons]

/-- One aligned field of `map_line_meet_empty?/5`: the line with the field minus the negated one is covered by the
other negations, and the meet carries on. -/
theorem meet_step (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSem E K V den Safe) {m : Nat} (hm : K ≤ m)
    {S : List (Term × Term)} (hS : Safe S) (tag ntag : Term) (nfields : List (Term × Term)) (negs : List Term)
    (line : ∀ l, FieldsV E l → Inhabited den l → (∀ w, MSem den tag l w → CovM den negs w) →
      Elixir.Module.Types.Descr.«map_line_negs_empty?/4» (D m) tag (fieldsTerm l) (Term.list negs) (.map S) =
        .ok (.atom "true"))
    (a : String) (f₁ f₂ : Term) (h₁ : FieldValue E f₁) (h₂ : FieldValue E f₂) (t₁ acc : List (Term × Term))
    (es : List Entry)
    (sorted : FieldsV E (acc.reverse ++ (Term.atom a, f₁) :: t₁))
    (inh : Inhabited den (acc.reverse ++ (Term.atom a, f₁) :: t₁))
    (fresh : mapLookup acc.reverse (.atom a) = Option.none)
    (neg : ∀ w, MSem den ntag nfields w → FieldSem den f₂ (w (.atom a)))
    (meets : ∃ o, FieldSem den f₁ o ∧ FieldSem den f₂ o)
    (H : ∀ w, MSem den tag (acc.reverse ++ (Term.atom a, f₁) :: t₁) w → ¬MSem den ntag nfields w → CovM den negs w)
    (rec : ∀ f, FieldValue E f → (∃ o, FieldSem den f o) → (∀ o, FieldSem den f o → FieldSem den f₁ o) →
      Elixir.Module.Types.Descr.«map_line_meet_empty?/5» (D m) (entriesTerm es) tag
        (fieldsTerm ((.atom a, f) :: acc)) (Term.list negs) (.map S) = .ok (.atom "true")) :
    Elixir.Module.Types.Descr.«map_line_meet_empty?/5» (D m) (entriesTerm ((.atom a, f₁, some f₂, t₁) :: es)) tag
      (fieldsTerm acc) (Term.list negs) (.map S) = .ok (.atom "true") := by
  obtain ⟨ty, o₁, rfl, hty⟩ := h₁
  obtain ⟨nt, o₂, rfl, hnt⟩ := h₂
  obtain ⟨meet, lmeet, hmeet⟩ := ops.inter hty hnt
  obtain ⟨diff, ldiff, hdiff⟩ := dops.diff hty hnt
  obtain ⟨bd, ed⟩ := field_empty_total ops S ldiff (o₁ && !o₂)
  have semMeet := fieldSem_meet (t := meet) (esem.inter hty hnt hm (hmeet m hm)) (o₁ := o₁) (o₂ := o₂)
  have semDiff := fieldSem_diff (t := diff) (esem.diff hty hnt hm (hdiff m hm)) (o₁ := o₁) (o₂ := o₂)
  have emptyDiff := field_empty_sem ops dops esem ldiff hS hm (ed m hm)
  have flag : Lynx.Except.andAlso (pure (boolAtom o₁)) (Erlang.erlang.«not/1» (boolAtom o₂)) Bool.true =
      .ok (boolAtom (o₁ && !o₂)) := by
    cases o₁ <;> cases o₂ <;> simp [boolAtom, Lynx.Except.andAlso, Erlang.erlang.«not/1»]
  have both : Lynx.Except.andAlso (pure (boolAtom o₁)) (pure (boolAtom o₂)) Bool.true =
      .ok (boolAtom (o₁ && o₂)) := by
    cases o₁ <;> cases o₂ <;> simp [boolAtom, Lynx.Except.andAlso]
  have rev := reverse_fields acc ((.atom a, .tuple #[diff, boolAtom (o₁ && !o₂)]) :: t₁)
  simp only [fieldsTerm_cons] at rev
  rw [entriesTerm_cons, Elixir.Module.Types.Descr.«map_line_meet_empty?/5».eq_def]
  simp only [entryTerm, Option.getD]
  rw [flag]
  simp only [Lynx.Except.ok_bind, hdiff m hm, ed m hm]
  cases bd
  · have nonDiff : ∃ o, FieldSem den (.tuple #[diff, boolAtom (o₁ && !o₂)]) o :=
      Classical.byContradiction fun none => by
        have := emptyDiff.mpr fun o h => none ⟨o, h⟩
        cases this
    have lineDiff := line _ (fieldsV_mid sorted ⟨diff, _, rfl, ldiff⟩) (inhabited_mid inh nonDiff) fun w hw => by
      have hwa : FieldSem den (.tuple #[diff, boolAtom (o₁ && !o₂)]) (w (.atom a)) := by
        have := hw a
        unfold FSem at this
        rw [lookup_append, fresh] at this
        simpa [lookup_cons_atom] using this
      exact H w (msem_mono fresh (fun o h => ((semDiff o).mp h).1) hw)
        fun hn => ((semDiff (w (.atom a))).mp hwa).2 (neg w hn)
    have recMeet := rec _ ⟨meet, _, rfl, lmeet⟩
      (by obtain ⟨o, m₁, m₂⟩ := meets; exact ⟨o, (semMeet o).mpr ⟨m₁, m₂⟩⟩) fun o h => ((semMeet o).mp h).1
    simp only [fieldsTerm_cons] at recMeet
    simp only [rev, Lynx.Except.ok_bind, lineDiff]
    rw [both]
    simpa [boolAtom, isMember, hmeet m hm] using recMeet
  · have recF := rec _ ⟨ty, o₁, rfl, hty⟩ (inh (Term.atom a, _) (by simp)) fun o h => h
    simp only [fieldsTerm_cons] at recF
    simpa [boolAtom, isMember] using recF

/-- The meet walk over the aligned entries `es` answers `true` from any fields `acc` already met, when the line of those
and of the positive fields `l₁` left is covered by the other negations outside the negated literal. The keys of
`acc` come before those of `l₁` and of the negated fields `l₂` left. -/
def MeetOK (E : Term → Prop) (den : Term → V → Prop) (m : Nat) (S : List (Term × Term)) (tag ntag : Term)
    (nfields : List (Term × Term)) (negs : List Term) (es : List Entry) (l₁ l₂ : List (Term × Term)) : Prop :=
  ∀ acc : List (Term × Term), FieldsV E (acc.reverse ++ l₁) → Inhabited den (acc.reverse ++ l₁) →
    (∀ x ∈ acc, ∀ y ∈ l₁ ++ l₂, Term.compare (Term.fuel x.1 y.1) x.1 y.1 = .lt) →
    (∀ w, MSem den tag (acc.reverse ++ l₁) w → ¬MSem den ntag nfields w → CovM den negs w) →
    Elixir.Module.Types.Descr.«map_line_meet_empty?/5» (D m) (entriesTerm es) tag (fieldsTerm acc)
      (Term.list negs) (.map S) = .ok (.atom "true")

/-- An entry for a key of the line, with the field the negated literal has there. -/
theorem meetOK_pos (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSem E K V den Safe) {m : Nat} (hm : K ≤ m)
    {S : List (Term × Term)} (hS : Safe S) (tag ntag : Term) (nfields : List (Term × Term)) (negs : List Term)
    (line : ∀ l, FieldsV E l → Inhabited den l → (∀ w, MSem den tag l w → CovM den negs w) →
      Elixir.Module.Types.Descr.«map_line_negs_empty?/4» (D m) tag (fieldsTerm l) (Term.list negs) (.map S) =
        .ok (.atom "true"))
    (a : String) (f₁ f₂ : Term) (h₁ : FieldValue E f₁) (h₂ : FieldValue E f₂) (xs l₂ l₂' : List (Term × Term))
    (es : List Entry) (neg : ∀ w, MSem den ntag nfields w → FieldSem den f₂ (w (.atom a)))
    (meets : ∃ o, FieldSem den f₁ o ∧ FieldSem den f₂ o) (sub : ∀ y ∈ l₂', y ∈ l₂)
    (above : ∀ y ∈ xs ++ l₂', Term.compare (Term.fuel (Term.atom a) y.1) (Term.atom a) y.1 = .lt)
    (rec : MeetOK E den m S tag ntag nfields negs es xs l₂') :
    MeetOK E den m S tag ntag nfields negs ((.atom a, f₁, some f₂, xs) :: es) ((.atom a, f₁) :: xs) l₂ := by
  intro acc sorted inh below H
  have fresh : mapLookup acc.reverse (.atom a) = Option.none :=
    lookup_below fun x mx => below x (List.mem_reverse.mp mx) (Term.atom a, f₁) (by simp)
  refine meet_step ops dops esem hm hS tag ntag nfields negs line a f₁ f₂ h₁ h₂ xs acc es sorted inh fresh neg meets
    H fun f hf inhf sub₁ => ?_
  refine rec ((.atom a, f) :: acc) (by simpa using fieldsV_mid sorted hf) (by simpa using inhabited_mid inh inhf)
    (fun x mx y my => ?_) fun w hw hn => ?_
  · rcases List.mem_cons.mp mx with rfl | mx
    · exact above y my
    · refine below x mx y ?_
      simp only [List.mem_append, List.mem_cons] at my ⊢
      rcases my with my | my
      · exact Or.inl (Or.inr my)
      · exact Or.inr (sub y my)
  · have hw' : MSem den tag (acc.reverse ++ (Term.atom a, f) :: xs) w := by simpa using hw
    exact H w (msem_mono fresh sub₁ hw') hn

/-- An entry for a key only the negated literal has, where the line has the default field of its tag. -/
theorem meetOK_neg (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSem E K V den Safe) {m : Nat} (hm : K ≤ m)
    {S : List (Term × Term)} (hS : Safe S) (tag ntag : Term) (gt : TagV E tag) (nfields : List (Term × Term))
    (negs : List Term)
    (line : ∀ l, FieldsV E l → Inhabited den l → (∀ w, MSem den tag l w → CovM den negs w) →
      Elixir.Module.Types.Descr.«map_line_negs_empty?/4» (D m) tag (fieldsTerm l) (Term.list negs) (.map S) =
        .ok (.atom "true"))
    (b : String) (f₂ : Term) (h₂ : FieldValue E f₂) (l₁ ys : List (Term × Term)) (es : List Entry)
    (neg : ∀ w, MSem den ntag nfields w → FieldSem den f₂ (w (.atom b)))
    (meets : ∃ o, FieldSem den (tagField tag) o ∧ FieldSem den f₂ o)
    (above : ∀ y ∈ l₁ ++ ys, Term.compare (Term.fuel (Term.atom b) y.1) (Term.atom b) y.1 = .lt)
    (rec : MeetOK E den m S tag ntag nfields negs es l₁ ys) :
    MeetOK E den m S tag ntag nfields negs ((.atom b, tagField tag, some f₂, l₁) :: es) l₁ ((.atom b, f₂) :: ys) := by
  intro acc sorted inh below H
  have accLt : ∀ x ∈ acc.reverse, Term.compare (Term.fuel x.1 (.atom b)) x.1 (.atom b) = .lt :=
    fun x mx => below x (List.mem_reverse.mp mx) (Term.atom b, f₂) (by simp)
  have fresh : mapLookup acc.reverse (.atom b) = Option.none := lookup_below accLt
  have none₁ : mapLookup l₁ (.atom b) = Option.none := lookup_above fun y my => above y (List.mem_append_left _ my)
  have sorted' : FieldsV E (acc.reverse ++ (Term.atom b, tagField tag) :: l₁) :=
    fieldsV_insert sorted accLt (fun y my => above y (List.mem_append_left _ my)) ⟨b, rfl⟩ (tagFieldV_value ops gt)
  have inh' : Inhabited den (acc.reverse ++ (Term.atom b, tagField tag) :: l₁) :=
    inhabited_insert inh ⟨Option.none, (fieldSem_tagV ops dops esem.sound gt _).mpr (tagSem_none _ _)⟩
  refine meet_step ops dops esem hm hS tag ntag nfields negs line b (tagField tag) f₂ (tagFieldV_value ops gt) h₂ l₁
    acc es sorted' inh' fresh neg meets (fun w hw hn => H w ((msem_defaultV ops dops esem.sound gt none₁ w).mp hw) hn)
    fun f hf inhf sub₁ => ?_
  refine rec ((.atom b, f) :: acc) (by simpa using fieldsV_mid sorted' hf) (by simpa using inhabited_mid inh' inhf)
    (fun x mx y my => ?_) fun w hw hn => ?_
  · rcases List.mem_cons.mp mx with rfl | mx
    · exact above y my
    · refine below x mx y ?_
      simp only [List.mem_append, List.mem_cons] at my ⊢
      rcases my with my | my
      · exact Or.inl my
      · exact Or.inr (Or.inr my)
  · have hw' : MSem den tag (acc.reverse ++ (Term.atom b, f) :: l₁) w := by simpa using hw
    exact H w ((msem_defaultV ops dops esem.sound gt none₁ w).mp (msem_mono fresh sub₁ hw')) hn

/-- An entry for a key of the line that the open negated literal covers. -/
theorem meetOK_cov {m : Nat} {S : List (Term × Term)} (tag ntag : Term) (nfields : List (Term × Term))
    (negs : List Term) (a : String) (f₁ : Term) (xs l₂ : List (Term × Term)) (es : List Entry)
    (above : ∀ y ∈ xs ++ l₂, Term.compare (Term.fuel (Term.atom a) y.1) (Term.atom a) y.1 = .lt)
    (rec : MeetOK E den m S tag ntag nfields negs es xs l₂) :
    MeetOK E den m S tag ntag nfields negs ((.atom a, f₁, Option.none, xs) :: es) ((.atom a, f₁) :: xs) l₂ := by
  intro acc sorted inh below H
  rw [meet_covered]
  refine rec ((.atom a, f₁) :: acc) (by simpa using sorted) (by simpa using inh) (fun x mx y my => ?_)
    fun w hw hn => H w (by simpa using hw) hn
  rcases List.mem_cons.mp mx with rfl | mx
  · exact above y my
  · refine below x mx y ?_
    simp only [List.mem_append, List.mem_cons] at my ⊢
    rcases my with my | my
    · exact Or.inl (Or.inr my)
    · exact Or.inr my

/-- One field of `map_line_disjoint/9`: fields not both optional whose types are disjoint make the negated literal
disjoint from the line, and other fields share a value and carry on. -/
theorem align_field (jops : ElemDisj E K) (jsem : ElemDisjSem E K V den Safe) {m : Nat} (hm : K + 3 ≤ m)
    {S : List (Term × Term)} (hS : Safe S) {tag ntag : Term} {fields nfields : List (Term × Term)}
    (a : String) {f₁ f₂ : Term} (h₁ : FieldValue E f₁) (h₂ : FieldValue E f₂)
    (sem₁ : ∀ w, MSem den tag fields w → FieldSem den f₁ (w (.atom a)))
    (sem₂ : ∀ w, MSem den ntag nfields w → FieldSem den f₂ (w (.atom a)))
    (t₁ : List (Term × Term)) (t₂ : Term) (acc : List Entry) :
    (Elixir.Module.Types.Descr.«map_line_disjoint/9» (D m) (.atom a) f₁ f₂ (fieldsTerm t₁) t₂ tag ntag
        (entriesTerm acc) (.map S) = .ok (.atom "disjoint") ∧
      ∀ w, MSem den tag fields w → ¬MSem den ntag nfields w) ∨
    ((∃ o, FieldSem den f₁ o ∧ FieldSem den f₂ o) ∧
      Elixir.Module.Types.Descr.«map_line_disjoint/9» (D m) (.atom a) f₁ f₂ (fieldsTerm t₁) t₂ tag ntag
        (entriesTerm acc) (.map S) = Elixir.Module.Types.Descr.«map_line_disjoint/6» (D m) (fieldsTerm t₁) t₂ tag
        ntag (entriesTerm ((.atom a, f₁, some f₂, t₁) :: acc)) (.map S)) := by
  obtain ⟨ty, o₁, rfl, hty⟩ := h₁
  obtain ⟨nt, o₂, rfl, hnt⟩ := h₂
  obtain ⟨bd, hd⟩ := jops.disj hty hnt S
  have run := hd m hm
  have fs := field_disj_sem jsem hty hnt hS (by omega) run o₁ o₂
  have unfold9 : Elixir.Module.Types.Descr.«map_line_disjoint/9» (D m) (.atom a) (.tuple #[ty, boolAtom o₁])
        (.tuple #[nt, boolAtom o₂]) (fieldsTerm t₁) t₂ tag ntag (entriesTerm acc) (.map S) =
      if (!(o₁ && o₂) && bd) = Bool.true then .ok (.atom "disjoint") else
        Elixir.Module.Types.Descr.«map_line_disjoint/6» (D m) (fieldsTerm t₁) t₂ tag ntag
          (entriesTerm ((.atom a, .tuple #[ty, boolAtom o₁], some (.tuple #[nt, boolAtom o₂]), t₁) :: acc))
          (.map S) := by
    rw [Elixir.Module.Types.Descr.«map_line_disjoint/9».eq_def]
    cases o₁ <;> cases o₂ <;> cases bd <;>
      simp [run, boolAtom, Lynx.Except.andAlso, isMember, entriesTerm_cons, entryTerm]
  rw [unfold9]
  by_cases dj : (!(o₁ && o₂) && bd) = Bool.true
  · exact Or.inl ⟨by rw [ite_eq_left_of_eq_true _ _ (eq_true dj)],
      fun w hw hn => fs.1 dj _ (sem₁ w hw) (sem₂ w hn)⟩
  · have dj' : (!(o₁ && o₂) && bd) = Bool.false := by
      revert dj; cases (!(o₁ && o₂) && bd) <;> simp
    exact Or.inr ⟨fs.2 dj', by rw [ite_eq_right_of_eq_false _ _ (eq_false dj)]⟩

/-- `map_line_disjoint/6` finds the negated literal disjoint from the line, or aligns their fields into entries whose
meet walk answers `true` when the other negations cover the line minus the literal. -/
theorem align_val (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSem E K V den Safe) (jops : ElemDisj E K)
    (jsem : ElemDisjSem E K V den Safe) {m : Nat} (hm : K + 3 ≤ m) {S : List (Term × Term)} (hS : Safe S)
    (tag ntag : Term) (gt : TagV E tag) (gn : TagV E ntag) (negs : List Term)
    (line : ∀ l, FieldsV E l → Inhabited den l → (∀ w, MSem den tag l w → CovM den negs w) →
      Elixir.Module.Types.Descr.«map_line_negs_empty?/4» (D m) tag (fieldsTerm l) (Term.list negs) (.map S) =
        .ok (.atom "true"))
    (fields nfields : List (Term × Term)) (sf : FieldsV E fields) (snf : FieldsV E nfields) :
    ∀ N (l₁ l₂ : List (Term × Term)), l₁.length + l₂.length ≤ N →
    ∀ (P pre : List (Term × Term)) (acc : List Entry), fields = P ++ l₁ → nfields = pre ++ l₂ →
      (∀ a ∈ P ++ pre, ∀ b ∈ l₁ ++ l₂, Term.compare (Term.fuel a.1 b.1) a.1 b.1 = .lt) →
      (Elixir.Module.Types.Descr.«map_line_disjoint/6» (D m) (fieldsTerm l₁) (fieldsTerm l₂) tag ntag
          (entriesTerm acc) (.map S) = .ok (.atom "disjoint") ∧
        ∀ w, MSem den tag fields w → ¬MSem den ntag nfields w) ∨
      ∃ es, Elixir.Module.Types.Descr.«map_line_disjoint/6» (D m) (fieldsTerm l₁) (fieldsTerm l₂) tag ntag
          (entriesTerm acc) (.map S) = .ok (entriesTerm (acc.reverse ++ es)) ∧
        MeetOK E den m S tag ntag nfields negs es l₁ l₂ := by
  have hm' : K ≤ m := by omega
  have fd₁ := tagFieldV_value ops gt
  have fd₂ := tagFieldV_value ops gn
  have run₁ := key_tag_field gt
  have run₂ := key_tag_field gn
  have done : ∀ acc : List Entry, Elixir.Module.Types.Descr.«map_line_disjoint/6» (D m) (fieldsTerm [])
      (fieldsTerm []) tag ntag (entriesTerm acc) (.map S) = .ok (entriesTerm (acc.reverse ++ [])) := by
    intro acc
    rw [Elixir.Module.Types.Descr.«map_line_disjoint/6».eq_def]
    simp [fieldsTerm, Term.list, entriesTerm]
    simpa [List.map_reverse] using reverse1_list (acc.map entryTerm)
  have meetNil : MeetOK E den m S tag ntag nfields negs [] [] [] := fun _ _ _ _ _ => meet_nil _ _ _
  intro N
  induction N with
  | zero =>
    intro l₁ l₂ size P pre acc _ _ _
    have : l₁ = [] ∧ l₂ = [] := by constructor <;> (apply List.eq_nil_of_length_eq_zero; omega)
    obtain ⟨rfl, rfl⟩ := this
    exact Or.inr ⟨[], done acc, meetNil⟩
  | succ N ih =>
    intro l₁ l₂ size P pre acc hP hpre below
    have s₁ : FieldsV E l₁ := by rw [hP] at sf; exact fieldsV_suffix sf
    have s₂ : FieldsV E l₂ := by rw [hpre] at snf; exact fieldsV_suffix snf
    have PBelow : ∀ e ∈ P, ∀ b ∈ l₁ ++ l₂, Term.compare (Term.fuel e.1 b.1) e.1 b.1 = .lt := fun e me b mb =>
      below e (by simp [me]) b mb
    have preBelow : ∀ e ∈ pre, ∀ b ∈ l₁ ++ l₂, Term.compare (Term.fuel e.1 b.1) e.1 b.1 = .lt := fun e me b mb =>
      below e (by simp [me]) b mb
    -- an entry pushed by the walk extends the alignment of what follows it
    have lift : ∀ (e : Entry) {l₁' l₂' : List (Term × Term)} {r : Except Exception Term},
        (∀ es, MeetOK E den m S tag ntag nfields negs es l₁' l₂' →
          MeetOK E den m S tag ntag nfields negs (e :: es) l₁ l₂) →
        ((r = .ok (.atom "disjoint") ∧ ∀ w, MSem den tag fields w → ¬MSem den ntag nfields w) ∨
          ∃ es, r = .ok (entriesTerm ((e :: acc).reverse ++ es)) ∧
            MeetOK E den m S tag ntag nfields negs es l₁' l₂') →
        (r = .ok (.atom "disjoint") ∧ ∀ w, MSem den tag fields w → ¬MSem den ntag nfields w) ∨
          ∃ es, r = .ok (entriesTerm (acc.reverse ++ es)) ∧ MeetOK E den m S tag ntag nfields negs es l₁ l₂ := by
      intro e l₁' l₂' r step h
      rcases h with h | ⟨es, hr, ok⟩
      · exact Or.inl h
      · exact Or.inr ⟨e :: es, by rw [hr]; simp, step es ok⟩
    -- a field compared with `map_line_disjoint/9`
    have viaField : ∀ (a : String) (f₁ f₂ : Term) (l₁' l₂' : List (Term × Term)), FieldValue E f₁ →
        FieldValue E f₂ → (∀ w, MSem den tag fields w → FieldSem den f₁ (w (.atom a))) →
        (∀ w, MSem den ntag nfields w → FieldSem den f₂ (w (.atom a))) →
        (∀ es, (∃ o, FieldSem den f₁ o ∧ FieldSem den f₂ o) → MeetOK E den m S tag ntag nfields negs es l₁' l₂' →
          MeetOK E den m S tag ntag nfields negs ((.atom a, f₁, some f₂, l₁') :: es) l₁ l₂) →
        (∀ acc' : List Entry,
          (Elixir.Module.Types.Descr.«map_line_disjoint/6» (D m) (fieldsTerm l₁') (fieldsTerm l₂') tag ntag
              (entriesTerm acc') (.map S) = .ok (.atom "disjoint") ∧
            ∀ w, MSem den tag fields w → ¬MSem den ntag nfields w) ∨
          ∃ es, Elixir.Module.Types.Descr.«map_line_disjoint/6» (D m) (fieldsTerm l₁') (fieldsTerm l₂') tag ntag
              (entriesTerm acc') (.map S) = .ok (entriesTerm (acc'.reverse ++ es)) ∧
            MeetOK E den m S tag ntag nfields negs es l₁' l₂') →
        (Elixir.Module.Types.Descr.«map_line_disjoint/9» (D m) (.atom a) f₁ f₂ (fieldsTerm l₁') (fieldsTerm l₂') tag
            ntag (entriesTerm acc) (.map S) = .ok (.atom "disjoint") ∧
          ∀ w, MSem den tag fields w → ¬MSem den ntag nfields w) ∨
        ∃ es, Elixir.Module.Types.Descr.«map_line_disjoint/9» (D m) (.atom a) f₁ f₂ (fieldsTerm l₁') (fieldsTerm l₂')
            tag ntag (entriesTerm acc) (.map S) = .ok (entriesTerm (acc.reverse ++ es)) ∧
          MeetOK E den m S tag ntag nfields negs es l₁ l₂ := by
      intro a f₁ f₂ l₁' l₂' h₁ h₂ sem₁ sem₂ step next
      rcases align_field jops jsem hm hS a h₁ h₂ sem₁ sem₂ l₁' (fieldsTerm l₂') acc with ⟨r, d⟩ | ⟨meets, r⟩
      · exact Or.inl ⟨r, d⟩
      · rw [r]; exact lift _ (fun es ok => step es meets ok) (next _)
    have key₁ : ∀ x ∈ l₁, ∃ a : String, x.1 = .atom a := fun x mx => (s₁.1 x mx).1
    have key₂ : ∀ x ∈ l₂, ∃ a : String, x.1 = .atom a := fun x mx => (s₂.1 x mx).1
    -- the field of the line at a key of its own
    have semPos : ∀ (a : String) (f₁ : Term) (xs : List (Term × Term)), l₁ = (.atom a, f₁) :: xs →
        ∀ w, MSem den tag fields w → FieldSem den f₁ (w (.atom a)) := by
      intro a f₁ xs e w hw
      have mem₁ : (Term.atom a, f₁) ∈ l₁ ++ l₂ := by simp [e]
      have fsome : mapLookup fields (.atom a) = some f₁ := by
        rw [hP, e]; exact lookup_head (lookup_below fun x mx => PBelow x mx _ mem₁)
      have := hw a
      unfold FSem at this
      rw [fsome] at this
      exact this
    -- the field of the negated literal at a key of its own
    have semNeg : ∀ (b : String) (f₂ : Term) (ys : List (Term × Term)), l₂ = (.atom b, f₂) :: ys →
        ∀ w, MSem den ntag nfields w → FieldSem den f₂ (w (.atom b)) := by
      intro b f₂ ys e w hw
      have mem₂ : (Term.atom b, f₂) ∈ l₁ ++ l₂ := by simp [e]
      have nsome : mapLookup nfields (.atom b) = some f₂ := by
        rw [hpre, e]; exact lookup_head (lookup_below fun x mx => preBelow x mx _ mem₂)
      have := hw b
      unfold FSem at this
      rw [nsome] at this
      exact this
    -- the default field of the negated literal at a key only the line has
    have semNegDefault : ∀ (a : String), (∀ x ∈ pre, Term.compare (Term.fuel x.1 (.atom a)) x.1 (.atom a) = .lt) →
        (∀ y ∈ l₂, Term.compare (Term.fuel (.atom a) y.1) (.atom a) y.1 = .lt) →
        ∀ w, MSem den ntag nfields w → FieldSem den (tagField ntag) (w (.atom a)) := by
      intro a hpre' hl₂ w hw
      have nnone : mapLookup nfields (.atom a) = Option.none := by
        rw [hpre, lookup_append, lookup_below hpre', lookup_above hl₂]; rfl
      have := hw a
      unfold FSem at this
      rw [nnone] at this
      exact (fieldSem_tagV ops dops esem.sound gn _).mpr this
    -- the default field of the line at a key only the negated literal has
    have semPosDefault : ∀ (b : String), (∀ x ∈ P, Term.compare (Term.fuel x.1 (.atom b)) x.1 (.atom b) = .lt) →
        (∀ y ∈ l₁, Term.compare (Term.fuel (.atom b) y.1) (.atom b) y.1 = .lt) →
        ∀ w, MSem den tag fields w → FieldSem den (tagField tag) (w (.atom b)) := by
      intro b hP' hl₁ w hw
      have fnone : mapLookup fields (.atom b) = Option.none := by
        rw [hP, lookup_append, lookup_below hP', lookup_above hl₁]; rfl
      have := hw b
      unfold FSem at this
      rw [fnone] at this
      exact (fieldSem_tagV ops dops esem.sound gt _).mpr this
    -- keys of what remains after a key of the line
    have posBelow : ∀ (a : String) (f₁ : Term) (xs l₂' : List (Term × Term)), l₁ = (.atom a, f₁) :: xs →
        (∀ y ∈ l₂', y ∈ l₂) → (∀ y ∈ l₂', Term.compare (Term.fuel (.atom a) y.1) (.atom a) y.1 = .lt) →
        ∀ x ∈ (P ++ [(Term.atom a, f₁)]) ++ pre, ∀ y ∈ xs ++ l₂', Term.compare (Term.fuel x.1 y.1) x.1 y.1 = .lt := by
      intro a f₁ xs l₂' e sub above x mx y my
      have head := fieldsV_head (e ▸ s₁)
      have hy : y ∈ l₁ ++ l₂ := by
        rw [e]; simp only [List.mem_append, List.mem_cons] at my ⊢
        rcases my with my | my
        · exact Or.inl (Or.inr my)
        · exact Or.inr (sub y my)
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mx
      rcases mx with (mx | rfl) | mx
      · exact PBelow x mx y hy
      · rcases List.mem_append.mp my with my | my
        · exact head y my
        · exact above y my
      · exact preBelow x mx y hy
    -- keys of what remains after a key of the negated literal
    have negBelow : ∀ (b : String) (f₂ : Term) (ys : List (Term × Term)), l₂ = (.atom b, f₂) :: ys →
        (∀ y ∈ l₁, Term.compare (Term.fuel (.atom b) y.1) (.atom b) y.1 = .lt) →
        ∀ x ∈ P ++ (pre ++ [(Term.atom b, f₂)]), ∀ y ∈ l₁ ++ ys, Term.compare (Term.fuel x.1 y.1) x.1 y.1 = .lt := by
      intro b f₂ ys e above x mx y my
      have head := fieldsV_head (e ▸ s₂)
      have hy : y ∈ l₁ ++ l₂ := by
        rw [e]; simp only [List.mem_append, List.mem_cons] at my ⊢
        rcases my with my | my
        · exact Or.inl my
        · exact Or.inr (Or.inr my)
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mx
      rcases mx with mx | mx | rfl
      · exact PBelow x mx y hy
      · exact preBelow x mx y hy
      · rcases List.mem_append.mp my with my | my
        · exact above y my
        · exact head y my
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => exact Or.inr ⟨[], done acc, meetNil⟩
      | cons y ys =>
        obtain ⟨k₂, f₂⟩ := y
        obtain ⟨b, rfl⟩ := key₂ _ List.mem_cons_self
        have h₂ := (s₂.1 _ List.mem_cons_self).2
        have e : Elixir.Module.Types.Descr.«map_line_disjoint/6» (D m) (fieldsTerm [])
            (fieldsTerm ((.atom b, f₂) :: ys)) tag ntag (entriesTerm acc) (.map S) =
            Elixir.Module.Types.Descr.«map_line_disjoint/9» (D m) (.atom b) (tagField tag) f₂ (fieldsTerm [])
              (fieldsTerm ys) tag ntag (entriesTerm acc) (.map S) := by
          rw [Elixir.Module.Types.Descr.«map_line_disjoint/6».eq_def]
          simp [fieldsTerm, Term.list, run₁]
        rw [e]
        exact viaField b (tagField tag) f₂ [] ys fd₁ h₂ (semPosDefault b (fun x mx => PBelow x mx (Term.atom b, f₂) (by simp))
            (by simp)) (semNeg b f₂ ys rfl)
          (fun es meets ok => meetOK_neg ops dops esem hm' hS tag ntag gt nfields negs line b f₂ h₂ [] ys es
            (semNeg b f₂ ys rfl) meets (fun y my => fieldsV_head s₂ y (by simpa using my)) ok)
          fun acc' => ih [] ys (by simp at size ⊢; omega) P (pre ++ [(Term.atom b, f₂)]) acc' (by simpa using hP)
            (by rw [hpre]; simp) (by simpa using negBelow b f₂ ys rfl (by simp))
    | cons x xs =>
      obtain ⟨k₁, f₁⟩ := x
      obtain ⟨a, rfl⟩ := key₁ _ List.mem_cons_self
      have h₁ := (s₁.1 _ List.mem_cons_self).2
      have head₁ := fieldsV_head s₁
      cases l₂ with
      | nil =>
        have e : Elixir.Module.Types.Descr.«map_line_disjoint/6» (D m) (fieldsTerm ((.atom a, f₁) :: xs))
            (fieldsTerm []) tag ntag (entriesTerm acc) (.map S) =
            Elixir.Module.Types.Descr.«map_line_disjoint/9» (D m) (.atom a) f₁ (tagField ntag) (fieldsTerm xs)
              (fieldsTerm []) tag ntag (entriesTerm acc) (.map S) := by
          rw [Elixir.Module.Types.Descr.«map_line_disjoint/6».eq_def]
          simp [fieldsTerm, Term.list, run₂]
        rw [e]
        have neg := semNegDefault a (fun x mx => preBelow x mx (Term.atom a, f₁) (by simp)) (by simp)
        exact viaField a f₁ (tagField ntag) xs [] h₁ fd₂ (semPos a f₁ xs rfl) neg
          (fun es meets ok => meetOK_pos ops dops esem hm' hS tag ntag nfields negs line a f₁ (tagField ntag) h₁ fd₂
            xs [] [] es neg meets (fun _ h => h) (fun y my => head₁ y (by simpa using my)) ok)
          fun acc' => ih xs [] (by simp at size ⊢; omega) (P ++ [(Term.atom a, f₁)]) pre acc' (by rw [hP]; simp)
            (by simpa using hpre) (by simpa using posBelow a f₁ xs [] rfl (fun _ h => h) (by simp))
      | cons y ys =>
        obtain ⟨k₂, f₂⟩ := y
        obtain ⟨b, rfl⟩ := key₂ _ List.mem_cons_self
        have h₂ := (s₂.1 _ List.mem_cons_self).2
        have head₂ := fieldsV_head s₂
        obtain ⟨t₁, o₁, rfl, ht₁⟩ := h₁
        obtain ⟨t₂, o₂, rfl, ht₂⟩ := h₂
        have fv₁ : FieldValue E (.tuple #[t₁, boolAtom o₁]) := ⟨t₁, o₁, rfl, ht₁⟩
        have fv₂ : FieldValue E (.tuple #[t₂, boolAtom o₂]) := ⟨t₂, o₂, rfl, ht₂⟩
        simp only [List.length_cons] at size
        rcases cmp : Term.compare (Term.fuel (.atom a) (.atom b)) (.atom a) (.atom b)
        · -- the key is only in the line
          have above : ∀ y ∈ (Term.atom b, Term.tuple #[t₂, boolAtom o₂]) :: ys,
              Term.compare (Term.fuel (.atom a) y.1) (.atom a) y.1 = .lt := by
            intro y my
            rcases List.mem_cons.mp my with rfl | my
            · exact cmp
            · exact cmp_lt_trans cmp (head₂ y my)
          have next := fun acc' => ih xs ((.atom b, .tuple #[t₂, boolAtom o₂]) :: ys) (by simp; omega)
            (P ++ [(Term.atom a, .tuple #[t₁, boolAtom o₁])]) pre acc' (by rw [hP]; simp) hpre
            (posBelow a _ xs _ rfl (fun _ h => h) above)
          have neg := semNegDefault a (fun x mx => preBelow x mx (Term.atom a, .tuple #[t₁, boolAtom o₁]) (by simp)) above
          by_cases no : ntag = .atom "open"
          · subst no
            have e : Elixir.Module.Types.Descr.«map_line_disjoint/6» (D m)
                (fieldsTerm ((.atom a, .tuple #[t₁, boolAtom o₁]) :: xs))
                (fieldsTerm ((.atom b, .tuple #[t₂, boolAtom o₂]) :: ys)) tag (.atom "open") (entriesTerm acc)
                (.map S) =
                Elixir.Module.Types.Descr.«map_line_disjoint/6» (D m) (fieldsTerm xs)
                  (fieldsTerm ((.atom b, .tuple #[t₂, boolAtom o₂]) :: ys)) tag (.atom "open")
                  (entriesTerm ((.atom a, .tuple #[t₁, boolAtom o₁], Option.none, xs) :: acc)) (.map S) := by
              rw [Elixir.Module.Types.Descr.«map_line_disjoint/6».eq_def]
              simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Erlang.erlang.«</2», cmp, entriesTerm_cons,
                entryTerm]
            rw [e]
            exact lift _ (fun es ok => meetOK_cov tag (.atom "open") nfields negs a _ xs _ es
              (fun y my => by
                rcases List.mem_append.mp my with my | my
                · exact head₁ y my
                · exact above y my) ok) (next _)
          by_cases nc : ntag = .atom "closed"
          · subst nc
            cases o₁
            · -- a required key of the line that the closed negated literal does not have
              refine Or.inl ⟨?_, fun w hw hn => ?_⟩
              · rw [Elixir.Module.Types.Descr.«map_line_disjoint/6».eq_def]
                simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Erlang.erlang.«</2», cmp, boolAtom,
                  Lynx.Except.andAlso, Erlang.erlang.«not/1»]
              · have h₁ := semPos a _ xs rfl w hw
                have h₂ := neg w hn
                rw [fieldSem_mk] at h₁
                rw [fieldSem_tagV ops dops esem.sound gn] at h₂
                rcases h₁ with ⟨-, h⟩ | ⟨x, hx, -⟩
                · cases h
                · simp [TagSem, hx] at h₂
            · have e : Elixir.Module.Types.Descr.«map_line_disjoint/6» (D m)
                  (fieldsTerm ((.atom a, .tuple #[t₁, boolAtom Bool.true]) :: xs))
                  (fieldsTerm ((.atom b, .tuple #[t₂, boolAtom o₂]) :: ys)) tag (.atom "closed") (entriesTerm acc)
                  (.map S) =
                  Elixir.Module.Types.Descr.«map_line_disjoint/9» (D m) (.atom a) (.tuple #[t₁, boolAtom Bool.true])
                    (tagField (.atom "closed")) (fieldsTerm xs) (fieldsTerm ((.atom b, .tuple #[t₂, boolAtom o₂]) :: ys))
                    tag (.atom "closed") (entriesTerm acc) (.map S) := by
                rw [Elixir.Module.Types.Descr.«map_line_disjoint/6».eq_def]
                simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Erlang.erlang.«</2», cmp, boolAtom,
                  Lynx.Except.andAlso, Erlang.erlang.«not/1», run₂]
              rw [e]
              exact viaField a _ _ xs _ fv₁ fd₂ (semPos a _ xs rfl) neg
                (fun es meets ok => meetOK_pos ops dops esem hm' hS tag _ nfields negs line a _ _ fv₁ fd₂ xs _ _ es
                  neg meets (fun _ h => h) (fun y my => by
                    rcases List.mem_append.mp my with my | my
                    · exact head₁ y my
                    · exact above y my) ok) next
          · have e : Elixir.Module.Types.Descr.«map_line_disjoint/6» (D m)
                (fieldsTerm ((.atom a, .tuple #[t₁, boolAtom o₁]) :: xs))
                (fieldsTerm ((.atom b, .tuple #[t₂, boolAtom o₂]) :: ys)) tag ntag (entriesTerm acc) (.map S) =
                Elixir.Module.Types.Descr.«map_line_disjoint/9» (D m) (.atom a) (.tuple #[t₁, boolAtom o₁])
                  (tagField ntag) (fieldsTerm xs) (fieldsTerm ((.atom b, .tuple #[t₂, boolAtom o₂]) :: ys))
                  tag ntag (entriesTerm acc) (.map S) := by
              rw [Elixir.Module.Types.Descr.«map_line_disjoint/6».eq_def]
              simp [fieldsTerm, Term.list, Erlang.erlang.«</2», cmp, tag_eq_false no, tag_eq_false nc,
                Lynx.Except.andAlso, run₂]
            rw [e]
            exact viaField a _ _ xs _ fv₁ fd₂ (semPos a _ xs rfl) neg
              (fun es meets ok => meetOK_pos ops dops esem hm' hS tag ntag nfields negs line a _ _ fv₁ fd₂ xs _ _ es
                neg meets (fun _ h => h) (fun y my => by
                  rcases List.mem_append.mp my with my | my
                  · exact head₁ y my
                  · exact above y my) ok) next
        · -- the key is in both
          have ab : a = b := Std.compare_eq_iff_eq.mp (by rw [← atoms_cmp]; exact cmp)
          subst ab
          have above : ∀ y ∈ xs ++ ys, Term.compare (Term.fuel (.atom a) y.1) (.atom a) y.1 = .lt := by
            intro y my
            rcases List.mem_append.mp my with my | my
            · exact head₁ y my
            · exact head₂ y my
          have e : Elixir.Module.Types.Descr.«map_line_disjoint/6» (D m)
              (fieldsTerm ((.atom a, .tuple #[t₁, boolAtom o₁]) :: xs))
              (fieldsTerm ((.atom a, .tuple #[t₂, boolAtom o₂]) :: ys)) tag ntag (entriesTerm acc) (.map S) =
              Elixir.Module.Types.Descr.«map_line_disjoint/9» (D m) (.atom a) (.tuple #[t₁, boolAtom o₁])
                (.tuple #[t₂, boolAtom o₂]) (fieldsTerm xs) (fieldsTerm ys) tag ntag (entriesTerm acc) (.map S) := by
            rw [Elixir.Module.Types.Descr.«map_line_disjoint/6».eq_def]
            simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2»]
          rw [e]
          have neg := semNeg a _ ys rfl
          exact viaField a _ _ xs ys fv₁ fv₂ (semPos a _ xs rfl) neg
            (fun es meets ok => meetOK_pos ops dops esem hm' hS tag ntag nfields negs line a _ _ fv₁ fv₂ xs _ ys es
              neg meets (fun y my => List.mem_cons_of_mem _ my) above ok)
            fun acc' => ih xs ys (by omega) (P ++ [(Term.atom a, .tuple #[t₁, boolAtom o₁])])
              (pre ++ [(Term.atom a, .tuple #[t₂, boolAtom o₂])]) acc' (by rw [hP]; simp) (by rw [hpre]; simp)
              (fun x mx y my => by
                have hy : y ∈ (Term.atom a, Term.tuple #[t₁, boolAtom o₁]) :: xs ++
                    (Term.atom a, Term.tuple #[t₂, boolAtom o₂]) :: ys := by
                  rcases List.mem_append.mp my with my | my <;> simp [my]
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mx
                rcases mx with ((mx | rfl) | mx | rfl)
                · exact PBelow x mx y hy
                · exact above y my
                · exact preBelow x mx y hy
                · exact above y my)
        · -- the key is only in the negated literal
          have lt : Term.compare (Term.fuel (.atom b) (.atom a)) (.atom b) (.atom a) = .lt :=
            Lynx.Term.compare_gt_iff_lt.mp cmp
          have above : ∀ y ∈ (Term.atom a, Term.tuple #[t₁, boolAtom o₁]) :: xs,
              Term.compare (Term.fuel (.atom b) y.1) (.atom b) y.1 = .lt := by
            intro y my
            rcases List.mem_cons.mp my with rfl | my
            · exact lt
            · exact cmp_lt_trans lt (head₁ y my)
          have next := fun acc' => ih ((.atom a, .tuple #[t₁, boolAtom o₁]) :: xs) ys (by simp; omega) P
            (pre ++ [(Term.atom b, .tuple #[t₂, boolAtom o₂])]) acc' hP (by rw [hpre]; simp)
            (negBelow b _ ys rfl above)
          have neg := semNeg b _ ys rfl
          have pos := semPosDefault b (fun x mx => PBelow x mx (Term.atom b, .tuple #[t₂, boolAtom o₂]) (by simp)) above
          have step : ∀ es, (∃ o, FieldSem den (tagField tag) o ∧ FieldSem den (.tuple #[t₂, boolAtom o₂]) o) →
              MeetOK E den m S tag ntag nfields negs es ((.atom a, .tuple #[t₁, boolAtom o₁]) :: xs) ys →
              MeetOK E den m S tag ntag nfields negs
                ((.atom b, tagField tag, some (.tuple #[t₂, boolAtom o₂]), (.atom a, .tuple #[t₁, boolAtom o₁]) :: xs) :: es)
                ((.atom a, .tuple #[t₁, boolAtom o₁]) :: xs) ((.atom b, .tuple #[t₂, boolAtom o₂]) :: ys) :=
            fun es meets ok => meetOK_neg ops dops esem hm' hS tag ntag gt nfields negs line b _ fv₂ _ ys es neg meets
              (fun y my => by
                rcases List.mem_append.mp my with my | my
                · exact above y my
                · exact head₂ y my) ok
          by_cases tc : tag = .atom "closed"
          · subst tc
            cases o₂
            · -- a required key of the negated literal that the closed line does not have
              refine Or.inl ⟨?_, fun w hw hn => ?_⟩
              · rw [Elixir.Module.Types.Descr.«map_line_disjoint/6».eq_def]
                simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp,
                  boolAtom, Lynx.Except.andAlso, Erlang.erlang.«not/1»]
              · have h₁ := pos w hw
                have h₂ := neg w hn
                rw [fieldSem_mk] at h₂
                rw [fieldSem_tagV ops dops esem.sound gt] at h₁
                rcases h₂ with ⟨-, h⟩ | ⟨x, hx, -⟩
                · cases h
                · simp [TagSem, hx] at h₁
            · have e : Elixir.Module.Types.Descr.«map_line_disjoint/6» (D m)
                  (fieldsTerm ((.atom a, .tuple #[t₁, boolAtom o₁]) :: xs))
                  (fieldsTerm ((.atom b, .tuple #[t₂, boolAtom Bool.true]) :: ys)) (.atom "closed") ntag
                  (entriesTerm acc) (.map S) =
                  Elixir.Module.Types.Descr.«map_line_disjoint/9» (D m) (.atom b) (tagField (.atom "closed"))
                    (.tuple #[t₂, boolAtom Bool.true]) (fieldsTerm ((.atom a, .tuple #[t₁, boolAtom o₁]) :: xs))
                    (fieldsTerm ys) (.atom "closed") ntag (entriesTerm acc) (.map S) := by
                rw [Elixir.Module.Types.Descr.«map_line_disjoint/6».eq_def]
                simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp,
                  boolAtom, Lynx.Except.andAlso, Erlang.erlang.«not/1», run₁]
              rw [e]
              exact viaField b _ _ _ ys fd₁ fv₂ pos neg step next
          · have e : Elixir.Module.Types.Descr.«map_line_disjoint/6» (D m)
                (fieldsTerm ((.atom a, .tuple #[t₁, boolAtom o₁]) :: xs))
                (fieldsTerm ((.atom b, .tuple #[t₂, boolAtom o₂]) :: ys)) tag ntag (entriesTerm acc) (.map S) =
                Elixir.Module.Types.Descr.«map_line_disjoint/9» (D m) (.atom b) (tagField tag)
                  (.tuple #[t₂, boolAtom o₂]) (fieldsTerm ((.atom a, .tuple #[t₁, boolAtom o₁]) :: xs))
                  (fieldsTerm ys) tag ntag (entriesTerm acc) (.map S) := by
              rw [Elixir.Module.Types.Descr.«map_line_disjoint/6».eq_def]
              simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp, tag_eq_false tc,
                Lynx.Except.andAlso, run₁]
            rw [e]
            exact viaField b _ _ _ ys fd₁ fv₂ pos neg step next

/-- Map literals of value maps. -/
def MapLitV (E : Term → Prop) (t : Term) : Prop :=
  ∃ (k : Int) (tag : Term) (l : List (Term × Term)), t = .tuple #[.integer k, tag, fieldsTerm l] ∧
    TagV E tag ∧ FieldsV E l

/-! Monotonicity of fields in their element types. -/

theorem DomsV.mono {E E' : Term → Prop} (h : ∀ e, E e → E' e) {dl : List (Term × Term)} (hd : DomsV E dl) :
    DomsV E' dl :=
  ⟨fun e me => ⟨(hd.1 e me).1, h _ (hd.1 e me).2⟩, hd.2⟩

theorem TagV.mono {E E' : Term → Prop} (h : ∀ e, E e → E' e) {tag : Term} (ht : TagV E tag) : TagV E' tag := by
  rcases ht with e | e | ⟨dl, e, hd⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr ⟨dl, e, DomsV.mono h hd⟩)

theorem FieldsV.mono {E E' : Term → Prop} (h : ∀ e, E e → E' e) {l : List (Term × Term)} (hl : FieldsV E l) :
    FieldsV E' l :=
  ⟨fun e me => ⟨(hl.1 e me).1, fieldValue_mono h (hl.1 e me).2⟩, hl.2⟩

theorem MapLitV.mono {E E' : Term → Prop} (h : ∀ e, E e → E' e) {t : Term} (ht : MapLitV E t) : MapLitV E' t :=
  let ⟨k, tag, l, e, tv, fv⟩ := ht; ⟨k, tag, l, e, TagV.mono h tv, FieldsV.mono h fv⟩

theorem TagV.atom {tag : String} (g : tag = "open" ∨ tag = "closed") : TagV E (.atom tag) := by
  rcases g with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

theorem TagV.of_atom {tag : String} (g : TagV E (.atom tag)) : tag = "open" ∨ tag = "closed" := by
  rcases g with e | e | ⟨dl, e, -⟩
  · exact Or.inl (Term.atom.inj e)
  · exact Or.inr (Term.atom.inj e)
  · exact absurd e.symm (fieldsTerm_ne_atom dl tag)

theorem MapLitV.atom {k : Int} {tag : String} {l : List (Term × Term)} (g : tag = "open" ∨ tag = "closed")
    (sl : FieldsV E l) : MapLitV E (.tuple #[.integer k, .atom tag, fieldsTerm l]) :=
  ⟨k, _, l, rfl, TagV.atom g, sl⟩

/-- Literals of value maps are open or closed, or have domains. -/
theorem MapLitV.cases {t : Term} (h : MapLitV E t) :
    (∃ (k : Int) (tag : String) (l : List (Term × Term)), t = .tuple #[.integer k, .atom tag, fieldsTerm l] ∧
      (tag = "open" ∨ tag = "closed") ∧ FieldsV E l) ∨
    ∃ (k : Int) (dl l : List (Term × Term)), t = .tuple #[.integer k, fieldsTerm dl, fieldsTerm l] ∧ DomsV E dl ∧
      FieldsV E l := by
  obtain ⟨k, tag, l, rfl, g, sl⟩ := h
  rcases g with rfl | rfl | ⟨dl, rfl, dv⟩
  · exact Or.inl ⟨k, "open", l, rfl, Or.inl rfl, sl⟩
  · exact Or.inl ⟨k, "closed", l, rfl, Or.inr rfl, sl⟩
  · exact Or.inr ⟨k, dl, l, rfl, dv, sl⟩

theorem fieldsTerm_inj : ∀ {l l' : List (Term × Term)}, fieldsTerm l = fieldsTerm l' → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [fieldsTerm, Term.list] at h
  | _ :: _, [], h => by simp [fieldsTerm, Term.list] at h
  | (a, b) :: l, (a', b') :: l', h => by
    simp only [fieldsTerm_cons, Term.cons.injEq, Term.tuple.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    have e₀ := congrArg (fun a : Array Term => a[0]?) h₁
    have e₁ := congrArg (fun a : Array Term => a[1]?) h₁
    simp at e₀ e₁
    rw [e₀, e₁, fieldsTerm_inj h₂]

theorem nsem_lit {k : Int} {tag : Term} {l : List (Term × Term)} {w : (MW V)} :
    NSem den (.tuple #[.integer k, tag, fieldsTerm l]) w ↔ MSem den tag l w := by
  constructor
  · rintro ⟨k', tag', l', e, h⟩
    simp only [Term.tuple.injEq] at e
    have e₁ := congrArg (fun a : Array Term => a[1]?) e
    have e₂ := congrArg (fun a : Array Term => a[2]?) e
    simp at e₁ e₂
    rw [e₁, fieldsTerm_inj e₂]
    exact h
  · intro h; exact ⟨k, tag, l, rfl, h⟩

/-- The atoms of the kinds of domains, in increasing order. -/
def kindAtoms : List Term := domainKinds.map Term.atom

theorem domainKinds_nodup : domainKinds.Nodup := by decide

theorem kindAtoms_nodup : kindAtoms.Nodup := by
  rw [kindAtoms, List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact (List.nodup_iff_pairwise_ne.mp domainKinds_nodup).imp fun ne e => ne (Term.atom.inj e)

open Classical in
theorem nodup_length_le : ∀ {l L : List Term}, l.Nodup → (∀ x ∈ l, x ∈ L) → l.length ≤ L.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, L, nd, h => by
    obtain ⟨nx, nxs⟩ := List.nodup_cons.mp nd
    have mx := h x List.mem_cons_self
    have le := nodup_length_le (L := L.eraseP fun z => decide (z = x)) nxs fun y my =>
      (List.mem_eraseP_of_neg (by simpa using fun e : y = x => nx (e ▸ my))).mpr (h y (List.mem_cons_of_mem _ my))
    rw [List.length_eraseP_of_mem mx (by simp)] at le
    have := List.length_pos_of_mem mx
    simp only [List.length_cons]
    omega

open Classical in
theorem nodup_full {l L : List Term} (nd : l.Nodup) (h : ∀ x ∈ l, x ∈ L) (len : L.length ≤ l.length) :
    ∀ y ∈ L, y ∈ l := by
  intro y my
  refine Classical.byContradiction fun ny => ?_
  have le := nodup_length_le (L := L.eraseP fun z => decide (z = y)) nd fun x mx =>
    (List.mem_eraseP_of_neg (by simpa using fun e : x = y => ny (e ▸ mx))).mpr (h x mx)
  rw [List.length_eraseP_of_mem my (by simp)] at le
  have := List.length_pos_of_mem my
  omega

/-- Domains name every kind exactly when they have twelve of them. -/
theorem doms_length {dl : List (Term × Term)} (dv : DomsV E dl) :
    dl.length = 12 ↔ ∀ s ∈ domainKinds, (mapLookup dl (.atom s)).isSome := by
  have nd : (dl.map Prod.fst).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact dv.2.imp fun lt e => by rw [e, compare_self] at lt; cases lt
  have sub : ∀ x ∈ dl.map Prod.fst, x ∈ kindAtoms := fun x mx => by
    obtain ⟨e, me, rfl⟩ := List.mem_map.mp mx
    obtain ⟨⟨s, es, ms⟩, -⟩ := dv.1 e me
    rw [es]; exact List.mem_map.mpr ⟨s, ms, rfl⟩
  have len : kindAtoms.length = 12 := rfl
  have mem : ∀ s, Term.atom s ∈ dl.map Prod.fst ↔ (mapLookup dl (.atom s)).isSome := fun s => by
    rw [mapLookup_isSome]
    constructor
    · intro m
      obtain ⟨x, mx, ex⟩ := List.mem_map.mp m
      exact ⟨x, mx, by rw [ex]; exact compareExact_self _⟩
    · rintro ⟨x, mx, ex⟩
      exact List.mem_map.mpr ⟨x, mx, (atom_compareExact_eq s x.1).mp ex⟩
  constructor
  · intro l s ms
    exact (mem s).mp (nodup_full nd sub (by simp [len, l]) _ (List.mem_map.mpr ⟨s, ms, rfl⟩))
  · intro all
    have le₁ := nodup_length_le nd sub
    have le₂ := nodup_length_le kindAtoms_nodup fun x mx => by
      obtain ⟨s, ms, rfl⟩ := List.mem_map.mp mx
      exact (mem s).mpr (all s ms)
    simp only [List.length_map, len] at le₁ le₂
    omega

theorem lookup_mem_key {l : List (Term × Term)} {k f : Term} (h : mapLookup l k = some f) :
    ∃ e ∈ l, compareExact (fuel k e.1) k e.1 = .eq ∧ e.2 = f := by
  unfold mapLookup at h
  simp only [equalExact_eq_decide] at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨e, List.mem_of_find?_eq_some he, by simpa using List.find?_some he, rfl⟩

theorem lookup_of_dom : ∀ {dl : List (Term × Term)}, DomsV E dl → ∀ {e : Term × Term}, e ∈ dl →
    ∃ s, e.1 = .atom s ∧ s ∈ domainKinds ∧ mapLookup dl (.atom s) = some e.2
  | [], _, _, me => by simp at me
  | x :: xs, dv, e, me => by
    obtain ⟨⟨a, ha, ka⟩, -⟩ := dv.1 x List.mem_cons_self
    have tail : DomsV E xs := ⟨fun e me => dv.1 e (List.mem_cons_of_mem _ me), (List.pairwise_cons.mp dv.2).2⟩
    obtain ⟨k, f⟩ := x
    simp only at ha
    subst ha
    rcases List.mem_cons.mp me with rfl | me
    · exact ⟨a, rfl, ka, by simp [lookup_cons_atom]⟩
    · obtain ⟨s, es, ks, look⟩ := lookup_of_dom tail me
      have lt := (List.pairwise_cons.mp dv.2).1 e me
      rw [es] at lt
      have ne : a ≠ s := fun h => by subst h; exact cmp_lt_ne lt rfl
      exact ⟨s, es, ks, by rw [lookup_cons_atom, ite_eq_right ne]; exact look⟩

/-- Domains allow at a kind what its domain type holds, if any. -/
theorem tagSem_dom_iff (hnone : ∀ v, ¬den (.map []) v) (dl : List (Term × Term)) (s : String) (o : Option V) :
    TagSem den (fieldsTerm dl) s o ↔
      o = Option.none ∨ ∃ v T, o = some v ∧ mapLookup dl (.atom s) = some T ∧ den T v := by
  rw [tagSem_dom, show (Term.atom "true") = boolAtom Bool.true from rfl, fieldSem_mk]
  cases h : mapLookup dl (.atom s) <;> cases o <;> simp [hnone]

/-- The domains of a tag fit within those of another at the keys of every kind. -/
def TagIncl (den : Term → V → Prop) (tag ntag : Term) : Prop :=
  ∀ s ∈ domainKinds, ∀ o, TagSem den tag s o → TagSem den ntag s o

/-- `lists:all/2` of a closure that decides a property of every element. -/
theorem all_sem {K' : Nat} (mo nm : String) (caps : Array Term) (l : List Term) {m : Nat} (hm : K' + 1 ≤ m)
    (P : Term → Prop) (body : Nat → Term → Except Exception Term)
    (call : ∀ m x, Lynx.Dispatcher.pure (D (m + 1)) (.function false mo nm 1 caps) #[x] = body m x)
    (each : ∀ x ∈ l, ∃ b : Bool, (∀ m, K' ≤ m → body m x = .ok (boolAtom b)) ∧ (b = Bool.true ↔ P x)) :
    ∃ b : Bool, Erlang.lists.«all/2» (D m) (.function false mo nm 1 caps) (Term.list l) = .ok (boolAtom b) ∧
      (b = Bool.true ↔ ∀ x ∈ l, P x) := by
  classical
  let res : Term → Bool := fun x => if h : x ∈ l then Classical.choose (each x h) else Bool.false
  have hres : ∀ x (mx : x ∈ l), res x = Classical.choose (each x mx) := fun x mx => by simp only [res, dite_eq_left mx]
  obtain ⟨n, rfl, hn⟩ := succ_of_le hm
  refine ⟨l.all res, all_list _ _ _ _ res l fun x mx => ?_, ?_⟩
  · rw [call n x, hres x mx]
    exact (Classical.choose_spec (each x mx)).1 n hn
  · rw [List.all_eq_true]
    constructor
    · intro h x mx
      have := h x mx
      rw [hres x mx] at this
      exact (Classical.choose_spec (each x mx)).2.mp this
    · intro h x mx
      rw [hres x mx]
      exact (Classical.choose_spec (each x mx)).2.mpr (h x mx)

/-- `subtype_static?/3` decides inclusion on element types. -/
theorem sub_sem (ops : ElemOk E K) (_dops : ElemDiff E K) (esem : ElemSemS E K V den Safe) {m : Nat} (hm : K ≤ m)
    {S : List (Term × Term)} (hS : Safe S) {a b : Term} (ha : E a) (hb : E b) :
    ∃ s : Bool, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«subtype_static?/3» (D m) a b (.map S) = .ok (boolAtom s)) ∧
      (s = Bool.true ↔ ∀ v, den a v → den b v) := by
  obtain ⟨s, hs⟩ := static_of_edsub (ops.sub ha hb S)
  exact ⟨s, hs, esem.static_sub ha hb hS hm (hs m hm)⟩

theorem tagSem_closed {kind : String} {o : Option V} : TagSem den (.atom "closed") kind o ↔ o = Option.none := by
  simp [TagSem]

/-- `map_check_domain_keys?/3` decides whether the domains of a literal fit within those of a negated one, except
for open literals and closed negations, which `map_line_empty?/4` skips before. -/
theorem check_val (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSemS E K V den Safe) {m : Nat} (hm : K + 1 ≤ m)
    {S : List (Term × Term)} (hS : Safe S) {tag ntag : Term} (gt : TagV E tag) (gn : TagV E ntag)
    (skip : ¬(tag = .atom "open" ∧ ntag = .atom "closed")) :
    ∃ b : Bool, Elixir.Module.Types.Descr.«map_check_domain_keys?/3» (D m) tag ntag (.map S) = .ok (boolAtom b) ∧
      (b = Bool.true ↔ TagIncl den tag ntag) := by
  obtain ⟨v₀⟩ := esem.inhabited
  have hm' : K ≤ m := by omega
  by_cases tc : tag = .atom "closed"
  · subst tc
    refine ⟨Bool.true, by rw [Elixir.Module.Types.Descr.«map_check_domain_keys?/3».eq_def]; rfl, ?_⟩
    simp only [true_iff]
    intro s _ o h
    rw [tagSem_closed.mp h]
    exact tagSem_none _ _
  by_cases no : ntag = .atom "open"
  · subst no
    refine ⟨Bool.true, by
      rw [Elixir.Module.Types.Descr.«map_check_domain_keys?/3».eq_def]; split <;> simp_all [boolAtom], ?_⟩
    simp only [true_iff]
    intro s _ o _
    exact Or.inl rfl
  have hnone := (sem_none ops dops esem.toElemSem.sound).2
  -- subtype answers on domain types, run by the closures of `map_check_domain_keys?/3`
  rcases gt with rfl | rfl | ⟨dl, rfl, dv⟩
  · rcases gn with rfl | rfl | ⟨nl, rfl, nv⟩
    · exact absurd rfl no
    · exact absurd ⟨rfl, rfl⟩ skip
    · obtain ⟨b, run, sem⟩ := all_sem (K' := K) "Elixir.Module.Types.Descr" "-map_check_domain_keys?/3-fun-0-"
        #[.map S] (nl.map fun e => .tuple #[e.1, e.2]) hm (fun x => ∀ e ∈ nl, x = .tuple #[e.1, e.2] → ∀ v, den e.2 v)
        (fun m x => Elixir.Module.Types.Descr.«-map_check_domain_keys?/3-fun-0-/2» (D m) (.map S) x)
        (fun m x => by simp)
        (fun x mx => by
          obtain ⟨e, me, rfl⟩ := List.mem_map.mp mx
          obtain ⟨b, run, sem⟩ := sub_sem ops dops esem hm' hS ops.term (nv.1 e me).2
          refine ⟨b, fun m hm => by simp [Elixir.Module.Types.Descr.«-map_check_domain_keys?/3-fun-0-/2», run m hm], ?_⟩
          rw [sem]
          constructor
          · intro h e' me' ee v
            simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at ee
            rw [← ee.2]; exact h v (esem.term v)
          · intro h v _; exact h e me rfl v)
      refine ⟨(nl.length == 12) && b, ?_, ?_⟩
      · have ne := fieldsTerm_ne_atom nl
        have len : Erlang.erlang.«length/1» (fieldsTerm nl) = .ok (.integer nl.length) := by
          simpa [fieldsTerm] using length_list (nl.map fun e => .tuple #[e.1, e.2])
        have all : Erlang.lists.«all/2» (D m) _ (fieldsTerm nl) = _ := run
        generalize fieldsTerm nl = T at ne len all
        rw [Elixir.Module.Types.Descr.«map_check_domain_keys?/3».eq_def]
        split
        all_goals first | (exfalso; simp_all; done) | skip
        simp only [len, pure_bind, Lynx.Except.ok_bind]
        by_cases twelve : nl.length = 12
        · simp [twelve, Erlang.erlang.«==/2», Lynx.Except.andAlso, all, Term.true]
        · have : (nl.length : Int) ≠ 12 := by omega
          simp [twelve, this, Erlang.erlang.«==/2», Lynx.Except.andAlso, Term.false, boolAtom]
      · simp only [Bool.and_eq_true, beq_iff_eq, sem, doms_length nv, TagIncl, tagSem_dom_iff hnone]
        constructor
        · rintro ⟨present, all⟩ s ms o _
          rcases o with _ | v
          · exact Or.inl rfl
          · obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (present s ms)
            obtain ⟨e, me, rfl⟩ := lookup_mem hT
            exact Or.inr ⟨v, _, rfl, hT, all _ (List.mem_map.mpr ⟨e, me, rfl⟩) e me rfl v⟩
        · intro h
          refine ⟨fun s ms => ?_, fun x mx e me ex v => ?_⟩
          · rcases h s ms (some v₀) (Or.inl rfl) with h | ⟨v, T, -, hT, -⟩
            · cases h
            · rw [hT]; rfl
          · obtain ⟨s, es, ks, look⟩ := lookup_of_dom nv me
            rcases h s ks (some v) (Or.inl rfl) with h | ⟨v', T, ev, hT, hv⟩
            · cases h
            · cases ev; rw [look] at hT; cases hT; exact hv
  · exact absurd rfl tc
  · rcases gn with rfl | rfl | ⟨nl, rfl, nv⟩
    · exact absurd rfl no
    · obtain ⟨b, run, sem⟩ := all_sem (K' := K) "Elixir.Module.Types.Descr" "-map_check_domain_keys?/3-fun-1-"
        #[.map S] (dl.map fun e => .tuple #[e.1, e.2]) hm (fun x => ∀ e ∈ dl, x = .tuple #[e.1, e.2] → ∀ v, ¬den e.2 v)
        (fun m x => Elixir.Module.Types.Descr.«-map_check_domain_keys?/3-fun-1-/2» (D m) (.map S) x)
        (fun m x => by simp)
        (fun x mx => by
          obtain ⟨e, me, rfl⟩ := List.mem_map.mp mx
          obtain ⟨b, run⟩ := ops.empty (dv.1 e me).2 S
          refine ⟨b, fun m hm => by simp [Elixir.Module.Types.Descr.«-map_check_domain_keys?/3-fun-1-/2», run m hm], ?_⟩
          rw [esem.empty (dv.1 e me).2 hS hm' (run m hm')]
          constructor
          · intro h e' me' ee
            simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at ee
            rw [← ee.2]; exact h
          · intro h; exact h e me rfl)
      refine ⟨b, ?_, ?_⟩
      · have ne := fieldsTerm_ne_atom dl
        have all : Erlang.lists.«all/2» (D m) _ (fieldsTerm dl) = _ := run
        generalize fieldsTerm dl = T at ne all
        rw [Elixir.Module.Types.Descr.«map_check_domain_keys?/3».eq_def]
        split <;> simp_all
      · rw [sem]
        simp only [TagIncl, tagSem_dom_iff hnone, tagSem_closed]
        constructor
        · rintro all s ms o (h | ⟨v, T, rfl, hT, hv⟩)
          · exact h
          · obtain ⟨e, me, rfl⟩ := lookup_mem hT
            exact absurd hv (all _ (List.mem_map.mpr ⟨e, me, rfl⟩) e me rfl v)
        · intro h x mx e me ex v hv
          obtain ⟨s, es, ks, look⟩ := lookup_of_dom dv me
          cases h s ks (some v) (Or.inr ⟨v, _, rfl, look, hv⟩)
    · obtain ⟨b, run, sem⟩ := all_sem (K' := K) "Elixir.Module.Types.Descr" "-map_check_domain_keys?/3-fun-2-"
        #[.map S, fieldsTerm nl] (dl.map fun e => .tuple #[e.1, e.2]) hm
        (fun x => ∀ e ∈ dl, x = .tuple #[e.1, e.2] → ∀ v, den e.2 v →
          ∃ T, mapLookup nl e.1 = some T ∧ den T v)
        (fun m x => Elixir.Module.Types.Descr.«-map_check_domain_keys?/3-fun-2-/3» (D m) (.map S) (fieldsTerm nl) x)
        (fun m x => by simp)
        (fun x mx => by
          obtain ⟨e, me, rfl⟩ := List.mem_map.mp mx
          obtain ⟨s, es, -, -⟩ := lookup_of_dom dv me
          have find := find_dom s nv
          have he : ∀ e' ∈ dl, Term.tuple #[e.1, e.2] = .tuple #[e'.1, e'.2] → e' = e := fun e' _ ee => by
            simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at ee
            exact Prod.ext ee.1.symm ee.2.symm
          cases look : mapLookup nl (.atom s) with
          | none =>
            obtain ⟨b, run, sem⟩ := sub_sem ops dops esem hm' hS (dv.1 e me).2 ops.none
            refine ⟨b, fun m hm => by
              simp [Elixir.Module.Types.Descr.«-map_check_domain_keys?/3-fun-2-/3», es, find, look, run m hm], ?_⟩
            rw [sem]
            constructor
            · intro h e' me' ee v hv
              obtain rfl := he e' me' ee
              exact absurd (h v hv) (hnone v)
            · intro h v hv
              obtain ⟨T, hT, -⟩ := h e me rfl v hv
              rw [es, look] at hT; cases hT
          | some T =>
            obtain ⟨f, mf, rfl⟩ := lookup_mem look
            obtain ⟨b, run, sem⟩ := sub_sem ops dops esem hm' hS (dv.1 e me).2 (nv.1 f mf).2
            refine ⟨b, fun m hm => by
              simp [Elixir.Module.Types.Descr.«-map_check_domain_keys?/3-fun-2-/3», es, find, look, run m hm], ?_⟩
            rw [sem]
            constructor
            · intro h e' me' ee v hv
              obtain rfl := he e' me' ee
              exact ⟨f.2, by rw [es, look], h v hv⟩
            · intro h v hv
              obtain ⟨T, hT, hv'⟩ := h e me rfl v hv
              rw [es, look] at hT; cases hT; exact hv')
      refine ⟨b, ?_, ?_⟩
      · have ne₁ := fieldsTerm_ne_atom dl
        have ne₂ := fieldsTerm_ne_atom nl
        have all : Erlang.lists.«all/2» (D m) _ (fieldsTerm dl) = _ := run
        generalize fieldsTerm nl = T₂ at ne₂ all
        generalize fieldsTerm dl = T₁ at ne₁ all
        rw [Elixir.Module.Types.Descr.«map_check_domain_keys?/3».eq_def]
        split <;> simp_all
      · rw [sem]
        simp only [TagIncl, tagSem_dom_iff hnone]
        constructor
        · rintro all s ms o (h | ⟨v, T, rfl, hT, hv⟩)
          · exact Or.inl h
          · obtain ⟨e, me, ek, rfl⟩ := lookup_mem_key hT
            have es : e.1 = .atom s := (atom_compareExact_eq s e.1).mp ek
            obtain ⟨T', hT', hv'⟩ := all _ (List.mem_map.mpr ⟨e, me, rfl⟩) e me rfl v hv
            rw [es] at hT'
            exact Or.inr ⟨v, T', rfl, hT', hv'⟩
        · intro h x mx e me ex v hv
          obtain ⟨s, es, ks, look⟩ := lookup_of_dom dv me
          rcases h s ks (some v) (Or.inr ⟨v, _, rfl, look, hv⟩) with h | ⟨v', T, ev, hT, hv'⟩
          · cases h
          · cases ev; exact ⟨T, by rw [es]; exact hT, hv'⟩

/-- `lists:all/2` of a closure answering true only for elements with a property. -/
theorem all_sound {K' : Nat} (mo nm : String) (caps : Array Term) (l : List Term) {m : Nat} (hm : K' + 1 ≤ m)
    (P : Term → Prop) (body : Nat → Term → Except Exception Term)
    (call : ∀ m x, Lynx.Dispatcher.pure (D (m + 1)) (.function false mo nm 1 caps) #[x] = body m x)
    (each : ∀ x ∈ l, ∃ b : Bool, (∀ m, K' ≤ m → body m x = .ok (boolAtom b)) ∧ (b = Bool.true → P x)) :
    ∃ b : Bool, Erlang.lists.«all/2» (D m) (.function false mo nm 1 caps) (Term.list l) = .ok (boolAtom b) ∧
      (b = Bool.true → ∀ x ∈ l, P x) := by
  obtain ⟨b, run, sem⟩ := all_sem (K' := K') mo nm caps l hm
    (fun x => x ∈ l ∧ ∀ h : x ∈ l, Classical.choose (each x h) = Bool.true) body call (fun x mx =>
      ⟨Classical.choose (each x mx), (Classical.choose_spec (each x mx)).1,
        ⟨fun h => ⟨mx, fun _ => h⟩, fun h => h.2 mx⟩⟩)
  exact ⟨b, run, fun hb x mx => (Classical.choose_spec (each x mx)).2 ((sem.mp hb x mx).2 mx)⟩

/-- `subtype_static?/3` answers true only for inclusions of element types, under sound element checks. -/
theorem sub_sound (ops : ElemOk E K) (esem : ElemSoundS E K V den Safe) {m : Nat} (hm : K ≤ m)
    {S : List (Term × Term)} (hS : Safe S) {a b : Term} (ha : E a) (hb : E b) :
    ∃ s : Bool, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«subtype_static?/3» (D m) a b (.map S) = .ok (boolAtom s)) ∧
      (s = Bool.true → ∀ v, den a v → den b v) := by
  obtain ⟨s, hs⟩ := static_of_edsub (ops.sub ha hb S)
  exact ⟨s, hs, fun h => by subst h; exact esem.static_sub ha hb hS hm (hs m hm)⟩

/-- `map_check_domain_keys?/3` answers true only when the domains of a literal fit within those of a negated one,
under sound element checks. -/
theorem check_sound (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSoundS E K V den Safe) {m : Nat}
    (hm : K + 1 ≤ m) {S : List (Term × Term)} (hS : Safe S) {tag ntag : Term} (gt : TagV E tag) (gn : TagV E ntag)
    (skip : ¬(tag = .atom "open" ∧ ntag = .atom "closed")) :
    ∃ b : Bool, Elixir.Module.Types.Descr.«map_check_domain_keys?/3» (D m) tag ntag (.map S) = .ok (boolAtom b) ∧
      (b = Bool.true → TagIncl den tag ntag) := by
  have hm' : K ≤ m := by omega
  by_cases tc : tag = .atom "closed"
  · subst tc
    refine ⟨Bool.true, by rw [Elixir.Module.Types.Descr.«map_check_domain_keys?/3».eq_def]; rfl, ?_⟩
    intro _ s _ o h
    rw [tagSem_closed.mp h]
    exact tagSem_none _ _
  by_cases no : ntag = .atom "open"
  · subst no
    refine ⟨Bool.true, by
      rw [Elixir.Module.Types.Descr.«map_check_domain_keys?/3».eq_def]; split <;> simp_all [boolAtom], ?_⟩
    intro _ s _ o _
    exact Or.inl rfl
  have hnone := (sem_none ops dops esem.toElemSound).2
  rcases gt with rfl | rfl | ⟨dl, rfl, dv⟩
  · rcases gn with rfl | rfl | ⟨nl, rfl, nv⟩
    · exact absurd rfl no
    · exact absurd ⟨rfl, rfl⟩ skip
    · obtain ⟨b, run, sem⟩ := all_sound (K' := K) "Elixir.Module.Types.Descr" "-map_check_domain_keys?/3-fun-0-"
        #[.map S] (nl.map fun e => .tuple #[e.1, e.2]) hm (fun x => ∀ e ∈ nl, x = .tuple #[e.1, e.2] → ∀ v, den e.2 v)
        (fun m x => Elixir.Module.Types.Descr.«-map_check_domain_keys?/3-fun-0-/2» (D m) (.map S) x)
        (fun m x => by simp)
        (fun x mx => by
          obtain ⟨e, me, rfl⟩ := List.mem_map.mp mx
          obtain ⟨b, run, sem⟩ := sub_sound ops esem hm' hS ops.term (nv.1 e me).2
          refine ⟨b, fun m hm => by simp [Elixir.Module.Types.Descr.«-map_check_domain_keys?/3-fun-0-/2», run m hm], ?_⟩
          intro hb e' me' ee v
          simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at ee
          rw [← ee.2]; exact sem hb v (esem.term v))
      refine ⟨(nl.length == 12) && b, ?_, ?_⟩
      · have ne := fieldsTerm_ne_atom nl
        have len : Erlang.erlang.«length/1» (fieldsTerm nl) = .ok (.integer nl.length) := by
          simpa [fieldsTerm] using length_list (nl.map fun e => .tuple #[e.1, e.2])
        have all : Erlang.lists.«all/2» (D m) _ (fieldsTerm nl) = _ := run
        generalize fieldsTerm nl = T at ne len all
        rw [Elixir.Module.Types.Descr.«map_check_domain_keys?/3».eq_def]
        split
        all_goals first | (exfalso; simp_all; done) | skip
        simp only [len, pure_bind, Lynx.Except.ok_bind]
        by_cases twelve : nl.length = 12
        · simp [twelve, Erlang.erlang.«==/2», Lynx.Except.andAlso, all, Term.true]
        · have : (nl.length : Int) ≠ 12 := by omega
          simp [twelve, this, Erlang.erlang.«==/2», Lynx.Except.andAlso, Term.false, boolAtom]
      · simp only [Bool.and_eq_true, beq_iff_eq, doms_length nv, TagIncl, tagSem_dom_iff hnone]
        rintro ⟨present, hb⟩ s ms o _
        have all := sem hb
        rcases o with _ | v
        · exact Or.inl rfl
        · obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (present s ms)
          obtain ⟨e, me, rfl⟩ := lookup_mem hT
          exact Or.inr ⟨v, _, rfl, hT, all _ (List.mem_map.mpr ⟨e, me, rfl⟩) e me rfl v⟩
  · exact absurd rfl tc
  · rcases gn with rfl | rfl | ⟨nl, rfl, nv⟩
    · exact absurd rfl no
    · obtain ⟨b, run, sem⟩ := all_sound (K' := K) "Elixir.Module.Types.Descr" "-map_check_domain_keys?/3-fun-1-"
        #[.map S] (dl.map fun e => .tuple #[e.1, e.2]) hm (fun x => ∀ e ∈ dl, x = .tuple #[e.1, e.2] → ∀ v, ¬den e.2 v)
        (fun m x => Elixir.Module.Types.Descr.«-map_check_domain_keys?/3-fun-1-/2» (D m) (.map S) x)
        (fun m x => by simp)
        (fun x mx => by
          obtain ⟨e, me, rfl⟩ := List.mem_map.mp mx
          obtain ⟨b, run⟩ := ops.empty (dv.1 e me).2 S
          refine ⟨b, fun m hm => by simp [Elixir.Module.Types.Descr.«-map_check_domain_keys?/3-fun-1-/2», run m hm], ?_⟩
          intro hb e' me' ee
          subst hb
          simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at ee
          rw [← ee.2]; exact esem.sound (dv.1 e me).2 hS hm' (run m hm'))
      refine ⟨b, ?_, ?_⟩
      · have ne := fieldsTerm_ne_atom dl
        have all : Erlang.lists.«all/2» (D m) _ (fieldsTerm dl) = _ := run
        generalize fieldsTerm dl = T at ne all
        rw [Elixir.Module.Types.Descr.«map_check_domain_keys?/3».eq_def]
        split <;> simp_all
      · intro hb
        have all := sem hb
        simp only [TagIncl, tagSem_dom_iff hnone, tagSem_closed]
        rintro s ms o (h | ⟨v, T, rfl, hT, hv⟩)
        · exact h
        · obtain ⟨e, me, rfl⟩ := lookup_mem hT
          exact absurd hv (all _ (List.mem_map.mpr ⟨e, me, rfl⟩) e me rfl v)
    · obtain ⟨b, run, sem⟩ := all_sound (K' := K) "Elixir.Module.Types.Descr" "-map_check_domain_keys?/3-fun-2-"
        #[.map S, fieldsTerm nl] (dl.map fun e => .tuple #[e.1, e.2]) hm
        (fun x => ∀ e ∈ dl, x = .tuple #[e.1, e.2] → ∀ v, den e.2 v →
          ∃ T, mapLookup nl e.1 = some T ∧ den T v)
        (fun m x => Elixir.Module.Types.Descr.«-map_check_domain_keys?/3-fun-2-/3» (D m) (.map S) (fieldsTerm nl) x)
        (fun m x => by simp)
        (fun x mx => by
          obtain ⟨e, me, rfl⟩ := List.mem_map.mp mx
          obtain ⟨s, es, -, -⟩ := lookup_of_dom dv me
          have find := find_dom s nv
          have he : ∀ e' ∈ dl, Term.tuple #[e.1, e.2] = .tuple #[e'.1, e'.2] → e' = e := fun e' _ ee => by
            simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at ee
            exact Prod.ext ee.1.symm ee.2.symm
          cases look : mapLookup nl (.atom s) with
          | none =>
            obtain ⟨b, run, sem⟩ := sub_sound ops esem hm' hS (dv.1 e me).2 ops.none
            refine ⟨b, fun m hm => by
              simp [Elixir.Module.Types.Descr.«-map_check_domain_keys?/3-fun-2-/3», es, find, look, run m hm], ?_⟩
            intro hb e' me' ee v hv
            obtain rfl := he e' me' ee
            exact absurd (sem hb v hv) (hnone v)
          | some T =>
            obtain ⟨f, mf, rfl⟩ := lookup_mem look
            obtain ⟨b, run, sem⟩ := sub_sound ops esem hm' hS (dv.1 e me).2 (nv.1 f mf).2
            refine ⟨b, fun m hm => by
              simp [Elixir.Module.Types.Descr.«-map_check_domain_keys?/3-fun-2-/3», es, find, look, run m hm], ?_⟩
            intro hb e' me' ee v hv
            obtain rfl := he e' me' ee
            exact ⟨f.2, by rw [es, look], sem hb v hv⟩)
      refine ⟨b, ?_, ?_⟩
      · have ne₁ := fieldsTerm_ne_atom dl
        have ne₂ := fieldsTerm_ne_atom nl
        have all : Erlang.lists.«all/2» (D m) _ (fieldsTerm dl) = _ := run
        generalize fieldsTerm nl = T₂ at ne₂ all
        generalize fieldsTerm dl = T₁ at ne₁ all
        rw [Elixir.Module.Types.Descr.«map_check_domain_keys?/3».eq_def]
        split <;> simp_all
      · intro hb
        have all := sem hb
        simp only [TagIncl, tagSem_dom_iff hnone]
        rintro s ms o (h | ⟨v, T, rfl, hT, hv⟩)
        · exact Or.inl h
        · obtain ⟨e, me, ek, rfl⟩ := lookup_mem_key hT
          have es : e.1 = .atom s := (atom_compareExact_eq s e.1).mp ek
          obtain ⟨T', hT', hv'⟩ := all _ (List.mem_map.mpr ⟨e, me, rfl⟩) e me rfl v hv
          rw [es] at hT'
          exact Or.inr ⟨v, T', rfl, hT', hv'⟩

/-- What a literal allows at each key of a map. -/
def KeyAllow (den : Term → V → Prop) (tag : Term) (l : List (Term × Term)) : MKey → Option V → Prop
  | .atom s, o => FSem den tag l s o
  | .dom k _, o => TagSem den tag (domKind k) o

theorem msem_keys {tag : Term} {l : List (Term × Term)} {w : MW V} :
    MSem den tag l w ↔ ∀ q, KeyAllow den tag l q (w q) :=
  ⟨fun h q => match q with
    | .atom s => h s
    | .dom k i => h.doms k i,
   fun h => ⟨fun s => h (.atom s), fun k i => h (.dom k i)⟩⟩

/-- Maps outside a negated literal are outside it at some key, whatever they hold at the others. -/
theorem nsem_local {N : Term} {w : MW V} (h : ¬NSem den N w) : ∃ q, ∀ w', w' q = w q → ¬NSem den N w' := by
  by_cases lit : ∃ (k : Int) (tag : Term) (l : List (Term × Term)), N = .tuple #[.integer k, tag, fieldsTerm l]
  · obtain ⟨k, tag, l, rfl⟩ := lit
    rw [nsem_lit, msem_keys] at h
    obtain ⟨q, hq⟩ := Classical.not_forall.mp h
    exact ⟨q, fun w' e hn => hq (e ▸ msem_keys.mp (nsem_lit.mp hn) q)⟩
  · exact ⟨.atom "", fun w' _ ⟨k, tag, l, e, _⟩ => lit ⟨k, tag, l, e⟩⟩

/-- Negated literals that a fresh key escapes can be skipped: the other negations still cover the line. -/
theorem skip_fresh {tag : Term} {l : List (Term × Term)} {N : Term} {rest : List Term}
    (escape : ∀ w (fin : List MKey), MSem den tag l w →
      ∃ w', MSem den tag l w' ∧ ¬NSem den N w' ∧ ∀ q ∈ fin, w' q = w q)
    (cover : ∀ w, MSem den tag l w → CovM den (N :: rest) w) :
    ∀ w, MSem den tag l w → CovM den rest w := by
  intro w hw
  refine Classical.byContradiction fun none => ?_
  have each : ∀ N' ∈ rest, ∃ q, ∀ w', w' q = w q → ¬NSem den N' w' :=
    fun N' mN' => nsem_local fun h => none ⟨N', mN', h⟩
  let qs : List MKey := rest.attach.map fun p => Classical.choose (each p.1 p.2)
  obtain ⟨w', hw', nN, same⟩ := escape w qs hw
  obtain ⟨N', mN', hN'⟩ := cover w' hw'
  rcases List.mem_cons.mp mN' with rfl | mN'
  · exact nN hN'
  · exact Classical.choose_spec (each N' mN') w'
      (same _ (List.mem_map.mpr ⟨⟨N', mN'⟩, List.mem_attach _ _, rfl⟩)) hN'

theorem fresh_nat (ns : List Nat) : ∃ i : Nat, i ∉ ns := by
  have le : ∀ (ns : List Nat), ∀ n ∈ ns, n ≤ ns.sum := by
    intro ns
    induction ns with
    | nil => simp
    | cons x xs ih =>
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · simp
      · have := ih n hn; simp; omega
  exact ⟨ns.sum + 1, fun h => by have := le ns _ h; omega⟩

theorem domKind_of_mem {s : String} (hs : s ∈ domainKinds) (na : s ≠ "atom") : ∃ k, domKind k = s := by
  simp only [domainKinds, List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl na
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨8, rfl⟩
  · exact ⟨9, rfl⟩
  · exact ⟨10, rfl⟩

/-- A literal whose domains do not fit within a negated literal escapes it at a fresh key. -/
theorem escape_incl {tag ntag : Term} {l nl : List (Term × Term)} {k : Int} (h : ¬TagIncl den tag ntag) :
    ∀ w (fin : List MKey), MSem den tag l w →
      ∃ w', MSem den tag l w' ∧ ¬NSem den (.tuple #[.integer k, ntag, fieldsTerm nl]) w' ∧ ∀ q ∈ fin, w' q = w q := by
  intro w fin hw
  obtain ⟨s, ms, o, ht, hn⟩ : ∃ s, s ∈ domainKinds ∧ ∃ o, TagSem den tag s o ∧ ¬TagSem den ntag s o :=
    Classical.byContradiction fun c => h fun s ms o ht => Classical.byContradiction fun hn => c ⟨s, ms, o, ht, hn⟩
  have hw' := msem_keys.mp hw
  -- a fresh key of kind `s` that the literal allows `o` at and the negated literal does not
  obtain ⟨q, fresh, at₁, at₂⟩ : ∃ q : MKey, q ∉ fin ∧ KeyAllow den tag l q o ∧ ¬KeyAllow den ntag nl q o := by
    by_cases na : s = "atom"
    · subst na
      obtain ⟨a, ha⟩ := fresh_name (keyNames l ++ keyNames nl ++
        fin.filterMap fun q => match q with | .atom a => some a | _ => Option.none)
      simp only [List.mem_append, not_or, List.mem_filterMap] at ha
      obtain ⟨⟨hl, hnl⟩, hf⟩ := ha
      refine ⟨.atom a, fun m => hf ⟨_, m, rfl⟩, ?_, ?_⟩
      · simp only [KeyAllow, FSem, lookup_fresh hl]; exact ht
      · simp only [KeyAllow, FSem, lookup_fresh hnl]; exact hn
    · obtain ⟨kk, rfl⟩ := domKind_of_mem ms na
      obtain ⟨i, hi⟩ := fresh_nat (fin.filterMap fun q => match q with | .dom _ j => some j | _ => Option.none)
      simp only [List.mem_filterMap] at hi
      exact ⟨.dom kk i, fun m => hi ⟨_, m, rfl⟩, ht, hn⟩
  refine ⟨fun q' => if q' = q then o else w q', msem_keys.mpr fun q' => ?_, fun hN => ?_, fun q' mq => ?_⟩
  · by_cases e : q' = q
    · subst e; simpa using at₁
    · simpa [e] using hw' q'
  · have := msem_keys.mp (nsem_lit.mp hN) q
    simp at this
    exact at₂ this
  · have : q' ≠ q := fun e => fresh (e ▸ mq)
    simp [this]

theorem MeetVal.andAlso {r : Except Exception Term} {disj : Prop} (h : MeetVal r disj) :
    MeetVal (Lynx.Except.andAlso (.ok (.atom "true")) r Bool.true) disj := by
  rcases h with h | ⟨d, h⟩
  · left; simp [h, Lynx.Except.andAlso]
  · right; exact ⟨d, by simp [h, Lynx.Except.andAlso]⟩

/-- One key of the field walk: the line where that key holds what the negated literal does not, or nothing. -/
theorem recur_val (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSem E K V den Safe) {m : Nat} (hm : K + 1 ≤ m)
    {S : List (Term × Term)} (hS : Safe S) {tag ntag : Term} (negs : List Term) (a : String) {f₁ f₂ : Term}
    (h₁ : FieldValue E f₁) (h₂ : FieldValue E f₂) {fields nfields : List (Term × Term)} (sf : FieldsV E fields)
    (inh : Inhabited den fields) (at₁ : ∀ o, FSem den tag fields a o ↔ FieldSem den f₁ o)
    (at₂ : ∀ o, FSem den ntag nfields a o ↔ FieldSem den f₂ o)
    (line : ∀ l, FieldsV E l → Inhabited den l → (∀ w, MSem den tag l w → CovM den negs w) →
      Elixir.Module.Types.Descr.«map_line_negs_empty?/4» (D m) tag (fieldsTerm l) (Term.list negs) (.map S) =
        .ok (.atom "true"))
    (H : ∀ w, MSem den tag fields w → ¬MSem den ntag nfields w → CovM den negs w) :
    Elixir.Module.Types.Descr.«map_line_fields_empty_recur?/7» (D m) (.atom a) f₁ f₂ tag (fieldsTerm fields)
      (Term.list negs) (.map S) = .ok (.atom "true") := by
  obtain ⟨t₁, o₁, rfl, ht₁⟩ := h₁
  obtain ⟨t₂, o₂, rfl, ht₂⟩ := h₂
  have hm' : K ≤ m := by omega
  obtain ⟨diff, ldiff, hdiff⟩ := dops.diff ht₁ ht₂
  obtain ⟨bd, ed⟩ := field_empty_total ops S ldiff (o₁ && !o₂)
  have semDiff := fieldSem_diff (t := diff) (esem.diff ht₁ ht₂ hm' (hdiff m hm')) (o₁ := o₁) (o₂ := o₂)
  have emptyDiff := field_empty_sem ops dops esem ldiff hS hm' (ed m hm')
  have flag : Lynx.Except.andAlso (pure (boolAtom o₁)) (Erlang.erlang.«not/1» (boolAtom o₂)) Bool.true =
      .ok (boolAtom (o₁ && !o₂)) := by
    cases o₁ <;> cases o₂ <;> simp [boolAtom, Lynx.Except.andAlso, Erlang.erlang.«not/1»]
  have e := ed m hm'
  cases bd
  · obtain ⟨l', store, sl', mem, look⟩ := store_val a (f := .tuple #[diff, boolAtom (o₁ && !o₂)]) ⟨diff, _, rfl, ldiff⟩ sf
    have inh' : Inhabited den l' := fun x mx => by
      rcases mem x mx with rfl | mx
      · exact Classical.byContradiction fun c => absurd (emptyDiff.mpr fun y hy => c ⟨y, hy⟩) (by simp)
      · exact inh x mx
    have r := line l' sl' inh' fun w hw => by
      have ha : FieldSem den (.tuple #[diff, boolAtom (o₁ && !o₂)]) (w (.atom a)) := by
        have := hw a; unfold FSem at this; rw [look a, ite_eq_left rfl] at this; exact this
      obtain ⟨f1, nf2⟩ := (semDiff _).mp ha
      refine H w ⟨fun s => ?_, hw.doms⟩ fun hN => nf2 ((at₂ _).mp (hN a))
      by_cases es : a = s
      · subst es; exact (at₁ _).mpr f1
      · have := hw s; unfold FSem at this ⊢; rw [look s, ite_eq_right es] at this; exact this
    generalize (o₁ && !o₂) = od at e store flag r
    rw [Elixir.Module.Types.Descr.«map_line_fields_empty_recur?/7».eq_def]
    simp only [hdiff m hm', flag]
    cases od <;> simp [boolAtom] at e store ⊢ <;> simp [e, store, r]
  · generalize (o₁ && !o₂) = od at e flag
    rw [Elixir.Module.Types.Descr.«map_line_fields_empty_recur?/7».eq_def]
    simp only [hdiff m hm', flag]
    cases od <;> simp [boolAtom] at e ⊢ <;> simp [e]

/-- The positive fields left in the field walk meet the default field of the negated literal. -/
theorem pos_val (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSem E K V den Safe) {m : Nat} (hm : K + 1 ≤ m)
    {S : List (Term × Term)} (hS : Safe S) {tag ntag : Term} (gn : TagV E ntag) (negs : List Term)
    {fields nfields : List (Term × Term)} (sf : FieldsV E fields) (inh : Inhabited den fields)
    (line : ∀ l, FieldsV E l → Inhabited den l → (∀ w, MSem den tag l w → CovM den negs w) →
      Elixir.Module.Types.Descr.«map_line_negs_empty?/4» (D m) tag (fieldsTerm l) (Term.list negs) (.map S) =
        .ok (.atom "true"))
    (H : ∀ w, MSem den tag fields w → ¬MSem den ntag nfields w → CovM den negs w) :
    ∀ t : List (Term × Term), (∀ e ∈ t, e ∈ fields ∧ ∀ s : String, e.1 = .atom s → mapLookup nfields (.atom s) = Option.none) →
      Elixir.Module.Types.Descr.«map_line_fields_pos_empty?/6» (D m) (fieldsTerm t) (tagField ntag) tag
        (fieldsTerm fields) (Term.list negs) (.map S) = .ok (.atom "true")
  | [], _ => by rw [Elixir.Module.Types.Descr.«map_line_fields_pos_empty?/6».eq_def]; simp [fieldsTerm, Term.list]
  | (k, f) :: t, ht => by
    obtain ⟨mf, nn⟩ := ht _ List.mem_cons_self
    obtain ⟨a, rfl⟩ := (sf.1 _ mf).1
    have r := recur_val ops dops esem hm hS negs a (sf.1 _ mf).2 (tagFieldV_value ops gn) sf inh
      (fun o => by
        have hl : mapLookup fields (.atom a) = some f := lookup_of_mem sf mf rfl
        simp only [FSem, hl])
      (fun o => by unfold FSem; rw [nn a rfl]; exact (fieldSem_tagV ops dops esem.sound gn o).symm) line H
    have rest := pos_val ops dops esem hm hS gn negs sf inh line H t fun e me => ht e (List.mem_cons_of_mem _ me)
    rw [Elixir.Module.Types.Descr.«map_line_fields_pos_empty?/6».eq_def, fieldsTerm_cons]
    simp [r, rest, Lynx.Except.andAlso]

/-- The negated fields left in the field walk meet the default field of the line. -/
theorem neg_val (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSem E K V den Safe) {m : Nat} (hm : K + 1 ≤ m)
    {S : List (Term × Term)} (hS : Safe S) {tag ntag : Term} (gt : TagV E tag) (negs : List Term)
    {fields nfields : List (Term × Term)} (sf : FieldsV E fields) (snf : FieldsV E nfields) (inh : Inhabited den fields)
    (line : ∀ l, FieldsV E l → Inhabited den l → (∀ w, MSem den tag l w → CovM den negs w) →
      Elixir.Module.Types.Descr.«map_line_negs_empty?/4» (D m) tag (fieldsTerm l) (Term.list negs) (.map S) =
        .ok (.atom "true"))
    (H : ∀ w, MSem den tag fields w → ¬MSem den ntag nfields w → CovM den negs w) :
    ∀ t : List (Term × Term), (∀ e ∈ t, e ∈ nfields ∧ ∀ s : String, e.1 = .atom s → mapLookup fields (.atom s) = Option.none) →
      Elixir.Module.Types.Descr.«map_line_fields_neg_empty?/6» (D m) (fieldsTerm t) (tagField tag) tag
        (fieldsTerm fields) (Term.list negs) (.map S) = .ok (.atom "true")
  | [], _ => by rw [Elixir.Module.Types.Descr.«map_line_fields_neg_empty?/6».eq_def]; simp [fieldsTerm, Term.list]
  | (k, f) :: t, ht => by
    obtain ⟨mf, nn⟩ := ht _ List.mem_cons_self
    obtain ⟨b, rfl⟩ := (snf.1 _ mf).1
    have r := recur_val ops dops esem hm hS negs b (tagFieldV_value ops gt) (snf.1 _ mf).2 sf inh
      (fun o => by unfold FSem; rw [nn b rfl]; exact (fieldSem_tagV ops dops esem.sound gt o).symm)
      (fun o => by
        have hl : mapLookup nfields (.atom b) = some f := lookup_of_mem snf mf rfl
        simp only [FSem, hl]) line H
    have rest := neg_val ops dops esem hm hS gt negs sf snf inh line H t fun e me => ht e (List.mem_cons_of_mem _ me)
    rw [Elixir.Module.Types.Descr.«map_line_fields_neg_empty?/6».eq_def, fieldsTerm_cons]
    simp [r, rest, Lynx.Except.andAlso]

/-- `map_line_fields_empty?/7` is complete: it answers `true`, or throws `:closed` when the line and the negated
literal are disjoint, whenever the other negations cover the maps of the line outside the negated literal. -/
theorem fields_val (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSem E K V den Safe) {m : Nat} (hm : K + 1 ≤ m)
    {S : List (Term × Term)} (hS : Safe S) {tag ntag : Term} (gt : TagV E tag) (gn : TagV E ntag) (negs : List Term)
    (line : ∀ l, FieldsV E l → Inhabited den l → (∀ w, MSem den tag l w → CovM den negs w) →
      Elixir.Module.Types.Descr.«map_line_negs_empty?/4» (D m) tag (fieldsTerm l) (Term.list negs) (.map S) =
        .ok (.atom "true"))
    {fields nfields : List (Term × Term)} (sf : FieldsV E fields) (snf : FieldsV E nfields)
    (inh : Inhabited den fields) (H : ∀ w, MSem den tag fields w → ¬MSem den ntag nfields w → CovM den negs w) :
    ∀ N (l₁ l₂ : List (Term × Term)), l₁.length + l₂.length ≤ N → ∀ (P pre : List (Term × Term)),
      fields = P ++ l₁ → nfields = pre ++ l₂ → (∀ a ∈ P ++ pre, ∀ b ∈ l₁ ++ l₂, Term.compare (Term.fuel a.1 b.1) a.1 b.1 = .lt) →
      MeetVal (Elixir.Module.Types.Descr.«map_line_fields_empty?/7» (D m) (fieldsTerm l₁) (fieldsTerm l₂) tag ntag
        (fieldsTerm fields) (Term.list negs) (.map S)) (∀ w, MSem den tag fields w → ¬MSem den ntag nfields w) := by
  have tails : ∀ (l₁ l₂ P pre : List (Term × Term)), fields = P ++ l₁ → nfields = pre ++ l₂ →
      (∀ a ∈ P ++ pre, ∀ b ∈ l₁ ++ l₂, Term.compare (Term.fuel a.1 b.1) a.1 b.1 = .lt) → (l₁ = [] ∨ l₂ = []) →
      MeetVal (Elixir.Module.Types.Descr.«map_line_fields_empty?/7» (D m) (fieldsTerm l₁) (fieldsTerm l₂) tag ntag
        (fieldsTerm fields) (Term.list negs) (.map S)) (∀ w, MSem den tag fields w → ¬MSem den ntag nfields w) := by
    intro l₁ l₂ P pre hP hpre below empty
    have pos := pos_val ops dops esem hm hS gn negs sf inh line H l₁ fun e me => by
      refine ⟨by rw [hP]; simp [me], fun s es => ?_⟩
      rcases empty with rfl | rfl
      · simp at me
      · rw [hpre, List.append_nil]
        exact lookup_below fun x mx => es ▸ below x (by simp [mx]) e (by simp [me])
    have neg := neg_val ops dops esem hm hS gt negs sf snf inh line H l₂ fun e me => by
      refine ⟨by rw [hpre]; simp [me], fun s es => ?_⟩
      rcases empty with rfl | rfl
      · rw [hP, List.append_nil]
        exact lookup_below fun x mx => es ▸ below x (by simp [mx]) e (by simp [me])
      · simp at me
    left
    rw [Elixir.Module.Types.Descr.«map_line_fields_empty?/7».eq_def]
    rcases empty with rfl | rfl
    · cases l₂ with
      | nil =>
        simp only [show fieldsTerm ([] : List (Term × Term)) = .nil from rfl] at pos neg ⊢
        simp [key_tag_field gt, key_tag_field gn, pos, neg, Lynx.Except.andAlso]
      | cons y ys =>
        simp only [show fieldsTerm ([] : List (Term × Term)) = .nil from rfl] at pos ⊢
        rw [fieldsTerm_cons] at neg ⊢
        simp [key_tag_field gt, key_tag_field gn, pos, neg, Lynx.Except.andAlso]
    · cases l₁ with
      | nil =>
        simp only [show fieldsTerm ([] : List (Term × Term)) = .nil from rfl] at pos neg ⊢
        simp [key_tag_field gt, key_tag_field gn, pos, neg, Lynx.Except.andAlso]
      | cons x xs =>
        simp only [show fieldsTerm ([] : List (Term × Term)) = .nil from rfl] at neg ⊢
        rw [fieldsTerm_cons] at pos ⊢
        simp [key_tag_field gt, key_tag_field gn, pos, neg, Lynx.Except.andAlso]
  intro N
  induction N with
  | zero =>
    intro l₁ l₂ size P pre hP hpre below
    exact tails l₁ l₂ P pre hP hpre below (Or.inl (List.eq_nil_of_length_eq_zero (by omega)))
  | succ N ih =>
    intro l₁ l₂ size P pre hP hpre below
    match l₁, l₂, hP, hpre, below, size with
    | [], l₂, hP, hpre, below, _ => exact tails [] l₂ P pre hP hpre below (Or.inl rfl)
    | x :: xs, [], hP, hpre, below, _ => exact tails (x :: xs) [] P pre hP hpre below (Or.inr rfl)
    | (k₁, f₁) :: xs, (k₂, f₂) :: ys, hP, hpre, below, size =>
      have s₁ : FieldsV E ((k₁, f₁) :: xs) := by rw [hP] at sf; exact fieldsV_suffix sf
      have s₂ : FieldsV E ((k₂, f₂) :: ys) := by rw [hpre] at snf; exact fieldsV_suffix snf
      obtain ⟨a, rfl⟩ := (s₁.1 _ List.mem_cons_self).1
      obtain ⟨b, rfl⟩ := (s₂.1 _ List.mem_cons_self).1
      have fv₁ := (s₁.1 _ List.mem_cons_self).2
      have fv₂ := (s₂.1 _ List.mem_cons_self).2
      have head₁ := fieldsV_head s₁
      have head₂ := fieldsV_head s₂
      simp only [List.length_cons] at size
      have look₁ : mapLookup fields (.atom a) = some f₁ :=
        lookup_of_mem sf (e := (.atom a, f₁)) (by rw [hP]; simp) rfl
      have look₂ : mapLookup nfields (.atom b) = some f₂ :=
        lookup_of_mem snf (e := (.atom b, f₂)) (by rw [hpre]; simp) rfl
      have at₁ : ∀ o, FSem den tag fields a o ↔ FieldSem den f₁ o := fun o => by simp only [FSem, look₁]
      have at₂ : ∀ o, FSem den ntag nfields b o ↔ FieldSem den f₂ o := fun o => by simp only [FSem, look₂]
      rcases cmp : Term.compare (Term.fuel (.atom a) (.atom b)) (.atom a) (.atom b)
      · -- the key only in the line
        have nnone : mapLookup nfields (.atom a) = Option.none := by
          rw [hpre, lookup_append, lookup_below fun x mx => below x (by simp [mx]) (.atom a, f₁) (by simp)]
          refine lookup_above fun y my => ?_
          rcases List.mem_cons.mp my with rfl | my
          · exact cmp
          · exact cmp_lt_trans cmp (head₂ y my)
        have next := ih xs ((Term.atom b, f₂) :: ys) (by simp; omega) (P ++ [(Term.atom a, f₁)]) pre (by rw [hP]; simp)
          hpre fun x mx y my => by
            have hy : y ∈ ((Term.atom a, f₁) :: xs) ++ (Term.atom b, f₂) :: ys := by
              rcases List.mem_append.mp my with my | my <;> simp [my]
            simp only [List.mem_append, List.mem_singleton] at mx
            rcases mx with (mx | rfl) | mx
            · exact below x (by simp [mx]) y hy
            · rcases List.mem_append.mp my with my | my
              · exact head₁ y my
              · rcases List.mem_cons.mp my with rfl | my
                · exact cmp
                · exact cmp_lt_trans cmp (head₂ y my)
            · exact below x (by simp [mx]) y hy
        by_cases no : ntag = .atom "open"
        · subst no
          have e : Elixir.Module.Types.Descr.«map_line_fields_empty?/7» (D m) (fieldsTerm ((.atom a, f₁) :: xs))
              (fieldsTerm ((.atom b, f₂) :: ys)) tag (.atom "open") (fieldsTerm fields) (Term.list negs) (.map S) =
              Elixir.Module.Types.Descr.«map_line_fields_empty?/7» (D m) (fieldsTerm xs)
              (fieldsTerm ((.atom b, f₂) :: ys)) tag (.atom "open") (fieldsTerm fields) (Term.list negs) (.map S) := by
            obtain ⟨t₁, o₁, rfl, -⟩ := fv₁
            conv => lhs; rw [Elixir.Module.Types.Descr.«map_line_fields_empty?/7».eq_def]
            simp [fieldsTerm_cons, Erlang.erlang.«==/2», Erlang.erlang.«</2», cmp]
          rw [e]; exact next
        by_cases nc : ntag = .atom "closed"
        · subst nc
          obtain ⟨t₁, o₁, rfl, ht₁⟩ := fv₁
          cases o₁
          · right
            refine ⟨fun w hw hn => ?_, ?_⟩
            · have h₁ := (at₁ _).mp (hw a)
              have h₂ := hn a
              unfold FSem TagSem at h₂
              rw [nnone] at h₂
              rw [fieldSem_mk] at h₁
              rcases h₁ with ⟨-, h⟩ | ⟨x, hx, -⟩
              · cases h
              · simp [hx] at h₂
            · rw [Elixir.Module.Types.Descr.«map_line_fields_empty?/7».eq_def]
              simp [fieldsTerm_cons, Erlang.erlang.«==/2», Erlang.erlang.«</2», cmp, boolAtom,
                Lynx.Except.andAlso, Erlang.erlang.«not/1»]
          · have r := recur_val ops dops esem hm hS negs a ⟨t₁, _, rfl, ht₁⟩ (tagFieldV_value ops gn) sf inh at₁
              (fun o => by simp only [FSem, nnone]; exact (fieldSem_tagV ops dops esem.sound gn o).symm) line H
            have e : Elixir.Module.Types.Descr.«map_line_fields_empty?/7» (D m)
                (fieldsTerm ((.atom a, .tuple #[t₁, boolAtom Bool.true]) :: xs))
                (fieldsTerm ((.atom b, f₂) :: ys)) tag (.atom "closed") (fieldsTerm fields) (Term.list negs) (.map S) =
                Lynx.Except.andAlso (.ok (.atom "true")) (Elixir.Module.Types.Descr.«map_line_fields_empty?/7» (D m)
                  (fieldsTerm xs) (fieldsTerm ((.atom b, f₂) :: ys)) tag (.atom "closed") (fieldsTerm fields)
                  (Term.list negs) (.map S)) Bool.true := by
              conv => lhs; rw [Elixir.Module.Types.Descr.«map_line_fields_empty?/7».eq_def]
              simp only [boolAtom_true] at r
              simp [fieldsTerm_cons, Erlang.erlang.«==/2», Erlang.erlang.«</2», cmp, boolAtom,
                Lynx.Except.andAlso, Erlang.erlang.«not/1», key_tag_field gn, r]
            rw [e]; exact MeetVal.andAlso next
        · have r := recur_val ops dops esem hm hS negs a fv₁ (tagFieldV_value ops gn) sf inh at₁
            (fun o => by simp only [FSem, nnone]; exact (fieldSem_tagV ops dops esem.sound gn o).symm) line H
          obtain ⟨t₁, o₁, rfl, -⟩ := fv₁
          have e : Elixir.Module.Types.Descr.«map_line_fields_empty?/7» (D m)
              (fieldsTerm ((.atom a, .tuple #[t₁, boolAtom o₁]) :: xs))
              (fieldsTerm ((.atom b, f₂) :: ys)) tag ntag (fieldsTerm fields) (Term.list negs) (.map S) =
              Lynx.Except.andAlso (.ok (.atom "true")) (Elixir.Module.Types.Descr.«map_line_fields_empty?/7» (D m)
                (fieldsTerm xs) (fieldsTerm ((.atom b, f₂) :: ys)) tag ntag (fieldsTerm fields)
                (Term.list negs) (.map S)) Bool.true := by
            conv => lhs; rw [Elixir.Module.Types.Descr.«map_line_fields_empty?/7».eq_def]
            simp only [tag_eq_false no, tag_eq_false nc]
            cases o₁ <;> simp only [boolAtom_true, boolAtom_false] at r ⊢ <;>
              simp [fieldsTerm_cons, Erlang.erlang.«</2», cmp, Lynx.Except.andAlso,
                key_tag_field gn, r]
          rw [e]; exact MeetVal.andAlso next
      · -- the key in both
        have ab : a = b := Std.compare_eq_iff_eq.mp (by rw [← atoms_cmp]; exact cmp)
        subst ab
        have r := recur_val ops dops esem hm hS negs a fv₁ fv₂ sf inh at₁ at₂ line H
        have next := ih xs ys (by omega) (P ++ [(Term.atom a, f₁)]) (pre ++ [(Term.atom a, f₂)]) (by rw [hP]; simp)
          (by rw [hpre]; simp) fun x mx y my => by
            have hy : y ∈ ((Term.atom a, f₁) :: xs) ++ (Term.atom a, f₂) :: ys := by
              rcases List.mem_append.mp my with my | my <;> simp [my]
            have hy₁ : Term.compare (Term.fuel (.atom a) y.1) (.atom a) y.1 = .lt := by
              rcases List.mem_append.mp my with my | my
              · exact head₁ y my
              · exact head₂ y my
            simp only [List.mem_append, List.mem_singleton] at mx
            rcases mx with (mx | rfl) | (mx | rfl)
            · exact below x (by simp [mx]) y hy
            · exact hy₁
            · exact below x (by simp [mx]) y hy
            · exact hy₁
        have e : Elixir.Module.Types.Descr.«map_line_fields_empty?/7» (D m) (fieldsTerm ((.atom a, f₁) :: xs))
            (fieldsTerm ((.atom a, f₂) :: ys)) tag ntag (fieldsTerm fields) (Term.list negs) (.map S) =
            Lynx.Except.andAlso (.ok (.atom "true")) (Elixir.Module.Types.Descr.«map_line_fields_empty?/7» (D m)
              (fieldsTerm xs) (fieldsTerm ys) tag ntag (fieldsTerm fields) (Term.list negs) (.map S)) Bool.true := by
          conv => lhs; rw [Elixir.Module.Types.Descr.«map_line_fields_empty?/7».eq_def]
          have notLt : ¬(Term.compare (Term.fuel (.atom a) (.atom a)) (.atom a) (.atom a)).isLT = Bool.true := by simp
          have notGt : ¬(Term.compare (Term.fuel (.atom a) (.atom a)) (.atom a) (.atom a)).isGT = Bool.true := by simp
          simp [fieldsTerm_cons, Erlang.erlang.«</2», Erlang.erlang.«>/2», r,
            Lynx.Except.andAlso]
        rw [e]; exact MeetVal.andAlso next
      · -- the key only in the negated literal
        have lt : Term.compare (Term.fuel (.atom b) (.atom a)) (.atom b) (.atom a) = .lt := Lynx.Term.compare_gt_iff_lt.mp cmp
        have fnone : mapLookup fields (.atom b) = Option.none := by
          rw [hP, lookup_append, lookup_below fun x mx => below x (by simp [mx]) (.atom b, f₂) (by simp)]
          refine lookup_above fun y my => ?_
          rcases List.mem_cons.mp my with rfl | my
          · exact lt
          · exact cmp_lt_trans lt (head₁ y my)
        have next := ih ((Term.atom a, f₁) :: xs) ys (by simp; omega) P (pre ++ [(Term.atom b, f₂)]) hP (by rw [hpre]; simp)
          fun x mx y my => by
            have hy : y ∈ ((Term.atom a, f₁) :: xs) ++ (Term.atom b, f₂) :: ys := by
              rcases List.mem_append.mp my with my | my
              · exact List.mem_append_left _ my
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ my)
            simp only [List.mem_append, List.mem_singleton] at mx
            rcases mx with mx | (mx | rfl)
            · exact below x (by simp [mx]) y hy
            · exact below x (by simp [mx]) y hy
            · rcases List.mem_append.mp my with my | my
              · rcases List.mem_cons.mp my with rfl | my
                · exact lt
                · exact cmp_lt_trans lt (head₁ y my)
              · exact head₂ y my
        by_cases tc : tag = .atom "closed"
        · subst tc
          obtain ⟨t₂, o₂, rfl, ht₂⟩ := fv₂
          cases o₂
          · right
            refine ⟨fun w hw hn => ?_, ?_⟩
            · have h₁ := hw b
              have h₂ := (at₂ _).mp (hn b)
              unfold FSem TagSem at h₁
              rw [fnone] at h₁
              rw [fieldSem_mk] at h₂
              rcases h₂ with ⟨-, h⟩ | ⟨x, hx, -⟩
              · cases h
              · simp [hx] at h₁
            · rw [Elixir.Module.Types.Descr.«map_line_fields_empty?/7».eq_def]
              simp [fieldsTerm_cons, Erlang.erlang.«==/2», Erlang.erlang.«</2»,
                Erlang.erlang.«>/2», cmp, boolAtom, isMember]
          · have e : Elixir.Module.Types.Descr.«map_line_fields_empty?/7» (D m) (fieldsTerm ((.atom a, f₁) :: xs))
                (fieldsTerm ((.atom b, .tuple #[t₂, boolAtom Bool.true]) :: ys)) (.atom "closed") ntag
                (fieldsTerm fields) (Term.list negs) (.map S) =
                Elixir.Module.Types.Descr.«map_line_fields_empty?/7» (D m) (fieldsTerm ((.atom a, f₁) :: xs))
                (fieldsTerm ys) (.atom "closed") ntag (fieldsTerm fields) (Term.list negs) (.map S) := by
              conv => lhs; rw [Elixir.Module.Types.Descr.«map_line_fields_empty?/7».eq_def]
              obtain ⟨t₁, o₁, rfl, -⟩ := fv₁
              simp [fieldsTerm_cons, Erlang.erlang.«==/2», Erlang.erlang.«</2»,
                Erlang.erlang.«>/2», cmp, boolAtom, isMember]
            rw [e]; exact next
        · have r := recur_val ops dops esem hm hS negs b (tagFieldV_value ops gt) fv₂ sf inh
            (fun o => by simp only [FSem, fnone]; exact (fieldSem_tagV ops dops esem.sound gt o).symm) at₂ line H
          have e : Elixir.Module.Types.Descr.«map_line_fields_empty?/7» (D m) (fieldsTerm ((.atom a, f₁) :: xs))
              (fieldsTerm ((.atom b, f₂) :: ys)) tag ntag (fieldsTerm fields) (Term.list negs) (.map S) =
              Lynx.Except.andAlso (.ok (.atom "true")) (Elixir.Module.Types.Descr.«map_line_fields_empty?/7» (D m)
                (fieldsTerm ((.atom a, f₁) :: xs)) (fieldsTerm ys) tag ntag (fieldsTerm fields)
                (Term.list negs) (.map S)) Bool.true := by
            conv => lhs; rw [Elixir.Module.Types.Descr.«map_line_fields_empty?/7».eq_def]
            obtain ⟨t₁, o₁, rfl, -⟩ := fv₁
            obtain ⟨t₂, o₂, rfl, -⟩ := fv₂
            simp only [tag_eq_false tc]
            simp [fieldsTerm_cons, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp,
              key_tag_field gt, r, Lynx.Except.andAlso]
          rw [e]; exact MeetVal.andAlso next

/-- Open literals do not fit within closed ones. -/
theorem open_not_closed (esem : ElemSem E K V den Safe) : ¬TagIncl den (.atom "open") (.atom "closed") := fun h => by
  obtain ⟨v⟩ := esem.inhabited
  have := h "atom" (by simp [domainKinds]) (some v) (Or.inl rfl)
  simp [TagSem] at this

/-- Which walk `map_line_empty?/4` runs: the meet of fields when the line is closed or the negated literal open, and
the field walk otherwise. -/
theorem walk_choice {tag ntag : Term} : ∃ c : Bool, Lynx.Except.orElse (Erlang.erlang.«==/2» tag (.atom "closed"))
    (Erlang.erlang.«==/2» ntag (.atom "open")) = .ok (boolAtom c) ∧ (c = Bool.true ↔ tag = .atom "closed" ∨ ntag = .atom "open") := by
  by_cases tc : tag = .atom "closed"
  · subst tc
    exact ⟨Bool.true, by simp [Erlang.erlang.«==/2», Lynx.Except.orElse, Term.true, boolAtom], by simp⟩
  by_cases no : ntag = .atom "open"
  · subst no
    exact ⟨Bool.true, by simp only [tag_eq_false tc]; simp [Erlang.erlang.«==/2», Lynx.Except.orElse, Term.true, boolAtom],
      by simp⟩
  exact ⟨Bool.false, by simp [tag_eq_false tc, tag_eq_false no, Lynx.Except.orElse, boolAtom], by simp [tc, no]⟩

theorem TagV.plain {tag : Term} (g : TagV E tag) : MapTag E tag := by
  rcases g with rfl | rfl | ⟨dl, rfl, dv⟩
  · exact MapTag.atom_open
  · exact MapTag.atom_closed
  · exact Or.inr (Or.inr ⟨dl, rfl, fun e me => (dv.1 e me).2⟩)

theorem MapLitV.plain {t : Term} (h : MapLitV E t) : MapLit E t := by
  obtain ⟨k, tag, l, rfl, g, sl⟩ := h
  exact ⟨k, tag, l, rfl, g.plain, fun e me => (sl.1 e me).2⟩

/-- The general clause of `map_line_empty?/4`: the domain check, then either the alignment of fields, which skips the
negated literal when disjoint and meets the fields otherwise, or the field walk, whose `:closed` throws skip the
negated literal. -/
theorem line_general {m : Nat} {S : List (Term × Term)} {tag ntag : Term} {k : Int} {l nl : List (Term × Term)}
    {rest : List Term} (notTop : ¬(ntag = .atom "open" ∧ nl = [])) (skip : ¬(tag = .atom "open" ∧ ntag = .atom "closed"))
    {bc c : Bool}
    (runc : Elixir.Module.Types.Descr.«map_check_domain_keys?/3» (D m) tag ntag (.map S) = .ok (boolAtom bc))
    (hor : Lynx.Except.orElse (Erlang.erlang.«==/2» tag (.atom "closed")) (Erlang.erlang.«==/2» ntag (.atom "open")) =
      .ok (boolAtom c))
    {bk : Bool} (hrest : Elixir.Module.Types.Descr.«map_line_negs_empty?/4» (D m) tag (fieldsTerm l) (Term.list rest)
      (.map S) = .ok (boolAtom bk))
    {b : Bool} (hf : bc = Bool.false → b = bk)
    (ht : bc = Bool.true → c = Bool.true → ∃ r, Elixir.Module.Types.Descr.«map_line_disjoint/6» (D m) (fieldsTerm l)
      (fieldsTerm nl) tag ntag .nil (.map S) = .ok r ∧ ((r = .atom "disjoint" ∧ b = bk) ∨
      (∃ es : List Entry, r = entriesTerm es ∧ Elixir.Module.Types.Descr.«map_line_meet_empty?/5» (D m) r tag .nil
        (Term.list rest) (.map S) = .ok (boolAtom b))))
    (hw : bc = Bool.true → c = Bool.false →
      Elixir.Module.Types.Descr.«map_line_fields_empty?/7» (D m) (fieldsTerm l) (fieldsTerm nl) tag ntag
        (fieldsTerm l) (Term.list rest) (.map S) = .ok (boolAtom b) ∨
      (Elixir.Module.Types.Descr.«map_line_fields_empty?/7» (D m) (fieldsTerm l) (fieldsTerm nl) tag ntag
        (fieldsTerm l) (Term.list rest) (.map S) = .error (Exception.throw (.atom "closed")) ∧ b = bk)) :
    Elixir.Module.Types.Descr.«map_line_negs_empty?/4» (D m) tag (fieldsTerm l)
      (Term.list (.tuple #[.integer k, ntag, fieldsTerm nl] :: rest)) (.map S) = .ok (boolAtom b) := by
  have notTop' : ¬(ntag = .atom "open" ∧ fieldsTerm nl = .nil) := fun ⟨a, e⟩ => notTop ⟨a, fieldsTerm_eq_nil'.mp e⟩
  rw [list_cons, Elixir.Module.Types.Descr.«map_line_negs_empty?/4».eq_def]
  split
  all_goals first
    | (exfalso; simp_all; done)
    | (exfalso; rename_i h _; exact h _ _ _ _ rfl)
    | (exfalso; rename_i h; exact h _ _ _ _ rfl)
    | skip
  rename_i heq
  simp at heq
  obtain ⟨⟨-, rfl, rfl⟩, rfl⟩ := heq
  cases bc
  · simp_all [isMember, boolAtom]
  cases c
  · rcases hw rfl rfl with hb | ⟨hb, rfl⟩ <;> rw [hor] <;>
      simp_all [Lynx.Except.tryWith, isMember, boolAtom, Lynx.Exception.classTerm,
        Lynx.Exception.reason]
  · obtain ⟨r, hr, out⟩ := ht rfl rfl
    rw [hor]
    rcases out with ⟨rfl, rfl⟩ | ⟨es, rfl, run⟩
    · simp [runc, isMember, boolAtom, Lynx.Except.tryWith, hr]
      simp [boolAtom] at hrest
      simp [hrest]
    · cases es with
      | nil =>
        simp [entriesTerm] at hr run
        simp [runc, isMember, boolAtom, hr, run]
      | cons e es =>
        rw [entriesTerm_cons] at hr run
        simp [runc, isMember, boolAtom, hr, run]

/-- Map lines of inhabited fields are empty when their negations cover their maps. -/
theorem line_val (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSemS E K V den Safe) (jops : ElemDisj E K)
    (jsem : ElemDisjSem E K V den Safe) {m : Nat} (hm : K + 3 ≤ m) {S : List (Term × Term)} (hS : Safe S) :
    ∀ negs : List Term, (∀ t ∈ negs, MapLitV E t) → ∀ tag : Term, TagV E tag →
      ∀ l, FieldsV E l → Inhabited den l → (∀ w, MSem den tag l w → CovM den negs w) →
      Elixir.Module.Types.Descr.«map_line_negs_empty?/4» (D m) tag (fieldsTerm l) (Term.list negs) (.map S) =
        .ok (.atom "true") := by
  intro negs
  induction negs with
  | nil =>
    intro _ tag _ l _ inh cover
    obtain ⟨w, hw⟩ := msem_witness inh tag
    obtain ⟨N, mN, -⟩ := cover w hw
    simp at mN
  | cons N rest ih =>
    intro lits tag gt l sl inh cover
    obtain ⟨k, ntag, nl, rfl, gn, snl⟩ := lits _ List.mem_cons_self
    have lits' : ∀ t ∈ rest, MapLitV E t := fun t m => lits t (List.mem_cons_of_mem _ m)
    by_cases top : ntag = .atom "open" ∧ nl = []
    · obtain ⟨rfl, rfl⟩ := top
      rw [list_cons, Elixir.Module.Types.Descr.«map_line_negs_empty?/4».eq_def]
      simp [fieldsTerm, Term.list]
    by_cases skip : tag = .atom "open" ∧ ntag = .atom "closed"
    · obtain ⟨rfl, rfl⟩ := skip
      rw [list_cons, Elixir.Module.Types.Descr.«map_line_negs_empty?/4».eq_def]
      simpa using ih lits' _ gt l sl inh (skip_fresh (escape_incl (open_not_closed esem.toElemSem)) cover)
    have rest_of : ∀ w, MSem den tag l w → ¬MSem den ntag nl w → CovM den rest w := fun w hw hn => by
      obtain ⟨N, mN, hN⟩ := cover w hw
      rcases List.mem_cons.mp mN with rfl | mN
      · exact absurd (nsem_lit.mp hN) hn
      · exact ⟨N, mN, hN⟩
    obtain ⟨bc, runc, semc⟩ := check_val ops dops esem (m := m) (by omega) hS gt gn skip
    obtain ⟨c, hor, hc⟩ := walk_choice (tag := tag) (ntag := ntag)
    obtain ⟨bk, hbk⟩ := map_line_total ops dops jops S rest (fun t m => (lits' t m).plain) tag gt.plain l
      fun e me => (sl.1 e me).2
    have hrest := hbk m hm
    dsimp only at hrest
    have line := ih lits' tag gt
    have restTrue : (∀ w, MSem den tag l w → CovM den rest w) → bk = Bool.true := fun cov => by
      have := line l sl inh cov
      rw [hrest] at this
      cases bk <;> simp_all [boolAtom]
    refine line_general (b := Bool.true) top skip runc hor hrest (fun e => ?_) (fun _ e => ?_) (fun _ e => ?_)
    · subst e
      exact (restTrue (skip_fresh (escape_incl fun h => by simpa using semc.mpr h) cover)).symm
    · subst e
      rcases align_val ops dops esem.toElemSem jops jsem hm hS tag ntag gt gn rest line l nl sl snl _ l nl (Nat.le_refl _)
          [] [] [] rfl rfl (by simp) with ⟨r, disj⟩ | ⟨es, r, ok⟩
      · exact ⟨_, by simpa [entriesTerm] using r, Or.inl ⟨rfl, (restTrue fun w hw => rest_of w hw (disj w hw)).symm⟩⟩
      · refine ⟨entriesTerm es, by simpa [entriesTerm] using r, Or.inr ⟨es, rfl, ?_⟩⟩
        have := ok [] (by simpa using sl) (by simpa using inh) (by simp) (by simpa using rest_of)
        simpa [fieldsTerm, Term.list, boolAtom] using this
    · subst e
      rcases fields_val ops dops esem.toElemSem (by omega) hS gt gn rest line sl snl inh rest_of _ l nl (Nat.le_refl _) [] []
          rfl rfl (by simp) with r | ⟨disj, r⟩
      · exact Or.inl (by simpa [boolAtom] using r)
      · exact Or.inr ⟨by simpa using r, (restTrue fun w hw => rest_of w hw (disj w hw)).symm⟩

/-! Negations a line avoids: they require a key the line may lack. -/

/-- Fields with atom keys in increasing order. -/
def SortedAtoms (l : List (Term × Term)) : Prop :=
  (∀ e ∈ l, ∃ s : String, e.1 = .atom s) ∧ l.Pairwise (fun a b => Term.compare (Term.fuel a.1 b.1) a.1 b.1 = .lt)

theorem FieldsV.sorted {l : List (Term × Term)} (h : FieldsV E l) : SortedAtoms l :=
  ⟨fun e me => (h.1 e me).1, h.2⟩

theorem SortedAtoms.tail {e : Term × Term} {t : List (Term × Term)} (h : SortedAtoms (e :: t)) : SortedAtoms t :=
  ⟨fun e' me => h.1 e' (List.mem_cons_of_mem _ me), (List.pairwise_cons.mp h.2).2⟩

/-- Keys of the tail of sorted fields come after the head. -/
theorem keys_after {b : String} {f : Term} {t : List (Term × Term)} (srt : SortedAtoms ((.atom b, f) :: t)) {s : String}
    {x : Term} (h : mapLookup t (.atom s) = some x) : compare b s = .lt := by
  obtain ⟨e, me, ek, -⟩ := lookup_mem_key h
  obtain ⟨s', es⟩ := srt.1 e (List.mem_cons_of_mem _ me)
  rw [es] at ek
  have : s = s' := by simpa using ek
  subst this
  have := (List.pairwise_cons.mp srt.2).1 e me
  rw [es, atoms_cmp] at this
  exact this

theorem lookup_sorted_cons {b : String} {f : Term} {t : List (Term × Term)} (srt : SortedAtoms ((.atom b, f) :: t))
    {s : String} {x : Term} (h : mapLookup ((.atom b, f) :: t) (.atom s) = some x) : s = b ∨ compare b s = .lt := by
  rw [lookup_cons_atom] at h
  by_cases e : b = s
  · exact Or.inl e.symm
  · rw [if_neg e] at h
    exact Or.inr (keys_after srt h)

theorem lookup_below_sorted {b : String} {f : Term} {t : List (Term × Term)} (srt : SortedAtoms ((.atom b, f) :: t))
    {s : String} (lt : compare s b = .lt) : mapLookup ((.atom b, f) :: t) (.atom s) = Option.none := by
  cases h : mapLookup ((.atom b, f) :: t) (.atom s) with
  | none => rfl
  | some x =>
    rcases lookup_sorted_cons srt h with rfl | h'
    · simp [Std.ReflCmp.compare_self] at lt
    · have := Std.TransCmp.lt_trans lt h'
      simp [Std.ReflCmp.compare_self] at this

/-- Fields avoid negated fields when the negated fields require a key the fields lack or hold optionally. -/
theorem avoids_spec : ∀ (n : Nat) (l₁ l₂ : List (Term × Term)), l₁.length + l₂.length ≤ n → SortedAtoms l₁ →
    SortedAtoms l₂ → avoidsNeg l₁ l₂ = Bool.true →
    ∃ (s : String) (f₂ : Term), mapLookup l₂ (.atom s) = some f₂ ∧ optOf f₂ = Bool.false ∧
      ∀ f₁, mapLookup l₁ (.atom s) = some f₁ → optOf f₁ = Bool.true := by
  intro n
  induction n with
  | zero =>
    intro l₁ l₂ len _ _ h
    have : l₂ = [] := by cases l₂ <;> simp_all
    subst this
    cases l₁ <;> simp [avoidsNeg] at h
  | succ n ih =>
    intro l₁ l₂ len s₁ s₂ h
    rcases l₂ with _ | ⟨⟨k₂, f₂⟩, t₂⟩
    · cases l₁ <;> simp [avoidsNeg] at h
    obtain ⟨b, rfl⟩ := s₂.1 _ List.mem_cons_self
    have head₂ : mapLookup ((.atom b, f₂) :: t₂) (.atom b) = some f₂ := by rw [lookup_cons_atom]; simp
    have tail₂ : ∀ {s x}, mapLookup t₂ (.atom s) = some x → mapLookup ((.atom b, f₂) :: t₂) (.atom s) = some x ∧
        compare b s = .lt := by
      intro s x hx
      have lt := keys_after s₂ hx
      refine ⟨?_, lt⟩
      rw [lookup_cons_atom, if_neg]
      · exact hx
      · intro e; subst e; simp [Std.ReflCmp.compare_self] at lt
    rcases l₁ with _ | ⟨⟨k₁, f₁⟩, t₁⟩
    · simp only [avoidsNeg, Bool.or_eq_true, Bool.not_eq_true'] at h
      rcases h with h | h
      · exact ⟨b, f₂, head₂, h, fun f₁ e => by simp [mapLookup] at e⟩
      · obtain ⟨s, f, hs, of, none⟩ := ih [] t₂ (by simp at len ⊢; omega) s₁ s₂.tail h
        exact ⟨s, f, (tail₂ hs).1, of, none⟩
    obtain ⟨a, rfl⟩ := s₁.1 _ List.mem_cons_self
    have later : ∀ {s x}, mapLookup t₁ (.atom s) = some x → compare a s = .lt := fun hx => keys_after s₁ hx
    have skip : ∀ {s}, a ≠ s → mapLookup ((.atom a, f₁) :: t₁) (.atom s) = mapLookup t₁ (.atom s) := by
      intro s ne; rw [lookup_cons_atom, if_neg ne]
    unfold avoidsNeg at h
    rw [atoms_cmp] at h
    by_cases lt : compare a b = .lt
    · simp only [lt, Ordering.isLT_lt, ite_true] at h
      obtain ⟨s, f, hs, of, none⟩ := ih t₁ ((.atom b, f₂) :: t₂) (by simp at len ⊢; omega) s₁.tail s₂ h
      refine ⟨s, f, hs, of, fun f' e => none f' ?_⟩
      have bs : s = b ∨ compare b s = .lt := lookup_sorted_cons s₂ hs
      have as : a ≠ s := by
        intro e'; subst e'
        rcases bs with rfl | bs
        · simp [Std.ReflCmp.compare_self] at lt
        · have := Std.TransCmp.lt_trans lt bs; simp [Std.ReflCmp.compare_self] at this
      rwa [skip as] at e
    have nlt : (compare a b).isLT = Bool.false := by cases e : compare a b <;> simp_all
    simp only [nlt, Bool.false_eq_true, ite_false] at h
    by_cases eq : a = b
    · subst eq
      simp only [Term.equalExact_eq_decide, compareExact_eq_atom, decide_true, ite_true, Bool.or_eq_true,
        Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases h with ⟨o₁, o₂⟩ | h
      · exact ⟨a, f₂, head₂, o₂, fun f' e => by rw [lookup_cons_atom] at e; simp at e; subst e; exact o₁⟩
      · obtain ⟨s, f, hs, of, none⟩ := ih t₁ t₂ (by simp at len ⊢; omega) s₁.tail s₂.tail h
        obtain ⟨hs', lt'⟩ := tail₂ hs
        have as : a ≠ s := by intro e'; subst e'; simp [Std.ReflCmp.compare_self] at lt'
        exact ⟨s, f, hs', of, fun f' e => none f' (by rwa [skip as] at e)⟩
    · have ne : Term.equalExact (Term.fuel (.atom b) (.atom a)) (.atom b) (.atom a) = Bool.false := by
        simp only [Term.equalExact_eq_decide, compareExact_eq_atom]; simp [Ne.symm eq]
      simp only [ne, Bool.false_eq_true, ite_false, Bool.or_eq_true, Bool.not_eq_true'] at h
      have ba : compare b a = .lt := by
        rw [Std.OrientedCmp.eq_swap (cmp := compare)] at lt
        cases h' : compare b a <;> simp_all [Std.LawfulEqCmp.compare_eq_iff_eq]
      rcases h with h | h
      · exact ⟨b, f₂, head₂, h, fun f' e => by rw [lookup_below_sorted s₁ ba] at e; cases e⟩
      · obtain ⟨s, f, hs, of, none⟩ := ih ((.atom a, f₁) :: t₁) t₂ (by simp at len ⊢; omega) s₁ s₂.tail h
        exact ⟨s, f, (tail₂ hs).1, of, none⟩

theorem FieldsV.opt {l : List (Term × Term)} (h : FieldsV E l) : OptFields l :=
  FieldValue.opt fun e me => (h.1 e me).2

theorem MapLitV.opt {t : Term} (h : MapLitV E t) : OptLit t :=
  let ⟨_, tag, l, ho, _, hl⟩ := h; ⟨_, tag, l, ho, hl.opt⟩

/-- Lines whose negations cover their maps avoid none of their negations. -/
theorem avoid_false {tag : Term} {l : List (Term × Term)} (sl : FieldsV E l) (inh : Inhabited den l)
    {negs : List Term} (lits : ∀ t ∈ negs, MapLitV E t) (cover : ∀ w, MSem den tag l w → CovM den negs w) :
    (!negs.isEmpty && negs.all (avoidRes l)) = Bool.false := by
  classical
  rw [Bool.eq_false_iff]
  intro hav
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true] at hav
  -- The maps holding only the required keys of the line.
  have each : ∀ f, (∃ e ∈ l, e.2 = f) → ∃ o, FieldSem den f o ∧ (optOf f = Bool.true → o = Option.none) := by
    rintro f ⟨e, me, rfl⟩
    obtain ⟨t, o, ho, -⟩ := (sl.1 e me).2
    cases o
    · obtain ⟨x, hx⟩ := inh e me
      exact ⟨x, hx, fun h => by rw [ho, optOf_bool] at h; cases h⟩
    · exact ⟨Option.none, by rw [ho]; exact fieldSem_mk.mpr (Or.inl ⟨rfl, rfl⟩), fun _ => rfl⟩
  let w : MW V := fun k => match k with
    | .atom s => match h : mapLookup l (.atom s) with
      | some f => Classical.choose (each f (lookup_mem h))
      | Option.none => Option.none
    | .dom _ _ => Option.none
  have hw : MSem den tag l w := by
    refine ⟨fun s => ?_, fun k i => tagSem_none tag _⟩
    unfold FSem
    split
    · next f h =>
      simp only [w]
      split
      · next f' h' =>
        rw [h] at h'; cases h'
        exact (Classical.choose_spec (each _ (lookup_mem h))).1
      · next h' => rw [h] at h'; cases h'
    · next h =>
      simp only [w]
      split
      · next f' h' => rw [h] at h'; cases h'
      · exact tagSem_none tag "atom"
  obtain ⟨N, mN, k, ntag, nl, rfl, hN⟩ := cover w hw
  obtain ⟨k', tag', nl', e, -, snl⟩ := lits _ mN
  obtain ⟨-, -, enl⟩ := tuple3_inj e
  have enl' : nl = nl' := by
    have := congrArg fieldsOf enl; simpa [fieldsOf_fieldsTerm] using this
  subst enl'
  have av := hav.2 _ mN
  simp only [avoidRes, fieldsOf_fieldsTerm] at av
  obtain ⟨s, f₂, h₂, o₂, opt₁⟩ := avoids_spec _ l nl (Nat.le_refl _) sl.sorted snl.sorted av
  have none : w (.atom s) = Option.none := by
    simp only [w]
    split
    · next f h => exact (Classical.choose_spec (each f (lookup_mem h))).2 (opt₁ f h)
    · rfl
  have := hN s
  unfold FSem at this
  rw [h₂, none] at this
  obtain ⟨e₂, me₂, rfl⟩ := lookup_mem h₂
  obtain ⟨t₂, o, ho, -⟩ := (snl.1 e₂ me₂).2
  rw [ho] at this o₂
  rw [optOf_bool] at o₂
  subst o₂
  rcases fieldSem_mk.mp this with ⟨-, h⟩ | ⟨x, h, -⟩ <;> cases h

/-- A map of a line has a map of the line holding only the keys it requires. -/
theorem min_witness {tag : Term} {l : List (Term × Term)} (sl : FieldsV E l) {w₁ : MW V} (h : MSem den tag l w₁) :
    ∃ w₀, MSem den tag l w₀ ∧
      ∀ s, (∀ f, mapLookup l (.atom s) = some f → optOf f = Bool.true) → w₀ (.atom s) = Option.none := by
  classical
  let w₀ : MW V := fun k => match k with
    | .atom s => if ∃ f, mapLookup l (.atom s) = some f ∧ optOf f = Bool.false then w₁ (.atom s) else Option.none
    | .dom _ _ => Option.none
  refine ⟨w₀, ⟨fun s => ?_, fun k i => tagSem_none tag _⟩, fun s hs => ?_⟩
  · have hs := h s
    unfold FSem at hs ⊢
    split
    · next f e =>
      rw [e] at hs
      simp only [w₀]
      split
      · exact hs
      · next n =>
        obtain ⟨e', me, rfl⟩ := lookup_mem e
        obtain ⟨t, o, ho, -⟩ := (sl.1 e' me).2
        rw [ho]
        cases o
        · exact absurd ⟨_, e, by rw [ho, optOf_bool]⟩ n
        · exact fieldSem_mk.mpr (Or.inl ⟨rfl, rfl⟩)
    · next e =>
      simp only [w₀]
      split
      · next h' => obtain ⟨f, e', -⟩ := h'; rw [e] at e'; cases e'
      · exact tagSem_none tag "atom"
  · simp only [w₀]
    split
    · next h' => obtain ⟨f, e, o⟩ := h'; rw [hs f e] at o; cases o
    · rfl

/-- Maps holding only the keys a line requires are outside the negations the line avoids. -/
theorem avoid_excludes {l nl : List (Term × Term)} (sl : FieldsV E l) (snl : FieldsV E nl) (ntag : Term) {w₀ : MW V}
    (hw : ∀ s, (∀ f, mapLookup l (.atom s) = some f → optOf f = Bool.true) → w₀ (.atom s) = Option.none)
    (av : avoidsNeg l nl = Bool.true) : ¬MSem den ntag nl w₀ := by
  intro hn
  obtain ⟨s, f₂, h₂, o₂, opt₁⟩ := avoids_spec _ l nl (Nat.le_refl _) sl.sorted snl.sorted av
  have := hn s
  unfold FSem at this
  rw [h₂, hw s opt₁] at this
  obtain ⟨e₂, me₂, rfl⟩ := lookup_mem h₂
  obtain ⟨t₂, o, ho, -⟩ := (snl.1 e₂ me₂).2
  rw [ho] at this o₂
  rw [optOf_bool] at o₂
  subst o₂
  rcases fieldSem_mk.mp this with ⟨-, h⟩ | ⟨x, h, -⟩ <;> cases h

open Classical in
/-- Required fields of empty types. -/
noncomputable def reqEmpty (den : Term → V → Prop) (x : Term) : Bool :=
  match x with
  | .tuple ⟨[_, .tuple ⟨[t, .atom "false"]⟩]⟩ => decide (∀ v, ¬den t v)
  | _ => Bool.false

/-- `init_map_line_empty?/4` is complete: lines whose negations cover their maps are empty. -/
theorem init_val (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSemS E K V den Safe) (jops : ElemDisj E K)
    (jsem : ElemDisjSem E K V den Safe) {m : Nat} (hm : K + 4 ≤ m) {S : List (Term × Term)} (hS : Safe S) {tag : Term}
    (gt : TagV E tag) {l : List (Term × Term)} (sl : FieldsV E l) {negs : List Term}
    (lits : ∀ t ∈ negs, MapLitV E t) (cover : ∀ w, MSem den tag l w → CovM den negs w) :
    Elixir.Module.Types.Descr.«map_line_empty?/4» (D m) tag (fieldsTerm l) (Term.list negs) (.map S) =
      .ok (.atom "true") := by
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show 1 ≤ m by omega)
  have each : ∀ x ∈ l.map (fun e => Term.tuple #[e.1, e.2]),
      Elixir.Module.Types.Descr.«-map_line_empty?/4-fun-0-/2» (D n) (.map S) x = .ok (boolAtom (reqEmpty den x)) := by
    intro x mx
    obtain ⟨e, me, rfl⟩ := List.mem_map.mp mx
    obtain ⟨t, o, ho, ht⟩ := (sl.1 e me).2
    rw [ho]
    cases o
    · obtain ⟨b, hb⟩ := ops.empty ht S
      have run := hb n (by omega)
      have sem := esem.empty ht hS (by omega) run
      simp only [Elixir.Module.Types.Descr.«-map_line_empty?/4-fun-0-/2», boolAtom, Bool.false_eq_true,
        ite_false, reqEmpty]
      rw [run]
      cases b <;> simp at sem <;> simp [sem, boolAtom]
    · simp [Elixir.Module.Types.Descr.«-map_line_empty?/4-fun-0-/2», boolAtom, reqEmpty]
  have anyRun := any_list (D (n + 1)) _ _ _ (reqEmpty den) _ fun x mx => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_line_empty?/4-fun-0-/1».pure]
    exact each x mx
  rw [Elixir.Module.Types.Descr.«map_line_empty?/4».eq_def]
  simp only [fieldsTerm] at anyRun ⊢
  simp only [pure_bind, anyRun]
  cases hany : (l.map fun e => Term.tuple #[e.1, e.2]).any (reqEmpty den)
  · have inh : Inhabited den l := by
      intro e me
      obtain ⟨t, o, ho, -⟩ := (sl.1 e me).2
      rw [ho]
      cases o
      · have r : reqEmpty den (.tuple #[e.1, e.2]) = Bool.false := by
          simp only [List.any_eq_false, List.mem_map] at hany
          exact by simpa using hany _ ⟨e, me, rfl⟩
        rw [ho] at r
        simp [reqEmpty, boolAtom] at r
        obtain ⟨x, hx⟩ := r
        exact ⟨some x, (fieldSem_mk).mpr (Or.inr ⟨x, rfl, hx⟩)⟩
      · exact ⟨Option.none, (fieldSem_mk).mpr (Or.inl ⟨rfl, rfl⟩)⟩
    have := line_val ops dops esem jops jsem (show K + 3 ≤ n + 1 by omega) hS negs lits tag gt l sl inh cover
    have avoid := avoids_negs_run (n + 1) l negs sl.opt fun N m => (lits N m).opt
    rw [avoid_false sl inh lits cover] at avoid
    simp only [fieldsTerm] at this avoid
    simpa [boolAtom, Lynx.Except.orElse, avoid] using this
  · simp [boolAtom, Lynx.Except.orElse]

end Elixir.STTDescrProofsTest.Nest
