module

public import Erlang.program
public import MapOptNegationValues
public import MapOptIntersectionNegation
public import TupleDifferencesValues
public import ValueMaps

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

variable {E P R : Term → Prop} {K : Nat} {V : Type} {den : Term → V → Prop} {Safe : List (Term × Term) → Prop}

/-! Map literal intersections on value maps, over literals of `P` with the results in a class `R`: the fields they
build hold the elements' intersections (of `R`) or kept elements, and their domains hold the plain intersections of
the literals' domain values, which `bi` puts in `R`; the checks they run come from the semantic class `E`. -/

/-- The plain intersections of elements of a class stay in it. -/
theorem _root_.Elixir.STTDescrProofsTest.ElemOk.bi {Q : List (Term × Term) → Prop} (ops : ElemOk E K Q) {a b c : Term} (ha : E a) (hb : E b)
    (h : ∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) : E c := by
  obtain ⟨c', hc', h'⟩ := ops.inter ha hb
  have := (h' K (Nat.le_refl K)).symm.trans (h K (Nat.le_refl K))
  injection this with e; exact e ▸ hc'

/-- Intersection functions of element types of `P` into element types of `E`, at every call depth from `Kf`. -/
def IFunI (P E : Term → Prop) (den : Term → V → Prop) (Kf : Nat) (ifun : Term) : Prop :=
  ∀ m, Kf ≤ m → ∀ a b, P a → P b → ∃ c, E c ∧ (∀ x, den c x ↔ den a x ∧ den b x) ∧
    Lynx.Dispatcher.pure (D m) ifun #[a, b] = .ok c

/-- Intersection functions of element types, at every call depth from `Kf`. -/
abbrev IFun (E : Term → Prop) (den : Term → V → Prop) (Kf : Nat) (ifun : Term) : Prop := IFunI E E den Kf ifun

/-- Results of literal intersections of value maps: sorted fields of keys of either literal allowing, at each key,
what both literals allow, or `:empty` thrown when some key allows nothing in both. -/
def InterV (E : Term → Prop) (den : Term → V → Prop) (r : Except Exception Term) (t₁ t₂ tR : Term)
    (l₁ l₂ ks : List (Term × Term)) : Prop :=
  (∃ l, r = .ok (fieldsTerm l) ∧ FieldsV E l ∧ (∀ e ∈ l, ∃ e' ∈ ks, e.1 = e'.1) ∧
    ∀ s o, FSem den tR l s o ↔ FSem den t₁ l₁ s o ∧ FSem den t₂ l₂ s o) ∨
  ((∃ s, ∀ o, ¬(FSem den t₁ l₁ s o ∧ FSem den t₂ l₂ s o)) ∧ r = .error (Exception.throw (.atom "empty")))

/-- Intersection functions of element types of `P` into element types of `E`, with one result at the call depths
`dep i` of all the indices `i` of `J`. -/
def IFunIU (P E : Term → Prop) (den : Term → V → Prop) {ι : Type} (J : ι → Prop) (dep : ι → Nat) (ifun : Term) : Prop :=
  ∀ a b, P a → P b → ∃ c, E c ∧ (∀ x, den c x ↔ den a x ∧ den b x) ∧
    ∀ i, J i → Lynx.Dispatcher.pure (D (dep i)) ifun #[a, b] = .ok c

theorem IFunI.toU {Kf m : Nat} {ifun : Term} (hI : IFunI P E den Kf ifun) (hK : Kf ≤ m) :
    IFunIU P E den (fun _ : Unit => True) (fun _ => m) ifun :=
  fun a b ha hb => let ⟨c, hc, sem, run⟩ := hI m hK a b ha hb; ⟨c, hc, sem, fun _ _ => run⟩

/-- `InterV` for a family of results `F i`, one for all the indices `i` of `J`. -/
def InterVU {ι : Type} (E : Term → Prop) (den : Term → V → Prop) (J : ι → Prop) (F : ι → Except Exception Term)
    (t₁ t₂ tR : Term) (l₁ l₂ ks : List (Term × Term)) : Prop :=
  (∃ l, (∀ i, J i → F i = .ok (fieldsTerm l)) ∧ FieldsV E l ∧ (∀ e ∈ l, ∃ e' ∈ ks, e.1 = e'.1) ∧
    ∀ s o, FSem den tR l s o ↔ FSem den t₁ l₁ s o ∧ FSem den t₂ l₂ s o) ∨
  ((∃ s, ∀ o, ¬(FSem den t₁ l₁ s o ∧ FSem den t₂ l₂ s o)) ∧ ∀ i, J i → F i = .error (Exception.throw (.atom "empty")))

theorem InterVU.at {ι : Type} {J : ι → Prop} {F : ι → Except Exception Term} {t₁ t₂ tR : Term}
    {l₁ l₂ ks : List (Term × Term)} (h : InterVU E den J F t₁ t₂ tR l₁ l₂ ks) {i : ι} (hi : J i) :
    InterV E den (F i) t₁ t₂ tR l₁ l₂ ks := by
  rcases h with ⟨l, run, sl, keys, sem⟩ | ⟨disj, run⟩
  · exact Or.inl ⟨l, run i hi, sl, keys, sem⟩
  · exact Or.inr ⟨disj, run i hi⟩

theorem fsem_absent {tag : Term} {s : String} {l : List (Term × Term)} (h : mapLookup l (.atom s) = Option.none) :
    FSem den tag l s Option.none := by
  simp only [FSem, h]; exact tagSem_none tag "atom"


/-- A throw at a key of the tails is a throw for the whole lists. -/
theorem disj_cons₁ {t₁ t₂ : Term} {a : String} {f : Term} {xs l₂ : List (Term × Term)} (s₁ : FieldsV E ((.atom a, f) :: xs))
    (above : ∀ e ∈ l₂, Term.compare (Term.fuel (.atom a) e.1) (.atom a) e.1 = .lt)
    (h : ∃ s, ∀ o, ¬(FSem den t₁ xs s o ∧ FSem den t₂ l₂ s o)) :
    ∃ s, ∀ o, ¬(FSem den t₁ ((.atom a, f) :: xs) s o ∧ FSem den t₂ l₂ s o) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s, fun o ho => hs o ?_⟩
  by_cases e : a = s
  · subst e
    exact absurd ⟨fsem_absent (lookup_above (fieldsV_head s₁)), fsem_absent (lookup_above above)⟩ (hs Option.none)
  · exact ⟨(fsem_cons_ne e _ _ _).mp ho.1, ho.2⟩

theorem disj_cons₂ {t₁ t₂ : Term} {a : String} {f : Term} {l₁ ys : List (Term × Term)} (s₂ : FieldsV E ((.atom a, f) :: ys))
    (above : ∀ e ∈ l₁, Term.compare (Term.fuel (.atom a) e.1) (.atom a) e.1 = .lt)
    (h : ∃ s, ∀ o, ¬(FSem den t₁ l₁ s o ∧ FSem den t₂ ys s o)) :
    ∃ s, ∀ o, ¬(FSem den t₁ l₁ s o ∧ FSem den t₂ ((.atom a, f) :: ys) s o) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s, fun o ho => hs o ?_⟩
  by_cases e : a = s
  · subst e
    exact absurd ⟨fsem_absent (lookup_above above), fsem_absent (lookup_above (fieldsV_head s₂))⟩ (hs Option.none)
  · exact ⟨ho.1, (fsem_cons_ne e _ _ _).mp ho.2⟩

theorem disj_both {t₁ t₂ : Term} {a : String} {f₁ f₂ : Term} {xs ys : List (Term × Term)} (s₁ : FieldsV E ((.atom a, f₁) :: xs))
    (s₂ : FieldsV E ((.atom a, f₂) :: ys)) (h : ∃ s, ∀ o, ¬(FSem den t₁ xs s o ∧ FSem den t₂ ys s o)) :
    ∃ s, ∀ o, ¬(FSem den t₁ ((.atom a, f₁) :: xs) s o ∧ FSem den t₂ ((.atom a, f₂) :: ys) s o) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s, fun o ho => hs o ?_⟩
  by_cases e : a = s
  · subst e
    exact absurd ⟨fsem_absent (lookup_above (fieldsV_head s₁)), fsem_absent (lookup_above (fieldsV_head s₂))⟩
      (hs Option.none)
  · exact ⟨(fsem_cons_ne e _ _ _).mp ho.1, (fsem_cons_ne e _ _ _).mp ho.2⟩

theorem fsem_nil {tag s : String} {o : Option V} : FSem den (.atom tag) [] s o ↔ (tag = "open" ∨ o = Option.none) :=
  fsem_none rfl o

/-- Fields that are all optional allow absent keys. -/
theorem fsem_optional {tag : String} {l : List (Term × Term)}
    (opt : ∀ e ∈ l, ∃ t, e.2 = .tuple #[t, boolAtom Bool.true]) (s : String) : FSem den (.atom tag) l s Option.none := by
  unfold FSem TagSem
  cases e : mapLookup l (.atom s) with
  | none => exact Or.inr rfl
  | some f =>
    obtain ⟨x, mx, rfl⟩ := lookup_mem e
    obtain ⟨t, ht⟩ := opt x mx
    rw [ht]
    exact (fieldSem_mk).mpr (Or.inl ⟨rfl, rfl⟩)

/-- A required field allows only present keys. -/
theorem fsem_required {tag : String} {l : List (Term × Term)} (sl : FieldsV E l) {e : Term × Term} (me : e ∈ l)
    {t : Term} (he : e.2 = .tuple #[t, boolAtom Bool.false]) {s : String} (ek : e.1 = .atom s) :
    ¬FSem den (.atom tag) l s Option.none := by
  unfold FSem TagSem
  rw [lookup_of_mem sl me ek, he]
  dsimp only
  rw [fieldSem_mk]
  simp

theorem any_optFlag {l : List (Term × Term)} (sl : FieldsV E l) :
    (l.map fun e => Term.tuple #[e.1, e.2]).any (fun x => !optFlag x) = Bool.false ↔
      ∀ e ∈ l, ∃ t, e.2 = .tuple #[t, boolAtom Bool.true] := by
  simp only [List.any_eq_false, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Bool.not_eq_true', Bool.not_eq_false]
  refine forall₂_congr fun e me => ?_
  obtain ⟨t, o, ho, -⟩ := (sl.1 e me).2
  rw [ho]
  constructor
  · intro h
    have := optFlag_entry e.1 t o
    rw [h] at this
    exact ⟨t, by rw [← this]⟩
  · rintro ⟨t', e'⟩
    simp only [Term.tuple.injEq] at e'
    have e₁ := congrArg (fun a : Array Term => a[1]?) e'
    simp at e₁
    have : o = Bool.true := by cases o <;> simp_all [boolAtom]
    subst this
    exact optFlag_entry e.1 t Bool.true

theorem closed_tails (m : Nat) (l₁ l₂ : List (Term × Term)) (h₁ : FieldsV E l₁) (h₂ : FieldsV E l₂) :
    Lynx.Except.orElse
      (Erlang.lists.«any/2» (D m)
        (.function false "Elixir.Module.Types.Descr" "-map_literal_intersection_closed/4-fun-0-" 1 #[]) (fieldsTerm l₁))
      (Erlang.lists.«any/2» (D m)
        (.function false "Elixir.Module.Types.Descr" "-map_literal_intersection_closed/4-fun-1-" 1 #[]) (fieldsTerm l₂))
      Bool.true = .ok (boolAtom ((l₁.map fun e => Term.tuple #[e.1, e.2]).any (fun x => !optFlag x) ||
        (l₂.map fun e => Term.tuple #[e.1, e.2]).any (fun x => !optFlag x))) := by
  have r₁ := any_list (D m) _ _ _ (fun x => !optFlag x) _ (optional_list (E := E) (D m) _ _
    (Erlang.program.«Elixir.Module.Types.Descr:-map_literal_intersection_closed/4-fun-0-/1».pure m) (fun o => !o)
    closed_fun₀ l₁ fun e me => (h₁.1 e me).2)
  have r₂ := any_list (D m) _ _ _ (fun x => !optFlag x) _ (optional_list (E := E) (D m) _ _
    (Erlang.program.«Elixir.Module.Types.Descr:-map_literal_intersection_closed/4-fun-1-/1».pure m) (fun o => !o)
    closed_fun₁ l₂ fun e me => (h₂.1 e me).2)
  simp only [fieldsTerm] at r₁ r₂ ⊢
  rw [r₁, r₂]
  cases (l₁.map fun e => Term.tuple #[e.1, e.2]).any (fun x => !optFlag x) <;>
    simp [boolAtom, Lynx.Except.orElse] <;> rfl

theorem any_required {l : List (Term × Term)} (sl : FieldsV E l)
    (h : (l.map fun e => Term.tuple #[e.1, e.2]).any (fun x => !optFlag x) = Bool.true) :
    ∃ e ∈ l, ∃ (t : Term) (s : String), e.2 = .tuple #[t, boolAtom Bool.false] ∧ e.1 = .atom s := by
  simp only [List.any_eq_true, List.mem_map] at h
  obtain ⟨x, ⟨e, me, rfl⟩, hx⟩ := h
  obtain ⟨t, o, ho, -⟩ := (sl.1 e me).2
  obtain ⟨s, hs⟩ := (sl.1 e me).1
  rw [ho, optFlag_entry] at hx
  cases o
  · exact ⟨e, me, t, s, ho, hs⟩
  · simp at hx

/-- The intersection of element types at a key, with its emptiness, the same at the call depths of a family. -/
theorem meet_runIU (ops : ElemOk E K) (_dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {ι : Type} (J : ι → Prop)
    (dep : ι → Nat) (hJ : ∀ i, J i → K ≤ dep i) {ifun : Term} (rE : ∀ {a}, R a → E a) (hI : IFunIU P R den J dep ifun)
    {S : List (Term × Term)} (hS : Safe S) {t₁ t₂ : Term} (h₁ : P t₁) (h₂ : P t₂) :
    ∃ c b, R c ∧ (∀ x, den c x ↔ den t₁ x ∧ den t₂ x) ∧
      (∀ i, J i → Lynx.Dispatcher.pure (D (dep i)) ifun #[t₁, t₂] = .ok c) ∧
      (∀ i, J i → Elixir.Module.Types.Descr.«empty_seen?/2» (D (dep i)) c (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true → ∀ x, ¬den c x) := by
  obtain ⟨c, hc, sem, run⟩ := hI t₁ t₂ h₁ h₂
  obtain ⟨b, hb⟩ := ops.empty (rE hc) S
  exact ⟨c, b, hc, sem, run, fun i hi => hb _ (hJ i hi),
    fun h => by subst h; exact esem.sound (rE hc) hS (Nat.le_refl K) (hb K (Nat.le_refl K))⟩

/-- Fields of a key in both literals: their meet, or nothing when the meet is required and empty. -/
theorem meet_field_sem {t₁ t₂ c : Term} {o₁ o₂ : Bool} (sem : ∀ x, den c x ↔ den t₁ x ∧ den t₂ x)
    (o : Option V) : FieldSem den (.tuple #[c, boolAtom (o₁ && o₂)]) o ↔
      FieldSem den (.tuple #[t₁, boolAtom o₁]) o ∧ FieldSem den (.tuple #[t₂, boolAtom o₂]) o :=
  fieldSem_meet sem o

theorem meet_field_empty {t₁ t₂ c : Term} {o₁ o₂ : Bool} (sem : ∀ x, den c x ↔ den t₁ x ∧ den t₂ x)
    (req : (o₁ && o₂) = Bool.false) (empty : ∀ x, ¬den c x) (o : Option V) :
    ¬(FieldSem den (.tuple #[t₁, boolAtom o₁]) o ∧ FieldSem den (.tuple #[t₂, boolAtom o₂]) o) := by
  rw [← meet_field_sem sem, fieldSem_mk]
  rintro (⟨-, h⟩ | ⟨x, -, hx⟩)
  · rw [req] at h; cases h
  · exact empty x hx

/-- `map_literal_intersection_closed/4` on value maps, the same at the call depths of a family. -/
theorem closed_valIU (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {ι : Type} (J : ι → Prop)
    (dep : ι → Nat) (hJ : ∀ i, J i → K ≤ dep i) {ifun : Term} (_inc : ∀ {a}, P a → R a) (rE : ∀ {a}, R a → E a) (hI : IFunIU P R den J dep ifun) {S : List (Term × Term)}
    (hS : Safe S) : ∀ N (l₁ l₂ : List (Term × Term)), l₁.length + l₂.length ≤ N → FieldsV P l₁ → FieldsV P l₂ →
      InterVU R den J (fun i => Elixir.Module.Types.Descr.«map_literal_intersection_closed/4» (D (dep i)) (fieldsTerm l₁) (fieldsTerm l₂)
        ifun (.map S)) (.atom "closed") (.atom "closed") (.atom "closed") l₁ l₂ l₂ := by
  have tailCase : ∀ (l₁ l₂ : List (Term × Term)), FieldsV P l₁ → FieldsV P l₂ → (l₁ = [] ∨ l₂ = []) →
      InterVU R den J (fun i => Elixir.Module.Types.Descr.«map_literal_intersection_closed/4» (D (dep i)) (fieldsTerm l₁) (fieldsTerm l₂)
        ifun (.map S)) (.atom "closed") (.atom "closed") (.atom "closed") l₁ l₂ l₂ := by
    intro l₁ l₂ h₁ h₂ empty
    have hb := fun i => closed_tails (dep i) l₁ l₂ h₁ h₂
    generalize ha₁ : (l₁.map fun e => Term.tuple #[e.1, e.2]).any (fun x => !optFlag x) = a₁ at hb
    generalize ha₂ : (l₂.map fun e => Term.tuple #[e.1, e.2]).any (fun x => !optFlag x) = a₂ at hb
    have absent : ∀ (l : List (Term × Term)), l = [] → ∀ s o, FSem den (.atom "closed") l s o → o = Option.none := by
      rintro l rfl s o h
      rw [fsem_none (by simp [mapLookup])] at h
      simpa using h
    cases a₁ <;> cases a₂
    · left
      have o₁ := (any_optFlag h₁).mp ha₁
      have o₂ := (any_optFlag h₂).mp ha₂
      refine ⟨[], ?_, ⟨by simp, by simp⟩, by simp, fun s o => ?_⟩
      · intro i hi; dsimp only; have hb := hb i; unfold Elixir.Module.Types.Descr.«map_literal_intersection_closed/4»
        rcases empty with rfl | rfl
        · cases l₂ <;> simp [fieldsTerm] at hb ⊢ <;> simp [hb]
        · cases l₁ <;> simp [fieldsTerm] at hb ⊢ <;> simp [hb]
      · constructor
        · intro h
          rw [absent [] rfl s o h]
          exact ⟨fsem_optional o₁ s, fsem_optional o₂ s⟩
        · rintro ⟨g₁, g₂⟩
          have : o = Option.none := by
            rcases empty with rfl | rfl
            · exact absent [] rfl s o g₁
            · exact absent [] rfl s o g₂
          subst this
          exact fsem_absent (by simp [mapLookup])
    all_goals
      right
      refine ⟨?_, ?_⟩
      rotate_left
      · intro i hi; dsimp only; have hb := hb i; unfold Elixir.Module.Types.Descr.«map_literal_intersection_closed/4»
        rcases empty with rfl | rfl
        · cases l₂ <;> simp only [fieldsTerm, List.map_nil, List.map_cons] at hb ⊢ <;>
            simp [Term.list, hb, boolAtom, isMember]
        · cases l₁ <;> simp only [fieldsTerm, List.map_nil, List.map_cons] at hb ⊢ <;>
            simp [Term.list, hb, boolAtom, isMember]
    · obtain ⟨e, me, t, s, he, ek⟩ := any_required h₂ ha₂
      have : l₁ = [] := by rcases empty with h | rfl; exact h; simp at me
      exact ⟨s, fun o ⟨g₁, g₂⟩ => fsem_required h₂ me he ek (by rwa [absent l₁ this s o g₁] at g₂)⟩
    all_goals
      obtain ⟨e, me, t, s, he, ek⟩ := any_required h₁ ha₁
      have : l₂ = [] := by rcases empty with rfl | h; simp at me; exact h
      exact ⟨s, fun o ⟨g₁, g₂⟩ => fsem_required h₁ me he ek (by rwa [absent l₂ this s o g₂] at g₁)⟩
  intro N
  induction N with
  | zero =>
    intro l₁ l₂ size h₁ h₂
    exact tailCase l₁ l₂ h₁ h₂ (Or.inl (List.eq_nil_of_length_eq_zero (by omega)))
  | succ N ih =>
    intro l₁ l₂ size h₁ h₂
    match l₁, l₂ with
    | [], l₂ => exact tailCase [] l₂ h₁ h₂ (Or.inl rfl)
    | x :: xs, [] => exact tailCase (x :: xs) [] h₁ h₂ (Or.inr rfl)
    | (k₁, v₁) :: xs, (k₂, v₂) :: ys =>
      obtain ⟨a, rfl⟩ := (h₁.1 _ List.mem_cons_self).1
      obtain ⟨b, rfl⟩ := (h₂.1 _ List.mem_cons_self).1
      obtain ⟨t₁, o₁, rfl, f₁⟩ := (h₁.1 _ List.mem_cons_self).2
      obtain ⟨t₂, o₂, rfl, f₂⟩ := (h₂.1 _ List.mem_cons_self).2
      have sx := fieldsV_tail h₁
      have sy := fieldsV_tail h₂
      have hx := fieldsV_head h₁
      have hy := fieldsV_head h₂
      simp only [List.length_cons] at size
      rcases cmp : Term.compare (Term.fuel (.atom a) (.atom b)) (.atom a) (.atom b)
      · have above : ∀ e ∈ (Term.atom b, Term.tuple #[t₂, boolAtom o₂]) :: ys, Term.compare (Term.fuel (.atom a) e.1) (.atom a) e.1 = .lt := by
          intro e me
          rcases List.mem_cons.mp me with rfl | me
          · exact cmp
          · exact cmp_lt_trans cmp (hy e me)
        have absent₂ := lookup_above above
        cases o₁
        · right
          refine ⟨⟨a, fun o ⟨g₁, g₂⟩ => ?_⟩, ?_⟩
          · rw [fsem_none absent₂] at g₂
            rw [fsem_cons_self, fieldSem_mk] at g₁
            rcases g₁ with ⟨-, h⟩ | ⟨x, hx, -⟩
            · cases h
            · simp [hx] at g₂
          · intro i hi; dsimp only; unfold Elixir.Module.Types.Descr.«map_literal_intersection_closed/4»
            simp [fieldsTerm, Erlang.erlang.«</2», cmp, boolAtom, isMember]
        · rcases ih xs _ (by simp; omega) sx h₂ with ⟨l, run, sl, keys, sem⟩ | ⟨disj, run⟩
          · left
            refine ⟨l, ?_, sl, fun e me => ?_, fun s o => ?_⟩
            · intro i hi; dsimp only; unfold Elixir.Module.Types.Descr.«map_literal_intersection_closed/4»
              simpa [fieldsTerm, Lynx.Except.guard, Erlang.erlang.«</2», cmp, boolAtom, isMember] using run i hi
            · obtain ⟨e', me', ee⟩ := keys e me
              exact ⟨e', by simp [me'], ee⟩
            · by_cases e : a = s
              · subst e
                rw [sem, fsem_cons_self, fsem_none (lookup_above hx), fsem_none absent₂, fieldSem_mk]
                constructor
                · rintro ⟨h, -⟩; exact ⟨Or.inl ⟨by simpa using h, rfl⟩, h⟩
                · rintro ⟨-, h⟩; exact ⟨h, h⟩
              · rw [sem, fsem_cons_ne e]
          · right
            refine ⟨disj_cons₁ h₁ above disj, ?_⟩
            intro i hi; dsimp only; unfold Elixir.Module.Types.Descr.«map_literal_intersection_closed/4»
            simpa [fieldsTerm, Lynx.Except.guard, Erlang.erlang.«</2», cmp, boolAtom, isMember] using run i hi
      · have ab : a = b := Std.compare_eq_iff_eq.mp (by rw [← atoms_cmp]; exact cmp)
        subst ab
        obtain ⟨c, bc, lc, semc, disp, emp, empSem⟩ := meet_runIU ops dops esem J dep hJ rE hI hS f₁ f₂
        have notLt : ¬(Term.compare (Term.fuel (.atom a) (.atom a)) (.atom a) (.atom a)).isLT = Bool.true := by simp
        have notGt : ¬(Term.compare (Term.fuel (.atom a) (.atom a)) (.atom a) (.atom a)).isGT = Bool.true := by simp
        by_cases thrown : (o₁ && o₂) = Bool.false ∧ bc = Bool.true
        · obtain ⟨o, rfl⟩ := thrown
          right
          refine ⟨⟨a, fun o' ⟨g₁, g₂⟩ => ?_⟩, ?_⟩
          · rw [fsem_cons_self] at g₁ g₂
            exact meet_field_empty semc o (empSem rfl) o' ⟨g₁, g₂⟩
          · intro i hi; dsimp only; unfold Elixir.Module.Types.Descr.«map_literal_intersection_closed/4»
            cases o₁ <;> cases o₂ <;> simp at o <;>
              simp [fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», boolAtom,
                isMember, Lynx.Except.andAlso, disp i hi, emp i hi]
        · rcases ih xs ys (by omega) sx sy with ⟨l, run, sl, keys, sem⟩ | ⟨disj, run⟩
          · left
            refine ⟨(.atom a, .tuple #[c, boolAtom (o₁ && o₂)]) :: l, ?_, ?_, fun e me => ?_, fun s o => ?_⟩
            · intro i hi; dsimp only; unfold Elixir.Module.Types.Descr.«map_literal_intersection_closed/4»
              simp only [fieldsTerm] at run
              cases o₁ <;> cases o₂ <;> cases bc <;> simp at thrown <;>
                simp [fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», boolAtom,
                  isMember, Lynx.Except.andAlso, disp i hi, emp i hi, run i hi]
            · refine fieldsV_cons ⟨a, rfl⟩ ⟨c, _, rfl, lc⟩ sl fun e me => ?_
              obtain ⟨e', me', ee⟩ := keys e me
              rw [ee]
              exact hy e' me'
            · rcases List.mem_cons.mp me with rfl | me
              · exact ⟨_, List.mem_cons_self, rfl⟩
              · obtain ⟨e', me', ee⟩ := keys e me
                exact ⟨e', by simp [me'], ee⟩
            · by_cases e : a = s
              · subst e
                rw [fsem_cons_self, fsem_cons_self, fsem_cons_self]
                exact meet_field_sem semc o
              · rw [fsem_cons_ne e, fsem_cons_ne e, fsem_cons_ne e, sem]
          · right
            refine ⟨disj_both h₁ h₂ disj, ?_⟩
            intro i hi; dsimp only; unfold Elixir.Module.Types.Descr.«map_literal_intersection_closed/4»
            simp only [fieldsTerm] at run
            cases o₁ <;> cases o₂ <;> cases bc <;> simp at thrown <;>
              simp [fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», boolAtom,
                isMember, Lynx.Except.andAlso, disp i hi, emp i hi, run i hi]
      · have cmp' : Term.compare (Term.fuel (.atom b) (.atom a)) (.atom b) (.atom a) = .lt := Lynx.Term.compare_gt_iff_lt.mp cmp
        have above : ∀ e ∈ (Term.atom a, Term.tuple #[t₁, boolAtom o₁]) :: xs, Term.compare (Term.fuel (.atom b) e.1) (.atom b) e.1 = .lt := by
          intro e me
          rcases List.mem_cons.mp me with rfl | me
          · exact cmp'
          · exact cmp_lt_trans cmp' (hx e me)
        have absent₁ := lookup_above above
        cases o₂
        · right
          refine ⟨⟨b, fun o ⟨g₁, g₂⟩ => ?_⟩, ?_⟩
          · rw [fsem_none absent₁] at g₁
            rw [fsem_cons_self, fieldSem_mk] at g₂
            rcases g₂ with ⟨-, h⟩ | ⟨x, hx, -⟩
            · cases h
            · simp [hx] at g₁
          · intro i hi; dsimp only; unfold Elixir.Module.Types.Descr.«map_literal_intersection_closed/4»
            simp [fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp, boolAtom, isMember]
        · rcases ih _ ys (by simp; omega) h₁ sy with ⟨l, run, sl, keys, sem⟩ | ⟨disj, run⟩
          · left
            refine ⟨l, ?_, sl, fun e me => ?_, fun s o => ?_⟩
            · intro i hi; dsimp only; unfold Elixir.Module.Types.Descr.«map_literal_intersection_closed/4»
              simpa [fieldsTerm, Lynx.Except.guard, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp, boolAtom,
                isMember] using run i hi
            · obtain ⟨e', me', ee⟩ := keys e me
              exact ⟨e', by simp [me'], ee⟩
            · by_cases e : b = s
              · subst e
                rw [sem, fsem_cons_self, fsem_none (lookup_above hy), fsem_none absent₁, fieldSem_mk]
                constructor
                · rintro ⟨h, -⟩; exact ⟨h, Or.inl ⟨by simpa using h, rfl⟩⟩
                · rintro ⟨h, -⟩; exact ⟨h, h⟩
              · rw [sem, fsem_cons_ne e]
          · right
            refine ⟨disj_cons₂ h₂ above disj, ?_⟩
            intro i hi; dsimp only; unfold Elixir.Module.Types.Descr.«map_literal_intersection_closed/4»
            simpa [fieldsTerm, Lynx.Except.guard, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp, boolAtom,
              isMember] using run i hi

/-- `map_literal_intersection_closed/4` on value maps. -/
theorem closed_valI (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {Kf m : Nat} (hK : Kf ≤ m) (hm : K ≤ m) {ifun : Term} (inc : ∀ {a}, P a → R a) (rE : ∀ {a}, R a → E a) (hI : IFunI P R den Kf ifun) {S : List (Term × Term)}
    (hS : Safe S) : ∀ N (l₁ l₂ : List (Term × Term)), l₁.length + l₂.length ≤ N → FieldsV P l₁ → FieldsV P l₂ →
      InterV R den (Elixir.Module.Types.Descr.«map_literal_intersection_closed/4» (D m) (fieldsTerm l₁) (fieldsTerm l₂)
        ifun (.map S)) (.atom "closed") (.atom "closed") (.atom "closed") l₁ l₂ l₂ :=
  fun N l₁ l₂ size h₁ h₂ =>
    (closed_valIU ops dops esem _ _ (fun _ _ => hm) inc rE (hI.toU hK) hS N l₁ l₂ size h₁ h₂).at (i := ()) trivial

theorem all_optFlag {l : List (Term × Term)} (sl : FieldsV E l) :
    (l.map fun e => Term.tuple #[e.1, e.2]).all (fun x => optFlag x) = Bool.true ↔
      ∀ e ∈ l, ∃ t, e.2 = .tuple #[t, boolAtom Bool.true] := by
  have := any_optFlag sl
  rw [← this]
  simp [List.all_eq_true, List.any_eq_false]

/-- `map_literal_intersection_open_closed/4` on value maps: the open literal first, the same at the call depths of a
family. -/
theorem open_closed_valIU (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {ι : Type} (J : ι → Prop)
    (dep : ι → Nat) (hJ : ∀ i, J i → K ≤ dep i) {ifun : Term} (inc : ∀ {a}, P a → R a) (rE : ∀ {a}, R a → E a) (hI : IFunIU P R den J dep ifun)
    {S : List (Term × Term)} (hS : Safe S) : ∀ N (l₁ l₂ : List (Term × Term)), l₁.length + l₂.length ≤ N →
      FieldsV P l₁ → FieldsV P l₂ →
      InterVU R den J (fun i => Elixir.Module.Types.Descr.«map_literal_intersection_open_closed/4» (D (dep i)) (fieldsTerm l₁)
        (fieldsTerm l₂) ifun (.map S)) (.atom "open") (.atom "closed") (.atom "closed") l₁ l₂ l₂ := by
  have tailCase : ∀ (l₁ l₂ : List (Term × Term)), FieldsV P l₁ → FieldsV P l₂ → (l₁ = [] ∨ l₂ = []) →
      InterVU R den J (fun i => Elixir.Module.Types.Descr.«map_literal_intersection_open_closed/4» (D (dep i)) (fieldsTerm l₁)
        (fieldsTerm l₂) ifun (.map S)) (.atom "open") (.atom "closed") (.atom "closed") l₁ l₂ l₂ := by
    intro l₁ l₂ h₁ h₂ empty
    have hb := fun i => all_list (D (dep i)) _ _ _ (fun x => optFlag x) _ (optional_list (E := P) (D (dep i)) _ _
      (Erlang.program.«Elixir.Module.Types.Descr:-map_literal_intersection_open_closed/4-fun-0-/1».pure (dep i))
      (fun o => o) open_closed_fun l₁ fun e me => (h₁.1 e me).2)
    cases b : (l₁.map fun e => Term.tuple #[e.1, e.2]).all (fun x => optFlag x)
    · right
      refine ⟨?_, ?_⟩
      · have : (l₁.map fun e => Term.tuple #[e.1, e.2]).any (fun x => !optFlag x) = Bool.true := by
          simpa [List.all_eq_true, List.any_eq_true] using b
        obtain ⟨e, me, t, s, he, ek⟩ := any_required h₁ this
        have : l₂ = [] := by rcases empty with rfl | h; simp at me; exact h
        subst this
        refine ⟨s, fun o ⟨g₁, g₂⟩ => fsem_required (den := den) (tag := "open") h₁ me he ek ?_⟩
        rw [fsem_nil] at g₂
        rcases g₂ with h | h
        · exact absurd h (by decide)
        · rwa [h] at g₁
      · rw [b] at hb
        intro i hi; dsimp only; unfold Elixir.Module.Types.Descr.«map_literal_intersection_open_closed/4»
        rcases empty with rfl | rfl
        · cases l₂ <;> simp [fieldsTerm] at hb ⊢ <;> simp [hb i]
        · cases l₁ <;> simp [fieldsTerm] at hb ⊢ <;> simp [hb i]
    · left
      have opt := (all_optFlag h₁).mp b
      refine ⟨l₂, ?_, FieldsV.mono (fun _ => inc) h₂, fun e me => ⟨e, me, rfl⟩, fun s o => ?_⟩
      · rw [b] at hb
        intro i hi; dsimp only; unfold Elixir.Module.Types.Descr.«map_literal_intersection_open_closed/4»
        rcases empty with rfl | rfl
        · cases l₂ <;> simp [fieldsTerm] at hb ⊢ <;> simp [hb i]
        · cases l₁ <;> simp [fieldsTerm] at hb ⊢ <;> simp [hb i]
      · refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
        rcases empty with rfl | rfl
        · exact fsem_nil.mpr (Or.inl rfl)
        · rw [fsem_nil] at h
          rcases h with h | h
          · exact absurd h (by decide)
          · rw [h]; exact fsem_optional opt s
  intro N
  induction N with
  | zero =>
    intro l₁ l₂ size h₁ h₂
    exact tailCase l₁ l₂ h₁ h₂ (Or.inl (List.eq_nil_of_length_eq_zero (by omega)))
  | succ N ih =>
    intro l₁ l₂ size h₁ h₂
    match l₁, l₂ with
    | [], l₂ => exact tailCase [] l₂ h₁ h₂ (Or.inl rfl)
    | x :: xs, [] => exact tailCase (x :: xs) [] h₁ h₂ (Or.inr rfl)
    | (k₁, v₁) :: xs, (k₂, v₂) :: ys =>
      obtain ⟨a, rfl⟩ := (h₁.1 _ List.mem_cons_self).1
      obtain ⟨b, rfl⟩ := (h₂.1 _ List.mem_cons_self).1
      obtain ⟨t₁, o₁, rfl, f₁⟩ := (h₁.1 _ List.mem_cons_self).2
      obtain ⟨t₂, o₂, rfl, f₂⟩ := (h₂.1 _ List.mem_cons_self).2
      have sx := fieldsV_tail h₁
      have sy := fieldsV_tail h₂
      have hx := fieldsV_head h₁
      have hy := fieldsV_head h₂
      simp only [List.length_cons] at size
      rcases cmp : Term.compare (Term.fuel (.atom a) (.atom b)) (.atom a) (.atom b)
      · have above : ∀ e ∈ (Term.atom b, Term.tuple #[t₂, boolAtom o₂]) :: ys, Term.compare (Term.fuel (.atom a) e.1) (.atom a) e.1 = .lt := by
          intro e me
          rcases List.mem_cons.mp me with rfl | me
          · exact cmp
          · exact cmp_lt_trans cmp (hy e me)
        have absent₂ := lookup_above above
        cases o₁
        · right
          refine ⟨⟨a, fun o ⟨g₁, g₂⟩ => ?_⟩, ?_⟩
          · rw [fsem_none absent₂] at g₂
            rw [fsem_cons_self, fieldSem_mk] at g₁
            rcases g₁ with ⟨-, h⟩ | ⟨x, hx, -⟩
            · cases h
            · simp [hx] at g₂
          · intro i hi; dsimp only; unfold Elixir.Module.Types.Descr.«map_literal_intersection_open_closed/4»
            simp [fieldsTerm, Erlang.erlang.«</2», cmp, boolAtom, isMember]
        · rcases ih xs _ (by simp; omega) sx h₂ with ⟨l, run, sl, keys, sem⟩ | ⟨disj, run⟩
          · left
            refine ⟨l, ?_, sl, fun e me => ?_, fun s o => ?_⟩
            · intro i hi; dsimp only; unfold Elixir.Module.Types.Descr.«map_literal_intersection_open_closed/4»
              simpa [fieldsTerm, Lynx.Except.guard, Erlang.erlang.«</2», cmp, boolAtom, isMember] using run i hi
            · obtain ⟨e', me', ee⟩ := keys e me
              exact ⟨e', by simp [me'], ee⟩
            · by_cases e : a = s
              · subst e
                rw [sem, fsem_cons_self, fsem_none (lookup_above hx), fsem_none absent₂, fieldSem_mk]
                constructor
                · rintro ⟨-, h⟩; exact ⟨Or.inl ⟨by simpa using h, rfl⟩, h⟩
                · rintro ⟨-, h⟩; exact ⟨Or.inl rfl, h⟩
              · rw [sem, fsem_cons_ne e]
          · right
            refine ⟨disj_cons₁ h₁ above disj, ?_⟩
            intro i hi; dsimp only; unfold Elixir.Module.Types.Descr.«map_literal_intersection_open_closed/4»
            simpa [fieldsTerm, Lynx.Except.guard, Erlang.erlang.«</2», cmp, boolAtom, isMember] using run i hi
      · have ab : a = b := Std.compare_eq_iff_eq.mp (by rw [← atoms_cmp]; exact cmp)
        subst ab
        obtain ⟨c, bc, lc, semc, disp, emp, empSem⟩ := meet_runIU ops dops esem J dep hJ rE hI hS f₁ f₂
        have notLt : ¬(Term.compare (Term.fuel (.atom a) (.atom a)) (.atom a) (.atom a)).isLT = Bool.true := by simp
        have notGt : ¬(Term.compare (Term.fuel (.atom a) (.atom a)) (.atom a) (.atom a)).isGT = Bool.true := by simp
        by_cases thrown : (o₁ && o₂) = Bool.false ∧ bc = Bool.true
        · obtain ⟨o, rfl⟩ := thrown
          right
          refine ⟨⟨a, fun o' ⟨g₁, g₂⟩ => ?_⟩, ?_⟩
          · rw [fsem_cons_self] at g₁ g₂
            exact meet_field_empty semc o (empSem rfl) o' ⟨g₁, g₂⟩
          · intro i hi; dsimp only; unfold Elixir.Module.Types.Descr.«map_literal_intersection_open_closed/4»
            cases o₁ <;> cases o₂ <;> simp at o <;>
              simp [fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», boolAtom,
                isMember, Lynx.Except.andAlso, disp i hi, emp i hi]
        · rcases ih xs ys (by omega) sx sy with ⟨l, run, sl, keys, sem⟩ | ⟨disj, run⟩
          · left
            refine ⟨(.atom a, .tuple #[c, boolAtom (o₁ && o₂)]) :: l, ?_, ?_, fun e me => ?_, fun s o => ?_⟩
            · intro i hi; dsimp only; unfold Elixir.Module.Types.Descr.«map_literal_intersection_open_closed/4»
              simp only [fieldsTerm] at run
              cases o₁ <;> cases o₂ <;> cases bc <;> simp at thrown <;>
                simp [fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», boolAtom,
                  isMember, Lynx.Except.andAlso, disp i hi, emp i hi, run i hi]
            · refine fieldsV_cons ⟨a, rfl⟩ ⟨c, _, rfl, lc⟩ sl fun e me => ?_
              obtain ⟨e', me', ee⟩ := keys e me
              rw [ee]
              exact hy e' me'
            · rcases List.mem_cons.mp me with rfl | me
              · exact ⟨_, List.mem_cons_self, rfl⟩
              · obtain ⟨e', me', ee⟩ := keys e me
                exact ⟨e', by simp [me'], ee⟩
            · by_cases e : a = s
              · subst e
                rw [fsem_cons_self, fsem_cons_self, fsem_cons_self]
                exact meet_field_sem semc o
              · rw [fsem_cons_ne e, fsem_cons_ne e, fsem_cons_ne e, sem]
          · right
            refine ⟨disj_both h₁ h₂ disj, ?_⟩
            intro i hi; dsimp only; unfold Elixir.Module.Types.Descr.«map_literal_intersection_open_closed/4»
            simp only [fieldsTerm] at run
            cases o₁ <;> cases o₂ <;> cases bc <;> simp at thrown <;>
              simp [fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», boolAtom,
                isMember, Lynx.Except.andAlso, disp i hi, emp i hi, run i hi]
      · have cmp' : Term.compare (Term.fuel (.atom b) (.atom a)) (.atom b) (.atom a) = .lt := Lynx.Term.compare_gt_iff_lt.mp cmp
        have above : ∀ e ∈ (Term.atom a, Term.tuple #[t₁, boolAtom o₁]) :: xs, Term.compare (Term.fuel (.atom b) e.1) (.atom b) e.1 = .lt := by
          intro e me
          rcases List.mem_cons.mp me with rfl | me
          · exact cmp'
          · exact cmp_lt_trans cmp' (hx e me)
        have absent₁ := lookup_above above
        rcases ih _ ys (by simp; omega) h₁ sy with ⟨l, run, sl, keys, sem⟩ | ⟨disj, run⟩
        · left
          refine ⟨(.atom b, .tuple #[t₂, boolAtom o₂]) :: l, ?_, ?_, fun e me => ?_, fun s o => ?_⟩
          · intro i hi; dsimp only; unfold Elixir.Module.Types.Descr.«map_literal_intersection_open_closed/4»
            simp [fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp] at run ⊢
            simp [run i hi]
          · refine fieldsV_cons ⟨b, rfl⟩ ⟨t₂, _, rfl, inc f₂⟩ sl fun e me => ?_
            obtain ⟨e', me', ee⟩ := keys e me
            rw [ee]
            exact hy e' me'
          · rcases List.mem_cons.mp me with rfl | me
            · exact ⟨_, by simp, rfl⟩
            · obtain ⟨e', me', ee⟩ := keys e me
              exact ⟨e', by simp [me'], ee⟩
          · by_cases e : b = s
            · subst e
              rw [fsem_cons_self, fsem_cons_self, fsem_none absent₁]
              exact ⟨fun h => ⟨Or.inl rfl, h⟩, fun h => h.2⟩
            · rw [fsem_cons_ne e, fsem_cons_ne e, sem]
        · right
          refine ⟨disj_cons₂ h₂ above disj, ?_⟩
          intro i hi; dsimp only; unfold Elixir.Module.Types.Descr.«map_literal_intersection_open_closed/4»
          simp [fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp] at run ⊢
          simp [run i hi]

/-- `map_literal_intersection_open_closed/4` on value maps: the open literal first. -/
theorem open_closed_valI (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {Kf m : Nat} (hK : Kf ≤ m) (hm : K ≤ m) {ifun : Term} (inc : ∀ {a}, P a → R a) (rE : ∀ {a}, R a → E a) (hI : IFunI P R den Kf ifun)
    {S : List (Term × Term)} (hS : Safe S) : ∀ N (l₁ l₂ : List (Term × Term)), l₁.length + l₂.length ≤ N →
      FieldsV P l₁ → FieldsV P l₂ →
      InterV R den (Elixir.Module.Types.Descr.«map_literal_intersection_open_closed/4» (D m) (fieldsTerm l₁)
        (fieldsTerm l₂) ifun (.map S)) (.atom "open") (.atom "closed") (.atom "closed") l₁ l₂ l₂ :=
  fun N l₁ l₂ size h₁ h₂ =>
    (open_closed_valIU ops dops esem _ _ (fun _ _ => hm) inc rE (hI.toU hK) hS N l₁ l₂ size h₁ h₂).at (i := ()) trivial

/-- Domains intersect kind by kind, dropping the kinds whose intersection is empty, the same at the call depths of
a family. -/
theorem domain_fields_valU (ops : ElemOk E K) (_dops : ElemDiff E K) (esem : ElemSound E K V den Safe)
    {ι : Type} (J : ι → Prop) (dep : ι → Nat) (hJ : ∀ i, J i → K ≤ dep i) (inc : ∀ {a}, P a → R a)
    (rE : ∀ {a}, R a → E a) (bi : ∀ {a b c}, P a → P b → (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) → R c)
    {S : List (Term × Term)} (hS : Safe S) : ∀ N (l₁ l₂ : List (Term × Term)), l₁.length + l₂.length ≤ N →
      DomsV P l₁ → DomsV P l₂ → ∃ l : List (Term × Term),
        (∀ i, J i → Elixir.Module.Types.Descr.«map_domain_intersection_fields/3» (D (dep i)) (fieldsTerm l₁) (fieldsTerm l₂) (.map S) =
          .ok (fieldsTerm l)) ∧ DomsV R l ∧ (∀ e ∈ l, ∃ e' ∈ l₁, e.1 = e'.1) ∧
        ∀ (s : String) v, (∃ T, mapLookup l (.atom s) = some T ∧ den T v) ↔
          (∃ T, mapLookup l₁ (.atom s) = some T ∧ den T v) ∧ (∃ T, mapLookup l₂ (.atom s) = some T ∧ den T v) := by
  intro N
  induction N with
  | zero =>
    intro l₁ l₂ size _ _
    have : l₁ = [] ∧ l₂ = [] := by constructor <;> (apply List.eq_nil_of_length_eq_zero; omega)
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨[], fun _ _ => by rw [Elixir.Module.Types.Descr.«map_domain_intersection_fields/3».eq_def]; simp [fieldsTerm, Term.list],
      ⟨by simp, by simp⟩, by simp, fun s v => by simp [mapLookup]⟩
  | succ N ih =>
    intro l₁ l₂ size d₁ d₂
    have tail : ∀ {x : Term × Term} {xs : List (Term × Term)}, DomsV P (x :: xs) → DomsV P xs :=
      fun d => ⟨fun e me => d.1 e (List.mem_cons_of_mem _ me), (List.pairwise_cons.mp d.2).2⟩
    match l₁, l₂ with
    | [], l₂ =>
      exact ⟨[], fun _ _ => by rw [Elixir.Module.Types.Descr.«map_domain_intersection_fields/3».eq_def]; cases l₂ <;> simp [fieldsTerm, Term.list],
        ⟨by simp, by simp⟩, by simp, fun s v => by simp [mapLookup]⟩
    | x :: xs, [] =>
      exact ⟨[], fun _ _ => by rw [Elixir.Module.Types.Descr.«map_domain_intersection_fields/3».eq_def]; simp [fieldsTerm, Term.list],
        ⟨by simp, by simp⟩, by simp, fun s v => by simp [mapLookup]⟩
    | (k₁, T₁) :: xs, (k₂, T₂) :: ys =>
      obtain ⟨⟨a, rfl, -⟩, E₁⟩ := d₁.1 _ List.mem_cons_self
      obtain ⟨⟨b, rfl, -⟩, E₂⟩ := d₂.1 _ List.mem_cons_self
      have h₁ := (List.pairwise_cons.mp d₁.2).1
      have h₂ := (List.pairwise_cons.mp d₂.2).1
      simp only [List.length_cons] at size
      -- lookups at a key below every key of a list find nothing
      have below : ∀ {c : String} {zs : List (Term × Term)}, (∀ z ∈ zs, Term.compare (Term.fuel (.atom c) z.1) (.atom c) z.1 = .lt) →
          ∀ T v, ¬(mapLookup zs (.atom c) = some T ∧ den T v) := fun hz T v ⟨h, _⟩ => by
        rw [lookup_above hz] at h; cases h
      rcases cmp : Term.compare (Term.fuel (.atom a) (.atom b)) (.atom a) (.atom b)
      · obtain ⟨l, run, dl, keys, sem⟩ := ih xs ((.atom b, T₂) :: ys) (by simp; omega) (tail d₁) d₂
        refine ⟨l, ?_, dl, fun e me => ?_, fun s v => ?_⟩
        · intro i hi; rw [Elixir.Module.Types.Descr.«map_domain_intersection_fields/3».eq_def, ← run i hi]
          simp [fieldsTerm, Term.list, Erlang.erlang.«</2», cmp]
        · obtain ⟨e', me', ee⟩ := keys e me; exact ⟨e', List.mem_cons_of_mem _ me', ee⟩
        · by_cases as : a = s
          · subst as
            have nb : ∀ z ∈ (Term.atom b, T₂) :: ys, Term.compare (Term.fuel (.atom a) z.1) (.atom a) z.1 = .lt := fun z mz => by
              rcases List.mem_cons.mp mz with rfl | mz
              · exact cmp
              · exact cmp_lt_trans cmp (h₂ z mz)
            rw [sem]
            constructor
            · rintro ⟨-, T, h, hv⟩; exact absurd ⟨h, hv⟩ (below nb T v)
            · rintro ⟨-, T, h, hv⟩; exact absurd ⟨h, hv⟩ (below nb T v)
          · have e₁ : mapLookup ((.atom a, T₁) :: xs) (.atom s) = mapLookup xs (.atom s) := by
              rw [lookup_cons_atom, ite_eq_right as]
            rw [e₁]; exact sem s v
      · have ab : a = b := Std.compare_eq_iff_eq.mp (by rw [← atoms_cmp]; exact cmp)
        subst ab
        obtain ⟨c, hc, inter⟩ := ops.inter (rE (inc E₁)) (rE (inc E₂))
        have semc := esem.inter (rE (inc E₁)) (rE (inc E₂)) (Nat.le_refl K) (inter K (Nat.le_refl K))
        obtain ⟨bc, empty⟩ := ops.empty hc S
        have semE : bc = Bool.true → ∀ v, ¬den c v := fun h => by subst h; exact esem.sound hc hS (Nat.le_refl K) (empty K (Nat.le_refl K))
        obtain ⟨l, run, dl, keys, sem⟩ := ih xs ys (by omega) (tail d₁) (tail d₂)
        have r := run
        simp only [fieldsTerm] at r
        have rest : ∀ z ∈ l, Term.compare (Term.fuel (.atom a) z.1) (.atom a) z.1 = .lt := fun z mz => by
          obtain ⟨e', me', ee⟩ := keys z mz; rw [ee]; exact h₁ e' me'
        cases bc
        · refine ⟨(.atom a, c) :: l, ?_, ⟨fun e me => ?_, List.pairwise_cons.mpr ⟨rest, dl.2⟩⟩, fun e me => ?_,
            fun s v => ?_⟩
          · intro i hi; rw [Elixir.Module.Types.Descr.«map_domain_intersection_fields/3».eq_def]
            simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2»,
              inter (dep i) (hJ i hi), empty (dep i) (hJ i hi), boolAtom, isMember, r i hi]
          · rcases List.mem_cons.mp me with rfl | me
            · exact ⟨(d₁.1 _ List.mem_cons_self).1.imp fun _ h => h, bi E₁ E₂ inter⟩
            · exact dl.1 e me
          · rcases List.mem_cons.mp me with rfl | me
            · exact ⟨_, List.mem_cons_self, rfl⟩
            · obtain ⟨e', me', ee⟩ := keys e me; exact ⟨e', List.mem_cons_of_mem _ me', ee⟩
          · by_cases as : a = s
            · subst as
              simp only [lookup_cons_atom]
              simp [semc]
            · have e₁ : mapLookup ((.atom a, T₁) :: xs) (.atom s) = mapLookup xs (.atom s) := by
                rw [lookup_cons_atom, ite_eq_right as]
              have e₂ : mapLookup ((.atom a, T₂) :: ys) (.atom s) = mapLookup ys (.atom s) := by
                rw [lookup_cons_atom, ite_eq_right as]
              have e₀ : mapLookup ((.atom a, c) :: l) (.atom s) = mapLookup l (.atom s) := by
                rw [lookup_cons_atom, ite_eq_right as]
              rw [e₀, e₁, e₂]; exact sem s v
        · refine ⟨l, ?_, dl, fun e me => ?_, fun s v => ?_⟩
          · intro i hi; rw [Elixir.Module.Types.Descr.«map_domain_intersection_fields/3».eq_def]
            simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2»,
              inter (dep i) (hJ i hi), empty (dep i) (hJ i hi), boolAtom, isMember, r i hi]
          · obtain ⟨e', me', ee⟩ := keys e me; exact ⟨e', List.mem_cons_of_mem _ me', ee⟩
          · by_cases as : a = s
            · subst as
              have l₁' : mapLookup ((.atom a, T₁) :: xs) (.atom a) = some T₁ := by simp [lookup_cons_atom]
              have l₂' : mapLookup ((.atom a, T₂) :: ys) (.atom a) = some T₂ := by simp [lookup_cons_atom]
              rw [l₁', l₂']
              constructor
              · rintro ⟨T, h, hv⟩; exact absurd ⟨h, hv⟩ (below rest T v)
              · rintro ⟨⟨_, e₁, hv₁⟩, ⟨_, e₂, hv₂⟩⟩
                cases e₁; cases e₂
                exact absurd ((semc v).mpr ⟨hv₁, hv₂⟩) (semE rfl v)
            · have e₁ : mapLookup ((.atom a, T₁) :: xs) (.atom s) = mapLookup xs (.atom s) := by
                rw [lookup_cons_atom, ite_eq_right as]
              have e₂ : mapLookup ((.atom a, T₂) :: ys) (.atom s) = mapLookup ys (.atom s) := by
                rw [lookup_cons_atom, ite_eq_right as]
              rw [e₁, e₂]; exact sem s v
      · have cmp' : Term.compare (Term.fuel (.atom b) (.atom a)) (.atom b) (.atom a) = .lt := Lynx.Term.compare_gt_iff_lt.mp cmp
        obtain ⟨l, run, dl, keys, sem⟩ := ih ((.atom a, T₁) :: xs) ys (by simp; omega) d₁ (tail d₂)
        refine ⟨l, ?_, dl, keys, fun s v => ?_⟩
        · intro i hi; have r := run i hi
          simp only [fieldsTerm] at r
          rw [Elixir.Module.Types.Descr.«map_domain_intersection_fields/3».eq_def]
          simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp]
          exact r
        · by_cases bs : b = s
          · subst bs
            have na : ∀ z ∈ (Term.atom a, T₁) :: xs, Term.compare (Term.fuel (.atom b) z.1) (.atom b) z.1 = .lt := fun z mz => by
              rcases List.mem_cons.mp mz with rfl | mz
              · exact cmp'
              · exact cmp_lt_trans cmp' (h₁ z mz)
            rw [sem]
            constructor
            · rintro ⟨⟨T, h, hv⟩, -⟩; exact absurd ⟨h, hv⟩ (below na T v)
            · rintro ⟨⟨T, h, hv⟩, -⟩; exact absurd ⟨h, hv⟩ (below na T v)
          · have e₂ : mapLookup ((.atom b, T₂) :: ys) (.atom s) = mapLookup ys (.atom s) := by
              rw [lookup_cons_atom, ite_eq_right bs]
            rw [e₂]; exact sem s v

theorem tagSem_closed' {kind : String} {o : Option V} : TagSem den (.atom "closed") kind o ↔ o = Option.none := by
  simp [TagSem]

/-- `map_domain_intersection/3` on tags of value maps: the tag allowing at keys of every kind what both allow, the
same at the call depths of a family. -/
theorem domain_inter_valU (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe)
    {ι : Type} (J : ι → Prop) (dep : ι → Nat) (hJ : ∀ i, J i → K ≤ dep i) (inc : ∀ {a}, P a → R a)
    (rE : ∀ {a}, R a → E a) (bi : ∀ {a b c}, P a → P b → (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) → R c)
    {S : List (Term × Term)} (hS : Safe S) {t₁ t₂ : Term} (g₁ : TagV P t₁) (g₂ : TagV P t₂) :
    ∃ tR, (∀ i, J i → Elixir.Module.Types.Descr.«map_domain_intersection/3» (D (dep i)) t₁ t₂ (.map S) = .ok tR) ∧ TagV R tR ∧
      ∀ (kind : String) o, TagSem den tR kind o ↔ TagSem den t₁ kind o ∧ TagSem den t₂ kind o := by
  have hnone := (sem_none ops dops esem).2
  have closedL : ∀ t, ∀ kind (o : Option V), TagSem den (.atom "closed") kind o ↔ TagSem den (.atom "closed") kind o ∧ TagSem den t kind o :=
    fun t kind o => ⟨fun h => ⟨h, by rw [tagSem_closed'.mp h]; exact tagSem_none _ _⟩, fun h => h.1⟩
  rcases g₁ with rfl | rfl | ⟨dl₁, rfl, d₁⟩
  · refine ⟨t₂, ?_, TagV.mono (fun _ h => inc h) g₂, fun kind o => ⟨fun h => ⟨Or.inl rfl, h⟩, fun h => h.2⟩⟩
    intro i hi
    rw [Elixir.Module.Types.Descr.«map_domain_intersection/3».eq_def]
    rcases g₂ with rfl | rfl | ⟨dl₂, rfl, _⟩ <;> simp [fieldsTerm_ne_atom]
  · exact ⟨_, fun _ _ => by rw [Elixir.Module.Types.Descr.«map_domain_intersection/3».eq_def]; simp, Or.inr (Or.inl rfl), closedL t₂⟩
  · rcases g₂ with rfl | rfl | ⟨dl₂, rfl, d₂⟩
    · exact ⟨_, fun _ _ => by rw [Elixir.Module.Types.Descr.«map_domain_intersection/3».eq_def]; simp [fieldsTerm_ne_atom],
        TagV.mono (fun _ h => inc h) (Or.inr (Or.inr ⟨dl₁, rfl, d₁⟩)), fun kind o => ⟨fun h => ⟨h, Or.inl rfl⟩, fun h => h.1⟩⟩
    · exact ⟨_, fun _ _ => by rw [Elixir.Module.Types.Descr.«map_domain_intersection/3».eq_def]; simp [fieldsTerm_ne_atom],
        Or.inr (Or.inl rfl), fun kind o => (closedL (fieldsTerm dl₁) kind o).trans And.comm⟩
    · obtain ⟨l, run, dl, -, sem⟩ := domain_fields_valU ops dops esem J dep hJ inc rE bi hS _ dl₁ dl₂ (Nat.le_refl _) d₁ d₂
      have step : ∀ i, J i → Elixir.Module.Types.Descr.«map_domain_intersection/3» (D (dep i)) (fieldsTerm dl₁) (fieldsTerm dl₂)
          (.map S) = (match fieldsTerm l with
            | .nil => Except.ok (Term.atom "closed")
            | t => Except.ok t) := by
        intro i hi
        have ne₁ := fieldsTerm_ne_atom dl₁
        have ne₂ := fieldsTerm_ne_atom dl₂
        have r := run
        generalize fieldsTerm dl₁ = T₁ at r ne₁
        generalize fieldsTerm dl₂ = T₂ at r ne₂
        rw [Elixir.Module.Types.Descr.«map_domain_intersection/3».eq_def]
        split
        · exact absurd rfl (ne₁ "closed")
        · exact absurd rfl (ne₂ "closed")
        · exact absurd rfl (ne₁ "open")
        · exact absurd rfl (ne₂ "open")
        · simp only [r i hi]
          cases fieldsTerm l <;> rfl
      have both : ∀ kind o, (TagSem den (fieldsTerm dl₁) kind o ∧ TagSem den (fieldsTerm dl₂) kind o) ↔
          (o = Option.none ∨ ∃ v T, o = some v ∧ mapLookup l (.atom kind) = some T ∧ den T v) := by
        intro kind o
        rw [tagSem_dom_iff hnone, tagSem_dom_iff hnone]
        rcases o with _ | v
        · simp
        · have := sem kind v
          simp only [reduceCtorEq, false_or, Option.some.injEq] at this ⊢
          simp only [exists_and_left, exists_eq_left'] at this ⊢
          exact this.symm
      cases l with
      | nil =>
        refine ⟨_, fun i hi => by rw [step i hi]; rfl, Or.inr (Or.inl rfl), fun kind o => ?_⟩
        rw [both, tagSem_closed']
        simp [mapLookup]
      | cons x xs =>
        refine ⟨_, fun i hi => by rw [step i hi]; simp [fieldsTerm, Term.list], Or.inr (Or.inr ⟨x :: xs, rfl, dl⟩), fun kind o => ?_⟩
        rw [both, tagSem_dom_iff hnone]

/-- `map_domain_intersection/3` on tags of value maps: the tag allowing at keys of every kind what both allow. -/
theorem domain_inter_val (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {m : Nat} (hm : K ≤ m)
    {S : List (Term × Term)} (hS : Safe S) {t₁ t₂ : Term} (g₁ : TagV E t₁) (g₂ : TagV E t₂) :
    ∃ tR, Elixir.Module.Types.Descr.«map_domain_intersection/3» (D m) t₁ t₂ (.map S) = .ok tR ∧ TagV E tR ∧
      ∀ (kind : String) o, TagSem den tR kind o ↔ TagSem den t₁ kind o ∧ TagSem den t₂ kind o :=
  let ⟨tR, run, rest⟩ := domain_inter_valU ops dops esem (fun _ : Unit => True) (fun _ => m) (fun _ _ => hm) id id ops.bi hS g₁ g₂
  ⟨tR, run () trivial, rest⟩

def mergeFunV (ifun : Term) (S : List (Term × Term)) : Term :=
  .function false "Elixir.Module.Types.Descr" "-map_literal_intersection/6-fun-0-" 3 #[ifun, .map S]

/-- The merge function of open literals meets fields, throwing `:empty` on required empty meets, the same at the call
depths of a family. -/
theorem merge_fun_valIU (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {ι : Type} (J : ι → Prop) (dep : ι → Nat) (hJ : ∀ i, J i → K ≤ dep i)
    {ifun : Term} (_inc : ∀ {a}, P a → R a) (rE : ∀ {a}, R a → E a) (hI : IFunIU P R den J dep ifun) {S : List (Term × Term)}
    (hS : Safe S) (key : Term) {t₁ t₂ : Term} (f₁ : P t₁) (f₂ : P t₂) (o₁ o₂ : Bool) :
    ∃ c, R c ∧ (∀ x, den c x ↔ den t₁ x ∧ den t₂ x) ∧
      ((∀ i, J i → Elixir.Module.Types.Descr.«-map_literal_intersection/6-fun-0-/5» (D (dep i)) ifun (.map S) key
          (.tuple #[t₁, boolAtom o₁]) (.tuple #[t₂, boolAtom o₂]) = .ok (.tuple #[c, boolAtom (o₁ && o₂)])) ∨
       (((o₁ && o₂) = Bool.false ∧ ∀ x, ¬den c x) ∧
        ∀ i, J i → Elixir.Module.Types.Descr.«-map_literal_intersection/6-fun-0-/5» (D (dep i)) ifun (.map S) key
          (.tuple #[t₁, boolAtom o₁]) (.tuple #[t₂, boolAtom o₂]) = .error (Exception.throw (.atom "empty")))) := by
  obtain ⟨c, bc, lc, semc, disp, emp, empSem⟩ := meet_runIU ops dops esem J dep hJ rE hI hS f₁ f₂
  refine ⟨c, lc, semc, ?_⟩
  by_cases thrown : (o₁ && o₂) = Bool.false ∧ bc = Bool.true
  · obtain ⟨o, rfl⟩ := thrown
    right
    refine ⟨⟨o, empSem rfl⟩, ?_⟩
    intro i hi; unfold Elixir.Module.Types.Descr.«-map_literal_intersection/6-fun-0-/5»
    cases o₁ <;> cases o₂ <;> simp at o <;>
      simp [boolAtom, Lynx.Except.andAlso, disp i hi, emp i hi, isMember]
  · left
    intro i hi; unfold Elixir.Module.Types.Descr.«-map_literal_intersection/6-fun-0-/5»
    cases o₁ <;> cases o₂ <;> cases bc <;> simp at thrown <;>
      simp [boolAtom, Lynx.Except.andAlso, disp i hi, emp i hi, isMember]

/-- `orddict:merge/3` of open literals on value maps, the same at the call depths of a family. -/
theorem merge_valIU (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {ι : Type} (J : ι → Prop) (dep : ι → Nat) (hJ : ∀ i, J i → K ≤ dep i)
    {ifun : Term} (inc : ∀ {a}, P a → R a) (rE : ∀ {a}, R a → E a) (hI : IFunIU P R den J dep ifun) {S : List (Term × Term)}
    (hS : Safe S) : ∀ N (l₁ l₂ : List (Term × Term)), l₁.length + l₂.length ≤ N → FieldsV P l₁ → FieldsV P l₂ →
      InterVU R den J (fun i => Erlang.orddict.«merge/3» (D (dep i + 1)) (mergeFunV ifun S) (fieldsTerm l₁) (fieldsTerm l₂))
        (Term.atom "open") (Term.atom "open") (Term.atom "open") l₁ l₂ (l₁ ++ l₂) := by
  intro N
  induction N with
  | zero =>
    intro l₁ l₂ size h₁ h₂
    have : l₁ = [] ∧ l₂ = [] := by constructor <;> (apply List.eq_nil_of_length_eq_zero; omega)
    obtain ⟨rfl, rfl⟩ := this
    left
    refine ⟨[], ?_, FieldsV.mono (fun _ => inc) h₁, by simp, fun s o => by simp [fsem_nil]⟩
    intro i hi; unfold Erlang.orddict.«merge/3»
    simp [fieldsTerm, mergeFunV, Erlang.erlang.«is_function/2»]
  | succ N ih =>
    intro l₁ l₂ size h₁ h₂
    match l₁, l₂ with
    | [], l₂ =>
      left
      refine ⟨l₂, ?_, FieldsV.mono (fun _ => inc) h₂, fun e me => ⟨e, by simp [me], rfl⟩, fun s o => by simp [fsem_nil]⟩
      intro i hi; unfold Erlang.orddict.«merge/3»
      cases l₂ <;> simp [fieldsTerm, mergeFunV, Erlang.erlang.«is_function/2»]
    | x :: xs, [] =>
      left
      refine ⟨x :: xs, ?_, FieldsV.mono (fun _ => inc) h₁, fun e me => ⟨e, by simp at me ⊢; exact me, rfl⟩, fun s o => by simp [fsem_nil]⟩
      intro i hi; unfold Erlang.orddict.«merge/3»
      simp [fieldsTerm, mergeFunV, Erlang.erlang.«is_function/2»]
    | (k₁, v₁) :: xs, (k₂, v₂) :: ys =>
      obtain ⟨a, rfl⟩ := (h₁.1 _ List.mem_cons_self).1
      obtain ⟨b, rfl⟩ := (h₂.1 _ List.mem_cons_self).1
      obtain ⟨t₁, o₁, rfl, f₁⟩ := (h₁.1 _ List.mem_cons_self).2
      obtain ⟨t₂, o₂, rfl, f₂⟩ := (h₂.1 _ List.mem_cons_self).2
      have sx := fieldsV_tail h₁
      have sy := fieldsV_tail h₂
      have hx := fieldsV_head h₁
      have hy := fieldsV_head h₂
      simp only [List.length_cons] at size
      rcases cmp : Term.compare (Term.fuel (.atom a) (.atom b)) (.atom a) (.atom b)
      · have above : ∀ e ∈ (Term.atom b, Term.tuple #[t₂, boolAtom o₂]) :: ys, Term.compare (Term.fuel (.atom a) e.1) (.atom a) e.1 = .lt := by
          intro e me
          rcases List.mem_cons.mp me with rfl | me
          · exact cmp
          · exact cmp_lt_trans cmp (hy e me)
        rcases ih xs _ (by simp; omega) sx h₂ with ⟨l, run, sl, keys, sem⟩ | ⟨disj, run⟩
        · left
          refine ⟨(.atom a, .tuple #[t₁, boolAtom o₁]) :: l, ?_, ?_, fun e me => ?_, fun s o => ?_⟩
          · intro i hi; unfold Erlang.orddict.«merge/3»
            simp [fieldsTerm, Erlang.erlang.«</2», cmp] at run ⊢
            simp [run i hi]
          · refine fieldsV_cons ⟨a, rfl⟩ ⟨t₁, _, rfl, inc f₁⟩ sl fun e me => ?_
            obtain ⟨e', me', ee⟩ := keys e me
            rw [ee]
            rcases List.mem_append.mp me' with m' | m'
            · exact hx e' m'
            · exact above e' m'
          · rcases List.mem_cons.mp me with rfl | me
            · exact ⟨_, by simp, rfl⟩
            · obtain ⟨e', me', ee⟩ := keys e me
              exact ⟨e', by rcases List.mem_append.mp me' with h | h <;> simp [h], ee⟩
          · by_cases e : a = s
            · subst e
              rw [fsem_cons_self, fsem_cons_self, fsem_none (lookup_above above)]
              exact ⟨fun h => ⟨h, Or.inl rfl⟩, fun h => h.1⟩
            · rw [fsem_cons_ne e, fsem_cons_ne e, sem]
        · right
          refine ⟨disj_cons₁ h₁ above disj, ?_⟩
          intro i hi; unfold Erlang.orddict.«merge/3»
          simp [fieldsTerm, Erlang.erlang.«</2», cmp] at run ⊢
          simp [run i hi]
      · have ab : a = b := Std.compare_eq_iff_eq.mp (by rw [← atoms_cmp]; exact cmp)
        subst ab
        obtain ⟨c, lc, semc, lam | ⟨thrown, lam⟩⟩ := merge_fun_valIU ops dops esem J dep hJ inc rE hI hS (.atom a) f₁ f₂ o₁ o₂
        · rcases ih xs ys (by omega) sx sy with ⟨l, run, sl, keys, sem⟩ | ⟨disj, run⟩
          · left
            refine ⟨(.atom a, .tuple #[c, boolAtom (o₁ && o₂)]) :: l, ?_, ?_, fun e me => ?_, fun s o => ?_⟩
            · intro i hi; unfold Erlang.orddict.«merge/3»
              simp [fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», mergeFunV,
                Erlang.program.«Elixir.Module.Types.Descr:-map_literal_intersection/6-fun-0-/3».pure] at run ⊢
              simp [lam i hi, run i hi]
            · refine fieldsV_cons ⟨a, rfl⟩ ⟨c, _, rfl, lc⟩ sl fun e me => ?_
              obtain ⟨e', me', ee⟩ := keys e me
              rw [ee]
              rcases List.mem_append.mp me' with m' | m'
              · exact hx e' m'
              · exact hy e' m'
            · rcases List.mem_cons.mp me with rfl | me
              · exact ⟨_, List.mem_cons_self, rfl⟩
              · obtain ⟨e', me', ee⟩ := keys e me
                exact ⟨e', by rcases List.mem_append.mp me' with h | h <;> simp [h], ee⟩
            · by_cases e : a = s
              · subst e
                rw [fsem_cons_self, fsem_cons_self, fsem_cons_self]
                exact meet_field_sem semc o
              · rw [fsem_cons_ne e, fsem_cons_ne e, fsem_cons_ne e, sem]
          · right
            refine ⟨disj_both h₁ h₂ disj, ?_⟩
            intro i hi; unfold Erlang.orddict.«merge/3»
            simp [fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», mergeFunV,
              Erlang.program.«Elixir.Module.Types.Descr:-map_literal_intersection/6-fun-0-/3».pure] at run ⊢
            simp [lam i hi, run i hi]
        · right
          refine ⟨⟨a, fun o' ⟨g₁, g₂⟩ => ?_⟩, ?_⟩
          · rw [fsem_cons_self] at g₁ g₂
            exact meet_field_empty semc thrown.1 thrown.2 o' ⟨g₁, g₂⟩
          · intro i hi; unfold Erlang.orddict.«merge/3»
            simp [fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», mergeFunV,
              Erlang.program.«Elixir.Module.Types.Descr:-map_literal_intersection/6-fun-0-/3».pure]
            simp [lam i hi]
      · have cmp' : Term.compare (Term.fuel (.atom b) (.atom a)) (.atom b) (.atom a) = .lt := Lynx.Term.compare_gt_iff_lt.mp cmp
        have above : ∀ e ∈ (Term.atom a, Term.tuple #[t₁, boolAtom o₁]) :: xs, Term.compare (Term.fuel (.atom b) e.1) (.atom b) e.1 = .lt := by
          intro e me
          rcases List.mem_cons.mp me with rfl | me
          · exact cmp'
          · exact cmp_lt_trans cmp' (hx e me)
        rcases ih _ ys (by simp; omega) h₁ sy with ⟨l, run, sl, keys, sem⟩ | ⟨disj, run⟩
        · left
          refine ⟨(.atom b, .tuple #[t₂, boolAtom o₂]) :: l, ?_, ?_, fun e me => ?_, fun s o => ?_⟩
          · intro i hi; unfold Erlang.orddict.«merge/3»
            simp [fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp] at run ⊢
            simp [run i hi]
          · refine fieldsV_cons ⟨b, rfl⟩ ⟨t₂, _, rfl, inc f₂⟩ sl fun e me => ?_
            obtain ⟨e', me', ee⟩ := keys e me
            rw [ee]
            rcases List.mem_append.mp me' with m' | m'
            · exact above e' m'
            · exact hy e' m'
          · rcases List.mem_cons.mp me with rfl | me
            · exact ⟨_, by simp, rfl⟩
            · obtain ⟨e', me', ee⟩ := keys e me
              exact ⟨e', by simp only [List.mem_append, List.mem_cons] at me'; rcases me' with (h | h) | h <;> simp [h], ee⟩
          · by_cases e : b = s
            · subst e
              rw [fsem_cons_self, fsem_cons_self, fsem_none (lookup_above above)]
              exact ⟨fun h => ⟨Or.inl rfl, h⟩, fun h => h.2⟩
            · rw [fsem_cons_ne e, fsem_cons_ne e, sem]
        · right
          refine ⟨disj_cons₂ h₂ above disj, ?_⟩
          intro i hi; unfold Erlang.orddict.«merge/3»
          simp [fieldsTerm, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp] at run ⊢
          simp [run i hi]

/-- `orddict:merge/3` of open literals on value maps. -/
theorem merge_valI (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {Kf n : Nat} (hK : Kf ≤ n) (hn : K ≤ n) {ifun : Term} (inc : ∀ {a}, P a → R a) (rE : ∀ {a}, R a → E a) (hI : IFunI P R den Kf ifun) {S : List (Term × Term)}
    (hS : Safe S) : ∀ N (l₁ l₂ : List (Term × Term)), l₁.length + l₂.length ≤ N → FieldsV P l₁ → FieldsV P l₂ →
      InterV R den (Erlang.orddict.«merge/3» (D (n + 1)) (mergeFunV ifun S) (fieldsTerm l₁) (fieldsTerm l₂))
        (Term.atom "open") (Term.atom "open") (Term.atom "open") l₁ l₂ (l₁ ++ l₂) :=
  fun N l₁ l₂ size h₁ h₂ =>
    (merge_valIU ops dops esem _ _ (fun _ _ => hn) inc rE (hI.toU hK) hS N l₁ l₂ size h₁ h₂).at (i := ()) trivial

def mergeFunV₁ (ifun : Term) (S : List (Term × Term)) : Term :=
  .function false "Elixir.Module.Types.Descr" "-map_literal_intersection/6-fun-1-" 3 #[ifun, .map S]

theorem merge_fun₁_call (n : Nat) (ifun : Term) (S : List (Term × Term)) (k v₁ v₂ : Term) :
    Lynx.Dispatcher.pure (D (n + 1)) (mergeFunV₁ ifun S) #[k, v₁, v₂] =
      Elixir.Module.Types.Descr.«-map_literal_intersection/6-fun-0-/5» (D n) ifun (.map S) k v₁ v₂ := by
  simp [mergeFunV₁, Erlang.program.«Elixir.Module.Types.Descr:-map_literal_intersection/6-fun-1-/3».pure,
    merge_fun₁_eq]

/-- `fields_merge_with_defaults/5` on value maps: the fields of each literal meet the field of the other, or its
default field when absent, so the result allows at atom keys what both literals allow, the same at the call depths of
a family. -/
theorem merge_defaults_valIU (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {ι : Type} (J : ι → Prop) (dep : ι → Nat) (hJ : ∀ i, J i → K ≤ dep i)
    {ifun : Term} (inc : ∀ {a}, P a → R a) (rE : ∀ {a}, R a → E a) (pT : P (.atom "term")) (pN : P (.map [])) (hI : IFunIU P R den J dep ifun)
    {S : List (Term × Term)} (hS : Safe S) {t₁ t₂ tR : Term} (g₁ : TagV P t₁) (g₂ : TagV P t₂)
    (htag : ∀ o, TagSem den tR "atom" o ↔ TagSem den t₁ "atom" o ∧ TagSem den t₂ "atom" o) :
    ∀ N (l₁ l₂ : List (Term × Term)), l₁.length + l₂.length ≤ N → FieldsV P l₁ → FieldsV P l₂ →
      InterVU R den J (fun i => Elixir.Module.Types.Descr.«fields_merge_with_defaults/5» (D (dep i + 1)) (fieldsTerm l₁) (tagField t₁)
        (fieldsTerm l₂) (tagField t₂) (mergeFunV₁ ifun S)) t₁ t₂ tR l₁ l₂ (l₁ ++ l₂) := by
  have df₁ : tagField t₁ = .tuple #[tagType t₁ "atom", boolAtom Bool.true] := rfl
  have df₂ : tagField t₂ = .tuple #[tagType t₂ "atom", boolAtom Bool.true] := rfl
  have E₁ := tagType_valueP pT pN g₁ "atom"
  have E₂ := tagType_valueP pT pN g₂ "atom"
  have dsem₁ : ∀ {l : List (Term × Term)} {s : String}, mapLookup l (.atom s) = Option.none → ∀ o,
      FSem den t₁ l s o ↔ FieldSem den (.tuple #[tagType t₁ "atom", boolAtom Bool.true]) o := fun h o => by
    rw [← df₁, fieldSem_tagV ops dops esem (TagV.mono (fun _ h => rE (inc h)) g₁)]; simp only [FSem, h]
  have dsem₂ : ∀ {l : List (Term × Term)} {s : String}, mapLookup l (.atom s) = Option.none → ∀ o,
      FSem den t₂ l s o ↔ FieldSem den (.tuple #[tagType t₂ "atom", boolAtom Bool.true]) o := fun h o => by
    rw [← df₂, fieldSem_tagV ops dops esem (TagV.mono (fun _ h => rE (inc h)) g₂)]; simp only [FSem, h]
  -- a key of the first literal only, meeting the default field of the second
  have stepL : ∀ (a : String) (u₁ : Term) (p₁ : Bool) (xs l₂ : List (Term × Term)),
      P u₁ → FieldsV P ((.atom a, .tuple #[u₁, boolAtom p₁]) :: xs) → FieldsV P l₂ →
      (∀ e ∈ l₂, Term.compare (Term.fuel (.atom a) e.1) (.atom a) e.1 = .lt) →
      InterVU R den J (fun i => Elixir.Module.Types.Descr.«fields_merge_with_defaults/5» (D (dep i + 1)) (fieldsTerm xs) (tagField t₁)
        (fieldsTerm l₂) (tagField t₂) (mergeFunV₁ ifun S)) t₁ t₂ tR xs l₂ (xs ++ l₂) →
      InterVU R den J (fun i => Elixir.Module.Types.Descr.«-map_literal_intersection/6-fun-0-/5» (D (dep i)) ifun (.map S) (.atom a)
          (.tuple #[u₁, boolAtom p₁]) (tagField t₂) >>= fun c =>
        Elixir.Module.Types.Descr.«fields_merge_with_defaults/5» (D (dep i + 1)) (fieldsTerm xs) (tagField t₁)
          (fieldsTerm l₂) (tagField t₂) (mergeFunV₁ ifun S) >>= fun t => pure (Term.cons (.tuple #[.atom a, c]) t))
        t₁ t₂ tR ((Term.atom a, Term.tuple #[u₁, boolAtom p₁]) :: xs) l₂ (((Term.atom a, Term.tuple #[u₁, boolAtom p₁]) :: xs) ++ l₂) := by
    intro a u₁ p₁ xs l₂ f₁ h₁ h₂ above ih
    obtain ⟨c, lc, semc, lam | ⟨thrown, lam⟩⟩ := merge_fun_valIU ops dops esem J dep hJ inc rE hI hS (.atom a) f₁ E₂ p₁ Bool.true <;>
      rw [← df₂] at lam
    · rcases ih with ⟨l, run, sl, keys, sem⟩ | ⟨disj, run⟩
      · left
        refine ⟨(.atom a, .tuple #[c, boolAtom (p₁ && Bool.true)]) :: l, fun i hi => by simp [lam i hi, run i hi, fieldsTerm_cons], ?_,
          fun e me => ?_, fun s o => ?_⟩
        · refine fieldsV_cons ⟨a, rfl⟩ ⟨c, _, rfl, lc⟩ sl fun e me => ?_
          obtain ⟨e', me', ee⟩ := keys e me
          rw [ee]
          rcases List.mem_append.mp me' with m' | m'
          · exact fieldsV_head h₁ e' m'
          · exact above e' m'
        · rcases List.mem_cons.mp me with rfl | me
          · exact ⟨_, List.mem_cons_self, rfl⟩
          · obtain ⟨e', me', ee⟩ := keys e me
            exact ⟨e', List.mem_cons_of_mem _ me', ee⟩
        · by_cases e : a = s
          · subst e
            rw [fsem_cons_self, fsem_cons_self, dsem₂ (lookup_above above)]
            exact meet_field_sem semc o
          · rw [fsem_cons_ne e, fsem_cons_ne e, sem]
      · right
        exact ⟨disj_cons₁ h₁ above disj, fun i hi => by simp [lam i hi, run i hi]⟩
    · right
      refine ⟨⟨a, fun o ⟨g₁', g₂'⟩ => meet_field_empty semc thrown.1 thrown.2 o
        ⟨(fsem_cons_self _ _ _ _ _).mp g₁', (dsem₂ (lookup_above above) o).mp g₂'⟩⟩, fun i hi => by simp [lam i hi]⟩
  -- a key of the second literal only, meeting the default field of the first
  have stepR : ∀ (b : String) (u₂ : Term) (p₂ : Bool) (l₁ ys : List (Term × Term)),
      P u₂ → FieldsV P l₁ → FieldsV P ((.atom b, .tuple #[u₂, boolAtom p₂]) :: ys) →
      (∀ e ∈ l₁, Term.compare (Term.fuel (.atom b) e.1) (.atom b) e.1 = .lt) →
      InterVU R den J (fun i => Elixir.Module.Types.Descr.«fields_merge_with_defaults/5» (D (dep i + 1)) (fieldsTerm l₁) (tagField t₁)
        (fieldsTerm ys) (tagField t₂) (mergeFunV₁ ifun S)) t₁ t₂ tR l₁ ys (l₁ ++ ys) →
      InterVU R den J (fun i => Elixir.Module.Types.Descr.«-map_literal_intersection/6-fun-0-/5» (D (dep i)) ifun (.map S) (.atom b)
          (tagField t₁) (.tuple #[u₂, boolAtom p₂]) >>= fun c =>
        Elixir.Module.Types.Descr.«fields_merge_with_defaults/5» (D (dep i + 1)) (fieldsTerm l₁) (tagField t₁)
          (fieldsTerm ys) (tagField t₂) (mergeFunV₁ ifun S) >>= fun t => pure (Term.cons (.tuple #[.atom b, c]) t))
        t₁ t₂ tR l₁ ((Term.atom b, Term.tuple #[u₂, boolAtom p₂]) :: ys) (l₁ ++ (Term.atom b, Term.tuple #[u₂, boolAtom p₂]) :: ys) := by
    intro b u₂ p₂ l₁ ys f₂ h₁ h₂ above ih
    obtain ⟨c, lc, semc, lam | ⟨thrown, lam⟩⟩ := merge_fun_valIU ops dops esem J dep hJ inc rE hI hS (.atom b) E₁ f₂ Bool.true p₂ <;>
      rw [← df₁] at lam
    · rcases ih with ⟨l, run, sl, keys, sem⟩ | ⟨disj, run⟩
      · left
        refine ⟨(.atom b, .tuple #[c, boolAtom (Bool.true && p₂)]) :: l, fun i hi => by simp [lam i hi, run i hi, fieldsTerm_cons], ?_,
          fun e me => ?_, fun s o => ?_⟩
        · refine fieldsV_cons ⟨b, rfl⟩ ⟨c, _, rfl, lc⟩ sl fun e me => ?_
          obtain ⟨e', me', ee⟩ := keys e me
          rw [ee]
          rcases List.mem_append.mp me' with m' | m'
          · exact above e' m'
          · exact fieldsV_head h₂ e' m'
        · rcases List.mem_cons.mp me with rfl | me
          · exact ⟨(.atom b, .tuple #[u₂, boolAtom p₂]), by simp, rfl⟩
          · obtain ⟨e', me', ee⟩ := keys e me
            exact ⟨e', by rcases List.mem_append.mp me' with h | h <;> simp [h], ee⟩
        · by_cases e : b = s
          · subst e
            rw [fsem_cons_self, fsem_cons_self, dsem₁ (lookup_above above)]
            exact meet_field_sem semc o
          · rw [fsem_cons_ne e, fsem_cons_ne e, sem]
      · right
        exact ⟨disj_cons₂ h₂ above disj, fun i hi => by simp [lam i hi, run i hi]⟩
    · right
      refine ⟨⟨b, fun o ⟨g₁', g₂'⟩ => meet_field_empty semc thrown.1 thrown.2 o
        ⟨(dsem₁ (lookup_above above) o).mp g₁', (fsem_cons_self _ _ _ _ _).mp g₂'⟩⟩, fun i hi => by simp [lam i hi]⟩
  have lk : ∀ s : String, mapLookup ([] : List (Term × Term)) (.atom s) = Option.none := fun s => by simp [mapLookup]
  intro N
  induction N with
  | zero =>
    intro l₁ l₂ size _ _
    have : l₁ = [] ∧ l₂ = [] := by constructor <;> (apply List.eq_nil_of_length_eq_zero; omega)
    obtain ⟨rfl, rfl⟩ := this
    left
    refine ⟨[], ?_, ⟨by simp, by simp⟩, by simp, fun s o => by simp only [FSem, lk]; exact htag o⟩
    intro i hi; dsimp only; rw [Elixir.Module.Types.Descr.«fields_merge_with_defaults/5».eq_def]; simp [fieldsTerm, Term.list]
  | succ N ih =>
    intro l₁ l₂ size h₁ h₂
    match l₁, l₂ with
    | [], [] =>
      left
      refine ⟨[], ?_, ⟨by simp, by simp⟩, by simp, fun s o => by simp only [FSem, lk]; exact htag o⟩
      intro i hi; dsimp only; rw [Elixir.Module.Types.Descr.«fields_merge_with_defaults/5».eq_def]; simp [fieldsTerm, Term.list]
    | [], (k₂, v₂) :: ys =>
      obtain ⟨b, rfl⟩ := (h₂.1 _ List.mem_cons_self).1
      obtain ⟨u₂, p₂, rfl, f₂⟩ := (h₂.1 _ List.mem_cons_self).2
      have r := stepR b u₂ p₂ [] ys f₂ h₁ h₂ (by simp) (ih [] ys (by simp at size ⊢; omega) h₁ (fieldsV_tail h₂))
      unfold Elixir.Module.Types.Descr.«fields_merge_with_defaults/5»
      simpa [fieldsTerm, Term.list, merge_fun₁_call] using r
    | (k₁, v₁) :: xs, [] =>
      obtain ⟨a, rfl⟩ := (h₁.1 _ List.mem_cons_self).1
      obtain ⟨u₁, p₁, rfl, f₁⟩ := (h₁.1 _ List.mem_cons_self).2
      have r := stepL a u₁ p₁ xs [] f₁ h₁ h₂ (by simp) (ih xs [] (by simp at size ⊢; omega) (fieldsV_tail h₁) h₂)
      unfold Elixir.Module.Types.Descr.«fields_merge_with_defaults/5»
      simpa [fieldsTerm, Term.list, merge_fun₁_call] using r
    | (k₁, v₁) :: xs, (k₂, v₂) :: ys =>
      obtain ⟨a, rfl⟩ := (h₁.1 _ List.mem_cons_self).1
      obtain ⟨b, rfl⟩ := (h₂.1 _ List.mem_cons_self).1
      obtain ⟨u₁, p₁, rfl, f₁⟩ := (h₁.1 _ List.mem_cons_self).2
      obtain ⟨u₂, p₂, rfl, f₂⟩ := (h₂.1 _ List.mem_cons_self).2
      have sx := fieldsV_tail h₁
      have sy := fieldsV_tail h₂
      simp only [List.length_cons] at size
      rcases cmp : Term.compare (Term.fuel (.atom a) (.atom b)) (.atom a) (.atom b)
      · have above : ∀ e ∈ (Term.atom b, Term.tuple #[u₂, boolAtom p₂]) :: ys, Term.compare (Term.fuel (.atom a) e.1) (.atom a) e.1 = .lt := by
          intro e me
          rcases List.mem_cons.mp me with rfl | me
          · exact cmp
          · exact cmp_lt_trans cmp (fieldsV_head h₂ e me)
        have r := stepL a u₁ p₁ xs _ f₁ h₁ h₂ above (ih xs _ (by simp; omega) sx h₂)
        unfold Elixir.Module.Types.Descr.«fields_merge_with_defaults/5»
        simpa [fieldsTerm, Term.list, merge_fun₁_call, Erlang.erlang.«</2», cmp] using r
      · have ab : a = b := Std.compare_eq_iff_eq.mp (by rw [← atoms_cmp]; exact cmp)
        subst ab
        obtain ⟨c, lc, semc, lam | ⟨thrown, lam⟩⟩ := merge_fun_valIU ops dops esem J dep hJ inc rE hI hS (.atom a) f₁ f₂ p₁ p₂
        · rcases ih xs ys (by omega) sx sy with ⟨l, run, sl, keys, sem⟩ | ⟨disj, run⟩
          · left
            refine ⟨(.atom a, .tuple #[c, boolAtom (p₁ && p₂)]) :: l, ?_, ?_, fun e me => ?_, fun s o => ?_⟩
            · intro i hi; dsimp only; rw [Elixir.Module.Types.Descr.«fields_merge_with_defaults/5».eq_def]
              simp [fieldsTerm, Term.list, merge_fun₁_call, Erlang.erlang.«</2», Erlang.erlang.«>/2»] at run ⊢
              simp [lam i hi, run i hi]
            · refine fieldsV_cons ⟨a, rfl⟩ ⟨c, _, rfl, lc⟩ sl fun e me => ?_
              obtain ⟨e', me', ee⟩ := keys e me
              rw [ee]
              rcases List.mem_append.mp me' with m' | m'
              · exact fieldsV_head h₁ e' m'
              · exact fieldsV_head h₂ e' m'
            · rcases List.mem_cons.mp me with rfl | me
              · exact ⟨_, List.mem_cons_self, rfl⟩
              · obtain ⟨e', me', ee⟩ := keys e me
                exact ⟨e', by rcases List.mem_append.mp me' with h | h <;> simp [h], ee⟩
            · by_cases e : a = s
              · subst e
                rw [fsem_cons_self, fsem_cons_self, fsem_cons_self]
                exact meet_field_sem semc o
              · rw [fsem_cons_ne e, fsem_cons_ne e, fsem_cons_ne e, sem]
          · right
            refine ⟨disj_both h₁ h₂ disj, ?_⟩
            intro i hi; dsimp only; rw [Elixir.Module.Types.Descr.«fields_merge_with_defaults/5».eq_def]
            simp [fieldsTerm, Term.list, merge_fun₁_call, Erlang.erlang.«</2», Erlang.erlang.«>/2»] at run ⊢
            simp [lam i hi, run i hi]
        · right
          refine ⟨⟨a, fun o ⟨g₁', g₂'⟩ => ?_⟩, ?_⟩
          · rw [fsem_cons_self] at g₁' g₂'
            exact meet_field_empty semc thrown.1 thrown.2 o ⟨g₁', g₂'⟩
          · intro i hi; dsimp only; rw [Elixir.Module.Types.Descr.«fields_merge_with_defaults/5».eq_def]
            simp [fieldsTerm, Term.list, merge_fun₁_call, Erlang.erlang.«</2», Erlang.erlang.«>/2»]
            simp [lam i hi]
      · have cmp' : Term.compare (Term.fuel (.atom b) (.atom a)) (.atom b) (.atom a) = .lt := Lynx.Term.compare_gt_iff_lt.mp cmp
        have above : ∀ e ∈ (Term.atom a, Term.tuple #[u₁, boolAtom p₁]) :: xs, Term.compare (Term.fuel (.atom b) e.1) (.atom b) e.1 = .lt := by
          intro e me
          rcases List.mem_cons.mp me with rfl | me
          · exact cmp'
          · exact cmp_lt_trans cmp' (fieldsV_head h₁ e me)
        have r := stepR b u₂ p₂ _ ys f₂ h₁ h₂ above (ih _ ys (by simp; omega) h₁ sy)
        unfold Elixir.Module.Types.Descr.«fields_merge_with_defaults/5»
        simpa [fieldsTerm, Term.list, merge_fun₁_call, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp] using r

/-- `fields_merge_with_defaults/5` on value maps: the fields of each literal meet the field of the other, or its
default field when absent, so the result allows at atom keys what both literals allow. -/
theorem merge_defaults_valI (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {Kf n : Nat} (hK : Kf ≤ n) (hn : K ≤ n) {ifun : Term} (inc : ∀ {a}, P a → R a) (rE : ∀ {a}, R a → E a) (pT : P (.atom "term")) (pN : P (.map [])) (hI : IFunI P R den Kf ifun)
    {S : List (Term × Term)} (hS : Safe S) {t₁ t₂ tR : Term} (g₁ : TagV P t₁) (g₂ : TagV P t₂)
    (htag : ∀ o, TagSem den tR "atom" o ↔ TagSem den t₁ "atom" o ∧ TagSem den t₂ "atom" o) :
    ∀ N (l₁ l₂ : List (Term × Term)), l₁.length + l₂.length ≤ N → FieldsV P l₁ → FieldsV P l₂ →
      InterV R den (Elixir.Module.Types.Descr.«fields_merge_with_defaults/5» (D (n + 1)) (fieldsTerm l₁) (tagField t₁)
        (fieldsTerm l₂) (tagField t₂) (mergeFunV₁ ifun S)) t₁ t₂ tR l₁ l₂ (l₁ ++ l₂) :=
  fun N l₁ l₂ size h₁ h₂ =>
    (merge_defaults_valIU ops dops esem _ _ (fun _ _ => hn) inc rE pT pN (hI.toU hK) hS g₁ g₂ htag N l₁ l₂ size h₁ h₂).at
      (i := ()) trivial

/-- Map literal intersections on value maps: a literal of the maps of both, or `:empty` when they share none. -/
def LitInterV (E : Term → Prop) (den : Term → V → Prop) (r : Except Exception Term) (t₁ t₂ : Term) (l₁ l₂ : List (Term × Term)) : Prop :=
  (∃ (tR : Term) (l : List (Term × Term)), r = .ok (.tuple #[tR, fieldsTerm l]) ∧ TagV E tR ∧ FieldsV E l ∧
    ∀ w, MSem den tR l w ↔ MSem den t₁ l₁ w ∧ MSem den t₂ l₂ w) ∨
  ((∀ w, ¬(MSem den t₁ l₁ w ∧ MSem den t₂ l₂ w)) ∧ r = .error (Exception.throw (.atom "empty")))

theorem InterV.lit {r : Except Exception Term} {t₁ t₂ tR : Term} {l₁ l₂ ks : List (Term × Term)}
    (h : InterV E den r t₁ t₂ tR l₁ l₂ ks) (g : TagV E tR)
    (dom : ∀ kind o, TagSem den tR kind o ↔ TagSem den t₁ kind o ∧ TagSem den t₂ kind o) :
    LitInterV E den (r >>= fun f => pure (Term.tuple #[tR, f])) t₁ t₂ l₁ l₂ := by
  rcases h with ⟨l, run, sl, -, sem⟩ | ⟨⟨s, hs⟩, run⟩
  · refine Or.inl ⟨tR, l, by simp [run], g, sl, fun w => ?_⟩
    exact ⟨fun h => ⟨⟨fun s => ((sem s _).mp (h s)).1, fun k i => ((dom _ _).mp (h.doms k i)).1⟩,
        ⟨fun s => ((sem s _).mp (h s)).2, fun k i => ((dom _ _).mp (h.doms k i)).2⟩⟩,
      fun h => ⟨fun s => (sem s _).mpr ⟨h.1 s, h.2 s⟩, fun k i => (dom _ _).mpr ⟨h.1.doms k i, h.2.doms k i⟩⟩⟩
  · exact Or.inr ⟨fun w h => hs (w (.atom s)) ⟨h.1 s, h.2 s⟩, by simp [run]⟩

/-- Open and closed tags allow at keys outside fields what both allow when open exactly if both are. -/
theorem tagSem_atom_meet {t₁ t₂ tR : String} (htag : tR = "open" ↔ t₁ = "open" ∧ t₂ = "open") (kind : String)
    (o : Option V) : TagSem den (.atom tR) kind o ↔ TagSem den (.atom t₁) kind o ∧ TagSem den (.atom t₂) kind o := by
  simp only [tagSem_atom]
  constructor
  · rintro (h | h)
    · obtain ⟨h₁, h₂⟩ := htag.mp h
      exact ⟨Or.inl h₁, Or.inl h₂⟩
    · exact ⟨Or.inr h, Or.inr h⟩
  · rintro ⟨h₁ | h₁, h₂ | h₂⟩
    · exact Or.inl (htag.mpr ⟨h₁, h₂⟩)
    all_goals exact Or.inr ‹_›

theorem LitInterV.swap {r : Except Exception Term} {t₁ t₂ : Term} {l₁ l₂ : List (Term × Term)}
    (h : LitInterV E den r t₂ t₁ l₂ l₁) : LitInterV E den r t₁ t₂ l₁ l₂ := by
  rcases h with ⟨tR, l, run, g, sl, sem⟩ | ⟨disj, run⟩
  · exact Or.inl ⟨tR, l, run, g, sl, fun w => (sem w).trans And.comm⟩
  · exact Or.inr ⟨fun w h => disj w ⟨h.2, h.1⟩, run⟩

/-- `LitInterV` for a family of results `F i`, one for all the indices `i` of `J`. -/
def LitInterVU {ι : Type} (E : Term → Prop) (den : Term → V → Prop) (J : ι → Prop) (F : ι → Except Exception Term)
    (t₁ t₂ : Term) (l₁ l₂ : List (Term × Term)) : Prop :=
  (∃ (tR : Term) (l : List (Term × Term)), (∀ i, J i → F i = .ok (.tuple #[tR, fieldsTerm l])) ∧ TagV E tR ∧
    FieldsV E l ∧ ∀ w, MSem den tR l w ↔ MSem den t₁ l₁ w ∧ MSem den t₂ l₂ w) ∨
  ((∀ w, ¬(MSem den t₁ l₁ w ∧ MSem den t₂ l₂ w)) ∧ ∀ i, J i → F i = .error (Exception.throw (.atom "empty")))

theorem LitInterVU.at {ι : Type} {J : ι → Prop} {F : ι → Except Exception Term} {t₁ t₂ : Term}
    {l₁ l₂ : List (Term × Term)} (h : LitInterVU E den J F t₁ t₂ l₁ l₂) {i : ι} (hi : J i) :
    LitInterV E den (F i) t₁ t₂ l₁ l₂ := by
  rcases h with ⟨tR, l, run, g, sl, sem⟩ | ⟨disj, run⟩
  · exact Or.inl ⟨tR, l, run i hi, g, sl, sem⟩
  · exact Or.inr ⟨disj, run i hi⟩

theorem LitInterVU.congr {ι : Type} {J : ι → Prop} {F G : ι → Except Exception Term} {t₁ t₂ : Term}
    {l₁ l₂ : List (Term × Term)} (e : ∀ i, J i → G i = F i) (h : LitInterVU E den J F t₁ t₂ l₁ l₂) :
    LitInterVU E den J G t₁ t₂ l₁ l₂ := by
  rcases h with ⟨tR, l, run, g, sl, sem⟩ | ⟨disj, run⟩
  · exact Or.inl ⟨tR, l, fun i hi => (e i hi).trans (run i hi), g, sl, sem⟩
  · exact Or.inr ⟨disj, fun i hi => (e i hi).trans (run i hi)⟩

theorem InterVU.lit {ι : Type} {J : ι → Prop} {F : ι → Except Exception Term} {t₁ t₂ tR : Term}
    {l₁ l₂ ks : List (Term × Term)} (h : InterVU E den J F t₁ t₂ tR l₁ l₂ ks) (g : TagV E tR)
    (dom : ∀ kind o, TagSem den tR kind o ↔ TagSem den t₁ kind o ∧ TagSem den t₂ kind o) :
    LitInterVU E den J (fun i => F i >>= fun f => pure (Term.tuple #[tR, f])) t₁ t₂ l₁ l₂ := by
  rcases h with ⟨l, run, sl, keys, sem⟩ | ⟨disj, run⟩
  · rcases (InterV.lit (r := .ok (fieldsTerm l)) (Or.inl ⟨l, rfl, sl, keys, sem⟩) g dom) with
      ⟨tR', l', e, g', sl', sem'⟩ | ⟨-, e⟩
    · exact Or.inl ⟨tR', l', fun i hi => by dsimp only; rw [run i hi]; exact e, g', sl', sem'⟩
    · cases e
  · rcases (InterV.lit (r := .error (Exception.throw (.atom "empty"))) (ks := ks) (Or.inr ⟨disj, rfl⟩) g dom) with
      ⟨_, _, e, _⟩ | ⟨disj', e⟩
    · cases e
    · exact Or.inr ⟨disj', fun i hi => by dsimp only; rw [run i hi]; exact e⟩

theorem LitInterVU.swap {ι : Type} {J : ι → Prop} {F : ι → Except Exception Term} {t₁ t₂ : Term}
    {l₁ l₂ : List (Term × Term)} (h : LitInterVU E den J F t₂ t₁ l₂ l₁) : LitInterVU E den J F t₁ t₂ l₁ l₂ := by
  rcases h with ⟨tR, l, run, g, sl, sem⟩ | ⟨disj, run⟩
  · exact Or.inl ⟨tR, l, run, g, sl, fun w => (sem w).trans And.comm⟩
  · exact Or.inr ⟨fun w h => disj w ⟨h.2, h.1⟩, run⟩

/-- `map_literal_intersection/6` on value maps, the same at the call depths `dep i + 1` of a family. -/
theorem literal_valIU (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {ι : Type} (J : ι → Prop)
    (dep : ι → Nat) (hJ : ∀ i, J i → K ≤ dep i) {ifun : Term} (inc : ∀ {a}, P a → R a) (rE : ∀ {a}, R a → E a)
    (pT : P (.atom "term")) (pN : P (.map [])) (hI : IFunIU P R den J dep ifun) (hI₁ : IFunIU P R den J (fun i => dep i + 1) ifun)
    (bi : ∀ {a b c}, P a → P b → (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) → R c)
    {S : List (Term × Term)} (hS : Safe S) {t₁ t₂ : Term} (g₁ : TagV P t₁) (g₂ : TagV P t₂)
    {l₁ l₂ : List (Term × Term)} (h₁ : FieldsV P l₁) (h₂ : FieldsV P l₂) :
    LitInterVU R den J (fun i => Elixir.Module.Types.Descr.«map_literal_intersection/6» (D (dep i + 1)) t₁ (fieldsTerm l₁) t₂
      (fieldsTerm l₂) ifun (.map S)) t₁ t₂ l₁ l₂ := by
  have hJ₁ : ∀ i, J i → K ≤ dep i + 1 := fun i hi => Nat.le_succ_of_le (hJ i hi)
  have general : (∀ s₁ s₂, ¬(t₁ = .atom s₁ ∧ t₂ = .atom s₂)) → LitInterVU R den J
      (fun i => Elixir.Module.Types.Descr.«map_literal_intersection/6» (D (dep i + 1)) t₁ (fieldsTerm l₁) t₂
        (fieldsTerm l₂) ifun (.map S)) t₁ t₂ l₁ l₂ := by
    intro notAtoms
    obtain ⟨tR, runT, gR, semT⟩ := domain_inter_valU ops dops esem J (fun i => dep i + 1) hJ₁ inc rE bi hS g₁ g₂
    have merged := (merge_defaults_valIU ops dops esem J dep hJ inc rE pT pN hI hS g₁ g₂ (semT "atom") _ l₁ l₂
      (Nat.le_refl _) h₁ h₂).lit gR semT
    refine LitInterVU.congr (fun i hi => ?_) merged
    unfold Elixir.Module.Types.Descr.«map_literal_intersection/6»
    split <;> try (exfalso; exact notAtoms _ _ ⟨rfl, rfl⟩)
    simp [key_tag_field g₁, key_tag_field g₂, runT i hi, mergeFunV₁]
  rcases g₁ with rfl | rfl | ⟨dl₁, rfl, -⟩ <;> rcases g₂ with rfl | rfl | ⟨dl₂, rfl, -⟩ <;>
    try exact general (fun _ _ h => fieldsTerm_ne_atom _ _ (by first | exact h.1 | exact h.2))
  all_goals unfold Elixir.Module.Types.Descr.«map_literal_intersection/6»; simp only [pure_bind]
  · exact (merge_valIU ops dops esem J dep hJ inc rE hI hS _ l₁ l₂ (Nat.le_refl _) h₁ h₂).lit
      (TagV.atom (Or.inl rfl)) (tagSem_atom_meet (by simp))
  · exact (open_closed_valIU ops dops esem J _ hJ₁ inc rE hI₁ hS _ l₁ l₂ (Nat.le_refl _) h₁ h₂).lit
      (TagV.atom (Or.inr rfl)) (tagSem_atom_meet (by simp))
  · exact LitInterVU.swap ((open_closed_valIU ops dops esem J _ hJ₁ inc rE hI₁ hS _ l₂ l₁ (Nat.le_refl _) h₂ h₁).lit
      (TagV.atom (Or.inr rfl)) (tagSem_atom_meet (by simp)))
  · exact (closed_valIU ops dops esem J _ hJ₁ inc rE hI₁ hS _ l₁ l₂ (Nat.le_refl _) h₁ h₂).lit
      (TagV.atom (Or.inr rfl)) (tagSem_atom_meet (by simp))

/-- `map_literal_intersection/6` on value maps. -/
theorem literal_valI (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {Kf m : Nat} (hK : Kf + 1 ≤ m) (hm : K + 1 ≤ m) {ifun : Term} (inc : ∀ {a}, P a → R a) (rE : ∀ {a}, R a → E a) (pT : P (.atom "term")) (pN : P (.map [])) (hI : IFunI P R den Kf ifun) (bi : ∀ {a b c}, P a → P b → (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) → R c)
    {S : List (Term × Term)} (hS : Safe S) {t₁ t₂ : Term} (g₁ : TagV P t₁) (g₂ : TagV P t₂)
    {l₁ l₂ : List (Term × Term)} (h₁ : FieldsV P l₁) (h₂ : FieldsV P l₂) :
    LitInterV R den (Elixir.Module.Types.Descr.«map_literal_intersection/6» (D m) t₁ (fieldsTerm l₁) t₂
      (fieldsTerm l₂) ifun (.map S)) t₁ t₂ l₁ l₂ := by
  obtain ⟨n, rfl, hn⟩ := succ_of_le hm
  exact (literal_valIU ops dops esem (fun _ : Unit => True) (fun _ => n) (fun _ _ => hn) inc rE pT pN
    (hI.toU (by omega)) (hI.toU (by omega)) bi hS g₁ g₂ h₁ h₂).at (i := ()) trivial

/-! The literal intersections above, on a single element class. -/

theorem closed_val (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {Kf m : Nat} (hK : Kf ≤ m) (hm : K ≤ m) {ifun : Term} (hI : IFun E den Kf ifun) {S : List (Term × Term)}
    (hS : Safe S) : ∀ N (l₁ l₂ : List (Term × Term)), l₁.length + l₂.length ≤ N → FieldsV E l₁ → FieldsV E l₂ →
      InterV E den (Elixir.Module.Types.Descr.«map_literal_intersection_closed/4» (D m) (fieldsTerm l₁) (fieldsTerm l₂)
        ifun (.map S)) (.atom "closed") (.atom "closed") (.atom "closed") l₁ l₂ l₂ :=
  closed_valI ops dops esem hK hm id id hI hS

theorem open_closed_val (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {Kf m : Nat} (hK : Kf ≤ m) (hm : K ≤ m) {ifun : Term} (hI : IFun E den Kf ifun)
    {S : List (Term × Term)} (hS : Safe S) : ∀ N (l₁ l₂ : List (Term × Term)), l₁.length + l₂.length ≤ N →
      FieldsV E l₁ → FieldsV E l₂ →
      InterV E den (Elixir.Module.Types.Descr.«map_literal_intersection_open_closed/4» (D m) (fieldsTerm l₁)
        (fieldsTerm l₂) ifun (.map S)) (.atom "open") (.atom "closed") (.atom "closed") l₁ l₂ l₂ :=
  open_closed_valI ops dops esem hK hm id id hI hS

theorem merge_val (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {Kf n : Nat} (hK : Kf ≤ n) (hn : K ≤ n) {ifun : Term} (hI : IFun E den Kf ifun) {S : List (Term × Term)}
    (hS : Safe S) : ∀ N (l₁ l₂ : List (Term × Term)), l₁.length + l₂.length ≤ N → FieldsV E l₁ → FieldsV E l₂ →
      InterV E den (Erlang.orddict.«merge/3» (D (n + 1)) (mergeFunV ifun S) (fieldsTerm l₁) (fieldsTerm l₂))
        (Term.atom "open") (Term.atom "open") (Term.atom "open") l₁ l₂ (l₁ ++ l₂) :=
  merge_valI ops dops esem hK hn id id hI hS

theorem merge_defaults_val (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {Kf n : Nat} (hK : Kf ≤ n) (hn : K ≤ n) {ifun : Term} (hI : IFun E den Kf ifun)
    {S : List (Term × Term)} (hS : Safe S) {t₁ t₂ tR : Term} (g₁ : TagV E t₁) (g₂ : TagV E t₂)
    (htag : ∀ o, TagSem den tR "atom" o ↔ TagSem den t₁ "atom" o ∧ TagSem den t₂ "atom" o) :
    ∀ N (l₁ l₂ : List (Term × Term)), l₁.length + l₂.length ≤ N → FieldsV E l₁ → FieldsV E l₂ →
      InterV E den (Elixir.Module.Types.Descr.«fields_merge_with_defaults/5» (D (n + 1)) (fieldsTerm l₁) (tagField t₁)
        (fieldsTerm l₂) (tagField t₂) (mergeFunV₁ ifun S)) t₁ t₂ tR l₁ l₂ (l₁ ++ l₂) :=
  merge_defaults_valI ops dops esem hK hn id id ops.term ops.none hI hS g₁ g₂ htag

theorem literal_val (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {Kf m : Nat} (hK : Kf + 1 ≤ m) (hm : K + 1 ≤ m) {ifun : Term} (hI : IFun E den Kf ifun)
    {S : List (Term × Term)} (hS : Safe S) {t₁ t₂ : Term} (g₁ : TagV E t₁) (g₂ : TagV E t₂)
    {l₁ l₂ : List (Term × Term)} (h₁ : FieldsV E l₁) (h₂ : FieldsV E l₂) :
    LitInterV E den (Elixir.Module.Types.Descr.«map_literal_intersection/6» (D m) t₁ (fieldsTerm l₁) t₂
      (fieldsTerm l₂) ifun (.map S)) t₁ t₂ l₁ l₂ :=
  literal_valI ops dops esem hK hm id id ops.term ops.none hI ops.bi hS g₁ g₂ h₁ h₂

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

variable {E : Term → Prop} {K : Nat} {V : Type} {den : Term → V → Prop} {Safe : List (Term × Term) → Prop}

/-! Map BDD emptiness on value maps. -/

theorem bare_ifun (ops : ElemOk E K) (_dops : ElemDiff E K) (esem : ElemSound E K V den Safe) : IFun E den (K + 1) bareIntersection := by
  intro m hm a b ha hb
  obtain ⟨c, hc, run⟩ := ops.inter ha hb
  refine ⟨c, hc, esem.inter ha hb (Nat.le_refl K) (run K (Nat.le_refl K)), ?_⟩
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show 1 ≤ m by omega)
  rw [bareIntersection, Erlang.program.«Elixir.Module.Types.Descr:bare_intersection/2».pure]
  exact run n (by omega)

/-- Bare intersections of element types, one result at every call depth from `K + 1`. -/
theorem bare_ifunU (ops : ElemOk E K) (esem : ElemSound E K V den Safe) {c : Nat} :
    IFunIU E E den (fun n => K + 1 ≤ n) (fun n => n + c) bareIntersection := by
  intro a b ha hb
  obtain ⟨r, hr, run⟩ := ops.inter ha hb
  refine ⟨r, hr, esem.inter ha hb (Nat.le_refl K) (run K (Nat.le_refl K)), fun n hn => ?_⟩
  obtain ⟨k, e⟩ : ∃ k, n + c = k + 1 := ⟨n + c - 1, by omega⟩
  simp only at e ⊢
  rw [e, bareIntersection, Erlang.program.«Elixir.Module.Types.Descr:bare_intersection/2».pure]
  exact run k (by omega)

/-- Fields that compare equal allow the same values. -/
theorem fields_compare (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) : ∀ {l l' : List (Term × Term)}, FieldsV E l → FieldsV E l' →
    compare (fuel (fieldsTerm l) (fieldsTerm l')) (fieldsTerm l) (fieldsTerm l') = .eq → ∀ (tag : Term) s o, FSem den tag l s o ↔ FSem den tag l' s o
  | [], [], _, _, _, _, _, _ => Iff.rfl
  | [], _ :: _, _, _, e, _, _, _ => by simp [fieldsTerm, Term.list] at e
  | _ :: _, [], _, _, e, _, _, _ => by simp [fieldsTerm, Term.list] at e
  | (k, f) :: l, (k', f') :: l', h, h', e, tag, s, o => by
    simp only [fieldsTerm_cons, compare_cons, Ordering.then_eq_eq] at e
    obtain ⟨e₁, e₂⟩ := e
    obtain ⟨a, rfl⟩ := (h.1 _ List.mem_cons_self).1
    obtain ⟨a', rfl⟩ := (h'.1 _ List.mem_cons_self).1
    obtain ⟨t, o₁, rfl, ht⟩ := (h.1 _ List.mem_cons_self).2
    obtain ⟨t', o₂, rfl, ht'⟩ := (h'.1 _ List.mem_cons_self).2
    simp [compare_tuple, List.compareLex_cons_cons] at e₁
    obtain ⟨rfl, ⟨et, eo, -⟩, -⟩ := e₁
    have oo : o₁ = o₂ := by
      cases o₁ <;> cases o₂ <;> simp_all [boolAtom] <;> simp [Term.compare_step, Compare.compareStep] at eo
    subst oo
    have ih := fields_compare ops dops esem (fieldsV_tail h) (fieldsV_tail h') e₂ tag s o
    by_cases as : a = s
    · subst as
      rw [fsem_cons_self, fsem_cons_self, fieldSem_mk, fieldSem_mk]
      have d : ∀ x, den t x ↔ den t' x := fun x =>
        ⟨esem.resp ht' ht (Lynx.Term.compare_eq_symm et), esem.resp ht ht' et⟩
      simp [d]
    · rw [fsem_cons_ne as, fsem_cons_ne as]
      exact ih

/-- Domains that compare equal have the same kinds, with types that compare equal. -/
theorem doms_compare : ∀ {dl dl' : List (Term × Term)}, DomsV E dl → DomsV E dl' →
    compare (fuel (fieldsTerm dl) (fieldsTerm dl')) (fieldsTerm dl) (fieldsTerm dl') = .eq → ∀ s : String,
      (mapLookup dl (.atom s) = Option.none ∧ mapLookup dl' (.atom s) = Option.none) ∨
      ∃ T T', mapLookup dl (.atom s) = some T ∧ mapLookup dl' (.atom s) = some T' ∧ compare (fuel T T') T T' = .eq
  | [], [], _, _, _, s => Or.inl ⟨by simp [mapLookup], by simp [mapLookup]⟩
  | [], _ :: _, _, _, e, _ => by simp [fieldsTerm, Term.list] at e
  | _ :: _, [], _, _, e, _ => by simp [fieldsTerm, Term.list] at e
  | (k, T) :: l, (k', T') :: l', h, h', e, s => by
    simp only [fieldsTerm_cons, compare_cons, Ordering.then_eq_eq] at e
    obtain ⟨e₁, e₂⟩ := e
    obtain ⟨⟨a, rfl, -⟩, -⟩ := h.1 _ List.mem_cons_self
    obtain ⟨⟨a', rfl, -⟩, -⟩ := h'.1 _ List.mem_cons_self
    have t : DomsV E l := ⟨fun e me => h.1 e (List.mem_cons_of_mem _ me), (List.pairwise_cons.mp h.2).2⟩
    have t' : DomsV E l' := ⟨fun e me => h'.1 e (List.mem_cons_of_mem _ me), (List.pairwise_cons.mp h'.2).2⟩
    simp [compare_tuple, List.compareLex_cons_cons] at e₁
    obtain ⟨rfl, et, -⟩ := e₁
    by_cases as : a = s
    · subst as
      exact Or.inr ⟨T, T', by simp [lookup_cons_atom], by simp [lookup_cons_atom], et⟩
    · rw [lookup_cons_atom, ite_eq_right as, lookup_cons_atom, ite_eq_right as]
      exact doms_compare t t' e₂ s

/-- Tags that compare equal allow the same values. -/
theorem tagSem_compare (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {tag tag' : Term}
    (g : TagV E tag) (g' : TagV E tag') (e : compare (fuel tag tag') tag tag' = .eq) (kind : String) (o : Option V) :
    TagSem den tag kind o ↔ TagSem den tag' kind o := by
  have hnone := (sem_none ops dops esem).2
  rcases g with rfl | rfl | ⟨dl, rfl, dv⟩
  · rw [(compare_eq_atom _ _).mp (Lynx.Term.compare_eq_symm e)]
  · rw [(compare_eq_atom _ _).mp (Lynx.Term.compare_eq_symm e)]
  · rcases g' with rfl | rfl | ⟨dl', rfl, dv'⟩
    · exact absurd ((compare_eq_atom _ _).mp e) (fieldsTerm_ne_atom _ _)
    · exact absurd ((compare_eq_atom _ _).mp e) (fieldsTerm_ne_atom _ _)
    · rw [tagSem_dom_iff hnone, tagSem_dom_iff hnone]
      rcases doms_compare dv dv' e kind with ⟨n, n'⟩ | ⟨T, T', hT, hT', et⟩
      · simp [n, n']
      · have ET : E T := by obtain ⟨x, mx, -, rfl⟩ := lookup_mem_key hT; exact (dv.1 x mx).2
        have ET' : E T' := by obtain ⟨x, mx, -, rfl⟩ := lookup_mem_key hT'; exact (dv'.1 x mx).2
        have d : ∀ v, den T v ↔ den T' v := fun v =>
          ⟨esem.resp ET' ET (Lynx.Term.compare_eq_symm et), esem.resp ET ET' et⟩
        simp [hT, hT', d]

/-- Map lines: a tag and fields of value maps. -/
def MapPosV (E : Term → Prop) (p : Term) : Prop :=
  ∃ (tag : Term) (l : List (Term × Term)), p = .tuple #[tag, fieldsTerm l] ∧ TagV E tag ∧ FieldsV E l

def InPosM (den : Term → V → Prop) (p : Term) (w : (MW V)) : Prop :=
  ∃ (tag : Term) (l : List (Term × Term)), p = .tuple #[tag, fieldsTerm l] ∧ MSem den tag l w

theorem inPosM_iff {tag : Term} {l : List (Term × Term)} {w : (MW V)} :
    InPosM den (.tuple #[tag, fieldsTerm l]) w ↔ MSem den tag l w := by
  constructor
  · rintro ⟨tag', l', e, h⟩
    simp only [Term.tuple.injEq] at e
    have e₀ := congrArg (fun a : Array Term => a[0]?) e
    have e₁ := congrArg (fun a : Array Term => a[1]?) e
    simp at e₀ e₁
    rw [e₀, fieldsTerm_inj e₁]
    exact h
  · intro h; exact ⟨tag, l, rfl, h⟩

open Classical in
/-- The valuation of map literals that a map of values induces, up to comparison. -/
noncomputable def valM (E : Term → Prop) (den : Term → V → Prop) (w : (MW V)) (t : Term) : Bool := decide (∃ t', compare (fuel t t') t t' = .eq ∧ MapLitV E t' ∧ NSem den t' w)

theorem valM_resp (w : (MW V)) : Resp (valM E den w) := by
  intro a b h
  simp only [valM]
  congr 1
  apply propext
  constructor
  · rintro ⟨t', e, rest⟩; exact ⟨t', Lynx.Term.compare_eq_trans (Lynx.Term.compare_eq_symm h) e, rest⟩
  · rintro ⟨t', e, rest⟩; exact ⟨t', Lynx.Term.compare_eq_trans h e, rest⟩

theorem valM_true {w : (MW V)} {t : Term} (ht : MapLitV E t) (h : NSem den t w) : valM E den w t = Bool.true := by
  simp only [valM, decide_eq_true_eq]
  exact ⟨t, compare_self t, ht, h⟩

theorem valM_lit (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {w : (MW V)} {t : Term} (ht : MapLitV E t) (h : valM E den w t = Bool.true) : NSem den t w := by
  simp only [valM, decide_eq_true_eq] at h
  obtain ⟨t', e, ⟨k', tag', l', rfl, g', sl'⟩, hn⟩ := h
  obtain ⟨k, tag, l, rfl, g, sl⟩ := ht
  simp only [compare_tuple, Array.size, List.length_cons, List.length_nil, Std.ReflCmp.compare_self,
    Ordering.eq_then, List.compareLex_cons_cons, Ordering.then_eq_eq] at e
  obtain ⟨-, et, el, -⟩ := e
  rw [nsem_lit] at hn ⊢
  have ts := tagSem_compare ops dops esem g g' et
  refine ⟨fun s => ?_, fun k i => (ts _ _).mpr (hn.doms k i)⟩
  have := (fields_compare ops dops esem sl sl' el tag' s (w (.atom s))).mpr (hn s)
  unfold FSem at this ⊢
  cases h : mapLookup l (.atom s) <;> simp only [h] at this ⊢
  · exact (ts _ _).mpr this
  · exact this

theorem valM_iff (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSem E K V den Safe) {w : (MW V)} {t : Term} (ht : MapLitV E t) : valM E den w t = Bool.true ↔ NSem den t w :=
  ⟨valM_lit ops dops esem.sound ht, valM_true ht⟩

/-- `map_line_intersection/3` on value maps. -/
theorem inter_val (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe)
    {S : List (Term × Term)} (hS : Safe S) {pos lit : Term} (hp : MapPosV E pos) (hl : MapLitV E lit) :
    ((∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«map_line_intersection/3» (D m) pos lit (.map S) =
        .ok (.atom "empty")) ∧ ∀ w, InPosM den pos w → ¬NSem den lit w) ∨
    ∃ pos', (∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«map_line_intersection/3» (D m) pos lit (.map S) =
        .ok pos') ∧ MapPosV E pos' ∧ ∀ w, InPosM den pos' w ↔ InPosM den pos w ∧ NSem den lit w := by
  obtain ⟨tag, l, rfl, gt, sl⟩ := hp
  obtain ⟨k, ntag, nl, rfl, gn, snl⟩ := hl
  rcases literal_valIU ops dops esem (fun n => K + 1 ≤ n) (fun n => n) (fun _ h => by omega) id id ops.term ops.none
    (bare_ifunU (c := 0) ops esem) (bare_ifunU (c := 1) ops esem) ops.bi hS gt gn sl snl with
    ⟨tR, l', run, gR, sl', sem⟩ | ⟨disj, run⟩
  · right
    refine ⟨_, fun m hm => ?_, ⟨tR, l', rfl, gR, sl'⟩, fun w => ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      have run := run n (by omega)
      unfold Elixir.Module.Types.Descr.«map_line_intersection/3»
      simp [Lynx.Except.tryWith, bareIntersection] at run ⊢
      simp [run]
    · rw [inPosM_iff, inPosM_iff, nsem_lit]; exact sem w
  · left
    refine ⟨fun m hm => ?_, fun w hw hn => disj w ⟨inPosM_iff.mp hw, nsem_lit.mp hn⟩⟩
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have run := run n (by omega)
    unfold Elixir.Module.Types.Descr.«map_line_intersection/3»
    simp [Lynx.Except.tryWith, bareIntersection] at run ⊢
    simp [run, Lynx.Exception.classTerm, Lynx.Exception.reason]

/-- No map of values along the path, outside the negated literals, satisfies the BDD. -/
def ValUnsatM (E : Term → Prop) (den : Term → V → Prop) (pos : Term) (negs : List Term) (r : Term) : Prop :=
  ∀ w, InPosM den pos w → (∀ N ∈ negs, ¬NSem den N w) → eval (valM E den w) r = Bool.false

theorem covM_of_unsat {pos : Term} {negs : List Term} {w : (MW V)}
    (h : InPosM den pos w → (∀ N ∈ negs, ¬NSem den N w) → False) (hw : InPosM den pos w) : CovM den negs w :=
  Classical.byContradiction fun none => h hw fun N mN hN => none ⟨N, mN, hN⟩

theorem map_bdd_val (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSemS E K V den Safe) (jops : ElemDisj E K)
    (jsem : ElemDisjSem E K V den Safe) {m : Nat} (hm : K + 4 ≤ m) (S : List (Term × Term)) (hS : Safe S) {ok : Term → Prop} {r : Term}
    (wr : Bdd ok r) :
    (∀ t, ok t → MapLitV E t) → ∀ pos negs, MapPosV E pos → (∀ t ∈ negs, MapLitV E t) → ValUnsatM E den pos negs r →
      Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "map") pos (Term.list negs) r (.atom "bdd_top") (.map S) = .ok (.atom "true") := by
  refine Bdd.induction (P := fun ok r => (∀ t, ok t → MapLitV E t) → ∀ pos negs, MapPosV E pos →
    (∀ t ∈ negs, MapLitV E t) → ValUnsatM E den pos negs r →
    Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "map") pos (Term.list negs) r (.atom "bdd_top") (.map S) = .ok (.atom "true"))
    ?_ ?_ ?_ ?_ ok r wr
  · intro ok _ pos negs hp lits g
    obtain ⟨tag, l, rfl, gt, sl⟩ := hp
    rw [lines_top, line_empty_map]
    exact init_val ops dops esem jops jsem (by omega) hS gt sl lits fun w hw =>
      covM_of_unsat (fun hw' nn => by have := g w hw' nn; simp at this) (inPosM_iff.mpr hw)
  · intro ok _ pos negs _ _ _
    rw [Elixir.Module.Types.Descr.«bdd_lines_empty?/6».eq_def]
    split <;> simp_all
  · intro ok k x y okl okLit pos negs hp lits g
    have hl := okLit _ okl
    rw [lines_leaf, line_inter_map]
    rcases (inter_val ops dops esem.toElemSem.sound hS hp hl).imp (And.imp_left fun e => e m (by omega)) (Exists.imp fun _ => And.imp_left fun r => r m (by omega)) with ⟨empty, -⟩ | ⟨pos', run, hp', sem'⟩
    · simp [empty]
    obtain ⟨tag, l, rfl, gt, sl⟩ := hp'
    simp [run, line_empty_map]
    refine init_val ops dops esem jops jsem (by omega) hS gt sl lits fun w hw => ?_
    obtain ⟨hpos, hlit⟩ := (sem' w).mp (inPosM_iff.mpr hw)
    refine covM_of_unsat (fun hw' nn => ?_) hpos
    have := g w hw' nn
    rw [eval_leaf, valM_true hl hlit] at this
    cases this
  · intro ok h lit c u d leaf okl hc hu hd ic iu idd okLit pos negs hp lits g
    have hl := okLit _ okl
    have okLit' : ∀ t, Above ok lit t → MapLitV E t := fun t ht => okLit t ht.1
    have dPart : Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "map") pos (Term.list (lit :: negs)) d (.atom "bdd_top") (.map S) =
        .ok (.atom "true") := by
      refine idd okLit' pos (lit :: negs) hp (fun t m => ?_) fun w hw nn => ?_
      · rcases List.mem_cons.mp m with rfl | m
        · exact hl
        · exact lits t m
      have nl : valM E den w lit = Bool.false := by
        cases e : valM E den w lit
        · rfl
        · exact absurd (valM_lit ops dops esem.toElemSem.sound hl e) (nn lit List.mem_cons_self)
      have := g w hw fun N mN => nn N (List.mem_cons_of_mem _ mN)
      simp only [eval_node, nl] at this
      simp at this
      exact this.2
    have uPart := iu okLit' pos negs hp lits fun w hw nn => by
      have := g w hw nn
      simp only [eval_node] at this
      cases hu' : eval (valM E den w) u
      · rfl
      · simp [hu'] at this
    rw [list_cons] at dPart
    obtain ⟨tag, l, rfl, gt, sl⟩ := hp
    rw [Elixir.Module.Types.Descr.«bdd_lines_empty?/6».eq_def]
    simp only [line_inter_map]
    rcases (inter_val ops dops esem.toElemSem.sound hS ⟨tag, l, rfl, gt, sl⟩ hl).imp (And.imp_left fun e => e m (by omega)) (Exists.imp fun _ => And.imp_left fun r => r m (by omega)) with ⟨empty, -⟩ | ⟨pos2, run, hp2, sem2⟩
    · simp [empty, dPart, uPart, Lynx.Except.andAlso]
    have cRes := ic okLit' pos2 negs hp2 lits fun w hw nn => by
      obtain ⟨hpos, hlit⟩ := (sem2 w).mp hw
      have := g w hpos nn
      simp only [eval_node, valM_true hl hlit] at this
      simp at this
      exact this.1
    obtain ⟨tag2, l2, rfl, -⟩ := hp2
    simp [run, dPart, uPart, Lynx.Except.andAlso, cRes]

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

variable {nd : Term} {E Ein : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-! Optimized unions of map literals on value maps. -/

/-- `field_subtype?/2` returns a Boolean, the same at every call depth from `K`, and `true` only when the first
field allows less. -/
theorem field_sub_boolU (ef : OptBase E V den K) {f₁ f₂ : Term} (h₁ : FieldValue E f₁) (h₂ : FieldValue E f₂) :
    ∃ s : Bool, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«field_subtype?/2» (D m) f₁ f₂ = .ok (boolAtom s)) ∧
      (s = Bool.true → ∀ o, FieldSem den f₁ o → FieldSem den f₂ o) := by
  obtain ⟨t₁, o₁, rfl, ht₁⟩ := h₁
  obtain ⟨t₂, o₂, rfl, ht₂⟩ := h₂
  obtain ⟨b, run, sound⟩ := ef.sub ht₁ ht₂
  refine ⟨(!o₁ || o₂) && b, fun m hm => ?_, fun e o h => ?_⟩
  · rw [Elixir.Module.Types.Descr.«field_subtype?/2».eq_def]
    cases o₁ <;> cases o₂ <;> cases b <;> simp [boolAtom, run m hm, Lynx.Except.andAlso]
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at e
    obtain ⟨eo, eb⟩ := e
    rw [fieldSem_mk] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | ⟨x, rfl, hx⟩
    · simp at eo; exact Or.inl ⟨rfl, eo⟩
    · exact Or.inr ⟨x, rfl, sound eb x hx⟩

/-- `field_subtype?/2` returns a Boolean, and `true` only when the first field allows less. -/
theorem field_sub_bool (ef : OptBase E V den K) {m : Nat} (hm : K ≤ m) {f₁ f₂ : Term} (h₁ : FieldValue E f₁) (h₂ : FieldValue E f₂) :
    ∃ s : Bool, Elixir.Module.Types.Descr.«field_subtype?/2» (D m) f₁ f₂ = .ok (boolAtom s) ∧
      (s = Bool.true → ∀ o, FieldSem den f₁ o → FieldSem den f₂ o) :=
  let ⟨s, run, sound⟩ := field_sub_boolU ef h₁ h₂; ⟨s, run m hm, sound⟩

/-- Fields that compare exactly equal allow the same values. -/
theorem fieldSem_exact (ef : OptBase E V den K) {f₁ f₂ : Term} (h₁ : FieldValue E f₁) (h₂ : FieldValue E f₂)
    (h : compareExact (fuel f₂ f₁) f₂ f₁ = .eq) (o : Option V) : FieldSem den f₁ o ↔ FieldSem den f₂ o := by
  obtain ⟨t₁, o₁, rfl, ht₁⟩ := h₁
  obtain ⟨t₂, o₂, rfl, ht₂⟩ := h₂
  rw [compareExact_tuple] at h
  simp [List.compareLex_cons_cons] at h
  obtain ⟨et, eo, -⟩ := h
  have oo : o₁ = o₂ := by
    cases o₁ <;> cases o₂ <;> simp_all [boolAtom] <;> simp [compareExact_step, Compare.compareStep] at eo
  subst oo
  have same := same_of_exact ef ht₁ ht₂ et
  rw [fieldSem_mk, fieldSem_mk]
  simp [same _]

/-- The field subtype checks `opt_map_union_strategy/6` calls: they return a Boolean, and `true` only when the
first field allows less. -/
def SubOk (E : Term → Prop) (den : Term → V → Prop) (d : Dispatcher) (sub : Term) : Prop :=
  ∀ f₁ f₂, FieldValue E f₁ → FieldValue E f₂ → ∃ s : Bool, d.pure sub #[f₁, f₂] = .ok (boolAtom s) ∧
    (s = Bool.true → ∀ o, FieldSem den f₁ o → FieldSem den f₂ o)

/-- The field subtype checks of a family of dispatchers: the same Boolean from each. -/
def SubOkF {ι : Type} (E : Term → Prop) (den : Term → V → Prop) (I : ι → Prop) (ds : ι → Dispatcher) (sub : Term) :
    Prop :=
  ∀ f₁ f₂, FieldValue E f₁ → FieldValue E f₂ → ∃ s : Bool, (∀ i, I i → (ds i).pure sub #[f₁, f₂] = .ok (boolAtom s)) ∧
    (s = Bool.true → ∀ o, FieldSem den f₁ o → FieldSem den f₂ o)

theorem SubOk.toF {d : Dispatcher} {sub : Term} (h : SubOk E den d sub) :
    SubOkF E den (fun _ : Unit => True) (fun _ => d) sub :=
  fun f₁ f₂ h₁ h₂ => let ⟨s, run, sound⟩ := h f₁ f₂ h₁ h₂; ⟨s, fun _ _ => run, sound⟩

/-- `field_subtype?/2` checks field subtyping, the same at every call depth from `K + 1`. -/
theorem field_sub_okU (ef : OptBase E V den K) :
    SubOkF E den (fun n => K + 1 ≤ n) D (.function false "Elixir.Module.Types.Descr" "field_subtype?" 2 #[]) := by
  intro f₁ f₂ h₁ h₂
  obtain ⟨s, run, sound⟩ := field_sub_boolU ef h₁ h₂
  refine ⟨s, fun n hn => ?_, sound⟩
  obtain ⟨m, rfl⟩ : ∃ m', n = m' + 1 := ⟨n - 1, by omega⟩
  rw [Erlang.program.«Elixir.Module.Types.Descr:field_subtype?/2».pure]
  exact run m (by omega)

/-- `field_subtype?/2` checks field subtyping. -/
theorem field_sub_ok (ef : OptBase E V den K) {m : Nat} (hm : K + 1 ≤ m) :
    SubOk E den (D m) (.function false "Elixir.Module.Types.Descr" "field_subtype?" 2 #[]) :=
  fun f₁ f₂ h₁ h₂ => let ⟨s, run, sound⟩ := field_sub_okU ef f₁ f₂ h₁ h₂; ⟨s, run m hm, sound⟩

/-- `field_term_subtype?/2` checks field subtyping against `term()` alone. -/
theorem field_term_sub_bool (ef : OptBase E V den K) {f₁ f₂ : Term} (h₁ : FieldValue E f₁) (h₂ : FieldValue E f₂) :
    ∃ s : Bool, Elixir.Module.Types.Descr.«field_term_subtype?/2» f₁ f₂ = .ok (boolAtom s) ∧
      (s = Bool.true → ∀ o, FieldSem den f₁ o → FieldSem den f₂ o) := by
  obtain ⟨t₁, o₁, rfl, -⟩ := h₁
  obtain ⟨t₂, o₂, rfl, -⟩ := h₂
  by_cases ht : t₂ = .atom "term"
  · subst ht
    cases o₂
    · refine ⟨!o₁, ?_, fun e o h => ?_⟩
      · cases o₁ <;> simp [Elixir.Module.Types.Descr.«field_term_subtype?/2», boolAtom, Erlang.erlang.«not/1»]
      · rw [fieldSem_mk] at h ⊢
        rcases h with ⟨rfl, rfl⟩ | ⟨x, rfl, -⟩
        · simp at e
        · exact Or.inr ⟨x, rfl, ef.den_term x⟩
    · refine ⟨Bool.true, ?_, fun _ o h => ?_⟩
      · simp [Elixir.Module.Types.Descr.«field_term_subtype?/2», boolAtom]
      · rw [fieldSem_mk] at h ⊢
        cases o with
        | none => exact Or.inl ⟨rfl, rfl⟩
        | some x => exact Or.inr ⟨x, rfl, ef.den_term x⟩
  · refine ⟨Bool.false, ?_, fun e => by cases e⟩
    rw [Elixir.Module.Types.Descr.«field_term_subtype?/2».eq_def]
    cases o₂ <;> simp [boolAtom, ht]

theorem field_term_sub_okU (ef : OptBase E V den K) :
    SubOkF E den (fun n => 1 ≤ n) D (.function false "Elixir.Module.Types.Descr" "field_term_subtype?" 2 #[]) := by
  intro f₁ f₂ h₁ h₂
  obtain ⟨s, run, sound⟩ := field_term_sub_bool ef h₁ h₂
  refine ⟨s, fun n hn => ?_, sound⟩
  obtain ⟨m, rfl⟩ : ∃ m', n = m' + 1 := ⟨n - 1, by omega⟩
  rw [Erlang.program.«Elixir.Module.Types.Descr:field_term_subtype?/2».pure]
  exact run

theorem field_term_sub_ok (ef : OptBase E V den K) {m : Nat} (hm : 1 ≤ m) :
    SubOk E den (D m) (.function false "Elixir.Module.Types.Descr" "field_term_subtype?" 2 #[]) :=
  fun f₁ f₂ h₁ h₂ => let ⟨s, run, sound⟩ := field_term_sub_okU ef f₁ f₂ h₁ h₂; ⟨s, run m hm, sound⟩

theorem fsem_tag_mono {t₁ t₂ s : String} {l : List (Term × Term)} (tags : t₁ = "open" → t₂ = "open") {o : Option V}
    (h : FSem den (.atom t₁) l s o) : FSem den (.atom t₂) l s o := by
  unfold FSem TagSem at h ⊢
  cases e : mapLookup l (.atom s) with
  | some f => simpa [e] using h
  | none =>
    simp only [e] at h ⊢
    rcases h with h | h
    · exact Or.inl (tags h)
    · exact Or.inr h

/-- Fields that agree at a key whatever the tag. -/
def EqvK (den : Term → V → Prop) (P₁ P₂ : List (Term × Term)) (s : String) : Prop := ∀ tag o, FSem den (.atom tag) P₁ s o ↔ FSem den (.atom tag) P₂ s o

/-- What the status of a walk over the fields of two map literals says about the walked fields. -/
def MInv (E : Term → Prop) (den : Term → V → Prop) (t₁ t₂ : String) (st : Term) (P₁ P₂ : List (Term × Term)) : Prop :=
  (st = .atom "all_equal" ∧ ∀ s, EqvK den P₁ P₂ s) ∨
  (∃ (a : String) (p₁ p₂ : Term), st = .tuple #[.atom "one_key_difference", .atom a, p₁, p₂] ∧ t₁ = t₂ ∧
    FieldValue E p₁ ∧ FieldValue E p₂ ∧ mapLookup P₁ (.atom a) = some p₁ ∧
    mapLookup P₂ (.atom a) = some p₂ ∧ ∀ s, s ≠ a → EqvK den P₁ P₂ s) ∨
  (st = .atom "left_subtype_of_right" ∧ ((t₁ = "open" → t₂ = "open") → ∀ s o, FSem den (.atom t₁) P₁ s o → FSem den (.atom t₂) P₂ s o)) ∨
  (st = .atom "right_subtype_of_left" ∧ ((t₂ = "open" → t₁ = "open") → ∀ s o, FSem den (.atom t₂) P₂ s o → FSem den (.atom t₁) P₁ s o)) ∨
  st = .atom "none"

/-- What the result of the walk says about the fields of two map literals. -/
def MRes (E : Term → Prop) (den : Term → V → Prop) (t₁ t₂ : String) (st : Term) (l₁ l₂ : List (Term × Term)) : Prop :=
  (∃ (a : String) (p₁ p₂ : Term), st = .tuple #[.atom "one_key_difference", .atom a, p₁, p₂] ∧ t₁ = t₂ ∧
    FieldValue E p₁ ∧ FieldValue E p₂ ∧ mapLookup l₁ (.atom a) = some p₁ ∧
    mapLookup l₂ (.atom a) = some p₂ ∧ ∀ s, s ≠ a → EqvK den l₁ l₂ s) ∨
  (st = .atom "left_subtype_of_right" ∧ ∀ s o, FSem den (.atom t₁) l₁ s o → FSem den (.atom t₂) l₂ s o) ∨
  (st = .atom "right_subtype_of_left" ∧ ∀ s o, FSem den (.atom t₂) l₂ s o → FSem den (.atom t₁) l₁ s o) ∨
  st = .atom "none"

/-- Appending a key above the walked ones. -/
theorem lookup_snoc {P : List (Term × Term)} {a s : String} {f : Term}
    (below : ∀ e ∈ P, Term.compare (Term.fuel e.1 (.atom a)) e.1 (.atom a) = .lt) :
    mapLookup (P ++ [(Term.atom a, f)]) (Term.atom s) = if a = s then some f else mapLookup P (Term.atom s) := by
  rw [lookup_append]
  by_cases e : a = s
  · subst e; rw [lookup_below below]; simp [lookup_cons_atom]
  · simp [lookup_cons_atom, e]
    cases mapLookup P (.atom s) <;> simp [mapLookup]

theorem fsem_snoc {tag : String} {P : List (Term × Term)} {a s : String} {f : Term}
    (below : ∀ e ∈ P, Term.compare (Term.fuel e.1 (.atom a)) e.1 (.atom a) = .lt) (o : Option V) :
    FSem den (Term.atom tag) (P ++ [(Term.atom a, f)]) s o ↔ if a = s then FieldSem den f o else FSem den (Term.atom tag) P s o := by
  unfold FSem TagSem
  rw [lookup_snoc below]
  by_cases e : a = s <;> simp [e]

theorem tags_open {t₁ t₂ : String} (g₁ : t₁ = "open" ∨ t₁ = "closed") (g₂ : t₂ = "open" ∨ t₂ = "closed")
    (h : ¬(t₁ = "open" ∧ t₂ = "closed")) : t₁ = "open" → t₂ = "open" := by
  intro e; subst e; rcases g₂ with rfl | rfl
  · rfl
  · exact absurd ⟨rfl, rfl⟩ h

theorem eqv_sub {t₁ t₂ : String} {P₁ P₂ : List (Term × Term)} (eqv : ∀ s, EqvK den P₁ P₂ s)
    (tags : t₁ = "open" → t₂ = "open") : ∀ s o, FSem den (.atom t₁) P₁ s o → FSem den (.atom t₂) P₂ s o :=
  fun s o h => (eqv s t₂ o).mp (fsem_tag_mono tags h)

/-- The walk ends on both fields at once. -/
theorem mres_endF {ι : Type} (I : ι → Prop) (ds : ι → Dispatcher) {sub : Term} (t₁ t₂ : String) (g₁ : t₁ = "open" ∨ t₁ = "closed") (g₂ : t₂ = "open" ∨ t₂ = "closed")
    {st : Term} {P₁ P₂ : List (Term × Term)} (inv : MInv E den t₁ t₂ st P₁ P₂) :
    ∃ res, (∀ i, I i → Elixir.Module.Types.Descr.«opt_map_union_strategy/6» (ds i) (fieldsTerm []) (fieldsTerm [])
      (.atom t₁) (.atom t₂) st sub = .ok res) ∧ MRes E den t₁ t₂ res P₁ P₂ := by
  rcases inv with ⟨rfl, h⟩ | ⟨a, p₁, p₂, rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl
  · -- equal fields: the open literal, if any, is the supertype
    rcases g₁ with rfl | rfl
    · refine ⟨_, fun _ _ => ?_, Or.inr (Or.inr (Or.inl ⟨rfl, eqv_sub (fun s => fun tag o => (h s tag o).symm)
        fun _ => rfl⟩))⟩
      rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
      rcases g₂ with rfl | rfl <;>
        simp [fieldsTerm, Term.list, Erlang.erlang.«==/2»]
    · refine ⟨_, fun _ _ => ?_, Or.inr (Or.inl ⟨rfl, eqv_sub h fun e => by simp at e⟩)⟩
      rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
      rcases g₂ with rfl | rfl <;>
        simp [fieldsTerm, Term.list, Erlang.erlang.«==/2»]
  · refine ⟨_, fun _ _ => ?_, Or.inl ⟨a, p₁, p₂, rfl, h⟩⟩
    rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
    rcases g₁ with rfl | rfl <;> rcases g₂ with rfl | rfl <;>
      simp [fieldsTerm, Term.list]
  · by_cases oc : t₁ = "open" ∧ t₂ = "closed"
    · obtain ⟨rfl, rfl⟩ := oc
      refine ⟨_, fun _ _ => ?_, Or.inr (Or.inr (Or.inr rfl))⟩
      rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
      simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Lynx.Except.andAlso]
    · refine ⟨_, fun _ _ => ?_, Or.inr (Or.inl ⟨rfl, h (tags_open g₁ g₂ oc)⟩)⟩
      rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
      rcases g₁ with rfl | rfl <;> rcases g₂ with rfl | rfl <;>
        simp_all [fieldsTerm, Term.list, Erlang.erlang.«==/2», Lynx.Except.andAlso]
  · by_cases oc : t₂ = "open" ∧ t₁ = "closed"
    · obtain ⟨rfl, rfl⟩ := oc
      refine ⟨_, fun _ _ => ?_, Or.inr (Or.inr (Or.inr rfl))⟩
      rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
      simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Lynx.Except.andAlso]
    · refine ⟨_, fun _ _ => ?_, Or.inr (Or.inr (Or.inl ⟨rfl, h (tags_open g₂ g₁ oc)⟩))⟩
      rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
      rcases g₁ with rfl | rfl <;> rcases g₂ with rfl | rfl <;>
        simp_all [fieldsTerm, Term.list, Erlang.erlang.«==/2», Lynx.Except.andAlso]
  · refine ⟨_, fun _ _ => ?_, Or.inr (Or.inr (Or.inr rfl))⟩
    rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
    rcases g₁ with rfl | rfl <;> rcases g₂ with rfl | rfl <;>
      simp [fieldsTerm, Term.list]

theorem mres_end (d : Dispatcher) {sub : Term} (t₁ t₂ : String) (g₁ : t₁ = "open" ∨ t₁ = "closed") (g₂ : t₂ = "open" ∨ t₂ = "closed")
    {st : Term} {P₁ P₂ : List (Term × Term)} (inv : MInv E den t₁ t₂ st P₁ P₂) :
    ∃ res, Elixir.Module.Types.Descr.«opt_map_union_strategy/6» d (fieldsTerm []) (fieldsTerm []) (.atom t₁)
      (.atom t₂) st sub = .ok res ∧ MRes E den t₁ t₂ res P₁ P₂ :=
  let ⟨res, run, mr⟩ := mres_endF (sub := sub) (fun _ : Unit => True) (fun _ => d) t₁ t₂ g₁ g₂ inv
  ⟨res, run () trivial, mr⟩

theorem fsem_append_notin {tag s : String} {A B : List (Term × Term)} (h : mapLookup B (.atom s) = Option.none)
    (o : Option V) : FSem den (Term.atom tag) (A ++ B) s o ↔ FSem den (Term.atom tag) A s o := by
  unfold FSem TagSem
  rw [lookup_append, h]
  cases mapLookup A (.atom s) <;> simp

/-- Fields of the first literal beyond the second, which is open, keep the first a subtype. -/
theorem left_extend {t₁ : String} {P₁ P₂ r₁ : List (Term × Term)}
    (h : ∀ s o, FSem den (.atom t₁) P₁ s o → FSem den (.atom "open") P₂ s o)
    (fresh : ∀ e ∈ r₁, ∀ s : String, e.1 = .atom s → mapLookup P₂ (.atom s) = Option.none) :
    ∀ s o, FSem den (Term.atom t₁) (P₁ ++ r₁) s o → FSem den (Term.atom "open") P₂ s o := by
  intro s o hs
  cases e : mapLookup P₂ (.atom s) with
  | none => exact (fsem_none e o).mpr (Or.inl rfl)
  | some f =>
    have notin : mapLookup r₁ (.atom s) = Option.none :=
      lookup_none fun x mx ex => by rw [fresh x mx s ex] at e; cases e
    exact h s o ((fsem_append_notin notin o).mp hs)

/-- Left subtypes from the walked fields of literals equal everywhere but at one key. -/
theorem one_key_sub {t₁ t₂ a : String} {P₁ P₂ : List (Term × Term)} {p₁ p₂ : Term}
    (l₁ : mapLookup P₁ (.atom a) = some p₁) (l₂ : mapLookup P₂ (.atom a) = some p₂)
    (eqv : ∀ s, s ≠ a → EqvK den P₁ P₂ s) (sub : ∀ o, FieldSem den p₁ o → FieldSem den p₂ o) (tags : t₁ = "open" → t₂ = "open") :
    ∀ s o, FSem den (.atom t₁) P₁ s o → FSem den (.atom t₂) P₂ s o := by
  intro s o h
  by_cases e : s = a
  · subst e
    unfold FSem TagSem at h ⊢
    rw [l₁] at h; rw [l₂]
    exact sub o h
  · exact (eqv s e t₂ o).mp (fsem_tag_mono tags h)

/-- The walk ends on the second fields first. -/
theorem mres_tail₁F (_ef : OptBase E V den K) {ι : Type} {I : ι → Prop} {ds : ι → Dispatcher} {sub : Term}
    (hsub : SubOkF E den I ds sub) (t₁ t₂ : String) (g₁ : t₁ = "open" ∨ t₁ = "closed")
    (g₂ : t₂ = "open" ∨ t₂ = "closed") {st : Term} {P₁ P₂ : List (Term × Term)} (x : Term × Term)
    (xs : List (Term × Term)) (inv : MInv E den t₁ t₂ st P₁ P₂)
    (fresh : ∀ e ∈ x :: xs, ∀ s : String, e.1 = .atom s → mapLookup P₂ (.atom s) = Option.none) :
    ∃ res, (∀ i, I i → Elixir.Module.Types.Descr.«opt_map_union_strategy/6» (ds i) (fieldsTerm (x :: xs)) (fieldsTerm [])
      (Term.atom t₁) (Term.atom t₂) st sub = .ok res) ∧ MRes E den t₁ t₂ res (P₁ ++ x :: xs) (P₂ ++ []) := by
  obtain ⟨k, v⟩ := x
  have none : MRes E den t₁ t₂ (Term.atom "none") (P₁ ++ (k, v) :: xs) (P₂ ++ []) := Or.inr (Or.inr (Or.inr rfl))
  rcases g₂ with rfl | rfl
  · rcases inv with ⟨rfl, h⟩ | ⟨a, p₁, p₂, rfl, et, hp₁, hp₂, l₁, l₂, eqv⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl
    · refine ⟨_, fun i hi => ?_, Or.inr (Or.inl ⟨rfl, by
        simpa using left_extend (eqv_sub h (fun _ => rfl)) fresh⟩)⟩
      rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
      rcases g₁ with rfl | rfl <;>
        simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Lynx.Except.andAlso,
          Erlang.erlang.«=:=/2»]
    · obtain ⟨b, run, sound⟩ := hsub _ _ hp₁ hp₂
      cases b
      · refine ⟨_, fun i hi => ?_, none⟩
        rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
        rcases g₁ with rfl | rfl <;>
          simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Lynx.Except.andAlso,
            run i hi, boolAtom, Erlang.erlang.«/=/2»]
      · refine ⟨_, fun i hi => ?_, Or.inr (Or.inl ⟨rfl, by
          simpa using left_extend (one_key_sub l₁ l₂ eqv (sound rfl) (fun _ => rfl)) fresh⟩)⟩
        rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
        rcases g₁ with rfl | rfl <;>
          simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Lynx.Except.andAlso,
            run i hi, boolAtom, Erlang.erlang.«/=/2»]
    · refine ⟨_, fun i hi => ?_, Or.inr (Or.inl ⟨rfl, by simpa using left_extend (h fun _ => rfl) fresh⟩)⟩
      rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
      rcases g₁ with rfl | rfl <;>
        simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Lynx.Except.andAlso,
          Erlang.erlang.«=:=/2»]
    all_goals
      refine ⟨_, fun i hi => ?_, none⟩
      rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
      rcases g₁ with rfl | rfl <;>
        simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Lynx.Except.andAlso,
          Erlang.erlang.«=:=/2»]
  · refine ⟨_, fun i hi => ?_, none⟩
    rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
    rcases inv with ⟨rfl, h⟩ | ⟨a, p₁, p₂, rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl <;>
    rcases g₁ with rfl | rfl <;>
      simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Lynx.Except.andAlso,
        Erlang.erlang.«=:=/2», Erlang.erlang.«/=/2»]

theorem mres_tail₁ (ef : OptBase E V den K) {m : Nat} {sub : Term} (hsub : SubOk E den (D m) sub) (t₁ t₂ : String) (g₁ : t₁ = "open" ∨ t₁ = "closed")
    (g₂ : t₂ = "open" ∨ t₂ = "closed") {st : Term} {P₁ P₂ : List (Term × Term)} (x : Term × Term)
    (xs : List (Term × Term)) (inv : MInv E den t₁ t₂ st P₁ P₂)
    (fresh : ∀ e ∈ x :: xs, ∀ s : String, e.1 = .atom s → mapLookup P₂ (.atom s) = Option.none) :
    ∃ res, Elixir.Module.Types.Descr.«opt_map_union_strategy/6» (D m) (fieldsTerm (x :: xs)) (fieldsTerm [])
      (Term.atom t₁) (Term.atom t₂) st sub = .ok res ∧ MRes E den t₁ t₂ res (P₁ ++ x :: xs) (P₂ ++ []) :=
  let ⟨res, run, mr⟩ := mres_tail₁F ef hsub.toF t₁ t₂ g₁ g₂ x xs inv fresh
  ⟨res, run () trivial, mr⟩

theorem EqvK.symm {P₁ P₂ : List (Term × Term)} {s : String} (h : EqvK den P₁ P₂ s) : EqvK den P₂ P₁ s :=
  fun tag o => (h tag o).symm

/-- The walk ends on the first fields first. -/
theorem mres_tail₂F (_ef : OptBase E V den K) {ι : Type} {I : ι → Prop} {ds : ι → Dispatcher} {sub : Term}
    (hsub : SubOkF E den I ds sub) (t₁ t₂ : String) (g₁ : t₁ = "open" ∨ t₁ = "closed")
    (g₂ : t₂ = "open" ∨ t₂ = "closed") {st : Term} {P₁ P₂ : List (Term × Term)} (y : Term × Term)
    (ys : List (Term × Term)) (inv : MInv E den t₁ t₂ st P₁ P₂)
    (fresh : ∀ e ∈ y :: ys, ∀ s : String, e.1 = .atom s → mapLookup P₁ (.atom s) = Option.none) :
    ∃ res, (∀ i, I i → Elixir.Module.Types.Descr.«opt_map_union_strategy/6» (ds i) (fieldsTerm []) (fieldsTerm (y :: ys))
      (Term.atom t₁) (Term.atom t₂) st sub = .ok res) ∧ MRes E den t₁ t₂ res (P₁ ++ []) (P₂ ++ y :: ys) := by
  obtain ⟨k, v⟩ := y
  have none : MRes E den t₁ t₂ (Term.atom "none") (P₁ ++ []) (P₂ ++ (k, v) :: ys) := Or.inr (Or.inr (Or.inr rfl))
  rcases g₁ with rfl | rfl
  · rcases inv with ⟨rfl, h⟩ | ⟨a, p₁, p₂, rfl, et, hp₁, hp₂, l₁, l₂, eqv⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl
    · refine ⟨_, fun i hi => ?_, Or.inr (Or.inr (Or.inl ⟨rfl, by
        simpa using left_extend (eqv_sub (fun s => (h s).symm) (fun _ => rfl)) fresh⟩))⟩
      rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
      rcases g₂ with rfl | rfl <;>
        simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Lynx.Except.andAlso,
          Erlang.erlang.«=:=/2»]
    · obtain ⟨b, run, sound⟩ := hsub _ _ hp₂ hp₁
      cases b
      · refine ⟨_, fun i hi => ?_, none⟩
        rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
        rcases g₂ with rfl | rfl <;>
          simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Lynx.Except.andAlso,
            run i hi, boolAtom, Erlang.erlang.«/=/2»]
      · refine ⟨_, fun i hi => ?_, Or.inr (Or.inr (Or.inl ⟨rfl, by
          simpa using left_extend (one_key_sub l₂ l₁ (fun s ne => (eqv s ne).symm) (sound rfl) (fun _ => rfl))
            fresh⟩))⟩
        rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
        rcases g₂ with rfl | rfl <;>
          simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Lynx.Except.andAlso,
            run i hi, boolAtom, Erlang.erlang.«/=/2»]
    · refine ⟨_, fun i hi => ?_, none⟩
      rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
      rcases g₂ with rfl | rfl <;>
        simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Lynx.Except.andAlso,
          Erlang.erlang.«=:=/2»]
    · refine ⟨_, fun i hi => ?_, Or.inr (Or.inr (Or.inl ⟨rfl, by
        simpa using left_extend (h fun _ => rfl) fresh⟩))⟩
      rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
      rcases g₂ with rfl | rfl <;>
        simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Lynx.Except.andAlso,
          Erlang.erlang.«=:=/2»]
    · refine ⟨_, fun i hi => ?_, none⟩
      rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
      rcases g₂ with rfl | rfl <;>
        simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Lynx.Except.andAlso]
  · refine ⟨_, fun i hi => ?_, none⟩
    rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
    rcases inv with ⟨rfl, h⟩ | ⟨a, p₁, p₂, rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl <;>
    rcases g₂ with rfl | rfl <;>
      simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Lynx.Except.andAlso,
        Erlang.erlang.«=:=/2», Erlang.erlang.«/=/2»]

theorem mres_tail₂ (ef : OptBase E V den K) {m : Nat} {sub : Term} (hsub : SubOk E den (D m) sub) (t₁ t₂ : String) (g₁ : t₁ = "open" ∨ t₁ = "closed")
    (g₂ : t₂ = "open" ∨ t₂ = "closed") {st : Term} {P₁ P₂ : List (Term × Term)} (y : Term × Term)
    (ys : List (Term × Term)) (inv : MInv E den t₁ t₂ st P₁ P₂)
    (fresh : ∀ e ∈ y :: ys, ∀ s : String, e.1 = .atom s → mapLookup P₁ (.atom s) = Option.none) :
    ∃ res, Elixir.Module.Types.Descr.«opt_map_union_strategy/6» (D m) (fieldsTerm []) (fieldsTerm (y :: ys))
      (Term.atom t₁) (Term.atom t₂) st sub = .ok res ∧ MRes E den t₁ t₂ res (P₁ ++ []) (P₂ ++ y :: ys) :=
  let ⟨res, run, mr⟩ := mres_tail₂F ef hsub.toF t₁ t₂ g₁ g₂ y ys inv fresh
  ⟨res, run () trivial, mr⟩

/-- A key of the first fields only, below the remaining keys of an open second literal. -/
theorem snoc_left {t₁ : String} {P₁ P₂ : List (Term × Term)} {a : String} {v : Term}
    (h : ∀ s o, FSem den (.atom t₁) P₁ s o → FSem den (.atom "open") P₂ s o) (fresh : mapLookup P₂ (.atom a) = Option.none)
    (below : ∀ e ∈ P₁, Term.compare (Term.fuel e.1 (.atom a)) e.1 (.atom a) = .lt) :
    ∀ s o, FSem den (Term.atom t₁) (P₁ ++ [(Term.atom a, v)]) s o → FSem den (Term.atom "open") P₂ s o := by
  intro s o hs
  rw [fsem_snoc below] at hs
  by_cases e : a = s
  · subst e; exact (fsem_none fresh o).mpr (Or.inl rfl)
  · rw [ite_eq_right e] at hs; exact h s o hs

/-- A key of both fields, the first allowing less. -/
theorem snoc_both {t₁ t₂ : String} {P₁ P₂ : List (Term × Term)} {a : String} {v₁ v₂ : Term}
    (h : ∀ s o, FSem den (.atom t₁) P₁ s o → FSem den (.atom t₂) P₂ s o) (sub : ∀ o, FieldSem den v₁ o → FieldSem den v₂ o)
    (b₁ : ∀ e ∈ P₁, Term.compare (Term.fuel e.1 (.atom a)) e.1 (.atom a) = .lt) (b₂ : ∀ e ∈ P₂, Term.compare (Term.fuel e.1 (.atom a)) e.1 (.atom a) = .lt) :
    ∀ s o, FSem den (Term.atom t₁) (P₁ ++ [(Term.atom a, v₁)]) s o → FSem den (Term.atom t₂) (P₂ ++ [(Term.atom a, v₂)]) s o := by
  intro s o hs
  rw [fsem_snoc b₁] at hs
  rw [fsem_snoc b₂]
  by_cases e : a = s
  · rw [ite_eq_left e] at hs ⊢; exact sub o hs
  · rw [ite_eq_right e] at hs ⊢; exact h s o hs

theorem eqv_snoc {P₁ P₂ : List (Term × Term)} {a : String} {v₁ v₂ : Term} {s : String}
    (b₁ : ∀ e ∈ P₁, Term.compare (Term.fuel e.1 (.atom a)) e.1 (.atom a) = .lt) (b₂ : ∀ e ∈ P₂, Term.compare (Term.fuel e.1 (.atom a)) e.1 (.atom a) = .lt)
    (h : a ≠ s → EqvK den P₁ P₂ s) (same : a = s → ∀ o, FieldSem den v₁ o ↔ FieldSem den v₂ o) :
    EqvK den (P₁ ++ [(Term.atom a, v₁)]) (P₂ ++ [(Term.atom a, v₂)]) s := by
  intro tag o
  rw [fsem_snoc b₁, fsem_snoc b₂]
  by_cases e : a = s
  · rw [ite_eq_left e, ite_eq_left e]; exact same e o
  · rw [ite_eq_right e, ite_eq_right e]; exact h e tag o

theorem lookup_snoc_ne {P : List (Term × Term)} {a c : String} {v : Term} (ne : a ≠ c)
    (below : ∀ e ∈ P, Term.compare (Term.fuel e.1 (.atom a)) e.1 (.atom a) = .lt) :
    mapLookup (P ++ [(Term.atom a, v)]) (Term.atom c) = mapLookup P (Term.atom c) := by
  rw [lookup_snoc below, ite_eq_right ne]

/-- `opt_map_union_strategy/5` walks the fields of two map literals, keeping what its status says. -/
theorem mwalkF (ef : OptBase E V den K) {ι : Type} {I : ι → Prop} {ds : ι → Dispatcher} {sub : Term}
    (hsub : SubOkF E den I ds sub) (t₁ t₂ : String) (g₁ : t₁ = "open" ∨ t₁ = "closed")
    (g₂ : t₂ = "open" ∨ t₂ = "closed") :
    ∀ N (r₁ r₂ P₁ P₂ : List (Term × Term)) (st : Term), r₁.length + r₂.length ≤ N →
      FieldsV E (P₁ ++ r₁) → FieldsV E (P₂ ++ r₂) → (∀ x ∈ P₁ ++ P₂, ∀ y ∈ r₁ ++ r₂, Term.compare (Term.fuel x.1 y.1) x.1 y.1 = .lt) →
      MInv E den t₁ t₂ st P₁ P₂ →
      ∃ res, (∀ i, I i → Elixir.Module.Types.Descr.«opt_map_union_strategy/6» (ds i) (fieldsTerm r₁) (fieldsTerm r₂)
        (.atom t₁) (Term.atom t₂) st sub = .ok res) ∧ MRes E den t₁ t₂ res (P₁ ++ r₁) (P₂ ++ r₂) := by
  intro N
  induction N with
  | zero =>
    intro r₁ r₂ P₁ P₂ st size _ _ _ inv
    have : r₁ = [] ∧ r₂ = [] := by constructor <;> (apply List.eq_nil_of_length_eq_zero; omega)
    obtain ⟨rfl, rfl⟩ := this
    simpa using mres_endF I ds t₁ t₂ g₁ g₂ inv
  | succ N ih =>
    intro r₁ r₂ P₁ P₂ st size s₁ s₂ below inv
    have fresh₁ : ∀ e ∈ r₁, ∀ s : String, e.1 = .atom s → mapLookup P₂ (.atom s) = Option.none :=
      fun e me s es => lookup_below fun x mx => by rw [← es]; exact below x (by simp [mx]) e (by simp [me])
    have fresh₂ : ∀ e ∈ r₂, ∀ s : String, e.1 = .atom s → mapLookup P₁ (.atom s) = Option.none :=
      fun e me s es => lookup_below fun x mx => by rw [← es]; exact below x (by simp [mx]) e (by simp [me])
    match r₁, r₂ with
    | [], [] => simpa using mres_endF I ds t₁ t₂ g₁ g₂ inv
    | x :: xs, [] => exact mres_tail₁F ef hsub t₁ t₂ g₁ g₂ x xs inv fresh₁
    | [], y :: ys => exact mres_tail₂F ef hsub t₁ t₂ g₁ g₂ y ys inv fresh₂
    | (k₁, v₁) :: xs, (k₂, v₂) :: ys =>
      obtain ⟨a, rfl⟩ := (s₁.1 (k₁, v₁) (by simp)).1
      obtain ⟨b, rfl⟩ := (s₂.1 (k₂, v₂) (by simp)).1
      have hv₁ : FieldValue E v₁ := (s₁.1 (.atom a, v₁) (by simp)).2
      have hv₂ : FieldValue E v₂ := (s₂.1 (.atom b, v₂) (by simp)).2
      have sx := fieldsV_head (fieldsV_suffix s₁)
      have sy := fieldsV_head (fieldsV_suffix s₂)
      have a₁ : ∀ e ∈ P₁, Term.compare (Term.fuel e.1 (.atom a)) e.1 (.atom a) = .lt := fun e me =>
        below e (by simp [me]) (.atom a, v₁) (by simp)
      have a₂ : ∀ e ∈ P₂, Term.compare (Term.fuel e.1 (.atom a)) e.1 (.atom a) = .lt := fun e me =>
        below e (by simp [me]) (.atom a, v₁) (by simp)
      have b₁ : ∀ e ∈ P₁, Term.compare (Term.fuel e.1 (.atom b)) e.1 (.atom b) = .lt := fun e me =>
        below e (by simp [me]) (.atom b, v₂) (by simp)
      have b₂ : ∀ e ∈ P₂, Term.compare (Term.fuel e.1 (.atom b)) e.1 (.atom b) = .lt := fun e me =>
        below e (by simp [me]) (.atom b, v₂) (by simp)
      simp only [List.length_cons] at size
      have none₀ : MRes E den t₁ t₂ (Term.atom "none") (P₁ ++ (Term.atom a, v₁) :: xs) (P₂ ++ (Term.atom b, v₂) :: ys) :=
        Or.inr (Or.inr (Or.inr rfl))
      rcases cmp : Term.compare (Term.fuel (.atom a) (.atom b)) (.atom a) (.atom b)
      · -- a key only in the first literal
        have above : ∀ y ∈ (Term.atom b, v₂) :: ys, Term.compare (Term.fuel (.atom a) y.1) (.atom a) y.1 = .lt := by
          intro y my
          rcases List.mem_cons.mp my with rfl | my
          · exact cmp
          · exact cmp_lt_trans cmp (sy y my)
        have recur : ∀ st', MInv E den t₁ t₂ st' (P₁ ++ [(Term.atom a, v₁)]) P₂ → ∃ res,
            (∀ i, I i → Elixir.Module.Types.Descr.«opt_map_union_strategy/6» (ds i) (fieldsTerm xs)
              (fieldsTerm ((.atom b, v₂) :: ys)) (.atom t₁) (.atom t₂) st' sub = .ok res) ∧
            MRes E den t₁ t₂ res (P₁ ++ (Term.atom a, v₁) :: xs) (P₂ ++ (Term.atom b, v₂) :: ys) := by
          intro st' inv'
          obtain ⟨res, run, mr⟩ := ih xs _ (P₁ ++ [(Term.atom a, v₁)]) P₂ st' (by simp; omega) (by simpa using s₁) s₂
            (fun x mx y my => by
              simp only [List.mem_append, List.mem_singleton] at mx
              rcases mx with (mx | rfl) | mx
              · exact below x (by simp [mx]) y (by rcases List.mem_append.mp my with h | h <;> simp [h])
              · simp only [List.mem_append] at my
                rcases my with my | my
                · exact sx y my
                · exact above y my
              · exact below x (by simp [mx]) y (by rcases List.mem_append.mp my with h | h <;> simp [h])) inv'
          exact ⟨res, run, by simpa using mr⟩
        rcases g₂ with rfl | rfl
        · rcases inv with ⟨rfl, h⟩ | ⟨c, p₁, p₂, rfl, et, hp₁, hp₂, l₁, l₂, eqv⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl
          · obtain ⟨res, run, mr⟩ := recur (.atom "left_subtype_of_right")
              (Or.inr (Or.inr (Or.inl ⟨rfl, fun _ => snoc_left (eqv_sub h fun _ => rfl) (lookup_below a₂) a₁⟩)))
            refine ⟨res, fun i hi => ?_, mr⟩
            have run := run i hi
            rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
            simp [fieldsTerm, Term.list, Erlang.erlang.«</2», cmp, Erlang.erlang.«/=/2»] at run ⊢
            exact run
          · obtain ⟨bs, runb, sound⟩ := hsub _ _ hp₁ hp₂
            cases bs
            · refine ⟨_, fun i hi => ?_, none₀⟩
              rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
              simp [fieldsTerm, Term.list, Erlang.erlang.«</2», cmp, Erlang.erlang.«/=/2», runb i hi,
                boolAtom, isMember]
            · obtain ⟨res, run, mr⟩ := recur (.atom "left_subtype_of_right")
                (Or.inr (Or.inr (Or.inl ⟨rfl, fun _ => snoc_left (one_key_sub l₁ l₂ eqv (sound rfl) fun _ => rfl)
                  (lookup_below a₂) a₁⟩)))
              refine ⟨res, fun i hi => ?_, mr⟩
              have run := run i hi
              rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
              simp [fieldsTerm, Term.list, Erlang.erlang.«</2», cmp, Erlang.erlang.«/=/2», runb i hi,
                boolAtom, isMember] at run ⊢
              exact run
          · obtain ⟨res, run, mr⟩ := recur (.atom "left_subtype_of_right")
              (Or.inr (Or.inr (Or.inl ⟨rfl, fun _ => snoc_left (h fun _ => rfl) (lookup_below a₂) a₁⟩)))
            refine ⟨res, fun i hi => ?_, mr⟩
            have run := run i hi
            rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
            simp [fieldsTerm, Term.list, Erlang.erlang.«</2», cmp, Erlang.erlang.«/=/2»] at run ⊢
            exact run
          all_goals
            refine ⟨_, fun i hi => ?_, none₀⟩
            rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
            simp [fieldsTerm, Term.list, Erlang.erlang.«</2», cmp, Erlang.erlang.«/=/2»]
        · refine ⟨_, fun i hi => ?_, none₀⟩
          rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
          simp [fieldsTerm, Term.list, Erlang.erlang.«</2», cmp, Erlang.erlang.«/=/2»]
      · -- a key of both literals
        have ab : a = b := Std.compare_eq_iff_eq.mp (by rw [← atoms_cmp]; exact cmp)
        subst ab
        have notLt : ¬(Term.compare (Term.fuel (.atom a) (.atom a)) (.atom a) (.atom a)).isLT = Bool.true := by simp
        have notGt : ¬(Term.compare (Term.fuel (.atom a) (.atom a)) (.atom a) (.atom a)).isGT = Bool.true := by simp
        have recur : ∀ st', MInv E den t₁ t₂ st' (P₁ ++ [(Term.atom a, v₁)]) (P₂ ++ [(Term.atom a, v₂)]) → ∃ res,
            (∀ i, I i → Elixir.Module.Types.Descr.«opt_map_union_strategy/6» (ds i) (fieldsTerm xs) (fieldsTerm ys) (.atom t₁)
              (.atom t₂) st' sub = .ok res) ∧
            MRes E den t₁ t₂ res (P₁ ++ (Term.atom a, v₁) :: xs) (P₂ ++ (Term.atom a, v₂) :: ys) := by
          intro st' inv'
          obtain ⟨res, run, mr⟩ := ih xs ys (P₁ ++ [(Term.atom a, v₁)]) (P₂ ++ [(Term.atom a, v₂)]) st' (by omega)
            (by simpa using s₁) (by simpa using s₂)
            (fun x mx y my => by
              simp only [List.mem_append, List.mem_singleton] at mx
              have my' : y ∈ (Term.atom a, v₁) :: xs ++ (Term.atom a, v₂) :: ys := by
                rcases List.mem_append.mp my with h | h <;> simp [h]
              have ka : ∀ y ∈ xs ++ ys, Term.compare (Term.fuel (Term.atom a) y.1) (Term.atom a) y.1 = .lt := fun y my => by
                rcases List.mem_append.mp my with h | h
                · exact sx y h
                · exact sy y h
              rcases mx with (mx | rfl) | (mx | rfl)
              · exact below x (by simp [mx]) y my'
              · exact ka y my
              · exact below x (by simp [mx]) y my'
              · exact ka y my) inv'
          exact ⟨res, run, by simpa using mr⟩
        have left_of : ∀ (h : (t₁ = "open" → t₂ = "open") → ∀ s o, FSem den (.atom t₁) P₁ s o → FSem den (.atom t₂) P₂ s o),
            (∀ o, FieldSem den v₁ o → FieldSem den v₂ o) →
            MInv E den t₁ t₂ (Term.atom "left_subtype_of_right") (P₁ ++ [(Term.atom a, v₁)]) (P₂ ++ [(Term.atom a, v₂)]) :=
          fun h sub => Or.inr (Or.inr (Or.inl ⟨rfl, fun pre => snoc_both (h pre) sub a₁ a₂⟩))
        have right_of : ∀ (h : (t₂ = "open" → t₁ = "open") → ∀ s o, FSem den (.atom t₂) P₂ s o → FSem den (.atom t₁) P₁ s o),
            (∀ o, FieldSem den v₂ o → FieldSem den v₁ o) →
            MInv E den t₁ t₂ (Term.atom "right_subtype_of_left") (P₁ ++ [(Term.atom a, v₁)]) (P₂ ++ [(Term.atom a, v₂)]) :=
          fun h sub => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fun pre => snoc_both (h pre) sub a₂ a₁⟩)))
        by_cases same : compareExact (fuel v₂ v₁) v₂ v₁ = .eq
        · have sv := fieldSem_exact ef hv₁ hv₂ same
          have inv' : MInv E den t₁ t₂ st (P₁ ++ [(Term.atom a, v₁)]) (P₂ ++ [(Term.atom a, v₂)]) := by
            rcases inv with ⟨rfl, h⟩ | ⟨c, p₁, p₂, rfl, et, hp₁, hp₂, l₁, l₂, eqv⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl
            · exact Or.inl ⟨rfl, fun s => eqv_snoc a₁ a₂ (fun _ => h s) fun _ => sv⟩
            · have ca : a ≠ c := by
                rintro rfl
                obtain ⟨x, mx, -⟩ := lookup_mem l₁
                have := lookup_below a₁
                rw [this] at l₁; cases l₁
              refine Or.inr (Or.inl ⟨c, p₁, p₂, rfl, et, hp₁, hp₂, by rw [lookup_snoc_ne ca a₁]; exact l₁,
                by rw [lookup_snoc_ne ca a₂]; exact l₂, fun s sc => eqv_snoc a₁ a₂ (fun _ => eqv s sc) fun _ => sv⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, fun pre => snoc_both (h pre) (fun o => (sv o).mp) a₁ a₂⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fun pre => snoc_both (h pre) (fun o => (sv o).mpr) a₂ a₁⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          obtain ⟨res, run, mr⟩ := recur st inv'
          refine ⟨res, fun i hi => ?_, mr⟩
          have run := run i hi
          rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
          simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2»,
            Erlang.erlang.«=:=/2», same] at run ⊢
          exact run
        · obtain ⟨b₁₂, run₁₂, sound₁₂⟩ := hsub _ _ hv₁ hv₂
          obtain ⟨b₂₁, run₂₁, sound₂₁⟩ := hsub _ _ hv₂ hv₁
          -- the walk once subtyping decides the status
          have bySub : ∀ (h₁ : (t₁ = "open" → t₂ = "open") → ∀ s o, FSem den (.atom t₁) P₁ s o → FSem den (.atom t₂) P₂ s o)
              (h₂ : (t₂ = "open" → t₁ = "open") → ∀ s o, FSem den (.atom t₂) P₂ s o → FSem den (.atom t₁) P₁ s o),
              ∃ res, (∀ i, I i → (if b₁₂ then Elixir.Module.Types.Descr.«opt_map_union_strategy/6» (ds i) (fieldsTerm xs)
                  (fieldsTerm ys) (.atom t₁) (.atom t₂) (.atom "left_subtype_of_right") sub
                else if b₂₁ then Elixir.Module.Types.Descr.«opt_map_union_strategy/6» (ds i) (fieldsTerm xs)
                  (fieldsTerm ys) (.atom t₁) (.atom t₂) (.atom "right_subtype_of_left") sub
                else .ok (.atom "none")) = .ok res) ∧
              MRes E den t₁ t₂ res (P₁ ++ (Term.atom a, v₁) :: xs) (P₂ ++ (Term.atom a, v₂) :: ys) := by
            intro h₁ h₂
            cases b₁₂
            · cases b₂₁
              · exact ⟨_, fun _ _ => rfl, none₀⟩
              · simpa using recur _ (right_of h₂ (sound₂₁ rfl))
            · simpa using recur _ (left_of h₁ (sound₁₂ rfl))
          rcases inv with ⟨rfl, h⟩ | ⟨c, p₁, p₂, rfl, et, hp₁, hp₂, l₁, l₂, eqv⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl
          · by_cases cond : a ≠ "__struct__" ∧ t₁ = t₂
            · obtain ⟨ns, rfl⟩ := cond
              obtain ⟨res, run, mr⟩ := recur (.tuple #[.atom "one_key_difference", .atom a, v₁, v₂])
                (Or.inr (Or.inl ⟨a, v₁, v₂, rfl, rfl, hv₁, hv₂, by rw [lookup_snoc a₁, ite_eq_left rfl],
                  by rw [lookup_snoc a₂, ite_eq_left rfl],
                  fun s sa => eqv_snoc a₁ a₂ (fun _ => h s) fun e => absurd e.symm sa⟩))
              refine ⟨res, fun i hi => ?_, mr⟩
              have run := run i hi
              rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
              simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2»,
                Erlang.erlang.«/=/2», Erlang.erlang.«=:=/2», same, Erlang.erlang.«==/2», Lynx.Except.andAlso,
                ns] at run ⊢
              exact run
            · obtain ⟨res, run, mr⟩ := bySub (fun pre => eqv_sub h pre) (fun pre => eqv_sub (fun s => (h s).symm) pre)
              refine ⟨res, fun i hi => ?_, mr⟩
              have run := run i hi
              rw [← run, Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
              have cond' : (Term.compare (Term.fuel (.atom a) (.atom "__struct__")) (.atom a) (.atom "__struct__") = .eq) ∨ t₁ ≠ t₂ := by
                by_cases e : a = "__struct__"
                · left; subst e; exact compare_self _
                · right; intro ht; exact cond ⟨e, ht⟩
              rcases cond' with c' | c'
              · simp [fieldsTerm, Term.list, Lynx.Except.guard, Erlang.erlang.«</2», Erlang.erlang.«>/2»,
                  Erlang.erlang.«/=/2», Erlang.erlang.«=:=/2», same, Lynx.Except.andAlso, c',
                  run₁₂ i hi, run₂₁ i hi, boolAtom]
                cases b₁₂ <;> cases b₂₁ <;> simp
              · simp [fieldsTerm, Term.list, Lynx.Except.guard, Erlang.erlang.«</2», Erlang.erlang.«>/2»,
                  Erlang.erlang.«/=/2», Erlang.erlang.«=:=/2», same, Erlang.erlang.«==/2», Lynx.Except.andAlso, c',
                  run₁₂ i hi, run₂₁ i hi, boolAtom]
                by_cases e : a = "__struct__" <;> cases b₁₂ <;> cases b₂₁ <;> simp [e]
          · obtain ⟨c₁₂, rc₁₂, sc₁₂⟩ := hsub _ _ hp₁ hp₂
            obtain ⟨c₂₁, rc₂₁, sc₂₁⟩ := hsub _ _ hp₂ hp₁
            have go : ∃ res, (∀ i, I i → (if c₁₂ && b₁₂ then Elixir.Module.Types.Descr.«opt_map_union_strategy/6» (ds i)
                  (fieldsTerm xs) (fieldsTerm ys) (.atom t₁) (.atom t₂) (.atom "left_subtype_of_right") sub
                else if c₂₁ && b₂₁ then Elixir.Module.Types.Descr.«opt_map_union_strategy/6» (ds i) (fieldsTerm xs)
                  (fieldsTerm ys) (.atom t₁) (.atom t₂) (.atom "right_subtype_of_left") sub
                else .ok (.atom "none")) = .ok res) ∧
                MRes E den t₁ t₂ res (P₁ ++ (Term.atom a, v₁) :: xs) (P₂ ++ (Term.atom a, v₂) :: ys) := by
              by_cases l : c₁₂ && b₁₂
              · simp only [Bool.and_eq_true] at l
                obtain ⟨e₁, e₂⟩ := l
                subst e₁ e₂
                simpa using recur _ (left_of (fun pre => one_key_sub l₁ l₂ eqv (sc₁₂ rfl) pre) (sound₁₂ rfl))
              · by_cases r : c₂₁ && b₂₁
                · simp only [Bool.and_eq_true] at r
                  obtain ⟨e₁, e₂⟩ := r
                  subst e₁ e₂
                  simpa [l] using recur _
                    (right_of (fun pre => one_key_sub l₂ l₁ (fun s ne => (eqv s ne).symm) (sc₂₁ rfl) pre) (sound₂₁ rfl))
                · exact ⟨_, fun _ _ => by simp [l, r], none₀⟩
            obtain ⟨res, run, mr⟩ := go
            refine ⟨res, fun i hi => ?_, mr⟩
            have run := run i hi
            rw [← run, Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
            simp [fieldsTerm, Term.list, Lynx.Except.guard, Erlang.erlang.«</2», Erlang.erlang.«>/2»,
              Erlang.erlang.«/=/2», Erlang.erlang.«=:=/2», same, Lynx.Except.andAlso,
              run₁₂ i hi, run₂₁ i hi, rc₁₂ i hi, rc₂₁ i hi, boolAtom]
            cases c₁₂ <;> cases b₁₂ <;> cases c₂₁ <;> cases b₂₁ <;> simp
          · have go : ∃ res, (∀ i, I i → (if b₁₂ then Elixir.Module.Types.Descr.«opt_map_union_strategy/6» (ds i)
                  (fieldsTerm xs) (fieldsTerm ys) (.atom t₁) (.atom t₂) (.atom "left_subtype_of_right") sub
                else .ok (.atom "none")) = .ok res) ∧
                MRes E den t₁ t₂ res (P₁ ++ (Term.atom a, v₁) :: xs) (P₂ ++ (Term.atom a, v₂) :: ys) := by
              cases b₁₂
              · exact ⟨_, fun _ _ => rfl, none₀⟩
              · simpa using recur _ (left_of h (sound₁₂ rfl))
            obtain ⟨res, run, mr⟩ := go
            refine ⟨res, fun i hi => ?_, mr⟩
            have run := run i hi
            rw [← run, Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
            simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2»,
              Erlang.erlang.«=:=/2», same,
              run₁₂ i hi, boolAtom, isMember]
            cases b₁₂ <;> simp
          · have go : ∃ res, (∀ i, I i → (if b₂₁ then Elixir.Module.Types.Descr.«opt_map_union_strategy/6» (ds i)
                  (fieldsTerm xs) (fieldsTerm ys) (.atom t₁) (.atom t₂) (.atom "right_subtype_of_left") sub
                else .ok (.atom "none")) = .ok res) ∧
                MRes E den t₁ t₂ res (P₁ ++ (Term.atom a, v₁) :: xs) (P₂ ++ (Term.atom a, v₂) :: ys) := by
              cases b₂₁
              · exact ⟨_, fun _ _ => rfl, none₀⟩
              · simpa using recur _ (right_of h (sound₂₁ rfl))
            obtain ⟨res, run, mr⟩ := go
            refine ⟨res, fun i hi => ?_, mr⟩
            have run := run i hi
            rw [← run, Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
            simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2»,
              Erlang.erlang.«=:=/2», same,
              run₂₁ i hi, boolAtom, isMember]
            cases b₂₁ <;> simp
          · refine ⟨_, fun i hi => ?_, none₀⟩
            rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
            simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2»,
              Erlang.erlang.«=:=/2», same]
      · -- a key only in the second literal
        have cmp' : Term.compare (Term.fuel (.atom b) (.atom a)) (.atom b) (.atom a) = .lt := Lynx.Term.compare_gt_iff_lt.mp cmp
        have above : ∀ y ∈ (Term.atom a, v₁) :: xs, Term.compare (Term.fuel (.atom b) y.1) (.atom b) y.1 = .lt := by
          intro y my
          rcases List.mem_cons.mp my with rfl | my
          · exact cmp'
          · exact cmp_lt_trans cmp' (sx y my)
        have recur : ∀ st', MInv E den t₁ t₂ st' P₁ (P₂ ++ [(Term.atom b, v₂)]) → ∃ res,
            (∀ i, I i → Elixir.Module.Types.Descr.«opt_map_union_strategy/6» (ds i) (fieldsTerm ((.atom a, v₁) :: xs))
              (fieldsTerm ys) (.atom t₁) (.atom t₂) st' sub = .ok res) ∧
            MRes E den t₁ t₂ res (P₁ ++ (Term.atom a, v₁) :: xs) (P₂ ++ (Term.atom b, v₂) :: ys) := by
          intro st' inv'
          obtain ⟨res, run, mr⟩ := ih _ ys P₁ (P₂ ++ [(Term.atom b, v₂)]) st' (by simp; omega) s₁ (by simpa using s₂)
            (fun x mx y my => by
              simp only [List.mem_append, List.mem_singleton] at mx
              rcases mx with mx | (mx | rfl)
              · exact below x (by simp [mx]) y (by
                  simp only [List.mem_append, List.mem_cons] at my; rcases my with (h | h) | h <;> simp [h])
              · exact below x (by simp [mx]) y (by
                  simp only [List.mem_append, List.mem_cons] at my; rcases my with (h | h) | h <;> simp [h])
              · simp only [List.mem_append] at my
                rcases my with my | my
                · exact above y my
                · exact sy y my) inv'
          exact ⟨res, run, by simpa using mr⟩
        rcases g₁ with rfl | rfl
        · rcases inv with ⟨rfl, h⟩ | ⟨c, p₁, p₂, rfl, et, hp₁, hp₂, l₁, l₂, eqv⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl
          · obtain ⟨res, run, mr⟩ := recur (.atom "right_subtype_of_left")
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fun _ =>
                snoc_left (eqv_sub (fun s => (h s).symm) fun _ => rfl) (lookup_below b₁) b₂⟩))))
            refine ⟨res, fun i hi => ?_, mr⟩
            have run := run i hi
            rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
            simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp,
              Erlang.erlang.«/=/2»] at run ⊢
            exact run
          · obtain ⟨bs, runb, sound⟩ := hsub _ _ hp₂ hp₁
            cases bs
            · refine ⟨_, fun i hi => ?_, none₀⟩
              rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
              simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp,
                Erlang.erlang.«/=/2», runb i hi, boolAtom, isMember]
            · obtain ⟨res, run, mr⟩ := recur (.atom "right_subtype_of_left")
                (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fun _ =>
                  snoc_left (one_key_sub l₂ l₁ (fun s ne => (eqv s ne).symm) (sound rfl) fun _ => rfl)
                    (lookup_below b₁) b₂⟩))))
              refine ⟨res, fun i hi => ?_, mr⟩
              have run := run i hi
              rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
              simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp,
                Erlang.erlang.«/=/2», runb i hi, boolAtom, isMember] at run ⊢
              exact run
          · refine ⟨_, fun i hi => ?_, none₀⟩
            rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
            simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp,
              Erlang.erlang.«/=/2»]
          · obtain ⟨res, run, mr⟩ := recur (.atom "right_subtype_of_left")
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fun _ => snoc_left (h fun _ => rfl) (lookup_below b₁) b₂⟩))))
            refine ⟨res, fun i hi => ?_, mr⟩
            have run := run i hi
            rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
            simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp,
              Erlang.erlang.«/=/2»] at run ⊢
            exact run
          · refine ⟨_, fun i hi => ?_, none₀⟩
            rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
            simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp,
              Erlang.erlang.«/=/2»]
        · refine ⟨_, fun i hi => ?_, none₀⟩
          rw [Elixir.Module.Types.Descr.«opt_map_union_strategy/6».eq_def]
          simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp,
            Erlang.erlang.«/=/2»]


theorem mwalk (ef : OptBase E V den K) {m : Nat} {sub : Term} (hsub : SubOk E den (D m) sub) (t₁ t₂ : String) (g₁ : t₁ = "open" ∨ t₁ = "closed")
    (g₂ : t₂ = "open" ∨ t₂ = "closed") :
    ∀ N (r₁ r₂ P₁ P₂ : List (Term × Term)) (st : Term), r₁.length + r₂.length ≤ N →
      FieldsV E (P₁ ++ r₁) → FieldsV E (P₂ ++ r₂) → (∀ x ∈ P₁ ++ P₂, ∀ y ∈ r₁ ++ r₂, Term.compare (Term.fuel x.1 y.1) x.1 y.1 = .lt) →
      MInv E den t₁ t₂ st P₁ P₂ →
      ∃ res, Elixir.Module.Types.Descr.«opt_map_union_strategy/6» (D m) (fieldsTerm r₁) (fieldsTerm r₂) (.atom t₁)
        (Term.atom t₂) st sub = .ok res ∧ MRes E den t₁ t₂ res (P₁ ++ r₁) (P₂ ++ r₂) :=
  fun N r₁ r₂ P₁ P₂ st size s₁ s₂ below inv =>
    let ⟨res, run, mr⟩ := mwalkF ef hsub.toF t₁ t₂ g₁ g₂ N r₁ r₂ P₁ P₂ st size s₁ s₂ below inv
    ⟨res, run () trivial, mr⟩

/-- Storing a key a map has keeps its size. -/
theorem store_len (a : String) {f : Term} (hf : FieldValue E f) :
    ∀ {l : List (Term × Term)}, FieldsV E l → (mapLookup l (.atom a)).isSome →
      ∃ l', Erlang.orddict.«store/3» (.atom a) f (fieldsTerm l) = .ok (fieldsTerm l') ∧ List.length l' = l.length
  | [], _, h => by simp [mapLookup] at h
  | (k, v) :: t, sl, h => by
    obtain ⟨b, rfl⟩ := (sl.1 _ List.mem_cons_self).1
    have hv := (sl.1 _ List.mem_cons_self).2
    have st := fieldsV_tail sl
    have hd := fieldsV_head sl
    rcases cmp : Term.compare (Term.fuel (.atom a) (.atom b)) (.atom a) (.atom b)
    · exfalso
      have ne : b ≠ a := fun e => by subst e; exact cmp_lt_ne cmp rfl
      rw [lookup_cons_atom, ite_eq_right ne, lookup_above fun e me => cmp_lt_trans cmp (hd e me)] at h
      simp at h
    · have ab : a = b := Std.compare_eq_iff_eq.mp (by rw [← atoms_cmp]; exact cmp)
      subst ab
      refine ⟨(.atom a, f) :: t, ?_, rfl⟩
      rw [Erlang.orddict.«store/3».eq_def]
      simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2»]
    · have cmp' : Term.compare (Term.fuel (.atom b) (.atom a)) (.atom b) (.atom a) = .lt := Lynx.Term.compare_gt_iff_lt.mp cmp
      have ne : b ≠ a := fun e => by subst e; exact cmp_lt_ne cmp' rfl
      rw [lookup_cons_atom, ite_eq_right ne] at h
      obtain ⟨l', run, len⟩ := store_len a hf st h
      refine ⟨(.atom b, v) :: l', ?_, by simp [len]⟩
      rw [Erlang.orddict.«store/3».eq_def]
      simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp] at run ⊢
      simp [run]

/-- Optimized unions of element types are their unions. -/
def ElemFields (E : Term → Prop) (l : List (Term × Term)) : Prop := ∀ e ∈ l, ∃ (t : Term) (o : Bool), e.2 = .tuple #[t, boolAtom o] ∧ E t

theorem field_opt_union_valU {A B : Term → Prop} {m : Nat} (hm : K ≤ m) {f₁ f₂ : Term} {t₁ t₂ : Term} {o₁ o₂ : Bool}
    (e₁ : f₁ = .tuple #[t₁, boolAtom o₁]) (e₂ : f₂ = .tuple #[t₂, boolAtom o₂]) (h₁ : A t₁) (h₂ : B t₂)
    (S : List (Term × Term)) (oa : OptUAt A B E V den K S) :
    ∃ t, E t ∧ Elixir.Module.Types.Descr.«field_opt_union/3» (D m) f₁ f₂ (.map S) =
      .ok (.tuple #[t, boolAtom (o₁ || o₂)]) ∧
      ∀ o, FieldSem den (.tuple #[t, boolAtom (o₁ || o₂)]) o ↔ FieldSem den f₁ o ∨ FieldSem den f₂ o := by
  subst e₁ e₂
  obtain ⟨c, hc, run, sem⟩ := oa.opt_union h₁ h₂ hm
  refine ⟨c, hc, ?_, fun o => ?_⟩
  · simp only [Elixir.Module.Types.Descr.«field_opt_union/3», run]
    cases o₁ <;> cases o₂ <;> simp [boolAtom, Lynx.Except.orElse]
  · rw [fieldSem_mk, fieldSem_mk, fieldSem_mk]
    cases o with
    | none => cases o₁ <;> cases o₂ <;> simp
    | some x => simp [sem x]

/-- Optimized unions of fields, the same at every call depth from `K`. -/
theorem field_opt_union_valUni {A B : Term → Prop} {f₁ f₂ : Term} {t₁ t₂ : Term} {o₁ o₂ : Bool}
    (e₁ : f₁ = .tuple #[t₁, boolAtom o₁]) (e₂ : f₂ = .tuple #[t₂, boolAtom o₂]) (h₁ : A t₁) (h₂ : B t₂)
    (S : List (Term × Term)) (oa : OptUAt A B E V den K S) :
    ∃ t, E t ∧ (∀ m, K ≤ m → Elixir.Module.Types.Descr.«field_opt_union/3» (D m) f₁ f₂ (.map S) =
      .ok (.tuple #[t, boolAtom (o₁ || o₂)])) ∧
      ∀ o, FieldSem den (.tuple #[t, boolAtom (o₁ || o₂)]) o ↔ FieldSem den f₁ o ∨ FieldSem den f₂ o := by
  subst e₁ e₂
  obtain ⟨c, hc, run, sem⟩ := oa.opt_unionU h₁ h₂
  refine ⟨c, hc, fun m hm => ?_, fun o => ?_⟩
  · simp only [Elixir.Module.Types.Descr.«field_opt_union/3», run m hm]
    cases o₁ <;> cases o₂ <;> simp [boolAtom, Lynx.Except.orElse]
  · rw [fieldSem_mk, fieldSem_mk, fieldSem_mk]
    cases o with
    | none => cases o₁ <;> cases o₂ <;> simp
    | some x => simp [sem x]

theorem field_opt_union_val {A B : Term → Prop} {m : Nat} (hm : K ≤ m) {f₁ f₂ : Term} {t₁ t₂ : Term} {o₁ o₂ : Bool}
    (e₁ : f₁ = .tuple #[t₁, boolAtom o₁]) (e₂ : f₂ = .tuple #[t₂, boolAtom o₂]) (h₁ : A t₁) (h₂ : B t₂)
    (S : List (Term × Term)) (oa : OptAt A B E V den K S) :
    ∃ t, E t ∧ Elixir.Module.Types.Descr.«field_opt_union/3» (D m) f₁ f₂ (.map S) =
      .ok (.tuple #[t, boolAtom (o₁ || o₂)]) ∧
      ∀ o, FieldSem den (.tuple #[t, boolAtom (o₁ || o₂)]) o ↔ FieldSem den f₁ o ∨ FieldSem den f₂ o :=
  field_opt_union_valU hm e₁ e₂ h₁ h₂ S oa.toU

/-- What `opt_map_union_strategy/5` finds for two literals of value maps, and what `opt_map_union/3` makes of it. -/
def StratM (E : Term → Prop) (den : Term → V → Prop) (m : Nat) (S : List (Term × Term)) (t₁ t₂ : String) (l₁ l₂ : List (Term × Term)) (st : Term) : Prop :=
  (∃ (key v₁ v₂ f : Term) (l : List (Term × Term)), st = .tuple #[.atom "one_key_difference", key, v₁, v₂] ∧
    Elixir.Module.Types.Descr.«field_opt_union/3» (D m) v₁ v₂ (.map S) = .ok f ∧
    Erlang.orddict.«store/3» key f (fieldsTerm l₁) = .ok (fieldsTerm l) ∧ FieldsV E l ∧ ElemFields E l ∧
    l.length = l₁.length ∧
    (∃ s, key = .atom s ∧ mapLookup l₁ (.atom s) ≠ none ∧ ∀ s', s ≠ s' → mapLookup l (.atom s') = mapLookup l₁ (.atom s')) ∧
    ∀ w, MSem den (.atom t₁) l w ↔ MSem den (.atom t₁) l₁ w ∨ MSem den (.atom t₂) l₂ w) ∨
  (st = .atom "left_subtype_of_right" ∧ ∀ w, MSem den (.atom t₁) l₁ w → MSem den (.atom t₂) l₂ w) ∨
  (st = .atom "right_subtype_of_left" ∧ ∀ w, MSem den (.atom t₂) l₂ w → MSem den (.atom t₁) l₁ w) ∨
  st = .atom "none"

/-- `StratM` with the field union the same at every call depth from `K`. -/
def StratMU (E : Term → Prop) (den : Term → V → Prop) (K : Nat) (S : List (Term × Term)) (t₁ t₂ : String) (l₁ l₂ : List (Term × Term)) (st : Term) : Prop :=
  (∃ (key v₁ v₂ f : Term) (l : List (Term × Term)), st = .tuple #[.atom "one_key_difference", key, v₁, v₂] ∧
    (∀ m, K ≤ m → Elixir.Module.Types.Descr.«field_opt_union/3» (D m) v₁ v₂ (.map S) = .ok f) ∧
    Erlang.orddict.«store/3» key f (fieldsTerm l₁) = .ok (fieldsTerm l) ∧ FieldsV E l ∧ ElemFields E l ∧
    l.length = l₁.length ∧
    (∃ s, key = .atom s ∧ mapLookup l₁ (.atom s) ≠ none ∧ ∀ s', s ≠ s' → mapLookup l (.atom s') = mapLookup l₁ (.atom s')) ∧
    ∀ w, MSem den (.atom t₁) l w ↔ MSem den (.atom t₁) l₁ w ∨ MSem den (.atom t₂) l₂ w) ∨
  (st = .atom "left_subtype_of_right" ∧ ∀ w, MSem den (.atom t₁) l₁ w → MSem den (.atom t₂) l₂ w) ∨
  (st = .atom "right_subtype_of_left" ∧ ∀ w, MSem den (.atom t₂) l₂ w → MSem den (.atom t₁) l₁ w) ∨
  st = .atom "none"

theorem StratMU.toM {S : List (Term × Term)} {t₁ t₂ : String} {l₁ l₂ : List (Term × Term)} {st : Term}
    (h : StratMU E den K S t₁ t₂ l₁ l₂ st) {m : Nat} (hm : K ≤ m) : StratM E den m S t₁ t₂ l₁ l₂ st := by
  rcases h with ⟨key, v₁, v₂, f, l, e, run, rest⟩ | h | h | h
  · exact Or.inl ⟨key, v₁, v₂, f, l, e, run m hm, rest⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem fieldsTerm_eq_nil {l : List (Term × Term)} : fieldsTerm l = .nil ↔ l = [] := by
  cases l
  · simp [fieldsTerm, Term.list]
  · simp [fieldsTerm, Term.list]

/-- `opt_map_union_strategy/5` on literals of value maps. -/
theorem strat_valU {R : Term → Prop} (ef : OptBase E V den K) (inR : ∀ {a}, Ein a → R a) (rE : ∀ {a}, R a → E a)
    {ι : Type} {I : ι → Prop}
    {ds : ι → Dispatcher} {sub : Term} (hsub : SubOkF E den I ds sub) {t₁ t₂ : String} (g₁ : t₁ = "open" ∨ t₁ = "closed")
    (g₂ : t₂ = "open" ∨ t₂ = "closed") {l₁ l₂ : List (Term × Term)} (s₁₀ : FieldsV Ein l₁) (s₂₀ : FieldsV Ein l₂)
    (e₁ : ElemFields Ein l₁) (e₂ : ElemFields Ein l₂) (S : List (Term × Term)) (oa : OptUAt Ein Ein R V den K S) :
    ∃ st, (∀ i, I i → Elixir.Module.Types.Descr.«opt_map_union_strategy/6» (ds i) (fieldsTerm l₁) (fieldsTerm l₂)
      (.atom t₁) (.atom t₂) (.atom "all_equal") sub = .ok st) ∧ StratMU R den K S t₁ t₂ l₁ l₂ st := by
  have s₁ := FieldsV.mono (fun _ h => rE (inR h)) s₁₀
  have s₂ := FieldsV.mono (fun _ h => rE (inR h)) s₂₀
  have s₁R := FieldsV.mono (fun _ h => inR h) s₁₀
  obtain ⟨st, run, mres⟩ := mwalkF ef hsub t₁ t₂ g₁ g₂ _ l₁ l₂ [] [] (.atom "all_equal") (Nat.le_refl _)
    (by simpa using s₁) (by simpa using s₂) (by simp) (Or.inl ⟨rfl, fun s tag o => Iff.rfl⟩)
  simp only [List.nil_append] at mres
  refine ⟨st, fun i hi => by simpa using run i hi, ?_⟩
  · rcases mres with ⟨a, p₁, p₂, rfl, et, hp₁, hp₂, la₁, la₂, eqv⟩ | ⟨rfl, sub⟩ | ⟨rfl, sub⟩ | rfl
    · subst et
      obtain ⟨x₁, mx₁, ex₁⟩ := lookup_mem la₁
      obtain ⟨x₂, mx₂, ex₂⟩ := lookup_mem la₂
      obtain ⟨u₁, o₁, eu₁, hu₁⟩ := e₁ x₁ mx₁
      obtain ⟨u₂, o₂, eu₂, hu₂⟩ := e₂ x₂ mx₂
      rw [ex₁] at eu₁
      rw [ex₂] at eu₂
      obtain ⟨t, ht, runF, semF⟩ := field_opt_union_valUni eu₁ eu₂ hu₁ hu₂ S oa
      obtain ⟨l', runS, sl', mem, look⟩ := store_val a ⟨t, o₁ || o₂, rfl, ht⟩ s₁R
      obtain ⟨l'', runS', len⟩ := store_len a ⟨t, o₁ || o₂, rfl, ht⟩ s₁R (by rw [la₁]; rfl)
      have ll : l' = l'' := by rw [runS] at runS'; exact fieldsTerm_inj (Except.ok.inj runS')
      subst ll
      refine Or.inl ⟨_, _, _, _, l', rfl, runF, runS, sl', fun e me => ?_, len,
        ⟨a, rfl, by rw [la₁]; simp, fun s' ne => by rw [look s', ite_eq_right ne]⟩, fun w => ?_⟩
      · rcases mem e me with rfl | me
        · exact ⟨t, _, rfl, ht⟩
        · obtain ⟨t', o', h', ht'⟩ := e₁ e me
          exact ⟨t', o', h', inR ht'⟩
      · have fs : ∀ s o, FSem den (.atom t₁) l' s o ↔ if a = s then FieldSem den (.tuple #[t, boolAtom (o₁ || o₂)]) o
            else FSem den (.atom t₁) l₁ s o := by
          intro s o
          unfold FSem TagSem
          rw [look s]
          by_cases e : a = s <;> simp [e]
        have at₁ : ∀ o, FSem den (.atom t₁) l₁ a o ↔ FieldSem den p₁ o := fun o => by unfold FSem TagSem; rw [la₁]
        have at₂ : ∀ o, FSem den (.atom t₁) l₂ a o ↔ FieldSem den p₂ o := fun o => by unfold FSem TagSem; rw [la₂]
        constructor
        · intro h
          have ha := (fs a (w (.atom a))).mp (h a)
          rw [ite_eq_left rfl, semF] at ha
          rcases ha with ha | ha
          · left
            refine ⟨fun s => ?_, h.doms⟩
            by_cases e : a = s
            · subst e; exact (at₁ _).mpr ha
            · have := (fs s (w (.atom s))).mp (h s); rwa [ite_eq_right e] at this
          · right
            refine ⟨fun s => ?_, h.doms⟩
            by_cases e : a = s
            · subst e; exact (at₂ _).mpr ha
            · have := (fs s (w (.atom s))).mp (h s); rw [ite_eq_right e] at this
              exact (eqv s (Ne.symm e) t₁ (w (.atom s))).mp this
        · intro h
          refine ⟨fun s => ?_, fun k i => h.elim (fun h => h.doms k i) (fun h => h.doms k i)⟩
          rw [fs]
          by_cases e : a = s
          · subst e; rw [ite_eq_left rfl, semF]
            rcases h with h | h
            · exact Or.inl ((at₁ _).mp (h a))
            · exact Or.inr ((at₂ _).mp (h a))
          · rw [ite_eq_right e]
            rcases h with h | h
            · exact h s
            · exact (eqv s (Ne.symm e) t₁ (w (.atom s))).mpr (h s)
    · obtain ⟨v⟩ := ef.inhabited
      exact Or.inr (Or.inl ⟨rfl, fun w h₁ => msem_of_atoms v (fun s o => sub s o) h₁⟩)
    · obtain ⟨v⟩ := ef.inhabited
      exact Or.inr (Or.inr (Or.inl ⟨rfl, fun w h₂ => msem_of_atoms v (fun s o => sub s o) h₂⟩))
    · exact Or.inr (Or.inr (Or.inr rfl))

theorem strat_val {R : Term → Prop} (ef : OptBase E V den K) (inR : ∀ {a}, Ein a → R a) (rE : ∀ {a}, R a → E a)
    {m : Nat} (hm : K ≤ m) {sub : Term}
    (hsub : SubOk E den (D m) sub) {t₁ t₂ : String} (g₁ : t₁ = "open" ∨ t₁ = "closed")
    (g₂ : t₂ = "open" ∨ t₂ = "closed") {l₁ l₂ : List (Term × Term)} (s₁₀ : FieldsV Ein l₁) (s₂₀ : FieldsV Ein l₂)
    (e₁ : ElemFields Ein l₁) (e₂ : ElemFields Ein l₂) (S : List (Term × Term)) (oa : OptUAt Ein Ein R V den K S) :
    ∃ st, Elixir.Module.Types.Descr.«opt_map_union_strategy/6» (D m) (fieldsTerm l₁) (fieldsTerm l₂) (.atom t₁)
      (.atom t₂) (.atom "all_equal") sub = .ok st ∧ StratM R den m S t₁ t₂ l₁ l₂ st :=
  let ⟨st, run, strat⟩ := strat_valU ef inR rE hsub.toF g₁ g₂ s₁₀ s₂₀ e₁ e₂ S oa
  ⟨st, run () trivial, strat.toM hm⟩

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

variable {nd : Term} {E Ein : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-! Optimized unions of map types on value maps. -/

/-- Map literals of element types, other than the top literal, keyed as Descr keys them. -/
def MLit (E : Term → Prop) (t : Term) : Prop := MapLitV E t ∧ ¬IsTop t ∧ KeyOk t

theorem MLit.mono {E E' : Term → Prop} (h : ∀ e, E e → E' e) {t : Term} (ht : MLit E t) : MLit E' t :=
  ⟨MapLitV.mono h ht.1, ht.2.1, ht.2.2⟩

/-- Map types of element types: the top literal or BDDs of other literals. -/
abbrev MField (E : Term → Prop) (x : Term) : Prop := OField (MLit E) x

noncomputable def denMF (E : Term → Prop) (den : Term → V → Prop) (x : Term) (w : MW V) : Bool := denO x (valM E den w)

theorem mlit_not : ∀ t, MLit E t → ¬IsTop t := fun _ h => h.2.1

theorem denMF_exact {x y : Term} (fx : MField E x) (fy : MField E y) (e : compareExact (fuel y x) y x = .eq) (w : MW V) :
    denMF E den y w = denMF E den x w :=
  denO_exact mlit_not fx fy e (valM_resp w)

theorem OptBase.mopsE (ef : OptBase E V den K) : ElemOk E K := ef.opsU

theorem EF.mopsE (ef : EF nd E V den tl K) : ElemOk E K := ef.optBase.mopsE

theorem OptBase.mdopsE (ef : OptBase E V den K) : ElemDiff E K := ef.dopsU

theorem EF.mdopsE (ef : EF nd E V den tl K) : ElemDiff E K := ef.optBase.mdopsE

theorem fieldsV_elem {l : List (Term × Term)} (h : FieldsV E l) : ElemFields E l := fun e me => (h.1 e me).2

theorem denMF_bdd {x : Term} (wx : Bdd (MLit E) x) (w : (MW V)) : denMF E den x w = eval (valM E den w) x := denO_bdd mlit_not wx _

theorem denMF_top (k : Term) (w : (MW V)) : denMF E den (.tuple #[k, .atom "open", .nil]) w = Bool.true := denO_top k _

/-- Leaves of map types hold the maps of their literal. -/
theorem denMF_leaf (ef : OptBase E V den K) {k : Int} {tag : Term} {l : List (Term × Term)} (sl : FieldsV E l) (g : TagV E tag)
    (w : (MW V)) : denMF E den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔ MSem den tag l w := by
  have lit : MapLitV E (.tuple #[.integer k, tag, fieldsTerm l]) := ⟨k, tag, l, rfl, g, sl⟩
  unfold denMF denO
  rw [eval_leaf, Bool.or_eq_true, valM_iff ef.mopsE ef.mdopsE ef.semR lit, nsem_lit]
  constructor
  · rintro (h | h)
    · unfold isOpenTop at h
      split at h
      · rename_i e
        simp only [Term.tuple.injEq] at e
        have e₁ := congrArg (fun a : Array Term => a[1]?) e
        have e₂ := congrArg (fun a : Array Term => a[2]?) e
        simp at e₁ e₂
        subst e₁
        rw [fieldsTerm_eq_nil.mp e₂]
        exact ⟨fun s => fsem_nil.mpr (Or.inl rfl), fun k i => Or.inl rfl⟩
      · cases h
    · exact h
  · exact Or.inr

theorem map_union_field {x y : Term} (hx : MField E x) (hy : MField E y) :
    ∃ r, Elixir.Module.Types.Descr.«map_union/2» x y = .ok r ∧ MField E r ∧
      (∀ ok : Term → Prop, OField ok x → OField ok y → OField ok r) ∧
      ∀ w, denMF E den r w = (denMF E den x w || denMF E den y w) := by
  rcases hx with ⟨k, rfl⟩ | wx
  · exact ⟨_, by unfold Elixir.Module.Types.Descr.«map_union/2»; rfl, Or.inl ⟨k, rfl⟩, fun _ ox _ => ox,
      fun w => by simp [denMF_top]⟩
  rcases hy with ⟨k, rfl⟩ | wy
  · refine ⟨_, ?_, Or.inl ⟨k, rfl⟩, fun _ _ oy => oy, fun w => by simp [denMF_top]⟩
    unfold Elixir.Module.Types.Descr.«map_union/2»
    split
    · exact (not_top_of_ok wx mlit_not _ rfl).elim
    · rename_i e; simp at e; subst e; rfl
    · rename_i h; exact (h _ rfl).elim
  obtain ⟨r, hr, okr, semr⟩ := union_ok wx wy
  refine ⟨r, by rw [map_union_bdd (not_top_of_ok wx mlit_not) (not_top_of_ok wy mlit_not), hr],
    Or.inr (okr _ wx wy), fun ok ox oy => ?_, fun w => ?_⟩
  · rcases ox with ⟨k, rfl⟩ | ox
    · exact absurd rfl (not_top_of_ok wx mlit_not (.integer k))
    rcases oy with ⟨k, rfl⟩ | oy
    · exact absurd rfl (not_top_of_ok wy mlit_not (.integer k))
    exact Or.inr (okr _ ox oy)
  rw [denMF_bdd (okr _ wx wy), denMF_bdd wx, denMF_bdd wy, semr _ (valM_resp w)]

/-- Leaves of map types are literals, the top one included. -/
theorem leafE {a b c : Term} (h : MField E (.tuple #[a, b, c])) :
    ∃ (k : Int) (l : List (Term × Term)), a = .integer k ∧ c = fieldsTerm l ∧
      TagV E b ∧ FieldsV E l ∧ KeyOk (.tuple #[a, b, c]) := by
  rcases h with ⟨k, e⟩ | w
  · obtain ⟨rfl, rfl, rfl⟩ := tuple3_eq e
    refine ⟨k, [], rfl, rfl, Or.inl rfl, ⟨by simp, by simp⟩, fun k' tag' l' e' => ?_⟩
    obtain ⟨-, e₂, e₃⟩ := tuple3_eq e'
    simp only [Term.atom.injEq] at e₂
    subst e₂
    exact ⟨fun h => by simp at h, fun _ ne => absurd (list_eq_nil.mp e₃.symm) ne⟩
  · rcases w.shape with e | e | ⟨k, x, y, e⟩ | ⟨_, _, _, _, _, e⟩
    · simp at e
    · simp at e
    · rw [e] at w
      obtain ⟨⟨k', tag, l, e', g, sl⟩, -, key⟩ := Bdd.leaf_iff.mp w
      obtain ⟨e₁, e₂, e₃⟩ := tuple3_eq (e.trans e')
      subst e₂
      exact ⟨k', l, e₁, e₃, g, sl, e ▸ key⟩
    · simp at e

theorem leaf_field {k : Int} {tag : Term} {l : List (Term × Term)} (g : TagV E tag)
    (sl : FieldsV E l) (key : KeyOk (.tuple #[.integer k, tag, fieldsTerm l])) :
    MField E (.tuple #[.integer k, tag, fieldsTerm l]) := by
  by_cases top : tag = .atom "open" ∧ l = []
  · obtain ⟨rfl, rfl⟩ := top
    exact Or.inl ⟨k, rfl⟩
  · refine Or.inr (Bdd.leaf_iff.mpr ⟨⟨k, tag, l, rfl, g, sl⟩, fun ⟨k', e⟩ => top ?_, key⟩)
    obtain ⟨-, e₁, e₂⟩ := tuple3_eq e
    exact ⟨e₁, fieldsTerm_eq_nil.mp e₂⟩

theorem leaf_not_top {k : Int} {t : Term} {l : List (Term × Term)} (n : ¬(t = .atom "open" ∧ l = [])) {a : Term} :
    Term.tuple #[.integer k, t, fieldsTerm l] ≠ .tuple #[a, .atom "open", .nil] := by
  intro e
  simp only [Term.tuple.injEq] at e
  have e₁ := congrArg (fun a : Array Term => a[1]?) e
  have e₂ := congrArg (fun a : Array Term => a[2]?) e
  simp at e₁ e₂
  exact n ⟨e₁, fieldsTerm_eq_nil.mp e₂⟩

/-- Tags of which one has domains are not both atoms. -/
theorem atoms_guard {t₁ t₂ : Term} (g₁ : TagV E t₁) (g₂ : TagV E t₂) (h : ¬∃ s₁ s₂ : String, t₁ = .atom s₁ ∧ t₂ = .atom s₂) :
    Lynx.Except.andAlso (Erlang.erlang.«is_atom/1» t₁) (Erlang.erlang.«is_atom/1» t₂) = .ok (.atom "false") := by
  rcases g₁ with rfl | rfl | ⟨dl₁, rfl, -⟩ <;> rcases g₂ with rfl | rfl | ⟨dl₂, rfl, -⟩ <;>
    first
      | exact absurd ⟨_, _, rfl, rfl⟩ h
      | (cases dl₁ <;> simp [Erlang.erlang.«is_atom/1», Lynx.Except.andAlso, fieldsTerm, Term.list] <;> done)
      | (cases dl₂ <;> simp [Erlang.erlang.«is_atom/1», Lynx.Except.andAlso, fieldsTerm, Term.list] <;> done)
      | (cases dl₁ <;> cases dl₂ <;> simp [Erlang.erlang.«is_atom/1», Lynx.Except.andAlso, fieldsTerm, Term.list])

/-- Literal predicates that hold of a literal storing a field into another at one of its atom keys, when they hold of
the other. -/
def MergeOk (E : Term → Prop) (ok : Term → Prop) : Prop :=
  ∀ (k₁ k : Int) (tag : Term) (l₁ l : List (Term × Term)) (s : String),
    ok (.tuple #[.integer k₁, tag, fieldsTerm l₁]) → mapLookup l₁ (.atom s) ≠ none →
    (∀ s', s ≠ s' → mapLookup l (.atom s') = mapLookup l₁ (.atom s')) →
    MLit E (.tuple #[.integer k, tag, fieldsTerm l]) → ok (.tuple #[.integer k, tag, fieldsTerm l])

/-- `bdd_union_leaf/3` unites a leaf into a BDD, the same for a family of dispatchers whose checks on two leaves
answer the same `nil` or the one that holds the other. -/
theorem union_leaf_specF {ι : Type} {I : ι → Prop} {ds : ι → Dispatcher} {fn L : Term} {Q : Term → Prop} {R : (Term → Bool) → Prop}
    (resp : ∀ ρ, R ρ → Resp ρ) (hL : IsLeaf L)
    (hfn : ∀ a, Q a → IsLeaf a → ∃ r, (∀ i, I i → (ds i).pure fn #[a, L] = .ok r) ∧
      (r = .atom "nil" ∨ (r = a ∧ ∀ ρ, R ρ → ρ L = Bool.true → ρ a = Bool.true) ∨
        (r = L ∧ ∀ ρ, R ρ → ρ a = Bool.true → ρ L = Bool.true))) :
    ∀ (ok : Term → Prop) (b : Term), Bdd ok b → (∀ t, ok t → Q t) →
      ∃ r, (∀ i, I i → Elixir.Module.Types.Descr.«bdd_union_leaf/3» (ds i) b L fn = .ok r) ∧
        (∀ ok', Bdd ok' b → ok' L → Bdd ok' r) ∧ ∀ ρ, R ρ → eval ρ r = (eval ρ b || ρ L) := by
  obtain ⟨kL, xL, yL, rfl⟩ := hL
  have wL : Bdd (fun _ => True) (.tuple #[.integer kL, xL, yL]) := Bdd.leaf_iff.mpr trivial
  -- Anything else unites the leaf.
  have fallback : ∀ b, Bdd (fun _ => True) b →
      (∀ i, I i → Elixir.Module.Types.Descr.«bdd_union_leaf/3» (ds i) b (.tuple #[.integer kL, xL, yL]) fn =
        Elixir.Module.Types.Descr.«bdd_union/2» b (.tuple #[.integer kL, xL, yL])) →
      ∃ r, (∀ i, I i → Elixir.Module.Types.Descr.«bdd_union_leaf/3» (ds i) b (.tuple #[.integer kL, xL, yL]) fn = .ok r) ∧
        (∀ ok', Bdd ok' b → ok' (.tuple #[.integer kL, xL, yL]) → Bdd ok' r) ∧
        ∀ ρ, R ρ → eval ρ r = (eval ρ b || ρ (.tuple #[.integer kL, xL, yL])) := by
    intro b wb run
    obtain ⟨r, ru, keep, sem⟩ := union_ok wb wL
    exact ⟨r, fun i hi => (run i hi).trans ru, fun ok' w o => keep ok' w (Bdd.leaf_iff.mpr o),
      fun ρ hρ => by rw [sem ρ (resp ρ hρ), eval_leaf]⟩
  refine Bdd.induction (P := fun ok b => (∀ t, ok t → Q t) →
      ∃ r, (∀ i, I i → Elixir.Module.Types.Descr.«bdd_union_leaf/3» (ds i) b (.tuple #[.integer kL, xL, yL]) fn = .ok r) ∧
        (∀ ok', Bdd ok' b → ok' (.tuple #[.integer kL, xL, yL]) → Bdd ok' r) ∧
        ∀ ρ, R ρ → eval ρ r = (eval ρ b || ρ (.tuple #[.integer kL, xL, yL]))) ?_ ?_ ?_ ?_
  · intro ok _
    exact fallback _ Bdd.top (fun _ _ => by unfold Elixir.Module.Types.Descr.«bdd_union_leaf/3»; rfl)
  · intro ok _
    exact fallback _ Bdd.bot (fun _ _ => by unfold Elixir.Module.Types.Descr.«bdd_union_leaf/3»; rfl)
  · intro ok k x y okl q
    obtain ⟨r, run, h⟩ := hfn _ (q _ okl) ⟨k, x, y, rfl⟩
    rcases h with rfl | ⟨rfl, sub⟩ | ⟨rfl, sub⟩
    · refine fallback _ (Bdd.leaf_iff.mpr trivial) fun i hi => ?_
      unfold Elixir.Module.Types.Descr.«bdd_union_leaf/3»
      simp [run i hi, Lynx.Term.isMember]
    · refine ⟨_, fun i hi => ?_, fun ok' w _ => w, fun ρ hρ => ?_⟩
      · unfold Elixir.Module.Types.Descr.«bdd_union_leaf/3»
        simp [run i hi, Lynx.Term.isMember]
      · have := sub ρ hρ
        simp only [eval_leaf]
        cases h : ρ (.tuple #[.integer kL, xL, yL]) <;> simp_all
    · refine ⟨_, fun i hi => ?_, fun ok' _ o => Bdd.leaf_iff.mpr o, fun ρ hρ => ?_⟩
      · unfold Elixir.Module.Types.Descr.«bdd_union_leaf/3»
        simp [run i hi, Lynx.Term.isMember]
      · have := sub ρ hρ
        simp only [eval_leaf]
        cases h : ρ (.tuple #[.integer k, x, y]) <;> simp_all
  · intro ok h lit c u e isLeaf okLit hc hu he _ ihu _ q
    have wb : Bdd ok (.tuple #[.integer h, lit, c, u, e]) := Bdd.node_iff.mpr ⟨isLeaf, okLit, hc, hu, he⟩
    by_cases chain : ¬(c = .atom "bdd_top" ∧ e = .atom "bdd_bot")
    · refine fallback _ (wb.mono fun _ _ => trivial) fun i hi => ?_
      unfold Elixir.Module.Types.Descr.«bdd_union_leaf/3»
      split
      · rename_i heq; simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at heq
        exact (chain ⟨heq.2.2.1, heq.2.2.2.2.1⟩).elim
      · rename_i heq; simp at heq
      · rfl
    obtain ⟨rfl, rfl⟩ := Classical.not_not.mp chain
    obtain ⟨nu, runu, keepu, semu⟩ := ihu fun t ht => q t ht.1
    have uT : Bdd (fun _ => True) u := hu.mono fun _ _ => trivial
    have nuT : Bdd (fun _ => True) nu := keepu _ uT trivial
    have lu : ∀ ok', Bdd ok' (.tuple #[.integer h, lit, .atom "bdd_top", u, .atom "bdd_bot"]) → Bdd ok' u :=
      fun ok' w => (Bdd.node_iff.mp w).2.2.2.1.mono fun _ h => h.1
    have litB : ∀ ok', ok' lit → Bdd ok' lit := by
      obtain ⟨k, x, y, rfl⟩ := isLeaf; exact fun ok' o => Bdd.leaf_iff.mpr o
    have evl : ∀ ρ, eval ρ lit = ρ lit := by
      obtain ⟨k, x, y, rfl⟩ := isLeaf; exact fun ρ => eval_leaf ρ _ _ _
    obtain ⟨r, run, hr⟩ := hfn lit (q _ okLit) isLeaf
    rcases hr with rfl | ⟨hr, sub⟩ | ⟨rfl, sub⟩
    rotate_left
    · rw [hr] at run
      refine ⟨_, fun i hi => ?_, fun ok' w _ => w, fun ρ hρ => ?_⟩
      · unfold Elixir.Module.Types.Descr.«bdd_union_leaf/3»
        obtain ⟨k, x, y, rfl⟩ := isLeaf
        simp [run i hi, Erlang.erlang.«=:=/2», Term.true]
      · have := sub ρ hρ
        simp only [eval_node, eval_top, eval_bot]
        cases h₁ : ρ (.tuple #[.integer kL, xL, yL]) <;> cases h₂ : ρ lit <;> simp_all
    rotate_right
    · by_cases same : compareExact (fuel nu u) nu u = .eq
      · refine ⟨_, fun i hi => ?_, fun ok' w _ => w, fun ρ hρ => ?_⟩
        · unfold Elixir.Module.Types.Descr.«bdd_union_leaf/3»
          simp [run i hi, runu i hi, Erlang.erlang.«=:=/2», Term.true, same]
        · have s := semu ρ hρ
          rw [eval_congr nuT (resp ρ hρ) same] at s
          simp only [eval_node, eval_top, eval_bot] at s ⊢
          revert s
          generalize ρ lit = A
          generalize eval ρ u = B
          generalize ρ (.tuple #[.integer kL, xL, yL]) = C
          revert A B C
          decide
      by_cases lt : Term.compare (Term.fuel lit (.tuple #[.integer kL, xL, yL])) lit (.tuple #[.integer kL, xL, yL]) = .lt
      · obtain ⟨h', node⟩ := node_new (okc := fun _ => True) (okd := fun _ => True) lit (.atom "bdd_top") nu (.atom "bdd_bot") isLeaf
          Bdd.top nuT Bdd.bot
        refine ⟨.tuple #[.integer h', lit, .atom "bdd_top", nu, .atom "bdd_bot"], fun i hi => ?_, fun ok' w o => ?_, fun ρ hρ => ?_⟩
        · unfold Elixir.Module.Types.Descr.«bdd_union_leaf/3»
          simp [run i hi, runu i hi, Erlang.erlang.«=:=/2», Term.true, Term.false, same, Erlang.erlang.«</2», lt, node]
        · obtain ⟨-, ol, -, wu, -⟩ := Bdd.node_iff.mp w
          exact Bdd.node_iff.mpr ⟨isLeaf, ol, Bdd.top, keepu _ wu ⟨o, lt⟩, Bdd.bot⟩
        · have s := semu ρ hρ
          simp only [eval_node, eval_top, eval_bot] at s ⊢
          rw [s]
          cases ρ lit <;> simp
      · obtain ⟨r', ru', keep', sem'⟩ := union_ok (litB (fun _ => True) trivial) nuT
        refine ⟨r', fun i hi => ?_, fun ok' w o => keep' ok' ?_ (keepu ok' (lu ok' w) o), fun ρ hρ => ?_⟩
        · unfold Elixir.Module.Types.Descr.«bdd_union_leaf/3»
          simp [run i hi, runu i hi, Erlang.erlang.«=:=/2», Term.false, same, Erlang.erlang.«</2», lt, ru']
        · exact litB ok' (Bdd.node_iff.mp w).2.1
        · rw [sem' ρ (resp ρ hρ), semu ρ hρ, evl]
          simp only [eval_node, eval_top, eval_bot]
          cases ρ lit <;> simp
    · by_cases same : compareExact (fuel (.tuple #[.integer kL, xL, yL]) lit) (.tuple #[.integer kL, xL, yL]) lit = .eq
      · refine ⟨_, fun i hi => ?_, fun ok' w _ => w, fun ρ hρ => ?_⟩
        · unfold Elixir.Module.Types.Descr.«bdd_union_leaf/3»
          simp [run i hi, Erlang.erlang.«=:=/2», Term.true, same]
        · have l := resp ρ hρ _ _ (compare_eq_of_compareExact_eq _ _ same)
          simp only [eval_node, eval_top, eval_bot]
          rw [l]
          cases ρ lit <;> simp
      · refine ⟨nu, fun i hi => ?_, fun ok' w o => keepu ok' (lu ok' w) o, fun ρ hρ => ?_⟩
        · unfold Elixir.Module.Types.Descr.«bdd_union_leaf/3»
          simp [run i hi, Erlang.erlang.«=:=/2», Term.true, Term.false, same, runu i hi]
        · have := sub ρ hρ
          rw [semu ρ hρ]
          simp only [eval_node, eval_top, eval_bot]
          cases h₁ : ρ (.tuple #[.integer kL, xL, yL]) <;> cases h₂ : ρ lit <;> simp_all

/-- `opt_map_union_leaf/2` answers `nil` or the literal that holds the other, the same at every call depth from
`2`. -/
theorem map_union_leaf_specU (ef : OptBase E V den K) {L : Term} (mL : MLit E L) :
    ∀ a, MLit E a → IsLeaf a → ∃ r,
      (∀ m, 2 ≤ m → (D m).pure (.function false "Elixir.Module.Types.Descr" "opt_map_union_leaf" 2 #[]) #[a, L] = .ok r) ∧
      (r = .atom "nil" ∨ (r = a ∧ ∀ ρ, (∃ w, ρ = valM E den w) → ρ L = Bool.true → ρ a = Bool.true) ∨
        (r = L ∧ ∀ ρ, (∃ w, ρ = valM E den w) → ρ a = Bool.true → ρ L = Bool.true)) := by
  intro a ma _
  have va : ∀ w, valM E den w a = denMF E den a w := fun w => by
    have h := ma
    obtain ⟨⟨k, tag, l, rfl, -, -⟩, -, -⟩ := h
    rw [denMF_bdd (Bdd.leaf_iff.mpr ma) w, eval_leaf]
  have vL : ∀ w, valM E den w L = denMF E den L w := fun w => by
    have h := mL
    obtain ⟨⟨k, tag, l, rfl, -, -⟩, -, -⟩ := h
    rw [denMF_bdd (Bdd.leaf_iff.mpr mL) w, eval_leaf]
  -- Inclusions of the maps of the literals give inclusions of their valuations.
  have lift : ∀ {x y : Term}, (∀ w, valM E den w x = denMF E den x w) → (∀ w, valM E den w y = denMF E den y w) →
      (∀ w, denMF E den x w = Bool.true → denMF E den y w = Bool.true) →
      ∀ ρ, (∃ w, ρ = valM E den w) → ρ x = Bool.true → ρ y = Bool.true := by
    rintro x y vx vy h ρ ⟨w, rfl⟩ hx
    rw [vy]; rw [vx] at hx; exact h w hx
  obtain ⟨⟨k₁, tag₁, l₁, rfl, g₁, s₁⟩, -, -⟩ := ma
  obtain ⟨⟨k₂, tag₂, l₂, rfl, g₂, s₂⟩, -, -⟩ := mL
  have d₁ := fun w => denMF_leaf ef (k := k₁) s₁ g₁ w
  have d₂ := fun w => denMF_leaf ef (k := k₂) s₂ g₂ w
  by_cases atoms : ¬∃ t₁ t₂ : String, tag₁ = .atom t₁ ∧ tag₂ = .atom t₂
  · refine ⟨_, fun n hn => ?_, Or.inl rfl⟩
    obtain ⟨m, rfl⟩ : ∃ m', n = m' + 1 + 1 := ⟨n - 2, by omega⟩
    rw [Erlang.program.«Elixir.Module.Types.Descr:opt_map_union_leaf/2».pure]
    unfold Elixir.Module.Types.Descr.«opt_map_union_leaf/2»
    simp [atoms_guard g₁ g₂ atoms]
  obtain ⟨t₁, t₂, rfl, rfl⟩ := Classical.not_not.mp atoms
  have g₁' := g₁.of_atom
  have g₂' := g₂.of_atom
  obtain ⟨v⟩ := ef.inhabited
  obtain ⟨st, run, mres⟩ := mwalkF ef (field_term_sub_okU ef) t₁ t₂ g₁' g₂' _ l₁ l₂ [] []
    (.atom "all_equal") (Nat.le_refl _) (by simpa using s₁) (by simpa using s₂) (by simp)
    (Or.inl ⟨rfl, fun s tag o => Iff.rfl⟩)
  simp only [List.nil_append] at mres
  rcases mres with ⟨a, p₁, p₂, rfl, et, hp₁, hp₂, la₁, la₂, eqv⟩ | ⟨rfl, sub⟩ | ⟨rfl, sub⟩ | rfl
  · subst et
    -- The literals differ at one key: one holds the other when its field there does.
    have one : ∀ {q₁ q₂ : List (Term × Term)} {f₁ f₂ : Term}, mapLookup q₁ (.atom a) = some f₁ →
        mapLookup q₂ (.atom a) = some f₂ → (∀ s, s ≠ a → EqvK den q₁ q₂ s) →
        (∀ o, FieldSem den f₁ o → FieldSem den f₂ o) → ∀ w, MSem den (.atom t₁) q₁ w → MSem den (.atom t₁) q₂ w := by
      intro q₁ q₂ f₁ f₂ l₁' l₂' eq sub w h
      refine ⟨fun s => ?_, h.doms⟩
      by_cases e : s = a
      · subst e
        have := h s
        unfold FSem TagSem at this ⊢
        rw [l₁'] at this; rw [l₂']
        exact sub _ this
      · exact (eq s e t₁ _).mp (h s)
    obtain ⟨b₁₂, r₁₂, sound₁₂⟩ := field_term_sub_bool (den := den) ef hp₁ hp₂
    obtain ⟨b₂₁, r₂₁, sound₂₁⟩ := field_term_sub_bool (den := den) ef hp₂ hp₁
    cases b₁₂
    · cases b₂₁
      · refine ⟨_, fun n hn => ?_, Or.inl rfl⟩
        obtain ⟨m, rfl⟩ : ∃ m', n = m' + 1 + 1 := ⟨n - 2, by omega⟩
        rw [Erlang.program.«Elixir.Module.Types.Descr:opt_map_union_leaf/2».pure]
        unfold Elixir.Module.Types.Descr.«opt_map_union_leaf/2»
        simp [Erlang.erlang.«is_atom/1», Lynx.Except.andAlso, run (m + 1) (by omega), r₁₂, r₂₁, boolAtom, Erlang.erlang.«/=/2»]
      · refine ⟨_, fun n hn => ?_, Or.inr (Or.inl ⟨rfl, lift vL va fun w h => ?_⟩)⟩
        · obtain ⟨m, rfl⟩ : ∃ m', n = m' + 1 + 1 := ⟨n - 2, by omega⟩
          rw [Erlang.program.«Elixir.Module.Types.Descr:opt_map_union_leaf/2».pure]
          unfold Elixir.Module.Types.Descr.«opt_map_union_leaf/2»
          simp [Erlang.erlang.«is_atom/1», Lynx.Except.andAlso, run (m + 1) (by omega), r₁₂, r₂₁, boolAtom, Erlang.erlang.«/=/2»]
        · rw [d₂] at h; rw [d₁]
          exact one la₂ la₁ (fun s ne tag o => (eqv s ne tag o).symm) (sound₂₁ rfl) w h
    · refine ⟨_, fun n hn => ?_, Or.inr (Or.inr ⟨rfl, lift va vL fun w h => ?_⟩)⟩
      · obtain ⟨m, rfl⟩ : ∃ m', n = m' + 1 + 1 := ⟨n - 2, by omega⟩
        rw [Erlang.program.«Elixir.Module.Types.Descr:opt_map_union_leaf/2».pure]
        unfold Elixir.Module.Types.Descr.«opt_map_union_leaf/2»
        simp [Erlang.erlang.«is_atom/1», Lynx.Except.andAlso, run (m + 1) (by omega), r₁₂, boolAtom, Erlang.erlang.«/=/2»]
      · rw [d₁] at h; rw [d₂]
        exact one la₁ la₂ eqv (sound₁₂ rfl) w h
  · refine ⟨_, fun n hn => ?_, Or.inr (Or.inr ⟨rfl, lift va vL fun w h => ?_⟩)⟩
    · obtain ⟨m, rfl⟩ : ∃ m', n = m' + 1 + 1 := ⟨n - 2, by omega⟩
      rw [Erlang.program.«Elixir.Module.Types.Descr:opt_map_union_leaf/2».pure]
      unfold Elixir.Module.Types.Descr.«opt_map_union_leaf/2»
      simp [Erlang.erlang.«is_atom/1», Lynx.Except.andAlso, run (m + 1) (by omega)]
    · rw [d₁] at h; rw [d₂]
      exact msem_of_atoms v (fun s o => sub s o) h
  · refine ⟨_, fun n hn => ?_, Or.inr (Or.inl ⟨rfl, lift vL va fun w h => ?_⟩)⟩
    · obtain ⟨m, rfl⟩ : ∃ m', n = m' + 1 + 1 := ⟨n - 2, by omega⟩
      rw [Erlang.program.«Elixir.Module.Types.Descr:opt_map_union_leaf/2».pure]
      unfold Elixir.Module.Types.Descr.«opt_map_union_leaf/2»
      simp [Erlang.erlang.«is_atom/1», Lynx.Except.andAlso, run (m + 1) (by omega)]
    · rw [d₂] at h; rw [d₁]
      exact msem_of_atoms v (fun s o => sub s o) h
  · refine ⟨_, fun n hn => ?_, Or.inl rfl⟩
    obtain ⟨m, rfl⟩ : ∃ m', n = m' + 1 + 1 := ⟨n - 2, by omega⟩
    rw [Erlang.program.«Elixir.Module.Types.Descr:opt_map_union_leaf/2».pure]
    unfold Elixir.Module.Types.Descr.«opt_map_union_leaf/2»
    simp [Erlang.erlang.«is_atom/1», Lynx.Except.andAlso, run (m + 1) (by omega)]

/-- `opt_map_union_leaf/2` answers `nil` or the literal that holds the other. -/
theorem map_union_leaf_spec (ef : OptBase E V den K) {m : Nat} (hm : 2 ≤ m) {L : Term} (mL : MLit E L) :
    ∀ a, MLit E a → IsLeaf a → ∃ r,
      (D m).pure (.function false "Elixir.Module.Types.Descr" "opt_map_union_leaf" 2 #[]) #[a, L] = .ok r ∧
      (r = .atom "nil" ∨ (r = a ∧ ∀ ρ, (∃ w, ρ = valM E den w) → ρ L = Bool.true → ρ a = Bool.true) ∨
        (r = L ∧ ∀ ρ, (∃ w, ρ = valM E den w) → ρ a = Bool.true → ρ L = Bool.true)) :=
  fun a ma la => let ⟨r, run, h⟩ := map_union_leaf_specU ef mL a ma la; ⟨r, run m hm, h⟩

/-- Optimized unions of map types hold the maps of either, with literals of either or literals merging one into
the other at one key. -/
theorem opt_map_union_semU (ef : OptBase E V den K) (inc : ∀ {a}, Ein a → E a)
    {x y : Term} (hx₀ : MField Ein x) (hy₀ : MField Ein y) (S : List (Term × Term))
    (oe : OptSeen (OptUAt Ein Ein E V den K) S "map_union" (MLit Ein) (MLit Ein)) :
    ∃ r, (∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«opt_map_union/3» (D m) x y (.map S) = .ok r) ∧ MField E r ∧
      (∀ ok : Term → Prop, MergeOk E ok → OField ok x → OField ok y → OField ok r) ∧
      ∀ w, denMF E den r w = (denMF E den x w || denMF E den y w) := by
  have up : ∀ t, MLit Ein t → MLit E t := fun _ => MLit.mono fun _ => inc
  have hx : MField E x := OField.mono up hx₀
  have hy : MField E y := OField.mono up hy₀
  obtain ⟨r₀, run₀, f₀, k₀, sem₀⟩ := map_union_field hx hy
  by_cases leaves : (∃ a b c, x = .tuple #[a, b, c]) ∧ (∃ a b c, y = .tuple #[a, b, c])
  · obtain ⟨⟨a₁, b₁, c₁, rfl⟩, ⟨a₂, b₂, c₂, rfl⟩⟩ := leaves
    obtain ⟨k₁, l₁, rfl, rfl, g₁₀, s₁₀, el₁⟩ := leafE hx₀
    obtain ⟨k₂, l₂, rfl, rfl, g₂₀, s₂₀, el₂⟩ := leafE hy₀
    have g₁ := TagV.mono (fun _ => inc) g₁₀
    have g₂ := TagV.mono (fun _ => inc) g₂₀
    have s₁ := FieldsV.mono (fun _ => inc) s₁₀
    have s₂ := FieldsV.mono (fun _ => inc) s₂₀
    by_cases n₁ : b₁ = .atom "open" ∧ l₁ = []
    · obtain ⟨rfl, rfl⟩ := n₁
      refine ⟨_, fun m _ => by unfold Elixir.Module.Types.Descr.«opt_map_union/3»; rfl, hx, fun _ _ ox _ => ox, fun w => ?_⟩
      have top := denMF_top (E := E) (den := den) (.integer k₁) w
      simp only [fieldsTerm, Term.list, List.map] at top ⊢
      rw [top]; rfl
    by_cases n₂ : b₂ = .atom "open" ∧ l₂ = []
    · obtain ⟨rfl, rfl⟩ := n₂
      refine ⟨_, fun m hm => ?_, hy, fun _ _ _ oy => oy, fun w => ?_⟩
      · unfold Elixir.Module.Types.Descr.«opt_map_union/3»
        split
        · rename_i heq; exact (leaf_not_top n₁ heq).elim
        · simp_all
        · rename_i h; exact (h (.integer k₂) (by simp [fieldsTerm, Term.list])).elim
      · have top := denMF_top (E := E) (den := den) (.integer k₂) w
        simp only [fieldsTerm, Term.list, List.map] at top ⊢
        rw [top]; simp
    have w₁ : Bdd (MLit E) (.tuple #[.integer k₁, b₁, fieldsTerm l₁]) :=
      hx.resolve_left fun ⟨k, e⟩ => leaf_not_top n₁ e
    have w₂ : Bdd (MLit E) (.tuple #[.integer k₂, b₂, fieldsTerm l₂]) :=
      hy.resolve_left fun ⟨k, e⟩ => leaf_not_top n₂ e
    by_cases same : compareExact (fuel (.tuple #[.integer k₂, b₂, fieldsTerm l₂]) (.tuple #[.integer k₁, b₁, fieldsTerm l₁])) (.tuple #[.integer k₂, b₂, fieldsTerm l₂]) (.tuple #[.integer k₁, b₁, fieldsTerm l₁]) = .eq
    · refine ⟨_, fun m hm => ?_, hx, fun _ _ ox _ => ox, fun w => by rw [denMF_exact hx hy same, Bool.or_self]⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_left (by simpa using same)]
      rfl
    rcases opt_bdd_seen_map S (.atom "map_union") (.tuple #[.integer k₁, b₁, fieldsTerm l₁])
      (.tuple #[.integer k₂, b₂, fieldsTerm l₂]) with seen | ⟨S', ok⟩
    · refine ⟨r₀, fun m hm => ?_, f₀, fun ok _ => k₀ ok, sem₀⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_right (by simpa using same)]
      simp [seen, run₀]
    have d₁ := fun w => denMF_leaf ef (k := k₁) s₁ g₁ w
    have d₂ := fun w => denMF_leaf ef (k := k₂) s₂ g₂ w
    -- leaves with domains are unioned as BDDs
    by_cases atoms : ¬∃ t₁ t₂ : String, b₁ = .atom t₁ ∧ b₂ = .atom t₂
    · refine ⟨r₀, fun m hm => ?_, f₀, fun ok _ => k₀ ok, sem₀⟩
      rw [← run₀, map_union_bdd (not_top_of_ok w₁ mlit_not) (not_top_of_ok w₂ mlit_not)]
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_right (by simpa using same)]
      simp [ok, atoms_guard g₁ g₂ atoms]
    obtain ⟨t₁, t₂, rfl, rfl⟩ := Classical.not_not.mp atoms
    replace g₁ := g₁.of_atom
    replace g₂ := g₂.of_atom
    obtain ⟨st, run, strat⟩ := strat_valU ef inc id (field_sub_okU ef) g₁ g₂ s₁₀ s₂₀
      (fieldsV_elem s₁₀) (fieldsV_elem s₂₀) S'
      (oe _ _ S' (Bdd.leaf_iff.mp (hx₀.resolve_left fun ⟨k, e⟩ => leaf_not_top n₁ e))
        (Bdd.leaf_iff.mp (hy₀.resolve_left fun ⟨k, e⟩ => leaf_not_top n₂ e)) ok)
    rcases strat with ⟨key, v₁, v₂, f, l, rfl, rf, rs, sl, el, sem⟩ | ⟨rfl, sub⟩ | ⟨rfl, sub⟩ | rfl
    · obtain ⟨len, ⟨s, rfl, ls, look⟩, sem⟩ := sem
      obtain ⟨k, hk, key⟩ := leaf_new_key t₁ g₁ (l.map fun e => .tuple #[e.1, e.2])
      have nt : ¬(Term.atom t₁ = .atom "open" ∧ l = []) := by
        rintro ⟨-, rfl⟩
        cases l₁ with
        | nil => simp [mapLookup] at ls
        | cons _ _ => simp at len
      refine ⟨.tuple #[.integer k, .atom t₁, fieldsTerm l], fun m hm => ?_, leaf_field (TagV.atom g₁) sl key,
        fun ok mok ox _ => ?_, fun w => ?_⟩
      · unfold Elixir.Module.Types.Descr.«opt_map_union/3»
        split
        · rename_i heq; exact (leaf_not_top n₁ heq).elim
        · rename_i heq _; exact (leaf_not_top n₂ heq).elim
        simp only [leaf_guard]
        rw [ite_eq_right (by simpa using same)]
        have hk' : Elixir.Module.Types.Descr.«bdd_leaf_new/2» (.atom t₁) (fieldsTerm l) =
            .ok (.tuple #[.integer k, .atom t₁, fieldsTerm l]) := hk
        simp [ok, run m (by omega), Erlang.erlang.«is_atom/1», Lynx.Except.andAlso, rf m (by omega), rs, hk']
      · have ml : MLit E (.tuple #[.integer k, .atom t₁, fieldsTerm l]) :=
          ⟨⟨k, .atom t₁, l, rfl, TagV.atom g₁, sl⟩, fun ⟨_, e⟩ => leaf_not_top nt e, key⟩
        rcases ox with ⟨k', e⟩ | ox
        · exact absurd e (leaf_not_top n₁)
        exact Or.inr (Bdd.leaf_iff.mpr (mok k₁ k (.atom t₁) l₁ l s (Bdd.leaf_iff.mp ox) ls look ml))
      · apply Bool.eq_iff_iff.mpr
        rw [Bool.or_eq_true, denMF_leaf ef sl (TagV.atom g₁) w, d₁, d₂]
        exact sem w
    · refine ⟨_, fun m hm => ?_, hy, fun _ _ _ oy => oy, fun w => ?_⟩
      · unfold Elixir.Module.Types.Descr.«opt_map_union/3»
        split
        · rename_i heq; exact (leaf_not_top n₁ heq).elim
        · rename_i heq _; exact (leaf_not_top n₂ heq).elim
        simp only [leaf_guard]
        rw [ite_eq_right (by simpa using same)]
        simp [ok, run m (by omega), Erlang.erlang.«is_atom/1», Lynx.Except.andAlso]
      · apply Bool.eq_iff_iff.mpr
        rw [Bool.or_eq_true, d₁, d₂]
        exact ⟨Or.inr, fun h => h.elim (sub w) id⟩
    · refine ⟨_, fun m hm => ?_, hx, fun _ _ ox _ => ox, fun w => ?_⟩
      · unfold Elixir.Module.Types.Descr.«opt_map_union/3»
        split
        · rename_i heq; exact (leaf_not_top n₁ heq).elim
        · rename_i heq _; exact (leaf_not_top n₂ heq).elim
        simp only [leaf_guard]
        rw [ite_eq_right (by simpa using same)]
        simp [ok, run m (by omega), Erlang.erlang.«is_atom/1», Lynx.Except.andAlso]
      · apply Bool.eq_iff_iff.mpr
        rw [Bool.or_eq_true, d₁, d₂]
        exact ⟨Or.inl, fun h => h.elim id (sub w)⟩
    · obtain ⟨r, hr, okr, semr⟩ := union_ok w₁ w₂
      refine ⟨r, fun m hm => ?_, Or.inr (okr _ w₁ w₂), fun ok _ ox oy => ?_, fun w => ?_⟩
      · unfold Elixir.Module.Types.Descr.«opt_map_union/3»
        split
        · rename_i heq; exact (leaf_not_top n₁ heq).elim
        · rename_i heq _; exact (leaf_not_top n₂ heq).elim
        simp only [leaf_guard]
        rw [ite_eq_right (by simpa using same)]
        simp [ok, run m (by omega), Erlang.erlang.«is_atom/1», Lynx.Except.andAlso, hr]
      · rcases ox with ⟨k', e⟩ | ox
        · exact absurd e (leaf_not_top n₁)
        rcases oy with ⟨k', e⟩ | oy
        · exact absurd e (leaf_not_top n₂)
        exact Or.inr (okr _ ox oy)
      · rw [denMF_bdd (okr _ w₁ w₂), denMF_bdd w₁, denMF_bdd w₂, semr _ (valM_resp w)]
  -- A leaf and a node: the node is walked to unite the leaf into it.
  have walk : ∀ {a b : Term}, MField E a → Bdd (MLit E) b → (∃ (k : Int) (tg f : Term), a = .tuple #[.integer k, tg, f]) →
      (∃ h lit c u e, b = .tuple #[h, lit, c, u, e]) →
      (∃ r, (∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«opt_map_union/3» (D m) a b (.map S) = .ok r) ∧ MField E r ∧
        (∀ ok : Term → Prop, MergeOk E ok → OField ok a → OField ok b → OField ok r) ∧
        ∀ w, denMF E den r w = (denMF E den a w || denMF E den b w)) ∧
      (∃ r, (∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«opt_map_union/3» (D m) b a (.map S) = .ok r) ∧ MField E r ∧
        (∀ ok : Term → Prop, MergeOk E ok → OField ok b → OField ok a → OField ok r) ∧
        ∀ w, denMF E den r w = (denMF E den b w || denMF E den a w)) := by
    rintro a b ha wb ⟨k, tag, f, rfl⟩ ⟨h, lit, c, u, e, rfl⟩
    obtain ⟨k, l₁, ek, rfl, g₁, s₁, el₁⟩ := leafE ha
    cases ek
    by_cases n₁ : tag = .atom "open" ∧ l₁ = []
    · obtain ⟨rfl, rfl⟩ := n₁
      have top := fun w => denMF_top (E := E) (den := den) (.integer k) w
      simp only [fieldsTerm, Term.list, List.map] at top ha ⊢
      refine ⟨⟨_, fun m _ => by unfold Elixir.Module.Types.Descr.«opt_map_union/3»; rfl, ha, fun _ _ oa _ => oa,
        fun w => by rw [top]; rfl⟩, ⟨_, fun m hm => ?_, ha, fun _ _ _ oa => oa, fun w => by rw [top]; simp⟩⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · exfalso; simp_all
      · simp_all [pure, Except.pure]
      · rename_i h₂; exact (h₂ _ rfl).elim
    have wa : Bdd (MLit E) (.tuple #[.integer k, tag, fieldsTerm l₁]) :=
      ha.resolve_left fun ⟨k, e⟩ => leaf_not_top n₁ e
    have ma := Bdd.leaf_iff.mp wa
    obtain ⟨r, run, keep, sem⟩ := union_leaf_specF (I := fun m => K + 2 ≤ m) (ds := D)
      (fn := .function false "Elixir.Module.Types.Descr" "opt_map_union_leaf" 2 #[]) (Q := MLit E)
      (R := fun ρ => ∃ w, ρ = valM E den w) (fun ρ ⟨w, e⟩ => e ▸ valM_resp w) ⟨k, _, _, rfl⟩
      (fun a' ma' la' => let ⟨r, run, h⟩ := map_union_leaf_specU ef ma a' ma' la'
        ⟨r, fun m hm => run m (by omega), h⟩) _ _ wb (fun _ h => h)
    have wr := keep _ wb ma
    have ok_r : ∀ ok : Term → Prop, OField ok (.tuple #[.integer k, tag, fieldsTerm l₁]) →
        OField ok (.tuple #[h, lit, c, u, e]) → OField ok r := by
      intro ok oa ob
      rcases oa with ⟨k', e'⟩ | oa
      · exact absurd e' (leaf_not_top n₁)
      rcases ob with ⟨k', e'⟩ | ob
      · simp at e'
      exact Or.inr (keep ok ob (Bdd.leaf_iff.mp oa))
    have sem_r : ∀ w, denMF E den r w = (denMF E den (.tuple #[h, lit, c, u, e]) w ||
        denMF E den (.tuple #[.integer k, tag, fieldsTerm l₁]) w) := fun w => by
      rw [denMF_bdd wr, sem _ ⟨w, rfl⟩, denMF_bdd wb, denMF_bdd wa, eval_leaf]
    exact ⟨⟨r, fun m hm => by rw [opt_map_union_leaf_node _ (fun _ => leaf_not_top n₁)]; exact run m hm, Or.inr wr,
        fun ok _ oa ob => ok_r ok oa ob, fun w => by rw [sem_r, Bool.or_comm]⟩,
      ⟨r, fun m hm => by rw [opt_map_union_node_leaf _ (fun _ => leaf_not_top n₁)]; exact run m hm, Or.inr wr,
        fun ok _ ob oa => ok_r ok oa ob, sem_r⟩⟩
  by_cases ln : (∃ (k : Int) (tg f : Term), x = .tuple #[.integer k, tg, f]) ∧ ∃ h lit c u e, y = .tuple #[h, lit, c, u, e]
  · exact (walk hx (hy.resolve_left fun ⟨k, e⟩ => by obtain ⟨h, lit, c, u, e', rfl⟩ := ln.2; simp at e) ln.1 ln.2).1
  by_cases nl : (∃ h lit c u e, x = .tuple #[h, lit, c, u, e]) ∧ ∃ (k : Int) (tg f : Term), y = .tuple #[.integer k, tg, f]
  · exact (walk hy (hx.resolve_left fun ⟨k, e⟩ => by obtain ⟨h, lit, c, u, e', rfl⟩ := nl.1; simp at e) nl.2 nl.1).2
  -- Anything else is a plain union.
  have leafI : ∀ {z : Term}, MField E z → (∃ a b c, z = .tuple #[a, b, c]) → ∃ (k : Int) (tg f : Term), z = .tuple #[.integer k, tg, f] := by
    rintro z hz ⟨a, b, c, rfl⟩
    obtain ⟨k, l, rfl, -⟩ := leafE hz
    exact ⟨k, b, c, rfl⟩
  refine ⟨r₀, fun m hm => ?_, f₀, fun ok _ => k₀ ok, sem₀⟩
  rw [opt_map_union_fallback _ _ _ _ (by
      by_cases h : ∃ a b c, x = .tuple #[a, b, c]
      · exact Or.inr fun a b c e => leaves ⟨h, a, b, c, e⟩
      · exact Or.inl fun a b c e => h ⟨a, b, c, e⟩) (by
      by_cases h : ∃ a b c, x = .tuple #[a, b, c]
      · exact Or.inr fun a b c e f ey => ln ⟨leafI hx h, a, b, c, e, f, ey⟩
      · exact Or.inl fun a b c e => h ⟨a, b, c, e⟩) (by
      by_cases h : ∃ a b c, y = .tuple #[a, b, c]
      · exact Or.inl fun a b c e f ex => nl ⟨⟨a, b, c, e, f, ex⟩, leafI hy h⟩
      · exact Or.inr fun a b c e => h ⟨a, b, c, e⟩)]
  exact run₀

theorem opt_map_union_sem (ef : OptBase E V den K) (inc : ∀ {a}, Ein a → E a) {m : Nat} (hm : K + 2 ≤ m)
    {x y : Term} (hx₀ : MField Ein x) (hy₀ : MField Ein y) (S : List (Term × Term))
    (oe : OptSeen (OptUAt Ein Ein E V den K) S "map_union" (MLit Ein) (MLit Ein)) :
    ∃ r, Elixir.Module.Types.Descr.«opt_map_union/3» (D m) x y (.map S) = .ok r ∧ MField E r ∧
      (∀ ok : Term → Prop, MergeOk E ok → OField ok x → OField ok y → OField ok r) ∧
      ∀ w, denMF E den r w = (denMF E den x w || denMF E den y w) :=
  let ⟨r, run, fr, keep, sem⟩ := opt_map_union_semU ef inc hx₀ hy₀ S oe
  ⟨r, run m hm, fr, keep, sem⟩

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Optimized intersections of map types of element types. -/

variable {nd : Term} {E Ein : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- Element types decide their emptiness exactly from an empty seen set. -/
theorem OptBase.msemZ (ef : OptBase E V den K) : ElemSem E K V den (fun S => S = []) where
  term := ef.den_term
  inter := ef.semR.inter
  diff := ef.semR.diff
  empty := fun {a S m b} ha hS hm run => by
    subst hS
    obtain ⟨b', run', h⟩ := ef.empty [] ha
    rw [run' _ hm] at run
    have : b' = b := by cases b <;> cases b' <;> simp_all [boolAtom]
    subst this
    exact h rfl
  inhabited := ef.inhabited
  resp := ef.semR.resp

theorem EF.msemZ (ef : EF nd E V den tl K) : ElemSem E K V den (fun S => S = []) := ef.optBase.msemZ

theorem EF.msemZS (ef : EF nd E V den tl K) : ElemSemS E K V den (fun S => S = []) where
  toElemSem := ef.msemZ
  sub := fun {a b S m s} ha hb hS hm run => by
    subst hS
    obtain ⟨s', run', h⟩ := ef.esub [] ha hb
    rw [run' _ hm] at run
    have : s' = s := by cases s <;> cases s' <;> simp_all [boolAtom]
    subst this
    exact h (max (lh a) (lh b) + 1) (by omega) (by omega) (safeN_nil _)

/-- The intersection function of `opt_map_leaf_intersection/3`, the same at the call depths of a family. -/
theorem opt_ifunU (S : List (Term × Term)) (oa : OptIAt Ein Ein E V den K S) {ι : Type} (J : ι → Prop) (dep : ι → Nat)
    (hJ : ∀ i, J i → K + 1 ≤ dep i) : IFunIU Ein E den J dep (optMapIFun (.map S)) := by
  intro a b ha hb
  obtain ⟨c, hc, run, sem⟩ := oa.opt_interU ha hb
  refine ⟨c, hc, sem, fun i hi => ?_⟩
  obtain ⟨n, e, hn⟩ := succ_of_le (hJ i hi)
  rw [e, optMapIFun, Erlang.program.«Elixir.Module.Types.Descr:-opt_map_leaf_intersection/3-fun-0-/2».pure]
  simpa [Elixir.Module.Types.Descr.«-opt_map_leaf_intersection/3-fun-0-/3»] using run n hn

theorem opt_ifun (S : List (Term × Term)) (oa : OptIAt Ein Ein E V den K S) :
    IFunI Ein E den (K + 1) (optMapIFun (.map S)) := by
  intro m hm a b ha hb
  obtain ⟨c, hc, sem, run⟩ := opt_ifunU S oa (fun _ : Unit => True) (fun _ => m) (fun _ _ => hm) a b ha hb
  exact ⟨c, hc, sem, run () trivial⟩

/-- `map_closed_subtype_of_open?/2` returns a Boolean, and `true` only when the closed fields allow less than the
open ones, the same at every call depth from `K`. -/
theorem cso_valU (ef : OptBase E V den K) : ∀ N (l₁ l₂ : List (Term × Term)), l₁.length + l₂.length ≤ N →
    FieldsV E l₁ → FieldsV E l₂ → ∃ c : Bool,
      (∀ m, K ≤ m → Elixir.Module.Types.Descr.«map_closed_subtype_of_open?/2» (D m) (fieldsTerm l₁) (fieldsTerm l₂) =
        .ok (boolAtom c)) ∧ (c = Bool.true → ∀ s o, FSem den (.atom "closed") l₁ s o → FSem den (.atom "open") l₂ s o) := by
  intro N
  induction N with
  | zero =>
    intro l₁ l₂ size _ _
    have : l₁ = [] ∧ l₂ = [] := by constructor <;> (apply List.eq_nil_of_length_eq_zero; omega)
    obtain ⟨rfl, rfl⟩ := this
    refine ⟨Bool.true, fun m hm => ?_, fun _ s o _ => fsem_nil.mpr (Or.inl rfl)⟩
    rw [Elixir.Module.Types.Descr.«map_closed_subtype_of_open?/2».eq_def]
    simp [fieldsTerm, Term.list, boolAtom]
  | succ N ih =>
    intro l₁ l₂ size h₁ h₂
    match l₂ with
    | [] =>
      refine ⟨Bool.true, fun m hm => ?_, fun _ s o _ => fsem_nil.mpr (Or.inl rfl)⟩
      rw [Elixir.Module.Types.Descr.«map_closed_subtype_of_open?/2».eq_def]
      cases l₁ <;> simp [fieldsTerm, Term.list, boolAtom]
    | (k₂, f₂) :: t₂ =>
      obtain ⟨b, rfl⟩ := (h₂.1 _ List.mem_cons_self).1
      obtain ⟨u₂, o₂, rfl, hu₂⟩ := (h₂.1 _ List.mem_cons_self).2
      have s₂ := fieldsV_tail h₂
      have hd₂ := fieldsV_head h₂
      simp only [List.length_cons] at size
      -- the key of the open literal missing from the closed one
      have missing : ∀ (l : List (Term × Term)), (∀ e ∈ l, Term.compare (Term.fuel (.atom b) e.1) (.atom b) e.1 = .lt) → FieldsV E l →
          l.length + t₂.length ≤ N →
          (Elixir.Module.Types.Descr.«map_closed_subtype_of_open?/2» (D K) (fieldsTerm l) (fieldsTerm t₂) =
            Elixir.Module.Types.Descr.«map_closed_subtype_of_open?/2» (D K) (fieldsTerm l)
              (fieldsTerm ((.atom b, .tuple #[u₂, boolAtom o₂]) :: t₂)) →
            True) →
          ∃ c : Bool, (∀ m, K ≤ m → Lynx.Except.andAlso (pure (boolAtom o₂))
              (Elixir.Module.Types.Descr.«map_closed_subtype_of_open?/2» (D m) (fieldsTerm l) (fieldsTerm t₂))
              Bool.true = .ok (boolAtom c)) ∧
            (c = Bool.true → ∀ s o, FSem den (.atom "closed") l s o →
              FSem den (.atom "open") ((.atom b, .tuple #[u₂, boolAtom o₂]) :: t₂) s o) := by
        intro l above sl sz _
        obtain ⟨c, run, sound⟩ := ih l t₂ sz sl s₂
        refine ⟨o₂ && c, fun m hm => ?_, fun e s o h => ?_⟩
        · cases o₂ <;> simp [boolAtom, Lynx.Except.andAlso, run m hm]
        · simp only [Bool.and_eq_true] at e
          obtain ⟨rfl, ec⟩ := e
          by_cases bs : b = s
          · subst bs
            rw [fsem_cons_self, fieldSem_mk]
            rw [fsem_none (lookup_above above)] at h
            rcases h with h | h
            · exact absurd h (by decide)
            · exact Or.inl ⟨h, rfl⟩
          · rw [fsem_cons_ne bs]
            exact sound ec s o h
      rcases l₁ with _ | ⟨⟨k₁, f₁⟩, t₁⟩
      · obtain ⟨c, run, sound⟩ := missing [] (by simp) ⟨by simp, by simp⟩ (by simp; omega) (fun _ => trivial)
        refine ⟨c, fun m hm => ?_, sound⟩
        rw [Elixir.Module.Types.Descr.«map_closed_subtype_of_open?/2».eq_def]
        simpa [fieldsTerm, Term.list] using run m hm
      · simp only [List.length_cons] at size
        obtain ⟨a, rfl⟩ := (h₁.1 _ List.mem_cons_self).1
        obtain ⟨u₁, o₁, rfl, hu₁⟩ := (h₁.1 _ List.mem_cons_self).2
        have s₁ := fieldsV_tail h₁
        have hd₁ := fieldsV_head h₁
        rcases cmp : Term.compare (Term.fuel (.atom a) (.atom b)) (.atom a) (.atom b)
        · obtain ⟨c, run, sound⟩ := ih t₁ _ (by simp; omega) s₁ h₂
          refine ⟨c, fun m hm => ?_, fun e s o h => ?_⟩
          · rw [Elixir.Module.Types.Descr.«map_closed_subtype_of_open?/2».eq_def]
            simp [fieldsTerm, Term.list, Erlang.erlang.«</2», cmp] at run ⊢
            exact run m hm
          · by_cases as : a = s
            · subst as
              have above : ∀ y ∈ (Term.atom b, Term.tuple #[u₂, boolAtom o₂]) :: t₂, Term.compare (Term.fuel (.atom a) y.1) (.atom a) y.1 = .lt := by
                intro y my
                rcases List.mem_cons.mp my with rfl | my
                · exact cmp
                · exact cmp_lt_trans cmp (hd₂ y my)
              exact (fsem_none (lookup_above above) o).mpr (Or.inl rfl)
            · rw [fsem_cons_ne as] at h
              exact sound e s o h
        · have ab : a = b := Std.compare_eq_iff_eq.mp (by rw [← atoms_cmp]; exact cmp)
          subst ab
          obtain ⟨c₁, run₁, sound₁⟩ := field_sub_boolU ef ⟨u₁, o₁, rfl, hu₁⟩ ⟨u₂, o₂, rfl, hu₂⟩
          obtain ⟨c, run, sound⟩ := ih t₁ t₂ (by omega) s₁ s₂
          refine ⟨c₁ && c, fun m hm => ?_, fun e s o h => ?_⟩
          · rw [Elixir.Module.Types.Descr.«map_closed_subtype_of_open?/2».eq_def]
            have notLt : ¬(Term.compare (Term.fuel (.atom a) (.atom a)) (.atom a) (.atom a)).isLT = Bool.true := by simp
            simp only [fieldsTerm, Term.list, List.map] at run ⊢
            cases c₁ <;> simp [Erlang.erlang.«</2», Erlang.erlang.«=:=/2», run₁ m hm, run m hm]
          · simp only [Bool.and_eq_true] at e
            by_cases as : a = s
            · subst as
              rw [fsem_cons_self] at h ⊢
              exact sound₁ e.1 o h
            · rw [fsem_cons_ne as] at h ⊢
              exact sound e.2 s o h
        · have cmp' : Term.compare (Term.fuel (.atom b) (.atom a)) (.atom b) (.atom a) = .lt := Lynx.Term.compare_gt_iff_lt.mp cmp
          have above : ∀ y ∈ (Term.atom a, Term.tuple #[u₁, boolAtom o₁]) :: t₁, Term.compare (Term.fuel (.atom b) y.1) (.atom b) y.1 = .lt := by
            intro y my
            rcases List.mem_cons.mp my with rfl | my
            · exact cmp'
            · exact cmp_lt_trans cmp' (hd₁ y my)
          obtain ⟨c, run, sound⟩ := missing _ above h₁ (by simp; omega) (fun _ => trivial)
          refine ⟨c, fun m hm => ?_, sound⟩
          rw [Elixir.Module.Types.Descr.«map_closed_subtype_of_open?/2».eq_def]
          have ne : ¬compareExact (fuel (.atom b) (.atom a)) (.atom b) (.atom a) = .eq := by
            intro e
            have := (atom_compareExact_eq b (.atom a)).mp e
            simp at this
            subst this
            exact cmp_lt_ne cmp' rfl
          have ba : ¬b = a := fun h => by subst h; exact cmp_lt_ne cmp' rfl
          simp only [fieldsTerm, Term.list, List.map] at run ⊢
          simp [Erlang.erlang.«</2», Erlang.erlang.«=:=/2», cmp, ba]
          simpa using run m hm

/-- `map_closed_subtype_of_open?/2` returns a Boolean, and `true` only when the closed fields allow less than the
open ones. -/
theorem cso_val (ef : OptBase E V den K) {m : Nat} (hm : K ≤ m) : ∀ N (l₁ l₂ : List (Term × Term)), l₁.length + l₂.length ≤ N →
    FieldsV E l₁ → FieldsV E l₂ → ∃ c : Bool,
      Elixir.Module.Types.Descr.«map_closed_subtype_of_open?/2» (D m) (fieldsTerm l₁) (fieldsTerm l₂) =
        .ok (boolAtom c) ∧ (c = Bool.true → ∀ s o, FSem den (.atom "closed") l₁ s o → FSem den (.atom "open") l₂ s o) :=
  fun N l₁ l₂ size h₁ h₂ => let ⟨c, run, sound⟩ := cso_valU ef N l₁ l₂ size h₁ h₂; ⟨c, run m hm, sound⟩

theorem inter_plainM {x y : Term} (wx : Bdd (MLit E) x) (wy : Bdd (MLit E) y) :
    ∃ r, Elixir.Module.Types.Descr.«map_intersection/2» x y = .ok r ∧ MField E r ∧
      ∀ w, denMF E den r w = (denMF E den x w && denMF E den y w) := by
  obtain ⟨r, hr, okr, semr⟩ := inter_ok wx wy
  refine ⟨r, by rw [map_intersection_bdd (not_top_of_ok wx mlit_not) (not_top_of_ok wy mlit_not), hr],
    Or.inr (okr _ wx wy), fun w => ?_⟩
  rw [denMF_bdd (okr _ wx wy), denMF_bdd wx, denMF_bdd wy, semr _ (valM_resp w)]

theorem mlit_leaf {k : Int} {a b : Term} (h : MLit E (.tuple #[.integer k, a, b])) :
    ∃ l : List (Term × Term), b = fieldsTerm l ∧ TagV E a ∧ FieldsV E l ∧ ¬(a = .atom "open" ∧ l = []) ∧
      (a = .atom "open" → 0 ≤ k) ∧ (a = .atom "closed" → k < 0) := by
  obtain ⟨⟨k', t, l, e, g, sl⟩, nt, key⟩ := h
  obtain ⟨e₀, e₁, e₂⟩ := tuple3_eq e
  simp only [Term.integer.injEq] at e₀
  subst e₀ e₁ e₂
  refine ⟨l, rfl, g, sl, fun ⟨o, n⟩ => nt ⟨_, by rw [o, n]; rfl⟩, fun o => ?_, fun c => ?_⟩
  · subst o
    have kk := key k "open" (l.map fun e => .tuple #[e.1, e.2]) rfl
    refine kk.2 rfl fun ne => nt ⟨.integer k, ?_⟩
    have : l = [] := by cases l <;> simp_all
    subst this; rfl
  · subst c
    exact (key k "closed" (l.map fun e => .tuple #[e.1, e.2]) rfl).1 rfl

/-- New map leaves get the keys Descr gives them, whatever their tag. -/
theorem leaf_new_keyM {tag : Term} (g : TagV E tag) (l : List Term) :
    ∃ k : Int, Elixir.Module.Types.Descr.«bdd_leaf_new/2» tag (Term.list l) =
      .ok (.tuple #[.integer k, tag, Term.list l]) ∧ KeyOk (.tuple #[.integer k, tag, Term.list l]) := by
  rcases g with rfl | rfl | ⟨dl, rfl, -⟩
  · exact leaf_new_key "open" (Or.inl rfl) l
  · exact leaf_new_key "closed" (Or.inr rfl) l
  · obtain ⟨hash, hrun, -⟩ := Erlang.erlang.phash2_range (.cons (fieldsTerm dl) (Term.list l))
    refine ⟨min (l.length : Int) 2147483647 * 134217728 + hash, ?_, fun k tag l' e => ?_⟩
    · have ne := fieldsTerm_ne_atom dl "closed"
      generalize fieldsTerm dl = T at ne hrun ⊢
      unfold Elixir.Module.Types.Descr.«bdd_leaf_new/2»
      split
      · exact absurd rfl ne
      · simp [hrun, leaf_key_val]
    · obtain ⟨-, e₂, -⟩ := tuple3_eq e
      exact absurd e₂ (fieldsTerm_ne_atom dl tag)

/-- The clause of `opt_map_intersection/3` for two leaves that are not all maps. -/
theorem opt_map_inter_leavesG {d : Dispatcher} {S : Term} {k₁ k₂ : Int} {t₁ t₂ : Term}
    {l₁ l₂ : List (Term × Term)} (n₁ : ¬(t₁ = .atom "open" ∧ l₁ = [])) (n₂ : ¬(t₂ = .atom "open" ∧ l₂ = []))
    (ne : compareExact (fuel (.tuple #[.integer k₂, t₂, fieldsTerm l₂]) (.tuple #[.integer k₁, t₁, fieldsTerm l₁])) (.tuple #[.integer k₂, t₂, fieldsTerm l₂]) (.tuple #[.integer k₁, t₁, fieldsTerm l₁]) ≠ .eq) :
    (Elixir.Module.Types.Descr.«opt_bdd_seen/4» S (.atom "map_intersection") (.tuple #[.integer k₁, t₁, fieldsTerm l₁])
        (.tuple #[.integer k₂, t₂, fieldsTerm l₂]) = .ok (.atom "seen") →
      Elixir.Module.Types.Descr.«opt_map_intersection/3» d (.tuple #[.integer k₁, t₁, fieldsTerm l₁])
        (.tuple #[.integer k₂, t₂, fieldsTerm l₂]) S =
        Elixir.Module.Types.Descr.«map_intersection/2» (.tuple #[.integer k₁, t₁, fieldsTerm l₁])
          (.tuple #[.integer k₂, t₂, fieldsTerm l₂])) ∧
    (∀ S', Elixir.Module.Types.Descr.«opt_bdd_seen/4» S (.atom "map_intersection")
        (.tuple #[.integer k₁, t₁, fieldsTerm l₁]) (.tuple #[.integer k₂, t₂, fieldsTerm l₂]) =
        .ok (.tuple #[.atom "ok", S']) →
      Elixir.Module.Types.Descr.«opt_map_intersection/3» d (.tuple #[.integer k₁, t₁, fieldsTerm l₁])
        (.tuple #[.integer k₂, t₂, fieldsTerm l₂]) S =
        Elixir.Module.Types.Descr.«opt_map_leaf_intersection/3» d (.tuple #[.integer k₁, t₁, fieldsTerm l₁])
          (.tuple #[.integer k₂, t₂, fieldsTerm l₂]) S') := by
  constructor <;> intros <;>
  · unfold Elixir.Module.Types.Descr.«opt_map_intersection/3»
    split
    · rename_i heq; exact (leaf_not_top n₁ heq).elim
    · rename_i heq _; exact (leaf_not_top n₂ heq).elim
    simp only [leaf_guard]
    rw [ite_eq_right (by simpa using ne)]
    simp_all

/-- Exactly equal map leaves intersect to the first. -/
theorem opt_map_inter_sameG {d : Dispatcher} {S : Term} {k₁ k₂ : Int} {t₁ t₂ : Term}
    {l₁ l₂ : List (Term × Term)} (n₁ : ¬(t₁ = .atom "open" ∧ l₁ = [])) (n₂ : ¬(t₂ = .atom "open" ∧ l₂ = []))
    (e : compareExact (fuel (.tuple #[.integer k₂, t₂, fieldsTerm l₂]) (.tuple #[.integer k₁, t₁, fieldsTerm l₁])) (.tuple #[.integer k₂, t₂, fieldsTerm l₂]) (.tuple #[.integer k₁, t₁, fieldsTerm l₁]) = .eq) :
    Elixir.Module.Types.Descr.«opt_map_intersection/3» d (.tuple #[.integer k₁, t₁, fieldsTerm l₁])
      (.tuple #[.integer k₂, t₂, fieldsTerm l₂]) S = .ok (.tuple #[.integer k₁, t₁, fieldsTerm l₁]) := by
  unfold Elixir.Module.Types.Descr.«opt_map_intersection/3»
  split
  · rename_i heq; exact (leaf_not_top n₁ heq).elim
  · rename_i heq _; exact (leaf_not_top n₂ heq).elim
  simp only [leaf_guard]
  rw [ite_eq_left (by simpa using e)]
  rfl

theorem opt_map_inter_top_eqG {d : Dispatcher} {x S : Term} {k : Term} (hx : ∀ k, x ≠ .tuple #[k, .atom "open", .nil]) :
    Elixir.Module.Types.Descr.«opt_map_intersection/3» d x (.tuple #[k, .atom "open", .nil]) S = .ok x := by
  unfold Elixir.Module.Types.Descr.«opt_map_intersection/3»
  split
  · exact (hx _ rfl).elim
  · rfl
  all_goals rename_i h
  all_goals first | exact (h _ rfl).elim | (exfalso; simp_all)

theorem opt_map_inter_plain_eqG {d : Dispatcher} {x y S : Term} (tx : ∀ k, x ≠ .tuple #[k, .atom "open", .nil])
    (ty : ∀ k, y ≠ .tuple #[k, .atom "open", .nil])
    (h3 : ∀ a b c a' b' c', x = .tuple #[a, b, c] → y = .tuple #[a', b', c'] → False)
    (h4 : ∀ k tg fo a b c u e, (tg = .atom "open" ∨ tg = .atom "closed") → x = .tuple #[k, tg, fo] →
      y = .tuple #[a, b, c, u, e] → False)
    (h5 : ∀ k tg fo a b c u e, (tg = .atom "open" ∨ tg = .atom "closed") → y = .tuple #[k, tg, fo] →
      x = .tuple #[a, b, c, u, e] → False) :
    Elixir.Module.Types.Descr.«opt_map_intersection/3» d x y S = Elixir.Module.Types.Descr.«map_intersection/2» x y := by
  have ne : ∀ a b c, x = .tuple #[a, b, c] → compareExact (fuel y x) y x ≠ .eq := by
    rintro a b c rfl e
    obtain ⟨_, _, _, rfl, -⟩ := exact_tuple3 e
    exact h3 _ _ _ _ _ _ rfl rfl
  unfold Elixir.Module.Types.Descr.«opt_map_intersection/3»
  split
  · exact (tx _ rfl).elim
  · exact (ty _ rfl).elim
  · simp only [leaf_guard]
    split
    · rw [ite_eq_right (ne _ _ _ rfl)]
      split
      all_goals first
        | rfl
        | exact (h3 _ _ _ _ _ _ rfl rfl).elim
        | exact (h4 _ _ _ _ _ _ _ _ (Or.inl rfl) rfl rfl).elim
        | exact (h4 _ _ _ _ _ _ _ _ (Or.inr rfl) rfl rfl).elim
        | exact (h5 _ _ _ _ _ _ _ _ (Or.inl rfl) rfl rfl).elim
        | exact (h5 _ _ _ _ _ _ _ _ (Or.inr rfl) rfl rfl).elim
        | (exfalso; simp_all
           first
             | exact h4 _ _ _ _ _ _ _ _ (Or.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl
             | exact h4 _ _ _ _ _ _ _ _ (Or.inr rfl) rfl rfl rfl rfl rfl rfl rfl rfl
             | exact h5 _ _ _ _ _ _ _ _ (Or.inl rfl) rfl rfl rfl rfl rfl rfl rfl rfl
             | exact h5 _ _ _ _ _ _ _ _ (Or.inr rfl) rfl rfl rfl rfl rfl rfl rfl rfl)
    · split
      all_goals first
        | rfl
        | exact (h3 _ _ _ _ _ _ rfl rfl).elim
        | exact (h4 _ _ _ _ _ _ _ _ (Or.inl rfl) rfl rfl).elim
        | exact (h4 _ _ _ _ _ _ _ _ (Or.inr rfl) rfl rfl).elim
        | exact (h5 _ _ _ _ _ _ _ _ (Or.inl rfl) rfl rfl).elim
        | exact (h5 _ _ _ _ _ _ _ _ (Or.inr rfl) rfl rfl).elim

theorem opt_map_inter_push_lG {d : Dispatcher} {S : Term} {k : Term} {fo : Term} (nt : fo ≠ .nil)
    {h lit c u e : Term} :
    Elixir.Module.Types.Descr.«opt_map_intersection/3» d (.tuple #[k, .atom "open", fo]) (.tuple #[h, lit, c, u, e]) S =
      Elixir.Module.Types.Descr.«bdd_open_leaf_intersection/3» d (.tuple #[h, lit, c, u, e]) (.tuple #[k, .atom "open", fo])
        (.function false "Elixir.Module.Types.Descr" "map_closed_subtype_of_open?" 2 #[]) := by
  unfold Elixir.Module.Types.Descr.«opt_map_intersection/3»
  split
  all_goals first
    | rfl
    | (simp_all; done)
    | (simp only [leaf_guard, node_ne3, ite_false]
       first
         | rfl
         | (split <;> first | rfl | (simp_all; done)))

theorem opt_map_inter_push_rG {d : Dispatcher} {S : Term} {k : Term} {fo : Term} (nt : fo ≠ .nil)
    {h lit c u e : Term} :
    Elixir.Module.Types.Descr.«opt_map_intersection/3» d (.tuple #[h, lit, c, u, e]) (.tuple #[k, .atom "open", fo]) S =
      Elixir.Module.Types.Descr.«bdd_open_leaf_intersection/3» d (.tuple #[h, lit, c, u, e]) (.tuple #[k, .atom "open", fo])
        (.function false "Elixir.Module.Types.Descr" "map_closed_subtype_of_open?" 2 #[]) := by
  unfold Elixir.Module.Types.Descr.«opt_map_intersection/3»
  split
  all_goals first
    | rfl
    | (simp_all; done)
    | (simp only [leaf_guard, node_ne3, ite_false]
       first
         | rfl
         | (split <;> first | rfl | (simp_all; done)))

theorem opt_map_inter_closed_lG {d : Dispatcher} {S : Term} {k : Term} {fo : Term} {h lit c u e : Term} :
    Elixir.Module.Types.Descr.«opt_map_intersection/3» d (.tuple #[k, .atom "closed", fo]) (.tuple #[h, lit, c, u, e]) S =
      Elixir.Module.Types.Descr.«bdd_closed_leaf_intersection/3» d (.tuple #[h, lit, c, u, e])
        (.tuple #[k, .atom "closed", fo])
        (.function false "Elixir.Module.Types.Descr" "-opt_map_intersection/3-fun-0-" 2 #[S]) := by
  unfold Elixir.Module.Types.Descr.«opt_map_intersection/3»
  split
  all_goals first
    | rfl
    | (simp_all; done)
    | (simp only [leaf_guard, node_ne3, ite_false]
       first
         | rfl
         | (split <;> first | rfl | (simp_all; done)))

theorem opt_map_inter_closed_rG {d : Dispatcher} {S : Term} {k : Term} {fo : Term} {h lit c u e : Term} :
    Elixir.Module.Types.Descr.«opt_map_intersection/3» d (.tuple #[h, lit, c, u, e]) (.tuple #[k, .atom "closed", fo]) S =
      Elixir.Module.Types.Descr.«bdd_closed_leaf_intersection/3» d (.tuple #[h, lit, c, u, e])
        (.tuple #[k, .atom "closed", fo])
        (.function false "Elixir.Module.Types.Descr" "-opt_map_intersection/3-fun-1-" 2 #[S]) := by
  unfold Elixir.Module.Types.Descr.«opt_map_intersection/3»
  split
  all_goals first
    | rfl
    | (simp_all; done)
    | (simp only [leaf_guard, node_ne3, ite_false]
       first
         | rfl
         | (split <;> first | rfl | (simp_all; done)))

/-- Optimized intersections of map literals hold the maps of both, the same at every call depth from `K + 2`. -/
theorem leaf_interU {R : Term → Prop} (ef : OptBase E V den K) (inR : ∀ {a}, Ein a → R a) (rE : ∀ {a}, R a → E a)
    (tin : Ein (.atom "term")) (nin : Ein (.map [])) (bi : ∀ {a b c}, Ein a → Ein b → (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) →
      R c)
    {k₁ k₂ : Int} {a₁ b₁ a₂ b₂ : Term}
    (lx₀ : MLit Ein (.tuple #[.integer k₁, a₁, b₁])) (ly₀ : MLit Ein (.tuple #[.integer k₂, a₂, b₂]))
    (S : List (Term × Term)) (oe : OptSeen (OptIAt Ein Ein R V den K) S "map_intersection" (MLit Ein) (MLit Ein)) :
    ∃ r, (∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) (.tuple #[.integer k₁, a₁, b₁])
        (.tuple #[.integer k₂, a₂, b₂]) (.map S) = .ok r) ∧ MField R r ∧
      ∀ w, denMF E den r w = (denMF E den (.tuple #[.integer k₁, a₁, b₁]) w &&
        denMF E den (.tuple #[.integer k₂, a₂, b₂]) w) := by
  have inc : ∀ {a}, Ein a → E a := fun h => rE (inR h)
  have lx := MLit.mono (fun _ => inc) lx₀
  have ly := MLit.mono (fun _ => inc) ly₀
  have lxR := MLit.mono (fun _ => inR) lx₀
  have lyR := MLit.mono (fun _ => inR) ly₀
  obtain ⟨l₁, rfl, g₁₀, s₁₀, n₁, -, c₁⟩ := mlit_leaf lx₀
  obtain ⟨l₂, rfl, g₂₀, s₂₀, n₂, -, c₂⟩ := mlit_leaf ly₀
  have g₁ := TagV.mono (fun _ => inc) g₁₀
  have g₂ := TagV.mono (fun _ => inc) g₂₀
  have s₁ := FieldsV.mono (fun _ => inc) s₁₀
  have s₂ := FieldsV.mono (fun _ => inc) s₂₀
  by_cases same : compareExact (fuel (.tuple #[.integer k₂, a₂, fieldsTerm l₂]) (.tuple #[.integer k₁, a₁, fieldsTerm l₁])) (.tuple #[.integer k₂, a₂, fieldsTerm l₂]) (.tuple #[.integer k₁, a₁, fieldsTerm l₁]) = .eq
  · exact ⟨_, fun _ _ => opt_map_inter_sameG n₁ n₂ same, Or.inr (Bdd.leaf_iff.mpr lxR), fun w => by
      rw [denMF_exact (Or.inr (Bdd.leaf_iff.mpr lx)) (Or.inr (Bdd.leaf_iff.mpr ly)) same, Bool.and_self]⟩
  rcases opt_bdd_seen_map S (.atom "map_intersection") (.tuple #[.integer k₁, a₁, fieldsTerm l₁])
      (.tuple #[.integer k₂, a₂, fieldsTerm l₂]) with seen | ⟨S', ok⟩
  · obtain ⟨r, hr, -, sr⟩ := inter_plainM (Bdd.leaf_iff.mpr lx) (Bdd.leaf_iff.mpr ly)
    obtain ⟨r', hr', fr, -⟩ := inter_plainM (den := den) (Bdd.leaf_iff.mpr lxR) (Bdd.leaf_iff.mpr lyR)
    rw [hr] at hr'; cases hr'
    exact ⟨r, fun _ _ => by rw [(opt_map_inter_leavesG n₁ n₂ same).1 seen, hr], fr, sr⟩
  have oa := oe _ _ S' lx₀ ly₀ ok
  rcases literal_valIU ef.mopsE ef.mdopsE ef.msemZ.sound (fun n => K + 1 ≤ n) (fun n => n) (fun _ h => by omega)
    inR rE tin nin (opt_ifunU S' oa _ (fun n => n) (fun _ h => h)) (opt_ifunU S' oa _ (fun n => n + 1) (fun _ h => by omega))
    bi (S := []) rfl g₁₀ g₂₀ s₁₀ s₂₀ with ⟨tR, l, run, gR, sl, sem⟩ | ⟨disj, run⟩
  · obtain ⟨k, hk, key⟩ := leaf_new_keyM gR (l.map fun e => .tuple #[e.1, e.2])
    have hk' : Elixir.Module.Types.Descr.«bdd_leaf_new/2» tR (fieldsTerm l) =
        .ok (.tuple #[.integer k, tR, fieldsTerm l]) := hk
    refine ⟨.tuple #[.integer k, tR, fieldsTerm l], fun m hm => ?_, leaf_field gR sl key, fun v => ?_⟩
    · obtain ⟨n, rfl, hn⟩ := succ_of_le (show K + 1 + 1 ≤ m by omega)
      rw [(opt_map_inter_leavesG n₁ n₂ same).2 _ ok]
      have run := run n hn
      simp only [optMapIFun] at run
      simp [Elixir.Module.Types.Descr.«opt_map_leaf_intersection/3», run, hk']
    · apply Bool.eq_iff_iff.mpr
      rw [Bool.and_eq_true, denMF_leaf ef (FieldsV.mono (fun _ => rE) sl) (TagV.mono (fun _ => rE) gR), denMF_leaf ef s₁ g₁,
        denMF_leaf ef s₂ g₂]
      exact sem v
  · refine ⟨.atom "bdd_bot", fun m hm => ?_, Or.inr Bdd.bot, fun v => ?_⟩
    · obtain ⟨n, rfl, hn⟩ := succ_of_le (show K + 1 + 1 ≤ m by omega)
      rw [(opt_map_inter_leavesG n₁ n₂ same).2 _ ok]
      have run := run n hn
      simp only [optMapIFun] at run
      simp [Elixir.Module.Types.Descr.«opt_map_leaf_intersection/3», run, Lynx.Except.tryWith,
        Lynx.Exception.classTerm, Lynx.Exception.reason]
    · rw [denMF_bdd Bdd.bot]
      symm
      apply Bool.eq_false_iff.mpr
      intro h
      rw [Bool.and_eq_true, denMF_leaf ef s₁ g₁, denMF_leaf ef s₂ g₂] at h
      exact disj v h

/-- Optimized intersections of map literals hold the maps of both. -/
theorem leaf_inter {R : Term → Prop} (ef : OptBase E V den K) (inR : ∀ {a}, Ein a → R a) (rE : ∀ {a}, R a → E a)
    (tin : Ein (.atom "term")) (nin : Ein (.map [])) (bi : ∀ {a b c}, Ein a → Ein b → (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) →
      R c)
    {m : Nat} (hm : K + 2 ≤ m) {k₁ k₂ : Int} {a₁ b₁ a₂ b₂ : Term}
    (lx₀ : MLit Ein (.tuple #[.integer k₁, a₁, b₁])) (ly₀ : MLit Ein (.tuple #[.integer k₂, a₂, b₂]))
    (S : List (Term × Term)) (oe : OptSeen (OptIAt Ein Ein R V den K) S "map_intersection" (MLit Ein) (MLit Ein)) :
    ∃ r, Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) (.tuple #[.integer k₁, a₁, b₁])
        (.tuple #[.integer k₂, a₂, b₂]) (.map S) = .ok r ∧ MField R r ∧
      ∀ w, denMF E den r w = (denMF E den (.tuple #[.integer k₁, a₁, b₁]) w &&
        denMF E den (.tuple #[.integer k₂, a₂, b₂]) w) :=
  let ⟨r, run, rest⟩ := leaf_interU ef inR rE tin nin bi lx₀ ly₀ S oe; ⟨r, run m hm, rest⟩

/-- Pushing an open map literal below closed literals keeps exactly the maps of both, the same at every call depth from
`K + 1`. -/
theorem push_open_mapU {R : Term → Prop} (ef : OptBase E V den K) (rE : ∀ {a}, R a → E a) {H : Int}
    {lo : List (Term × Term)} (hL : MLit R (.tuple #[.integer H, .atom "open", fieldsTerm lo])) (hH : 0 ≤ H) {b : Term}
    (wb : Bdd (MLit R) b) :
    ∃ r, (∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«bdd_open_leaf_intersection/3» (D m) b
        (.tuple #[.integer H, .atom "open", fieldsTerm lo])
        (.function false "Elixir.Module.Types.Descr" "map_closed_subtype_of_open?" 2 #[]) = .ok r) ∧
      MField R r ∧ ∀ w, denMF E den r w =
        (denMF E den b w && denMF E den (.tuple #[.integer H, .atom "open", fieldsTerm lo]) w) := by
  have upE : ∀ t, MLit R t → MLit E t := fun _ => MLit.mono fun _ => rE
  have hLE := upE _ hL
  have so : FieldsV E lo := by
    obtain ⟨⟨_, _, l', e, -, sl'⟩, -⟩ := hLE
    obtain ⟨-, -, e₂⟩ := tuple3_eq e
    rwa [fieldsTerm_inj e₂]
  obtain ⟨r, run, okr, semr⟩ := open_leaf_okF (Val := fun ρ => ∃ w, ρ = valM E den w) (fun ρ ⟨w, e⟩ => e ▸ valM_resp w)
    (ok := MLit E) (fun m => K + 1 ≤ m) D hLE
    (fun k cl h => by
      obtain ⟨l, -, -, -, -, -, kc⟩ := mlit_leaf h
      exact closed_lt_openM (kc rfl) hH cl _)
    (fun k cl h => by
      obtain ⟨⟨k', tag, l, e, -, sl⟩, -⟩ := h
      obtain ⟨-, e₁, e₂⟩ := tuple3_eq e
      subst e₂ e₁
      obtain ⟨c, runc, sound⟩ := cso_valU ef _ l _ (Nat.le_refl _) sl so
      refine ⟨c, fun m hm => by
        obtain ⟨n, rfl, hn⟩ := succ_of_le hm
        rw [Erlang.program.«Elixir.Module.Types.Descr:map_closed_subtype_of_open?/2».pure (external := false)]
        exact runc n hn, fun cc ρ ⟨w, hw⟩ hρ => ?_⟩
      subst hw
      have lit : MapLitV E (.tuple #[.integer k, .atom "closed", fieldsTerm l]) := MapLitV.atom (Or.inr rfl) sl
      have ns := nsem_lit.mp ((valM_iff ef.mopsE ef.mdopsE ef.semR lit).mp hρ)
      exact (valM_iff ef.mopsE ef.mdopsE ef.semR hLE.1).mpr (nsem_lit.mpr ⟨fun s => sound cc s _ (ns s), fun k i => Or.inl rfl⟩))
    (MLit R) b wb upE
  have wr : Bdd (MLit E) r := okr (MLit E) upE hLE
  refine ⟨r, run, Or.inr (okr (MLit R) (fun t h => h) hL), fun w => ?_⟩
  rw [denMF_bdd wr, semr _ ⟨w, rfl⟩, denMF_bdd (wb.mono upE), denMF_bdd (Bdd.leaf_iff.mpr hLE), eval_leaf]

/-- Pushing an open map literal below closed literals keeps exactly the maps of both. -/
theorem push_open_map {R : Term → Prop} (ef : OptBase E V den K) (rE : ∀ {a}, R a → E a) {m : Nat} (hm : K + 1 ≤ m)
    {H : Int} {lo : List (Term × Term)} (hL : MLit R (.tuple #[.integer H, .atom "open", fieldsTerm lo])) (hH : 0 ≤ H)
    {b : Term} (wb : Bdd (MLit R) b) :
    ∃ r, Elixir.Module.Types.Descr.«bdd_open_leaf_intersection/3» (D m) b (.tuple #[.integer H, .atom "open", fieldsTerm lo])
        (.function false "Elixir.Module.Types.Descr" "map_closed_subtype_of_open?" 2 #[]) = .ok r ∧
      MField R r ∧ ∀ w, denMF E den r w =
        (denMF E den b w && denMF E den (.tuple #[.integer H, .atom "open", fieldsTerm lo]) w) :=
  let ⟨r, run, rest⟩ := push_open_mapU ef rE hL hH wb; ⟨r, run m hm, rest⟩

/-- Closed map literals do not hold every map. -/
theorem closed_not_all (ef : OptBase E V den K) {k : Int} {l : List (Term × Term)} (sl : FieldsV E l) :
    ∃ w, denMF E den (.tuple #[.integer k, .atom "closed", fieldsTerm l]) w = Bool.false := by
  obtain ⟨x⟩ := ef.inhabited
  obtain ⟨s, hs⟩ := fresh_name (keyNames l)
  refine ⟨fun key => if key = .atom s then some x else Option.none, ?_⟩
  cases h : denMF E den (.tuple #[.integer k, .atom "closed", fieldsTerm l]) _
  · rfl
  · have m := (denMF_leaf ef sl (TagV.atom (Or.inr rfl)) _).mp h
    have := m.atoms s
    rw [fsem_none (lookup_fresh hs)] at this
    simp at this

/-- Optimized intersections of a BDD of map literals with a closed literal, intersecting literals eagerly, hold the
maps of both, the same at every call depth from `K + 3`. -/
theorem closed_map_valU {R : Term → Prop} (ef : OptBase E V den K) (inR : ∀ {a}, Ein a → R a) (rE : ∀ {a}, R a → E a)
    (tin : Ein (.atom "term")) (nin : Ein (.map [])) (bi : ∀ {a b c}, Ein a → Ein b → (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) →
      R c)
    {k : Int} {l : List (Term × Term)}
    (ll₀ : MLit Ein (.tuple #[.integer k, .atom "closed", fieldsTerm l])) {b : Term} (wb : Bdd (MLit Ein) b)
    (S : List (Term × Term)) (f : Term)
    (hpure : ∀ n a, (D (n + 1)).pure f #[a, .tuple #[.integer k, .atom "closed", fieldsTerm l]] =
      Elixir.Module.Types.Descr.«opt_map_intersection/3» (D n) a (.tuple #[.integer k, .atom "closed", fieldsTerm l])
        (.map S))
    (oe : OptSeen (OptIAt Ein Ein R V den K) S "map_intersection" (MLit Ein) (MLit Ein)) :
    ∃ r, (∀ m, K + 3 ≤ m → Elixir.Module.Types.Descr.«bdd_closed_leaf_intersection/3» (D m) b
        (.tuple #[.integer k, .atom "closed", fieldsTerm l]) f = .ok r) ∧ Bdd (MLit R) r ∧
      ∀ w, eval (valM E den w) r = (eval (valM E den w) b && valM E den w (.tuple #[.integer k, .atom "closed", fieldsTerm l])) := by
  have up : ∀ t, MLit Ein t → MLit R t := fun _ => MLit.mono fun _ => inR
  have upE : ∀ t, MLit Ein t → MLit E t := fun _ => MLit.mono fun _ h => rE (inR h)
  have rE' : ∀ t, MLit R t → MLit E t := fun _ => MLit.mono fun _ => rE
  have ll := up _ ll₀
  have hf : ∀ a, MLit Ein a → ∃ r, (∀ m, K + 3 ≤ m →
      (D m).pure f #[a, .tuple #[.integer k, .atom "closed", fieldsTerm l]] = .ok r) ∧
      Bdd (MLit R) r ∧ ∀ ρ, (∃ w, ρ = valM E den w) →
        eval ρ r = (ρ a && ρ (.tuple #[.integer k, .atom "closed", fieldsTerm l])) := by
    intro a ha
    have ha₀ := ha
    obtain ⟨⟨k', tag', l'', rfl, -, -⟩, -, -⟩ := ha
    obtain ⟨r, run, fr, sr⟩ := leaf_interU ef inR rE tin nin bi ha₀ ll₀ S oe
    rcases fr with ⟨kt, rfl⟩ | wr
    · exfalso
      have sl' : FieldsV E l := by
        obtain ⟨l₀, e, -, s₀, -, -, -⟩ := mlit_leaf (upE _ ll₀); rwa [fieldsTerm_inj e]
      obtain ⟨w, hw⟩ := closed_not_all ef (k := k) sl'
      have := sr w
      rw [denMF_top, hw, Bool.and_false] at this
      cases this
    · refine ⟨r, fun m hm => ?_, wr, fun ρ ⟨w, e⟩ => ?_⟩
      · obtain ⟨n, rfl, hn⟩ := succ_of_le (show K + 2 + 1 ≤ m by omega)
        rw [hpure]; exact run n hn
      subst e
      have := sr w
      rw [denMF_bdd (wr.mono rE'), denMF_bdd (Bdd.leaf_iff.mpr (upE _ ha₀)), denMF_bdd (Bdd.leaf_iff.mpr (upE _ ll₀)), eval_leaf,
        eval_leaf] at this
      exact this
  obtain ⟨r, run, wr, sem⟩ := closed_leaf_semF (fun m => K + 3 ≤ m) D f _ (MLit Ein) (MLit R) up
    (fun ρ => ∃ w, ρ = valM E den w) (fun ρ ⟨w, e⟩ => e ▸ valM_resp w) ll ⟨k, _, _, rfl⟩ hf (MLit Ein) b wb (fun _ h => h)
  exact ⟨r, run, wr, fun w => sem _ ⟨w, rfl⟩⟩

/-- Optimized intersections of a BDD of map literals with a closed literal, intersecting literals eagerly, hold the
maps of both. -/
theorem closed_map_val {R : Term → Prop} (ef : OptBase E V den K) (inR : ∀ {a}, Ein a → R a) (rE : ∀ {a}, R a → E a)
    (tin : Ein (.atom "term")) (nin : Ein (.map [])) (bi : ∀ {a b c}, Ein a → Ein b → (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) →
      R c)
    {m : Nat} (hm : K + 3 ≤ m) {k : Int} {l : List (Term × Term)}
    (ll₀ : MLit Ein (.tuple #[.integer k, .atom "closed", fieldsTerm l])) {b : Term} (wb : Bdd (MLit Ein) b)
    (S : List (Term × Term)) (f : Term)
    (hpure : ∀ n a, (D (n + 1)).pure f #[a, .tuple #[.integer k, .atom "closed", fieldsTerm l]] =
      Elixir.Module.Types.Descr.«opt_map_intersection/3» (D n) a (.tuple #[.integer k, .atom "closed", fieldsTerm l])
        (.map S))
    (oe : OptSeen (OptIAt Ein Ein R V den K) S "map_intersection" (MLit Ein) (MLit Ein)) :
    ∃ r, Elixir.Module.Types.Descr.«bdd_closed_leaf_intersection/3» (D m) b
        (.tuple #[.integer k, .atom "closed", fieldsTerm l]) f = .ok r ∧ Bdd (MLit R) r ∧
      ∀ w, eval (valM E den w) r = (eval (valM E den w) b && valM E den w (.tuple #[.integer k, .atom "closed", fieldsTerm l])) :=
  let ⟨r, run, rest⟩ := closed_map_valU ef inR rE tin nin bi ll₀ wb S f hpure oe; ⟨r, run m hm, rest⟩

/-- Optimized intersections of map types hold the maps of both, the same at every call depth from `K + 3`. -/
theorem opt_map_inter_valU {R : Term → Prop} (ef : OptBase E V den K) (inR : ∀ {a}, Ein a → R a) (rE : ∀ {a}, R a → E a)
    (tin : Ein (.atom "term")) (nin : Ein (.map [])) (bi : ∀ {a b c}, Ein a → Ein b → (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) →
      R c)
    {x y : Term} (fx : MField Ein x) (fy : MField Ein y) (S : List (Term × Term))
    (oe : OptSeen (OptIAt Ein Ein R V den K) S "map_intersection" (MLit Ein) (MLit Ein)) :
    ∃ r, (∀ m, K + 3 ≤ m → Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) = .ok r) ∧
      MField R r ∧ ∀ w, denMF E den r w = (denMF E den x w && denMF E den y w) := by
  have up : ∀ t, MLit Ein t → MLit R t := fun _ => MLit.mono fun _ => inR
  have upE : ∀ t, MLit Ein t → MLit E t := fun _ => MLit.mono fun _ h => rE (inR h)
  have rE' : ∀ t, MLit R t → MLit E t := fun _ => MLit.mono fun _ => rE
  rcases fx with ⟨k, rfl⟩ | wx
  · exact ⟨y, fun _ _ => by unfold Elixir.Module.Types.Descr.«opt_map_intersection/3»; rfl, OField.mono up fy,
      fun w => by rw [denMF_top]; rfl⟩
  rcases fy with ⟨k, rfl⟩ | wy
  · exact ⟨x, fun _ _ => opt_map_inter_top_eqG (not_top_of_ok wx mlit_not), Or.inr (wx.mono up),
      fun w => by rw [denMF_top]; simp⟩
  have wxE : Bdd (MLit E) x := wx.mono upE
  have wyE : Bdd (MLit E) y := wy.mono upE
  have wxR : Bdd (MLit R) x := wx.mono up
  have wyR : Bdd (MLit R) y := wy.mono up
  have nx := not_top_of_ok wx mlit_not
  have ny := not_top_of_ok wy mlit_not
  have plain : (∀ m, Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) =
      Elixir.Module.Types.Descr.«map_intersection/2» x y) →
      ∃ r, (∀ m, K + 3 ≤ m → Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) = .ok r) ∧
        MField R r ∧ ∀ w, denMF E den r w = (denMF E den x w && denMF E den y w) := by
    intro e
    obtain ⟨r, hr, -, sr⟩ := inter_plainM wxE wyE
    obtain ⟨r', hr', fr, -⟩ := inter_plainM (den := den) wxR wyR
    rw [hr] at hr'; cases hr'
    exact ⟨r, fun m _ => by rw [e m, hr], fr, sr⟩
  have plainEq := fun h3 h4 h5 => plain (fun m => opt_map_inter_plain_eqG (d := D m) (S := .map S) nx ny h3 h4 h5)
  have xAtom : ∀ {s : String}, x = .atom s → ∃ r, (∀ m, K + 3 ≤ m →
      Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) = .ok r) ∧ MField R r ∧
      ∀ w, denMF E den r w = (denMF E den x w && denMF E den y w) := fun e => by
    subst e
    exact plainEq (fun _ _ _ _ _ _ e _ => by cases e) (fun _ _ _ _ _ _ _ _ _ e _ => by cases e)
      (fun _ _ _ _ _ _ _ _ _ _ e => by cases e)
  have yAtom : ∀ {s : String}, y = .atom s → ∃ r, (∀ m, K + 3 ≤ m →
      Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) = .ok r) ∧ MField R r ∧
      ∀ w, denMF E den r w = (denMF E den x w && denMF E den y w) := fun e => by
    subst e
    exact plainEq (fun _ _ _ _ _ _ _ e => by cases e) (fun _ _ _ _ _ _ _ _ _ _ e => by cases e)
      (fun _ _ _ _ _ _ _ _ _ e _ => by cases e)
  rcases wx.shape with ex | ex | ⟨k₁, a₁, b₁, rfl⟩ | ⟨h₁, lit₁, c₁, u₁, d₁, rfl⟩
  · exact xAtom ex
  · exact xAtom ex
  all_goals rcases wy.shape with ey | ey | ⟨k₂, a₂, b₂, rfl⟩ | ⟨h₂, lit₂, c₂, u₂, d₂, rfl⟩
  all_goals try exact yAtom ey
  -- two leaves
  · obtain ⟨r, run, rest⟩ := leaf_interU ef inR rE tin nin bi ((Bdd.leaf_iff).mp wx) ((Bdd.leaf_iff).mp wy) S oe
    exact ⟨r, fun m hm => run m (by omega), rest⟩
  -- a leaf and a node
  · have lx := (Bdd.leaf_iff).mp wx
    obtain ⟨l, rfl, g, sl, nl, op, -⟩ := mlit_leaf lx
    rcases g with rfl | rfl | ⟨dl, rfl, -⟩
    · have ne : l ≠ [] := fun e => nl ⟨rfl, e⟩
      obtain ⟨r, hr, fr, sr⟩ := push_open_mapU ef rE (up _ lx) (op rfl) wyR
      refine ⟨r, fun m hm => ?_, fr, fun v => by rw [sr v, Bool.and_comm]⟩
      rw [opt_map_inter_push_lG (fun e => ne (fieldsTerm_eq_nil.mp e))]
      exact hr m (by omega)
    · obtain ⟨r, run, wr, sr⟩ := closed_map_valU ef inR rE tin nin bi lx wy S _ (fun n a => by
        rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_map_intersection/3-fun-0-/2».pure]; rfl) oe
      refine ⟨r, fun m hm => by rw [opt_map_inter_closed_lG]; exact run m hm, Or.inr wr, fun v => ?_⟩
      rw [denMF_bdd (wr.mono rE'), denMF_bdd wxE, denMF_bdd wyE, sr v, eval_leaf, Bool.and_comm]
    · exact plainEq (fun _ _ _ _ _ _ _ e => by simp at e)
        (fun _ tg _ _ _ _ _ _ htg e _ => by
          obtain ⟨-, e₂, -⟩ := tuple3_eq e
          rcases htg with rfl | rfl <;> simp [fieldsTerm_ne_atom] at e₂)
        (fun _ _ _ _ _ _ _ _ _ _ e => by simp at e)
  -- a node and a leaf
  · have ly := (Bdd.leaf_iff).mp wy
    obtain ⟨l, rfl, g, sl, nl, op, -⟩ := mlit_leaf ly
    rcases g with rfl | rfl | ⟨dl, rfl, -⟩
    · have ne : l ≠ [] := fun e => nl ⟨rfl, e⟩
      obtain ⟨r, hr, fr, sr⟩ := push_open_mapU ef rE (up _ ly) (op rfl) wxR
      refine ⟨r, fun m hm => ?_, fr, sr⟩
      rw [opt_map_inter_push_rG (fun e => ne (fieldsTerm_eq_nil.mp e))]
      exact hr m (by omega)
    · obtain ⟨r, run, wr, sr⟩ := closed_map_valU ef inR rE tin nin bi ly wx S _ (fun n a => by
        rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_map_intersection/3-fun-1-/2».pure]; rfl) oe
      refine ⟨r, fun m hm => by rw [opt_map_inter_closed_rG]; exact run m hm, Or.inr wr, fun v => ?_⟩
      rw [denMF_bdd (wr.mono rE'), denMF_bdd wxE, denMF_bdd wyE, sr v, eval_leaf]
    · exact plainEq (fun _ _ _ _ _ _ e _ => by simp at e) (fun _ _ _ _ _ _ _ _ _ e _ => by simp at e)
        (fun _ tg _ _ _ _ _ _ htg e _ => by
          obtain ⟨-, e₂, -⟩ := tuple3_eq e
          rcases htg with rfl | rfl <;> simp [fieldsTerm_ne_atom] at e₂)
  -- two nodes
  · exact plainEq (fun _ _ _ _ _ _ e _ => by simp at e) (fun _ _ _ _ _ _ _ _ _ e _ => by simp at e)
      (fun _ _ _ _ _ _ _ _ _ e _ => by simp at e)

/-- Optimized intersections of map types hold the maps of both. -/
theorem opt_map_inter_val {R : Term → Prop} (ef : OptBase E V den K) (inR : ∀ {a}, Ein a → R a) (rE : ∀ {a}, R a → E a)
    (tin : Ein (.atom "term")) (nin : Ein (.map [])) (bi : ∀ {a b c}, Ein a → Ein b → (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) →
      R c)
    {m : Nat} (hm : K + 3 ≤ m) {x y : Term} (fx : MField Ein x)
    (fy : MField Ein y) (S : List (Term × Term))
    (oe : OptSeen (OptIAt Ein Ein R V den K) S "map_intersection" (MLit Ein) (MLit Ein)) :
    ∃ r, Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) = .ok r ∧ MField R r ∧
      ∀ w, denMF E den r w = (denMF E den x w && denMF E den y w) :=
  let ⟨r, run, rest⟩ := opt_map_inter_valU ef inR rE tin nin bi fx fy S oe; ⟨r, run m hm, rest⟩

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Optimized negations of map types of element types. -/

variable {nd : Term} {E Ein : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

theorem msem_one {a : String} {f : Term} {w : MW V} : MSem den (.atom "open") [(.atom a, f)] w ↔ FieldSem den f (w (.atom a)) := by
  constructor
  · intro h; simpa [FSem, TagSem, lookup_cons_atom] using h a
  · intro h
    refine ⟨fun s => ?_, fun k i => Or.inl rfl⟩
    unfold FSem TagSem
    rw [lookup_cons_atom]
    by_cases e : a = s
    · subst e; simpa using h
    · simp [e, mapLookup]

theorem fieldsV_one {a : String} {f : Term} (hf : FieldValue E f) : FieldsV E [(.atom a, f)] :=
  ⟨fun e me => by simp at me; subst me; exact ⟨⟨a, rfl⟩, hf⟩, by simp⟩

theorem denMF_one (ef : OptBase E V den K) {H : Int} {a : String} {f : Term} (hf : FieldValue E f) (w : MW V) :
    denMF E den (.tuple #[.integer H, .atom "open", fieldsTerm [(.atom a, f)]]) w = Bool.true ↔ FieldSem den f (w (.atom a)) := by
  rw [denMF_leaf ef (fieldsV_one hf) (Or.inl rfl), msem_one]

/-- Open maps of one field of an element type, with a key that is not negative. -/
theorem one_field (_ef : OptBase E V den K) {H : Int} {a : String} {c : Term} {o : Bool} (hH : 0 ≤ H) (hc : E c) :
    MField E (.tuple #[.integer H, .atom "open", fieldsTerm [(.atom a, .tuple #[c, boolAtom o])]]) := by
  refine leaf_field (Or.inl rfl) (fieldsV_one ⟨c, o, rfl, hc⟩) fun k tag l e => ?_
  obtain ⟨e₁, e₂, -⟩ := tuple3_eq e
  simp only [Term.integer.injEq, Term.atom.injEq] at e₁ e₂
  subst e₁ e₂
  exact ⟨fun h => by simp at h, fun _ _ => hH⟩

/-- Element types decide their emptiness exactly, the same at every call depth from `K`. -/
theorem OptBase.empty1U (ef : OptBase E V den K) {c : Term} (hc : E c) :
    ∃ b : Bool, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) c = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ v, ¬den c v) := by
  obtain ⟨b, run, sem⟩ := ef.empty [] hc
  rcases ef.static hc with rfl | ⟨C, rfl, -⟩ | ⟨r₀, x₀, st₀, rfl⟩
  · refine ⟨Bool.false, fun m _ => by simp [Elixir.Module.Types.Descr.«empty?/1», boolAtom], ?_⟩
    obtain ⟨v⟩ := ef.inhabited
    simp only [Bool.false_eq_true, false_iff]
    exact fun h => h v (ef.den_term v)
  · exact ⟨b, fun m hm => by simpa [Elixir.Module.Types.Descr.«empty?/1»] using run m hm,
      sem rfl⟩
  · exact ⟨b, fun m hm => by simpa [Elixir.Module.Types.Descr.«empty?/1»] using run m hm,
      sem rfl⟩

/-- Element types decide their emptiness exactly. -/
theorem OptBase.empty1 (ef : OptBase E V den K) {m : Nat} (hm : K ≤ m) {c : Term} (hc : E c) :
    ∃ b : Bool, Elixir.Module.Types.Descr.«empty?/1» (D m) c = .ok (boolAtom b) ∧ (b = Bool.true ↔ ∀ v, ¬den c v) :=
  let ⟨b, run, sem⟩ := ef.empty1U hc; ⟨b, run m hm, sem⟩

theorem EF.empty1 (ef : EF nd E V den tl K) {m : Nat} (hm : K ≤ m) {c : Term} (hc : E c) :
    ∃ b : Bool, Elixir.Module.Types.Descr.«empty?/1» (D m) c = .ok (boolAtom b) ∧ (b = Bool.true ↔ ∀ v, ¬den c v) :=
  ef.optBase.empty1 hm hc

theorem fieldSem_compl {t c : Term} {o : Bool} (sem : ∀ v, den c v ↔ ¬den t v) (x : Option V) :
    FieldSem den (.tuple #[c, boolAtom (!o)]) x ↔ ¬FieldSem den (.tuple #[t, boolAtom o]) x := by
  rw [fieldSem_mk, fieldSem_mk]
  cases x with
  | none => cases o <;> simp
  | some y => simp [sem y]

/-- The optimized differences of elements at the seen set `S` (the part of `OptAt` differences need). -/
structure OptDAt (A B E : Term → Prop) (V : Type) (den : Term → V → Prop) (K : Nat) (S : List (Term × Term)) : Prop where
  opt_diffU : ∀ {a b}, A a → B b → ∃ c, E c ∧
    (∀ m, K ≤ m → Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c) ∧
    ∀ v, den c v ↔ den a v ∧ ¬den b v

theorem OptDAt.opt_diff {A B E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat} {S : List (Term × Term)}
    (od : OptDAt A B E V den K S) {a b m} (ha : A a) (hb : B b) (hm : K ≤ m) : ∃ c, E c ∧
    Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c ∧ ∀ v, den c v ↔ den a v ∧ ¬den b v :=
  let ⟨c, hc, run, sem⟩ := od.opt_diffU ha hb; ⟨c, hc, run m hm, sem⟩

theorem OptAt.toD {A B E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat} {S : List (Term × Term)}
    (oa : OptAt A B E V den K S) : OptDAt A B E V den K S := ⟨oa.opt_diffU⟩

theorem OptDAt.restrict {A B E A' B' E' : Term → Prop} {V : Type} {den : Term → V → Prop} {K K' : Nat}
    {S : List (Term × Term)} (oa : OptDAt A B E V den K S) (ha : ∀ {a}, A' a → A a) (hb : ∀ {b}, B' b → B b)
    (he : ∀ {c}, E c → E' c) (le : K ≤ K') : OptDAt A' B' E' V den K' S where
  opt_diffU := fun pa pb => let ⟨c, hc, run, sem⟩ := oa.opt_diffU (ha pa) (hb pb)
    ⟨c, he hc, fun m hm => run m (by omega), sem⟩

/-- The optimized operations from their three parts. -/
theorem OptAt.mk3 {A B E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat} {S : List (Term × Term)}
    (ou : OptUAt A B E V den K S) (oi : OptIAt A B E V den K S) (od : OptDAt A B E V den K S) :
    OptAt A B E V den K S := ⟨ou.opt_unionU, oi.opt_interU, od.opt_diffU⟩

/-! Bounds on the literals of BDDs. -/

/-- The literals of a BDD are among at most `n` terms. -/
def LitsLe (n : Nat) (b : Term) : Prop := ∃ U : List Term, U.length ≤ n ∧ Bdd (· ∈ U) b

theorem LitsLe.mono {n n' : Nat} {b : Term} (le : n ≤ n') (h : LitsLe n b) : LitsLe n' b :=
  let ⟨U, l, w⟩ := h
  ⟨U, by omega, w⟩

theorem litsLe_top : LitsLe 0 (.atom "bdd_top") := ⟨[], Nat.le_refl _, Bdd.top⟩
theorem litsLe_bot : LitsLe 0 (.atom "bdd_bot") := ⟨[], Nat.le_refl _, Bdd.bot⟩

theorem litsLe_leaf (k : Int) (x y : Term) : LitsLe 1 (.tuple #[.integer k, x, y]) :=
  ⟨[_], Nat.le_refl _, Bdd.leaf_iff.mpr (List.mem_singleton_self _)⟩

theorem litsLe_leafOrBot {ok : Term → Prop} {t : Term} (h : LeafOrBot ok t) : LitsLe 1 t := by
  rcases h with rfl | ⟨k, x, y, rfl, -⟩
  · exact litsLe_bot.mono (Nat.zero_le _)
  · exact litsLe_leaf k x y

theorem litsLe_leaf_pos {n : Nat} {k : Int} {x y : Term} (h : LitsLe n (.tuple #[.integer k, x, y])) : 1 ≤ n := by
  obtain ⟨U, l, w⟩ := h
  have := Bdd.leaf_iff.mp w
  cases U with
  | nil => simp at this
  | cons _ _ => simp at l; omega

/-- The children of a node have fewer literals: none of them is the node's literal. -/
theorem litsLe_node {n : Nat} {h : Int} {a c u d : Term} (hb : LitsLe n (.tuple #[.integer h, a, c, u, d])) :
    1 ≤ n ∧ LitsLe (n - 1) c ∧ LitsLe (n - 1) u ∧ LitsLe (n - 1) d := by
  obtain ⟨U, l, w⟩ := hb
  obtain ⟨-, aU, wc, wu, wd⟩ := Bdd.node_iff.mp w
  have lt : (U.filter fun t => decide (compare (fuel a t) a t = .lt)).length < U.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨a, aU, by simp⟩
  have sub : ∀ t, Above (· ∈ U) a t → t ∈ U.filter fun t => decide (compare (fuel a t) a t = .lt) :=
    fun t ht => List.mem_filter.mpr ⟨ht.1, by simp [ht.2]⟩
  exact ⟨by omega, ⟨_, by omega, wc.mono sub⟩, ⟨_, by omega, wu.mono sub⟩, ⟨_, by omega, wd.mono sub⟩⟩

/-- A node with the literal and the branches of a node. -/
theorem litsLe_node_bot {n : Nat} {h h' : Int} {a c u d : Term} (hb : LitsLe n (.tuple #[.integer h, a, c, u, d])) :
    LitsLe n (.tuple #[.integer h', a, c, .atom "bdd_bot", d]) := by
  obtain ⟨U, l, w⟩ := hb
  obtain ⟨la, aU, wc, -, wd⟩ := Bdd.node_iff.mp w
  exact ⟨U, l, Bdd.node_iff.mpr ⟨la, aU, wc, Bdd.bot, wd⟩⟩

/-- The results of operations whose results are BDDs of the literals of their operand. -/
theorem litsLe_keep {a r : Term} {n : Nat} (keep : ∀ ok, Bdd ok a → Bdd ok r) (ha : LitsLe n a) : LitsLe n r :=
  let ⟨U, l, w⟩ := ha
  ⟨U, l, keep _ w⟩

/-- The results of operations whose results are BDDs of the literals of their operands. -/
theorem litsLe_op {a b r : Term} {na nb : Nat} (keep : ∀ ok, Bdd ok a → Bdd ok b → Bdd ok r) (ha : LitsLe na a)
    (hb : LitsLe nb b) : LitsLe (na + nb) r := by
  obtain ⟨Ua, la, wa⟩ := ha
  obtain ⟨Ub, lb, wb⟩ := hb
  exact ⟨Ua ++ Ub, by simp; omega,
    keep _ (wa.mono fun _ h => List.mem_append_left _ h) (wb.mono fun _ h => List.mem_append_right _ h)⟩

section
variable {Fr : Term → Prop}

/-- Optimized negations of map types, with the fields of the negated literals in the class of the optimized
differences of the top type and the literals' fields. -/
theorem map_neg_valKU (ef : OptBase E V den K) (inR : ∀ {a}, Ein a → Fr a) (rE : ∀ {a}, Fr a → E a) (k₀ : Int)
    {x : Term} (fx : MField Ein x) (S : List (Term × Term))
    (oe : OptSeen (fun S' => OptDAt (· = .atom "term") Ein Fr V den K S') S "map_difference" (MField Ein)
      (MField Ein)) :
    ∃ w, (∀ m, K + 1 ≤ m →
        Elixir.Module.Types.Descr.«opt_map_difference/3» (D m) (.tuple #[.integer k₀, .atom "open", .nil]) x (.map S) = .ok w) ∧
      (kept (.atom "map", w) = Bool.true → MField Fr w ∧ ∀ v, denMF E den w v = !denMF E den x v) ∧
      (kept (.atom "map", w) = Bool.false → ∀ v, denMF E den x v = Bool.true) ∧
      ∀ n, LitsLe n x → LitsLe (n + 1) w := by
  have inc : ∀ {a}, Ein a → E a := fun h => rE (inR h)
  rcases fx with ⟨k, rfl⟩ | wx
  · exact ⟨.atom "bdd_bot", fun m _ => by unfold Elixir.Module.Types.Descr.«opt_map_difference/3»; rfl,
      fun k => by simp [kept] at k, fun _ v => denMF_top (E := E) (den := den) _ v,
      fun _ _ => litsLe_bot.mono (Nat.zero_le _)⟩
  have wE : Bdd (MLit E) x := wx.mono fun _ => MLit.mono fun _ => inc
  have wR : Bdd (MLit Fr) x := wx.mono fun _ => MLit.mono fun _ => inR
  -- plain negations
  have plain : ∀ (arr : Array Term), x = .tuple arr →
      (∀ k key f, x ≠ .tuple #[k, .atom "open", .cons (.tuple #[key, f]) .nil]) →
      ∃ w, (∀ m, K + 1 ≤ m →
          Elixir.Module.Types.Descr.«opt_map_difference/3» (D m) (.tuple #[.integer k₀, .atom "open", .nil]) x (.map S) = .ok w) ∧
        (kept (.atom "map", w) = Bool.true → MField Fr w ∧ ∀ v, denMF E den w v = !denMF E den x v) ∧
        (kept (.atom "map", w) = Bool.false → ∀ v, denMF E den x v = Bool.true) ∧
        ∀ n, LitsLe n x → LitsLe (n + 1) w := by
    intro arr hx none
    obtain ⟨w, run, keep, sem, nl⟩ := neg_okN wE
    have ww := keep _ wE
    refine ⟨w, fun m _ => by rw [opt_neg_plainK k₀ (D m) _ arr hx (not_top_of_ok wE mlit_not) none, run],
      fun _ => ⟨Or.inr (keep _ wR), fun v => by rw [denMF_bdd ww, denMF_bdd wE, sem _ (valM_resp v)]⟩, fun kw v => ?_,
      fun n h => (litsLe_keep keep h).mono (Nat.le_succ n)⟩
    rw [denMF_bdd wE]
    exact neg_drop (sem _ (valM_resp v)) (drop_bdd ww kw _)
  rcases wx.shape with rfl | rfl | ⟨k, a, b, rfl⟩ | ⟨h, lit, c, u, d, rfl⟩
  · refine ⟨.atom "bdd_bot", fun m _ => ?_, fun k => by simp [kept] at k, fun _ v => by simp [denMF_bdd wE],
      fun _ _ => litsLe_bot.mono (Nat.zero_le _)⟩
    rcases opt_bdd_seen_map S (.atom "map_difference") (.tuple #[.integer k₀, .atom "open", .nil]) (.atom "bdd_top") with seen | ⟨S', ok⟩
    · unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
      simp [seen, Elixir.Module.Types.Descr.«map_difference/2», Elixir.Module.Types.Descr.«bdd_difference/2»,
        Erlang.erlang.«=:=/2»]
    · unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
      simp [ok]
      unfold Elixir.Module.Types.Descr.«bdd_difference/3»
      simp [Elixir.Module.Types.Descr.«bdd_difference/2», Erlang.erlang.«=:=/2»]
  · refine ⟨(.tuple #[.integer k₀, .atom "open", .nil]), fun m _ => ?_, fun _ => ⟨Or.inl ⟨_, rfl⟩, fun v => by simp [denMF_top, denMF_bdd wE]⟩,
      fun k => by simp [kept] at k, fun _ _ => (litsLe_leaf _ _ _).mono (by omega)⟩
    rcases opt_bdd_seen_map S (.atom "map_difference") (.tuple #[.integer k₀, .atom "open", .nil]) (.atom "bdd_bot") with seen | ⟨S', ok⟩
    · unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
      simp [seen, Elixir.Module.Types.Descr.«map_difference/2», Elixir.Module.Types.Descr.«bdd_difference/2»,
        Erlang.erlang.«=:=/2»]
    · unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
      simp [ok]
      unfold Elixir.Module.Types.Descr.«bdd_difference/3»
      simp [Elixir.Module.Types.Descr.«bdd_difference/2», Erlang.erlang.«=:=/2»]
  · obtain ⟨l, rfl, g, sl, nt, -, -⟩ := mlit_leaf (Bdd.leaf_iff.mp wx)
    by_cases one : ∃ key f, a = .atom "open" ∧ l = [(key, f)]
    · obtain ⟨key, f, rfl, rfl⟩ := one
      obtain ⟨a, ka⟩ := (sl.1 (key, f) (by simp)).1
      simp only at ka
      subst ka
      obtain ⟨t, o, eft, ht⟩ := (sl.1 (.atom a, f) (by simp)).2
      simp only at eft
      subst eft
      have fx := denMF_one ef (H := k) (a := a) (f := .tuple #[t, boolAtom o]) ⟨t, o, rfl, inc ht⟩
      rcases opt_bdd_seen_map S (.atom "map_difference") (.tuple #[.integer k₀, .atom "open", .nil])
        (.tuple #[.integer k, .atom "open", fieldsTerm [(.atom a, .tuple #[t, boolAtom o])]]) with seen | ⟨S', ok⟩
      · obtain ⟨w, run, keep, sem, nl⟩ := neg_okN wE
        have ww := keep _ wE
        refine ⟨w, fun m _ => ?_, fun _ => ⟨Or.inr (keep _ wR), fun v => by
          rw [denMF_bdd ww, denMF_bdd wE, sem _ (valM_resp v)]⟩, fun kw v => ?_,
          fun n h => (litsLe_keep keep h).mono (Nat.le_succ n)⟩
        · unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
          simp only [fieldsTerm, List.map, Term.list] at seen ⊢
          simp only [leaf_guard, cons_ne_top3, ite_false]
          simp [seen]
          exact (map_difference_neg (not_top_of_ok wE mlit_not) _ rfl).trans run
        · rw [denMF_bdd wE]
          exact neg_drop (sem _ (valM_resp v)) (drop_bdd ww kw _)
      · obtain ⟨c, hc, runc, semc'⟩ := (oe _ _ S' (Or.inl ⟨_, rfl⟩) (Or.inr wx) ok).opt_diffU rfl ht
        have semc : ∀ v, den c v ↔ ¬den t v := fun v => by simp [semc' v, ef.den_term]
        have fd : ∀ m, K ≤ m → Elixir.Module.Types.Descr.«field_opt_difference/3» (D m) (.tuple #[.atom "term", .atom "true"])
            (.tuple #[t, boolAtom o]) (.map S') = .ok (.tuple #[c, boolAtom (!o)]) := by
          intro m hm
          simp only [Elixir.Module.Types.Descr.«field_opt_difference/3», runc m hm]
          cases o <;> simp [boolAtom, Lynx.Except.andAlso, Erlang.erlang.«not/1»]
        have compl := fieldSem_compl (o := o) semc
        have leafCase : ∃ H : Int, 0 ≤ H ∧
            Elixir.Module.Types.Descr.«bdd_leaf_new/2» (.atom "open") (Term.list [.tuple #[.atom a, .tuple #[c, boolAtom (!o)]]]) =
              .ok (.tuple #[.integer H, .atom "open", fieldsTerm [(.atom a, .tuple #[c, boolAtom (!o)])]]) :=
          leaf_one_open _ _
        obtain ⟨H, hH, leaf⟩ := leafCase
        have leafSem : ∀ v, denMF E den (.tuple #[.integer H, .atom "open", fieldsTerm [(.atom a, .tuple #[c, boolAtom (!o)])]]) v =
            !denMF E den (.tuple #[.integer k, .atom "open", fieldsTerm [(.atom a, .tuple #[t, boolAtom o])]]) v := by
          intro v
          apply Bool.eq_iff_iff.mpr
          rw [denMF_one ef (f := .tuple #[c, boolAtom (!o)]) ⟨c, !o, rfl, rE hc⟩, Bool.not_eq_true', ← Bool.not_eq_true, fx,
            compl]
        have leafNeg : MField Fr (.tuple #[.integer H, .atom "open", fieldsTerm [(.atom a, .tuple #[c, boolAtom (!o)])]]) := by
          refine leaf_field (Or.inl rfl) (fieldsV_one ⟨c, !o, rfl, hc⟩) fun k tag l e => ?_
          obtain ⟨e₁, e₂, -⟩ := tuple3_eq e
          simp only [Term.integer.injEq, Term.atom.injEq] at e₁ e₂
          subst e₁ e₂
          exact ⟨fun h => by simp at h, fun _ _ => hH⟩
        simp only [fieldsTerm, List.map, Term.list] at ok leaf
        cases o
        · simp only [boolAtom, Bool.not_false, ite_true, Bool.false_eq_true, ite_false] at ok leaf fd
          refine ⟨_, fun m hm => ?_, fun _ => ⟨leafNeg, leafSem⟩, fun kw => by simp [kept] at kw,
            fun _ _ => (litsLe_leaf _ _ _).mono (by omega)⟩
          have fd := fd m (by omega)
          unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
          simp only [fieldsTerm, List.map, Term.list] at ok leaf ⊢
          simp only [leaf_guard, cons_ne_top3, ite_false]
          simp [ok, fd, Elixir.Module.Types.Descr.«field_empty?/1», Elixir.Module.Types.Descr.«map_key_tag_to_field/1», boolAtom, isMember, leaf]
        · obtain ⟨b, runb, semb⟩ := ef.empty1U (rE hc)
          simp only [boolAtom, Bool.not_true, ite_true, Bool.false_eq_true, ite_false] at ok leaf fd
          cases b
          · refine ⟨_, fun m hm => ?_, fun _ => ⟨leafNeg, leafSem⟩, fun kw => by simp [kept] at kw,
            fun _ _ => (litsLe_leaf _ _ _).mono (by omega)⟩
            have fd := fd m (by omega)
            have runb := runb m (by omega)
            unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
            simp only [fieldsTerm, List.map, Term.list] at ok leaf ⊢
            simp only [leaf_guard, cons_ne_top3, ite_false]
            simp [ok, fd, Elixir.Module.Types.Descr.«field_empty?/1», Elixir.Module.Types.Descr.«map_key_tag_to_field/1», boolAtom, isMember, leaf,
              runb]
          · refine ⟨.atom "bdd_bot", fun m hm => ?_, fun kw => by simp [kept] at kw, fun _ v => ?_,
              fun _ _ => litsLe_bot.mono (Nat.zero_le _)⟩
            · have fd := fd m (by omega)
              have runb := runb m (by omega)
              unfold Elixir.Module.Types.Descr.«opt_map_difference/3»
              simp only [fieldsTerm, List.map, Term.list] at ok ⊢
              simp only [leaf_guard, cons_ne_top3, ite_false]
              simp [ok, fd, Elixir.Module.Types.Descr.«field_empty?/1», Elixir.Module.Types.Descr.«map_key_tag_to_field/1», boolAtom, isMember, runb]
            · rw [fx, fieldSem_mk]
              cases e : v (.atom a) with
              | none => exact Or.inl ⟨rfl, rfl⟩
              | some y =>
                refine Or.inr ⟨y, rfl, ?_⟩
                exact Classical.byContradiction fun h => (semb.mp rfl) y ((semc y).mpr h)
    · exact plain _ rfl fun k' key f e => one ⟨key, f, by
        simp only [Term.tuple.injEq] at e
        have e₁ := congrArg (fun a : Array Term => a[1]?) e
        have e₂ := congrArg (fun a : Array Term => a[2]?) e
        simp at e₁ e₂
        refine ⟨e₁, ?_⟩
        cases l with
        | nil => simp [fieldsTerm, Term.list] at e₂
        | cons x xs =>
          cases xs with
          | nil =>
            simp [fieldsTerm, Term.list] at e₂ ⊢
            obtain ⟨k₁, k₂⟩ := e₂
            exact Prod.ext k₁ k₂
          | cons y ys => simp [fieldsTerm, Term.list] at e₂⟩
  · exact plain _ rfl fun _ _ _ e => by simp at e

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

variable {nd : Term} {E Ein : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-! Optimized differences of map literals: the strategy. -/

theorem field_disj_boolU (ef : OptBase E V den K) {f₁ f₂ : Term} (h₁ : FieldValue E f₁) (h₂ : FieldValue E f₂) :
    ∃ s : Bool, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«field_disjoint?/2» (D m) f₁ f₂ = .ok (boolAtom s)) ∧
      (s = Bool.true → ∀ o, FieldSem den f₁ o → FieldSem den f₂ o → False) := by
  obtain ⟨t₁, o₁, rfl, ht₁⟩ := h₁
  obtain ⟨t₂, o₂, rfl, ht₂⟩ := h₂
  obtain ⟨b, hb, sound⟩ := ef.disj ht₁ ht₂
  refine ⟨(!o₁ || !o₂) && b, fun m hm => ?_, fun e o f₁ f₂ => ?_⟩
  · have run := hb m hm
    rw [Elixir.Module.Types.Descr.«field_disjoint?/2».eq_def]
    cases o₁ <;> cases o₂ <;> cases b <;>
      simp [boolAtom, run, Erlang.erlang.«not/1»]
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at e
    obtain ⟨eo, eb⟩ := e
    subst eb
    rw [fieldSem_mk] at f₁ f₂
    rcases f₁ with ⟨rfl, rfl⟩ | ⟨x, rfl, hx⟩
    · rcases f₂ with ⟨-, rfl⟩ | ⟨x, h, -⟩
      · simp at eo
      · cases h
    · rcases f₂ with ⟨h, -⟩ | ⟨y, h, hy⟩
      · cases h
      · cases h
        exact sound rfl x hx hy

theorem field_disj_bool (ef : OptBase E V den K) {m : Nat} (hm : K ≤ m) {f₁ f₂ : Term} (h₁ : FieldValue E f₁) (h₂ : FieldValue E f₂) :
    ∃ s : Bool, Elixir.Module.Types.Descr.«field_disjoint?/2» (D m) f₁ f₂ = .ok (boolAtom s) ∧
      (s = Bool.true → ∀ o, FieldSem den f₁ o → FieldSem den f₂ o → False) :=
  let ⟨s, run, sound⟩ := field_disj_boolU ef h₁ h₂; ⟨s, run m hm, sound⟩

/-- What the status of the difference walk says about the walked fields. -/
def DInv (E : Term → Prop) (den : Term → V → Prop) (t₁ t₂ : String) (st : Term) (P₁ P₂ : List (Term × Term)) : Prop :=
  (st = .atom "all_equal" ∧ (t₁ = t₂ ∨ t₂ = "open") ∧ ∀ s, EqvK den P₁ P₂ s) ∨
  (∃ (a : String) (p₁ p₂ : Term), st = .tuple #[.atom "one_key_difference", .atom a, p₁, p₂] ∧ t₁ = t₂ ∧
    FieldValue E p₁ ∧ FieldValue E p₂ ∧ mapLookup P₁ (.atom a) = some p₁ ∧
    mapLookup P₂ (.atom a) = some p₂ ∧ ∀ s, s ≠ a → EqvK den P₁ P₂ s) ∨
  (st = .atom "left_subtype_of_right" ∧ (t₁ = t₂ ∨ t₂ = "open") ∧ ∀ s o, FSem den (.atom t₁) P₁ s o → FSem den (.atom t₂) P₂ s o) ∨
  st = .atom "none"

/-- What the result of the difference walk says about the fields of two map literals. -/
def DRes (E : Term → Prop) (den : Term → V → Prop) (t₁ t₂ : String) (st : Term) (l₁ l₂ : List (Term × Term)) : Prop :=
  (st = .atom "disjoint" ∧ ∃ s, ∀ o, FSem den (.atom t₁) l₁ s o → FSem den (.atom t₂) l₂ s o → False) ∨
  (∃ (a : String) (p₁ p₂ : Term), st = .tuple #[.atom "one_key_difference", .atom a, p₁, p₂] ∧ t₁ = t₂ ∧
    FieldValue E p₁ ∧ FieldValue E p₂ ∧ mapLookup l₁ (.atom a) = some p₁ ∧
    mapLookup l₂ (.atom a) = some p₂ ∧ ∀ s, s ≠ a → EqvK den l₁ l₂ s) ∨
  (st = .atom "left_subtype_of_right" ∧ ∀ s o, FSem den (.atom t₁) l₁ s o → FSem den (.atom t₂) l₂ s o) ∨
  st = .atom "none"

theorem tags_mono {t₁ t₂ : String} (h : t₁ = t₂ ∨ t₂ = "open") :
    t₁ = "open" → t₂ = "open" := by
  intro e; rcases h with rfl | h
  · exact e
  · exact h

/-- The status after a key of the second literal only, which is optional, while the first is closed. -/
theorem missing_optionalU (ef : OptBase E V den K) {t₂ : String} {st : Term} {P₁ P₂ : List (Term × Term)} {b : String}
    {v₂ : Term} (inv : DInv E den "closed" t₂ st P₁ P₂) (opt : FieldSem den v₂ Option.none)
    (b₁ : ∀ e ∈ P₁, Term.compare (Term.fuel e.1 (.atom b)) e.1 (.atom b) = .lt) (b₂ : ∀ e ∈ P₂, Term.compare (Term.fuel e.1 (.atom b)) e.1 (.atom b) = .lt) :
    ∃ st', (∀ m, K ≤ m → Elixir.Module.Types.Descr.«opt_map_difference_missing_optional/1» (D m) st = .ok st') ∧
      DInv E den "closed" t₂ st' P₁ (P₂ ++ [(Term.atom b, v₂)]) := by
  have extend : (∀ s o, FSem den (.atom "closed") P₁ s o → FSem den (.atom t₂) P₂ s o) →
      ∀ s o, FSem den (Term.atom "closed") P₁ s o → FSem den (Term.atom t₂) (P₂ ++ [(Term.atom b, v₂)]) s o := by
    intro h s o hs
    rw [fsem_snoc b₂]
    by_cases e : b = s
    · subst e
      rw [ite_eq_left rfl]
      have := (fsem_none (lookup_below b₁) o).mp hs
      rcases this with h | rfl
      · exact absurd h (by decide)
      · exact opt
    · rw [ite_eq_right e]; exact h s o hs
  rcases inv with ⟨rfl, tags, h⟩ | ⟨a, p₁, p₂, rfl, et, hp₁, hp₂, l₁, l₂, eqv⟩ | ⟨rfl, tags, h⟩ | rfl
  · exact ⟨_, fun m _ => by rw [Elixir.Module.Types.Descr.«opt_map_difference_missing_optional/1».eq_def]; rfl,
      Or.inr (Or.inr (Or.inl ⟨rfl, tags, extend (eqv_sub h (fun e => absurd e (by decide)))⟩))⟩
  · obtain ⟨bs, runb, sound⟩ := field_sub_boolU ef hp₁ hp₂
    cases bs
    · refine ⟨_, fun m hm => ?_, Or.inr (Or.inr (Or.inr rfl))⟩
      rw [Elixir.Module.Types.Descr.«opt_map_difference_missing_optional/1».eq_def]
      simp [runb m hm, boolAtom, isMember]
    · refine ⟨_, fun m hm => ?_, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl et, extend (one_key_sub l₁ l₂ eqv (sound rfl)
        (fun e => absurd e (by decide)))⟩))⟩
      rw [Elixir.Module.Types.Descr.«opt_map_difference_missing_optional/1».eq_def]
      simp [runb m hm, boolAtom, isMember]
  · exact ⟨_, fun m _ => by rw [Elixir.Module.Types.Descr.«opt_map_difference_missing_optional/1».eq_def]; rfl,
      Or.inr (Or.inr (Or.inl ⟨rfl, tags, extend h⟩))⟩
  · exact ⟨_, fun m _ => by rw [Elixir.Module.Types.Descr.«opt_map_difference_missing_optional/1».eq_def]; rfl,
      Or.inr (Or.inr (Or.inr rfl))⟩

/-- The status after a key of the second literal only, which is optional, while the first is closed. -/
theorem missing_optional (ef : OptBase E V den K) {m : Nat} (hm : K ≤ m) {t₂ : String} {st : Term} {P₁ P₂ : List (Term × Term)} {b : String}
    {v₂ : Term} (inv : DInv E den "closed" t₂ st P₁ P₂) (opt : FieldSem den v₂ Option.none)
    (b₁ : ∀ e ∈ P₁, Term.compare (Term.fuel e.1 (.atom b)) e.1 (.atom b) = .lt) (b₂ : ∀ e ∈ P₂, Term.compare (Term.fuel e.1 (.atom b)) e.1 (.atom b) = .lt) :
    ∃ st', Elixir.Module.Types.Descr.«opt_map_difference_missing_optional/1» (D m) st = .ok st' ∧
      DInv E den "closed" t₂ st' P₁ (P₂ ++ [(Term.atom b, v₂)]) :=
  let ⟨st', run, h⟩ := missing_optionalU ef inv opt b₁ b₂; ⟨st', run m hm, h⟩

/-- Required fields: those that do not allow absence. -/
def req (v : Term) : Bool :=
  match v with
  | .tuple ⟨[_, .atom "false"]⟩ => Bool.true
  | _ => Bool.false

theorem req_true {v : Term} (h : FieldValue E v) (r : req v = Bool.true) : ¬FieldSem den v Option.none := by
  obtain ⟨t, o, rfl, -⟩ := h
  rw [fieldSem_mk]
  cases o <;> simp_all [req, boolAtom]

theorem req_false {v : Term} (h : FieldValue E v) (r : req v = Bool.false) : FieldSem den v Option.none := by
  obtain ⟨t, o, rfl, -⟩ := h
  rw [fieldSem_mk]
  cases o <;> simp_all [req, boolAtom]

theorem any_req (m : Nat) (name : String) (hname : name = "-opt_map_difference_strategy/5-fun-0-" ∨
      name = "-opt_map_difference_strategy/5-fun-1-") (l : List (Term × Term)) (hl : ∀ e ∈ l, FieldValue E e.2) :
    Erlang.lists.«any/2» (D m) (.function false "Elixir.Module.Types.Descr" name 1 #[]) (fieldsTerm l) =
      .ok (boolAtom (l.any fun e => req e.2)) := by
  have := any_list (D m) "Elixir.Module.Types.Descr" name #[]
    (fun x => match x with | .tuple ⟨[_, v]⟩ => req v | _ => Bool.false) (l.map fun e => .tuple #[e.1, e.2]) (by
      intro x mx
      obtain ⟨e, me, rfl⟩ := List.mem_map.mp mx
      obtain ⟨t, o, ev, -⟩ := hl e me
      rcases hname with rfl | rfl
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_map_difference_strategy/5-fun-0-/1».pure, ev]
        cases o <;> simp [Elixir.Module.Types.Descr.«-opt_map_difference_strategy/5-fun-0-/1», Erlang.erlang.«not/1»,
          boolAtom, req]
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_map_difference_strategy/5-fun-1-/1».pure, ev]
        cases o <;> simp [Elixir.Module.Types.Descr.«-opt_map_difference_strategy/5-fun-1-/1», Erlang.erlang.«not/1»,
          boolAtom, req])
  simpa [fieldsTerm, List.any_map, Function.comp_def] using this

/-- A required field of the first literal at a key the closed second one lacks. -/
theorem disj_left {t₁ s : String} {l₁ l₂ : List (Term × Term)} {v : Term} (hl : mapLookup l₁ (.atom s) = some v)
    (hv : FieldValue E v) (r : req v = Bool.true) (hn : mapLookup l₂ (.atom s) = Option.none) :
    ∀ o, FSem den (.atom t₁) l₁ s o → FSem den (.atom "closed") l₂ s o → False := by
  intro o h₁ h₂
  rcases (fsem_none hn o).mp h₂ with h | rfl
  · exact absurd h (by decide)
  · exact req_true hv r (by simpa [FSem, TagSem, hl] using h₁)

/-- A required field of the second literal at a key the closed first one lacks. -/
theorem disj_right {t₂ s : String} {l₁ l₂ : List (Term × Term)} {v : Term} (hl : mapLookup l₂ (.atom s) = some v)
    (hv : FieldValue E v) (r : req v = Bool.true) (hn : mapLookup l₁ (.atom s) = Option.none) :
    ∀ o, FSem den (.atom "closed") l₁ s o → FSem den (.atom t₂) l₂ s o → False := by
  intro o h₁ h₂
  rcases (fsem_none hn o).mp h₁ with h | rfl
  · exact absurd h (by decide)
  · exact req_true hv r (by simpa [FSem, TagSem, hl] using h₂)

theorem dres_endU (t₁ t₂ : String) (_g₁ : t₁ = "open" ∨ t₁ = "closed")
    {st : Term} {P₁ P₂ : List (Term × Term)} (inv : DInv E den t₁ t₂ st P₁ P₂) :
    ∃ res, (∀ d, Elixir.Module.Types.Descr.«opt_map_difference_strategy/5» d (fieldsTerm []) (fieldsTerm []) (.atom t₁)
      (.atom t₂) st = .ok res) ∧ DRes E den t₁ t₂ res P₁ P₂ := by
  rcases inv with ⟨rfl, tags, h⟩ | ⟨a, p₁, p₂, rfl, h⟩ | ⟨rfl, tags, h⟩ | rfl
  · refine ⟨_, fun d => ?_, Or.inr (Or.inr (Or.inl ⟨rfl, eqv_sub h (tags_mono tags)⟩))⟩
    rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
    simp [fieldsTerm, Term.list, Erlang.erlang.«==/2»]
  · refine ⟨_, fun d => ?_, Or.inr (Or.inl ⟨a, p₁, p₂, rfl, h⟩)⟩
    rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
    simp [fieldsTerm, Term.list, Erlang.erlang.«==/2»]
  · refine ⟨_, fun d => ?_, Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))⟩
    rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
    simp [fieldsTerm, Term.list, Erlang.erlang.«==/2»]
  · refine ⟨_, fun d => ?_, Or.inr (Or.inr (Or.inr rfl))⟩
    rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
    simp [fieldsTerm, Term.list, Erlang.erlang.«==/2»]

theorem dres_end (d : Dispatcher) (t₁ t₂ : String) (_g₁ : t₁ = "open" ∨ t₁ = "closed")
    {st : Term} {P₁ P₂ : List (Term × Term)} (inv : DInv E den t₁ t₂ st P₁ P₂) :
    ∃ res, Elixir.Module.Types.Descr.«opt_map_difference_strategy/5» d (fieldsTerm []) (fieldsTerm []) (.atom t₁)
      (.atom t₂) st = .ok res ∧ DRes E den t₁ t₂ res P₁ P₂ :=
  let ⟨res, run, h⟩ := dres_endU t₁ t₂ _g₁ inv; ⟨res, run d, h⟩

/-- The walk ends on the second fields first. -/
theorem dres_tail₁U (ef : OptBase E V den K) (t₁ t₂ : String) (g₁ : t₁ = "open" ∨ t₁ = "closed")
    (g₂ : t₂ = "open" ∨ t₂ = "closed") {st : Term} {P₁ P₂ : List (Term × Term)} (x : Term × Term)
    (xs : List (Term × Term)) (inv : DInv E den t₁ t₂ st P₁ P₂) (s₁ : FieldsV E (P₁ ++ x :: xs))
    (fresh : ∀ e ∈ x :: xs, ∀ s : String, e.1 = .atom s → mapLookup P₂ (.atom s) = Option.none) :
    ∃ res, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«opt_map_difference_strategy/5» (D m) (fieldsTerm (x :: xs)) (fieldsTerm [])
      (Term.atom t₁) (Term.atom t₂) st = .ok res) ∧ DRes E den t₁ t₂ res (P₁ ++ x :: xs) (P₂ ++ []) := by
  obtain ⟨k, v⟩ := x
  have none : DRes E den t₁ t₂ (Term.atom "none") (P₁ ++ (k, v) :: xs) (P₂ ++ []) := Or.inr (Or.inr (Or.inr rfl))
  rcases g₂ with rfl | rfl
  · rcases inv with ⟨rfl, tags, h⟩ | ⟨a, p₁, p₂, rfl, et, hp₁, hp₂, l₁, l₂, eqv⟩ | ⟨rfl, tags, h⟩ | rfl
    · refine ⟨_, fun m hm => ?_, Or.inr (Or.inr (Or.inl ⟨rfl, by
        simpa using left_extend (eqv_sub h (fun _ => rfl)) fresh⟩))⟩
      rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
      simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Lynx.Except.andAlso]
    · obtain ⟨b, run, sound⟩ := field_sub_boolU ef hp₁ hp₂
      cases b
      · refine ⟨_, fun m hm => ?_, none⟩
        rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
        simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Lynx.Except.andAlso, run m hm, boolAtom,
          isMember]
      · refine ⟨_, fun m hm => ?_, Or.inr (Or.inr (Or.inl ⟨rfl, by
          simpa using left_extend (one_key_sub l₁ l₂ eqv (sound rfl) (fun _ => rfl)) fresh⟩))⟩
        rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
        simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Lynx.Except.andAlso, run m hm, boolAtom,
          isMember]
    · refine ⟨_, fun m hm => ?_, Or.inr (Or.inr (Or.inl ⟨rfl, by simpa using left_extend h fresh⟩))⟩
      rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
      simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Lynx.Except.andAlso]
    · refine ⟨_, fun m hm => ?_, none⟩
      rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
      simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Lynx.Except.andAlso]
  · have fv : ∀ e ∈ (k, v) :: xs, FieldValue E e.2 := fun e me => (s₁.1 e (by simp [me])).2
    have any₁ := fun m : Nat => any_req (E := E) m "-opt_map_difference_strategy/5-fun-1-" (Or.inr rfl) _ fv
    simp only [fieldsTerm, Term.list, List.map] at any₁
    cases ar : ((k, v) :: xs).any (fun e => req e.2)
    · refine ⟨_, fun m hm => ?_, none⟩
      rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
      rcases g₁ with rfl | rfl <;>
        simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Lynx.Except.andAlso,
          Erlang.erlang.«/=/2», any₁, ar, boolAtom]
    · obtain ⟨e, me, re⟩ := List.any_eq_true.mp ar
      obtain ⟨s, es⟩ := (s₁.1 e (by simp [me])).1
      refine ⟨_, fun m hm => ?_, Or.inl ⟨rfl, s, fun o h₁ h₂ => disj_left (t₁ := t₁)
        (lookup_of_mem s₁ (by simp [me]) es) (fv e me) re (by simpa using fresh e me s es) o h₁ h₂⟩⟩
      rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
      rcases g₁ with rfl | rfl <;>
        simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Lynx.Except.andAlso,
          Erlang.erlang.«/=/2», any₁, ar, boolAtom]

/-- The walk ends on the second fields first. -/
theorem dres_tail₁ (ef : OptBase E V den K) {m : Nat} (hm : K ≤ m) (t₁ t₂ : String) (g₁ : t₁ = "open" ∨ t₁ = "closed")
    (g₂ : t₂ = "open" ∨ t₂ = "closed") {st : Term} {P₁ P₂ : List (Term × Term)} (x : Term × Term)
    (xs : List (Term × Term)) (inv : DInv E den t₁ t₂ st P₁ P₂) (s₁ : FieldsV E (P₁ ++ x :: xs))
    (fresh : ∀ e ∈ x :: xs, ∀ s : String, e.1 = .atom s → mapLookup P₂ (.atom s) = Option.none) :
    ∃ res, Elixir.Module.Types.Descr.«opt_map_difference_strategy/5» (D m) (fieldsTerm (x :: xs)) (fieldsTerm [])
      (Term.atom t₁) (Term.atom t₂) st = .ok res ∧ DRes E den t₁ t₂ res (P₁ ++ x :: xs) (P₂ ++ []) :=
  let ⟨res, run, h⟩ := dres_tail₁U ef t₁ t₂ g₁ g₂ x xs inv s₁ fresh; ⟨res, run m hm, h⟩

theorem lookup_some_mem {l : List (Term × Term)} {s : String} {f : Term} (h : mapLookup l (.atom s) = some f) :
    ∃ e ∈ l, e.1 = .atom s ∧ e.2 = f := by
  unfold mapLookup at h
  simp only [equalExact_eq_decide] at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨e, List.mem_of_find?_eq_some he, (atom_compareExact_eq s e.1).mp (by simpa using List.find?_some he), rfl⟩

/-- Optional fields of the second literal beyond the first, which is closed, keep the first a subtype. -/
theorem right_extend {t₂ : String} {P₁ P₂ r₂ : List (Term × Term)}
    (h : ∀ s o, FSem den (.atom "closed") P₁ s o → FSem den (.atom t₂) P₂ s o)
    (fresh₁ : ∀ e ∈ r₂, ∀ s : String, e.1 = .atom s → mapLookup P₁ (.atom s) = Option.none)
    (fresh₂ : ∀ e ∈ r₂, ∀ s : String, e.1 = .atom s → mapLookup P₂ (.atom s) = Option.none)
    (opt : ∀ e ∈ r₂, FieldSem den e.2 Option.none) :
    ∀ s o, FSem den (Term.atom "closed") P₁ s o → FSem den (Term.atom t₂) (P₂ ++ r₂) s o := by
  intro s o hs
  cases e : mapLookup r₂ (.atom s) with
  | none => exact (fsem_append_notin e o).mpr (h s o hs)
  | some f =>
    obtain ⟨x, mx, kx, fx⟩ := lookup_some_mem e
    have n₁ := fresh₁ x mx s kx
    have n₂ := fresh₂ x mx s kx
    rcases (fsem_none n₁ o).mp hs with c | rfl
    · exact absurd c (by decide)
    · unfold FSem TagSem
      rw [lookup_append, n₂, e]
      simpa [← fx] using opt x mx

/-- The walk ends on the first fields first. -/
theorem dres_tail₂U (ef : OptBase E V den K) (t₁ t₂ : String) (g₁ : t₁ = "open" ∨ t₁ = "closed")
    (g₂ : t₂ = "open" ∨ t₂ = "closed") {st : Term} {P₁ P₂ : List (Term × Term)} (y : Term × Term)
    (ys : List (Term × Term)) (inv : DInv E den t₁ t₂ st P₁ P₂) (s₂ : FieldsV E (P₂ ++ y :: ys))
    (fresh₁ : ∀ e ∈ y :: ys, ∀ s : String, e.1 = .atom s → mapLookup P₁ (.atom s) = Option.none)
    (fresh₂ : ∀ e ∈ y :: ys, ∀ s : String, e.1 = .atom s → mapLookup P₂ (.atom s) = Option.none) :
    ∃ res, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«opt_map_difference_strategy/5» (D m) (fieldsTerm []) (fieldsTerm (y :: ys))
      (Term.atom t₁) (Term.atom t₂) st = .ok res) ∧ DRes E den t₁ t₂ res (P₁ ++ []) (P₂ ++ y :: ys) := by
  obtain ⟨k, v⟩ := y
  have none : DRes E den t₁ t₂ (Term.atom "none") (P₁ ++ []) (P₂ ++ (k, v) :: ys) := Or.inr (Or.inr (Or.inr rfl))
  have fv : ∀ e ∈ (k, v) :: ys, FieldValue E e.2 := fun e me => (s₂.1 e (by simp [me])).2
  have any₀ := fun m : Nat => any_req (E := E) m "-opt_map_difference_strategy/5-fun-0-" (Or.inl rfl) _ fv
  simp only [fieldsTerm, Term.list, List.map] at any₀
  rcases g₁ with rfl | rfl
  · refine ⟨_, fun m hm => ?_, none⟩
    rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
    rcases g₂ with rfl | rfl <;>
      simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Lynx.Except.andAlso,
        Erlang.erlang.«/=/2»]
  cases ar : ((k, v) :: ys).any (fun e => req e.2)
  · have opt : ∀ e ∈ (k, v) :: ys, FieldSem den e.2 Option.none := fun e me =>
      req_false (fv e me) (by
        have := List.any_eq_false.mp ar e me
        simpa using this)
    have ext := fun h => right_extend (t₂ := t₂) h fresh₁ fresh₂ opt
    have run : ∀ st', (∀ m, K ≤ m → Elixir.Module.Types.Descr.«opt_map_difference_missing_optional/1» (D m) st = .ok st') →
        ∀ m, K ≤ m → Elixir.Module.Types.Descr.«opt_map_difference_strategy/5» (D m) (fieldsTerm []) (fieldsTerm ((k, v) :: ys))
          (.atom "closed") (.atom t₂) st = .ok st' := by
      intro st' h m hm
      have h := h m hm
      rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
      rcases g₂ with rfl | rfl <;>
        simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Lynx.Except.andAlso,
          Erlang.erlang.«/=/2», any₀, ar, boolAtom, h]
    rcases inv with ⟨rfl, tags, h⟩ | ⟨a, p₁, p₂, rfl, et, hp₁, hp₂, l₁, l₂, eqv⟩ | ⟨rfl, tags, h⟩ | rfl
    · exact ⟨_, run _ (fun m hm => by rw [Elixir.Module.Types.Descr.«opt_map_difference_missing_optional/1».eq_def]; rfl),
        Or.inr (Or.inr (Or.inl ⟨rfl, by simpa using ext (eqv_sub h (fun e => absurd e (by decide)))⟩))⟩
    · obtain ⟨b, runb, sound⟩ := field_sub_boolU ef hp₁ hp₂
      cases b
      · exact ⟨_, run _ (fun m hm => by
          rw [Elixir.Module.Types.Descr.«opt_map_difference_missing_optional/1».eq_def]
          simp [runb m hm, boolAtom, isMember]), none⟩
      · exact ⟨_, run _ (fun m hm => by
          rw [Elixir.Module.Types.Descr.«opt_map_difference_missing_optional/1».eq_def]
          simp [runb m hm, boolAtom, isMember]),
          Or.inr (Or.inr (Or.inl ⟨rfl, by
            simpa using ext (one_key_sub l₁ l₂ eqv (sound rfl) (fun e => absurd e (by decide)))⟩))⟩
    · exact ⟨_, run _ (fun m hm => by rw [Elixir.Module.Types.Descr.«opt_map_difference_missing_optional/1».eq_def]; rfl),
        Or.inr (Or.inr (Or.inl ⟨rfl, by simpa using ext h⟩))⟩
    · exact ⟨_, run _ (fun m hm => by rw [Elixir.Module.Types.Descr.«opt_map_difference_missing_optional/1».eq_def]; rfl), none⟩
  · obtain ⟨e, me, re⟩ := List.any_eq_true.mp ar
    obtain ⟨s, es⟩ := (s₂.1 e (by simp [me])).1
    refine ⟨_, fun m hm => ?_, Or.inl ⟨rfl, s, fun o h₁ h₂ => disj_right (t₂ := t₂)
      (lookup_of_mem s₂ (by simp [me]) es) (fv e me) re (by simpa using fresh₁ e me s es) o h₁ h₂⟩⟩
    rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
    rcases g₂ with rfl | rfl <;>
      simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Lynx.Except.andAlso,
        Erlang.erlang.«/=/2», any₀, ar, boolAtom]

/-- The walk ends on the first fields first. -/
theorem dres_tail₂ (ef : OptBase E V den K) {m : Nat} (hm : K ≤ m) (t₁ t₂ : String) (g₁ : t₁ = "open" ∨ t₁ = "closed")
    (g₂ : t₂ = "open" ∨ t₂ = "closed") {st : Term} {P₁ P₂ : List (Term × Term)} (y : Term × Term)
    (ys : List (Term × Term)) (inv : DInv E den t₁ t₂ st P₁ P₂) (s₂ : FieldsV E (P₂ ++ y :: ys))
    (fresh₁ : ∀ e ∈ y :: ys, ∀ s : String, e.1 = .atom s → mapLookup P₁ (.atom s) = Option.none)
    (fresh₂ : ∀ e ∈ y :: ys, ∀ s : String, e.1 = .atom s → mapLookup P₂ (.atom s) = Option.none) :
    ∃ res, Elixir.Module.Types.Descr.«opt_map_difference_strategy/5» (D m) (fieldsTerm []) (fieldsTerm (y :: ys))
      (Term.atom t₁) (Term.atom t₂) st = .ok res ∧ DRes E den t₁ t₂ res (P₁ ++ []) (P₂ ++ y :: ys) :=
  let ⟨res, run, h⟩ := dres_tail₂U ef t₁ t₂ g₁ g₂ y ys inv s₂ fresh₁ fresh₂; ⟨res, run m hm, h⟩

/-- `opt_map_difference_strategy/5` walks the fields of two map literals, keeping what its status says. -/
theorem dwalkU (ef : OptBase E V den K) (t₁ t₂ : String) (g₁ : t₁ = "open" ∨ t₁ = "closed")
    (g₂ : t₂ = "open" ∨ t₂ = "closed") :
    ∀ N (r₁ r₂ P₁ P₂ : List (Term × Term)) (st : Term), r₁.length + r₂.length ≤ N →
      FieldsV E (P₁ ++ r₁) → FieldsV E (P₂ ++ r₂) → (∀ x ∈ P₁ ++ P₂, ∀ y ∈ r₁ ++ r₂, Term.compare (Term.fuel x.1 y.1) x.1 y.1 = .lt) →
      DInv E den t₁ t₂ st P₁ P₂ →
      ∃ res, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«opt_map_difference_strategy/5» (D m) (fieldsTerm r₁) (fieldsTerm r₂) (.atom t₁)
        (Term.atom t₂) st = .ok res) ∧ DRes E den t₁ t₂ res (P₁ ++ r₁) (P₂ ++ r₂) := by
  intro N
  induction N with
  | zero =>
    intro r₁ r₂ P₁ P₂ st size _ _ _ inv
    have : r₁ = [] ∧ r₂ = [] := by constructor <;> (apply List.eq_nil_of_length_eq_zero; omega)
    obtain ⟨rfl, rfl⟩ := this
    obtain ⟨res, run, h⟩ := dres_endU (E := E) (den := den) t₁ t₂ g₁ inv
    exact ⟨res, fun m _ => run _, by simpa using h⟩
  | succ N ih =>
    intro r₁ r₂ P₁ P₂ st size s₁ s₂ below inv
    have fresh₁ : ∀ e ∈ r₁, ∀ s : String, e.1 = .atom s → mapLookup P₂ (.atom s) = Option.none :=
      fun e me s es => lookup_below fun x mx => by rw [← es]; exact below x (by simp [mx]) e (by simp [me])
    have fresh₂ : ∀ e ∈ r₂, ∀ s : String, e.1 = .atom s → mapLookup P₁ (.atom s) = Option.none :=
      fun e me s es => lookup_below fun x mx => by rw [← es]; exact below x (by simp [mx]) e (by simp [me])
    have fresh₂' : ∀ e ∈ r₂, ∀ s : String, e.1 = .atom s → mapLookup P₂ (.atom s) = Option.none :=
      fun e me s es => lookup_below fun x mx => by rw [← es]; exact below x (by simp [mx]) e (by simp [me])
    match r₁, r₂ with
    | [], [] =>
      obtain ⟨res, run, h⟩ := dres_endU (E := E) (den := den) t₁ t₂ g₁ inv
      exact ⟨res, fun m _ => run _, by simpa using h⟩
    | x :: xs, [] => exact dres_tail₁U ef t₁ t₂ g₁ g₂ x xs inv s₁ fresh₁
    | [], y :: ys => exact dres_tail₂U ef t₁ t₂ g₁ g₂ y ys inv s₂ fresh₂ fresh₂'
    | (k₁, v₁) :: xs, (k₂, v₂) :: ys =>
      obtain ⟨a, rfl⟩ := (s₁.1 (k₁, v₁) (by simp)).1
      obtain ⟨b, rfl⟩ := (s₂.1 (k₂, v₂) (by simp)).1
      have hv₁ : FieldValue E v₁ := (s₁.1 (.atom a, v₁) (by simp)).2
      have hv₂ : FieldValue E v₂ := (s₂.1 (.atom b, v₂) (by simp)).2
      have sx := fieldsV_head (fieldsV_suffix s₁)
      have sy := fieldsV_head (fieldsV_suffix s₂)
      have a₁ : ∀ e ∈ P₁, Term.compare (Term.fuel e.1 (.atom a)) e.1 (.atom a) = .lt := fun e me =>
        below e (by simp [me]) (.atom a, v₁) (by simp)
      have a₂ : ∀ e ∈ P₂, Term.compare (Term.fuel e.1 (.atom a)) e.1 (.atom a) = .lt := fun e me =>
        below e (by simp [me]) (.atom a, v₁) (by simp)
      have b₁ : ∀ e ∈ P₁, Term.compare (Term.fuel e.1 (.atom b)) e.1 (.atom b) = .lt := fun e me =>
        below e (by simp [me]) (.atom b, v₂) (by simp)
      have b₂ : ∀ e ∈ P₂, Term.compare (Term.fuel e.1 (.atom b)) e.1 (.atom b) = .lt := fun e me =>
        below e (by simp [me]) (.atom b, v₂) (by simp)
      have la₁ : mapLookup (P₁ ++ (Term.atom a, v₁) :: xs) (Term.atom a) = some v₁ :=
        lookup_of_mem s₁ (e := (.atom a, v₁)) (by simp) rfl
      have lb₂ : mapLookup (P₂ ++ (Term.atom b, v₂) :: ys) (Term.atom b) = some v₂ :=
        lookup_of_mem s₂ (e := (.atom b, v₂)) (by simp) rfl
      simp only [List.length_cons] at size
      obtain ⟨u₁, o₁, ev₁, hu₁⟩ := id hv₁
      obtain ⟨u₂, o₂, ev₂, hu₂⟩ := id hv₂
      have none₀ : DRes E den t₁ t₂ (Term.atom "none") (P₁ ++ (Term.atom a, v₁) :: xs) (P₂ ++ (Term.atom b, v₂) :: ys) :=
        Or.inr (Or.inr (Or.inr rfl))
      rcases cmp : Term.compare (Term.fuel (.atom a) (.atom b)) (.atom a) (.atom b)
      · -- a key only in the first literal
        have above : ∀ y ∈ (Term.atom b, v₂) :: ys, Term.compare (Term.fuel (.atom a) y.1) (.atom a) y.1 = .lt := by
          intro y my
          rcases List.mem_cons.mp my with rfl | my
          · exact cmp
          · exact cmp_lt_trans cmp (sy y my)
        have na₂ : mapLookup (P₂ ++ (Term.atom b, v₂) :: ys) (Term.atom a) = Option.none := by
          rw [lookup_append, lookup_below a₂]
          refine lookup_none fun y my eq => ?_
          have := above y my
          rw [eq, compare_self] at this
          cases this
        have recur : ∀ st', DInv E den t₁ t₂ st' (P₁ ++ [(Term.atom a, v₁)]) P₂ → ∃ res,
            (∀ m, K ≤ m → Elixir.Module.Types.Descr.«opt_map_difference_strategy/5» (D m) (fieldsTerm xs)
              (fieldsTerm ((.atom b, v₂) :: ys)) (.atom t₁) (.atom t₂) st' = .ok res) ∧
            DRes E den t₁ t₂ res (P₁ ++ (Term.atom a, v₁) :: xs) (P₂ ++ (Term.atom b, v₂) :: ys) := by
          intro st' inv'
          obtain ⟨res, run, mr⟩ := ih xs _ (P₁ ++ [(Term.atom a, v₁)]) P₂ st' (by simp; omega) (by simpa using s₁) s₂
            (fun x mx y my => by
              simp only [List.mem_append, List.mem_singleton] at mx
              rcases mx with (mx | rfl) | mx
              · exact below x (by simp [mx]) y (by rcases List.mem_append.mp my with h | h <;> simp [h])
              · simp only [List.mem_append] at my
                rcases my with my | my
                · exact sx y my
                · exact above y my
              · exact below x (by simp [mx]) y (by rcases List.mem_append.mp my with h | h <;> simp [h])) inv'
          exact ⟨res, run, by simpa using mr⟩
        rcases g₂ with rfl | rfl
        · rcases inv with ⟨rfl, tags, h⟩ | ⟨c, p₁, p₂, rfl, et, hp₁, hp₂, l₁, l₂, eqv⟩ | ⟨rfl, tags, h⟩ | rfl
          · obtain ⟨res, run, mr⟩ := recur (.atom "left_subtype_of_right")
              (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl,
                snoc_left (eqv_sub h fun _ => rfl) (lookup_below a₂) a₁⟩)))
            refine ⟨res, fun m hm => ?_, mr⟩
            specialize run m hm
            rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
            simp [fieldsTerm, Term.list, Erlang.erlang.«</2», cmp,
              Erlang.erlang.«==/2», ev₁, ev₂] at run ⊢
            exact run
          · obtain ⟨bs, runb, sound⟩ := field_sub_boolU ef hp₁ hp₂
            cases bs
            · refine ⟨_, fun m hm => ?_, none₀⟩
              rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
              simp [fieldsTerm, Term.list, Erlang.erlang.«</2», cmp, Erlang.erlang.«==/2», runb m hm, ev₁, ev₂,
                boolAtom, isMember]
            · obtain ⟨res, run, mr⟩ := recur (.atom "left_subtype_of_right")
                (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl, snoc_left (one_key_sub l₁ l₂ eqv (sound rfl) fun _ => rfl)
                  (lookup_below a₂) a₁⟩)))
              refine ⟨res, fun m hm => ?_, mr⟩
              specialize run m hm
              rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
              simp [fieldsTerm, Term.list, Erlang.erlang.«</2», cmp, Erlang.erlang.«==/2», runb m hm, ev₁, ev₂,
                boolAtom, isMember] at run ⊢
              exact run
          · obtain ⟨res, run, mr⟩ := recur (.atom "left_subtype_of_right")
              (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl, snoc_left h (lookup_below a₂) a₁⟩)))
            refine ⟨res, fun m hm => ?_, mr⟩
            specialize run m hm
            rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
            simp [fieldsTerm, Term.list, Erlang.erlang.«</2», cmp,
              Erlang.erlang.«==/2», ev₁, ev₂] at run ⊢
            exact run
          · refine ⟨_, fun m hm => ?_, none₀⟩
            rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
            simp [fieldsTerm, Term.list, Erlang.erlang.«</2», cmp,
              Erlang.erlang.«==/2», ev₁, ev₂]
        · cases o₁
          · refine ⟨_, fun m hm => ?_, Or.inl ⟨rfl, a, disj_left la₁ hv₁ (by simp [ev₁, req, boolAtom]) na₂⟩⟩
            rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
            simp [fieldsTerm, Term.list, Erlang.erlang.«</2», cmp,
              Erlang.erlang.«==/2», ev₁, ev₂, boolAtom]
          · obtain ⟨res, run, mr⟩ := recur (.atom "none") (Or.inr (Or.inr (Or.inr rfl)))
            refine ⟨res, fun m hm => ?_, mr⟩
            specialize run m hm
            rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
            simp [fieldsTerm, Term.list, Erlang.erlang.«</2», cmp,
              Erlang.erlang.«==/2», ev₁, ev₂, boolAtom] at run ⊢
            exact run
      · -- a key of both literals
        have ab : a = b := Std.compare_eq_iff_eq.mp (by rw [← atoms_cmp]; exact cmp)
        subst ab
        have recur : ∀ st', DInv E den t₁ t₂ st' (P₁ ++ [(Term.atom a, v₁)]) (P₂ ++ [(Term.atom a, v₂)]) → ∃ res,
            (∀ m, K ≤ m → Elixir.Module.Types.Descr.«opt_map_difference_strategy/5» (D m) (fieldsTerm xs) (fieldsTerm ys) (.atom t₁)
              (.atom t₂) st' = .ok res) ∧
            DRes E den t₁ t₂ res (P₁ ++ (Term.atom a, v₁) :: xs) (P₂ ++ (Term.atom a, v₂) :: ys) := by
          intro st' inv'
          obtain ⟨res, run, mr⟩ := ih xs ys (P₁ ++ [(Term.atom a, v₁)]) (P₂ ++ [(Term.atom a, v₂)]) st' (by omega)
            (by simpa using s₁) (by simpa using s₂)
            (fun x mx y my => by
              simp only [List.mem_append, List.mem_singleton] at mx
              have my' : y ∈ (Term.atom a, v₁) :: xs ++ (Term.atom a, v₂) :: ys := by
                rcases List.mem_append.mp my with h | h <;> simp [h]
              have ka : ∀ y ∈ xs ++ ys, Term.compare (Term.fuel (Term.atom a) y.1) (Term.atom a) y.1 = .lt := fun y my => by
                rcases List.mem_append.mp my with h | h
                · exact sx y h
                · exact sy y h
              rcases mx with (mx | rfl) | (mx | rfl)
              · exact below x (by simp [mx]) y my'
              · exact ka y my
              · exact below x (by simp [mx]) y my'
              · exact ka y my) inv'
          exact ⟨res, run, by simpa using mr⟩
        have noneR : ∃ res, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«opt_map_difference_strategy/5» (D m) (fieldsTerm xs)
            (fieldsTerm ys) (.atom t₁) (.atom t₂) (.atom "none") = .ok res) ∧
            DRes E den t₁ t₂ res (P₁ ++ (Term.atom a, v₁) :: xs) (P₂ ++ (Term.atom a, v₂) :: ys) :=
          recur _ (Or.inr (Or.inr (Or.inr rfl)))
        by_cases same : compareExact (fuel v₂ v₁) v₂ v₁ = .eq
        · have sv := fieldSem_exact ef hv₁ hv₂ same
          have inv' : DInv E den t₁ t₂ st (P₁ ++ [(Term.atom a, v₁)]) (P₂ ++ [(Term.atom a, v₂)]) := by
            rcases inv with ⟨rfl, tags, h⟩ | ⟨c, p₁, p₂, rfl, et, hp₁, hp₂, l₁, l₂, eqv⟩ | ⟨rfl, tags, h⟩ | rfl
            · exact Or.inl ⟨rfl, tags, fun s => eqv_snoc a₁ a₂ (fun _ => h s) fun _ => sv⟩
            · have ca : a ≠ c := by
                rintro rfl
                have := lookup_below a₁
                rw [this] at l₁; cases l₁
              refine Or.inr (Or.inl ⟨c, p₁, p₂, rfl, et, hp₁, hp₂, by rw [lookup_snoc_ne ca a₁]; exact l₁,
                by rw [lookup_snoc_ne ca a₂]; exact l₂, fun s sc => eqv_snoc a₁ a₂ (fun _ => eqv s sc) fun _ => sv⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, tags, snoc_both h (fun o => (sv o).mp) a₁ a₂⟩))
            · exact Or.inr (Or.inr (Or.inr rfl))
          obtain ⟨res, run, mr⟩ := recur st inv'
          refine ⟨res, fun m hm => ?_, mr⟩
          specialize run m hm
          rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
          simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2»,
            Erlang.erlang.«=:=/2», same] at run ⊢
          exact run
        obtain ⟨bd, rund, soundd⟩ := field_disj_boolU ef hv₁ hv₂
        cases bd
        rotate_left
        · refine ⟨_, fun m hm => ?_, Or.inl ⟨rfl, a, fun o h₁ h₂ => soundd rfl o (by simpa [FSem, TagSem, la₁] using h₁)
            (by simpa [FSem, TagSem, lb₂] using h₂)⟩⟩
          rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
          simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2»,
            Erlang.erlang.«=:=/2», same, rund m hm,
            boolAtom, isMember]
        obtain ⟨b₁₂, run₁₂, sound₁₂⟩ := field_sub_boolU ef hv₁ hv₂
        have lsrR : (∀ s o, FSem den (Term.atom t₁) (P₁ ++ [(Term.atom a, v₁)]) s o → FSem den (Term.atom t₂) (P₂ ++ [(Term.atom a, v₂)]) s o) →
            (t₁ = t₂ ∨ t₂ = "open") → ∃ res, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«opt_map_difference_strategy/5» (D m)
              (fieldsTerm xs) (fieldsTerm ys) (.atom t₁) (.atom t₂) (.atom "left_subtype_of_right") = .ok res) ∧
            DRes E den t₁ t₂ res (P₁ ++ (Term.atom a, v₁) :: xs) (P₂ ++ (Term.atom a, v₂) :: ys) :=
          fun h tags => recur _ (Or.inr (Or.inr (Or.inl ⟨rfl, tags, h⟩)))
        rcases inv with ⟨rfl, tags, h⟩ | ⟨c, p₁, p₂, rfl, et, hp₁, hp₂, l₁, l₂, eqv⟩ | ⟨rfl, tags, h⟩ | rfl
        · by_cases et : t₁ = t₂
          · subst et
            obtain ⟨res, run, mr⟩ := recur (.tuple #[.atom "one_key_difference", .atom a, v₁, v₂])
              (Or.inr (Or.inl ⟨a, v₁, v₂, rfl, rfl, hv₁, hv₂, by rw [lookup_snoc a₁, ite_eq_left rfl],
                by rw [lookup_snoc a₂, ite_eq_left rfl], fun s sa => eqv_snoc a₁ a₂ (fun _ => h s) fun e => absurd e.symm sa⟩))
            refine ⟨res, fun m hm => ?_, mr⟩
            specialize run m hm
            rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
            simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2»,
              Erlang.erlang.«==/2», Erlang.erlang.«=:=/2», same, rund m hm,
              boolAtom, isMember] at run ⊢
            exact run
          · cases b₁₂
            · obtain ⟨res, run, mr⟩ := noneR
              refine ⟨res, fun m hm => ?_, mr⟩
              specialize run m hm
              rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
              simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2»,
                Erlang.erlang.«==/2», Lynx.Except.andAlso, Erlang.erlang.«=:=/2», same, rund m hm,
                boolAtom, isMember, run₁₂ m hm, et] at run ⊢
              exact run
            · obtain ⟨res, run, mr⟩ := lsrR (snoc_both (eqv_sub h (tags_mono tags)) (sound₁₂ rfl) a₁ a₂) tags
              refine ⟨res, fun m hm => ?_, mr⟩
              specialize run m hm
              rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
              simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2»,
                Erlang.erlang.«==/2», Lynx.Except.andAlso, Erlang.erlang.«=:=/2», same, rund m hm,
                boolAtom, isMember, run₁₂ m hm, et] at run ⊢
              exact run
        · obtain ⟨c₁₂, rc₁₂, sc₁₂⟩ := field_sub_boolU ef hp₁ hp₂
          by_cases both : c₁₂ = Bool.true ∧ b₁₂ = Bool.true
          · obtain ⟨rfl, rfl⟩ := both
            obtain ⟨res, run, mr⟩ := lsrR (snoc_both (one_key_sub l₁ l₂ eqv (sc₁₂ rfl) (tags_mono (Or.inl et)))
              (sound₁₂ rfl) a₁ a₂) (Or.inl et)
            refine ⟨res, fun m hm => ?_, mr⟩
            specialize run m hm
            rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
            simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2»,
              Lynx.Except.andAlso, Erlang.erlang.«=:=/2», same, rund m hm,
              boolAtom, isMember, run₁₂ m hm, rc₁₂ m hm] at run ⊢
            exact run
          · refine ⟨_, fun m hm => ?_, none₀⟩
            rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
            cases c₁₂ <;> cases b₁₂
            rotate_right
            · exact absurd ⟨rfl, rfl⟩ both
            all_goals
              simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2»,
                Lynx.Except.andAlso, Erlang.erlang.«=:=/2», same, rund m hm,
                boolAtom, isMember, rc₁₂ m hm, run₁₂ m hm]
        · cases b₁₂
          · obtain ⟨res, run, mr⟩ := noneR
            refine ⟨res, fun m hm => ?_, mr⟩
            specialize run m hm
            rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
            simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2»,
              Lynx.Except.andAlso, Erlang.erlang.«=:=/2», same, rund m hm,
              boolAtom, isMember, run₁₂ m hm] at run ⊢
            exact run
          · obtain ⟨res, run, mr⟩ := lsrR (snoc_both h (sound₁₂ rfl) a₁ a₂) tags
            refine ⟨res, fun m hm => ?_, mr⟩
            specialize run m hm
            rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
            simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2»,
              Lynx.Except.andAlso, Erlang.erlang.«=:=/2», same, rund m hm,
              boolAtom, isMember, run₁₂ m hm] at run ⊢
            exact run
        · obtain ⟨res, run, mr⟩ := noneR
          refine ⟨res, fun m hm => ?_, mr⟩
          specialize run m hm
          rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
          simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2»,
            Lynx.Except.andAlso, Erlang.erlang.«=:=/2», same, rund m hm,
            boolAtom, isMember] at run ⊢
          exact run
      · -- a key only in the second literal
        have cmp' : Term.compare (Term.fuel (.atom b) (.atom a)) (.atom b) (.atom a) = .lt := Lynx.Term.compare_gt_iff_lt.mp cmp
        have above : ∀ y ∈ (Term.atom a, v₁) :: xs, Term.compare (Term.fuel (.atom b) y.1) (.atom b) y.1 = .lt := by
          intro y my
          rcases List.mem_cons.mp my with rfl | my
          · exact cmp'
          · exact cmp_lt_trans cmp' (sx y my)
        have nb₁ : mapLookup (P₁ ++ (Term.atom a, v₁) :: xs) (Term.atom b) = Option.none := by
          rw [lookup_append, lookup_below b₁]
          refine lookup_none fun y my eq => ?_
          have := above y my
          rw [eq, compare_self] at this
          cases this
        have recur : ∀ st', DInv E den t₁ t₂ st' P₁ (P₂ ++ [(Term.atom b, v₂)]) → ∃ res,
            (∀ m, K ≤ m → Elixir.Module.Types.Descr.«opt_map_difference_strategy/5» (D m) (fieldsTerm ((.atom a, v₁) :: xs))
              (fieldsTerm ys) (.atom t₁) (.atom t₂) st' = .ok res) ∧
            DRes E den t₁ t₂ res (P₁ ++ (Term.atom a, v₁) :: xs) (P₂ ++ (Term.atom b, v₂) :: ys) := by
          intro st' inv'
          obtain ⟨res, run, mr⟩ := ih _ ys P₁ (P₂ ++ [(Term.atom b, v₂)]) st' (by simp; omega) s₁ (by simpa using s₂)
            (fun x mx y my => by
              simp only [List.mem_append, List.mem_singleton] at mx
              rcases mx with mx | (mx | rfl)
              · exact below x (by simp [mx]) y (by
                  simp only [List.mem_append, List.mem_cons] at my; rcases my with (h | h) | h <;> simp [h])
              · exact below x (by simp [mx]) y (by
                  simp only [List.mem_append, List.mem_cons] at my; rcases my with (h | h) | h <;> simp [h])
              · simp only [List.mem_append] at my
                rcases my with my | my
                · exact above y my
                · exact sy y my) inv'
          exact ⟨res, run, by simpa using mr⟩
        rcases g₁ with rfl | rfl
        · obtain ⟨res, run, mr⟩ := recur (.atom "none") (Or.inr (Or.inr (Or.inr rfl)))
          refine ⟨res, fun m hm => ?_, mr⟩
          specialize run m hm
          rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
          simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp,
            Erlang.erlang.«/=/2», ev₁, ev₂] at run ⊢
          exact run
        · cases o₂
          · refine ⟨_, fun m hm => ?_, Or.inl ⟨rfl, b, disj_right lb₂ hv₂ (by simp [ev₂, req, boolAtom]) nb₁⟩⟩
            rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
            simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp,
              Erlang.erlang.«/=/2», Lynx.Except.andAlso, ev₁, ev₂, boolAtom]
          · obtain ⟨st', runm, inv'⟩ := missing_optionalU ef (v₂ := v₂) inv (by rw [ev₂, fieldSem_mk]; simp) b₁ b₂
            obtain ⟨res, run, mr⟩ := recur st' inv'
            refine ⟨res, fun m hm => ?_, mr⟩
            specialize run m hm
            rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/5».eq_def]
            simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp,
              Erlang.erlang.«/=/2», Lynx.Except.andAlso, ev₁, ev₂, boolAtom, runm m hm] at run ⊢
            exact run

/-- `opt_map_difference_strategy/5` walks the fields of two map literals, keeping what its status says. -/
theorem dwalk (ef : OptBase E V den K) {m : Nat} (hm : K ≤ m) (t₁ t₂ : String) (g₁ : t₁ = "open" ∨ t₁ = "closed")
    (g₂ : t₂ = "open" ∨ t₂ = "closed") :
    ∀ N (r₁ r₂ P₁ P₂ : List (Term × Term)) (st : Term), r₁.length + r₂.length ≤ N →
      FieldsV E (P₁ ++ r₁) → FieldsV E (P₂ ++ r₂) → (∀ x ∈ P₁ ++ P₂, ∀ y ∈ r₁ ++ r₂, Term.compare (Term.fuel x.1 y.1) x.1 y.1 = .lt) →
      DInv E den t₁ t₂ st P₁ P₂ →
      ∃ res, Elixir.Module.Types.Descr.«opt_map_difference_strategy/5» (D m) (fieldsTerm r₁) (fieldsTerm r₂) (.atom t₁)
        (Term.atom t₂) st = .ok res ∧ DRes E den t₁ t₂ res (P₁ ++ r₁) (P₂ ++ r₂) :=
  fun N r₁ r₂ P₁ P₂ st size s₁ s₂ below inv =>
    let ⟨res, run, h⟩ := dwalkU ef t₁ t₂ g₁ g₂ N r₁ r₂ P₁ P₂ st size s₁ s₂ below inv; ⟨res, run m hm, h⟩

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

variable {nd : Term} {E Ein : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-! Differences of map types on value maps. -/

theorem denMF_botV (v : (MW V)) : denMF E den (.atom "bdd_bot") v = Bool.false := by
  rw [denMF_bdd (Bdd.bot (ok := MLit E))]; rfl

/-- Plain differences of map types hold the maps of the first and not the second. -/
theorem map_diff_val {x y : Term} (fx : MField E x) (fy : MField E y) :
    ∃ w, Elixir.Module.Types.Descr.«map_difference/2» x y = .ok w ∧ MField E w ∧
      ∀ v, denMF E den w v = (denMF E den x v && !denMF E den y v) := by
  rcases fy with ⟨k, rfl⟩ | wy
  · exact ⟨.atom "bdd_bot", by unfold Elixir.Module.Types.Descr.«map_difference/2»; rfl, Or.inr Bdd.bot,
      fun v => by rw [denMF_botV, denMF_top]; simp⟩
  have ny := not_top_of_ok wy mlit_not
  rcases fx with ⟨kt, rfl⟩ | wx
  · rcases wy.shape with rfl | rfl | ⟨k', a, b, rfl⟩ | ⟨h, lit, c, u, d, rfl⟩
    · refine ⟨.atom "bdd_bot", ?_, Or.inr Bdd.bot, fun v => ?_⟩
      · unfold Elixir.Module.Types.Descr.«map_difference/2»
        simp [diff_leaf_top]
      · rw [denMF_botV, denMF_bdd wy]; rfl
    · refine ⟨_, ?_, Or.inl ⟨kt, rfl⟩, fun v => ?_⟩
      · unfold Elixir.Module.Types.Descr.«map_difference/2»
        simp [diff_leaf_bot]
      · rw [denMF_bdd wy]; simp
    all_goals
      obtain ⟨w, run, keep, sem⟩ := neg_ok wy
      have ww := keep _ wy
      refine ⟨w, by rw [map_difference_neg ny _ rfl, run], Or.inr ww, fun v => ?_⟩
      rw [denMF_bdd ww, denMF_bdd wy, denMF_top, sem _ (valM_resp v)]
      simp
  · obtain ⟨w, run, keep, sem⟩ := diff_ok wx wy
    have ww := keep _ wx wy
    refine ⟨w, by rw [map_difference_bdd (not_top_of_ok wx mlit_not) ny, run], Or.inr ww, fun v => ?_⟩
    rw [denMF_bdd ww, denMF_bdd wx, denMF_bdd wy, sem _ (valM_resp v)]

/-- `orddict:find/2` on sorted fields finds the field of a key. -/
theorem find_val (a : String) : ∀ {l : List (Term × Term)}, FieldsV E l →
    Erlang.orddict.«find/2» (.atom a) (fieldsTerm l) =
      match mapLookup l (.atom a) with
      | some f => .ok (.tuple #[.atom "ok", f])
      | none => .ok (.atom "error")
  | [], _ => by rw [Erlang.orddict.«find/2».eq_def]; simp [fieldsTerm, Term.list, mapLookup]
  | (k, v) :: t, sl => by
    obtain ⟨b, rfl⟩ := (sl.1 _ List.mem_cons_self).1
    have st := fieldsV_tail sl
    have hd := fieldsV_head sl
    rcases cmp : Term.compare (Term.fuel (.atom a) (.atom b)) (.atom a) (.atom b)
    · have ne : b ≠ a := by
        rintro rfl; rw [compare_self] at cmp; cases cmp
      have none : mapLookup t (.atom a) = Option.none := lookup_none fun e me eq => by
        have := cmp_lt_trans cmp (hd e me)
        rw [eq, compare_self] at this; cases this
      rw [Erlang.orddict.«find/2».eq_def, lookup_cons_atom, ite_eq_right ne, none]
      simp [fieldsTerm, Term.list, Erlang.erlang.«</2», cmp]
    · have ab : a = b := Std.compare_eq_iff_eq.mp (by rw [← atoms_cmp]; exact cmp)
      subst ab
      rw [Erlang.orddict.«find/2».eq_def, lookup_cons_atom, ite_eq_left rfl]
      simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2»]
    · have ne : b ≠ a := by
        rintro rfl; rw [compare_self] at cmp; cases cmp
      have ih := find_val a st
      rw [Erlang.orddict.«find/2».eq_def, lookup_cons_atom, ite_eq_right ne, ← ih]
      simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp]

theorem field_empty1_valU (ef : OptBase E V den K) {c : Term} (hc : E c) (o : Bool) :
    ∃ e : Bool, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«field_empty?/1» (D m) (.tuple #[c, boolAtom o]) = .ok (boolAtom e)) ∧
      (e = Bool.true ↔ ∀ x, ¬FieldSem den (.tuple #[c, boolAtom o]) x) := by
  cases o
  · obtain ⟨b, run, sem⟩ := ef.empty1U hc
    refine ⟨b, fun m hm => by simpa [Elixir.Module.Types.Descr.«field_empty?/1», boolAtom] using run m hm, ?_⟩
    rw [sem]
    constructor
    · intro h x hx
      rw [fieldSem_mk] at hx
      rcases hx with ⟨-, h'⟩ | ⟨y, -, hy⟩
      · cases h'
      · exact h y hy
    · intro h y hy
      exact h (some y) ((fieldSem_mk (opt := Bool.false)).mpr (Or.inr ⟨y, rfl, hy⟩))
  · refine ⟨Bool.false, fun m _ => by simp [Elixir.Module.Types.Descr.«field_empty?/1», boolAtom], ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    exact fun h => h Option.none ((fieldSem_mk (opt := Bool.true)).mpr (Or.inl ⟨rfl, rfl⟩))

theorem field_empty1_val (ef : OptBase E V den K) {m : Nat} (hm : K ≤ m) {c : Term} (hc : E c) (o : Bool) :
    ∃ e : Bool, Elixir.Module.Types.Descr.«field_empty?/1» (D m) (.tuple #[c, boolAtom o]) = .ok (boolAtom e) ∧
      (e = Bool.true ↔ ∀ x, ¬FieldSem den (.tuple #[c, boolAtom o]) x) :=
  let ⟨e, run, sem⟩ := field_empty1_valU ef hc o; ⟨e, run m hm, sem⟩

theorem field_opt_diff_valU {A B : Term → Prop} {t₁ t₂ : Term} {o₁ o₂ : Bool} (h₁ : A t₁)
    (h₂ : B t₂) (S : List (Term × Term)) (oa : OptAt A B E V den K S) :
    ∃ c, E c ∧ (∀ m, K ≤ m → Elixir.Module.Types.Descr.«field_opt_difference/3» (D m) (.tuple #[t₁, boolAtom o₁])
        (.tuple #[t₂, boolAtom o₂]) (.map S) = .ok (.tuple #[c, boolAtom (o₁ && !o₂)])) ∧
      ∀ x, FieldSem den (.tuple #[c, boolAtom (o₁ && !o₂)]) x ↔
        FieldSem den (.tuple #[t₁, boolAtom o₁]) x ∧ ¬FieldSem den (.tuple #[t₂, boolAtom o₂]) x := by
  obtain ⟨c, hc, run, sem⟩ := oa.opt_diffU h₁ h₂
  refine ⟨c, hc, fun m hm => ?_, fieldSem_diff sem⟩
  simp only [Elixir.Module.Types.Descr.«field_opt_difference/3», run m hm]
  cases o₁ <;> cases o₂ <;> simp [boolAtom, Lynx.Except.andAlso, Erlang.erlang.«not/1»]

theorem field_opt_diff_val {A B : Term → Prop} {m : Nat} (hm : K ≤ m) {t₁ t₂ : Term} {o₁ o₂ : Bool} (h₁ : A t₁)
    (h₂ : B t₂) (S : List (Term × Term)) (oa : OptAt A B E V den K S) :
    ∃ c, E c ∧ Elixir.Module.Types.Descr.«field_opt_difference/3» (D m) (.tuple #[t₁, boolAtom o₁])
        (.tuple #[t₂, boolAtom o₂]) (.map S) = .ok (.tuple #[c, boolAtom (o₁ && !o₂)]) ∧
      ∀ x, FieldSem den (.tuple #[c, boolAtom (o₁ && !o₂)]) x ↔
        FieldSem den (.tuple #[t₁, boolAtom o₁]) x ∧ ¬FieldSem den (.tuple #[t₂, boolAtom o₂]) x :=
  let ⟨c, hc, run, sem⟩ := field_opt_diff_valU (o₁ := o₁) (o₂ := o₂) h₁ h₂ S oa; ⟨c, hc, run m hm, sem⟩

theorem field_opt_inter_valU {A B : Term → Prop} {t₁ t₂ : Term} {o₁ o₂ : Bool} (h₁ : A t₁)
    (h₂ : B t₂) (S : List (Term × Term)) (oa : OptAt A B E V den K S) :
    ∃ c, E c ∧ (∀ m, K ≤ m → Elixir.Module.Types.Descr.«field_opt_intersection/3» (D m) (.tuple #[t₁, boolAtom o₁])
        (.tuple #[t₂, boolAtom o₂]) (.map S) = .ok (.tuple #[c, boolAtom (o₁ && o₂)])) ∧
      ∀ x, FieldSem den (.tuple #[c, boolAtom (o₁ && o₂)]) x ↔
        FieldSem den (.tuple #[t₁, boolAtom o₁]) x ∧ FieldSem den (.tuple #[t₂, boolAtom o₂]) x := by
  obtain ⟨c, hc, run, sem⟩ := oa.opt_interU h₁ h₂
  refine ⟨c, hc, fun m hm => ?_, fieldSem_meet sem⟩
  simp only [Elixir.Module.Types.Descr.«field_opt_intersection/3», run m hm]
  cases o₁ <;> cases o₂ <;> simp [boolAtom, Lynx.Except.andAlso]

theorem field_opt_inter_val {A B : Term → Prop} {m : Nat} (hm : K ≤ m) {t₁ t₂ : Term} {o₁ o₂ : Bool} (h₁ : A t₁)
    (h₂ : B t₂) (S : List (Term × Term)) (oa : OptAt A B E V den K S) :
    ∃ c, E c ∧ Elixir.Module.Types.Descr.«field_opt_intersection/3» (D m) (.tuple #[t₁, boolAtom o₁])
        (.tuple #[t₂, boolAtom o₂]) (.map S) = .ok (.tuple #[c, boolAtom (o₁ && o₂)]) ∧
      ∀ x, FieldSem den (.tuple #[c, boolAtom (o₁ && o₂)]) x ↔
        FieldSem den (.tuple #[t₁, boolAtom o₁]) x ∧ FieldSem den (.tuple #[t₂, boolAtom o₂]) x :=
  let ⟨c, hc, run, sem⟩ := field_opt_inter_valU (o₁ := o₁) (o₂ := o₂) h₁ h₂ S oa; ⟨c, hc, run m hm, sem⟩

/-- Maps a literal allows at every key but one atom key. -/
def MSemExcept (den : Term → V → Prop) (tag : Term) (l : List (Term × Term)) (a : String) (w : MW V) : Prop :=
  (∀ s, s ≠ a → FSem den tag l s (w (.atom s))) ∧ ∀ k i, TagSem den tag (domKind k) (w (.dom k i))

theorem msem_split_at {tag : Term} {l : List (Term × Term)} {a : String} {f : Term}
    (at_a : ∀ o, FSem den tag l a o ↔ FieldSem den f o) (w : (MW V)) :
    MSem den tag l w ↔ MSemExcept den tag l a w ∧ FieldSem den f (w (.atom a)) := by
  constructor
  · intro h; exact ⟨⟨fun s _ => h s, h.doms⟩, (at_a _).mp (h a)⟩
  · rintro ⟨⟨h, hd⟩, ha⟩
    refine ⟨fun s => ?_, hd⟩
    by_cases e : s = a
    · subst e; exact (at_a _).mpr ha
    · exact h s e

/-- Literals without an atom key allow there the default field of their tag. -/
theorem msem_split_absent (ef : OptBase E V den K) {tag : Term} (g : TagV E tag) {l : List (Term × Term)} {a : String}
    (la : mapLookup l (.atom a) = Option.none) (w : (MW V)) :
    MSem den tag l w ↔ MSemExcept den tag l a w ∧ FieldSem den (tagField tag) (w (.atom a)) :=
  msem_split_at (fun o => by rw [fieldSem_tagV ef.mopsE ef.mdopsE ef.semR.sound g]; simp only [FSem, la]) w

theorem msem_split {tag : Term} {l : List (Term × Term)} {a : String} {f : Term} (la : mapLookup l (.atom a) = some f)
    (w : (MW V)) : MSem den tag l w ↔ MSemExcept den tag l a w ∧ FieldSem den f (w (.atom a)) := by
  have at_a : FSem den tag l a (w (.atom a)) ↔ FieldSem den f (w (.atom a)) := by unfold FSem; rw [la]
  constructor
  · intro h; exact ⟨⟨fun s _ => h s, h.doms⟩, at_a.mp (h a)⟩
  · rintro ⟨⟨h, hd⟩, ha⟩
    refine ⟨fun s => ?_, hd⟩
    by_cases e : s = a
    · subst e; exact at_a.mpr ha
    · exact h s e

theorem msem_store {tag : Term} {l l' : List (Term × Term)} {a : String} {d : Term}
    (look : ∀ s, mapLookup l' (.atom s) = if a = s then some d else mapLookup l (.atom s)) (w : (MW V)) :
    MSem den tag l' w ↔ MSemExcept den tag l a w ∧ FieldSem den d (w (.atom a)) := by
  have fs : ∀ s o, FSem den tag l' s o ↔ if a = s then FieldSem den d o else FSem den tag l s o := by
    intro s o
    unfold FSem
    rw [look s]
    by_cases e : a = s <;> simp [e]
  constructor
  · intro h
    refine ⟨⟨fun s ne => ?_, h.doms⟩, ?_⟩
    · have := (fs s (w (.atom s))).mp (h s); rwa [ite_eq_right (Ne.symm ne)] at this
    · have := (fs a (w (.atom a))).mp (h a); rwa [ite_eq_left rfl] at this
  · rintro ⟨⟨h, hd⟩, ha⟩
    refine ⟨fun s => ?_, hd⟩
    rw [fs]
    by_cases e : a = s
    · subst e; rw [ite_eq_left rfl]; exact ha
    · rw [ite_eq_right e]; exact h s (Ne.symm e)

/-- Map values. -/
def ValM (E : Term → Prop) (den : Term → V → Prop) (ρ : Term → Bool) : Prop := ∃ w, ρ = valM E den w

theorem valM_respM : ∀ ρ, ValM E den ρ → Resp ρ := fun _ ⟨w, e⟩ => e ▸ valM_resp w

theorem valM_leaf (ef : OptBase E V den K) {k : Int} {tag : Term} {l : List (Term × Term)} (sl : FieldsV E l)
    (g : TagV E tag) (w : (MW V)) :
    valM E den w (.tuple #[.integer k, tag, fieldsTerm l]) = Bool.true ↔ MSem den tag l w :=
  (valM_iff ef.mopsE ef.mdopsE ef.semR ⟨k, tag, l, rfl, g, sl⟩).trans nsem_lit

/-- What a leaf comparison answers, with result leaves of differences and intersections in `okd` and of unions in
`oku`. -/
def CmpOkG (Val : (Term → Bool) → Prop) (okd oku : Term → Prop) (a₁ a₂ type res : Term) : Prop :=
  (res = .atom "disjoint" ∧ ∀ ρ, Val ρ → (ρ a₁ && ρ a₂) = Bool.false) ∨
  (res = .atom "subtype" ∧ ∀ ρ, Val ρ → ρ a₁ = Bool.true → ρ a₂ = Bool.true) ∨
  (∃ ad at', res = .tuple #[.atom "one_key_difference", ad, at'] ∧ LeafOrBot okd ad ∧
    (type ≠ .atom "union" → LeafOrBot okd at') ∧ (type = .atom "union" → LeafOrBot oku at') ∧
    (∀ ρ, Val ρ → eval ρ ad = (ρ a₁ && !ρ a₂)) ∧
    (type = .atom "intersection" → ∀ ρ, Val ρ → eval ρ at' = (ρ a₁ && ρ a₂)) ∧
    (type = .atom "union" → ∀ ρ, Val ρ → eval ρ at' = (ρ a₁ || ρ a₂)) ∧
    (type = .atom "none" → at' = .atom "bdd_bot")) ∨
  res = .atom "none"

/-- A leaf comparison with the result leaves of differences, intersections and unions in one class. -/
theorem CmpOkG.toOk {Val : (Term → Bool) → Prop} {ok : Term → Prop} {a₁ a₂ type res : Term}
    (h : CmpOkG Val ok ok a₁ a₂ type res) : CmpOk Val ok a₁ a₂ type res := by
  rcases h with h | h | ⟨ad, at', e, had, hd, hu, s₁, s₂, s₃, s₄⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr (Or.inl ⟨ad, at', e, had, ?_, s₁, s₂, s₃, s₄⟩))
    by_cases hty : type = .atom "union"
    · exact hu hty
    · exact hd hty
  · exact Or.inr (Or.inr (Or.inr h))

/-- Storing a field into the fields of a literal makes a leaf of the literal's maps with that field, a literal of any
class holding the tag, the fields and the stored field. -/
theorem store_leaf (ef : OptBase E V den K) {F : Term → Prop} (inc : ∀ {a}, F a → E a) {tag : Term} (g : TagV F tag)
    {l : List (Term × Term)} (sl : FieldsV F l) (a : String) {d : Term} (hd : FieldValue F d) :
    ∃ (k : Int) (l' : List (Term × Term)), Erlang.orddict.«store/3» (.atom a) d (fieldsTerm l) = .ok (fieldsTerm l') ∧
      Elixir.Module.Types.Descr.«bdd_leaf_new/2» tag (fieldsTerm l') =
        .ok (.tuple #[.integer k, tag, fieldsTerm l']) ∧
      MLit F (.tuple #[.integer k, tag, fieldsTerm l']) ∧
      ∀ w, valM E den w (.tuple #[.integer k, tag, fieldsTerm l']) = Bool.true ↔
        MSemExcept den tag l a w ∧ FieldSem den d (w (.atom a)) := by
  obtain ⟨l', runS, sl', -, look⟩ := store_val a hd sl
  obtain ⟨k, leaf, key⟩ := leaf_new_keyM g (l'.map fun e => .tuple #[e.1, e.2])
  have ne : ¬(tag = .atom "open" ∧ l' = []) := by
    rintro ⟨-, rfl⟩
    have := look a
    simp [mapLookup] at this
  refine ⟨k, l', runS, leaf, ⟨⟨k, tag, l', rfl, g, sl'⟩, fun ⟨_, e⟩ => leaf_not_top ne e, key⟩, fun w => ?_⟩
  rw [valM_leaf ef (FieldsV.mono (fun _ h => inc h) sl') (TagV.mono (fun _ h => inc h) g), msem_store look]

section
variable {Fin Fd Fu : Term → Prop} (ef : OptBase E V den K) (inD : ∀ {a}, Fin a → Fd a) (inU : ∀ {a}, Fin a → Fu a)
  (dE : ∀ {a}, Fd a → E a) (uE : ∀ {a}, Fu a → E a)
include ef inD inU dE uE

/-- The one-key difference of a literal and another that agrees with it but at one key, with the fields of the
answers in the classes of the field operations' results. -/
theorem one_key_valU {k₁ : Int} {tag : Term} (g : TagV Fin tag)
    {l : List (Term × Term)} (sl : FieldsV Fin l) (a₂ : Term) {a : String}
    {t₁ t₂ : Term} {o₁ o₂ : Bool} (ht₁ : Fin t₁) (ht₂ : Fin t₂)
    (split : ∀ w, MSem den tag l w ↔ MSemExcept den tag l a w ∧ FieldSem den (.tuple #[t₁, boolAtom o₁]) (w (.atom a)))
    (type : Term) (S : List (Term × Term)) (od : OptDAt Fin Fin Fd V den K S) (oi : OptIAt Fin Fin Fd V den K S)
    (ou : OptUAt Fin Fin Fu V den K S)
    (htype : type = .atom "none" ∨ type = .atom "intersection" ∨ type = .atom "union")
    (rel : ∀ w, MSem den tag l w → (valM E den w a₂ = Bool.true ↔ FieldSem den (.tuple #[t₂, boolAtom o₂]) (w (.atom a))))
    (full : type = .atom "union" → ∀ w, valM E den w a₂ = Bool.true ↔
      MSemExcept den tag l a w ∧ FieldSem den (.tuple #[t₂, boolAtom o₂]) (w (.atom a))) :
    ∃ res, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«opt_map_leaf_one_key_difference/7» (D m) tag (fieldsTerm l) (.atom a)
        (.tuple #[t₁, boolAtom o₁]) (.tuple #[t₂, boolAtom o₂]) type (.map S) = .ok res) ∧
      CmpOkG (ValM E den) (MLit Fd) (MLit Fu) (.tuple #[.integer k₁, tag, fieldsTerm l]) a₂ type res := by
  have iE : ∀ {a}, Fin a → E a := fun h => dE (inD h)
  have v₁ : ∀ w, valM E den w (.tuple #[.integer k₁, tag, fieldsTerm l]) = Bool.true ↔ MSem den tag l w :=
    valM_leaf ef (FieldsV.mono (fun _ h => iE h) sl) (TagV.mono (fun _ h => iE h) g)
  obtain ⟨c, hc, runc, semc⟩ : ∃ c, Fd c ∧ (∀ m, K ≤ m → Elixir.Module.Types.Descr.«field_opt_difference/3» (D m)
      (.tuple #[t₁, boolAtom o₁]) (.tuple #[t₂, boolAtom o₂]) (.map S) = .ok (.tuple #[c, boolAtom (o₁ && !o₂)])) ∧
      ∀ x, FieldSem den (.tuple #[c, boolAtom (o₁ && !o₂)]) x ↔
        FieldSem den (.tuple #[t₁, boolAtom o₁]) x ∧ ¬FieldSem den (.tuple #[t₂, boolAtom o₂]) x := by
    obtain ⟨c, hc, run, sem⟩ := od.opt_diffU ht₁ ht₂
    refine ⟨c, hc, fun m hm => ?_, fieldSem_diff sem⟩
    simp only [Elixir.Module.Types.Descr.«field_opt_difference/3», run m hm]
    cases o₁ <;> cases o₂ <;> simp [boolAtom, Lynx.Except.andAlso, Erlang.erlang.«not/1»]
  obtain ⟨e, rune, seme⟩ := field_empty1_valU ef (dE hc) (o₁ && !o₂)
  cases e
  rotate_left
  · refine ⟨.atom "subtype", fun m hm => ?_, Or.inr (Or.inl ⟨rfl, fun ρ ⟨w, ew⟩ h => ?_⟩)⟩
    · rw [Elixir.Module.Types.Descr.«opt_map_leaf_one_key_difference/7».eq_def]
      simp only [runc m hm, rune m hm, Lynx.Except.ok_bind]
      simp [boolAtom, isMember]
    · subst ew
      have hm₁ := (v₁ w).mp h
      have f₁ := ((split w).mp hm₁).2
      refine (rel w hm₁).mpr (Classical.byContradiction fun nf => ?_)
      exact (seme.mp rfl) (w (.atom a)) ((semc (w (.atom a))).mpr ⟨f₁, nf⟩)
  obtain ⟨kd, ld, runS, leafd, okd, semd⟩ := store_leaf ef dE (TagV.mono (fun _ h => inD h) g)
    (FieldsV.mono (fun _ h => inD h) sl) a (d := .tuple #[c, boolAtom (o₁ && !o₂)]) ⟨c, _, rfl, hc⟩
  have sad : ∀ ρ, ValM E den ρ → eval ρ (.tuple #[.integer kd, tag, fieldsTerm ld]) =
      (ρ (.tuple #[.integer k₁, tag, fieldsTerm l]) && !ρ a₂) := by
    rintro ρ ⟨w, rfl⟩
    rw [eval_leaf]
    apply Bool.eq_iff_iff.mpr
    rw [semd, Bool.and_eq_true, v₁, Bool.not_eq_true', ← Bool.not_eq_true, split, semc]
    constructor
    · rintro ⟨h, f₁, nf₂⟩
      exact ⟨⟨h, f₁⟩, fun r => nf₂ ((rel w ((split w).mpr ⟨h, f₁⟩)).mp r)⟩
    · rintro ⟨⟨h, f₁⟩, nr⟩
      exact ⟨h, f₁, fun f₂ => nr ((rel w ((split w).mpr ⟨h, f₁⟩)).mpr f₂)⟩
  have ad : LeafOrBot (MLit Fd) (.tuple #[.integer kd, tag, fieldsTerm ld]) := Or.inr ⟨kd, _, _, rfl, okd⟩
  rcases htype with rfl | rfl | rfl
  · refine ⟨_, fun m hm => ?_, Or.inr (Or.inr (Or.inl ⟨_, .atom "bdd_bot", rfl, ad, fun _ => Or.inl rfl, fun h => by simp at h,
      sad, fun h => by simp at h, fun h => by simp at h, fun _ => rfl⟩))⟩
    rw [Elixir.Module.Types.Descr.«opt_map_leaf_one_key_difference/7».eq_def]
    simp only [runc m hm, rune m hm, runS, leafd, Lynx.Except.ok_bind]
    simp [boolAtom, isMember]
  · obtain ⟨ci, hci, runi, semi⟩ : ∃ c, Fd c ∧ (∀ m, K ≤ m → Elixir.Module.Types.Descr.«field_opt_intersection/3» (D m)
        (.tuple #[t₁, boolAtom o₁]) (.tuple #[t₂, boolAtom o₂]) (.map S) = .ok (.tuple #[c, boolAtom (o₁ && o₂)])) ∧
        ∀ x, FieldSem den (.tuple #[c, boolAtom (o₁ && o₂)]) x ↔
          FieldSem den (.tuple #[t₁, boolAtom o₁]) x ∧ FieldSem den (.tuple #[t₂, boolAtom o₂]) x := by
      obtain ⟨c, hc, run, sem⟩ := oi.opt_interU ht₁ ht₂
      refine ⟨c, hc, fun m hm => ?_, fieldSem_meet sem⟩
      simp only [Elixir.Module.Types.Descr.«field_opt_intersection/3», run m hm]
      cases o₁ <;> cases o₂ <;> simp [boolAtom, Lynx.Except.andAlso]
    obtain ⟨ei, runei, semei⟩ := field_empty1_valU ef (dE hci) (o₁ && o₂)
    cases ei
    · obtain ⟨ki, li, runSi, leafi, oki, semli⟩ := store_leaf ef dE (TagV.mono (fun _ h => inD h) g)
        (FieldsV.mono (fun _ h => inD h) sl) a (d := .tuple #[ci, boolAtom (o₁ && o₂)]) ⟨ci, _, rfl, hci⟩
      refine ⟨_, fun m hm => ?_, Or.inr (Or.inr (Or.inl ⟨_, _, rfl, ad, fun _ => Or.inr ⟨ki, _, _, rfl, oki⟩,
        fun h => by simp at h, sad, fun _ ρ hρ => ?_, fun h => by simp at h, fun h => by simp at h⟩))⟩
      · rw [Elixir.Module.Types.Descr.«opt_map_leaf_one_key_difference/7».eq_def]
        simp only [runc m hm, rune m hm, runS, leafd, runi m hm, runei m hm, runSi, leafi, Lynx.Except.ok_bind]
        simp [boolAtom, isMember]
      · obtain ⟨w, rfl⟩ := hρ
        rw [eval_leaf]
        apply Bool.eq_iff_iff.mpr
        rw [semli, Bool.and_eq_true, v₁, split, semi]
        constructor
        · rintro ⟨h, f₁, f₂⟩
          exact ⟨⟨h, f₁⟩, (rel w ((split w).mpr ⟨h, f₁⟩)).mpr f₂⟩
        · rintro ⟨⟨h, f₁⟩, r⟩
          exact ⟨h, f₁, (rel w ((split w).mpr ⟨h, f₁⟩)).mp r⟩
    · refine ⟨_, fun m hm => ?_, Or.inr (Or.inr (Or.inl ⟨_, .atom "bdd_bot", rfl, ad, fun _ => Or.inl rfl,
        fun h => by simp at h, sad, fun _ ρ hρ => ?_, fun h => by simp at h, fun h => by simp at h⟩))⟩
      · rw [Elixir.Module.Types.Descr.«opt_map_leaf_one_key_difference/7».eq_def]
        simp only [runc m hm, rune m hm, runS, leafd, runi m hm, runei m hm, Lynx.Except.ok_bind]
        simp [boolAtom, isMember]
      · obtain ⟨w, rfl⟩ := hρ
        symm
        apply Bool.eq_false_iff.mpr
        intro h
        rw [Bool.and_eq_true, v₁] at h
        obtain ⟨h₁, h₂⟩ := h
        have f₁ := ((split w).mp h₁).2
        exact (semei.mp rfl) (w (.atom a)) ((semi (w (.atom a))).mpr ⟨f₁, (rel w h₁).mp h₂⟩)
  · obtain ⟨cu, hcu, runu, semu⟩ := field_opt_union_valUni (o₁ := o₁) (o₂ := o₂) rfl rfl ht₁ ht₂ S
      ou
    obtain ⟨ku, lu, runSu, leafu, oku, semlu⟩ := store_leaf ef uE (TagV.mono (fun _ h => inU h) g)
      (FieldsV.mono (fun _ h => inU h) sl) a (d := .tuple #[cu, boolAtom (o₁ || o₂)]) ⟨cu, _, rfl, hcu⟩
    refine ⟨_, fun m hm => ?_, Or.inr (Or.inr (Or.inl ⟨_, _, rfl, ad, fun h => absurd rfl h, fun _ => Or.inr ⟨ku, _, _, rfl, oku⟩,
      sad, fun h => by simp at h, fun _ ρ hρ => ?_, fun h => by simp at h⟩))⟩
    · rw [Elixir.Module.Types.Descr.«opt_map_leaf_one_key_difference/7».eq_def]
      simp only [runc m hm, rune m hm, runS, leafd, runu m hm, runSu, leafu, Lynx.Except.ok_bind]
      simp [boolAtom, isMember]
    · obtain ⟨w, rfl⟩ := hρ
      rw [eval_leaf]
      apply Bool.eq_iff_iff.mpr
      rw [semlu, Bool.or_eq_true, v₁, split, full rfl w, semu]
      constructor
      · rintro ⟨h, f₁ | f₂⟩
        · exact Or.inl ⟨h, f₁⟩
        · exact Or.inr ⟨h, f₂⟩
      · rintro (⟨h, f₁⟩ | ⟨h, f₂⟩)
        · exact ⟨h, Or.inl f₁⟩
        · exact ⟨h, Or.inr f₂⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

variable {nd : Term} {E Ein : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-! Optimized differences of map literals. -/

/-- `opt_map_difference_strategy/4` on literals of value maps, the same at every call depth from `K`. -/
theorem dstrat_valU (ef : OptBase E V den K) {t₁ t₂ : String} (g₁ : t₁ = "open" ∨ t₁ = "closed")
    (g₂ : t₂ = "open" ∨ t₂ = "closed") {l₁ l₂ : List (Term × Term)} (s₁ : FieldsV E l₁) (s₂ : FieldsV E l₂) :
    ∃ st, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«opt_map_difference_strategy/4» (D m) (fieldsTerm l₁) (fieldsTerm l₂) (.atom t₁)
      (.atom t₂) = .ok st) ∧ DRes E den t₁ t₂ st l₁ l₂ := by
  have walk := fun st inv => dwalkU ef t₁ t₂ g₁ g₂ _ l₁ l₂ [] [] st (Nat.le_refl _) (by simpa using s₁)
    (by simpa using s₂) (by simp) inv
  by_cases tc : t₁ = t₂ ∨ t₂ = "open"
  · obtain ⟨st, run, res⟩ := walk (.atom "all_equal") (Or.inl ⟨rfl, tc, fun s tag o => Iff.rfl⟩)
    refine ⟨st, fun m hm => ?_, by simpa using res⟩
    specialize run m hm
    rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/4».eq_def]
    rcases g₁ with rfl | rfl <;> rcases g₂ with rfl | rfl <;>
      simp_all [Erlang.erlang.«is_atom/1», Lynx.Except.andAlso, Lynx.Except.orElse, Erlang.erlang.«==/2»]
  · obtain ⟨st, run, res⟩ := walk (.atom "none") (Or.inr (Or.inr (Or.inr rfl)))
    refine ⟨st, fun m hm => ?_, by simpa using res⟩
    specialize run m hm
    rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/4».eq_def]
    rcases g₁ with rfl | rfl <;> rcases g₂ with rfl | rfl <;>
      simp_all [Erlang.erlang.«is_atom/1», Lynx.Except.andAlso, Lynx.Except.orElse, Erlang.erlang.«==/2»]

/-- `opt_map_difference_strategy/4` on literals of value maps. -/
theorem dstrat_val (ef : OptBase E V den K) {m : Nat} (hm : K ≤ m) {t₁ t₂ : String} (g₁ : t₁ = "open" ∨ t₁ = "closed")
    (g₂ : t₂ = "open" ∨ t₂ = "closed") {l₁ l₂ : List (Term × Term)} (s₁ : FieldsV E l₁) (s₂ : FieldsV E l₂) :
    ∃ st, Elixir.Module.Types.Descr.«opt_map_difference_strategy/4» (D m) (fieldsTerm l₁) (fieldsTerm l₂) (.atom t₁)
      (.atom t₂) = .ok st ∧ DRes E den t₁ t₂ st l₁ l₂ :=
  let ⟨st, run, h⟩ := dstrat_valU ef g₁ g₂ s₁ s₂; ⟨st, run m hm, h⟩

/-- The general clause of `opt_map_leaf_difference/4`, which the single-key clause does not take. -/
theorem leaf_diff_general {d : Dispatcher} {S type : Term} {k₁ k₂ : Int} {t₁ t₂ : Term}
    {l₁ l₂ : List (Term × Term)} {st r : Term}
    (h : t₂ = .atom "open" → (∃ key f, l₂ = [(key, f)]) → type = .atom "union")
    (hs : Elixir.Module.Types.Descr.«opt_map_difference_strategy/4» d (fieldsTerm l₁) (fieldsTerm l₂) t₁ t₂ = .ok st)
    (hr : st = .atom "disjoint" ∧ r = .atom "disjoint" ∨ st = .atom "left_subtype_of_right" ∧ r = .atom "subtype" ∨
      st = .atom "none" ∧ r = .atom "none" ∨ ∃ key v₁ v₂, st = .tuple #[.atom "one_key_difference", key, v₁, v₂] ∧
        Elixir.Module.Types.Descr.«opt_map_leaf_one_key_difference/7» d t₁ (fieldsTerm l₁) key v₁ v₂ type S =
          .ok r) :
    Elixir.Module.Types.Descr.«opt_map_leaf_difference/4» d (.tuple #[.integer k₁, t₁, fieldsTerm l₁])
      (.tuple #[.integer k₂, t₂, fieldsTerm l₂]) type S = .ok r := by
  rw [Elixir.Module.Types.Descr.«opt_map_leaf_difference/4».eq_def]
  split
  · rename_i heq₁ heq₂
    obtain ⟨-, e₂, e₃⟩ := tuple3_eq heq₂
    have hl : ∃ key f, l₂ = [(key, f)] := by
      cases l₂ with
      | nil => simp [fieldsTerm, Term.list] at e₃
      | cons x xs =>
        cases xs with
        | nil =>
          simp [fieldsTerm, Term.list] at e₃
          exact ⟨x.1, x.2, by obtain ⟨k, f⟩ := x; simp⟩
        | cons y ys => simp [fieldsTerm, Term.list] at e₃
    have hu := h e₂ hl
    subst hu
    rw [e₃, e₂] at hs
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨key, v₁, v₂, rfl, run⟩ <;>
      simp [Erlang.erlang.«/=/2», *]
  · rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨key, v₁, v₂, rfl, run⟩ <;> simp [*]

theorem lookup_fieldValue {l : List (Term × Term)} (sl : FieldsV E l) {s : String} {f : Term}
    (h : mapLookup l (.atom s) = some f) : FieldValue E f := by
  obtain ⟨e, me, -, fe⟩ := lookup_some_mem h
  rw [← fe]; exact (sl.1 e me).2

section
variable {Fin Fd Fu : Term → Prop} (ef : OptBase E V den K) (inD : ∀ {a}, Fin a → Fd a) (inU : ∀ {a}, Fin a → Fu a)
  (dE : ∀ {a}, Fd a → E a) (uE : ∀ {a}, Fu a → E a)
include ef inD inU dE uE

/-- `opt_map_leaf_difference/4` compares map literals soundly, with the fields of the answers in the classes of the
field operations' results. -/
theorem map_leaf_cmpU (fT : Fin (.atom "term")) (fN : Fin (.map [])) (a₁ a₂ type : Term)
    (S : List (Term × Term)) (od : OptDAt Fin Fin Fd V den K S) (oi : OptIAt Fin Fin Fd V den K S)
    (ou : OptUAt Fin Fin Fu V den K S) (ht : TypeOk type) (h₁ : MLit Fin a₁) (h₂ : MLit Fin a₂) :
    ∃ res, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«opt_map_leaf_difference/4» (D m) a₁ a₂ type (.map S) = .ok res) ∧
      CmpOkG (ValM E den) (MLit Fd) (MLit Fu) a₁ a₂ type res := by
  have iE : ∀ e, Fin e → E e := fun _ h => dE (inD h)
  obtain ⟨⟨k₁, t₁, l₁, rfl, g₁, s₁⟩, n₁, key₁⟩ := h₁
  obtain ⟨⟨k₂, t₂, l₂, rfl, g₂, s₂⟩, n₂, key₂⟩ := h₂
  have nt₁ : ¬(t₁ = .atom "open" ∧ l₁ = []) := fun ⟨a, b⟩ => n₁ ⟨_, by rw [a, b]; rfl⟩
  have v₁ := valM_leaf ef (k := k₁) (FieldsV.mono iE s₁) (TagV.mono iE g₁)
  have v₂ := valM_leaf ef (k := k₂) (FieldsV.mono iE s₂) (TagV.mono iE g₂)
  by_cases c1 : (t₂ = .atom "open" ∧ ∃ b f, l₂ = [(.atom b, f)]) ∧ type ≠ .atom "union"
  · obtain ⟨⟨rfl, b, f₂, rfl⟩, nu⟩ := c1
    obtain ⟨u₂, o₂, rfl, hu₂⟩ := (s₂.1 (.atom b, f₂) (by simp)).2
    have rel₂ : ∀ w, valM E den w (.tuple #[.integer k₂, .atom "open", fieldsTerm [(.atom b, .tuple #[u₂, boolAtom o₂])]]) =
        Bool.true ↔ FieldSem den (.tuple #[u₂, boolAtom o₂]) (w (.atom b)) := fun w => by rw [v₂, msem_one]
    have e2 : fieldsTerm [(Term.atom b, Term.tuple #[u₂, boolAtom o₂])] =
        .cons (.tuple #[.atom b, .tuple #[u₂, boolAtom o₂]]) .nil := rfl
    have tyc : type = .atom "none" ∨ type = .atom "intersection" := by
      rcases ht with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h nu
    have fnd := find_val b s₁
    cases hl : mapLookup l₁ (.atom b) with
    | none =>
      rw [hl] at fnd
      rcases g₁ with rfl | rfl | ⟨dl, rfl, dv⟩
      · have nn : fieldsTerm l₁ ≠ .nil := fun e => nt₁ ⟨rfl, fieldsTerm_eq_nil.mp e⟩
        refine ⟨.atom "none", fun m hm => ?_, Or.inr (Or.inr (Or.inr rfl))⟩
        rw [Elixir.Module.Types.Descr.«opt_map_leaf_difference/4».eq_def]
        simp only [e2]
        rcases tyc with rfl | rfl <;>
          simp [Erlang.erlang.«/=/2», fnd, Erlang.erlang.«==/2», Lynx.Except.andAlso,
            Erlang.erlang.«not/1», nn, Elixir.Module.Types.Descr.«map_key_tag_to_field/1»]
      · have absent : ∀ w, MSem den (.atom "closed") l₁ w → w (.atom b) = Option.none := fun w h => by
          rcases (fsem_none hl (w (.atom b))).mp (h b) with c | e
          · exact absurd c (by decide)
          · exact e
        cases o₂
        · refine ⟨.atom "disjoint", fun m hm => ?_, Or.inl ⟨rfl, fun ρ ⟨w, e⟩ => ?_⟩⟩
          · rw [Elixir.Module.Types.Descr.«opt_map_leaf_difference/4».eq_def]
            simp only [e2]
            rcases tyc with rfl | rfl <;>
              simp [Erlang.erlang.«/=/2», fnd, Erlang.erlang.«==/2», Lynx.Except.andAlso,
                Erlang.erlang.«not/1», Elixir.Module.Types.Descr.«map_key_tag_to_field/1», boolAtom, isMember]
          · subst e
            apply Bool.eq_false_iff.mpr
            intro h
            rw [Bool.and_eq_true, v₁, rel₂] at h
            rw [absent w h.1, fieldSem_mk] at h
            simp at h
        · refine ⟨.atom "subtype", fun m hm => ?_, Or.inr (Or.inl ⟨rfl, fun ρ ⟨w, e⟩ h => ?_⟩)⟩
          · rw [Elixir.Module.Types.Descr.«opt_map_leaf_difference/4».eq_def]
            simp only [e2]
            rcases tyc with rfl | rfl <;>
              simp [Erlang.erlang.«/=/2», fnd, Erlang.erlang.«==/2», Lynx.Except.andAlso,
                Erlang.erlang.«not/1», Elixir.Module.Types.Descr.«map_key_tag_to_field/1», boolAtom, isMember]
          · subst e
            rw [v₁] at h
            rw [rel₂, absent w h, fieldSem_mk]
            simp
      · -- the default field of the domains at the key meets the field of the negated literal
        have gd : TagV Fin (fieldsTerm dl) := Or.inr (Or.inr ⟨dl, rfl, dv⟩)
        have hu₁ := tagType_valueP fT fN gd "atom"
        have split := msem_split_absent ef (TagV.mono iE gd) hl
        obtain ⟨bd, rund, soundd⟩ := field_disj_boolU ef (f₁ := tagField (fieldsTerm dl))
          ⟨_, Bool.true, rfl, iE _ hu₁⟩ ⟨u₂, o₂, rfl, iE _ hu₂⟩
        have ne : ∀ s, Erlang.erlang.«==/2» (fieldsTerm dl) (.atom s) = .ok (.atom "false") := fun s => by
          simp [Erlang.erlang.«==/2», fieldsTerm_ne_atom, Term.false]
        cases bd
        · obtain ⟨res, run, cmp⟩ := one_key_valU ef inD inU dE uE gd s₁ (k₁ := k₁) (o₁ := Bool.true)
            (.tuple #[.integer k₂, .atom "open", fieldsTerm [(.atom b, .tuple #[u₂, boolAtom o₂])]]) hu₁ hu₂ split
            type S od oi ou (by rcases tyc with h | h <;> simp [h]) (fun w _ => rel₂ w) (fun h => absurd h nu)
          refine ⟨res, fun m hm => ?_, cmp⟩
          specialize run m hm
          rw [Elixir.Module.Types.Descr.«opt_map_leaf_difference/4».eq_def]
          simp only [e2]
          simp [tagField, boolAtom] at run rund
          rcases tyc with rfl | rfl <;>
            simp [Erlang.erlang.«/=/2», fnd, ne, Lynx.Except.andAlso, key_tag_field gd, tagField,
              rund m hm, boolAtom, run]
        · refine ⟨.atom "disjoint", fun m hm => ?_, Or.inl ⟨rfl, fun ρ ⟨w, e⟩ => ?_⟩⟩
          · rw [Elixir.Module.Types.Descr.«opt_map_leaf_difference/4».eq_def]
            simp only [e2]
            simp [tagField, boolAtom] at rund
            rcases tyc with rfl | rfl <;>
              simp [Erlang.erlang.«/=/2», fnd, ne, Lynx.Except.andAlso, key_tag_field gd, tagField,
                rund m hm, boolAtom]
          · subst e
            apply Bool.eq_false_iff.mpr
            intro h
            rw [Bool.and_eq_true, v₁, rel₂, split] at h
            exact soundd rfl _ h.1.2 h.2
    | some f₁ =>
      rw [hl] at fnd
      obtain ⟨u₁, o₁, ef₁, hu₁⟩ := lookup_fieldValue s₁ hl
      subst ef₁
      obtain ⟨bd, rund, soundd⟩ := field_disj_boolU ef ⟨u₁, o₁, rfl, iE _ hu₁⟩ ⟨u₂, o₂, rfl, iE _ hu₂⟩
      cases bd
      · obtain ⟨res, run, cmp⟩ := one_key_valU ef inD inU dE uE g₁ s₁ (k₁ := k₁)
          (.tuple #[.integer k₂, .atom "open", fieldsTerm [(.atom b, .tuple #[u₂, boolAtom o₂])]]) hu₁ hu₂
          (msem_split hl) type S od oi ou
          (by rcases tyc with h | h <;> simp [h]) (fun w _ => rel₂ w) (fun h => absurd h nu)
        refine ⟨res, fun m hm => ?_, cmp⟩
        specialize run m hm
        rw [Elixir.Module.Types.Descr.«opt_map_leaf_difference/4».eq_def]
        simp only [e2]
        simp only [boolAtom] at run rund
        rcases g₁ with rfl | rfl | ⟨dl, rfl, -⟩ <;> rcases tyc with rfl | rfl <;>
          simp [Erlang.erlang.«/=/2», fnd, Erlang.erlang.«==/2», Lynx.Except.andAlso,
            Erlang.erlang.«not/1», rund m hm, boolAtom, run, fieldsTerm_ne_atom]
      · refine ⟨.atom "disjoint", fun m hm => ?_, Or.inl ⟨rfl, fun ρ ⟨w, e⟩ => ?_⟩⟩
        · rw [Elixir.Module.Types.Descr.«opt_map_leaf_difference/4».eq_def]
          simp only [e2]
          simp only [boolAtom] at rund
          rcases g₁ with rfl | rfl | ⟨dl, rfl, -⟩ <;> rcases tyc with rfl | rfl <;>
            simp [Erlang.erlang.«/=/2», fnd, Erlang.erlang.«==/2», Lynx.Except.andAlso,
              Erlang.erlang.«not/1», rund m hm, boolAtom, fieldsTerm_ne_atom]
        · subst e
          apply Bool.eq_false_iff.mpr
          intro h
          rw [Bool.and_eq_true, v₁, rel₂, msem_split hl] at h
          exact soundd rfl _ h.1.2 h.2
  · have h : t₂ = .atom "open" → (∃ key f, l₂ = [(key, f)]) → type = .atom "union" := by
      rintro ho ⟨key, f, rfl⟩
      obtain ⟨b, rfl⟩ := (s₂.1 (key, f) (by simp)).1
      exact Classical.byContradiction fun nu => c1 ⟨⟨ho, b, f, rfl⟩, nu⟩
    -- literals with domains have no strategy
    by_cases atoms : ¬∃ x₁ x₂ : String, t₁ = .atom x₁ ∧ t₂ = .atom x₂
    · have hs : ∀ m, K ≤ m → Elixir.Module.Types.Descr.«opt_map_difference_strategy/4» (D m) (fieldsTerm l₁) (fieldsTerm l₂) t₁ t₂ =
          .ok (.atom "none") := by
        intro m _
        rw [Elixir.Module.Types.Descr.«opt_map_difference_strategy/4».eq_def]
        simp [atoms_guard g₁ g₂ atoms]
      exact ⟨_, fun m hm => leaf_diff_general h (hs m hm) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), Or.inr (Or.inr (Or.inr rfl))⟩
    obtain ⟨t₁, t₂, rfl, rfl⟩ := Classical.not_not.mp atoms
    have g₁' := g₁.of_atom
    have g₂' := g₂.of_atom
    obtain ⟨st, hs, dres⟩ := dstrat_valU ef g₁' g₂' (FieldsV.mono iE s₁) (FieldsV.mono iE s₂)
    rcases dres with ⟨rfl, s, hd⟩ | ⟨a, p₁, p₂, rfl, et, -, -, la₁, la₂, eqv⟩ | ⟨rfl, sub⟩ | rfl
    · refine ⟨_, fun m hm => leaf_diff_general h (hs m hm) (Or.inl ⟨rfl, rfl⟩), Or.inl ⟨rfl, fun ρ ⟨w, e⟩ => ?_⟩⟩
      subst e
      apply Bool.eq_false_iff.mpr
      intro hh
      rw [Bool.and_eq_true, v₁, v₂] at hh
      exact hd (w (.atom s)) (hh.1 s) (hh.2 s)
    · obtain ⟨u₁, o₁, rfl, hu₁⟩ := lookup_fieldValue s₁ la₁
      obtain ⟨u₂, o₂, rfl, hu₂⟩ := lookup_fieldValue s₂ la₂
      subst et
      have full : ∀ w, valM E den w (.tuple #[.integer k₂, .atom t₁, fieldsTerm l₂]) = Bool.true ↔
          MSemExcept den (.atom t₁) l₁ a w ∧ FieldSem den (.tuple #[u₂, boolAtom o₂]) (w (.atom a)) := by
        intro w
        rw [v₂, msem_split la₂]
        constructor
        · rintro ⟨⟨hs', hd⟩, ha⟩; exact ⟨⟨fun s ne => (eqv s ne t₁ (w (.atom s))).mpr (hs' s ne), hd⟩, ha⟩
        · rintro ⟨⟨hs', hd⟩, ha⟩; exact ⟨⟨fun s ne => (eqv s ne t₁ (w (.atom s))).mp (hs' s ne), hd⟩, ha⟩
      obtain ⟨res, run, cmp⟩ := one_key_valU ef inD inU dE uE g₁ s₁ (k₁ := k₁) _ hu₁ hu₂ (msem_split la₁) type S
        od oi ou ht (fun w hw => by rw [full w, msem_split la₁] at *; exact ⟨fun h => h.2, fun h => ⟨hw.1, h⟩⟩)
        (fun _ => full)
      exact ⟨res, fun m hm => leaf_diff_general h (hs m hm) (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, run m hm⟩))), cmp⟩
    · refine ⟨_, fun m hm => leaf_diff_general h (hs m hm) (Or.inr (Or.inl ⟨rfl, rfl⟩)), Or.inr (Or.inl ⟨rfl, fun ρ ⟨w, e⟩ hh => ?_⟩)⟩
      subst e
      rw [v₁] at hh
      rw [v₂]
      obtain ⟨v₀⟩ := ef.inhabited
      exact msem_of_atoms v₀ (fun s o => sub s o) hh
    · exact ⟨_, fun m hm => leaf_diff_general h (hs m hm) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), Or.inr (Or.inr (Or.inr rfl))⟩

end

theorem opt_map_seen {d : Dispatcher} {x y S : Term} (nx : ∀ k, x ≠ .tuple #[k, .atom "open", .nil])
    (ny : ∀ k, y ≠ .tuple #[k, .atom "open", .nil]) (ne : ∀ a b c, x = .tuple #[a, b, c] → compareExact (fuel y x) y x ≠ .eq)
    (hs : Elixir.Module.Types.Descr.«opt_bdd_seen/4» S (.atom "map_difference") x y = .ok (.atom "seen")) :
    Elixir.Module.Types.Descr.«opt_map_difference/3» d x y S = Elixir.Module.Types.Descr.«map_difference/2» x y := by
  rw [Elixir.Module.Types.Descr.«opt_map_difference/3».eq_def]
  split
  · exact absurd rfl (ny _)
  simp only [leaf_guard]
  split
  · rw [ite_eq_right (ne _ _ _ rfl)]
    split
    · exfalso; simp_all
    · exfalso; simp_all
    · simp [hs]
  · split
    · exact absurd rfl (nx _)
    · exact absurd rfl (nx _)
    · simp [hs]

theorem opt_map_ok {d : Dispatcher} {x y S S' : Term} (nx : ∀ k, x ≠ .tuple #[k, .atom "open", .nil])
    (ny : ∀ k, y ≠ .tuple #[k, .atom "open", .nil]) (ne : ∀ a b c, x = .tuple #[a, b, c] → compareExact (fuel y x) y x ≠ .eq)
    (hs : Elixir.Module.Types.Descr.«opt_bdd_seen/4» S (.atom "map_difference") x y = .ok (.tuple #[.atom "ok", S'])) :
    Elixir.Module.Types.Descr.«opt_map_difference/3» d x y S = Elixir.Module.Types.Descr.«bdd_difference/3» d x y
      (.function false "Elixir.Module.Types.Descr" "-opt_map_difference/3-fun-0-" 3 #[S']) := by
  rw [Elixir.Module.Types.Descr.«opt_map_difference/3».eq_def]
  split
  · exact absurd rfl (ny _)
  simp only [leaf_guard]
  split
  · rw [ite_eq_right (ne _ _ _ rfl)]
    split
    · exfalso; simp_all
    · exfalso; simp_all
    · simp [hs]
  · split
    · exact absurd rfl (nx _)
    · exact absurd rfl (nx _)
    · simp [hs]

theorem opt_map_diff_same {d : Dispatcher} {S k a b y : Term} (ny : ∀ k, y ≠ .tuple #[k, .atom "open", .nil])
    (e : compareExact (fuel y (.tuple #[k, a, b])) y (.tuple #[k, a, b]) = .eq) :
    Elixir.Module.Types.Descr.«opt_map_difference/3» d (.tuple #[k, a, b]) y S = .ok (.atom "bdd_bot") := by
  rw [Elixir.Module.Types.Descr.«opt_map_difference/3».eq_def]
  split
  · exact absurd rfl (ny _)
  simp only [leaf_guard]
  rw [ite_eq_left (by simpa using e)]
  rfl

/-- Optimized differences of map types hold the maps of the first and not the second. -/
theorem opt_map_diff_valU (ef : OptBase E V den K) (inc : ∀ {a}, Ein a → E a) {x y : Term}
    (fx : MField Ein x) (fy : MField Ein y) (S : List (Term × Term))
    (oe : OptSeen (OptAt E E E V den K) S "map_difference" (MField Ein) (MField Ein)) :
    ∃ w, (∀ n, K ≤ n → Elixir.Module.Types.Descr.«opt_map_difference/3» (D (n + 1)) x y (.map S) = .ok w) ∧
      (kept (.atom "map", w) = Bool.true → MField E w ∧ ∀ v, denMF E den w v = (denMF E den x v && !denMF E den y v)) ∧
      (kept (.atom "map", w) = Bool.false → ∀ v, (denMF E den x v && !denMF E den y v) = Bool.false) := by
  rcases fy with ⟨k, rfl⟩ | wy
  · exact ⟨.atom "bdd_bot", fun n _ => by unfold Elixir.Module.Types.Descr.«opt_map_difference/3»; rfl,
      fun kw => by simp [kept] at kw, fun _ v => by rw [denMF_top]; simp⟩
  rcases fx with ⟨k₀, rfl⟩ | wx
  · obtain ⟨w, run, k, d, -⟩ := map_neg_valKU ef inc id k₀ (Or.inr wy) S
      (oe.mono fun _ oa => oa.toD.restrict (fun h => by subst h; exact ef.term) inc id (Nat.le_refl _))
    exact ⟨w, fun n _ => run (n + 1) (by omega), fun kw => ⟨(k kw).1, fun v => by rw [(k kw).2 v, denMF_top]; simp⟩,
      fun kw v => by rw [d kw v]; simp⟩
  have wxV : Bdd (MLit E) x := wx.mono fun _ => MLit.mono fun _ => inc
  have wyV : Bdd (MLit E) y := wy.mono fun _ => MLit.mono fun _ => inc
  have nx := not_top_of_ok wxV mlit_not
  have ny := not_top_of_ok wyV mlit_not
  by_cases same : ∃ a b c, x = .tuple #[a, b, c] ∧ compareExact (fuel y x) y x = .eq
  · obtain ⟨a, b, c, rfl, e⟩ := same
    exact ⟨_, fun n _ => opt_map_diff_same ny e, fun kw => by simp [kept] at kw, fun _ v => by
      rw [denMF_exact (Or.inr wxV) (Or.inr wyV) e, Bool.and_not_self]⟩
  have ne : ∀ a b c, x = .tuple #[a, b, c] → compareExact (fuel y x) y x ≠ .eq := fun a b c ex e => same ⟨a, b, c, ex, e⟩
  rcases opt_bdd_seen_map S (.atom "map_difference") x y with seen | ⟨S', ok⟩
  · obtain ⟨w, run, fw, sem⟩ := map_diff_val (Or.inr wxV) (Or.inr wyV)
    refine ⟨w, fun n _ => by rw [opt_map_seen nx ny ne seen, run], fun _ => ⟨fw, sem⟩, fun kw v => ?_⟩
    rw [← sem v]
    rcases fw with ⟨k', rfl⟩ | ww
    · simp [kept] at kw
    · rw [denMF_bdd ww]; exact drop_bdd ww kw _
  · obtain ⟨r, hr, okr, semr⟩ := diff3_okF valM_respM (I := fun n => K ≤ n) (ds := fun n => D (n + 1))
      (cmp := .function false "Elixir.Module.Types.Descr" "-opt_map_difference/3-fun-0-" 3 #[.map S'])
      (fun a₁ a₂ type ht h₁ h₂ => by
        have oa := oe _ _ S' (Or.inr wx) (Or.inr wy) ok
        obtain ⟨res, run, cmp⟩ := map_leaf_cmpU ef id id id id ef.mopsE.term ef.mopsE.none a₁ a₂ type S' oa.toD oa.toI
          oa.toU ht h₁ h₂
        refine ⟨res, fun n hn => ?_, cmp.toOk⟩
        rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_map_difference/3-fun-0-/3».pure]
        simpa [Elixir.Module.Types.Descr.«-opt_map_difference/3-fun-0-/4»] using run n hn)
      _ y wyV (fun _ h => h) x wxV
    have sem : ∀ v, denMF E den r v = (denMF E den x v && !denMF E den y v) := fun v => by
      rw [denMF_bdd okr, denMF_bdd wxV, denMF_bdd wyV, semr _ ⟨v, rfl⟩]
    refine ⟨r, fun n hn => by rw [opt_map_ok nx ny ne ok, hr n hn], fun _ => ⟨Or.inr okr, sem⟩, fun kw v => ?_⟩
    rw [← sem v, denMF_bdd okr]; exact drop_bdd okr kw _

/-- Optimized differences of map types hold the maps of the first and not the second. -/
theorem opt_map_diff_val (ef : OptBase E V den K) (inc : ∀ {a}, Ein a → E a) {n : Nat} (hn : K ≤ n) {x y : Term}
    (fx : MField Ein x) (fy : MField Ein y) (S : List (Term × Term))
    (oe : OptSeen (OptAt E E E V den K) S "map_difference" (MField Ein) (MField Ein)) :
    ∃ w, Elixir.Module.Types.Descr.«opt_map_difference/3» (D (n + 1)) x y (.map S) = .ok w ∧
      (kept (.atom "map", w) = Bool.true → MField E w ∧ ∀ v, denMF E den w v = (denMF E den x v && !denMF E den y v)) ∧
      (kept (.atom "map", w) = Bool.false → ∀ v, (denMF E den x v && !denMF E den y v) = Bool.false) :=
  let ⟨w, run, rest⟩ := opt_map_diff_valU ef inc fx fy S oe; ⟨w, run n hn, rest⟩

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Map lines found empty have no maps outside their negations: the soundness of map emptiness. -/

variable {E : Term → Prop} {K : Nat} {V : Type} {den : Term → V → Prop} {Safe : List (Term × Term) → Prop}

/-- Maps of a line with another field at a key, when they have a value of that field there. -/
theorem msem_swap {tag : Term} {a : String} {A B : List (Term × Term)} (_fresh : mapLookup A (.atom a) = Option.none)
    {f f' : Term} {w : MW V} (hw : MSem den tag (A ++ (Term.atom a, f) :: B) w) (h : FieldSem den f' (w (.atom a))) :
    MSem den tag (A ++ (Term.atom a, f') :: B) w := by
  refine hw.of_atoms fun s hs => ?_
  unfold FSem at hs ⊢
  rw [lookup_append] at hs ⊢
  cases e : mapLookup A (.atom s) with
  | some x => simpa [e] using hs
  | none =>
    rw [e] at hs
    simp only [Option.none_or] at hs ⊢
    rw [lookup_cons_atom] at hs ⊢
    by_cases as : a = s
    · subst as; simpa using h
    · simpa [as] using hs

/-- One aligned field of `map_line_meet_empty?/5`, read from a `true` answer: a map of the line holds the field minus
the negated one, and is covered by the other negations, or holds a field within both, and the walk carries on. -/
theorem meet_step_sound (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {m : Nat}
    (hm : K ≤ m) {S : List (Term × Term)} (hS : Safe S) (tag : Term) (negs : List Term)
    (a : String) (f₁ f₂ : Term) (h₁ : FieldValue E f₁) (h₂ : FieldValue E f₂) (t₁ acc : List (Term × Term))
    (es : List Entry)
    (sorted : FieldsV E (acc.reverse ++ (Term.atom a, f₁) :: t₁)) (fresh : mapLookup acc.reverse (Term.atom a) = Option.none)
    (lineT : ∀ l, FieldsV E l → ∃ b : Bool, Elixir.Module.Types.Descr.«map_line_negs_empty?/4» (D m) tag (fieldsTerm l)
      (Term.list negs) (.map S) = .ok (boolAtom b))
    (lineS : ∀ l, FieldsV E l → Elixir.Module.Types.Descr.«map_line_negs_empty?/4» (D m) tag (fieldsTerm l) (Term.list negs)
      (.map S) = .ok (.atom "true") → ∀ w, MSem den tag l w → CovM den negs w)
    {Goal : (MW V) → Prop}
    (rec : ∀ f, FieldValue E f → (∀ o, FieldSem den f o → FieldSem den f₁ o ∧ FieldSem den f₂ o) →
      Elixir.Module.Types.Descr.«map_line_meet_empty?/5» (D m) (entriesTerm es) tag
        (fieldsTerm ((.atom a, f) :: acc)) (Term.list negs) (.map S) = .ok (.atom "true") →
      ∀ w, MSem den tag (acc.reverse ++ (Term.atom a, f) :: t₁) w → Goal w ∨ CovM den negs w)
    (run : Elixir.Module.Types.Descr.«map_line_meet_empty?/5» (D m) (entriesTerm ((.atom a, f₁, some f₂, t₁) :: es))
      tag (fieldsTerm acc) (Term.list negs) (.map S) = .ok (.atom "true")) :
    ∀ w, MSem den tag (acc.reverse ++ (Term.atom a, f₁) :: t₁) w → Goal w ∨ CovM den negs w := by
  obtain ⟨ty, o₁, rfl, hty⟩ := h₁
  obtain ⟨nt, o₂, rfl, hnt⟩ := h₂
  obtain ⟨meet, lmeet, hmeet⟩ := ops.inter hty hnt
  obtain ⟨diff, ldiff, hdiff⟩ := dops.diff hty hnt
  obtain ⟨bd, ed⟩ := field_empty_total ops S ldiff (o₁ && !o₂)
  have semMeet := fieldSem_meet (t := meet) (esem.inter hty hnt hm (hmeet m hm)) (o₁ := o₁) (o₂ := o₂)
  have semDiff := fieldSem_diff (t := diff) (esem.diff hty hnt hm (hdiff m hm)) (o₁ := o₁) (o₂ := o₂)
  have emptyDiff : bd = Bool.true → _ := fun h => by subst h; exact field_empty_sound esem ldiff hS hm (ed m hm)
  have flag : Lynx.Except.andAlso (pure (boolAtom o₁)) (Erlang.erlang.«not/1» (boolAtom o₂)) Bool.true =
      .ok (boolAtom (o₁ && !o₂)) := by
    cases o₁ <;> cases o₂ <;> simp [boolAtom, Lynx.Except.andAlso, Erlang.erlang.«not/1»]
  have both : Lynx.Except.andAlso (pure (boolAtom o₁)) (pure (boolAtom o₂)) Bool.true =
      .ok (boolAtom (o₁ && o₂)) := by
    cases o₁ <;> cases o₂ <;> simp [boolAtom, Lynx.Except.andAlso]
  have rev := reverse_fields acc ((.atom a, .tuple #[diff, boolAtom (o₁ && !o₂)]) :: t₁)
  simp only [fieldsTerm_cons] at rev
  have atA : ∀ w f, MSem den tag (acc.reverse ++ (Term.atom a, f) :: t₁) w → FieldSem den f (w (.atom a)) := by
    intro w f hw
    have := hw a
    unfold FSem at this
    rw [lookup_append, fresh] at this
    simpa [lookup_cons_atom] using this
  rw [entriesTerm_cons, Elixir.Module.Types.Descr.«map_line_meet_empty?/5».eq_def] at run
  simp only [entryTerm, Option.getD] at run
  rw [flag] at run
  simp only [Lynx.Except.ok_bind, hdiff m hm, ed m hm] at run
  intro w hw
  have wa := atA w _ hw
  cases bd
  · obtain ⟨bl, hl⟩ := lineT _ (fieldsV_mid sorted ⟨diff, o₁ && !o₂, rfl, ldiff⟩)
    simp only [rev, Lynx.Except.ok_bind, hl] at run
    cases bl
    · simp [boolAtom, isMember] at run
    rw [both] at run
    have recRun : Elixir.Module.Types.Descr.«map_line_meet_empty?/5» (D m) (entriesTerm es) tag
        (fieldsTerm ((.atom a, .tuple #[meet, boolAtom (o₁ && o₂)]) :: acc)) (Term.list negs) (.map S) =
          .ok (.atom "true") := by
      simp only [fieldsTerm_cons]
      simpa [boolAtom, isMember, hmeet m hm] using run
    by_cases f₂a : FieldSem den (.tuple #[nt, boolAtom o₂]) (w (.atom a))
    · exact rec _ ⟨meet, _, rfl, lmeet⟩ (fun o h => (semMeet o).mp h) recRun w
        (msem_swap fresh hw ((semMeet (w (.atom a))).mpr ⟨wa, f₂a⟩))
    · exact Or.inr (lineS _ (fieldsV_mid sorted ⟨diff, o₁ && !o₂, rfl, ldiff⟩) (by simpa [boolAtom] using hl) w
        (msem_swap fresh hw ((semDiff (w (.atom a))).mpr ⟨wa, f₂a⟩)))
  · have sub : ∀ o, FieldSem den (.tuple #[ty, boolAtom o₁]) o → FieldSem den (.tuple #[nt, boolAtom o₂]) o :=
      fun o h => Classical.byContradiction fun nf => (emptyDiff rfl) o ((semDiff o).mpr ⟨h, nf⟩)
    have recRun : Elixir.Module.Types.Descr.«map_line_meet_empty?/5» (D m) (entriesTerm es) tag
        (fieldsTerm ((.atom a, .tuple #[ty, boolAtom o₁]) :: acc)) (Term.list negs) (.map S) = .ok (.atom "true") := by
      simp only [fieldsTerm_cons]
      simpa [boolAtom, isMember] using run
    exact rec _ ⟨ty, o₁, rfl, hty⟩ (fun o h => ⟨h, sub o h⟩) recRun w hw

theorem fsem_lookup {tag : Term} {l : List (Term × Term)} {s : String} {f : Term}
    (h : mapLookup l (.atom s) = some f) (o : Option V) : FSem den tag l s o ↔ FieldSem den f o := by
  simp only [FSem, h]

theorem fsem_default (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {tag : Term}
    (g : TagV E tag) {l : List (Term × Term)} {s : String} (h : mapLookup l (.atom s) = Option.none) (o : Option V) :
    FSem den tag l s o ↔ FieldSem den (tagField tag) o := by
  rw [fieldSem_tagV ops dops esem g]; simp only [FSem, h]

/-- One key of a field walk, read from a `true` answer: a map of the line outside the remaining negations holds
the negated field at the key. -/
theorem recur_sound (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {m : Nat}
    (hm : K + 1 ≤ m) {S : List (Term × Term)} (hS : Safe S) {tag : Term} {negs : List Term}
    {fields : List (Term × Term)} (sf : FieldsV E fields)
    (lineS : ∀ l, FieldsV E l → Elixir.Module.Types.Descr.«map_line_negs_empty?/4» (D m) tag (fieldsTerm l) (Term.list negs)
      (.map S) = .ok (.atom "true") → ∀ w, MSem den tag l w → CovM den negs w)
    (a : String) {f₁ f₂ : Term} (h₁ : FieldValue E f₁) (h₂ : FieldValue E f₂) {w : MW V}
    (hw : MSemExcept den tag fields a w) (wa : FieldSem den f₁ (w (.atom a))) (nc : ¬CovM den negs w)
    (run : Elixir.Module.Types.Descr.«map_line_fields_empty_recur?/7» (D m) (.atom a) f₁ f₂ tag (fieldsTerm fields)
      (Term.list negs) (.map S) = .ok (.atom "true")) :
    FieldSem den f₂ (w (.atom a)) := by
  obtain ⟨t₁, o₁, rfl, ht₁⟩ := h₁
  obtain ⟨t₂, o₂, rfl, ht₂⟩ := h₂
  have hm2 : K ≤ m := by omega
  obtain ⟨diff, ldiff, hdiff⟩ := dops.diff ht₁ ht₂
  obtain ⟨bd, ed⟩ := field_empty_total ops S ldiff (o₁ && !o₂)
  have semDiff := fieldSem_diff (t := diff) (esem.diff ht₁ ht₂ hm2 (hdiff m hm2)) (o₁ := o₁) (o₂ := o₂)
  have emptyDiff : bd = Bool.true → _ := fun h => by subst h; exact field_empty_sound esem ldiff hS hm2 (ed m hm2)
  obtain ⟨l', runS, sl', -, look⟩ := store_val a ⟨diff, _, rfl, ldiff⟩ sf
  refine Classical.byContradiction fun nf => ?_
  have wd := (semDiff (w (.atom a))).mpr ⟨wa, nf⟩
  cases bd
  · have flag : Lynx.Except.andAlso (pure (boolAtom o₁)) (Erlang.erlang.«not/1» (boolAtom o₂)) Bool.true =
        .ok (boolAtom (o₁ && !o₂)) := by
      cases o₁ <;> cases o₂ <;> simp [boolAtom, Lynx.Except.andAlso, Erlang.erlang.«not/1»]
    have e := ed m hm2
    have cover := fun r => nc (lineS l' sl' r w ((msem_store look w).mpr ⟨hw, wd⟩))
    generalize (o₁ && !o₂) = od at e runS flag
    rw [Elixir.Module.Types.Descr.«map_line_fields_empty_recur?/7».eq_def] at run
    simp only [hdiff m hm2, flag] at run
    simp [e, runS] at run
    exact cover run
  · exact (emptyDiff rfl) _ wd

/-- The fields left on the positive side of a field walk, read from a `true` answer. -/
theorem pos_sound (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {m : Nat}
    (hm : K + 1 ≤ m) {S : List (Term × Term)} (hS : Safe S) {tag ntag : Term} (gn : TagV E ntag) {negs : List Term}
    {fields : List (Term × Term)} (sf : FieldsV E fields)
    (lineS : ∀ l, FieldsV E l → Elixir.Module.Types.Descr.«map_line_negs_empty?/4» (D m) tag (fieldsTerm l) (Term.list negs)
      (.map S) = .ok (.atom "true") → ∀ w, MSem den tag l w → CovM den negs w)
    {nfields : List (Term × Term)} {w : MW V} (hw : MSem den tag fields w) (nc : ¬CovM den negs w) :
    ∀ (l P : List (Term × Term)), fields = P ++ l →
      (∀ e ∈ l, ∀ s : String, e.1 = .atom s → mapLookup nfields (.atom s) = Option.none) →
      Elixir.Module.Types.Descr.«map_line_fields_pos_empty?/6» (D m) (fieldsTerm l) (tagField ntag) tag
        (fieldsTerm fields) (Term.list negs) (.map S) = .ok (.atom "true") →
      ∀ e ∈ l, ∀ s : String, e.1 = .atom s → FSem den ntag nfields s (w (.atom s)) := by
  intro l
  induction l with
  | nil => intro _ _ _ _ e me; simp at me
  | cons x t ih =>
    intro P hP fresh run e me s es
    obtain ⟨k, f⟩ := x
    rw [Elixir.Module.Types.Descr.«map_line_fields_pos_empty?/6».eq_def] at run
    simp only [fieldsTerm_cons, Lynx.Except.andAlso_eq_true] at run
    have mem : (k, f) ∈ fields := by rw [hP]; simp
    obtain ⟨a, rfl⟩ := (sf.1 _ mem).1
    rcases List.mem_cons.mp me with rfl | me
    · simp only [Term.atom.injEq] at es
      subst es
      have wa := (fsem_lookup (lookup_of_mem sf mem rfl) _).mp (hw a)
      exact (fsem_default ops dops esem gn (fresh _ List.mem_cons_self _ rfl) _).mpr
        (recur_sound ops dops esem hm hS sf lineS a (sf.1 _ mem).2 (tagFieldV_value ops gn) ⟨fun s _ => hw s, hw.doms⟩
          wa nc run.1)
    · exact ih (P ++ [(Term.atom a, f)]) (by rw [hP]; simp) (fun e me => fresh e (List.mem_cons_of_mem _ me)) run.2 e me s es

/-- The fields left on the negative side of a field walk, read from a `true` answer. -/
theorem neg_sound (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {m : Nat}
    (hm : K + 1 ≤ m) {S : List (Term × Term)} (hS : Safe S) {tag ntag : Term} (gt : TagV E tag) {negs : List Term}
    {fields : List (Term × Term)} (sf : FieldsV E fields)
    (lineS : ∀ l, FieldsV E l → Elixir.Module.Types.Descr.«map_line_negs_empty?/4» (D m) tag (fieldsTerm l) (Term.list negs)
      (.map S) = .ok (.atom "true") → ∀ w, MSem den tag l w → CovM den negs w)
    {nfields : List (Term × Term)} (snf : FieldsV E nfields) {w : MW V} (hw : MSem den tag fields w)
    (nc : ¬CovM den negs w) :
    ∀ (l Q : List (Term × Term)), nfields = Q ++ l →
      (∀ e ∈ l, ∀ s : String, e.1 = .atom s → mapLookup fields (.atom s) = Option.none) →
      Elixir.Module.Types.Descr.«map_line_fields_neg_empty?/6» (D m) (fieldsTerm l) (tagField tag) tag
        (fieldsTerm fields) (Term.list negs) (.map S) = .ok (.atom "true") →
      ∀ e ∈ l, ∀ s : String, e.1 = .atom s → FSem den ntag nfields s (w (.atom s)) := by
  intro l
  induction l with
  | nil => intro _ _ _ _ e me; simp at me
  | cons x t ih =>
    intro Q hQ fresh run e me s es
    obtain ⟨k, f⟩ := x
    rw [Elixir.Module.Types.Descr.«map_line_fields_neg_empty?/6».eq_def] at run
    simp only [fieldsTerm_cons, Lynx.Except.andAlso_eq_true] at run
    have mem : (k, f) ∈ nfields := by rw [hQ]; simp
    obtain ⟨a, rfl⟩ := (snf.1 _ mem).1
    rcases List.mem_cons.mp me with rfl | me
    · simp only [Term.atom.injEq] at es
      subst es
      have wa := (fsem_default ops dops esem gt (fresh _ List.mem_cons_self _ rfl) _).mp (hw a)
      exact (fsem_lookup (lookup_of_mem snf mem rfl) _).mpr
        (recur_sound ops dops esem hm hS sf lineS a (tagFieldV_value ops gt) (snf.1 _ mem).2 ⟨fun s _ => hw s, hw.doms⟩
          wa nc run.1)
    · exact ih (Q ++ [(Term.atom a, f)]) (by rw [hQ]; simp) (fun e me => fresh e (List.mem_cons_of_mem _ me)) run.2 e me s es

/-- `map_line_fields_empty?/7` answers `true` only when every map of the line outside the remaining negations
holds at the walked keys what the negated literal allows. -/
theorem fields_sound (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {m : Nat}
    (hm : K + 1 ≤ m) {S : List (Term × Term)} (hS : Safe S) {tag ntag : Term} (gt : TagV E tag) (gn : TagV E ntag)
    {negs : List Term} {fields : List (Term × Term)} (sf : FieldsV E fields)
    (lineS : ∀ l, FieldsV E l → Elixir.Module.Types.Descr.«map_line_negs_empty?/4» (D m) tag (fieldsTerm l) (Term.list negs)
      (.map S) = .ok (.atom "true") → ∀ w, MSem den tag l w → CovM den negs w)
    {nfields : List (Term × Term)} (snf : FieldsV E nfields) {w : MW V} (hw : MSem den tag fields w)
    (nc : ¬CovM den negs w) :
    ∀ N (P l₁ Q l₂ : List (Term × Term)), l₁.length + l₂.length ≤ N → fields = P ++ l₁ → nfields = Q ++ l₂ →
      (∀ a ∈ P ++ Q, ∀ b ∈ l₁ ++ l₂, Term.compare (Term.fuel a.1 b.1) a.1 b.1 = .lt) →
      Elixir.Module.Types.Descr.«map_line_fields_empty?/7» (D m) (fieldsTerm l₁) (fieldsTerm l₂) tag ntag
        (fieldsTerm fields) (Term.list negs) (.map S) = .ok (.atom "true") →
      ∀ e ∈ l₁ ++ l₂, ∀ s : String, e.1 = Term.atom s → FSem den ntag nfields s (w (.atom s)) := by
  have d₁ := key_tag_field gt
  have d₂ := key_tag_field gn
  have recur := fun a {f₁ f₂ : Term} (h₁ : FieldValue E f₁) (h₂ : FieldValue E f₂) (wa : FieldSem den f₁ (w (.atom a))) r =>
    recur_sound ops dops esem hm hS sf lineS a h₁ h₂ (f₂ := f₂) ⟨fun s _ => hw s, hw.doms⟩ wa nc r
  -- lookups at a key of the walk in the walked sides and in the sides before it
  have lookPos : ∀ {P l₁ : List (Term × Term)} {a : String} {f : Term}, fields = P ++ l₁ → (Term.atom a, f) ∈ l₁ →
      mapLookup fields (.atom a) = some f := fun hP me => lookup_of_mem sf (e := (.atom _, _)) (by rw [hP]; simp [me]) rfl
  have lookNeg : ∀ {Q l₂ : List (Term × Term)} {a : String} {f : Term}, nfields = Q ++ l₂ → (Term.atom a, f) ∈ l₂ →
      mapLookup nfields (.atom a) = some f := fun hQ me => lookup_of_mem snf (e := (.atom _, _)) (by rw [hQ]; simp [me]) rfl
  have tails : ∀ P l₁ Q l₂, fields = P ++ l₁ → nfields = Q ++ l₂ →
      (∀ a ∈ P ++ Q, ∀ b ∈ l₁ ++ l₂, Term.compare (Term.fuel a.1 b.1) a.1 b.1 = .lt) → (l₁ = [] ∨ l₂ = []) →
      Elixir.Module.Types.Descr.«map_line_fields_empty?/7» (D m) (fieldsTerm l₁) (fieldsTerm l₂) tag ntag
        (fieldsTerm fields) (Term.list negs) (.map S) = .ok (.atom "true") →
      ∀ e ∈ l₁ ++ l₂, ∀ s : String, e.1 = Term.atom s → FSem den ntag nfields s (w (.atom s)) := by
    intro P l₁ Q l₂ hP hQ below empty run
    have run' : Lynx.Except.andAlso
        (Elixir.Module.Types.Descr.«map_line_fields_pos_empty?/6» (D m) (fieldsTerm l₁) (tagField ntag) tag
          (fieldsTerm fields) (Term.list negs) (.map S))
        (Elixir.Module.Types.Descr.«map_line_fields_neg_empty?/6» (D m) (fieldsTerm l₂) (tagField tag) tag
          (fieldsTerm fields) (Term.list negs) (.map S)) Bool.true = .ok (.atom "true") := by
      rw [Elixir.Module.Types.Descr.«map_line_fields_empty?/7».eq_def] at run
      rcases empty with rfl | rfl
      · cases l₂ <;> simpa [fieldsTerm, Term.list, d₁, d₂] using run
      · cases l₁ <;> simpa [fieldsTerm, Term.list, d₁, d₂] using run
    rw [Lynx.Except.andAlso_eq_true] at run'
    intro e me s es
    rcases List.mem_append.mp me with me | me
    · refine pos_sound ops dops esem hm hS gn sf lineS hw nc l₁ P hP (fun x mx s' es' => ?_) run'.1 e me s es
      rcases empty with rfl | rfl
      · simp at mx
      · rw [hQ]
        exact lookup_below fun y my => es' ▸ below y (by simp at my; simp [my]) x (by simp [mx])
    · refine neg_sound ops dops esem hm hS gt sf lineS snf hw nc l₂ Q hQ (fun x mx s' es' => ?_) run'.2 e me s es
      rcases empty with rfl | rfl
      · rw [hP]
        exact lookup_below fun y my => es' ▸ below y (by simp at my; simp [my]) x (by simp [mx])
      · simp at mx
  intro N
  induction N with
  | zero =>
    intro P l₁ Q l₂ size hP hQ below run
    exact tails P l₁ Q l₂ hP hQ below (Or.inl (List.eq_nil_of_length_eq_zero (by omega))) run
  | succ N ih =>
    intro P l₁ Q l₂ size hP hQ below run
    match l₁, l₂ with
    | [], l₂ => exact tails P [] Q l₂ hP hQ below (Or.inl rfl) run
    | x :: xs, [] => exact tails P _ Q [] hP hQ below (Or.inr rfl) run
    | (k₁, f₁) :: xs, (k₂, f₂) :: ys =>
      have m₁ : (k₁, f₁) ∈ fields := by rw [hP]; simp
      have m₂ : (k₂, f₂) ∈ nfields := by rw [hQ]; simp
      obtain ⟨a, rfl⟩ := (sf.1 _ m₁).1
      obtain ⟨b, rfl⟩ := (snf.1 _ m₂).1
      obtain ⟨t₁, o₁, rfl, ht₁⟩ := (sf.1 _ m₁).2
      obtain ⟨t₂, o₂, rfl, ht₂⟩ := (snf.1 _ m₂).2
      have fv₁ : FieldValue E (.tuple #[t₁, boolAtom o₁]) := ⟨t₁, o₁, rfl, ht₁⟩
      have fv₂ : FieldValue E (.tuple #[t₂, boolAtom o₂]) := ⟨t₂, o₂, rfl, ht₂⟩
      have s₁ : FieldsV E ((.atom a, .tuple #[t₁, boolAtom o₁]) :: xs) := by rw [hP] at sf; exact fieldsV_suffix sf
      have s₂ : FieldsV E ((.atom b, .tuple #[t₂, boolAtom o₂]) :: ys) := by rw [hQ] at snf; exact fieldsV_suffix snf
      have head₁ := fieldsV_head s₁
      have head₂ := fieldsV_head s₂
      simp only [List.length_cons] at size
      rcases cmp : Term.compare (Term.fuel (.atom a) (.atom b)) (.atom a) (.atom b)
      · -- the key is only in the positive map
        have above : ∀ y ∈ (Term.atom b, Term.tuple #[t₂, boolAtom o₂]) :: ys, Term.compare (Term.fuel (.atom a) y.1) (.atom a) y.1 = .lt := by
          intro y my
          rcases List.mem_cons.mp my with rfl | my
          · exact cmp
          · exact cmp_lt_trans cmp (head₂ y my)
        have nnone : mapLookup nfields (.atom a) = Option.none := by
          rw [hQ, lookup_append, lookup_below fun e me => below e (by simp [me])
            (Term.atom a, Term.tuple #[t₁, boolAtom o₁]) (by simp), lookup_above above]; rfl
        have below' : ∀ x ∈ (P ++ [(Term.atom a, Term.tuple #[t₁, boolAtom o₁])]) ++ Q, ∀ y ∈ xs ++ (Term.atom b, Term.tuple #[t₂, boolAtom o₂]) :: ys,
            Term.compare (Term.fuel x.1 y.1) x.1 y.1 = .lt := by
          intro x mx y my
          simp only [List.mem_append, List.mem_singleton] at mx
          rcases mx with (mx | rfl) | mx
          · exact below x (by simp [mx]) y (by simp at my ⊢; rcases my with my | my <;> simp [my])
          · rcases List.mem_append.mp my with my | my
            · exact head₁ y my
            · exact above y my
          · exact below x (by simp [mx]) y (by simp at my ⊢; rcases my with my | my <;> simp [my])
        have rest := fun r => ih (P ++ [(Term.atom a, Term.tuple #[t₁, boolAtom o₁])]) xs Q _ (by simp; omega)
          (by rw [hP]; simp) hQ below' r
        have finish : (FSem den ntag nfields a (w (.atom a))) →
            Elixir.Module.Types.Descr.«map_line_fields_empty?/7» (D m) (fieldsTerm xs)
              (fieldsTerm ((.atom b, .tuple #[t₂, boolAtom o₂]) :: ys)) tag ntag (fieldsTerm fields) (Term.list negs)
              (.map S) = .ok (.atom "true") →
            ∀ e ∈ (Term.atom a, Term.tuple #[t₁, boolAtom o₁]) :: xs ++ (Term.atom b, Term.tuple #[t₂, boolAtom o₂]) :: ys,
              ∀ s : String, e.1 = .atom s → FSem den ntag nfields s (w (.atom s)) := by
          intro ha r e me s es
          rcases List.mem_cons.mp me with rfl | me
          · simp only [Term.atom.injEq] at es; subst es; exact ha
          · exact rest r e me s es
        have wa := (fsem_lookup (lookPos hP (List.mem_cons_self)) _).mp (hw a)
        by_cases no : ntag = .atom "open"
        · subst no
          rw [Elixir.Module.Types.Descr.«map_line_fields_empty?/7».eq_def] at run
          simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Erlang.erlang.«</2», cmp] at run
          exact finish (by simp only [FSem, nnone]; exact Or.inl rfl) run
        by_cases nc' : ntag = .atom "closed"
        · subst nc'
          cases o₁
          · rw [Elixir.Module.Types.Descr.«map_line_fields_empty?/7».eq_def] at run
            simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Erlang.erlang.«</2», cmp, boolAtom,
              Lynx.Except.andAlso, Erlang.erlang.«not/1»] at run
          · rw [Elixir.Module.Types.Descr.«map_line_fields_empty?/7».eq_def] at run
            simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Erlang.erlang.«</2», cmp, boolAtom,
              Erlang.erlang.«not/1», d₂] at run
            exact finish ((fsem_default ops dops esem gn nnone _).mpr
              (recur a fv₁ (tagFieldV_value ops gn) wa run.1)) run.2
        · rw [Elixir.Module.Types.Descr.«map_line_fields_empty?/7».eq_def] at run
          simp [fieldsTerm, Term.list, Erlang.erlang.«</2», cmp, tag_eq_false no,
            tag_eq_false nc', d₂] at run
          exact finish ((fsem_default ops dops esem gn nnone _).mpr
            (recur a fv₁ (tagFieldV_value ops gn) wa run.1)) run.2
      · -- the key is in both maps
        have ab : a = b := Std.compare_eq_iff_eq.mp (by rw [← atoms_cmp]; exact cmp)
        subst ab
        rw [Elixir.Module.Types.Descr.«map_line_fields_empty?/7».eq_def] at run
        simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2»] at run
        have wa := (fsem_lookup (lookPos hP (List.mem_cons_self (a := (Term.atom a, Term.tuple #[t₁, boolAtom o₁])))) _).mp
          (hw a)
        have ha := (fsem_lookup (tag := ntag) (lookNeg hQ (List.mem_cons_self (a := (Term.atom a, Term.tuple #[t₂, boolAtom o₂])))) _).mpr
          (recur a fv₁ fv₂ wa run.1)
        have below' : ∀ x ∈ (P ++ [(Term.atom a, Term.tuple #[t₁, boolAtom o₁])]) ++ (Q ++ [(Term.atom a, Term.tuple #[t₂, boolAtom o₂])]),
            ∀ y ∈ xs ++ ys, Term.compare (Term.fuel x.1 y.1) x.1 y.1 = .lt := by
          intro x mx y my
          simp only [List.mem_append, List.mem_singleton] at mx
          have hy : Term.compare (Term.fuel (.atom a) y.1) (.atom a) y.1 = .lt := by
            rcases List.mem_append.mp my with my | my
            · exact head₁ y my
            · exact head₂ y my
          rcases mx with (mx | rfl) | (mx | rfl)
          · exact below x (by simp [mx]) y (by rcases List.mem_append.mp my with my | my <;> simp [my])
          · exact hy
          · exact below x (by simp [mx]) y (by rcases List.mem_append.mp my with my | my <;> simp [my])
          · exact hy
        have rest := ih (P ++ [(Term.atom a, Term.tuple #[t₁, boolAtom o₁])]) xs (Q ++ [(Term.atom a, Term.tuple #[t₂, boolAtom o₂])]) ys
          (by omega) (by rw [hP]; simp) (by rw [hQ]; simp) below' run.2
        intro e me s es
        simp only [List.mem_append, List.mem_cons] at me
        rcases me with (rfl | me) | (rfl | me)
        · simp only [Term.atom.injEq] at es; subst es; exact ha
        · exact rest e (by simp [me]) s es
        · simp only [Term.atom.injEq] at es; subst es; exact ha
        · exact rest e (by simp [me]) s es
      · -- the key is only in the negative map
        have lt : Term.compare (Term.fuel (.atom b) (.atom a)) (.atom b) (.atom a) = .lt := Lynx.Term.compare_gt_iff_lt.mp cmp
        have above : ∀ y ∈ (Term.atom a, Term.tuple #[t₁, boolAtom o₁]) :: xs, Term.compare (Term.fuel (.atom b) y.1) (.atom b) y.1 = .lt := by
          intro y my
          rcases List.mem_cons.mp my with rfl | my
          · exact lt
          · exact cmp_lt_trans lt (head₁ y my)
        have pnone : mapLookup fields (.atom b) = Option.none := by
          rw [hP, lookup_append, lookup_below fun e me => below e (by simp [me])
            (Term.atom b, Term.tuple #[t₂, boolAtom o₂]) (by simp), lookup_above above]; rfl
        have below' : ∀ x ∈ P ++ (Q ++ [(Term.atom b, Term.tuple #[t₂, boolAtom o₂])]),
            ∀ y ∈ (Term.atom a, Term.tuple #[t₁, boolAtom o₁]) :: xs ++ ys, Term.compare (Term.fuel x.1 y.1) x.1 y.1 = .lt := by
          intro x mx y my
          have conv : y ∈ (Term.atom a, Term.tuple #[t₁, boolAtom o₁]) :: xs ++ (Term.atom b, Term.tuple #[t₂, boolAtom o₂]) :: ys := by
            simp only [List.mem_append, List.mem_cons] at my ⊢
            rcases my with (my | my) | my
            · exact Or.inl (Or.inl my)
            · exact Or.inl (Or.inr my)
            · exact Or.inr (Or.inr my)
          simp only [List.mem_append, List.mem_singleton] at mx
          rcases mx with mx | (mx | rfl)
          · exact below x (by simp [mx]) y conv
          · exact below x (by simp [mx]) y conv
          · rcases List.mem_append.mp my with my | my
            · exact above y my
            · exact head₂ y my
        have rest := fun r => ih P _ (Q ++ [(Term.atom b, Term.tuple #[t₂, boolAtom o₂])]) ys (by simp; omega)
          hP (by rw [hQ]; simp) below' r
        have finish : FSem den ntag nfields b (w (.atom b)) →
            Elixir.Module.Types.Descr.«map_line_fields_empty?/7» (D m)
              (fieldsTerm ((.atom a, .tuple #[t₁, boolAtom o₁]) :: xs)) (fieldsTerm ys) tag ntag (fieldsTerm fields)
              (Term.list negs) (.map S) = .ok (.atom "true") →
            ∀ e ∈ (Term.atom a, Term.tuple #[t₁, boolAtom o₁]) :: xs ++ (Term.atom b, Term.tuple #[t₂, boolAtom o₂]) :: ys,
              ∀ s : String, e.1 = .atom s → FSem den ntag nfields s (w (.atom s)) := by
          intro hb r e me s es
          simp only [List.mem_append, List.mem_cons] at me
          rcases me with me | (rfl | me)
          · exact rest r e (by simp at me ⊢; rcases me with me | me <;> simp [me]) s es
          · simp only [Term.atom.injEq] at es; subst es; exact hb
          · exact rest r e (by simp [me]) s es
        have nb := lookNeg hQ (List.mem_cons_self (a := (Term.atom b, Term.tuple #[t₂, boolAtom o₂])))
        by_cases tc : tag = .atom "closed"
        · subst tc
          cases o₂
          · rw [Elixir.Module.Types.Descr.«map_line_fields_empty?/7».eq_def] at run
            simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Erlang.erlang.«</2»,
              Erlang.erlang.«>/2», cmp, boolAtom, isMember] at run
          · rw [Elixir.Module.Types.Descr.«map_line_fields_empty?/7».eq_def] at run
            simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Erlang.erlang.«</2»,
              Erlang.erlang.«>/2», cmp, boolAtom, isMember] at run
            have wb : w (.atom b) = Option.none := by
              have := hw b
              simp only [FSem, pnone, TagSem] at this
              rcases this with h | h
              · exact absurd h (by decide)
              · exact h
            exact finish ((fsem_lookup nb _).mpr (by rw [wb, fieldSem_mk]; exact Or.inl ⟨rfl, rfl⟩)) run
        · rw [Elixir.Module.Types.Descr.«map_line_fields_empty?/7».eq_def] at run
          simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp,
            tag_eq_false tc, d₁] at run
          have wb := (fsem_default ops dops esem gt pnone _).mp (hw b)
          exact finish ((fsem_lookup nb _).mpr (recur b (tagFieldV_value ops gt) fv₂ wb run.1)) run.2

/-- When the walk is over, the maps of a line whose fields are within those of the negated literal, at the keys of
the line and of the literal, are in the literal. -/
theorem meet_base {tag ntag : Term} (tagOk : tag = .atom "closed" ∨ ntag = .atom "open")
    (nfields pre acc : List (Term × Term)) (hpre : nfields = pre) (sacc : FieldsV E acc.reverse)
    (accN : ∀ e ∈ acc, ∃ s : String, e.1 = .atom s ∧ ∀ o, FieldSem den e.2 o → FSem den ntag nfields s o)
    (preIn : ∀ e ∈ pre, ∃ e' ∈ acc, e.1 = e'.1) :
    ∀ w, MSem den tag acc.reverse w → MSem den ntag nfields w := by
  intro w hw
  refine ⟨fun s => ?_, fun k i => ?_⟩
  rotate_left
  · rcases tagOk with rfl | rfl
    · exact (hw.doms k i).resolve_left (by decide) ▸ tagSem_none _ _
    · exact Or.inl rfl
  by_cases hs : ∃ e ∈ acc, e.1 = .atom s
  · obtain ⟨e, me, es⟩ := hs
    have look := lookup_of_mem sacc (List.mem_reverse.mpr me) es
    have := hw s
    unfold FSem at this
    rw [look] at this
    obtain ⟨s', es', ok⟩ := accN e me
    rw [es] at es'
    simp only [Term.atom.injEq] at es'
    subst es'
    exact ok _ this
  · have none₁ : mapLookup acc.reverse (.atom s) = Option.none :=
      lookup_none fun e me eq => hs ⟨e, List.mem_reverse.mp me, eq⟩
    have none₂ : mapLookup nfields (.atom s) = Option.none := by
      refine lookup_none fun e me eq => hs ?_
      rw [hpre] at me
      obtain ⟨e', me', ee⟩ := preIn e me
      exact ⟨e', me', ee ▸ eq⟩
    have := hw s
    simp only [FSem, none₁] at this
    simp only [FSem, none₂]
    rcases tagOk with rfl | rfl
    · exact (this.resolve_left (by decide)) ▸ tagSem_none _ _
    · exact Or.inl rfl

/-- The meet walk over the aligned entries `es`, read from a `true` answer from any fields `acc` already met within the
negated literal: every map of the line of those and of the positive fields `l₁` left is in the literal or covered by
the other negations. The negated fields `pre` already walked have keys in `acc`. -/
def MeetSound (E : Term → Prop) (den : Term → V → Prop) (m : Nat) (S : List (Term × Term)) (tag ntag : Term)
    (nfields : List (Term × Term)) (negs : List Term) (es : List Entry) (pre l₁ l₂ : List (Term × Term)) : Prop :=
  ∀ acc : List (Term × Term), FieldsV E (acc.reverse ++ l₁) →
    (∀ x ∈ pre ++ acc, ∀ y ∈ l₁ ++ l₂, Term.compare (Term.fuel x.1 y.1) x.1 y.1 = .lt) →
    (∀ e ∈ acc, ∃ s : String, e.1 = .atom s ∧ ∀ o, FieldSem den e.2 o → FSem den ntag nfields s o) →
    (∀ e ∈ pre, ∃ e' ∈ acc, e.1 = e'.1) →
    Elixir.Module.Types.Descr.«map_line_meet_empty?/5» (D m) (entriesTerm es) tag (fieldsTerm acc)
      (Term.list negs) (.map S) = .ok (.atom "true") →
    ∀ w, MSem den tag (acc.reverse ++ l₁) w → MSem den ntag nfields w ∨ CovM den negs w

theorem meetS_nil {m : Nat} {S : List (Term × Term)} {tag ntag : Term} (tagOk : tag = .atom "closed" ∨ ntag = .atom "open")
    {nfields : List (Term × Term)} {negs : List Term} {pre : List (Term × Term)} (hpre : nfields = pre) :
    MeetSound E den m S tag ntag nfields negs [] pre [] [] := fun acc sacc _ accN preIn _ w hw =>
  Or.inl (meet_base tagOk nfields pre acc hpre (by simpa using sacc) accN preIn w (by simpa using hw))

/-- An entry for a key of the line, with the field `f₂` the negated literal allows there. -/
theorem meetS_pos (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {m : Nat} (hm : K ≤ m)
    {S : List (Term × Term)} (hS : Safe S) (tag ntag : Term) (nfields : List (Term × Term)) (negs : List Term)
    (lineT : ∀ l, FieldsV E l → ∃ b : Bool, Elixir.Module.Types.Descr.«map_line_negs_empty?/4» (D m) tag (fieldsTerm l)
      (Term.list negs) (.map S) = .ok (boolAtom b))
    (lineS : ∀ l, FieldsV E l → Elixir.Module.Types.Descr.«map_line_negs_empty?/4» (D m) tag (fieldsTerm l) (Term.list negs)
      (.map S) = .ok (.atom "true") → ∀ w, MSem den tag l w → CovM den negs w)
    (a : String) (f₁ f₂ : Term) (h₁ : FieldValue E f₁) (h₂ : FieldValue E f₂) (xs : List (Term × Term))
    (es : List Entry) (pre pre' l₂ l₂' : List (Term × Term))
    (neg : ∀ o, FieldSem den f₂ o → FSem den ntag nfields a o)
    (hpre' : ∀ x ∈ pre', x ∈ pre ∨ x.1 = .atom a) (sub : ∀ y ∈ l₂', y ∈ l₂)
    (above : ∀ y ∈ xs ++ l₂', Term.compare (Term.fuel (Term.atom a) y.1) (Term.atom a) y.1 = .lt)
    (rec : MeetSound E den m S tag ntag nfields negs es pre' xs l₂') :
    MeetSound E den m S tag ntag nfields negs ((.atom a, f₁, some f₂, xs) :: es) pre ((.atom a, f₁) :: xs) l₂ := by
  intro acc sacc below accN preIn run
  have memY : ∀ y ∈ xs ++ l₂', y ∈ (Term.atom a, f₁) :: xs ++ l₂ := fun y my => by
    simp only [List.mem_append, List.mem_cons] at my ⊢
    rcases my with my | my
    · exact Or.inl (Or.inr my)
    · exact Or.inr (sub y my)
  have fresh : mapLookup acc.reverse (.atom a) = Option.none :=
    lookup_below fun x mx => below x (by simp [List.mem_reverse.mp mx]) (Term.atom a, f₁) (by simp)
  refine meet_step_sound ops dops esem hm hS tag negs a f₁ f₂ h₁ h₂ xs acc es sacc fresh lineT lineS
    (fun f hf sem r w hw => ?_) run
  refine rec ((.atom a, f) :: acc) (by simpa using fieldsV_mid sacc hf) (fun x mx y my => ?_) (fun e me => ?_)
    (fun e me => ?_) r w (by simpa using hw)
  · simp only [List.mem_append, List.mem_cons] at mx
    rcases mx with mx | rfl | mx
    · rcases hpre' x mx with mx | ka
      · exact below x (by simp [mx]) y (memY y my)
      · rw [ka]; exact above y my
    · exact above y my
    · exact below x (by simp [mx]) y (memY y my)
  · rcases List.mem_cons.mp me with rfl | me
    · exact ⟨a, rfl, fun o ho => neg o (sem o ho).2⟩
    · exact accN e me
  · rcases hpre' e me with me | ka
    · obtain ⟨e', me', ee⟩ := preIn e me
      exact ⟨e', List.mem_cons_of_mem _ me', ee⟩
    · exact ⟨_, List.mem_cons_self, ka⟩

/-- An entry for a key only the negated literal has, where the line has the default field of its tag. -/
theorem meetS_neg (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) {m : Nat} (hm : K ≤ m)
    {S : List (Term × Term)} (hS : Safe S) (tag ntag : Term) (gt : TagV E tag) (nfields : List (Term × Term))
    (negs : List Term)
    (lineT : ∀ l, FieldsV E l → ∃ b : Bool, Elixir.Module.Types.Descr.«map_line_negs_empty?/4» (D m) tag (fieldsTerm l)
      (Term.list negs) (.map S) = .ok (boolAtom b))
    (lineS : ∀ l, FieldsV E l → Elixir.Module.Types.Descr.«map_line_negs_empty?/4» (D m) tag (fieldsTerm l) (Term.list negs)
      (.map S) = .ok (.atom "true") → ∀ w, MSem den tag l w → CovM den negs w)
    (b : String) (f₂ : Term) (h₂ : FieldValue E f₂) (l₁ ys : List (Term × Term)) (es : List Entry)
    (pre : List (Term × Term)) (neg : ∀ o, FieldSem den f₂ o → FSem den ntag nfields b o)
    (above : ∀ y ∈ l₁ ++ ys, Term.compare (Term.fuel (Term.atom b) y.1) (Term.atom b) y.1 = .lt)
    (rec : MeetSound E den m S tag ntag nfields negs es (pre ++ [(Term.atom b, f₂)]) l₁ ys) :
    MeetSound E den m S tag ntag nfields negs ((.atom b, tagField tag, some f₂, l₁) :: es) pre l₁
      ((.atom b, f₂) :: ys) := by
  intro acc sacc below accN preIn run w hw
  have memY : ∀ y ∈ l₁ ++ ys, y ∈ l₁ ++ (Term.atom b, f₂) :: ys := fun y my => by
    simp only [List.mem_append, List.mem_cons] at my ⊢
    rcases my with my | my
    · exact Or.inl my
    · exact Or.inr (Or.inr my)
  have accLt : ∀ x ∈ acc.reverse, Term.compare (Term.fuel x.1 (.atom b)) x.1 (.atom b) = .lt :=
    fun x mx => below x (by simp [List.mem_reverse.mp mx]) (Term.atom b, f₂) (by simp)
  have fresh : mapLookup acc.reverse (.atom b) = Option.none := lookup_below accLt
  have none₁ : mapLookup l₁ (.atom b) = Option.none := lookup_above fun y my => above y (List.mem_append_left _ my)
  have sorted : FieldsV E (acc.reverse ++ (Term.atom b, tagField tag) :: l₁) :=
    fieldsV_insert sacc accLt (fun y my => above y (List.mem_append_left _ my)) ⟨b, rfl⟩ (tagFieldV_value ops gt)
  refine meet_step_sound ops dops esem hm hS tag negs b (tagField tag) f₂ (tagFieldV_value ops gt) h₂ l₁ acc es sorted
    fresh lineT lineS (fun f hf sem r w hw => ?_) run w ((msem_defaultV ops dops esem gt none₁ w).mpr hw)
  refine rec ((.atom b, f) :: acc) (by simpa using fieldsV_mid sorted hf) (fun x mx y my => ?_) (fun e me => ?_)
    (fun e me => ?_) r w (by simpa using hw)
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mx
    rcases mx with (mx | rfl) | rfl | mx
    · exact below x (by simp [mx]) y (memY y my)
    · exact above y my
    · exact above y my
    · exact below x (by simp [mx]) y (memY y my)
  · rcases List.mem_cons.mp me with rfl | me
    · exact ⟨b, rfl, fun o ho => neg o (sem o ho).2⟩
    · exact accN e me
  · rcases List.mem_append.mp me with me | me
    · obtain ⟨e', me', ee⟩ := preIn e me
      exact ⟨e', List.mem_cons_of_mem _ me', ee⟩
    · simp at me; subst me; exact ⟨_, List.mem_cons_self, rfl⟩

/-- An entry for a key of the line that the open negated literal covers. -/
theorem meetS_cov {m : Nat} {S : List (Term × Term)} (tag : Term) (nfields : List (Term × Term)) (negs : List Term)
    (a : String) (f₁ : Term) (xs : List (Term × Term)) (es : List Entry) (pre l₂ : List (Term × Term))
    (nnone : mapLookup nfields (.atom a) = Option.none)
    (above : ∀ y ∈ xs ++ l₂, Term.compare (Term.fuel (Term.atom a) y.1) (Term.atom a) y.1 = .lt)
    (rec : MeetSound E den m S tag (.atom "open") nfields negs es pre xs l₂) :
    MeetSound E den m S tag (.atom "open") nfields negs ((.atom a, f₁, Option.none, xs) :: es) pre
      ((.atom a, f₁) :: xs) l₂ := by
  intro acc sacc below accN preIn run w hw
  rw [meet_covered] at run
  refine rec ((.atom a, f₁) :: acc) (by simpa using sacc) (fun x mx y my => ?_) (fun e me => ?_) (fun e me => ?_) run w
    (by simpa using hw)
  · have memY : y ∈ (Term.atom a, f₁) :: xs ++ l₂ := by
      simp only [List.mem_append, List.mem_cons] at my ⊢
      rcases my with my | my
      · exact Or.inl (Or.inr my)
      · exact Or.inr my
    simp only [List.mem_append, List.mem_cons] at mx
    rcases mx with mx | rfl | mx
    · exact below x (by simp [mx]) y memY
    · exact above y my
    · exact below x (by simp [mx]) y memY
  · rcases List.mem_cons.mp me with rfl | me
    · exact ⟨a, rfl, fun o _ => by simp only [FSem, nnone]; exact Or.inl rfl⟩
    · exact accN e me
  · obtain ⟨e', me', ee⟩ := preIn e me
    exact ⟨e', List.mem_cons_of_mem _ me', ee⟩

/-- `map_line_disjoint/9` finds the fields disjoint, or carries on with their entry. -/
theorem align_field_total (jops : ElemDisj E K) {m : Nat} (hm : K + 3 ≤ m) {S : List (Term × Term)}
    {tag ntag : Term} (key : Term) {f₁ f₂ : Term} (h₁ : FieldValue E f₁) (h₂ : FieldValue E f₂)
    (t₁ : List (Term × Term)) (t₂ : Term) (acc : List Entry) :
    Elixir.Module.Types.Descr.«map_line_disjoint/9» (D m) key f₁ f₂ (fieldsTerm t₁) t₂ tag ntag (entriesTerm acc)
        (.map S) = .ok (.atom "disjoint") ∨
      Elixir.Module.Types.Descr.«map_line_disjoint/9» (D m) key f₁ f₂ (fieldsTerm t₁) t₂ tag ntag (entriesTerm acc)
        (.map S) = Elixir.Module.Types.Descr.«map_line_disjoint/6» (D m) (fieldsTerm t₁) t₂ tag ntag
          (entriesTerm ((key, f₁, some f₂, t₁) :: acc)) (.map S) := by
  obtain ⟨ty, o₁, rfl, hty⟩ := h₁
  obtain ⟨nt, o₂, rfl, hnt⟩ := h₂
  obtain ⟨bd, hd⟩ := jops.disj hty hnt S
  have run := hd m hm
  rw [Elixir.Module.Types.Descr.«map_line_disjoint/9».eq_def]
  cases o₁ <;> cases o₂ <;> cases bd <;>
    simp [run, boolAtom, Lynx.Except.andAlso, isMember, entriesTerm_cons, entryTerm]

/-- `map_line_disjoint/6` finds the negated literal disjoint from the line, or aligns their fields into entries whose
meet walk, when it answers `true`, puts every map of the line in the literal or under the other negations. -/
theorem align_sound (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe) (jops : ElemDisj E K)
    {m : Nat} (hm : K + 3 ≤ m) {S : List (Term × Term)} (hS : Safe S) (tag ntag : Term) (gt : TagV E tag)
    (gn : TagV E ntag) (tagOk : tag = .atom "closed" ∨ ntag = .atom "open") (negs : List Term)
    (lineT : ∀ l, FieldsV E l → ∃ b : Bool, Elixir.Module.Types.Descr.«map_line_negs_empty?/4» (D m) tag (fieldsTerm l)
      (Term.list negs) (.map S) = .ok (boolAtom b))
    (lineS : ∀ l, FieldsV E l → Elixir.Module.Types.Descr.«map_line_negs_empty?/4» (D m) tag (fieldsTerm l) (Term.list negs)
      (.map S) = .ok (.atom "true") → ∀ w, MSem den tag l w → CovM den negs w)
    (nfields : List (Term × Term)) (snf : FieldsV E nfields) :
    ∀ N (l₁ l₂ : List (Term × Term)), l₁.length + l₂.length ≤ N → FieldsV E l₁ →
    ∀ (pre : List (Term × Term)) (acc : List Entry), nfields = pre ++ l₂ →
      (∀ a ∈ pre, ∀ b ∈ l₁ ++ l₂, Term.compare (Term.fuel a.1 b.1) a.1 b.1 = .lt) →
      Elixir.Module.Types.Descr.«map_line_disjoint/6» (D m) (fieldsTerm l₁) (fieldsTerm l₂) tag ntag
          (entriesTerm acc) (.map S) = .ok (.atom "disjoint") ∨
      ∃ es, Elixir.Module.Types.Descr.«map_line_disjoint/6» (D m) (fieldsTerm l₁) (fieldsTerm l₂) tag ntag
          (entriesTerm acc) (.map S) = .ok (entriesTerm (acc.reverse ++ es)) ∧
        MeetSound E den m S tag ntag nfields negs es pre l₁ l₂ := by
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
  intro N
  induction N with
  | zero =>
    intro l₁ l₂ size _ pre acc hpre _
    have : l₁ = [] ∧ l₂ = [] := by constructor <;> (apply List.eq_nil_of_length_eq_zero; omega)
    obtain ⟨rfl, rfl⟩ := this
    exact Or.inr ⟨[], done acc, meetS_nil tagOk (by simpa using hpre)⟩
  | succ N ih =>
    intro l₁ l₂ size s₁ pre acc hpre below
    have s₂ : FieldsV E l₂ := by rw [hpre] at snf; exact fieldsV_suffix snf
    have lift : ∀ (e : Entry) {pre' l₁' l₂' : List (Term × Term)} {r : Except Exception Term},
        (∀ es, MeetSound E den m S tag ntag nfields negs es pre' l₁' l₂' →
          MeetSound E den m S tag ntag nfields negs (e :: es) pre l₁ l₂) →
        (r = .ok (.atom "disjoint") ∨ ∃ es, r = .ok (entriesTerm ((e :: acc).reverse ++ es)) ∧
            MeetSound E den m S tag ntag nfields negs es pre' l₁' l₂') →
        r = .ok (.atom "disjoint") ∨
          ∃ es, r = .ok (entriesTerm (acc.reverse ++ es)) ∧ MeetSound E den m S tag ntag nfields negs es pre l₁ l₂ := by
      intro e pre' l₁' l₂' r step h
      rcases h with h | ⟨es, hr, ok⟩
      · exact Or.inl h
      · exact Or.inr ⟨e :: es, by rw [hr]; simp, step es ok⟩
    have viaField : ∀ (key f₁ f₂ : Term) (pre' l₁' l₂' : List (Term × Term)), FieldValue E f₁ → FieldValue E f₂ →
        (∀ es, MeetSound E den m S tag ntag nfields negs es pre' l₁' l₂' →
          MeetSound E den m S tag ntag nfields negs ((key, f₁, some f₂, l₁') :: es) pre l₁ l₂) →
        (∀ acc' : List Entry,
          Elixir.Module.Types.Descr.«map_line_disjoint/6» (D m) (fieldsTerm l₁') (fieldsTerm l₂') tag ntag
              (entriesTerm acc') (.map S) = .ok (.atom "disjoint") ∨
          ∃ es, Elixir.Module.Types.Descr.«map_line_disjoint/6» (D m) (fieldsTerm l₁') (fieldsTerm l₂') tag ntag
              (entriesTerm acc') (.map S) = .ok (entriesTerm (acc'.reverse ++ es)) ∧
            MeetSound E den m S tag ntag nfields negs es pre' l₁' l₂') →
        Elixir.Module.Types.Descr.«map_line_disjoint/9» (D m) key f₁ f₂ (fieldsTerm l₁') (fieldsTerm l₂') tag ntag
            (entriesTerm acc) (.map S) = .ok (.atom "disjoint") ∨
        ∃ es, Elixir.Module.Types.Descr.«map_line_disjoint/9» (D m) key f₁ f₂ (fieldsTerm l₁') (fieldsTerm l₂') tag
            ntag (entriesTerm acc) (.map S) = .ok (entriesTerm (acc.reverse ++ es)) ∧
          MeetSound E den m S tag ntag nfields negs es pre l₁ l₂ := by
      intro key f₁ f₂ pre' l₁' l₂' h₁ h₂ step next
      rcases align_field_total jops hm key h₁ h₂ l₁' (fieldsTerm l₂') acc (S := S) (tag := tag) (ntag := ntag)
        with r | r
      · exact Or.inl r
      · rw [r]; exact lift _ step (next _)
    have key₁ : ∀ x ∈ l₁, ∃ a : String, x.1 = .atom a := fun x mx => (s₁.1 x mx).1
    have key₂ : ∀ x ∈ l₂, ∃ a : String, x.1 = .atom a := fun x mx => (s₂.1 x mx).1
    -- what the negated literal allows at a key only the line has
    have negDefault : ∀ (a : String), (∀ x ∈ pre, Term.compare (Term.fuel x.1 (.atom a)) x.1 (.atom a) = .lt) →
        (∀ y ∈ l₂, Term.compare (Term.fuel (.atom a) y.1) (.atom a) y.1 = .lt) →
        mapLookup nfields (.atom a) = Option.none := by
      intro a hpre' hl₂
      rw [hpre, lookup_append, lookup_below hpre', lookup_above hl₂]; rfl
    -- what the negated literal allows at a key of its own
    have negOwn : ∀ (b : String) (f₂ : Term) (ys : List (Term × Term)), l₂ = (.atom b, f₂) :: ys →
        mapLookup nfields (.atom b) = some f₂ := by
      intro b f₂ ys e
      have mem₂ : (Term.atom b, f₂) ∈ l₁ ++ l₂ := by simp [e]
      rw [hpre, e]; exact lookup_head (lookup_below fun x mx => below x mx _ mem₂)
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => exact Or.inr ⟨[], done acc, meetS_nil tagOk (by simpa using hpre)⟩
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
        have nsome := negOwn b f₂ ys rfl
        exact viaField _ _ _ (pre ++ [(Term.atom b, f₂)]) [] ys fd₁ h₂
          (fun es ok => meetS_neg ops dops esem hm' hS tag ntag gt nfields negs lineT lineS b f₂ h₂ [] ys es pre
            (fun o ho => (fsem_lookup nsome o).mpr ho) (fun y my => fieldsV_head s₂ y (by simpa using my)) ok)
          fun acc' => ih [] ys (by simp at size ⊢; omega) (by simpa using s₁) (pre ++ [(Term.atom b, f₂)]) acc'
            (by rw [hpre]; simp) (fun x mx y my => by
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.nil_append] at mx my
              rcases mx with mx | rfl
              · exact below x mx y (by simp [my])
              · exact fieldsV_head s₂ y my)
    | cons x xs =>
      obtain ⟨k₁, f₁⟩ := x
      obtain ⟨a, rfl⟩ := key₁ _ List.mem_cons_self
      have h₁ := (s₁.1 _ List.mem_cons_self).2
      have head₁ := fieldsV_head s₁
      have sxs := fieldsV_tail s₁
      cases l₂ with
      | nil =>
        have e : Elixir.Module.Types.Descr.«map_line_disjoint/6» (D m) (fieldsTerm ((.atom a, f₁) :: xs))
            (fieldsTerm []) tag ntag (entriesTerm acc) (.map S) =
            Elixir.Module.Types.Descr.«map_line_disjoint/9» (D m) (.atom a) f₁ (tagField ntag) (fieldsTerm xs)
              (fieldsTerm []) tag ntag (entriesTerm acc) (.map S) := by
          rw [Elixir.Module.Types.Descr.«map_line_disjoint/6».eq_def]
          simp [fieldsTerm, Term.list, run₂]
        rw [e]
        have nnone := negDefault a (fun x mx => below x mx (Term.atom a, f₁) (by simp)) (by simp)
        exact viaField _ _ _ pre xs [] h₁ fd₂
          (fun es ok => meetS_pos ops dops esem hm' hS tag ntag nfields negs lineT lineS a f₁ (tagField ntag) h₁ fd₂
            xs es pre pre [] [] (fun o ho => (fsem_default ops dops esem gn nnone o).mpr ho) (fun x mx => Or.inl mx)
            (fun _ h => h) (fun y my => head₁ y (by simpa using my)) ok)
          fun acc' => ih xs [] (by simp at size ⊢; omega) sxs pre acc' (by simpa using hpre)
            (fun x mx y my => below x mx y (by simp at my ⊢; simp [my]))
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
          have aboveAll : ∀ y ∈ xs ++ (Term.atom b, Term.tuple #[t₂, boolAtom o₂]) :: ys,
              Term.compare (Term.fuel (.atom a) y.1) (.atom a) y.1 = .lt := fun y my => by
            rcases List.mem_append.mp my with my | my
            · exact head₁ y my
            · exact above y my
          have next := fun acc' => ih xs ((.atom b, .tuple #[t₂, boolAtom o₂]) :: ys) (by simp; omega) sxs pre acc'
            hpre (fun x mx y my => below x mx y (by
              simp only [List.mem_append, List.mem_cons] at my ⊢
              rcases my with my | my
              · exact Or.inl (Or.inr my)
              · exact Or.inr my))
          have nnone := negDefault a (fun x mx => below x mx (Term.atom a, .tuple #[t₁, boolAtom o₁]) (by simp)) above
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
            exact lift _ (fun es ok => meetS_cov tag nfields negs a _ xs es pre _ nnone aboveAll ok) (next _)
          by_cases nc : ntag = .atom "closed"
          · subst nc
            cases o₁
            · refine Or.inl ?_
              rw [Elixir.Module.Types.Descr.«map_line_disjoint/6».eq_def]
              simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Erlang.erlang.«</2», cmp, boolAtom,
                Lynx.Except.andAlso, Erlang.erlang.«not/1»]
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
              exact viaField _ _ _ pre xs _ fv₁ fd₂
                (fun es ok => meetS_pos ops dops esem hm' hS tag _ nfields negs lineT lineS a _ _ fv₁ fd₂ xs es pre pre _ _
                  (fun o ho => (fsem_default ops dops esem gn nnone o).mpr ho) (fun x mx => Or.inl mx) (fun _ h => h)
                  aboveAll ok) next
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
            exact viaField _ _ _ pre xs _ fv₁ fd₂
              (fun es ok => meetS_pos ops dops esem hm' hS tag ntag nfields negs lineT lineS a _ _ fv₁ fd₂ xs es pre pre _ _
                (fun o ho => (fsem_default ops dops esem gn nnone o).mpr ho) (fun x mx => Or.inl mx) (fun _ h => h)
                aboveAll ok) next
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
          have nsome := negOwn a _ ys rfl
          exact viaField _ _ _ (pre ++ [(Term.atom a, .tuple #[t₂, boolAtom o₂])]) xs ys fv₁ fv₂
            (fun es ok => meetS_pos ops dops esem hm' hS tag ntag nfields negs lineT lineS a _ _ fv₁ fv₂ xs es pre _ _ ys
              (fun o ho => (fsem_lookup nsome o).mpr ho)
              (fun x mx => by
                rcases List.mem_append.mp mx with mx | mx
                · exact Or.inl mx
                · simp at mx; subst mx; exact Or.inr rfl)
              (fun y my => List.mem_cons_of_mem _ my) above ok)
            fun acc' => ih xs ys (by omega) sxs (pre ++ [(Term.atom a, .tuple #[t₂, boolAtom o₂])]) acc'
              (by rw [hpre]; simp) (fun x mx y my => by
                have hy : y ∈ (Term.atom a, Term.tuple #[t₁, boolAtom o₁]) :: xs ++
                    (Term.atom a, Term.tuple #[t₂, boolAtom o₂]) :: ys := by
                  rcases List.mem_append.mp my with my | my <;> simp [my]
                rcases List.mem_append.mp mx with mx | mx
                · exact below x mx y hy
                · simp at mx; subst mx; exact above y my)
        · -- the key is only in the negated literal
          have lt : Term.compare (Term.fuel (.atom b) (.atom a)) (.atom b) (.atom a) = .lt :=
            Lynx.Term.compare_gt_iff_lt.mp cmp
          have above : ∀ y ∈ (Term.atom a, Term.tuple #[t₁, boolAtom o₁]) :: xs,
              Term.compare (Term.fuel (.atom b) y.1) (.atom b) y.1 = .lt := by
            intro y my
            rcases List.mem_cons.mp my with rfl | my
            · exact lt
            · exact cmp_lt_trans lt (head₁ y my)
          have nsome := negOwn b _ ys rfl
          have next := fun acc' => ih ((.atom a, .tuple #[t₁, boolAtom o₁]) :: xs) ys (by simp; omega) s₁
            (pre ++ [(Term.atom b, .tuple #[t₂, boolAtom o₂])]) acc' (by rw [hpre]; simp)
            (fun x mx y my => by
              rcases List.mem_append.mp mx with mx | mx
              · refine below x mx y ?_
                simp only [List.mem_append, List.mem_cons] at my ⊢
                rcases my with my | my
                · exact Or.inl my
                · exact Or.inr (Or.inr my)
              · simp at mx; subst mx
                rcases List.mem_append.mp my with my | my
                · exact above y my
                · exact head₂ y my)
          have step : ∀ es, MeetSound E den m S tag ntag nfields negs es
                (pre ++ [(Term.atom b, .tuple #[t₂, boolAtom o₂])]) ((.atom a, .tuple #[t₁, boolAtom o₁]) :: xs) ys →
              MeetSound E den m S tag ntag nfields negs
                ((.atom b, tagField tag, some (.tuple #[t₂, boolAtom o₂]), (.atom a, .tuple #[t₁, boolAtom o₁]) :: xs) :: es)
                pre ((.atom a, .tuple #[t₁, boolAtom o₁]) :: xs) ((.atom b, .tuple #[t₂, boolAtom o₂]) :: ys) :=
            fun es ok => meetS_neg ops dops esem hm' hS tag ntag gt nfields negs lineT lineS b _ fv₂ _ ys es pre
              (fun o ho => (fsem_lookup nsome o).mpr ho)
              (fun y my => by
                rcases List.mem_append.mp my with my | my
                · exact above y my
                · exact head₂ y my) ok
          by_cases tc : tag = .atom "closed"
          · subst tc
            cases o₂
            · refine Or.inl ?_
              rw [Elixir.Module.Types.Descr.«map_line_disjoint/6».eq_def]
              simp [fieldsTerm, Term.list, Erlang.erlang.«==/2», Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp,
                boolAtom, Lynx.Except.andAlso, Erlang.erlang.«not/1»]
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
              exact viaField _ _ _ _ _ ys fd₁ fv₂ step next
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
            exact viaField _ _ _ _ _ ys fd₁ fv₂ step next

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

variable {E : Term → Prop} {K : Nat} {V : Type} {den : Term → V → Prop} {Safe : List (Term × Term) → Prop}

theorem domKind_mem (k : Fin 11) : domKind k ∈ domainKinds := by
  revert k; decide

/-- `map_line_empty?/4` answers `true` only when its negations cover every map of the line. -/
theorem line_sound (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSoundS E K V den Safe) (jops : ElemDisj E K)
    {m : Nat} (hm : K + 3 ≤ m) {S : List (Term × Term)} (hS : Safe S) :
    ∀ negs : List Term, (∀ t ∈ negs, MapLitV E t) → ∀ tag : Term, TagV E tag →
      ∀ l, FieldsV E l → Elixir.Module.Types.Descr.«map_line_negs_empty?/4» (D m) tag (fieldsTerm l)
        (Term.list negs) (.map S) = .ok (.atom "true") → ∀ w, MSem den tag l w → CovM den negs w := by
  intro negs
  induction negs with
  | nil =>
    intro _ tag _ l _ run
    rw [Elixir.Module.Types.Descr.«map_line_negs_empty?/4».eq_def] at run
    simp at run
  | cons N rest ih =>
    intro lits tag gt l sl run w hw
    obtain ⟨k, ntag, nl, rfl, gn, snl⟩ := lits _ List.mem_cons_self
    have lits' : ∀ t ∈ rest, MapLitV E t := fun t m => lits t (List.mem_cons_of_mem _ m)
    have later : CovM den rest w → CovM den (.tuple #[.integer k, ntag, fieldsTerm nl] :: rest) w :=
      fun ⟨N, mN, hN⟩ => ⟨N, List.mem_cons_of_mem _ mN, hN⟩
    by_cases top : ntag = .atom "open" ∧ nl = []
    · obtain ⟨rfl, rfl⟩ := top
      exact ⟨_, List.mem_cons_self, nsem_lit.mpr ⟨fun s => fsem_nil.mpr (Or.inl rfl), fun k i => Or.inl rfl⟩⟩
    by_cases skip : tag = .atom "open" ∧ ntag = .atom "closed"
    · obtain ⟨rfl, rfl⟩ := skip
      rw [list_cons, Elixir.Module.Types.Descr.«map_line_negs_empty?/4».eq_def] at run
      exact later (ih lits' _ gt l sl (by simpa using run) w hw)
    by_cases cov : CovM den rest w
    · exact later cov
    have lineS := fun l' (sl' : FieldsV E l') r w' (hw' : MSem den tag l' w') => ih lits' tag gt l' sl' r w' hw'
    have hl : ∀ e ∈ l, FieldValue E e.2 := fun e me => (sl.1 e me).2
    have hnl : ∀ e ∈ nl, FieldValue E e.2 := fun e me => (snl.1 e me).2
    have ih' := map_line_total ops dops jops S rest fun t mt => (lits' t mt).plain
    have ops' := ops.mono (Nat.le_add_right K 3)
    have dops' := dops.mono (Nat.le_add_right K 3)
    have lineT : ∀ l', FieldsV E l' → ∃ b : Bool, Elixir.Module.Types.Descr.«map_line_negs_empty?/4» (D m) tag
        (fieldsTerm l') (Term.list rest) (.map S) = .ok (boolAtom b) := fun l' sl' => by
      obtain ⟨b, hb⟩ := ih' tag gt.plain l' fun e me => (sl'.1 e me).2
      exact ⟨b, hb m hm⟩
    obtain ⟨bc, runc, incl⟩ := check_sound ops dops esem (m := m) (by omega) hS gt gn skip
    obtain ⟨c, hor, hc⟩ := walk_choice (tag := tag) (ntag := ntag)
    obtain ⟨bk, hk⟩ := ih' tag gt.plain l hl
    have hk' := hk m hm
    dsimp only at hk'
    -- the remaining negations answer `false`, as they do not cover the map
    have nk : bk = Bool.false := by
      cases bk
      · rfl
      · exact absurd (lineS l sl (by simpa [boolAtom] using hk') w hw) cov
    subst nk
    -- so the negated literal holds the map
    refine ⟨_, List.mem_cons_self, ?_⟩
    have falseRun : ∀ (hf : bc = Bool.false → Bool.false = Bool.false) ht hw',
        Elixir.Module.Types.Descr.«map_line_negs_empty?/4» (D m) tag (fieldsTerm l)
          (Term.list (.tuple #[.integer k, ntag, fieldsTerm nl] :: rest)) (.map S) = .ok (boolAtom Bool.false) :=
      fun hf ht hw' => line_general top skip runc hor hk' hf ht hw'
    cases bc
    · rw [falseRun (fun _ => rfl) (fun h => nomatch h) (fun h => nomatch h)] at run
      simp [boolAtom] at run
    cases c
    · rcases fields_total ops' dops' S gt.plain gn.plain (Term.list rest) l hl (fun l' hl' => ih' tag gt.plain l' hl') _ l
          nl (Nat.le_refl _) hl hnl with ⟨b, hb⟩ | hb
      · have r := line_general (k := k) (b := b) top skip runc hor hk' (fun h => nomatch h) (fun _ h => nomatch h)
          (fun _ _ => Or.inl (hb m hm))
        rw [r] at run
        cases b
        · simp [boolAtom] at run
        have walk : Elixir.Module.Types.Descr.«map_line_fields_empty?/7» (D m) (fieldsTerm l) (fieldsTerm nl) tag ntag
            (fieldsTerm l) (Term.list rest) (.map S) = .ok (.atom "true") := by simpa [boolAtom] using hb m hm
        have keys := fields_sound ops dops esem.toElemSound (by omega) hS gt gn sl lineS snl hw cov _ [] l [] nl (Nat.le_refl _)
          (by simp) (by simp) (by simp) walk
        have tin := incl rfl
        refine nsem_lit.mpr ⟨fun s => ?_, fun k i => tin _ (domKind_mem k) _ (hw.doms k i)⟩
        by_cases hs : ∃ e ∈ l ++ nl, e.1 = Term.atom s
        · obtain ⟨e, me, es⟩ := hs
          exact keys e me s es
        · have n₁ : mapLookup l (.atom s) = Option.none := lookup_none fun e me eq => hs ⟨e, by simp [me], eq⟩
          have n₂ : mapLookup nl (.atom s) = Option.none := lookup_none fun e me eq => hs ⟨e, by simp [me], eq⟩
          have := hw s
          simp only [FSem, n₁] at this
          simp only [FSem, n₂]
          exact tin "atom" (by simp [domainKinds]) _ this
      · rw [falseRun (fun _ => rfl) (fun _ h => nomatch h) (fun _ _ => Or.inr ⟨hb m hm, rfl⟩)] at run
        simp [boolAtom] at run
    · have tagOk := hc.mp rfl
      rcases disjoint_total ops jops S gt.plain gn.plain _ l nl (Nat.le_refl _) hl hnl [] (by simp) with dis | ⟨es, hes, r6⟩
      · rw [falseRun (fun _ => rfl) (fun _ _ => ⟨_, by simpa [entriesTerm] using dis m hm, Or.inl ⟨rfl, rfl⟩⟩)
          (fun _ h => nomatch h)] at run
        simp [boolAtom] at run
      obtain ⟨b5, h5⟩ := meet5_total ops' dops' S tag (Term.list rest) (fun l' hl' => ih' tag gt.plain l' hl') es hes []
        (by simp)
      have r := line_general (k := k) (b := b5) top skip runc hor hk' (fun h => nomatch h)
        (fun _ _ => ⟨_, by simpa [entriesTerm] using r6 m hm, Or.inr ⟨es, rfl, by simpa [fieldsTerm] using h5 m hm⟩⟩)
        (fun _ h => nomatch h)
      rw [r] at run
      cases b5
      · simp [boolAtom] at run
      have meetRun := h5 m hm
      rcases align_sound ops dops esem.toElemSound jops hm hS tag ntag gt gn tagOk rest lineT lineS nl snl _ l nl (Nat.le_refl _) sl
          [] [] (by simp) (by simp) with dis | ⟨es', r6', ok⟩
      · have := (r6 m hm).symm.trans dis
        simp [entriesTerm] at this
        cases es <;> simp [Term.list] at this
      · have same : entriesTerm es = entriesTerm es' := by
          have := (r6 m hm).symm.trans r6'
          simpa using this
        rcases ok [] (by simpa using sl) (by simp) (by simp) (by simp)
            (by rw [← same]; simpa [fieldsTerm, boolAtom] using meetRun) w (by simpa using hw) with h | h
        · exact nsem_lit.mpr h
        · exact absurd h cov

/-- `init_map_line_empty?/4` answers `true` only when its negations cover every map of the line. -/
theorem init_sound (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSoundS E K V den Safe) (jops : ElemDisj E K)
    {m : Nat} (hm : K + 4 ≤ m)
    {S : List (Term × Term)} (hS : Safe S) {tag : Term} (gt : TagV E tag) {l : List (Term × Term)}
    (sl : FieldsV E l) {negs : List Term} (lits : ∀ t ∈ negs, MapLitV E t)
    (run : Elixir.Module.Types.Descr.«map_line_empty?/4» (D m) tag (fieldsTerm l) (Term.list negs)
      (.map S) = .ok (.atom "true")) :
    ∀ w, MSem den tag l w → CovM den negs w := by
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show 1 ≤ m by omega)
  classical
  have each₀ : ∀ x ∈ l.map (fun e => Term.tuple #[e.1, e.2]), ∃ b : Bool,
      Elixir.Module.Types.Descr.«-map_line_empty?/4-fun-0-/2» (D n) (.map S) x = .ok (boolAtom b) ∧
        (b = Bool.true → reqEmpty den x = Bool.true) := by
    intro x mx
    obtain ⟨e, me, rfl⟩ := List.mem_map.mp mx
    obtain ⟨t, o, ho, ht⟩ := (sl.1 e me).2
    rw [ho]
    cases o
    · obtain ⟨b, hb⟩ := ops.empty ht S
      have run := hb n (by omega)
      refine ⟨b, ?_, fun h => ?_⟩
      · simp only [Elixir.Module.Types.Descr.«-map_line_empty?/4-fun-0-/2», boolAtom, Bool.false_eq_true,
          ite_false]
        rw [run]
        cases b <;> simp [boolAtom]
      · subst h
        simpa [reqEmpty, boolAtom] using esem.sound ht hS (by omega) run
    · exact ⟨Bool.false, by simp [Elixir.Module.Types.Descr.«-map_line_empty?/4-fun-0-/2», boolAtom], by simp⟩
  let res : Term → Bool := fun x =>
    if h : x ∈ l.map (fun e => Term.tuple #[e.1, e.2]) then Classical.choose (each₀ x h) else Bool.false
  have hres : ∀ x (mx : x ∈ l.map (fun e => Term.tuple #[e.1, e.2])), res x = Classical.choose (each₀ x mx) :=
    fun x mx => by simp only [res, dite_eq_left mx]
  have res_req : ∀ x ∈ l.map (fun e => Term.tuple #[e.1, e.2]), res x = Bool.true → reqEmpty den x = Bool.true :=
    fun x mx h => (Classical.choose_spec (each₀ x mx)).2 (by rw [← hres x mx]; exact h)
  have each : ∀ x ∈ l.map (fun e => Term.tuple #[e.1, e.2]),
      Elixir.Module.Types.Descr.«-map_line_empty?/4-fun-0-/2» (D n) (.map S) x = .ok (boolAtom (res x)) := by
    intro x mx
    rw [hres x mx]
    exact (Classical.choose_spec (each₀ x mx)).1
  have anyRun := any_list (D (n + 1)) _ _ _ res _ fun x mx => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_line_empty?/4-fun-0-/1».pure]
    exact each x mx
  rw [Elixir.Module.Types.Descr.«map_line_empty?/4».eq_def] at run
  simp only [fieldsTerm] at anyRun run
  simp only [pure_bind, anyRun] at run
  intro w hw
  cases hany : (l.map fun e => Term.tuple #[e.1, e.2]).any res
  · rw [hany] at run
    have avoid := avoids_negs_run (n + 1) l negs sl.opt fun N m => (lits N m).opt
    simp only [fieldsTerm] at avoid
    have negsRun : Elixir.Module.Types.Descr.«map_line_negs_empty?/4» (D (n + 1)) tag
        (Term.list (l.map fun e => Term.tuple #[e.1, e.2])) (Term.list negs) (.map S) = .ok (.atom "true") := by
      cases hav : (!negs.isEmpty && negs.all (avoidRes l)) <;> rw [hav] at avoid <;>
        simp [boolAtom, Lynx.Except.orElse, avoid] at run
      exact run
    have := line_sound ops dops esem jops (show K + 3 ≤ n + 1 by omega) hS negs lits tag gt l sl
      (by simpa [fieldsTerm] using negsRun) w hw
    exact this
  · exfalso
    obtain ⟨x, mx, rx⟩ := List.any_eq_true.mp hany
    have rx := res_req x mx rx
    obtain ⟨e, me, rfl⟩ := List.mem_map.mp mx
    obtain ⟨t, o, ho, ht⟩ := (sl.1 e me).2
    obtain ⟨s, es⟩ := (sl.1 e me).1
    have look := lookup_of_mem sl me es
    have := hw s
    unfold FSem at this
    rw [look, ho] at this
    simp only at this
    rw [fieldSem_mk] at this
    rw [ho] at rx
    cases o
    · simp [reqEmpty, boolAtom] at rx
      rcases this with ⟨-, h⟩ | ⟨y, -, hy⟩
      · cases h
      · exact rx y hy
    · simp [reqEmpty] at rx

/-- `map_bdd_empty?/4` answers `true` only when no map along the path, outside the negations, satisfies the BDD. -/
theorem map_bdd_sound (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSoundS E K V den Safe) (jops : ElemDisj E K)
    {m : Nat} (hm : K + 4 ≤ m) (S : List (Term × Term)) (hS : Safe S) {ok : Term → Prop} {r : Term} (wr : Bdd ok r) :
    (∀ t, ok t → MapLitV E t) → ∀ pos negs, MapPosV E pos → (∀ t ∈ negs, MapLitV E t) →
      Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "map") pos (Term.list negs) r (.atom "bdd_top") (.map S) = .ok (.atom "true") →
      ValUnsatM E den pos negs r := by
  refine Bdd.induction (P := fun ok r => (∀ t, ok t → MapLitV E t) → ∀ pos negs, MapPosV E pos →
    (∀ t ∈ negs, MapLitV E t) →
    Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "map") pos (Term.list negs) r (.atom "bdd_top") (.map S) = .ok (.atom "true") →
    ValUnsatM E den pos negs r) ?_ ?_ ?_ ?_ ok r wr
  · intro ok _ pos negs hp lits run w hw nn
    obtain ⟨tag, l, rfl, gt, sl⟩ := hp
    rw [lines_top, line_empty_map] at run
    obtain ⟨N, mN, hN⟩ := init_sound ops dops esem jops (by omega) hS gt sl lits run w (inPosM_iff.mp hw)
    exact (nn N mN hN).elim
  · intro ok _ pos negs _ _ _ w _ _
    rfl
  · intro ok k x y okl okLit pos negs hp lits run w hw nn
    have hl := okLit _ okl
    rw [eval_leaf]
    cases e : valM E den w (.tuple #[.integer k, x, y])
    · rfl
    exfalso
    have hlit := valM_lit ops dops esem.toElemSound hl e
    rw [lines_leaf, line_inter_map] at run
    rcases (inter_val ops dops esem.toElemSound hS hp hl).imp (And.imp_left fun e => e m (by omega)) (Exists.imp fun _ => And.imp_left fun r => r m (by omega)) with ⟨empty, disj⟩ | ⟨pos', r', hp', sem'⟩
    · exact disj w hw hlit
    obtain ⟨tag, l, rfl, gt, sl⟩ := hp'
    simp [r', line_empty_map] at run
    obtain ⟨N, mN, hN⟩ := init_sound ops dops esem jops (by omega) hS gt sl lits run w
      (inPosM_iff.mp ((sem' w).mpr ⟨hw, hlit⟩))
    exact nn N mN hN
  · intro ok h lit c u d leaf okl hc hu hd ic iu idd okLit pos negs hp lits run w hw nn
    have hl := okLit _ okl
    have okLit' : ∀ t, Above ok lit t → MapLitV E t := fun t ht => okLit t ht.1
    have hp₀ := hp
    obtain ⟨tag, l, rfl, gt, sl⟩ := hp
    rw [Elixir.Module.Types.Descr.«bdd_lines_empty?/6».eq_def] at run
    simp only [line_inter_map] at run
    rcases (inter_val ops dops esem.toElemSound hS hp₀ hl).imp (And.imp_left fun e => e m (by omega)) (Exists.imp fun _ => And.imp_left fun r => r m (by omega)) with ⟨empty, disj⟩ | ⟨pos2, r2, hp2, sem2⟩
    · simp only [empty, Lynx.Except.andAlso_eq_true, Lynx.Except.ok_bind] at run
      obtain ⟨⟨rd, -⟩, ru⟩ := run
      have nl : valM E den w lit = Bool.false := by
        cases e : valM E den w lit
        · rfl
        · exact (disj w hw (valM_lit ops dops esem.toElemSound hl e)).elim
      have ed := idd okLit' _ (lit :: negs) hp₀ (fun t mt => by
        rcases List.mem_cons.mp mt with rfl | mt
        · exact hl
        · exact lits t mt) (by rwa [list_cons]) w hw (fun N mN hN => by
          rcases List.mem_cons.mp mN with rfl | mN
          · rw [valM_true hl hN] at nl; cases nl
          · exact nn N mN hN)
      have eu := iu okLit' _ negs hp₀ lits ru w hw nn
      simp [eval_node, nl, ed, eu]
    · have hp2' := hp2
      obtain ⟨tag2, l2, rfl, -⟩ := hp2
      simp only [r2, Lynx.Except.andAlso_eq_true, Lynx.Except.ok_bind] at run
      obtain ⟨⟨rd, rc⟩, ru⟩ := run
      have eu := iu okLit' _ negs hp₀ lits ru w hw nn
      cases e : valM E den w lit
      · have ed := idd okLit' _ (lit :: negs) hp₀ (fun t mt => by
          rcases List.mem_cons.mp mt with rfl | mt
          · exact hl
          · exact lits t mt) (by rwa [list_cons]) w hw (fun N mN hN => by
            rcases List.mem_cons.mp mN with rfl | mN
            · rw [valM_true hl hN] at e; cases e
            · exact nn N mN hN)
        simp [eval_node, e, ed, eu]
      · have ec := ic okLit' _ negs hp2' lits rc w ((sem2 w).mpr ⟨hw, valM_lit ops dops esem.toElemSound hl e⟩) nn
        simp [eval_node, e, ec, eu]

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Map emptiness is exact under seen sets of higher BDDs. -/

variable {nd : Term} {E Ein : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

theorem lh_pair (a b : Term) : lh (.tuple #[a, b]) = max (lh a) (lh b) := by
  show lh (.tuple ⟨[a, b]⟩) = _
  rw [lh]

theorem lh_fields_mem {l : List (Term × Term)} {e : Term × Term} (me : e ∈ l) {t : Term} {o : Bool}
    (he : e.2 = .tuple #[t, boolAtom o]) : lh t ≤ lh (fieldsTerm l) := by
  have := lh_list_mem (l := l.map fun e => .tuple #[e.1, e.2]) (List.mem_map.mpr ⟨e, me, rfl⟩)
  rw [he, lh_pair, lh_pair] at this
  exact Nat.le_trans (by omega) this

theorem lh_litM {k : Int} {tag : Term} {l : List (Term × Term)} (_g : TagV E tag)
    (top : ¬(tag = .atom "open" ∧ l = [])) :
    lh (.tuple #[.integer k, tag, fieldsTerm l]) = max (lh tag) (lh (fieldsTerm l)) + 1 :=
  lh_leaf _ _ _ (fun ⟨h₁, h₂⟩ => top ⟨h₁, fieldsTerm_eq_nil.mp h₂⟩)
    (fun ⟨_, _, h⟩ => fieldsTerm_ne_atom l "term" h)
    (by rintro ⟨-, r, a, h⟩; cases l <;> simp [fieldsTerm, Term.list] at h)
    (by rintro ⟨r, a, -, -, h⟩; cases l <;> simp [fieldsTerm, Term.list] at h)

/-- Map literals other than the top one are one higher than their parts. -/
theorem mlit_litZ {k a b : Term} (h : MLit E (.tuple #[k, a, b])) : litZ a b = Bool.false := by
  obtain ⟨⟨k', tag, l, e, g, -⟩, nt, -⟩ := h
  obtain ⟨-, rfl, rfl⟩ := tuple3_inj e
  unfold litZ
  split
  · rename_i r a b h; cases l <;> simp [fieldsTerm, Term.list] at h
  · rfl

theorem mlit_lh_eq {k a b : Term} (h : MLit E (.tuple #[k, a, b])) : lh (.tuple #[k, a, b]) = max (lh a) (lh b) + 1 := by
  obtain ⟨⟨k', tag, l, e, g, -⟩, nt, -⟩ := h
  obtain ⟨-, e₂, e₃⟩ := tuple3_inj e
  have top : ¬(tag = .atom "open" ∧ l = []) := fun ⟨h₁, h₂⟩ => nt ⟨_, by rw [e, h₁, h₂]; rfl⟩
  rw [e, lh_litM g top, ← e₂, ← e₃]

theorem mlit_lh {t : Term} (h : MLit E t) : 1 ≤ lh t ∧ ∀ (k : Int) (tag : Term) (l : List (Term × Term)),
    t = .tuple #[.integer k, tag, fieldsTerm l] →
      (∀ e ∈ l, ∀ u o, e.2 = .tuple #[u, boolAtom o] → lh u < lh t) ∧ ∀ e ∈ domFields tag, lh e.2 < lh t := by
  obtain ⟨⟨k, tag, l, rfl, g, sl⟩, nt, key⟩ := h
  have e₀ := mlit_lh_eq ⟨⟨k, tag, l, rfl, g, sl⟩, nt, key⟩
  refine ⟨by rw [e₀]; omega, fun k' tag' l' e => ?_⟩
  obtain ⟨-, e₂, e₃⟩ := tuple3_inj e
  have := fieldsTerm_inj e₃
  subst this e₂
  refine ⟨fun x mx u o hx => ?_, fun x mx => ?_⟩
  · have := lh_fields_mem mx hx; rw [e₀]; omega
  · rcases g with rfl | rfl | ⟨dl, rfl, -⟩
    · simp [domFields] at mx
    · simp [domFields] at mx
    · rw [domFields_fieldsTerm] at mx
      have := lh_list_mem (l := dl.map fun e => .tuple #[e.1, e.2]) (List.mem_map.mpr ⟨x, mx, rfl⟩)
      rw [lh_pair] at this
      have le : lh x.2 ≤ lh (fieldsTerm dl) := Nat.le_trans (by omega) this
      rw [e₀]; omega

/-- Literals of map BDDs are no higher than the BDD. -/
theorem mbdd_lh_le {ok : Term → Prop} {x : Term} (wx : Bdd ok x) (lits : ∀ t, ok t → MLit E t) :
    ∀ M, lh x ≤ M → Bdd (fun t => ok t ∧ lh t ≤ M) x := by
  revert lits
  refine Bdd.induction (P := fun ok x => (∀ t, ok t → MLit E t) → ∀ M, lh x ≤ M → Bdd (fun t => ok t ∧ lh t ≤ M) x)
    ?_ ?_ ?_ ?_ ok x wx
  · intro _ _ _ _; exact Bdd.top
  · intro _ _ _ _; exact Bdd.bot
  · intro ok k x y okl _ M le
    exact Bdd.leaf_iff.mpr ⟨okl, le⟩
  · intro ok h lit c u d leaf okl hc hu hd ic iu idd lits M le
    obtain ⟨k, a, b, rfl⟩ := leaf
    have hl := mlit_lh_eq (lits _ okl)
    have nd := lh_node (.integer h) (.integer k) a b c u d (mlit_litZ (lits _ okl))
    change lh (.tuple ⟨[.integer h, .tuple ⟨[.integer k, a, b]⟩, c, u, d]⟩) ≤ M at le
    have hlit : lh (.tuple #[.integer k, a, b]) ≤ M := by omega
    have hc' : lh c ≤ M ∧ lh u ≤ M ∧ lh d ≤ M := by omega
    have lits' : ∀ t, Above ok (.tuple #[.integer k, a, b]) t → MLit E t := fun t ht => lits t ht.1
    refine Bdd.node_iff.mpr ⟨⟨k, _, _, rfl⟩, ⟨okl, hlit⟩, ?_, ?_, ?_⟩
    · exact (ic lits' M hc'.1).mono fun t ht => ⟨⟨ht.1.1, ht.2⟩, ht.1.2⟩
    · exact (iu lits' M hc'.2.1).mono fun t ht => ⟨⟨ht.1.1, ht.2⟩, ht.1.2⟩
    · exact (idd lits' M hc'.2.2).mono fun t ht => ⟨⟨ht.1.1, ht.2⟩, ht.1.2⟩

theorem mbdd_lh {x : Term} (wx : Bdd (MLit E) x) (nt : x ≠ .atom "bdd_top") (nb : x ≠ .atom "bdd_bot") :
    1 ≤ lh x := by
  rcases wx.shape with rfl | rfl | ⟨k, a, b, rfl⟩ | ⟨h, lit, c, u, d, rfl⟩
  · exact absurd rfl nt
  · exact absurd rfl nb
  · exact (mlit_lh (Bdd.leaf_iff.mp wx)).1
  · obtain ⟨⟨k, a, b, rfl⟩, okl, -⟩ := Bdd.node_iff.mp wx
    have := mlit_lh_eq okl
    have := lh_node (.integer h) (.integer k) a b c u d (mlit_litZ okl)
    change 1 ≤ lh (.tuple ⟨[.integer h, .tuple ⟨[.integer k, a, b]⟩, c, u, d]⟩)
    omega

theorem map_empty_step {d : Dispatcher} {x : Term} {S : List (Term × Term)}
    (fresh : S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom "map") x) e.1) (.cons (.atom "map") x) e.1 = .eq)) = Bool.false) :
    Elixir.Module.Types.Descr.«map_empty?/2» d x (.map S) =
      Elixir.Module.Types.Descr.«bdd_lines_empty?/6» d (.atom "map") (.tuple #[.atom "open", .nil]) .nil x (.atom "bdd_top") (.map (S ++ [(.cons (.atom "map") x, .atom "true")])) := by
  unfold Elixir.Module.Types.Descr.«map_empty?/2» Elixir.Module.Types.Descr.«bdd_empty?/3»
      Elixir.Module.Types.Descr.«bdd_line_top/1»
  simp [Elixir.Module.Types.Descr.«empty_bdd_seen_key/2», Erlang.erlang.«is_map_key/2», fresh,
    Term.false, Erlang.maps.«put/3», mapPut_fresh fresh]

theorem mlit_ok {t : Term} (h : MLit E t) : MapOk E t := by
  obtain ⟨⟨k, tag, l, rfl, g, sl⟩, nt, -⟩ := h
  exact ⟨⟨k, tag, l, rfl, g.plain, fun e me => (sl.1 e me).2⟩, nt⟩

theorem init_open_nil (d : Dispatcher) (S : Term) :
    Elixir.Module.Types.Descr.«map_line_empty?/4» d (.atom "open") .nil .nil S = .ok (.atom "false") := by
  rw [Elixir.Module.Types.Descr.«map_line_empty?/4».eq_def]
  simp [Erlang.lists.«any/2», Lynx.Except.orElse, Erlang.erlang.«is_function/2»,
    Elixir.Module.Types.Descr.«map_line_avoids_negs?/2»]
  rw [Elixir.Module.Types.Descr.«map_line_negs_empty?/4».eq_def]
  simp

theorem EF.jopsU (ef : EF nd E V den tl K) : ElemDisj E K :=
  ⟨fun ha hb S _ => let ⟨s, run, _⟩ := ef.sdisj S ha hb; ⟨s, fun m hm => run m (by omega)⟩⟩

/-- Disjointness under seen BDDs higher than the types is exact. -/
theorem EF.jsem (ef : EF nd E V den tl K) (N : Nat) : ElemDisjSem (EB E N) K V den (SafeN N) :=
  ⟨fun {a b S m s} ha hb hS hm run => by
    obtain ⟨s', run', ex⟩ := ef.sdisj S ha.1 hb.1
    rw [run' m hm] at run
    have : s' = s := by cases s <;> cases s' <;> simp_all [boolAtom]
    subst this
    exact ex N ha.2 hb.2 hS⟩

/-- Disjointness with no seen set is exact. -/
theorem EF.jsemZ (ef : EF nd E V den tl K) : ElemDisjSem E K V den (fun S => S = []) :=
  ⟨fun {a b S m s} ha hb hS hm run => by
    subst hS
    obtain ⟨s', run', ex⟩ := ef.sdisj [] ha hb
    rw [run' m hm] at run
    have : s' = s := by cases s <;> cases s' <;> simp_all [boolAtom]
    subst this
    exact ex (max (lh a) (lh b) + 1) (by omega) (by omega) (safeN_nil _)⟩

/-- Map types decide their emptiness exactly, when the seen BDDs are higher than them. -/
theorem map_empty_exact (ef : EF nd E V den tl K) {x : Term} (fx : MField E x) (S : List (Term × Term)) :
    ∃ b : Bool, (∀ m, K + 4 ≤ m → Elixir.Module.Types.Descr.«map_empty?/2» (D m) x (.map S) = .ok (boolAtom b)) ∧
      ∀ N, lh x < N → SafeN N S → (b = Bool.true ↔ ∀ w, denMF E den x w = Bool.false) := by
  have field : MapField E x := fx.imp id fun w => w.mono fun _ h => mlit_ok h
  obtain ⟨b, hb⟩ := map_total ef.opsU ef.dopsU ef.jopsU S field
  refine ⟨b, hb, fun N hx hS => ?_⟩
  have step := map_empty_step (d := D (K + 4)) (not_seen hS hx "map")
  have run := hb (K + 4) (Nat.le_refl _)
  dsimp only at run
  rw [step] at run
  have pos : ∀ {F : Term → Prop}, MapPosV F (.tuple #[.atom "open", .nil]) :=
    ⟨.atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩
  -- the top literal and BDDs without literals answer directly
  have direct : ∀ (c : Bool), Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D (K + 4)) (.atom "map") (.tuple #[.atom "open", .nil]) .nil x (.atom "bdd_top") (.map (S ++ [(.cons (.atom "map") x, .atom "true")])) = .ok (boolAtom c) →
      (c = Bool.true ↔ ∀ w, denMF E den x w = Bool.false) → (b = Bool.true ↔ ∀ w, denMF E den x w = Bool.false) := by
    intro c hc sem
    rw [hc] at run
    have : b = c := by cases b <;> cases c <;> simp_all [boolAtom]
    rw [this]; exact sem
  have someW : Nonempty (MW V) := ⟨fun _ => Option.none⟩
  rcases fx with ⟨k, rfl⟩ | wx
  · refine direct Bool.false ?_ ⟨fun h => absurd h (by decide), fun h => absurd (h (fun _ => Option.none))
      (by rw [denMF_top]; simp)⟩
    have merge : ∀ (mod name : String) (caps : Array Term),
        Erlang.orddict.«merge/3» (D (K + 4)) (.function false mod name 3 caps) .nil .nil = .ok .nil := by
      intro mod name caps; rw [Erlang.orddict.«merge/3».eq_def]; simp [Erlang.erlang.«is_function/2»]
    simp [Elixir.Module.Types.Descr.«bdd_lines_empty?/6», Elixir.Module.Types.Descr.«bdd_line_empty?/4»,
      Elixir.Module.Types.Descr.«bdd_line_intersection/4», Elixir.Module.Types.Descr.«map_line_intersection/3»,
      Elixir.Module.Types.Descr.«map_literal_intersection/6», boolAtom, merge, init_open_nil]
  by_cases top : x = .atom "bdd_top"
  · subst top
    refine direct Bool.false ?_ ⟨fun h => absurd h (by decide), fun h => absurd (h (fun _ => Option.none))
      (by rw [denMF_bdd wx]; simp)⟩
    simp [Elixir.Module.Types.Descr.«bdd_lines_empty?/6», Elixir.Module.Types.Descr.«bdd_line_empty?/4»,
      boolAtom, init_open_nil]
  by_cases bot : x = .atom "bdd_bot"
  · subst bot
    refine direct Bool.true ?_ ⟨fun _ w => by rw [denMF_bdd wx]; rfl, fun _ => rfl⟩
    simp [Elixir.Module.Types.Descr.«bdd_lines_empty?/6»,
      boolAtom]
  have one := mbdd_lh wx top bot
  have hS' := safe_put hS hx one "map"
  have ops := ef.ops (lh x) (by omega)
  have dops := ef.dops (lh x)
  have sem := ef.semS (lh x)
  have wb := mbdd_lh_le wx (fun _ h => h) (lh x) (Nat.le_refl _)
  have okLit : ∀ t, (MLit E t ∧ lh t ≤ lh x) → MapLitV (EB E (lh x)) t := by
    intro t ⟨ht, le⟩
    have hl := (mlit_lh ht).2
    obtain ⟨⟨k, tag, l, rfl, g, sl⟩, -, -⟩ := ht
    obtain ⟨hf, hd⟩ := hl k tag l rfl
    refine ⟨k, tag, l, rfl, ?_, fun e me => ⟨(sl.1 e me).1, ?_⟩, sl.2⟩
    · rcases g with rfl | rfl | ⟨dl, rfl, dv⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · refine Or.inr (Or.inr ⟨dl, rfl, fun e me => ⟨(dv.1 e me).1, (dv.1 e me).2, ?_⟩, dv.2⟩)
        have := hd e (by rw [domFields_fieldsTerm]; exact me); omega
    · obtain ⟨u, o, he, hu⟩ := (sl.1 e me).2
      exact ⟨u, o, he, hu, by have := hf e me u o he; omega⟩
  have agree : ∀ w, eval (valM (EB E (lh x)) den w) x = eval (valM E den w) x := fun w =>
    eval_ext wb fun t ht => by
      have h₁ := valM_iff ops dops sem.toElemSem (okLit t ht) (w := w)
      have h₂ := valM_iff ef.opsU ef.dopsU ef.semR ht.1.1 (w := w)
      cases e₁ : valM (EB E (lh x)) den w t <;> cases e₂ : valM E den w t <;> simp_all
  constructor
  · intro hbt w
    subst hbt
    rw [denMF_bdd wx]
    have v := map_bdd_sound ops dops sem.soundS (ef.jops (lh x)) (Nat.le_refl _) _ hS' wb okLit _ [] pos (by simp)
      (by simpa [boolAtom, Term.list] using run) w (inPosM_iff.mpr ⟨fun s => fsem_nil.mpr (Or.inl rfl), fun k i => Or.inl rfl⟩) (by simp)
    rwa [agree] at v
  · intro unsat
    have t := map_bdd_val ops dops sem (ef.jops (lh x)) (ef.jsem (lh x)) (Nat.le_refl _) _ hS' wb okLit _ [] pos (by simp)
      fun w _ _ => by rw [agree]; have := unsat w; rwa [denMF_bdd wx] at this
    simp only [Term.list] at t
    rw [t] at run
    cases b <;> simp_all [boolAtom]

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Plain operations on map types keep literal heights. -/

variable {nd : Term} {E Ein : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- BDDs of map literals below a positive height are below it. -/
theorem mbdd_lh_bound {ok : Term → Prop} {r : Term} (wr : Bdd ok r) {M : Nat}
    (lits : ∀ t, ok t → MLit E t ∧ lh t ≤ M) (top : 1 ≤ M) : lh r ≤ M := by
  revert lits top
  refine Bdd.induction (P := fun ok r => (∀ t, ok t → MLit E t ∧ lh t ≤ M) → 1 ≤ M → lh r ≤ M)
    ?_ ?_ ?_ ?_ ok r wr
  · intro _ _ top; simpa [lh] using top
  · intro _ _ top; simpa [lh] using top
  · intro ok k x y okl lits _
    exact (lits _ okl).2
  · intro ok h lit c u d leaf okl _ _ _ ic iu idd lits _
    obtain ⟨k, a, b, rfl⟩ := leaf
    have ⟨tl', le⟩ := lits _ okl
    have lits' : ∀ t, Above ok (.tuple #[.integer k, a, b]) t → MLit E t ∧ lh t ≤ M := fun t ht => lits t ht.1
    have hc := ic lits' (by omega)
    have hu := iu lits' (by omega)
    have hd := idd lits' (by omega)
    have hl := mlit_lh_eq tl'
    have hn := lh_node (.integer h) (.integer k) a b c u d (mlit_litZ tl')
    change lh (.tuple ⟨[.integer h, .tuple ⟨[.integer k, a, b]⟩, c, u, d]⟩) ≤ M
    omega

theorem mfield_mono {x : Term} (wx : Bdd (MLit E) x) {M : Nat} (le : lh x ≤ M) :
    Bdd (fun t => MLit E t ∧ lh t ≤ M) x :=
  (mbdd_lh_le wx (fun _ h => h) M le).mono fun _ h => h

/-- BDDs of map literals have a height. -/
theorem mbdd_pos {x : Term} (wx : Bdd (MLit E) x) : 1 ≤ lh x := by
  by_cases t : x = .atom "bdd_top"
  · subst t; simp [lh]
  by_cases b : x = .atom "bdd_bot"
  · subst b; simp [lh]
  · exact mbdd_lh wx t b

theorem mlh_top_leaf (k : Term) : lh (.tuple #[k, .atom "open", .nil]) = 0 := lh_leaf_top k

/-- Plain unions of map types. -/
theorem map_union_lh {x y : Term} (hx : MField E x) (hy : MField E y) :
    ∃ r, Elixir.Module.Types.Descr.«map_union/2» x y = .ok r ∧ MField E r ∧
      (∀ w, denMF E den r w = (denMF E den x w || denMF E den y w)) ∧ lh r ≤ max (lh x) (lh y) := by
  obtain ⟨r, run, fr, -, sem⟩ := map_union_field (den := den) hx hy
  refine ⟨r, run, fr, sem, ?_⟩
  rcases hx with ⟨k, rfl⟩ | wx
  · have e : Elixir.Module.Types.Descr.«map_union/2» (.tuple #[.integer k, .atom "open", .nil]) y =
        .ok (.tuple #[.integer k, .atom "open", .nil]) := by unfold Elixir.Module.Types.Descr.«map_union/2»; rfl
    rw [e] at run; cases run; rw [mlh_top_leaf]; omega
  rcases hy with ⟨k, rfl⟩ | wy
  · have nx := not_top_of_ok wx mlit_not
    have e : Elixir.Module.Types.Descr.«map_union/2» x (.tuple #[.integer k, .atom "open", .nil]) =
        .ok (.tuple #[.integer k, .atom "open", .nil]) := by
      unfold Elixir.Module.Types.Descr.«map_union/2»
      split
      · exact (nx _ rfl).elim
      · rename_i e; simp at e; subst e; rfl
      · rename_i h; exact (h _ rfl).elim
    rw [e] at run; cases run; rw [mlh_top_leaf]; omega
  obtain ⟨r', hr, okr, semr⟩ := union_ok wx wy
  rw [map_union_bdd (not_top_of_ok wx mlit_not) (not_top_of_ok wy mlit_not), hr] at run
  cases run
  exact mbdd_lh_bound (okr _ (mfield_mono wx (Nat.le_max_left _ _)) (mfield_mono wy (Nat.le_max_right _ _)))
    (fun _ h => h) (by have := mbdd_pos wx; omega)

/-- Plain intersections of map types. -/
theorem map_inter_lh {x y : Term} (hx : MField E x) (hy : MField E y) :
    ∃ r, Elixir.Module.Types.Descr.«map_intersection/2» x y = .ok r ∧ MField E r ∧
      (∀ w, denMF E den r w = (denMF E den x w && denMF E den y w)) ∧ lh r ≤ max (lh x) (lh y) := by
  rcases hx with ⟨k, rfl⟩ | wx
  · exact ⟨y, by unfold Elixir.Module.Types.Descr.«map_intersection/2»; rfl, hy, fun w => by simp [denMF_top],
      by omega⟩
  have nx := not_top_of_ok wx mlit_not
  rcases hy with ⟨k, rfl⟩ | wy
  · refine ⟨x, ?_, Or.inr wx, fun w => by simp [denMF_top], by omega⟩
    unfold Elixir.Module.Types.Descr.«map_intersection/2»
    split
    · exact (nx _ rfl).elim
    · simp_all
    · rename_i h₁ h₂; exact (h₂ _ rfl).elim
  · obtain ⟨r, hr, okr, semr⟩ := inter_ok wx wy
    have wr := okr _ wx wy
    refine ⟨r, by rw [map_intersection_bdd nx (not_top_of_ok wy mlit_not), hr], Or.inr wr, fun w => ?_, ?_⟩
    · rw [denMF_bdd wr, denMF_bdd wx, denMF_bdd wy, semr _ (valM_resp w)]
    · exact mbdd_lh_bound (okr _ (mfield_mono wx (Nat.le_max_left _ _)) (mfield_mono wy (Nat.le_max_right _ _)))
        (fun _ h => h) (by have := mbdd_pos wx; omega)

/-- Plain differences of map types: non-empty results keep heights. -/
theorem map_diff_lh {x y : Term} (fx : MField E x) (fy : MField E y) :
    ∃ w, Elixir.Module.Types.Descr.«map_difference/2» x y = .ok w ∧ MField E w ∧
      (∀ v, denMF E den w v = (denMF E den x v && !denMF E den y v)) ∧
      (w ≠ .atom "bdd_bot" → lh w ≤ max (lh x) (lh y)) := by
  obtain ⟨w₀, run₀, fw₀, sem₀⟩ := map_diff_val (den := den) fx fy
  refine ⟨w₀, run₀, fw₀, sem₀, fun nb => ?_⟩
  rcases fy with ⟨k, rfl⟩ | wy
  · have : w₀ = .atom "bdd_bot" := by
      have e : Elixir.Module.Types.Descr.«map_difference/2» x (.tuple #[.integer k, .atom "open", .nil]) =
          .ok (.atom "bdd_bot") := by unfold Elixir.Module.Types.Descr.«map_difference/2»; rfl
      rw [e] at run₀; cases run₀; rfl
    exact absurd this nb
  have ny := not_top_of_ok wy mlit_not
  rcases fx with ⟨kt, rfl⟩ | wx
  · rcases wy.shape with rfl | rfl | ⟨k', a, b, rfl⟩ | ⟨h, lit, c, u, d, rfl⟩
    · have e : Elixir.Module.Types.Descr.«map_difference/2» (.tuple #[.integer kt, .atom "open", .nil])
          (.atom "bdd_top") = .ok (.atom "bdd_bot") := by
        unfold Elixir.Module.Types.Descr.«map_difference/2»; simp [diff_leaf_top]
      rw [e] at run₀; cases run₀; exact absurd rfl nb
    · have e : Elixir.Module.Types.Descr.«map_difference/2» (.tuple #[.integer kt, .atom "open", .nil])
          (.atom "bdd_bot") = .ok (.tuple #[.integer kt, .atom "open", .nil]) := by
        unfold Elixir.Module.Types.Descr.«map_difference/2»; simp [diff_leaf_bot]
      rw [e] at run₀; cases run₀; omega
    all_goals
      obtain ⟨w, run, keep, sem⟩ := neg_ok wy
      rw [map_difference_neg ny _ rfl, run] at run₀
      cases run₀
      exact mbdd_lh_bound (keep _ (mfield_mono wy (Nat.le_max_right _ _))) (fun _ h => h)
        (by have := mbdd_lh wy (by simp) (by simp); omega)
  · obtain ⟨w, run, keep, sem⟩ := diff_ok wx wy
    rw [map_difference_bdd (not_top_of_ok wx mlit_not) ny, run] at run₀
    cases run₀
    exact mbdd_lh_bound (keep _ (mfield_mono wx (Nat.le_max_left _ _)) (mfield_mono wy (Nat.le_max_right _ _)))
      (fun _ h => h) (by have := mbdd_pos wx; omega)

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Map fields of element types: what the descr level needs of them. -/

variable {nd : Term} {E Ein : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- Map fields that compare equal hold the same maps. -/
theorem denMF_resp {x x' : Term} (fx : MField E x) (fx' : MField E x') (e : Term.compare (Term.fuel x x') x x' = .eq) (w : MW V) :
    denMF E den x w = denMF E den x' w := by
  rcases fx with ⟨k, rfl⟩ | wx
  · rcases fx' with ⟨k', rfl⟩ | wx'
    · rw [denMF_top, denMF_top]
    · exfalso
      obtain ⟨ys, rfl, ex⟩ : ∃ ys : Array Term, x' = .tuple ys ∧ True := by
        cases x' <;> rw [Term.compare_step] at e <;> simp [Compare.compareStep] at e
        exact ⟨_, rfl, trivial⟩
      rw [compare_tuple] at e
      obtain ⟨l⟩ := ys
      simp only [Ordering.then_eq_eq] at e
      match l, e with
      | [a, b, c], e =>
        simp only [List.compareLex_cons_cons, Ordering.then_eq_eq] at e
        obtain ⟨-, eb, ec, -⟩ := e.2
        obtain rfl := (compare_eq_atom b "open").mp (Lynx.Term.compare_eq_symm eb)
        obtain rfl := (compare_eq_nil c).mp (Lynx.Term.compare_eq_symm ec)
        exact not_top_of_ok wx' mlit_not a rfl
      | [], e => simp at e
      | [_], e => simp at e
      | [_, _], e => simp at e
      | _ :: _ :: _ :: _ :: _, e => simp at e
  · rcases fx' with ⟨k', rfl⟩ | wx'
    · exfalso
      obtain ⟨ys, rfl, -⟩ : ∃ ys : Array Term, x = .tuple ys ∧ True := by
        cases x <;> rw [Term.compare_step] at e <;> simp [Compare.compareStep] at e
        exact ⟨_, rfl, trivial⟩
      rw [compare_tuple] at e
      obtain ⟨l⟩ := ys
      simp only [Ordering.then_eq_eq] at e
      match l, e with
      | [a, b, c], e =>
        simp only [List.compareLex_cons_cons, Ordering.then_eq_eq] at e
        obtain ⟨-, eb, ec, -⟩ := e.2
        obtain rfl := (compare_eq_atom b "open").mp eb
        obtain rfl := (compare_eq_nil c).mp ec
        exact not_top_of_ok wx mlit_not a rfl
      | [], e => simp at e
      | [_], e => simp at e
      | [_, _], e => simp at e
      | _ :: _ :: _ :: _ :: _, e => simp at e
    · rw [denMF_bdd wx, denMF_bdd wx']
      exact eval_congr_cmp wx (valM_resp w) e

/-! Field-level deliverables for maps. -/

/-- F3: plain unions of map fields. -/
theorem map_field_union {x y : Term} (fx : MField E x) (fy : MField E y) :
    ∃ r, (∀ d, Elixir.Module.Types.Descr.«bare_union/3» d (.atom "map") x y = .ok r) ∧ MField E r ∧
      (∀ w, denMF E den r w = (denMF E den x w || denMF E den y w)) ∧ lh r ≤ max (lh x) (lh y) := by
  obtain ⟨r, run, fr, sem, le⟩ := map_union_lh (den := den) fx fy
  exact ⟨r, fun d => by simpa [Elixir.Module.Types.Descr.«bare_union/3»] using run, fr, sem, le⟩

/-- F3: plain intersections of map fields. -/
theorem map_field_inter {x y : Term} (fx : MField E x) (fy : MField E y) :
    ∃ r, (∀ d, Elixir.Module.Types.Descr.«bare_intersection/3» d (.atom "map") x y = .ok r) ∧ MField E r ∧
      (∀ w, denMF E den r w = (denMF E den x w && denMF E den y w)) ∧ lh r ≤ max (lh x) (lh y) := by
  obtain ⟨r, run, fr, sem, le⟩ := map_inter_lh (den := den) fx fy
  exact ⟨r, fun d => by simpa [Elixir.Module.Types.Descr.«bare_intersection/3»] using run, fr, sem, le⟩

/-- F3: plain differences of map fields. -/
theorem map_field_diff {x y : Term} (fx : MField E x) (fy : MField E y) :
    ∃ r, (∀ d, Elixir.Module.Types.Descr.«bare_difference/3» d (.atom "map") x y = .ok r) ∧ MField E r ∧
      (∀ w, denMF E den r w = (denMF E den x w && !denMF E den y w)) ∧
      (r ≠ .atom "bdd_bot" → lh r ≤ max (lh x) (lh y)) := by
  obtain ⟨r, run, fr, sem, le⟩ := map_diff_lh (den := den) fx fy
  exact ⟨r, fun d => by simpa [Elixir.Module.Types.Descr.«bare_difference/3»] using run, fr, sem, le⟩

/-- F4: optimized unions of map fields, the same at every call depth from `K + 2`. -/
theorem map_field_opt_unionU (ef : OptBase E V den K) (inc : ∀ {a}, Ein a → E a)
    {x y : Term} (fx : MField Ein x) (fy : MField Ein y) (S : List (Term × Term))
    (oe : OptSeen (OptUAt Ein Ein E V den K) S "map_union" (MLit Ein) (MLit Ein)) :
    ∃ r, (∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«opt_union/4» (D m) (.atom "map") x y (.map S) = .ok r) ∧
      MField E r ∧ ∀ w, denMF E den r w = (denMF E den x w || denMF E den y w) := by
  obtain ⟨r, run, fr, -, sem⟩ := opt_map_union_semU ef inc fx fy S oe
  exact ⟨r, fun m hm => by simpa [Elixir.Module.Types.Descr.«opt_union/4»] using run m hm, fr, sem⟩

/-- F4: optimized unions of map fields. -/
theorem map_field_opt_union (ef : OptBase E V den K) (inc : ∀ {a}, Ein a → E a) {m : Nat} (hm : K + 2 ≤ m)
    {x y : Term} (fx : MField Ein x) (fy : MField Ein y) (S : List (Term × Term))
    (oe : OptSeen (OptUAt Ein Ein E V den K) S "map_union" (MLit Ein) (MLit Ein)) :
    ∃ r, Elixir.Module.Types.Descr.«opt_union/4» (D m) (.atom "map") x y (.map S) = .ok r ∧ MField E r ∧
      ∀ w, denMF E den r w = (denMF E den x w || denMF E den y w) :=
  let ⟨r, run, fr, sem⟩ := map_field_opt_unionU ef inc fx fy S oe
  ⟨r, run m hm, fr, sem⟩

/-- F4: optimized intersections of map fields, the same at every call depth from `K + 3`. -/
theorem map_field_opt_interU (ef : OptBase E V den K) (inc : ∀ {a}, Ein a → E a) (tin : Ein (.atom "term"))
    (nin : Ein (.map [])) {x y : Term} (fx : MField Ein x) (fy : MField Ein y)
    (S : List (Term × Term)) (oe : OptSeen (OptIAt Ein Ein E V den K) S "map_intersection" (MLit Ein) (MLit Ein)) :
    ∃ r, (∀ m, K + 3 ≤ m → Elixir.Module.Types.Descr.«opt_intersection/4» (D m) (.atom "map") x y (.map S) = .ok r) ∧
      MField E r ∧ ∀ w, denMF E den r w = (denMF E den x w && denMF E den y w) := by
  obtain ⟨r, run, fr, sem⟩ := opt_map_inter_valU ef inc id tin nin (fun ha hb => ef.mopsE.bi (inc ha) (inc hb)) fx fy S oe
  exact ⟨r, fun m hm => by simpa [Elixir.Module.Types.Descr.«opt_intersection/4»] using run m hm, fr, sem⟩

/-- F4: optimized intersections of map fields. -/
theorem map_field_opt_inter (ef : OptBase E V den K) (inc : ∀ {a}, Ein a → E a) (tin : Ein (.atom "term"))
    (nin : Ein (.map [])) {m : Nat} (hm : K + 3 ≤ m) {x y : Term} (fx : MField Ein x) (fy : MField Ein y)
    (S : List (Term × Term)) (oe : OptSeen (OptIAt Ein Ein E V den K) S "map_intersection" (MLit Ein) (MLit Ein)) :
    ∃ r, Elixir.Module.Types.Descr.«opt_intersection/4» (D m) (.atom "map") x y (.map S) = .ok r ∧ MField E r ∧
      ∀ w, denMF E den r w = (denMF E den x w && denMF E den y w) :=
  let ⟨r, run, rest⟩ := map_field_opt_interU ef inc tin nin fx fy S oe; ⟨r, run m hm, rest⟩

/-- F4: optimized differences of map fields, the same at every call depth from `K + 1`; dropped results have no
maps. -/
theorem map_field_opt_diffU (ef : OptBase E V den K) (inc : ∀ {a}, Ein a → E a)
    {x y : Term} (fx : MField Ein x) (fy : MField Ein y) (S : List (Term × Term))
    (oe : OptSeen (OptAt E E E V den K) S "map_difference" (MField Ein) (MField Ein)) :
    ∃ r, (∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«opt_difference/4» (D m) (.atom "map") x y (.map S) = .ok r) ∧
      (kept (.atom "map", r) = Bool.true → MField E r ∧ ∀ w, denMF E den r w = (denMF E den x w && !denMF E den y w)) ∧
      (kept (.atom "map", r) = Bool.false → ∀ w, (denMF E den x w && !denMF E den y w) = Bool.false) := by
  obtain ⟨r, run, k, d⟩ := opt_map_diff_valU ef inc fx fy S oe
  refine ⟨r, fun m hm => ?_, k, d⟩
  obtain ⟨n, rfl, hn⟩ := succ_of_le hm
  simpa [Elixir.Module.Types.Descr.«opt_difference/4»] using run n hn

/-- F4: optimized differences of map fields; dropped results have no maps. -/
theorem map_field_opt_diff (ef : OptBase E V den K) (inc : ∀ {a}, Ein a → E a) {m : Nat} (hm : K + 1 ≤ m)
    {x y : Term} (fx : MField Ein x) (fy : MField Ein y) (S : List (Term × Term))
    (oe : OptSeen (OptAt E E E V den K) S "map_difference" (MField Ein) (MField Ein)) :
    ∃ r, Elixir.Module.Types.Descr.«opt_difference/4» (D m) (.atom "map") x y (.map S) = .ok r ∧
      (kept (.atom "map", r) = Bool.true → MField E r ∧ ∀ w, denMF E den r w = (denMF E den x w && !denMF E den y w)) ∧
      (kept (.atom "map", r) = Bool.false → ∀ w, (denMF E den x w && !denMF E den y w) = Bool.false) :=
  let ⟨r, run, rest⟩ := map_field_opt_diffU ef inc fx fy S oe; ⟨r, run m hm, rest⟩

/-- F5: map fields decide their emptiness exactly, when the seen BDDs are higher than them. -/
theorem map_field_empty (ef : EF nd E V den tl K) {x : Term} (fx : MField E x) (S : List (Term × Term)) :
    ∃ b : Bool, (∀ m, K + 4 ≤ m →
        Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom "map") x (.map S) = .ok (boolAtom b)) ∧
      ∀ N, lh x < N → SafeN N S → (b = Bool.true ↔ ∀ w, denMF E den x w = Bool.false) := by
  obtain ⟨b, run, sem⟩ := map_empty_exact ef fx S
  exact ⟨b, fun m hm => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using run m hm, sem⟩

/-! Disjointness checks of map types. -/

def TopM (x : Term) : Prop := x = .atom "bdd_top" ∨ ∃ k : Int, x = .tuple #[.integer k, .atom "open", .nil]

theorem map_walk_tops (m : Nat) {x y : Term} (hx : TopM x) (hy : TopM y) (S : Term) :
    Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "map") (.tuple #[.atom "open", .nil]) .nil x y S =
      .ok (.atom "false") := by
  have merge : ∀ (mod name : String) (caps : Array Term),
      Erlang.orddict.«merge/3» (D m) (.function false mod name 3 caps) .nil .nil = .ok .nil := by
    intro mod name caps; rw [Erlang.orddict.«merge/3».eq_def]; simp [Erlang.erlang.«is_function/2»]
  rcases hx with rfl | ⟨k, rfl⟩ <;> rcases hy with rfl | ⟨j, rfl⟩ <;>
  simp [Elixir.Module.Types.Descr.«bdd_lines_empty?/6», Elixir.Module.Types.Descr.«bdd_line_empty?/4»,
      Elixir.Module.Types.Descr.«bdd_line_intersection/4», Elixir.Module.Types.Descr.«map_line_intersection/3»,
      Elixir.Module.Types.Descr.«map_literal_intersection/6», merge, init_open_nil]

theorem msem_open_top (w : MW V) : MSem den (.atom "open") [] w :=
  ⟨fun _s => fsem_nil.mpr (Or.inl rfl), fun _k _i => Or.inl rfl⟩

/-- Walking the lines of a map BDD, continuing into another, decides exactly whether no map satisfies both. -/
theorem map_walk_exact {C : Term → Prop} {Safe : List (Term × Term) → Prop} (ops : ElemOk C K)
    (dops : ElemDiff C K) (esem : ElemSemS C K V den Safe) (jops : ElemDisj C K) (jsem : ElemDisjSem C K V den Safe)
    {S : List (Term × Term)} (hS : Safe S) {m : Nat} (hm : K + 4 ≤ m) {x y : Term} {okx oky : Term → Prop}
    (wx : Bdd okx x) (lx : ∀ t, okx t → MapLitV C t) (wy : Bdd oky y) (ly : ∀ t, oky t → MapLitV C t) :
    ∃ b : Bool, Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "map") (.tuple #[.atom "open", .nil])
        .nil x y (.map S) = .ok (boolAtom b) ∧
      (b = Bool.true ↔ ∀ w : MW V, (eval (valM C den w) x && eval (valM C den w) y) = Bool.false) := by
  have inter : ∀ p t, MapPosV C p → MapLitV C t →
      (Elixir.Module.Types.Descr.«bdd_line_intersection/4» (D m) (.atom "map") p t (.map S) = .ok (.atom "empty") ∧
          ∀ w : MW V, True → InPosM den p w → ¬NSem den t w) ∨
        ∃ p', MapPosV C p' ∧ (∃ a b, p' = .tuple #[a, b]) ∧
          Elixir.Module.Types.Descr.«bdd_line_intersection/4» (D m) (.atom "map") p t (.map S) = .ok p' ∧
          ∀ w : MW V, True → (InPosM den p' w ↔ InPosM den p w ∧ NSem den t w) := by
    intro p t hp ht
    rw [line_inter_map]
    rcases (inter_val ops dops esem.toElemSem.sound hS hp ht).imp (And.imp_left fun e => e m (by omega)) (Exists.imp fun _ => And.imp_left fun r => r m (by omega)) with ⟨run, none⟩ | ⟨p', run, hp', sem'⟩
    · exact Or.inl ⟨run, fun w _ => none w⟩
    · refine Or.inr ⟨p', hp', ?_, run, fun w _ => sem' w⟩
      obtain ⟨tag, l, rfl, -⟩ := hp'
      exact ⟨_, _, rfl⟩
  have hval : ∀ (w : MW V) t, MapLitV C t → (valM C den w t = Bool.true ↔ NSem den t w) :=
    fun w t ht => valM_iff ops dops esem.toElemSem ht
  have line : ∀ pos negs, MapPosV C pos → (∀ N ∈ negs, MapLitV C N) → ∃ b : Bool,
      Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "map") pos (Term.list negs) (.atom "bdd_top")
        (.atom "bdd_top") (.map S) = .ok (boolAtom b) ∧
      (b = Bool.true ↔ ∀ w : MW V, True → InPosM den pos w → (∀ N ∈ negs, ¬NSem den N w) →
        eval (valM C den w) (.atom "bdd_top") = Bool.false) := by
    intro pos negs hp hn
    obtain ⟨tag, l, rfl, gt, sl⟩ := hp
    rw [lines_top, line_empty_map]
    obtain ⟨b, hb⟩ := init_total ops dops jops S gt.plain (fun e me => (sl.1 e me).2) (fun t m => (hn t m).plain)
    have run := hb m (by omega)
    dsimp only at run
    refine ⟨b, run, ⟨fun e w _ hw hneg => ?_, fun h => ?_⟩⟩
    · subst e
      obtain ⟨N, mN, hN⟩ := init_sound ops dops esem jops hm hS gt sl hn (by simpa [boolAtom] using run) w
        (inPosM_iff.mp hw)
      exact absurd hN (hneg N mN)
    · have t := init_val ops dops esem jops jsem hm hS gt sl hn fun w hw =>
        covM_of_unsat (fun hw' nn => by have := h w trivial hw' nn; simp at this) (inPosM_iff.mpr hw)
      rw [run] at t
      cases b <;> simp_all [boolAtom]
  have next : ∀ pos negs, MapPosV C pos → (∀ N ∈ negs, MapLitV C N) → ∃ b : Bool,
      Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "map") pos (Term.list negs) (.atom "bdd_top") y
        (.map S) = .ok (boolAtom b) ∧
      (b = Bool.true ↔ ∀ w : MW V, True → InPosM den pos w → (∀ N ∈ negs, ¬NSem den N w) →
        eval (valM C den w) y = Bool.false) := by
    intro pos negs hp hn
    by_cases yt : y = .atom "bdd_top"
    · subst yt; exact line pos negs hp hn
    · obtain ⟨b, run, ex⟩ := walk_exact_next (D m) (.atom "map") (.map S) (.atom "bdd_top") (MapPosV C)
        (MapLitV C) (fun _ : MW V => True) (InPosM den) (NSem den) (valM C den) hval inter line oky y wy ly
        pos negs hp hn
      refine ⟨b, by rw [lines_top_next _ _ _ _ _ _ yt]; exact run, by rw [ex]; simp⟩
  obtain ⟨b, run, ex⟩ := walk_exact_next (D m) (.atom "map") (.map S) y (MapPosV C) (MapLitV C)
    (fun _ : MW V => True) (InPosM den) (NSem den) (valM C den) hval inter next okx x wx lx
    (.tuple #[.atom "open", .nil]) [] ⟨.atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩ (by simp)
  refine ⟨b, by simpa [Term.list] using run, ?_⟩
  rw [ex]
  exact ⟨fun h w => h w trivial (inPosM_iff.mpr (msem_open_top w)) (by simp), fun h w _ _ _ => h w⟩

theorem denMF_eval {x : Term} (fx : MField E x) (w : MW V) : denMF E den x w = eval (valM E den w) x := by
  rcases fx with ⟨k, rfl⟩ | wx
  · rw [denMF_top, eval_leaf]
    exact (valM_true (E := E) ⟨k, .atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩
      ⟨k, .atom "open", [], rfl, msem_open_top w⟩).symm
  · exact denMF_bdd wx w

theorem topM_of_lh {x : Term} (fx : MField E x) (nb : x ≠ .atom "bdd_bot") (z : lh x = 0) : TopM x := by
  rcases fx with ⟨k, rfl⟩ | wx
  · exact Or.inr ⟨k, rfl⟩
  · by_cases nt : x = .atom "bdd_top"
    · exact Or.inl nt
    · have := mbdd_lh wx nt nb; omega

theorem denMF_topM {x : Term} (fx : MField E x) (h : TopM x) (w : MW V) : denMF E den x w = Bool.true := by
  rcases h with rfl | ⟨k, rfl⟩
  · rw [denMF_eval fx]; rfl
  · exact denMF_top _ w

/-- `bdd_disjoint?/4` decides exactly whether map types share a map of values, under seen sets of higher BDDs. -/
theorem map_disj_exact (ef : EF nd E V den tl K) {x y : Term} (fx : MField E x) (fy : MField E y)
    (S : List (Term × Term)) :
    ∃ b : Bool, (∀ m, K + 4 ≤ m →
        Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) (.atom "map") x y (.map S) = .ok (boolAtom b)) ∧
      ∀ N, lh x < N → lh y < N → SafeN N S →
        (b = Bool.true ↔ ∀ w, (denMF E den x w && denMF E den y w) = Bool.false) := by
  have ops := ef.opsU
  have dops := ef.dopsU
  have jops := ef.jopsU
  obtain ⟨be, re, ee⟩ := map_field_empty ef fx S
  have wl : ∀ {w}, MField E w → Bdd (MapLit E) w := fun {w} f => by
    rcases f with ⟨k, rfl⟩ | wx
    · exact Bdd.leaf_iff.mpr ⟨k, .atom "open", [], rfl, MapTag.atom_open, by simp⟩
    · exact wx.mono fun _ h => h.1.plain
  have hinter : ∀ (S : List (Term × Term)) p t, MapPos E p → MapLit E t →
      (∀ m, K + 4 ≤ m → Elixir.Module.Types.Descr.«bdd_line_intersection/4» (D m) (.atom "map") p t (.map S) =
        .ok (.atom "empty")) ∨
        ∃ p', MapPos E p' ∧ (∃ a b, p' = .tuple #[a, b]) ∧
          ∀ m, K + 4 ≤ m → Elixir.Module.Types.Descr.«bdd_line_intersection/4» (D m) (.atom "map") p t (.map S) =
            .ok p' := by
    intro S p t hp ht
    simp only [line_inter_map]
    rcases map_line_ok ops S hp ht with line | ⟨p', hp', line⟩
    · exact Or.inl fun m hm => line m (by omega)
    · refine Or.inr ⟨p', hp', ?_, fun m hm => line m (by omega)⟩
      obtain ⟨_, _, rfl, _⟩ := hp'
      exact ⟨_, _, rfl⟩
  have hline : ∀ (S : List (Term × Term)) p negs, MapPos E p → (∀ t ∈ negs, MapLit E t) →
      BoolAt (K + 4) (fun m => Elixir.Module.Types.Descr.«bdd_line_empty?/4» (D m) (.atom "map") p
        (Term.list negs) (.map S)) := by
    intro S p negs hp hn
    obtain ⟨tag, l, rfl, gt, hl⟩ := hp
    obtain ⟨b, hb⟩ := init_total ops dops jops S gt hl hn
    exact ⟨b, fun m hm => by dsimp only; rw [line_empty_map]; exact hb m (by omega)⟩
  obtain ⟨b, hb⟩ := bdd_disjoint_total (.atom "map") (.tuple #[.atom "open", .nil]) (K + 4) (MapPos E)
    (MapLit E) rfl ⟨.atom "open", [], rfl, MapTag.atom_open, by simp⟩ hinter hline
    S (wl fx) (fun _ h => h) (wl fy) (fun _ h => h) ⟨be, re⟩
  refine ⟨b, hb, fun N hx hy hS => ?_⟩
  have run := hb (K + 4) (Nat.le_refl _)
  dsimp only at run
  by_cases xb : x = .atom "bdd_bot"
  · subst xb
    unfold Elixir.Module.Types.Descr.«bdd_disjoint?/4» at run
    have : b = Bool.true := by cases b <;> simp_all [boolAtom]
    subst this
    simp [denMF_eval fx]
  by_cases yb : y = .atom "bdd_bot"
  · subst yb
    have e : Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D (K + 4)) (.atom "map") x (.atom "bdd_bot") (.map S) =
        .ok (.atom "true") := by unfold Elixir.Module.Types.Descr.«bdd_disjoint?/4»; split <;> simp_all
    rw [e] at run
    have : b = Bool.true := by cases b <;> simp_all [boolAtom]
    subst this
    simp [denMF_eval fy]
  by_cases same : compareExact (fuel y x) y x = .eq
  · rw [disjoint_same _ _ _ _ _ same xb yb, re (K + 4) (Nat.le_refl _)] at run
    have : be = b := by cases be <;> cases b <;> simp_all [boolAtom]
    subst this
    rw [ee N hx hS]
    have dy : ∀ w, denMF E den y w = denMF E den x w := fun w =>
      (denMF_resp fx fy (Lynx.Term.compare_eq_symm (compare_eq_of_compareExact_eq _ _ same)) w).symm
    simp only [dy, Bool.and_self]
  have fresh := disj_fresh hS hx hy "map"
  rw [disj_step rfl xb yb same fresh] at run
  by_cases z : max (lh x) (lh y) = 0
  · rw [map_walk_tops _ (topM_of_lh fx xb (by omega)) (topM_of_lh fy yb (by omega))] at run
    have : b = Bool.false := by cases b <;> simp_all [boolAtom]
    subst this
    simp only [Bool.false_eq_true, false_iff]
    intro h
    have := h (fun _ => none)
    rw [denMF_topM fx (topM_of_lh fx xb (by omega)), denMF_topM fy (topM_of_lh fy yb (by omega))] at this
    simp at this
  have one : 1 ≤ max (lh x) (lh y) := by omega
  have hS' := disj_safe_put hS hx hy one "map"
  have M := max (lh x) (lh y)
  have okLit : ∀ t, (MLit E t ∧ lh t ≤ max (lh x) (lh y)) → MapLitV (EB E (max (lh x) (lh y))) t := by
    intro t ⟨ht, le⟩
    have hl := (mlit_lh ht).2
    obtain ⟨⟨k, tag, l, rfl, g, sl⟩, -, -⟩ := ht
    obtain ⟨hf, hd⟩ := hl k tag l rfl
    refine ⟨k, tag, l, rfl, ?_, fun e me => ⟨(sl.1 e me).1, ?_⟩, sl.2⟩
    · rcases g with rfl | rfl | ⟨dl, rfl, dv⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · refine Or.inr (Or.inr ⟨dl, rfl, fun e me => ⟨(dv.1 e me).1, (dv.1 e me).2, ?_⟩, dv.2⟩)
        have := hd e (by rw [domFields_fieldsTerm]; exact me); omega
    · obtain ⟨u, o, he, hu⟩ := (sl.1 e me).2
      exact ⟨u, o, he, hu, by have := hf e me u o he; omega⟩
  have mb : ∀ {z : Term}, MField E z → lh z ≤ max (lh x) (lh y) →
      Bdd (fun t => MapLitV E t ∧ MapLitV (EB E (max (lh x) (lh y))) t) z := fun {z} fz le => by
    rcases fz with ⟨k, rfl⟩ | wz
    · exact Bdd.leaf_iff.mpr ⟨⟨k, .atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩,
        ⟨k, .atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩⟩
    · exact (mbdd_lh_le wz (fun _ h => h) _ le).mono fun t h => ⟨h.1.1, okLit t h⟩
  have bx := mb fx (Nat.le_max_left _ _)
  have bY := mb fy (Nat.le_max_right _ _)
  have ops' := ef.ops _ (show 0 < max (lh x) (lh y) by omega)
  have dops' := ef.dops (max (lh x) (lh y))
  have esem := ef.semS (max (lh x) (lh y))
  obtain ⟨b', run', ex⟩ := map_walk_exact ops' dops' esem (ef.jops _) (ef.jsem _) hS' (m := K + 4)
    (Nat.le_refl _) bx (fun _ h => h.2) bY (fun _ h => h.2)
  have bb : b' = b := by
    rw [run'] at run
    cases b <;> cases b' <;> simp_all [boolAtom]
  subst bb
  rw [ex]
  have agree : ∀ {z : Term}, MField E z → Bdd (fun t => MapLitV E t ∧ MapLitV (EB E (max (lh x) (lh y))) t) z →
      ∀ w, eval (valM (EB E (max (lh x) (lh y))) den w) z = denMF E den z w := fun fz bz w => by
    rw [denMF_eval fz]
    exact eval_ext bz fun t ht => by
      have h₁ := valM_iff ops' dops' esem.toElemSem ht.2 (w := w)
      have h₂ := valM_iff ef.opsU ef.dopsU ef.semR ht.1 (w := w)
      cases e₁ : valM (EB E (max (lh x) (lh y))) den w t <;> cases e₂ : valM E den w t <;> simp_all
  simp only [agree fx bx, agree fy bY]

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Maps are a structural kind, and the three kinds together. -/

variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- Valuations of map literals that maps of values induce. -/
def ValMN (E : Term → Prop) (den : Term → V → Prop) (ρ : Term → Bool) : Prop := ∃ w : MW V, ρ = valM E den w

theorem dn_mapW {x : Term} {p : Point} {w : MW V} (e : p.2.2 = valM E den w) :
    dn "map" (some x) p = denMF E den x w := by
  rw [dn_map, e]; rfl

theorem mfield_nz {w : Term} (fw : MField E w) : w ≠ .integer 0 := by
  rcases fw with ⟨k, rfl⟩ | ww
  · simp
  · exact bdd_ne_zero ww

theorem denMF_bot (w : MW V) : denMF E den (.atom "bdd_bot") w = Bool.false := by
  simp [denMF, denO, isOpenTop]

theorem mapKind (ef : EF nd E V den tl K) : KindOk (K + 4) "map" (MField E) (ValMN E den) where
  resp := fun _ ⟨w, e⟩ => e ▸ valM_resp w
  wit := ⟨_, fun _ => none, rfl⟩
  top := fun t ht => by
    rcases ht with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨-, rfl⟩ <;> try simp at h
    exact ⟨Or.inl ⟨_, rfl⟩, lh_top_leaf _, fun p _ => by rw [dn_map, denO_top]⟩
  congr := fun fx fx' e p ⟨w, hw⟩ => by
    rw [dn_mapW hw, dn_mapW hw]
    exact denMF_resp fx fx' e w
  union := fun fx fy => by
    obtain ⟨r, run, fr, sem, le⟩ := map_field_union (den := den) fx fy
    exact ⟨r, fun m _ => run _, fr, fun p ⟨w, hw⟩ => by rw [dn_mapW hw, dn_mapW hw, dn_mapW hw, sem], le⟩
  inter := fun fx fy => by
    obtain ⟨r, run, fr, sem, le⟩ := map_field_inter (den := den) fx fy
    refine ⟨r, fun m _ => run _, fun _ => ⟨fr, le⟩, fun p ⟨w, hw⟩ => ?_⟩
    cases k : kept (.atom "map", r)
    · rw [keptO_false k, dn_none, dn_mapW hw, dn_mapW hw, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (mfield_nz fr), denMF_bot]
    · rw [keptO_true k, dn_mapW hw, dn_mapW hw, dn_mapW hw, sem]
  diff := fun fx fy => by
    obtain ⟨r, run, fr, sem, le⟩ := map_field_diff (den := den) fx fy
    refine ⟨r, fun m _ => run _, fun k => ⟨fr, le (kept_ne_bot k)⟩, fun p ⟨w, hw⟩ => ?_⟩
    cases k : kept (.atom "map", r)
    · rw [keptO_false k, dn_none, dn_mapW hw, dn_mapW hw, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (mfield_nz fr), denMF_bot]
    · rw [keptO_true k, dn_mapW hw, dn_mapW hw, dn_mapW hw, sem]
  opt_unionU := by
    intro x y S fx fy
    obtain ⟨r, run, fr, sem⟩ := map_field_opt_unionU ef.optBase id fx fy S (ef.optSeenU _ _ _ _)
    exact ⟨r, fun m hm => run m (by omega), fr, fun p ⟨w, hw⟩ => by rw [dn_mapW hw, dn_mapW hw, dn_mapW hw, sem]⟩
  opt_interU := by
    intro x y S fx fy
    obtain ⟨r, run, fr, sem⟩ := map_field_opt_interU ef.optBase id ef.term ef.none fx fy S (ef.optSeenI _ _ _ _)
    refine ⟨r, fun m hm => run m (by omega), fun _ => fr, fun p ⟨w, hw⟩ => ?_⟩
    cases k : kept (.atom "map", r)
    · rw [keptO_false k, dn_none, dn_mapW hw, dn_mapW hw, ← sem,
        dropped_bdd (by rw [kept_name]; exact k) (mfield_nz fr), denMF_bot]
    · rw [keptO_true k, dn_mapW hw, dn_mapW hw, dn_mapW hw, sem]
  opt_diffU := by
    intro x y S fx fy
    obtain ⟨r, run, k, d⟩ := map_field_opt_diffU ef.optBase id fx fy S (ef.optSeen _ _ _ _)
    refine ⟨r, fun m hm => run m (by omega), fun kw => (k kw).1, fun p ⟨w, hw⟩ => ?_⟩
    cases kw : kept (.atom "map", r)
    · rw [keptO_false kw, dn_none, dn_mapW hw, dn_mapW hw, d kw]
    · rw [keptO_true kw, dn_mapW hw, dn_mapW hw, dn_mapW hw, (k kw).2]
  empty := fun S fx => by
    obtain ⟨b, run, ex⟩ := map_field_empty ef fx S
    refine ⟨b, run, fun N hx hS => (ex N hx hS).trans ⟨fun h p ⟨w, hw⟩ => by rw [dn_mapW hw]; exact h w,
      fun h w => by have := h (0, .nil, valM E den w) ⟨w, rfl⟩; rwa [dn_mapW rfl] at this⟩⟩
  disj := fun {x y} S fx fy => by
    obtain ⟨b, run, ex⟩ := map_disj_exact ef fx fy S
    refine ⟨b, run, fun N hx hy hS => (ex N hx hy hS).trans
      ⟨fun h p ⟨w, hw⟩ => by rw [dn_mapW hw, dn_mapW hw]; exact h w,
        fun h w => by have := h (0, .nil, valM E den w) ⟨w, rfl⟩; rwa [dn_mapW rfl, dn_mapW rfl] at this⟩⟩

theorem KindOk.mono {K K' : Nat} {name : String} {F : Term → Prop} {Val : (Term → Bool) → Prop}
    (k : KindOk K name F Val) (le : K ≤ K') : KindOk K' name F Val where
  resp := k.resp
  wit := k.wit
  top := k.top
  congr := k.congr
  union := fun fx fy => let ⟨w, run, h⟩ := k.union fx fy; ⟨w, fun m hm => run m (by omega), h⟩
  inter := fun fx fy => let ⟨w, run, h⟩ := k.inter fx fy; ⟨w, fun m hm => run m (by omega), h⟩
  diff := fun fx fy => let ⟨w, run, h⟩ := k.diff fx fy; ⟨w, fun m hm => run m (by omega), h⟩
  opt_unionU := fun S fx fy => let ⟨w, run, h⟩ := k.opt_unionU S fx fy; ⟨w, fun m hm => run m (by omega), h⟩
  opt_interU := fun S fx fy => let ⟨w, run, h⟩ := k.opt_interU S fx fy; ⟨w, fun m hm => run m (by omega), h⟩
  opt_diffU := fun S fx fy => let ⟨w, run, h⟩ := k.opt_diffU S fx fy; ⟨w, fun m hm => run m (by omega), h⟩
  empty := fun S fx => let ⟨b, run, h⟩ := k.empty S fx; ⟨b, fun m hm => run m (by omega), h⟩
  disj := fun S fx fy => let ⟨b, run, h⟩ := k.disj S fx fy; ⟨b, fun m hm => run m (by omega), h⟩

/-- The structural kinds over element types. -/
theorem kinds (ef : EF nd E V den tl K) : Kinds (K + 4) (TField E) (LF E) (MField E) (ValT E den) (ValLN E den tl)
    (ValMN E den) := ⟨(tupleKind ef).mono (by omega), (listKind ef).mono (by omega), mapKind ef⟩

theorem Kinds.mono {K K' : Nat} {TF LF MF : Term → Prop} {TV LV MV : (Term → Bool) → Prop}
    (ks : Kinds K TF LF MF TV LV MV) (le : K ≤ K') : Kinds K' TF LF MF TV LV MV :=
  ⟨ks.t.mono le, ks.l.mono le, ks.m.mono le⟩

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The bottom level: top list and map fields, and tuple fields of the expansion literal of the node `t`. -/

theorem sub_term_term (d : Dispatcher) :
    Elixir.Module.Types.Descr.«subtype?/2» d (.atom "term") (.atom "term") = .ok (.atom "true") := by
  obtain ⟨T, term, -, -, -, staticT⟩ := unfolded_term_fields
  unfold Elixir.Module.Types.Descr.«subtype?/2» Elixir.Module.Types.Descr.«subtype?/3»
  simp [term, unfold_map, Erlang.erlang.«is_map_key/2», staticT, any_key, Lynx.Except.andAlso, Erlang.erlang.«/=/2»]
  try unfold Elixir.Module.Types.Descr.«subtype_static?/2»
  rw [Elixir.Module.Types.Descr.«subtype_static?/3».eq_def]
  simp [Erlang.erlang.«=:=/2»]

theorem empty_term_false (d : Dispatcher) :
    Elixir.Module.Types.Descr.«empty?/1» d (.atom "term") = .ok (boolAtom Bool.false) := by
  unfold Elixir.Module.Types.Descr.«empty?/1»; rfl

theorem topF_lh {name : String} {x : Term} (h : topValue name = some x) : lh x = 0 := by
  rcases top_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [lh, lh_nil_map]

theorem topF_dn {name : String} {x : Term} (hn : name = "list" ∨ name = "map") (h : topValue name = some x)
    (p : Point) : dn name (some x) p = Bool.true := by
  rcases hn with rfl | rfl <;> rcases top_cases h with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ <;>
    simp at e <;> simp [dn_list, dn_map, denL_top, denO_top]

/-- Top list and map fields: their operations keep the top value, and they are not empty. -/
theorem topF_of {name : String} (hn : name = "list" ∨ name = "map") {x : Term} (h : FieldOk name x) :
    topValue name = some x := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, -, tx⟩ <;> first | exact tx | (rcases hn with h | h <;> simp at h)

theorem topKind (name : String) (hn : name = "list" ∨ name = "map") {K : Nat} (hK : 1 ≤ K) :
    KindOk K name (FieldOk name) Resp where
  resp := fun _ h => h
  wit := ⟨_, resp_const Bool.true⟩
  top := fun t ht => by
    have nb : name ≠ "bitmap" := by rcases hn with rfl | rfl <;> decide
    have na : name ≠ "atom" := by rcases hn with rfl | rfl <;> decide
    have tv : topValue name = some t := by
      rcases hn with rfl | rfl <;>
        rcases ht with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp_all [topValue]
    exact ⟨Or.inr (Or.inr ⟨nb, na, tv⟩), topF_lh tv, fun p _ => topF_dn hn tv p⟩
  congr := fun fx fx' _ p _ => by
    rcases fx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, -, tx⟩ <;> try (rcases hn with h | h <;> simp at h)
    rcases fx' with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, -, tx'⟩ <;> try (rcases hn with h | h <;> simp at h)
    rw [topF_dn hn tx, topF_dn hn tx']
  union := fun {x y} fx fy => by
    obtain ⟨r, run, fr⟩ := fieldok_union name fx fy
    have tr : topValue name = some r := by
      rcases fr with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, -, tr⟩ <;> first | exact tr | (rcases hn with h | h <;> simp at h)
    refine ⟨r, fun m hm => ?_, fr, fun p _ => by rw [topF_dn hn tr, topF_dn hn (topF_of hn fx)]; rfl,
      by rw [topF_lh tr]; omega⟩
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    exact run n
  inter := fun {x y} fx fy => by
    have nb : name ≠ "bitmap" := by rcases hn with rfl | rfl <;> decide
    have na : name ≠ "atom" := by rcases hn with rfl | rfl <;> decide
    obtain ⟨r, run, fr, -, -, kr⟩ := inter_key name x y fx fy
    have k := kr nb na
    have tr := topF_of hn (fr k)
    refine ⟨r, fun m _ => run _, fun _ => ⟨fr k, by rw [topF_lh tr]; omega⟩, fun p _ => ?_⟩
    rw [keptO_true k, topF_dn hn tr, topF_dn hn (topF_of hn fx), topF_dn hn (topF_of hn fy)]
    rfl
  diff := fun {x y} fx fy => by
    have nb : name ≠ "bitmap" := by rcases hn with rfl | rfl <;> decide
    have na : name ≠ "atom" := by rcases hn with rfl | rfl <;> decide
    obtain ⟨r, run, -, -, -, kr⟩ := diff_key name x y fx fy
    have k := kr nb na
    refine ⟨r, fun m _ => run _, fun h => absurd (h.symm.trans k) (by decide), fun p _ => ?_⟩
    rw [keptO_false k, dn_none, topF_dn hn (topF_of hn fy)]
    simp
  opt_unionU := fun {x y} S fx fy => by
    have tx := topF_of hn fx
    have ty := topF_of hn fy
    rw [tx] at ty
    cases ty
    refine ⟨x, fun m hm => ?_, fx, fun p _ => by rw [topF_dn hn tx]; rfl⟩
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    exact opt_union_top n tx _
  opt_interU := fun {x y} S fx fy => by
    have tx := topF_of hn fx
    have ty := topF_of hn fy
    rw [tx] at ty
    cases ty
    have k : kept (.atom name, x) = Bool.true := by
      rcases hn with rfl | rfl <;> simp [topValue] at tx <;> subst tx <;> simp [kept]
    refine ⟨x, fun m _ => ?_, fun _ => fx, fun p _ => ?_⟩
    · rcases hn with rfl | rfl <;> simp only [topValue, Option.some.injEq] at tx <;> subst tx <;> rfl
    · rw [keptO_true k, topF_dn hn tx]
      rfl
  opt_diffU := fun {x y} S fx fy => by
    have nb : name ≠ "bitmap" := by rcases hn with rfl | rfl <;> decide
    have na : name ≠ "atom" := by rcases hn with rfl | rfl <;> decide
    have tx := topF_of hn fx
    have ty := topF_of hn fy
    rw [tx] at ty
    cases ty
    obtain ⟨r, run, -, -, -, kr⟩ := diff_key name x x fx fx
    have k := kr nb na
    refine ⟨r, fun m _ => by rw [opt_diff_top _ tx, run], fun h => absurd (h.symm.trans k) (by decide), fun p _ => ?_⟩
    rw [keptO_false k, dn_none, topF_dn hn tx]
    rfl
  empty := fun {x} S fx => by
    have tx := topF_of hn fx
    obtain ⟨b, run⟩ : ∃ b, ∀ d, Elixir.Module.Types.Descr.«empty_key?/3» d (.atom name) x (.map S) = .ok (boolAtom b) := by
      rcases hn with rfl | rfl <;> rcases top_cases tx with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> simp at e
      · refine ⟨Bool.false, fun d => ?_⟩
        simpa [Elixir.Module.Types.Descr.«empty_key?/3», boolAtom] using list_top_nonempty d (.map S)
      · obtain ⟨b, h⟩ := map_top_bool S
        exact ⟨b, fun d => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using h d⟩
    refine ⟨b, fun m _ => run _, fun N _ hS => ?_⟩
    have e : b = Bool.false := by
      rcases hn with rfl | rfl <;> rcases top_cases tx with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> simp at e
      · have r₀ := list_top_nonempty (D 0) (.map S)
        have r₁ := run (D 0)
        simp only [Elixir.Module.Types.Descr.«empty_key?/3»] at r₁
        rw [r₀] at r₁
        cases b <;> simp_all [boolAtom]
      · have r₀ := map_top_nonempty (D 0) (safeF_of hS)
        have r₁ := run (D 0)
        simp only [Elixir.Module.Types.Descr.«empty_key?/3»] at r₁
        rw [r₀] at r₁
        cases b <;> simp_all [boolAtom]
    subst e
    refine ⟨fun h => by simp at h, fun h => ?_⟩
    have := h (0, .nil, fun _ => Bool.true) (resp_const _)
    rw [topF_dn hn tx] at this
    cases this
  disj := fun {x y} S fx fy => by
    have tx := topF_of hn fx
    have ty := topF_of hn fy
    rw [tx] at ty
    cases ty
    have nb : x ≠ .atom "bdd_bot" := by
      rintro rfl; rcases hn with rfl | rfl <;> simp [topValue] at tx
    obtain ⟨b, run⟩ : ∃ b, ∀ d, Elixir.Module.Types.Descr.«empty_key?/3» d (.atom name) x (.map S) = .ok (boolAtom b) := by
      rcases hn with rfl | rfl <;> rcases top_cases tx with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> simp at e
      · refine ⟨Bool.false, fun d => ?_⟩
        simpa [Elixir.Module.Types.Descr.«empty_key?/3», boolAtom] using list_top_nonempty d (.map S)
      · obtain ⟨b, h⟩ := map_top_bool S
        exact ⟨b, fun d => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using h d⟩
    refine ⟨b, fun m _ => by rw [disjoint_same _ _ _ _ _ (Term.compareExact_self _) nb nb]; exact run _,
      fun N _ _ hS => ?_⟩
    have e : b = Bool.false := by
      rcases hn with rfl | rfl <;> rcases top_cases tx with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> simp at e
      · have r₀ := list_top_nonempty (D 0) (.map S)
        have r₁ := run (D 0)
        simp only [Elixir.Module.Types.Descr.«empty_key?/3»] at r₁
        rw [r₀] at r₁
        cases b <;> simp_all [boolAtom]
      · have r₀ := map_top_nonempty (D 0) (safeF_of hS)
        have r₁ := run (D 0)
        simp only [Elixir.Module.Types.Descr.«empty_key?/3»] at r₁
        rw [r₀] at r₁
        cases b <;> simp_all [boolAtom]
    subst e
    refine ⟨fun h => by simp at h, fun h => ?_⟩
    have := h (0, .nil, fun _ => Bool.true) (resp_const _)
    rw [topF_dn hn tx] at this
    cases this

/-! Tuple fields of the bottom level: BDDs of the expansion literal of `t`. -/

section
variable {t : Term}

theorem pure_diff_sem {x y : Term} (fx : OField (PureLit t) x) (fy : OField (PureLit t) y) :
    ∃ w, Elixir.Module.Types.Descr.«tuple_difference/2» x y = .ok w ∧ OField (PureLit t) w ∧
      ∀ ρ, Resp ρ → denO w ρ = (denO x ρ && !denO y ρ) := by
  rcases fy with ⟨k, rfl⟩ | wy
  · exact ⟨.atom "bdd_bot", by unfold Elixir.Module.Types.Descr.«tuple_difference/2»; rfl, Or.inr Bdd.bot,
      fun ρ _ => by simp [denO, isOpenTop, eval]⟩
  have ny := not_top_of_ok wy pureLit_not
  have special : ¬∃ k, y = .tuple #[k, .atom "closed", .nil] := by
    rintro ⟨k, rfl⟩
    unfold Bdd at wy
    split at wy <;> simp_all [PureLit, litN, Term.list]
    obtain ⟨e, -, -, h⟩ := wy
    cases h
  rcases fx with ⟨kt, rfl⟩ | wx
  · rcases wy.shape with rfl | rfl | ⟨k', a, b, rfl⟩ | ⟨h, lit, c, u, d, rfl⟩
    · refine ⟨.atom "bdd_bot", ?_, Or.inr Bdd.bot, fun ρ _ => by simp [denO, isOpenTop, eval]⟩
      unfold Elixir.Module.Types.Descr.«tuple_difference/2»
      simp [diff_leaf_top]
    · refine ⟨_, ?_, Or.inl ⟨kt, rfl⟩, fun ρ _ => by simp [denO, isOpenTop, eval]⟩
      unfold Elixir.Module.Types.Descr.«tuple_difference/2»
      simp [diff_leaf_bot]
    all_goals
      obtain ⟨w, run, keep, sem⟩ := neg_ok wy
      refine ⟨w, ?_, Or.inr (keep _ wy), fun ρ r => ?_⟩
      · rw [tuple_difference_neg ny (fun k e => special ⟨k, e⟩) _ rfl, run]
      · rw [denO_top, denO_bdd pureLit_not (keep _ wy), denO_bdd pureLit_not wy, sem ρ r]; rfl
  · obtain ⟨w, run, keep, sem⟩ := diff_ok wx wy
    refine ⟨w, by rw [tuple_difference_bdd (not_top_of_ok wx pureLit_not) ny (fun ⟨_, h⟩ => special h), run],
      Or.inr (keep _ wx wy), fun ρ r => ?_⟩
    rw [denO_bdd pureLit_not (keep _ wx wy), denO_bdd pureLit_not wx, denO_bdd pureLit_not wy, sem ρ r]

end

section
variable {t : Term}

/-- Optimized intersections of pure tuple fields are their plain ones. -/
theorem pure_opt_inter {x y : Term} (fx : OField (PureLit t) x) (fy : OField (PureLit t) y)
    (S : Term) :
    ∃ w, (∀ m, 1 ≤ m → Elixir.Module.Types.Descr.«opt_tuple_intersection/3» (D m) x y S = .ok w) ∧
      OField (PureLit t) w ∧ ∀ ρ, Resp ρ → denO w ρ = (denO x ρ && denO y ρ) := by
  rcases fx with ⟨k, rfl⟩ | wx
  · exact ⟨y, fun _ _ => by unfold Elixir.Module.Types.Descr.«opt_tuple_intersection/3»; rfl, fy,
      fun ρ _ => by rw [denO_top]; rfl⟩
  rcases fy with ⟨k, rfl⟩ | wy
  · exact ⟨x, fun _ _ => opt_tuple_inter_top_eq (not_top_of_ok wx pureLit_not), Or.inr wx,
      fun ρ _ => by rw [denO_top]; simp⟩
  have nx := not_top_of_ok wx pureLit_not
  have ny := not_top_of_ok wy pureLit_not
  have plain : (∀ m, Elixir.Module.Types.Descr.«opt_tuple_intersection/3» (D m) x y S =
      Elixir.Module.Types.Descr.«tuple_intersection/2» x y) →
      ∃ w, (∀ m, 1 ≤ m → Elixir.Module.Types.Descr.«opt_tuple_intersection/3» (D m) x y S = .ok w) ∧
        OField (PureLit t) w ∧ ∀ ρ, Resp ρ → denO w ρ = (denO x ρ && denO y ρ) := by
    intro e
    obtain ⟨r, hr, okr, semr⟩ := inter_ok wx wy
    have wr := okr _ wx wy
    refine ⟨r, fun m _ => by rw [e m, tuple_intersection_bdd nx ny, hr], Or.inr wr, fun ρ hρ => ?_⟩
    rw [denO_bdd pureLit_not wr, denO_bdd pureLit_not wx, denO_bdd pureLit_not wy, semr _ hρ]
  have plainEq := fun h3 h4 h5 => plain (fun m => opt_tuple_inter_plain_eq (d := D m) (S := S) nx ny h3 h4 h5)
  have closed : ∀ {k fo}, PureLit t (.tuple #[k, .atom "open", fo]) → False := by
    rintro k fo ⟨e, -, h⟩
    simp [litN] at h
  have xAtom : ∀ {s : String}, x = .atom s → ∃ w,
      (∀ m, 1 ≤ m → Elixir.Module.Types.Descr.«opt_tuple_intersection/3» (D m) x y S = .ok w) ∧
      OField (PureLit t) w ∧ ∀ ρ, Resp ρ → denO w ρ = (denO x ρ && denO y ρ) := fun e => by
    subst e
    exact plainEq (fun _ _ _ _ _ _ e _ => by cases e) (fun _ _ _ _ _ _ _ _ e _ => by cases e)
      (fun _ _ _ _ _ _ _ _ _ e => by cases e)
  have yAtom : ∀ {s : String}, y = .atom s → ∃ w,
      (∀ m, 1 ≤ m → Elixir.Module.Types.Descr.«opt_tuple_intersection/3» (D m) x y S = .ok w) ∧
      OField (PureLit t) w ∧ ∀ ρ, Resp ρ → denO w ρ = (denO x ρ && denO y ρ) := fun e => by
    subst e
    exact plainEq (fun _ _ _ _ _ _ _ e => by cases e) (fun _ _ _ _ _ _ _ _ _ e => by cases e)
      (fun _ _ _ _ _ _ _ _ e _ => by cases e)
  -- Literals of pure fields are exactly equal, so eager intersections keep the BDD's literals.
  have eager : ∀ (b leaf f : Term), Bdd (PureLit t) b → PureLit t leaf →
      (∀ n a, (D (n + 1)).pure f #[a, leaf] = Elixir.Module.Types.Descr.«opt_tuple_intersection/3» (D n) a leaf S) →
      ∃ w, (∀ m, 1 ≤ m → Elixir.Module.Types.Descr.«bdd_closed_leaf_intersection/3» (D m) b leaf f = .ok w) ∧
        Bdd (PureLit t) w ∧ ∀ ρ, Resp ρ → eval ρ w = (eval ρ b && ρ leaf) := by
    intro b leaf f wb hl hpure
    have isl : IsLeaf leaf := by obtain ⟨e, -, rfl⟩ := hl; exact ⟨_, _, _, rfl⟩
    obtain ⟨w, run, rest⟩ := closed_leaf_semF (fun _ : Nat => True) (fun n => D (n + 1)) f leaf (PureLit t) (PureLit t)
      (fun _ h => h) Resp (fun _ h => h) hl isl (fun a ha => by
      have same := pureLit_exact ha hl
      have same' := pureLit_exact hl ha
      have ha₀ := ha
      obtain ⟨e, -, rfl⟩ := ha
      refine ⟨_, fun n _ => by rw [hpure]; exact opt_tuple_inter_same (pureLit_not _ ha₀) same, Bdd.leaf_iff.mpr ha₀,
        fun ρ hρ => ?_⟩
      rw [eval_leaf, ← hρ _ _ (compare_eq_of_compareExact_eq _ _ same'), Bool.and_self]; rfl) (PureLit t) b wb
      (fun _ h => h)
    refine ⟨w, fun m hm => ?_, rest⟩
    obtain ⟨n, rfl, -⟩ := succ_of_le hm
    exact run n trivial
  rcases wx.shape with ex | ex | ⟨k₁, a₁, b₁, rfl⟩ | ⟨h₁, lit₁, c₁, u₁, d₁, rfl⟩
  · exact xAtom ex
  · exact xAtom ex
  all_goals rcases wy.shape with ey | ey | ⟨k₂, a₂, b₂, rfl⟩ | ⟨h₂, lit₂, c₂, u₂, d₂, rfl⟩
  all_goals try exact yAtom ey
  · have same := pureLit_exact (Bdd.leaf_iff.mp wx) (Bdd.leaf_iff.mp wy)
    exact ⟨_, fun _ _ => opt_tuple_inter_same (pureLit_not _ (Bdd.leaf_iff.mp wx)) same, Or.inr wx,
      fun ρ hρ => by rw [denO_congr pureLit_not (Or.inr wy) (Or.inr wx) (compare_eq_of_compareExact_eq _ _ same) hρ,
        Bool.and_self]⟩
  · -- a pure literal is closed and pushed down the node
    have hl := Bdd.leaf_iff.mp wx
    obtain ⟨e₀, -, ee⟩ := hl
    simp only [litN] at ee
    obtain ⟨-, rfl, rfl⟩ := tuple3_inj ee
    obtain ⟨w, run, ww, sem⟩ := eager _ _ _ wy (Bdd.leaf_iff.mp wx) (fun n a => by
      rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_tuple_intersection/3-fun-0-/2».pure]; rfl)
    refine ⟨w, fun m hm => by rw [opt_tuple_inter_closed_l]; exact run m hm, Or.inr ww, fun ρ hρ => ?_⟩
    rw [denO_bdd pureLit_not ww, denO_bdd pureLit_not wx, denO_bdd pureLit_not wy, sem ρ hρ, eval_leaf,
      Bool.and_comm]
  · have hl := Bdd.leaf_iff.mp wy
    obtain ⟨e₀, -, ee⟩ := hl
    simp only [litN] at ee
    obtain ⟨-, rfl, rfl⟩ := tuple3_inj ee
    obtain ⟨w, run, ww, sem⟩ := eager _ _ _ wx (Bdd.leaf_iff.mp wy) (fun n a => by
      rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_tuple_intersection/3-fun-1-/2».pure]; rfl)
    refine ⟨w, fun m hm => by rw [opt_tuple_inter_closed_r]; exact run m hm, Or.inr ww, fun ρ hρ => ?_⟩
    rw [denO_bdd pureLit_not ww, denO_bdd pureLit_not wx, denO_bdd pureLit_not wy, sem ρ hρ, eval_leaf]
  · exact plainEq (fun _ _ _ _ _ _ e _ => by simp at e) (fun _ _ _ _ _ _ _ _ e _ => by simp at e)
      (fun _ _ _ _ _ _ _ _ e _ => by simp at e)

end

section
variable {t : Term}

/-- Expansions of accepted nodes meet: both hold nil. -/
theorem disj_expN {e e' : Term} (he : IsT t e) (he' : IsT t e') {m : Nat} (hm : 9 ≤ m) :
    Elixir.Module.Types.Descr.«disjoint?/2» (D m) (expN e (keyOf t)) (expN e' (keyOf t)) = .ok (.atom "false") := by
  obtain ⟨s, run⟩ := (pure_sub_disj t).2 (Or.inr ⟨_, rfl, expN_pure he⟩) (Or.inr ⟨_, rfl, expN_pure he'⟩)
  have r := run m (by omega)
  cases s
  · simpa [boolAtom, expN] using r
  exfalso
  have pA := expN_pure he
  have pB := expN_pure he'
  have calls : ∀ {X Y : List (Term × Term)}, PureMap t X → PureMap t Y → ∀ e ∈ mapEntries X,
      ∀ y, mapLookup Y e.1 = some y → DisjTot 3 (.map []) e.1 e.2 y := by
    intro X Y sX sY x mx y hy
    have hx := mapLookup_of_mem_mapEntries mx
    obtain ⟨name, key⟩ := sX.atomKey hx
    rw [key] at hx hy ⊢
    refine ⟨fun lz => ?_, fun _ d' hd => ?_⟩
    · have nm : name = "map" ∨ name = "tuple" ∨ name = "list" := by
        rcases lz with h | h | h <;> cases h <;> simp
      exact fieldP_disjoint (sX.fields name x.2 hx) (sY.fields name y hy) nm []
    obtain ⟨w, run, k⟩ := interP t name x.2 y (sX.fields name x.2 hx) (sY.fields name y hy)
    refine ⟨w, run _, fun kw => ?_⟩
    by_cases nt : name = "tuple"
    · subst nt
      obtain ⟨b, hb⟩ := pure_tuple_empty (fieldP_tuple (k kw)) []
      exact ⟨b, by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using hb d' (by omega)⟩
    · have h := fieldok_empty (D d') name (fieldP_other (k kw) nt)
      exact ⟨Bool.false, by simpa using h⟩
  -- the walk finds the atom field, whose intersection holds nil
  have stA := pA.static
  have stB := pB.static
  have hit : ∀ {X Y : List (Term × Term)}, PureMap t X → PureMap t Y →
      mapLookup X (.atom "atom") = some (.tuple #[.atom "union", .map [(.atom "nil", .nil)]]) →
      mapLookup Y (.atom "atom") = some (.tuple #[.atom "union", .map [(.atom "nil", .nil)]]) →
      (∀ e ∈ mapEntries X, ∀ y, mapLookup Y e.1 = some y → DisjOut 3 (.map []) e.1 e.2 y) →
      False := by
    intro X Y sX sY hX hY walk
    obtain ⟨x, mx, qx, -⟩ : ∃ x ∈ mapEntries X, compareExact (fuel (.atom "atom") x.1) (.atom "atom") x.1 = .eq ∧ True := by
      have : (mapLookup (mapEntries X) (.atom "atom")).isSome := by rw [mapLookup_mapEntries, hX]; rfl
      obtain ⟨x, mx, qx⟩ := (mapLookup_isSome _ _).mp this
      exact ⟨x, mx, qx, trivial⟩
    have key : x.1 = .atom "atom" := ((compareExact_eq_atom _ _).mp (Lynx.Term.compareExact_eq_symm qx))
    have hx := mapLookup_of_mem_mapEntries mx
    rw [key, hX] at hx
    have out₀ := walk x mx _ (by rw [key]; exact hY)
    rw [key] at out₀
    obtain ⟨d', -, w, run, out⟩ := out₀.2 (by simp [LazyKey])
    have hx' : x.2 = .tuple #[.atom "union", .map [(.atom "nil", .nil)]] := (Option.some.inj hx).symm
    rw [hx'] at run
    have fa : FieldOk "atom" (.tuple #[.atom "union", .map [(.atom "nil", .nil)]]) :=
      fieldP_other (sX.fields "atom" _ hX) (by decide)
    obtain ⟨r₀, rr, -, -, am, -⟩ := inter_key "atom" _ _ fa fa
    have e₀ : r₀ = w := by have := (rr (D d')).symm.trans run; simpa using this
    subst e₀
    have kr : kept (.atom "atom", r₀) = Bool.true := by
      have := am rfl (.atom "nil")
      cases k : kept (.atom "atom", r₀)
      · simp [k, amemV, mapLookup] at this
      · rfl
    rcases out with k | em
    · rw [k] at kr; cases kr
    · simp [Elixir.Module.Types.Descr.«empty_key?/3»] at em
  obtain ⟨sa, hsa⟩ : ∃ sa : Int, Erlang.erlang.«map_size/1» (expN e (keyOf t)) = .ok (.integer sa) :=
    ⟨_, by simp [Erlang.erlang.«map_size/1»]; rfl⟩
  obtain ⟨sb, hsb⟩ : ∃ sb : Int, Erlang.erlang.«map_size/1» (expN e' (keyOf t)) = .ok (.integer sb) :=
    ⟨_, by simp [Erlang.erlang.«map_size/1»]; rfl⟩
  simp only [expN] at hsa hsb
  have ue := upper_expN (D m) e (keyOf t)
  have ue' := upper_expN (D m) e' (keyOf t)
  simp only [expN] at ue ue'
  have h := r
  simp only at h
  unfold Elixir.Module.Types.Descr.«disjoint?/2» at h
  simp [getMapKeys_single, mapLookup, boolAtom] at h
  unfold Elixir.Module.Types.Descr.«non_disjoint_intersection?/2» at h
  rw [Elixir.Module.Types.Descr.«non_disjoint_intersection?/3».eq_def] at h
  have hA : mapLookup [(.atom "atom", .tuple #[.atom "union", .map [(.atom "nil", .nil)]]), (.atom "tuple", litN e (keyOf t))]
      (.atom "atom") = some (.tuple #[.atom "union", .map [(.atom "nil", .nil)]]) := by simp [mapLookup]
  have hB : mapLookup [(.atom "atom", .tuple #[.atom "union", .map [(.atom "nil", .nil)]]), (.atom "tuple", litN e' (keyOf t))]
      (.atom "atom") = some (.tuple #[.atom "union", .map [(.atom "nil", .nil)]]) := by simp [mapLookup]
  by_cases g : sa > sb
  · simp [hsa, hsb, g, Erlang.maps.«iterator/1»] at h
    have walk := iter_disj_gen 3 _ (.map []) (mapEntries _) (fun e me =>
      pB.atomKey (mapLookup_of_mem_mapEntries me)) (calls pB pA) m
      (by have := entries_le_six pB.keys; omega) (not_true (by rw [bind_assoc]; exact h))
    exact hit pB pA hB hA walk
  · simp [hsa, hsb, g, Erlang.maps.«iterator/1»] at h
    have walk := iter_disj_gen 3 _ (.map []) (mapEntries _) (fun e me =>
      pA.atomKey (mapLookup_of_mem_mapEntries me)) (calls pA pB) m
      (by have := entries_le_six pA.keys; omega) (not_true (by rw [bind_assoc]; exact h))
    exact hit pA pB hA hB walk
end

section
variable {t : Term}

/-- `opt_tuple_leaf_difference/3` finds expansion literals in each other. -/
theorem pure_cmpU (a₁ a₂ type : Term) (h₁ : PureLit t a₁) (h₂ : PureLit t a₂) :
    ∃ res, (∀ n, 9 ≤ n → (D (n + 1)).pure (.function false "Elixir.Module.Types.Descr" "opt_tuple_leaf_difference" 3 #[])
      #[a₁, a₂, type] = .ok res) ∧ CmpOk Resp (PureLit t) a₁ a₂ type res := by
  obtain ⟨e₁, he₁, rfl⟩ := h₁
  obtain ⟨e₂, he₂, rfl⟩ := h₂
  obtain ⟨s, hs⟩ := (pure_sub_disj t).1 (Or.inr ⟨_, rfl, expN_pure he₁⟩) (Or.inr ⟨_, rfl, expN_pure he₂⟩)
  refine ⟨if s then .atom "subtype" else .atom "none", fun n hn => ?_, ?_⟩
  rotate_left
  · cases s
    · exact Or.inr (Or.inr (Or.inr rfl))
    · refine Or.inr (Or.inl ⟨rfl, fun ρ hρ h => ?_⟩)
      rw [← hρ _ _ (compare_eq_of_compareExact_eq _ _ (pureLit_exact ⟨e₂, he₂, rfl⟩ ⟨e₁, he₁, rfl⟩))]
      exact h
  rw [Erlang.program.«Elixir.Module.Types.Descr:opt_tuple_leaf_difference/3».pure]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have dtt : Elixir.Module.Types.Descr.«disjoint?/2» (D (m + 1)) (.atom "term") (.atom "term") = .ok (.atom "false") := by
    rw [disj_term_l, empty_term_false]; rfl
  have stt := sub_term_term (D (m + 1))
  have dee : Elixir.Module.Types.Descr.«disjoint?/2» (D (m + 1)) e₁ e₂ = .ok (.atom "false") := by
    rw [disj_node_l he₁.node m (expand_isT he₁ m) _ (node_ne_term he₂) (fun X h => by obtain ⟨S, rfl, -⟩ := he₂.node; cases h),
      disj_node_r he₂.node m (expand_isT he₂ m) _ (expN_ne_term _ _) (fun X h => by simp [expN] at h; subst h; simp [mapLookup])]
    exact disj_expN he₁ he₂ (by omega)
  have see : Elixir.Module.Types.Descr.«subtype?/2» (D (m + 1)) e₁ e₂ = .ok (boolAtom s) := by
    rw [sub_node_l he₁.node m (expand_isT he₁ m), sub_node_r he₂.node m (expand_isT he₂ m)]
    exact hs _ (by omega)
  simp only [litN, Term.list]
  rw [Elixir.Module.Types.Descr.«opt_tuple_leaf_difference/3».eq_def]
  simp [Erlang.erlang.«length/1», Elixir.Module.Types.Descr.«tuple_sizes_strategy/4»,
    Erlang.erlang.«/=/2», Erlang.erlang.«==/2»]
  rw [Elixir.Module.Types.Descr.«opt_tuple_leaf_difference/3».eq_def]
  simp [dtt, stt, Erlang.erlang.«/=/2», Lynx.Except.andAlso]
  rw [Elixir.Module.Types.Descr.«opt_tuple_leaf_difference/3».eq_def]
  simp [dee, see, Lynx.Except.guard, Erlang.erlang.«/=/2», Lynx.Except.andAlso]
  cases s
  · simp [boolAtom]
  · simp [boolAtom]
    rw [Elixir.Module.Types.Descr.«opt_tuple_leaf_difference/3».eq_def]
    simp [isMember]

theorem pure_cmp {n : Nat} (hn : 9 ≤ n) (a₁ a₂ type : Term) (h₁ : PureLit t a₁) (h₂ : PureLit t a₂) :
    ∃ res, (D (n + 1)).pure (.function false "Elixir.Module.Types.Descr" "opt_tuple_leaf_difference" 3 #[])
      #[a₁, a₂, type] = .ok res ∧ CmpOk Resp (PureLit t) a₁ a₂ type res :=
  let ⟨res, run, c⟩ := pure_cmpU a₁ a₂ type h₁ h₂; ⟨res, run n hn, c⟩

/-- Optimized differences of pure tuple fields. -/
theorem pure_opt_diff {n : Nat} (hn : 9 ≤ n) {x y : Term} (fx : OField (PureLit t) x) (fy : OField (PureLit t) y) :
    ∃ w, Elixir.Module.Types.Descr.«opt_tuple_difference/2» (D (n + 1)) x y = .ok w ∧ OField (PureLit t) w ∧
      ∀ ρ, Resp ρ → denO w ρ = (denO x ρ && !denO y ρ) := by
  obtain ⟨w, run, fw, sem⟩ := pure_diff_sem fx fy
  rcases opt_tuple_split (D (n + 1)) x y with e | ⟨e, eb, ny, nx⟩ | ⟨k, a, b, rfl, same, e⟩
  · exact ⟨w, by rw [e, run], fw, sem⟩
  rotate_left
  · refine ⟨_, e, Or.inr Bdd.bot, fun ρ hρ => ?_⟩
    rw [denO_congr pureLit_not fy fx (compare_eq_of_compareExact_eq _ _ same) hρ,
      show denO (.atom "bdd_bot") ρ = Bool.false by simp [denO, isOpenTop]]
    cases denO (.tuple #[k, a, b]) ρ <;> rfl
  rw [e]
  have wy : Bdd (PureLit t) y := by
    rcases fy with ⟨k, rfl⟩ | wy
    · exact absurd rfl (ny _)
    · exact wy
  rcases fx with ⟨k, rfl⟩ | wx
  · rcases nx with nx | nx
    · exact absurd rfl (nx _)
    have wx : Bdd (fun l => l = .tuple #[.integer k, .atom "open", .nil]) (.tuple #[.integer k, .atom "open", .nil]) :=
      Bdd.leaf_iff.mpr rfl
    rcases wy.shape with rfl | rfl | ⟨k', a, b, rfl⟩ | ⟨h, lit, c, u, d, rfl⟩
    · exact ⟨w, by rw [d3_atom_right _ wx, ← eb, run], fw, sem⟩
    · exact ⟨w, by rw [d3_atom_right _ wx, ← eb, run], fw, sem⟩
    · exact absurd rfl (nx _)
    · exact absurd rfl (nx _)
  obtain ⟨r, hr, okr, semr⟩ := diff3_ok (Val := Resp) (fun _ h => h)
    (fun a₁ a₂ type _ h₁ h₂ => pure_cmp hn a₁ a₂ type h₁ h₂) _ y wy (fun _ h => h) x wx
  refine ⟨r, hr, Or.inr okr, fun ρ hρ => ?_⟩
  rw [denO_bdd pureLit_not okr, denO_bdd pureLit_not wx, denO_bdd pureLit_not wy, semr _ hρ]

/-- Optimized differences of pure tuple fields, the same at every call depth. -/
theorem pure_opt_diffU {x y : Term} (fx : OField (PureLit t) x) (fy : OField (PureLit t) y) :
    ∃ w, (∀ n, 9 ≤ n → Elixir.Module.Types.Descr.«opt_tuple_difference/2» (D (n + 1)) x y = .ok w) ∧
      OField (PureLit t) w ∧ ∀ ρ, Resp ρ → denO w ρ = (denO x ρ && !denO y ρ) := by
  obtain ⟨w, run, fw, sem⟩ := pure_opt_diff (n := 9) (Nat.le_refl 9) fx fy
  refine ⟨w, fun n hn => ?_, fw, sem⟩
  rw [opt_tuple_diff_congr (D (n + 1)) (D (9 + 1)) x y fun ny nx => ?_]
  · exact run
  have wy : Bdd (PureLit t) y := by
    rcases fy with ⟨k, rfl⟩ | wy
    · exact absurd rfl (ny _)
    · exact wy
  rcases fx with ⟨k, rfl⟩ | wx
  · rcases nx with nx | nx
    · exact absurd rfl (nx _)
    have wx : Bdd (fun l => l = .tuple #[.integer k, .atom "open", .nil]) (.tuple #[.integer k, .atom "open", .nil]) :=
      Bdd.leaf_iff.mpr rfl
    rcases wy.shape with rfl | rfl | ⟨k', a, b, rfl⟩ | ⟨h, lit, c, u, d, rfl⟩
    · rw [d3_atom_right _ wx, d3_atom_right _ wx]
    · rw [d3_atom_right _ wx, d3_atom_right _ wx]
    · exact absurd rfl (nx _)
    · exact absurd rfl (nx _)
  obtain ⟨r, hr, -⟩ := diff3_okF (I := fun n => 9 ≤ n) (ds := fun n => D (n + 1)) (Val := Resp) (fun _ h => h)
    (fun a₁ a₂ type _ h₁ h₂ => pure_cmpU a₁ a₂ type h₁ h₂) _ y wy (fun _ h => h) x wx
  rw [hr n hn, hr 9 (Nat.le_refl 9)]

/-- Expansion literals fuse into themselves. -/
theorem pure_fuse_leaf (d : Dispatcher) {e e' : Term} (he : IsT t e) (he' : IsT t e') :
    Elixir.Module.Types.Descr.«opt_tuple_fuse_leaf/2» d (litN e (keyOf t)) (litN e' (keyOf t)) = .ok (litN e (keyOf t)) := by
  have ee := isT_exact he' he
  have leaf := leaf_isT he
  simp only [litN, Term.list] at leaf ⊢
  unfold Elixir.Module.Types.Descr.«opt_tuple_fuse_leaf/2»
  simp [Erlang.erlang.«=:=/2», Erlang.erlang.«length/1», Erlang.erlang.«==/2», Erlang.erlang.«and/2»,
    Term.true]
  rw [Elixir.Module.Types.Descr.«opt_tuple_fuse_elements/4».eq_def]
  simp [Erlang.erlang.«=:=/2»]
  rw [Elixir.Module.Types.Descr.«opt_tuple_fuse_elements/4».eq_def]
  simp [Erlang.erlang.«=:=/2», ee]
  rw [Elixir.Module.Types.Descr.«opt_tuple_fuse_elements/4».eq_def]
  simp [Erlang.lists.«reverse/1», leaf]
  done

theorem pure_union {x y : Term} (fx : OField (PureLit t) x) (fy : OField (PureLit t) y) :
    ∃ w, Elixir.Module.Types.Descr.«tuple_union/2» x y = .ok w ∧ OField (PureLit t) w ∧
      ∀ ρ, Resp ρ → denO w ρ = (denO x ρ || denO y ρ) :=
  open_union_spec pureLit_not _ tuple_union_shape.1 tuple_union_shape.2.1 tuple_union_shape.2.2 fx fy

theorem chain_atom (d : Dispatcher) (s : String) (leaf z : Term) :
    Elixir.Module.Types.Descr.«opt_tuple_fuse_chain/3» d (.atom s) leaf z = .ok (.atom "nil") := by
  rw [Elixir.Module.Types.Descr.«opt_tuple_fuse_chain/3».eq_def]
  split <;> first | rfl | simp_all

theorem fuse_leaf_top (d : Dispatcher) (e : Term) (k k' : Int) :
    Elixir.Module.Types.Descr.«opt_tuple_fuse_leaf/2» d (litN e k) (.tuple #[.integer k', .atom "open", .nil]) =
      .ok (.atom "nil") := by
  simp only [litN, Term.list]
  unfold Elixir.Module.Types.Descr.«opt_tuple_fuse_leaf/2»
  simp [Erlang.erlang.«=:=/2», Erlang.erlang.«and/2», Term.false,
    Erlang.erlang.«length/1», Erlang.erlang.«==/2»]

theorem hρ_same {e e' : Term} (he : IsT t e) (he' : IsT t e') (ρ : Term → Bool) (hρ : Resp ρ) :
    ρ (litN e' (keyOf t)) = ρ (litN e (keyOf t)) :=
  hρ _ _ (compare_eq_of_compareExact_eq _ _ (pureLit_exact ⟨e, he, rfl⟩ ⟨e', he', rfl⟩))

/-- Adding a leaf to a node of expansion literals. -/
theorem pure_union_leaf {j : Int} {e₀ : Term} (h₀ : IsT t e₀) (c u d : Bool)
    (fb : OField (PureLit t) (.tuple #[.integer j, litN e₀ (keyOf t), bt c, bt u, bt d])) {leaf : Term}
    (fl : OField (PureLit t) leaf) (lf : (∃ k, leaf = .tuple #[.integer k, .atom "open", .nil]) ∨ PureLit t leaf) :
    ∃ r, (∀ m, Elixir.Module.Types.Descr.«opt_tuple_union_leaf/2» (D m)
      (.tuple #[.integer j, litN e₀ (keyOf t), bt c, bt u, bt d]) leaf = .ok r) ∧ OField (PureLit t) r ∧
      ∀ ρ, Resp ρ → denO r ρ = (denO (.tuple #[.integer j, litN e₀ (keyOf t), bt c, bt u, bt d]) ρ || denO leaf ρ) := by
  obtain ⟨w, run, fw, sem⟩ := pure_union fb fl
  have plain : (∀ m, Elixir.Module.Types.Descr.«opt_tuple_fuse_chain/3» (D m)
      (.tuple #[.integer j, litN e₀ (keyOf t), bt c, bt u, bt d]) leaf (.integer 64) = .ok (.atom "nil")) →
      ∃ r, (∀ m, Elixir.Module.Types.Descr.«opt_tuple_union_leaf/2» (D m)
        (.tuple #[.integer j, litN e₀ (keyOf t), bt c, bt u, bt d]) leaf = .ok r) ∧ OField (PureLit t) r ∧
        ∀ ρ, Resp ρ → denO r ρ = (denO (.tuple #[.integer j, litN e₀ (keyOf t), bt c, bt u, bt d]) ρ || denO leaf ρ) := by
    intro ch
    refine ⟨w, fun m => ?_, fw, sem⟩
    rw [Elixir.Module.Types.Descr.«opt_tuple_union_leaf/2».eq_def]
    simp [ch m, run]
  by_cases shape : c = Bool.true ∧ d = Bool.false
  · obtain ⟨rfl, rfl⟩ := shape
    rcases lf with ⟨k, rfl⟩ | ⟨e', he', rfl⟩
    · apply plain
      intro m
      rw [Elixir.Module.Types.Descr.«opt_tuple_fuse_chain/3».eq_def]
      cases u <;> simp [bt, fuse_leaf_top, isMember, chain_atom]
    · have fl' : Bdd (PureLit t) (litN e₀ (keyOf t)) := Bdd.leaf_iff.mpr ⟨e₀, h₀, rfl⟩
      have fl'' : Bdd (PureLit t) (litN e' (keyOf t)) := Bdd.leaf_iff.mpr ⟨e', he', rfl⟩
      have wb : Bdd (PureLit t) (.tuple #[.integer j, litN e₀ (keyOf t), bt Bool.true, bt u, bt Bool.false]) := by
        rcases fb with ⟨k, h⟩ | w
        · simp at h
        · exact w
      have same := hρ_same (t := t) h₀ he'
      have ch : ∀ (m : Nat) (uu : Term), Elixir.Module.Types.Descr.«opt_tuple_fuse_chain/3» (D m)
          (.tuple #[.integer j, litN e₀ (keyOf t), bt Bool.true, uu, bt Bool.false]) (litN e' (keyOf t)) (.integer 64) =
          .ok (.tuple #[litN e₀ (keyOf t), uu]) := by
        intro m uu
        rw [show bt Bool.true = .atom "bdd_top" from rfl, show bt Bool.false = .atom "bdd_bot" from rfl,
          Elixir.Module.Types.Descr.«opt_tuple_fuse_chain/3».eq_def]
        simp only [pure_fuse_leaf (D m) h₀ he']
        simp [isMember, litN, Term.list]
      cases u
      · refine ⟨_, fun m => ?_, Or.inr fl', fun ρ hρ => ?_⟩
        · rw [Elixir.Module.Types.Descr.«opt_tuple_union_leaf/2».eq_def, ch m]
          rfl
        · rw [denO_bdd pureLit_not fl', denO_bdd pureLit_not fl'', denO_bdd pureLit_not wb]
          have s' := same ρ hρ
          simp only [litN, Term.list] at s' ⊢
          simp [eval, bt, s']
      · obtain ⟨w', run', fw', sem'⟩ := pure_union (Or.inr (Bdd.top (ok := PureLit t))) (Or.inr fl')
        refine ⟨w', fun m => ?_, fw', fun ρ hρ => ?_⟩
        · rw [Elixir.Module.Types.Descr.«opt_tuple_union_leaf/2».eq_def, ch m]
          simp only [bt]
          simp
          rw [Elixir.Module.Types.Descr.«opt_tuple_union_leaf/2».eq_def]
          simp [chain_atom, run']
        · rw [sem' ρ hρ, denO_bdd pureLit_not (Bdd.top (ok := PureLit t)), denO_bdd pureLit_not wb]
          simp [eval, bt]
  · apply plain
    intro m
    rw [Elixir.Module.Types.Descr.«opt_tuple_fuse_chain/3».eq_def]
    cases c <;> cases d <;> simp_all [bt]
    all_goals done

theorem via_pure_union {x y : Term} (fx : OField (PureLit t) x) (fy : OField (PureLit t) y)
    (e : ∀ m, Elixir.Module.Types.Descr.«opt_tuple_union/2» (D m) x y = Elixir.Module.Types.Descr.«tuple_union/2» x y) :
    ∃ w, (∀ m, Elixir.Module.Types.Descr.«opt_tuple_union/2» (D m) x y = .ok w) ∧ OField (PureLit t) w ∧
      ∀ ρ, Resp ρ → denO w ρ = (denO x ρ || denO y ρ) := by
  obtain ⟨w, run, fw, sem⟩ := pure_union fx fy
  exact ⟨w, fun m => by rw [e, run], fw, sem⟩

/-- Optimized unions of pure tuple fields. -/
theorem pure_opt_union {x y : Term} (fx : OField (PureLit t) x) (fy : OField (PureLit t) y) :
    ∃ w, (∀ m, Elixir.Module.Types.Descr.«opt_tuple_union/2» (D m) x y = .ok w) ∧ OField (PureLit t) w ∧
      ∀ ρ, Resp ρ → denO w ρ = (denO x ρ || denO y ρ) := by
  have fx' := fx
  have fy' := fy
  rcases pure_cases fx with ⟨k₁, rfl⟩ | rfl | rfl | ⟨e₁, h₁, rfl⟩ | ⟨j₁, e₁, c₁, u₁, d₁, h₁, rfl⟩ <;>
    rcases pure_cases fy with ⟨k₂, rfl⟩ | rfl | rfl | ⟨e₂, h₂, rfl⟩ | ⟨j₂, e₂, c₂, u₂, d₂, h₂, rfl⟩
  all_goals first
    | exact via_pure_union fx' fy' (fun _ => by unfold Elixir.Module.Types.Descr.«opt_tuple_union/2»; rfl)
    | (apply via_pure_union fx' fy'
       intro _
       unfold Elixir.Module.Types.Descr.«opt_tuple_union/2»
       simp only [leaf_guard, node_ne3, ite_false, litN, Term.list]
       done)
    | skip
  -- two top leaves
  · by_cases same : compareExact (fuel (.tuple #[.integer k₂, .atom "open", .nil]) (.tuple #[.integer k₁, .atom "open", .nil])) (.tuple #[.integer k₂, .atom "open", .nil]) (.tuple #[.integer k₁, .atom "open", .nil]) = .eq
    · refine ⟨_, fun m => by unfold Elixir.Module.Types.Descr.«opt_tuple_union/2»; simp only [leaf_guard, ite_eq_left same]; rfl,
        fx', fun ρ _ => by simp [denO_top]⟩
    refine ⟨_, fun m => ?_, fy', fun ρ _ => by simp [denO_top]⟩
    have st := strategy_start (D m) "open" "open" (Or.inl rfl) (Or.inl rfl) [] []
    simp only [Term.list, List.length_nil, and_self, ite_true] at st
    rw [show Term.nil = Term.list [] from rfl, index_nil_left] at st
    unfold Elixir.Module.Types.Descr.«opt_tuple_union/2»
    simp [Erlang.erlang.«=:=/2», same, st, endSt]
  -- the top leaf and a literal
  · have same : ¬compareExact (fuel (litN e₂ (keyOf t)) (.tuple #[.integer k₁, .atom "open", .nil])) (litN e₂ (keyOf t)) (.tuple #[.integer k₁, .atom "open", .nil]) = .eq := by
      simp [litN, Term.list, compareExact_tuple, List.compareLex_cons_cons]
    refine ⟨_, fun m => ?_, fx', fun ρ _ => by simp [denO_top]⟩
    have st := strategy_start (D m) "open" "closed" (Or.inl rfl) (Or.inr rfl) [] [.atom "term", e₂]
    simp only [List.length_nil, List.length_cons, String.reduceEq, false_and, ite_false, true_and] at st
    rw [index_nil_left] at st
    unfold Elixir.Module.Types.Descr.«opt_tuple_union/2»
    simp [Erlang.erlang.«=:=/2», litN, Term.list, compareExact_tuple, List.compareLex_cons_cons] at st ⊢
    simp [st, endSt]
  · obtain ⟨r, hr, fr, sr⟩ := pure_union_leaf h₂ c₂ u₂ d₂ fy' fx' (Or.inl ⟨k₁, rfl⟩)
    refine ⟨r, fun m => ?_, fr, fun ρ hρ => by rw [sr ρ hρ, Bool.or_comm]⟩
    unfold Elixir.Module.Types.Descr.«opt_tuple_union/2»
    simp only [leaf_guard, node_ne3, ite_false]
    exact hr m
  · have same : ¬compareExact (fuel (.tuple #[.integer k₂, .atom "open", .nil]) (litN e₁ (keyOf t))) (.tuple #[.integer k₂, .atom "open", .nil]) (litN e₁ (keyOf t)) = .eq := by
      simp [litN, Term.list, compareExact_tuple, List.compareLex_cons_cons]
    refine ⟨_, fun m => ?_, fy', fun ρ _ => by simp [denO_top]⟩
    have st := strategy_start (D m) "closed" "open" (Or.inr rfl) (Or.inl rfl) [.atom "term", e₁] []
    simp only [List.length_nil, List.length_cons, String.reduceEq, false_and, ite_false, true_and] at st
    rw [index_nil_right] at st
    unfold Elixir.Module.Types.Descr.«opt_tuple_union/2»
    simp [Erlang.erlang.«=:=/2», litN, Term.list, compareExact_tuple, List.compareLex_cons_cons] at st ⊢
    simp [st, endSt]
  · have same := pureLit_exact ⟨e₁, h₁, rfl⟩ ⟨e₂, h₂, rfl⟩
    refine ⟨_, fun m => ?_, fx', fun ρ hρ => by rw [denO_congr pureLit_not fy' fx' (compare_eq_of_compareExact_eq _ _ same) hρ,
      Bool.or_self]⟩
    have same' := same
    unfold Elixir.Module.Types.Descr.«opt_tuple_union/2»
    simp only [litN, Term.list] at same' ⊢
    simp only [leaf_guard, ite_eq_left same']
    rfl
  · obtain ⟨r, hr, fr, sr⟩ := pure_union_leaf h₂ c₂ u₂ d₂ fy' fx' (Or.inr ⟨e₁, h₁, rfl⟩)
    refine ⟨r, fun m => ?_, fr, fun ρ hρ => by rw [sr ρ hρ, Bool.or_comm]⟩
    unfold Elixir.Module.Types.Descr.«opt_tuple_union/2»
    simp only [leaf_guard, node_ne3, ite_false, litN, Term.list]
    exact hr m
  · obtain ⟨r, hr, fr, sr⟩ := pure_union_leaf h₁ c₁ u₁ d₁ fx' fy' (Or.inl ⟨k₂, rfl⟩)
    refine ⟨r, fun m => ?_, fr, sr⟩
    unfold Elixir.Module.Types.Descr.«opt_tuple_union/2»
    simp only []
    exact hr m
  · obtain ⟨r, hr, fr, sr⟩ := pure_union_leaf h₁ c₁ u₁ d₁ fx' fy' (Or.inr ⟨e₂, h₂, rfl⟩)
    refine ⟨r, fun m => ?_, fr, sr⟩
    unfold Elixir.Module.Types.Descr.«opt_tuple_union/2»
    simp only [litN, Term.list]
    exact hr m

theorem pure_lh_bound {x y w : Term} (fx : OField (PureLit t) x) (fy : OField (PureLit t) y) (fw : OField (PureLit t) w)
    (tops : (∃ k, x = .tuple #[.integer k, .atom "open", .nil]) → (∃ k, y = .tuple #[.integer k, .atom "open", .nil]) →
      lh w = 0) : lh w ≤ max (lh x) (lh y) := by
  by_cases tx : ∃ k, x = .tuple #[.integer k, .atom "open", .nil]
  · by_cases ty : ∃ k, y = .tuple #[.integer k, .atom "open", .nil]
    · rw [tops tx ty]; omega
    · have := pure_one fy fun k h => ty ⟨k, h⟩
      have := pure_le fw
      omega
  · have := pure_one fx fun k h => tx ⟨k, h⟩
    have := pure_le fw
    omega

theorem pure_nz {w : Term} (fw : OField (PureLit t) w) : w ≠ .integer 0 := by
  rcases fw with ⟨k, rfl⟩ | ww
  · simp
  · exact bdd_ne_zero ww

/-! Disjointness checks of tuple fields of expansion literals: walking their lines meets lines of pairs whose
elements hold nil, or open lines of tuples whose negations are closed pairs, which are never empty. -/

/-- Elements of lines of the walk: nodes, and maps of their fields whose atoms hold nil. -/
def PElem (t a : Term) : Prop :=
  IsT t a ∨ ∃ C, a = .map C ∧ PureMap t C ∧ amemV (mapLookup C (.atom "atom")) (.atom "nil") = Bool.true

/-- Positives of lines of the walk: the open line, or pairs of `term` and such an element. -/
def PInv (t p : Term) : Prop :=
  p = .tuple #[.atom "open", .nil] ∨ ∃ a, PElem t a ∧ p = .tuple #[.atom "closed", Term.list [.atom "term", a]]

theorem pelem_pure {a : Term} (h : PElem t a) : Pure t a := by
  rcases h with h | ⟨C, rfl, pC, -⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨C, rfl, pC⟩)

theorem expN_nil (e : Term) (k : Int) :
    amemV (mapLookup [(.atom "atom", .tuple #[.atom "union", .map [(.atom "nil", .nil)]]), (.atom "tuple", litN e k)]
      (.atom "atom")) (.atom "nil") = Bool.true := by
  simp [mapLookup, amemV]

theorem pelem_map {a : Term} (h : PElem t a) : ∃ A, PureMap t A ∧
    amemV (mapLookup A (.atom "atom")) (.atom "nil") = Bool.true ∧ ∀ m b, b ≠ .atom "term" →
      Elixir.Module.Types.Descr.«bare_intersection/2» (D (m + 1)) a b =
        Elixir.Module.Types.Descr.«bare_intersection/2» (D (m + 1)) (.map A) b := by
  rcases h with ha | ⟨A, rfl, pA, nA⟩
  · exact ⟨_, expN_pure ha, expN_nil _ _, fun m b hb => inter_node_l ha.node m (expand_isT ha m) b hb⟩
  · exact ⟨A, pA, nA, fun _ _ _ => rfl⟩

/-- Intersecting an element with a node keeps an element. -/
theorem pelem_inter {a e : Term} (ha : PElem t a) (he : IsT t e) :
    ∃ c, (∀ m, 2 ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a e = .ok c) ∧ PElem t c := by
  obtain ⟨A, pA, nA, ea⟩ := pelem_map ha
  obtain ⟨C, run, pC, am⟩ := inter_pureA t A _ pA (expN_pure he)
  refine ⟨.map C, fun m hm => ?_, Or.inr ⟨C, rfl, pC, by rw [am, nA, expN_nil]; rfl⟩⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [ea m e (node_ne_term he), inter_node_r he.node m (expand_isT he m) _ (by simp)]
  exact run _ (by omega)

theorem empty_pure_atom {M : List (Term × Term)} (pM : PureMap t M) (S : List (Term × Term))
    (ha : (mapLookup M (.atom "atom")).isSome) (m : Nat) :
    Elixir.Module.Types.Descr.«empty_seen?/2» (D m) (.map M) (.map S) = .ok (.atom "false") := by
  have nonempty : M ≠ [] := by rintro rfl; simp [mapLookup] at ha
  have static : mapLookup M (.atom "dynamic") = Option.none := pM.static
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ha
  unfold Elixir.Module.Types.Descr.«empty_seen?/2»
  simp [getMapKeys_single, static, Erlang.erlang.«==/2», nonempty]
  simp [Erlang.erlang.«is_map_key/2», any_key, hx, Lynx.Except.andAlso]

theorem amemV_isSome {o : Option Term} {q : Term} (h : amemV o q = Bool.true) : o.isSome := by
  cases o
  · simp [amemV] at h
  · rfl

/-- Elements are not empty under seen sets without the node. -/
theorem pelem_empty {a : Term} (ha : PElem t a) {S : List (Term × Term)} (noid : idIn (nodeOf t) S = Bool.false)
    (m : Nat) : Elixir.Module.Types.Descr.«empty_seen?/2» (D (m + 1)) a (.map S) = .ok (.atom "false") := by
  rcases ha with ha | ⟨C, rfl, pC, nC⟩
  · obtain rfl := ha.eq
    have := empty_node (nk := nodeKey t) (e := nodeOf t) rfl m S
    simp only [idIn] at noid
    rw [noid] at this
    exact this
  · exact empty_pure_atom pC S (amemV_isSome nC) _

theorem els_pelem {a : Term} (ha : PElem t a) {S : List (Term × Term)} (noid : idIn (nodeOf t) S = Bool.false)
    (m : Nat) :
    Elixir.Module.Types.Descr.«tuple_line_elements_empty?/2» (D (m + 2)) (Term.list [.atom "term", a]) (.map S) =
      .ok (.atom "false") := by
  have e₁ : Elixir.Module.Types.Descr.«empty_seen?/2» (D (m + 1)) (.atom "term") (.map S) = .ok (.atom "false") := by
    unfold Elixir.Module.Types.Descr.«empty_seen?/2»; rfl
  have e₂ := pelem_empty ha noid m
  simp [Elixir.Module.Types.Descr.«tuple_line_elements_empty?/2», Erlang.lists.«any/2», Erlang.erlang.«is_function/2»,
    D, Erlang.program.«Elixir.Module.Types.Descr:-tuple_line_elements_empty?/2-fun-0-/1».pure,
    Elixir.Module.Types.Descr.«-tuple_line_elements_empty?/2-fun-0-/2», e₁, Term.list]
  rw [Erlang.lists.«any_1/2».eq_def]
  simp only [D] at e₂
  simp [Erlang.program.«Elixir.Module.Types.Descr:-tuple_line_elements_empty?/2-fun-0-/1».pure,
    Elixir.Module.Types.Descr.«-tuple_line_elements_empty?/2-fun-0-/2», e₂]
  rw [Erlang.lists.«any_1/2».eq_def]
  rfl

/-- Lines of pairs of elements, without negations, are not empty. -/
theorem lines_pair {a : Term} (ha : PElem t a) {S : List (Term × Term)} (noid : idIn (nodeOf t) S = Bool.false)
    (m : Nat) :
    Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D (m + 2)) (.atom "tuple")
      (.tuple #[.atom "closed", Term.list [.atom "term", a]]) .nil (.atom "bdd_top") (.atom "bdd_top") (.map S) =
      .ok (.atom "false") := by
  have els := els_pelem ha noid m
  simp [Elixir.Module.Types.Descr.«bdd_lines_empty?/6», Elixir.Module.Types.Descr.«bdd_line_empty?/4»,
    Elixir.Module.Types.Descr.«tuple_line_empty?/4», els,
    Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Except.andAlso]

/-- Open lines without two closed pairs of nodes are not empty. -/
theorem lines_open_two {e e' : Term} (_he : IsT t e) (he' : IsT t e') (k k' : Int) {S : List (Term × Term)}
    (noid : idIn (nodeOf t) S = Bool.false) (m : Nat) :
    Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D (m + 4)) (.atom "tuple") (.tuple #[.atom "open", .nil])
      (Term.list [litN e' k', litN e k]) (.atom "bdd_top") (.atom "bdd_top") (.map S) = .ok (.atom "false") := by
  rw [lines_top, line_empty_tuple]
  have ee : Elixir.Module.Types.Descr.«empty_seen?/2» (D (m + 4)) e' (.map S) = .ok (.atom "false") :=
    pelem_empty (Or.inl he') noid (m + 3)
  obtain ⟨T, term, -, aT, -, -⟩ := unfolded_term_fields
  have pT : PureMap t T := Basic.pure (term_basic term).1
  obtain ⟨Dm, dr, pD, ad, -⟩ := diff_pureA t (.atom "term") T _ pT (expN_pure he') (Or.inr ⟨rfl, by simp, term⟩)
  have dd : Elixir.Module.Types.Descr.«bare_difference/2» (D (m + 4)) (.atom "term") e' = .ok (.map Dm) := by
    rw [diff_node_r he'.node (m + 3) (expand_isT he' (m + 3))]
    exact dr _ (by omega)
  have de : Elixir.Module.Types.Descr.«empty_seen?/2» (D (m + 4)) (.map Dm) (.map S) = .ok (.atom "false") := by
    refine empty_pure_atom pD S (amemV_isSome (q := .atom "true") ?_) _
    rw [ad, aT]
    simp [amemV, mapLookup]
  have tt : ∀ d, Elixir.Module.Types.Descr.«bare_intersection/2» d (.atom "term") (.atom "term") = .ok (.atom "term") := by
    intro d; unfold Elixir.Module.Types.Descr.«bare_intersection/2»; rfl
  have te : ∀ d, Elixir.Module.Types.Descr.«bare_intersection/2» d (.atom "term") e' = .ok e' := by
    intro d; unfold Elixir.Module.Types.Descr.«bare_intersection/2»; rfl
  have et : ∀ d S, Elixir.Module.Types.Descr.«empty_seen?/2» d (.atom "term") S = .ok (.atom "false") := by
    intro d S; unfold Elixir.Module.Types.Descr.«empty_seen?/2»; rfl
  have tdt : ∀ d, Elixir.Module.Types.Descr.«bare_difference/2» d (.atom "term") (.atom "term") = .ok (.map []) := by
    intro d; unfold Elixir.Module.Types.Descr.«bare_difference/2»; rfl
  simp [litN, Elixir.Module.Types.Descr.«tuple_line_empty?/4», Term.list,
    Elixir.Module.Types.Descr.«tuple_line_elements_empty?/2», any_nil, Erlang.erlang.«==/2», Erlang.erlang.«/=/2»]
  rw [Elixir.Module.Types.Descr.«tuple_line_negs_empty?/4».eq_def]
  simp [Erlang.erlang.«length/1», Erlang.erlang.«==/2», Lynx.Except.orElse, Lynx.Except.andAlso]
  rw [Elixir.Module.Types.Descr.«tuple_elements_meets/4».eq_def]
  simp [tt, et]
  rw [Elixir.Module.Types.Descr.«tuple_elements_meets/4».eq_def]
  simp [te, ee]
  rw [Elixir.Module.Types.Descr.«tuple_elements_meets/4».eq_def]
  simp [Erlang.lists.«reverse/1»]
  rw [Elixir.Module.Types.Descr.«tuple_elements_empty?/7».eq_def]
  simp [tdt, empty_none_seen]
  rw [Elixir.Module.Types.Descr.«tuple_elements_empty?/7».eq_def]
  simp [dd, de]
  have rv : Erlang.lists.«reverse/2» ((Term.atom "term").cons .nil) ((Term.map Dm).cons .nil) =
      .ok ((Term.atom "term").cons ((Term.map Dm).cons .nil)) := by
    simp [Erlang.lists.«reverse/2»]
  rw [rv]
  simp only [Lynx.Except.ok_bind]
  rw [Elixir.Module.Types.Descr.«tuple_line_negs_empty?/4».eq_def]
  simp [Lynx.Except.andAlso]

/-- Intersecting lines of the walk with the open top literal keeps them. -/
theorem inter_pinv_top {p : Term} (hp : PInv t p) (k : Int) (m : Nat) (S : Term) :
    Elixir.Module.Types.Descr.«bdd_line_intersection/4» (D m) (.atom "tuple") p
      (.tuple #[.integer k, .atom "open", .nil]) S = .ok p := by
  rcases hp with rfl | ⟨a, -, rfl⟩ <;>
  simp [Elixir.Module.Types.Descr.«bdd_line_intersection/4», Elixir.Module.Types.Descr.«tuple_line_intersection/3»,
      Erlang.erlang.«length/1», Elixir.Module.Types.Descr.«tuple_sizes_strategy/4»,
      Erlang.erlang.«==/2», Lynx.Except.andAlso, Elixir.Module.Types.Descr.«zip_intersection/4»,
      Erlang.lists.«reverse/2», Term.list, Erlang.erlang.«>=/2»]
  all_goals rfl

/-- Intersecting lines of the walk with expansion literals gives lines of pairs. -/
theorem inter_pinv_lit {p e : Term} (hp : PInv t p) (he : IsT t e) (k : Int) :
    ∃ a, PElem t a ∧ (p = .tuple #[.atom "open", .nil] → a = e) ∧
      ∀ m S, Elixir.Module.Types.Descr.«bdd_line_intersection/4» (D (m + 3)) (.atom "tuple") p
      (litN e k) S = .ok (.tuple #[.atom "closed", Term.list [.atom "term", a]]) := by
  have tt : ∀ d, Elixir.Module.Types.Descr.«bare_intersection/2» d (.atom "term") (.atom "term") = .ok (.atom "term") := by
    intro d; unfold Elixir.Module.Types.Descr.«bare_intersection/2»; rfl
  rcases hp with rfl | ⟨a, ha, rfl⟩
  · refine ⟨e, Or.inl he, fun _ => rfl, fun m S => ?_⟩
    simp [litN, Elixir.Module.Types.Descr.«bdd_line_intersection/4», Elixir.Module.Types.Descr.«tuple_line_intersection/3»,
      Erlang.erlang.«length/1», Elixir.Module.Types.Descr.«tuple_sizes_strategy/4»,
      Erlang.erlang.«==/2», Lynx.Except.andAlso, Elixir.Module.Types.Descr.«zip_intersection/4»,
      Erlang.lists.«reverse/2», Term.list]
  · obtain ⟨c, run, hc⟩ := pelem_inter ha he
    refine ⟨c, hc, fun h => by simp at h, fun m S => ?_⟩
    have ae' := run (m + 2) (by omega)
    simp only [D] at ae'
    simp [litN, Elixir.Module.Types.Descr.«bdd_line_intersection/4», Elixir.Module.Types.Descr.«tuple_line_intersection/3»,
      Erlang.erlang.«length/1», Elixir.Module.Types.Descr.«tuple_sizes_strategy/4»,
      Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Lynx.Except.andAlso, Elixir.Module.Types.Descr.«zip_intersection/4»,
      Erlang.lists.«reverse/2», Term.list, tt, ae']

theorem lines_bt (dsp : Dispatcher) (kind p n next S : Term) (c : Bool) :
    Elixir.Module.Types.Descr.«bdd_lines_empty?/6» dsp kind p n (bt c) next S =
      if c then Elixir.Module.Types.Descr.«bdd_lines_empty?/6» dsp kind p n (.atom "bdd_top") next S
      else .ok (.atom "true") := by
  cases c <;> simp [bt, lines_bot]

theorem denO_pure_node (j : Int) (l : Term) (c u d : Bool) (β : Bool) :
    denO (.tuple #[.integer j, l, bt c, bt u, bt d]) (fun _ => β) = (β && c || u || !β && d) := by
  cases c <;> cases u <;> cases d <;> cases β <;> simp [denO, isOpenTop, bt]

theorem denO_litN (e : Term) (k : Int) (β : Bool) : denO (litN e k) (fun _ => β) = β := by
  simp [denO, isOpenTop, litN, Term.list, eval_leaf]

/-- Walking a tuple field of expansion literals, from a line of the walk, gives a Boolean when continuing
into `next` does. -/
theorem walk_pure_tot {m : Nat} {S next z : Term} (fz : OField (PureLit t) z) {p : Term} (hp : PInv t p)
    {negs : List Term}
    (htot : ∀ p', PInv t p' → ∀ negs', (negs' = negs ∨ ∃ e, IsT t e ∧ negs' = litN e (keyOf t) :: negs) →
      ∃ b : Bool, Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D (m + 3)) (.atom "tuple") p' (Term.list negs')
        (.atom "bdd_top") next S = .ok (boolAtom b)) :
    ∃ b : Bool, Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D (m + 3)) (.atom "tuple") p (Term.list negs) z
      next S = .ok (boolAtom b) := by
  have shape : ∃ a b, p = .tuple #[a, b] := by
    rcases hp with rfl | ⟨a, -, rfl⟩ <;> exact ⟨_, _, rfl⟩
  obtain ⟨a₀, b₀, ep⟩ := shape
  rcases pure_cases fz with ⟨k, rfl⟩ | rfl | rfl | ⟨e, he, rfl⟩ | ⟨j, e, c, u, d, he, rfl⟩
  · have r := inter_pinv_top hp k (m + 3) S
    rw [ep] at r ⊢
    rw [lines_leaf_next_pos _ _ _ _ _ _ _ _ _ _ _ r, ← ep]
    exact htot p hp negs (Or.inl rfl)
  · exact htot p hp negs (Or.inl rfl)
  · exact ⟨Bool.true, lines_bot _ _ _ _ _ _⟩
  · obtain ⟨a, ha, -, r⟩ := inter_pinv_lit hp he (keyOf t)
    have r' := r m S
    simp only [litN] at r'
    simp only [litN]
    rw [lines_leaf_next_pos _ _ _ _ _ _ _ _ _ _ _ r']
    exact htot _ (Or.inr ⟨a, ha, rfl⟩) negs (Or.inl rfl)
  · obtain ⟨a, ha, -, r⟩ := inter_pinv_lit hp he (keyOf t)
    have r' := r m S
    obtain ⟨bd, rd⟩ : ∃ b : Bool, Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D (m + 3)) (.atom "tuple") p
        (Term.list (litN e (keyOf t) :: negs)) (bt d) next S = .ok (boolAtom b) := by
      rw [lines_bt]
      cases d
      · exact ⟨Bool.true, rfl⟩
      · exact htot p hp _ (Or.inr ⟨e, he, rfl⟩)
    obtain ⟨bc, rc⟩ : ∃ b : Bool, Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D (m + 3)) (.atom "tuple")
        (.tuple #[.atom "closed", Term.list [.atom "term", a]]) (Term.list negs) (bt c) next S = .ok (boolAtom b) := by
      rw [lines_bt]
      cases c
      · exact ⟨Bool.true, rfl⟩
      · exact htot _ (Or.inr ⟨a, ha, rfl⟩) negs (Or.inl rfl)
    obtain ⟨bu, ru⟩ : ∃ b : Bool, Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D (m + 3)) (.atom "tuple") p
        (Term.list negs) (bt u) next S = .ok (boolAtom b) := by
      rw [lines_bt]
      cases u
      · exact ⟨Bool.true, rfl⟩
      · exact htot p hp negs (Or.inl rfl)
    rw [list_cons] at rd
    refine ⟨bd && bc && bu, ?_⟩
    rw [Elixir.Module.Types.Descr.«bdd_lines_empty?/6».eq_def]
    cases bd <;> cases bc <;> cases bu <;> simp [r', rd, rc, ru, Lynx.Except.andAlso, boolAtom]

/-- Walking a tuple field of expansion literals that holds the points of `β`, from a line of the walk that does,
finds a line that is not empty when continuing into `next` from such lines does. -/
theorem walk_pure_false {m : Nat} {S next z : Term} (fz : OField (PureLit t) z) {p : Term} (hp : PInv t p)
    {negs : List Term} (β : Bool) (hβ : p = .tuple #[.atom "open", .nil] ∨ β = Bool.true)
    (hz : denO z (fun _ => β) = Bool.true)
    (htot : ∀ p', PInv t p' → ∀ negs', (negs' = negs ∨ ∃ e, IsT t e ∧ negs' = litN e (keyOf t) :: negs) →
      ∃ b : Bool, Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D (m + 3)) (.atom "tuple") p' (Term.list negs')
        (.atom "bdd_top") next S = .ok (boolAtom b))
    (hfalse : ∀ p', PInv t p' → (p' = .tuple #[.atom "open", .nil] ∨ β = Bool.true) → ∀ negs',
      (negs' = negs ∨ (β = Bool.false ∧ ∃ e, IsT t e ∧ negs' = litN e (keyOf t) :: negs)) →
      Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D (m + 3)) (.atom "tuple") p' (Term.list negs')
        (.atom "bdd_top") next S = .ok (.atom "false")) :
    Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D (m + 3)) (.atom "tuple") p (Term.list negs) z next S =
      .ok (.atom "false") := by
  have shape : ∃ a b, p = .tuple #[a, b] := by
    rcases hp with rfl | ⟨a, -, rfl⟩ <;> exact ⟨_, _, rfl⟩
  obtain ⟨a₀, b₀, ep⟩ := shape
  rcases pure_cases fz with ⟨k, rfl⟩ | rfl | rfl | ⟨e, he, rfl⟩ | ⟨j, e, c, u, d, he, rfl⟩
  · have r := inter_pinv_top hp k (m + 3) S
    rw [ep] at r ⊢
    rw [lines_leaf_next_pos _ _ _ _ _ _ _ _ _ _ _ r, ← ep]
    exact hfalse p hp hβ negs (Or.inl rfl)
  · exact hfalse p hp hβ negs (Or.inl rfl)
  · simp [denO, isOpenTop] at hz
  · rw [denO_litN] at hz
    subst hz
    obtain ⟨a, ha, -, r⟩ := inter_pinv_lit hp he (keyOf t)
    have r' := r m S
    simp only [litN] at r'
    simp only [litN]
    rw [lines_leaf_next_pos _ _ _ _ _ _ _ _ _ _ _ r']
    exact hfalse _ (Or.inr ⟨a, ha, rfl⟩) (Or.inr rfl) negs (Or.inl rfl)
  · obtain ⟨a, ha, -, r⟩ := inter_pinv_lit hp he (keyOf t)
    have r' := r m S
    rw [denO_pure_node] at hz
    -- Each branch gives a Boolean, and the one holding the points of `β` is false.
    obtain ⟨bd, rd, fd⟩ : ∃ b : Bool, Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D (m + 3)) (.atom "tuple") p
        (Term.list (litN e (keyOf t) :: negs)) (bt d) next S = .ok (boolAtom b) ∧ (!β && d → b = Bool.false) := by
      rw [lines_bt]
      cases d
      · exact ⟨Bool.true, rfl, by simp⟩
      · by_cases hb : β = Bool.false
        · exact ⟨Bool.false, hfalse p hp hβ _ (Or.inr ⟨hb, e, he, rfl⟩), fun _ => rfl⟩
        · obtain ⟨b, rb⟩ := htot p hp _ (Or.inr ⟨e, he, rfl⟩)
          exact ⟨b, rb, by cases β <;> simp_all⟩
    obtain ⟨bc, rc, fc⟩ : ∃ b : Bool, Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D (m + 3)) (.atom "tuple")
        (.tuple #[.atom "closed", Term.list [.atom "term", a]]) (Term.list negs) (bt c) next S = .ok (boolAtom b) ∧
        (β && c → b = Bool.false) := by
      rw [lines_bt]
      cases c
      · exact ⟨Bool.true, rfl, by simp⟩
      · by_cases hb : β = Bool.true
        · exact ⟨Bool.false, hfalse _ (Or.inr ⟨a, ha, rfl⟩) (Or.inr hb) negs (Or.inl rfl), fun _ => rfl⟩
        · obtain ⟨b, rb⟩ := htot _ (Or.inr ⟨a, ha, rfl⟩) negs (Or.inl rfl)
          exact ⟨b, rb, by cases β <;> simp_all⟩
    obtain ⟨bu, ru, fu⟩ : ∃ b : Bool, Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D (m + 3)) (.atom "tuple") p
        (Term.list negs) (bt u) next S = .ok (boolAtom b) ∧ (u → b = Bool.false) := by
      rw [lines_bt]
      cases u
      · exact ⟨Bool.true, rfl, by simp⟩
      · exact ⟨Bool.false, hfalse p hp hβ negs (Or.inl rfl), fun _ => rfl⟩
    rw [list_cons] at rd
    have hb : (bd && bc && bu) = Bool.false := by
      cases β <;> cases c <;> cases u <;> cases d <;> simp_all
    rw [Elixir.Module.Types.Descr.«bdd_lines_empty?/6».eq_def]
    revert hb
    cases bd <;> cases bc <;> cases bu <;> simp [r', rd, rc, ru, Lynx.Except.andAlso, boolAtom]

/-- Lines of the walk after intersecting with expansion literals: pairs, of the literal's node from the open line. -/
def PNext (t p p' : Term) : Prop :=
  ∃ e a, IsT t e ∧ PElem t a ∧ p' = .tuple #[.atom "closed", Term.list [.atom "term", a]] ∧
    (p = .tuple #[.atom "open", .nil] → a = e)

/-- Walking a tuple field of expansion literals, from a line of the walk, finds only empty lines when its points
there and those continuing into `next` are disjoint, and the lines continuing into `next` that hold no point are
empty. -/
theorem walk_pure_true {m : Nat} {S next z : Term} (fz : OField (PureLit t) z) {p : Term} (hp : PInv t p)
    {negs : List Term} (fnext : Bool → Bool)
    (hyp : ∀ β, (p = .tuple #[.atom "open", .nil] ∨ β = Bool.true) → (negs = [] ∨ β = Bool.false) →
      (denO z (fun _ => β) && fnext β) = Bool.false)
    (htrue : ∀ p' negs', PInv t p' →
      ((p' = p ∧ (negs' = negs ∨ ∃ e, IsT t e ∧ negs' = litN e (keyOf t) :: negs)) ∨ (PNext t p p' ∧ negs' = negs)) →
      (∀ β, (p' = .tuple #[.atom "open", .nil] ∨ β = Bool.true) → (negs' = [] ∨ β = Bool.false) →
        fnext β = Bool.false) →
      Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D (m + 3)) (.atom "tuple") p' (Term.list negs')
        (.atom "bdd_top") next S = .ok (.atom "true")) :
    Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D (m + 3)) (.atom "tuple") p (Term.list negs) z next S =
      .ok (.atom "true") := by
  have shape : ∃ a b, p = .tuple #[a, b] := by
    rcases hp with rfl | ⟨a, -, rfl⟩ <;> exact ⟨_, _, rfl⟩
  obtain ⟨a₀, b₀, ep⟩ := shape
  rcases pure_cases fz with ⟨k, rfl⟩ | rfl | rfl | ⟨e, he, rfl⟩ | ⟨j, e, c, u, d, he, rfl⟩
  · have r := inter_pinv_top hp k (m + 3) S
    rw [ep] at r ⊢
    rw [lines_leaf_next_pos _ _ _ _ _ _ _ _ _ _ _ r, ← ep]
    refine htrue p negs hp (Or.inl ⟨rfl, Or.inl rfl⟩) fun β h₁ h₂ => ?_
    have := hyp β h₁ h₂
    rwa [denO_top, Bool.true_and] at this
  · refine htrue p negs hp (Or.inl ⟨rfl, Or.inl rfl⟩) fun β h₁ h₂ => ?_
    have := hyp β h₁ h₂
    simpa [denO, isOpenTop] using this
  · exact lines_bot _ _ _ _ _ _
  · obtain ⟨a, ha, ae, r⟩ := inter_pinv_lit hp he (keyOf t)
    have r' := r m S
    simp only [litN] at r'
    simp only [litN]
    rw [lines_leaf_next_pos _ _ _ _ _ _ _ _ _ _ _ r']
    refine htrue _ negs (Or.inr ⟨a, ha, rfl⟩) (Or.inr ⟨⟨e, a, he, ha, rfl, ae⟩, rfl⟩) fun β h₁ h₂ => ?_
    rcases h₁ with h₁ | rfl
    · simp at h₁
    · have := hyp Bool.true (Or.inr rfl) (h₂.imp id fun h => by cases h)
      rwa [denO_litN, Bool.true_and] at this
  · obtain ⟨a, ha, ae, r⟩ := inter_pinv_lit hp he (keyOf t)
    have r' := r m S
    have hyp' := fun β h₁ h₂ => hyp β h₁ h₂
    simp only [denO_pure_node] at hyp'
    have rd : Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D (m + 3)) (.atom "tuple") p
        (Term.list (litN e (keyOf t) :: negs)) (bt d) next S = .ok (.atom "true") := by
      rw [lines_bt]
      cases d
      · rfl
      · refine htrue p _ hp (Or.inl ⟨rfl, Or.inr ⟨e, he, rfl⟩⟩) fun β h₁ h₂ => ?_
        rcases h₂ with h₂ | rfl
        · cases h₂
        · have := hyp' Bool.false h₁ (Or.inr rfl)
          simpa using this
    have rc : Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D (m + 3)) (.atom "tuple")
        (.tuple #[.atom "closed", Term.list [.atom "term", a]]) (Term.list negs) (bt c) next S = .ok (.atom "true") := by
      rw [lines_bt]
      cases c
      · rfl
      · refine htrue _ negs (Or.inr ⟨a, ha, rfl⟩) (Or.inr ⟨⟨e, a, he, ha, rfl, ae⟩, rfl⟩) fun β h₁ h₂ => ?_
        rcases h₁ with h₁ | rfl
        · simp at h₁
        · have := hyp' Bool.true (Or.inr rfl) h₂
          simpa using this
    have ru : Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D (m + 3)) (.atom "tuple") p
        (Term.list negs) (bt u) next S = .ok (.atom "true") := by
      rw [lines_bt]
      cases u
      · rfl
      · refine htrue p negs hp (Or.inl ⟨rfl, Or.inl rfl⟩) fun β h₁ h₂ => ?_
        have := hyp' β h₁ h₂
        simpa using this
    rw [list_cons] at rd
    rw [Elixir.Module.Types.Descr.«bdd_lines_empty?/6».eq_def]
    simp [r', rd, rc, ru, Lynx.Except.andAlso]

theorem tuple_diff_same {e e' : Term} (he : IsT t e) (he' : IsT t e') (d : Dispatcher) :
    Elixir.Module.Types.Descr.«bare_difference/3» d (.atom "tuple") (litN e (keyOf t)) (litN e' (keyOf t)) =
      .ok (.atom "bdd_bot") := by
  have ex := pureLit_exact (t := t) ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  simp only [litN, Term.list] at ex
  simp [Elixir.Module.Types.Descr.«bare_difference/3», Elixir.Module.Types.Descr.«tuple_difference/2», litN, Term.list]
  unfold Elixir.Module.Types.Descr.«bdd_difference/2»
  simp [Erlang.erlang.«=:=/2», ex]

theorem empty_pure_none {M : List (Term × Term)} (pM : PureMap t M)
    (h : ∀ name, mapLookup M (.atom name) = Option.none) (S : List (Term × Term)) (d : Dispatcher) :
    Elixir.Module.Types.Descr.«empty_seen?/2» d (.map M) (.map S) = .ok (.atom "true") := by
  cases M with
  | nil => exact empty_none_seen d _
  | cons kv rest =>
    exfalso
    have some : (mapLookup (kv :: rest) kv.1).isSome := by
      simp [mapLookup, equalExact_eq_decide, Term.compareExact_self]
    rcases pM.keys kv.1 some with e | e | e | e | e | e <;>
      (rw [e] at some; rw [h] at some; cases some)

/-- The difference of nodes is empty. -/
theorem diff_nodes_empty {e e' : Term} (he : IsT t e) (he' : IsT t e') (S : List (Term × Term)) (m : Nat) :
    ∃ Dm, Elixir.Module.Types.Descr.«bare_difference/2» (D (m + 2)) e e' = .ok (.map Dm) ∧
      Elixir.Module.Types.Descr.«empty_seen?/2» (D (m + 2)) (.map Dm) (.map S) = .ok (.atom "true") := by
  obtain ⟨Dm, dr, pD, -, lk, ln⟩ := diff_pureA t _ _ _ (expN_pure he) (expN_pure he') (Or.inl rfl)
  refine ⟨Dm, ?_, empty_pure_none pD (fun name => ?_) S _⟩
  · rw [diff_node_l he.node (m + 1) (expand_isT he (m + 1)) e' (node_ne_term he') (node_ne_none he'.node),
      diff_node_r he'.node (m + 1) (expand_isT he' (m + 1))]
    exact dr _ (by omega)
  by_cases nt : name = "tuple"
  · subst nt
    rw [lk "tuple" _ _ _ (by simp [mapLookup]) (by simp [mapLookup]) (tuple_diff_same he he')]
    simp [kept]
  by_cases na : name = "atom"
  · subst na
    have fa : FieldOk "atom" (.tuple #[.atom "union", .map [(.atom "nil", .nil)]]) :=
      fieldP_other ((expN_pure he).fields "atom" _ (by simp [mapLookup])) (by decide)
    obtain ⟨r, run, k, -, am, -⟩ := diff_key "atom" _ _ fa fa
    rw [lk "atom" _ _ r (by simp [mapLookup]) (by simp [mapLookup]) run]
    cases kw : kept (.atom "atom", r)
    · rfl
    · exfalso
      obtain h | ⟨-, -, q, hq⟩ | h := k kw
      · exact absurd h.1 (by decide)
      · have := am rfl q
        rw [kw, ite_eq_left rfl, hq] at this
        revert this
        cases amemV (some (.tuple #[.atom "union", .map [(.atom "nil", .nil)]])) q <;> simp
      · exact h.2.1 rfl
  · rw [ln name (by simp [mapLookup, nt, na])]
    simp [mapLookup, nt, na]

/-- Lines of pairs of a node and `term`, without an expansion literal, are empty. -/
theorem lines_pair_neg {e e' : Term} (he : IsT t e) (he' : IsT t e') {S : List (Term × Term)}
    (noid : idIn (nodeOf t) S = Bool.false) (m : Nat) :
    Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D (m + 4)) (.atom "tuple")
      (.tuple #[.atom "closed", Term.list [.atom "term", e]]) (Term.list [litN e' (keyOf t)])
      (.atom "bdd_top") (.atom "bdd_top") (.map S) = .ok (.atom "true") := by
  rw [lines_top, line_empty_tuple]
  have els := els_pelem (Or.inl he) noid (m + 2)
  obtain ⟨c, rc, hc⟩ := pelem_inter (Or.inl he) he'
  have ec := pelem_empty hc noid (m + 3)
  have rc' := rc (m + 4) (by omega)
  obtain ⟨Dm, dd, de⟩ := diff_nodes_empty he he' S (m + 2)
  have tt : ∀ d, Elixir.Module.Types.Descr.«bare_intersection/2» d (.atom "term") (.atom "term") = .ok (.atom "term") := by
    intro d; unfold Elixir.Module.Types.Descr.«bare_intersection/2»; rfl
  have et : ∀ d S, Elixir.Module.Types.Descr.«empty_seen?/2» d (.atom "term") S = .ok (.atom "false") := by
    intro d S; unfold Elixir.Module.Types.Descr.«empty_seen?/2»; rfl
  have tdt : ∀ d, Elixir.Module.Types.Descr.«bare_difference/2» d (.atom "term") (.atom "term") = .ok (.map []) := by
    intro d; unfold Elixir.Module.Types.Descr.«bare_difference/2»; rfl
  simp only [Term.list] at els
  simp [litN, Elixir.Module.Types.Descr.«tuple_line_empty?/4», Term.list, els, Erlang.erlang.«==/2», Erlang.erlang.«/=/2»]
  rw [Elixir.Module.Types.Descr.«tuple_line_negs_empty?/4».eq_def]
  simp [Erlang.erlang.«length/1», Erlang.erlang.«==/2», Lynx.Except.orElse, Lynx.Except.andAlso]
  rw [Elixir.Module.Types.Descr.«tuple_elements_meets/4».eq_def]
  simp [tt, et]
  rw [Elixir.Module.Types.Descr.«tuple_elements_meets/4».eq_def]
  simp [rc', ec]
  rw [Elixir.Module.Types.Descr.«tuple_elements_meets/4».eq_def]
  simp [Erlang.lists.«reverse/1»]
  rw [Elixir.Module.Types.Descr.«tuple_elements_empty?/7».eq_def]
  simp [tdt, empty_none_seen]
  rw [Elixir.Module.Types.Descr.«tuple_elements_empty?/7».eq_def]
  simp [dd, de]
  rw [Elixir.Module.Types.Descr.«tuple_elements_empty?/7».eq_def]
  simp
  rw [Elixir.Module.Types.Descr.«tuple_empty_arity?/7».eq_def]
  simp [Erlang.erlang.«==/2»]

theorem pure_denO_const {z : Term} (fz : OField (PureLit t) z) {ρ : Term → Bool} {β : Bool}
    (hl : ∀ e, IsT t e → ρ (litN e (keyOf t)) = β) : denO z ρ = denO z (fun _ => β) := by
  rcases pure_cases fz with ⟨k, rfl⟩ | rfl | rfl | ⟨e, he, rfl⟩ | ⟨j, e, c, u, d, he, rfl⟩
  · rw [denO_top, denO_top]
  · simp [denO, isOpenTop]
  · simp [denO, isOpenTop]
  · rw [denO_litN]
    simp [denO, isOpenTop, litN, Term.list, eval_leaf]
    exact hl e he
  · rw [denO_pure_node]
    have h := hl e he
    cases c <;> cases u <;> cases d <;> simp [denO, isOpenTop, bt, h]

/-- Lines of the walk decide their emptiness, under any seen set. -/
theorem pure_line_tot {p : Term} (hp : PInv t p) {negs : List Term}
    (hn : ∀ N ∈ negs, ∃ e, IsT t e ∧ N = litN e (keyOf t)) (S : List (Term × Term)) (m : Nat) :
    ∃ b : Bool, Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D (m + 3)) (.atom "tuple") p (Term.list negs)
      (.atom "bdd_top") (.atom "bdd_top") (.map S) = .ok (boolAtom b) := by
  have lits : ∀ N ∈ negs, TupleLit (Pure t) N := fun N mN => by
    obtain ⟨e, he, rfl⟩ := hn N mN
    exact ⟨_, "closed", [.atom "term", e], rfl, Or.inr rfl, by
      intro a ma; simp at ma; rcases ma with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl he)⟩
  rw [lines_top]
  rcases hp with rfl | ⟨a, ha, rfl⟩
  · obtain ⟨b, hb⟩ := line_seen_total (tag := "open") (l := []) (pureOk t) (pureDiff t) S (by simp) lits
    exact ⟨b, by rw [line_empty_tuple]; exact hb _ (by omega)⟩
  · obtain ⟨b, hb⟩ := line_seen_total (tag := "closed") (l := [.atom "term", a]) (pureOk t) (pureDiff t) S (by
      intro x mx; simp at mx; rcases mx with rfl | rfl
      · exact Or.inl rfl
      · exact pelem_pure ha) lits
    exact ⟨b, by rw [line_empty_tuple]; exact hb _ (by omega)⟩

/-- Lines of the walk holding the points of `β` are not empty. -/
theorem pure_line_false {p : Term} (hp : PInv t p) {negs : List Term} {β : Bool}
    (hβ : p = .tuple #[.atom "open", .nil] ∨ β = Bool.true)
    (hn : negs = [] ∨ (β = Bool.false ∧ ∃ e, IsT t e ∧ negs = [litN e (keyOf t)]) ∨
      (β = Bool.false ∧ ∃ e e', IsT t e ∧ IsT t e' ∧ negs = [litN e' (keyOf t), litN e (keyOf t)]))
    {S : List (Term × Term)} (noid : idIn (nodeOf t) S = Bool.false) (m : Nat) :
    Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D (m + 4)) (.atom "tuple") p (Term.list negs)
      (.atom "bdd_top") (.atom "bdd_top") (.map S) = .ok (.atom "false") := by
  rcases hn with rfl | ⟨rfl, e, he, rfl⟩ | ⟨rfl, e, e', he, he', rfl⟩
  · rcases hp with rfl | ⟨a, ha, rfl⟩
    · exact tuple_walk_top _ _
    · exact lines_pair ha noid (m + 2)
  · rcases hβ with rfl | h
    · exact walk_neg_node e (keyOf t) _ _
    · cases h
  · rcases hβ with rfl | h
    · exact lines_open_two he he' _ _ noid m
    · cases h

/-- `bdd_disjoint?/4` answers `true` on tuple fields of expansion literals only when they share no point, under
seen sets of higher BDDs. -/
theorem pure_disj_sound {x y : Term} (fx : OField (PureLit t) x) (fy : OField (PureLit t) y)
    (S : List (Term × Term)) :
    ∃ b : Bool, (∀ m, 10 ≤ m →
        Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) (.atom "tuple") x y (.map S) = .ok (boolAtom b)) ∧
      ∀ N, lh x < N → lh y < N → SafeN N S → b = Bool.true →
        ∀ ρ, Resp ρ → (denO x ρ && denO y ρ) = Bool.false := by
  obtain ⟨b, hb⟩ := fieldP_disjoint (t := t) (name := "tuple") (Or.inr ⟨rfl, fx⟩) (Or.inr ⟨rfl, fy⟩)
    (Or.inr (Or.inl rfl)) S
  refine ⟨b, fun m hm => hb m (by omega), fun N hx hy hS bt ρ hρ => ?_⟩
  subst bt
  have run := hb 10 (by omega)
  dsimp only at run
  -- Valuations respecting the expansion literal take a single value on them.
  obtain ⟨β, hl⟩ : ∃ β : Bool, ∀ e, IsT t e → ρ (litN e (keyOf t)) = β := by
    by_cases ex : ∃ e, IsT t e
    · obtain ⟨e₀, he₀⟩ := ex
      exact ⟨ρ (litN e₀ (keyOf t)), fun e he => hρ _ _ (lit_compare he he₀ _)⟩
    · exact ⟨Bool.true, fun e he => absurd ⟨e, he⟩ ex⟩
  rw [pure_denO_const fx hl, pure_denO_const fy hl]
  cases hxy : (denO x (fun _ => β) && denO y (fun _ => β))
  · rfl
  exfalso
  simp only [Bool.and_eq_true] at hxy
  obtain ⟨dx, dy⟩ := hxy
  have xb : x ≠ .atom "bdd_bot" := by rintro rfl; simp [denO, isOpenTop] at dx
  have yb : y ≠ .atom "bdd_bot" := by rintro rfl; simp [denO, isOpenTop] at dy
  by_cases same : compareExact (fuel y x) y x = .eq
  · rw [disjoint_same _ _ _ _ _ same xb yb] at run
    simp only [Elixir.Module.Types.Descr.«empty_key?/3»] at run
    have v := pure_empty_val fx (not_seen hS hx "tuple") (safeN_noid hS _) (m := 10) (by omega)
    rw [v] at run
    have e : (!denO x (fun _ => Bool.true) && !denO x (fun _ => Bool.false)) = Bool.true := by
      cases h : (!denO x (fun _ => Bool.true) && !denO x (fun _ => Bool.false)) <;> simp_all [boolAtom]
    cases β <;> simp_all
  rw [disj_step rfl xb yb same (disj_fresh hS hx hy "tuple")] at run
  have noid : idIn (nodeOf t) (S ++ [(disjKey "tuple" x y, .atom "true")]) = Bool.false := by
    have := safeN_noid hS t
    simp [idIn, disjKey] at this ⊢
    refine ⟨this, ?_⟩
    simp only [nodeOf]
    rw [compareExact_step]
    simp [Compare.compareStep]
  -- The walk of `x` continuing into `y` finds a line holding the points of `β`.
  have tot : ∀ negs, (∀ N ∈ negs, ∃ e, IsT t e ∧ N = litN e (keyOf t)) → ∀ p', PInv t p' → ∀ negs',
      (negs' = negs ∨ ∃ e, IsT t e ∧ negs' = litN e (keyOf t) :: negs) →
      ∃ b : Bool, Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D (7 + 3)) (.atom "tuple") p' (Term.list negs')
        (.atom "bdd_top") (.atom "bdd_top") (.map (S ++ [(disjKey "tuple" x y, .atom "true")])) =
          .ok (boolAtom b) := by
    intro negs negsL p' hp' negs' hn'
    refine pure_line_tot hp' ?_ _ 7
    rcases hn' with rfl | ⟨e, he, rfl⟩
    · exact negsL
    · intro N mN
      rcases List.mem_cons.mp mN with rfl | mN
      · exact ⟨e, he, rfl⟩
      · exact negsL N mN
  have totY : ∀ p, PInv t p → ∀ negs, (∀ N ∈ negs, ∃ e, IsT t e ∧ N = litN e (keyOf t)) →
      ∃ b : Bool, Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D 10) (.atom "tuple") p (Term.list negs)
        (.atom "bdd_top") y (.map (S ++ [(disjKey "tuple" x y, .atom "true")])) = .ok (boolAtom b) := by
    intro p hp negs negsL
    by_cases yt : y = .atom "bdd_top"
    · subst yt
      exact tot negs negsL p hp negs (Or.inl rfl)
    · rw [lines_top_next _ _ _ _ _ _ yt]
      exact walk_pure_tot (m := 7) fy hp (tot negs negsL)
  have falseY : ∀ p, PInv t p → (p = .tuple #[.atom "open", .nil] ∨ β = Bool.true) → ∀ negs,
      (negs = [] ∨ (β = Bool.false ∧ ∃ e, IsT t e ∧ negs = [litN e (keyOf t)])) →
      Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D 10) (.atom "tuple") p (Term.list negs)
        (.atom "bdd_top") y (.map (S ++ [(disjKey "tuple" x y, .atom "true")])) = .ok (.atom "false") := by
    intro p hp hβ negs hn
    have negsL : ∀ N ∈ negs, ∃ e, IsT t e ∧ N = litN e (keyOf t) := by
      rcases hn with rfl | ⟨-, e, he, rfl⟩
      · simp
      · intro N mN; simp at mN; exact ⟨e, he, mN⟩
    have fls : ∀ p', PInv t p' → (p' = .tuple #[.atom "open", .nil] ∨ β = Bool.true) → ∀ negs',
        (negs' = negs ∨ (β = Bool.false ∧ ∃ e, IsT t e ∧ negs' = litN e (keyOf t) :: negs)) →
        Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D (7 + 3)) (.atom "tuple") p' (Term.list negs')
          (.atom "bdd_top") (.atom "bdd_top") (.map (S ++ [(disjKey "tuple" x y, .atom "true")])) =
            .ok (.atom "false") := by
      intro p' hp' hβ' negs' hn'
      refine pure_line_false hp' hβ' ?_ noid 6
      rcases hn' with rfl | ⟨hb, e', he', rfl⟩
      · rcases hn with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h)
      · rcases hn with rfl | ⟨-, e, he, rfl⟩
        · exact Or.inr (Or.inl ⟨hb, e', he', rfl⟩)
        · exact Or.inr (Or.inr ⟨hb, e, e', he, he', rfl⟩)
    by_cases yt : y = .atom "bdd_top"
    · subst yt
      exact fls p hp hβ negs (Or.inl rfl)
    · rw [lines_top_next _ _ _ _ _ _ yt]
      exact walk_pure_false (m := 7) fy hp β hβ dy (tot negs negsL) fls
  have walkX := walk_pure_false (m := 7) fx (p := .tuple #[.atom "open", .nil]) (negs := []) (Or.inl rfl) β
    (Or.inl rfl) dx
    (fun p' hp' negs' hn' => totY p' hp' negs' (by
      rcases hn' with rfl | ⟨e, he, rfl⟩
      · simp
      · intro N mN; simp at mN; exact ⟨e, he, mN⟩))
    (fun p' hp' hβ' negs' hn' => falseY p' hp' hβ' negs' (by
      rcases hn' with rfl | ⟨hb, e, he, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hb, e, he, rfl⟩))
  simp only [Term.list] at walkX
  rw [walkX] at run
  simp [boolAtom] at run

/-- `bdd_disjoint?/4` decides exactly whether tuple fields of expansion literals share a point, under seen sets
of higher BDDs. -/
theorem pure_disj_exact {x y : Term} (fx : OField (PureLit t) x) (fy : OField (PureLit t) y)
    (S : List (Term × Term)) :
    ∃ b : Bool, (∀ m, 10 ≤ m →
        Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) (.atom "tuple") x y (.map S) = .ok (boolAtom b)) ∧
      ∀ N, lh x < N → lh y < N → SafeN N S →
        (b = Bool.true ↔ ∀ ρ, Resp ρ → (denO x ρ && denO y ρ) = Bool.false) := by
  obtain ⟨b, hb, sound⟩ := pure_disj_sound fx fy S
  refine ⟨b, hb, fun N hx hy hS => ⟨sound N hx hy hS, fun hdisj => ?_⟩⟩
  have hc : ∀ β, (denO x (fun _ => β) && denO y (fun _ => β)) = Bool.false := fun β => hdisj _ (resp_const β)
  have run := hb 10 (by omega)
  by_cases xb : x = .atom "bdd_bot"
  · subst xb
    unfold Elixir.Module.Types.Descr.«bdd_disjoint?/4» at run
    cases b <;> simp_all [boolAtom]
  by_cases yb : y = .atom "bdd_bot"
  · subst yb
    have e : Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D 10) (.atom "tuple") x (.atom "bdd_bot") (.map S) =
        .ok (.atom "true") := by unfold Elixir.Module.Types.Descr.«bdd_disjoint?/4»; split <;> simp_all
    rw [e] at run
    cases b <;> simp_all [boolAtom]
  by_cases same : compareExact (fuel y x) y x = .eq
  · rw [disjoint_same _ _ _ _ _ same xb yb] at run
    simp only [Elixir.Module.Types.Descr.«empty_key?/3»] at run
    have v := pure_empty_val fx (not_seen hS hx "tuple") (safeN_noid hS _) (m := 10) (by omega)
    rw [v] at run
    have dy : ∀ β, denO y (fun _ => β) = denO x (fun _ => β) := fun β =>
      (denO_congr pureLit_not fx fy (Lynx.Term.compare_eq_symm (compare_eq_of_compareExact_eq _ _ same))
        (resp_const β)).symm
    have h₁ := hc Bool.true
    have h₂ := hc Bool.false
    rw [dy, Bool.and_self] at h₁ h₂
    rw [h₁, h₂] at run
    cases b <;> simp_all [boolAtom]
  rw [disj_step rfl xb yb same (disj_fresh hS hx hy "tuple")] at run
  have noid : idIn (nodeOf t) (S ++ [(disjKey "tuple" x y, .atom "true")]) = Bool.false := by
    have := safeN_noid hS t
    simp [idIn, disjKey] at this ⊢
    refine ⟨this, ?_⟩
    simp only [nodeOf]
    rw [compareExact_step]
    simp [Compare.compareStep]
  have walk := walk_pure_true (m := 7) (S := .map (S ++ [(disjKey "tuple" x y, .atom "true")])) (next := y) fx
    (p := .tuple #[.atom "open", .nil]) (negs := []) (Or.inl rfl)
    (fun β => denO y (fun _ => β)) (fun β _ _ => hc β) (fun p' negs' hp' hpn cond => ?_)
  · simp only [Term.list] at walk
    rw [walk] at run
    cases b <;> simp_all [boolAtom]
  by_cases yt : y = .atom "bdd_top"
  · subst yt
    exfalso
    rcases hpn with ⟨rfl, -⟩ | ⟨⟨e, a, he, ha, rfl, -⟩, rfl⟩
    · have := cond Bool.false (Or.inl rfl) (Or.inr rfl)
      simp [denO, isOpenTop] at this
    · have := cond Bool.true (Or.inr rfl) (Or.inl rfl)
      simp [denO, isOpenTop] at this
  rw [lines_top_next _ _ _ _ _ _ yt]
  refine walk_pure_true (m := 7) fy hp' (fun _ => Bool.true) (fun β h₁ h₂ => by
    rw [Bool.and_true]; exact cond β h₁ h₂) (fun p'' negs'' hp'' hpn' cond' => ?_)
  -- The lines continuing into the top that hold no point are pairs without an expansion literal.
  have nP0 : p'' ≠ .tuple #[.atom "open", .nil] := fun e => by
    have := cond' Bool.false (Or.inl e) (Or.inr rfl); cases this
  have nNil : negs'' ≠ [] := fun e => by
    rcases hp'' with h | ⟨a, -, rfl⟩
    · exact nP0 h
    · have := cond' Bool.true (Or.inr rfl) (Or.inl e); cases this
  rcases hpn' with ⟨rfl, hn⟩ | ⟨⟨e'', a'', he'', ha'', rfl, ae''⟩, rfl⟩
  · rcases hpn with ⟨rfl, -⟩ | ⟨⟨e, a, he, ha, rfl, ae⟩, rfl⟩
    · exact absurd rfl nP0
    · rcases hn with rfl | ⟨e', he', rfl⟩
      · exact absurd rfl nNil
      · rw [ae rfl]
        exact lines_pair_neg he he' noid 6
  · rcases hpn with ⟨rfl, hn⟩ | ⟨⟨e, a, he, ha, rfl, -⟩, rfl⟩
    · rcases hn with rfl | ⟨e', he', rfl⟩
      · exact absurd rfl nNil
      · rw [ae'' rfl]
        exact lines_pair_neg he'' he' noid 6
    · exact absurd rfl nNil

/-- Tuple fields of expansion literals of the node `t`, at the bottom level. -/
theorem pureKind {K : Nat} (hK : 10 ≤ K) : KindOk K "tuple" (OField (PureLit t)) Resp where
  resp := fun _ h => h
  wit := ⟨_, resp_const Bool.true⟩
  top := fun t' ht => by
    rcases ht with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨-, rfl⟩ | ⟨h, _⟩ <;> try simp at h
    exact ⟨Or.inl ⟨_, rfl⟩, lh_top_leaf _, fun p _ => by rw [dn_tuple, denO_top]⟩
  congr := fun fx fx' e p hp => by
    rw [dn_tuple, dn_tuple]
    exact denO_congr pureLit_not fx fx' e hp
  union := fun {x y} fx fy => by
    obtain ⟨w, run, fw, sem⟩ := pure_union fx fy
    refine ⟨w, fun m _ => by simp [Elixir.Module.Types.Descr.«bare_union/3», run], fw,
      fun p hp => by rw [dn_tuple, dn_tuple, dn_tuple, sem _ hp], pure_lh_bound fx fy fw fun ⟨k, ex⟩ _ => ?_⟩
    subst ex
    rw [tuple_union_shape.1] at run
    cases run
    exact lh_top_leaf _
  inter := fun {x y} fx fy => by
    obtain ⟨w, run, k, d⟩ := open_inter_spec pureLit_not _ tuple_inter_shape.1 tuple_inter_shape.2.1
      tuple_inter_shape.2.2 (.atom "tuple") fx fy
    refine ⟨w, fun m _ => by simp [Elixir.Module.Types.Descr.«bare_intersection/3», run],
      fun kw => ⟨(k kw).1, pure_lh_bound fx fy (k kw).1 fun ⟨k₁, ex⟩ ⟨k₂, ey⟩ => ?_⟩, fun p hp => ?_⟩
    · subst ex ey
      rw [tuple_inter_shape.1] at run
      cases run
      exact lh_top_leaf _
    · cases kk : kept (.atom "tuple", w)
      · rw [keptO_false kk, dn_none, dn_tuple, dn_tuple, d kk _ hp]
      · rw [keptO_true kk, dn_tuple, dn_tuple, dn_tuple, (k kk).2 _ hp]
  diff := fun {x y} fx fy => by
    obtain ⟨w, run, fw, sem⟩ := pure_diff_sem fx fy
    refine ⟨w, fun m _ => by simp [Elixir.Module.Types.Descr.«bare_difference/3», run],
      fun kw => ⟨fw, pure_lh_bound fx fy fw fun ⟨k₁, ex⟩ ⟨k₂, ey⟩ => ?_⟩, fun p hp => ?_⟩
    · subst ex ey
      have : w = .atom "bdd_bot" := by
        unfold Elixir.Module.Types.Descr.«tuple_difference/2» at run
        simp at run
        exact run.symm
      subst this
      simp [kept] at kw
    · cases kk : kept (.atom "tuple", w)
      · rw [keptO_false kk, dn_none, dn_tuple, dn_tuple, ← sem _ hp,
          dropped_bdd (by rw [kept_name]; exact kk) (pure_nz fw)]
        simp [denO, isOpenTop]
      · rw [keptO_true kk, dn_tuple, dn_tuple, dn_tuple, sem _ hp]
  opt_unionU := fun {x y} S fx fy => by
    obtain ⟨w, run, fw, sem⟩ := pure_opt_union fx fy
    exact ⟨w, fun m _ => by simpa [Elixir.Module.Types.Descr.«opt_union/4»] using run m, fw,
      fun p hp => by rw [dn_tuple, dn_tuple, dn_tuple, sem _ hp]⟩
  opt_interU := fun {x y} S fx fy => by
    obtain ⟨w, run, fw, sem⟩ := pure_opt_inter fx fy (.map S)
    refine ⟨w, fun m hm => by simpa [Elixir.Module.Types.Descr.«opt_intersection/4»] using run m (by omega),
      fun _ => fw, fun p hp => ?_⟩
    cases kk : kept (.atom "tuple", w)
    · rw [keptO_false kk, dn_none, dn_tuple, dn_tuple, ← sem _ hp,
        dropped_bdd (by rw [kept_name]; exact kk) (pure_nz fw)]
      simp [denO, isOpenTop]
    · rw [keptO_true kk, dn_tuple, dn_tuple, dn_tuple, sem _ hp]
  opt_diffU := fun {x y} S fx fy => by
    obtain ⟨w, run, fw, sem⟩ := pure_opt_diffU fx fy
    refine ⟨w, fun m hm => ?_, fun _ => fw, fun p hp => ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      simpa [Elixir.Module.Types.Descr.«opt_difference/4»] using run n (by omega)
    cases kk : kept (.atom "tuple", w)
    · rw [keptO_false kk, dn_none, dn_tuple, dn_tuple, ← sem _ hp,
        dropped_bdd (by rw [kept_name]; exact kk) (pure_nz fw)]
      simp [denO, isOpenTop]
    · rw [keptO_true kk, dn_tuple, dn_tuple, dn_tuple, sem _ hp]
  empty := fun {x} S fx => by
    obtain ⟨b, run⟩ := pure_tuple_empty fx S
    refine ⟨b, fun m hm => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using run m (by omega),
      fun N hx hS => ?_⟩
    have v := pure_empty_val fx (not_seen hS hx "tuple") (safeN_noid hS _) (m := 2) (by omega)
    rw [run 2 (by omega)] at v
    have hb : b = (!denO x (fun _ => Bool.true) && !denO x (fun _ => Bool.false)) := by
      cases b <;> cases h : (!denO x (fun _ => Bool.true) && !denO x (fun _ => Bool.false)) <;> simp_all [boolAtom]
    subst hb
    constructor
    · intro h p hp
      rw [dn_tuple]
      obtain ⟨c, hc⟩ := pure_val fx hp
      rw [hc]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      cases c
      · exact h.2
      · exact h.1
    · intro h
      have h₁ := h (0, .nil, fun _ => Bool.true) (resp_const _)
      have h₂ := h (0, .nil, fun _ => Bool.false) (resp_const _)
      rw [dn_tuple] at h₁ h₂
      simp [h₁, h₂]
  disj := fun {x y} S fx fy => by
    obtain ⟨b, run, ex⟩ := pure_disj_exact fx fy S
    refine ⟨b, fun m hm => run m (by omega), fun N hx hy hS => (ex N hx hy hS).trans
      ⟨fun h p hp => by rw [dn_tuple, dn_tuple]; exact h _ hp,
        fun h ρ hρ => by have := h (0, .nil, ρ) hρ; rwa [dn_tuple, dn_tuple] at this⟩⟩

end

/-- The kinds of the bottom level. -/
theorem kinds0 (t : Term) {K : Nat} (hK : 10 ≤ K) :
    Kinds K (OField (PureLit t)) (FieldOk "list") (FieldOk "map") Resp Resp Resp :=
  ⟨pureKind hK, topKind "list" (Or.inl rfl) (by omega), topKind "map" (Or.inr rfl) (by omega)⟩

end Elixir.STTDescrProofsTest.Nest

/-! Function values of arity n are finite graphs of rows (x, y): each argument x_j is a value or the probe ★
(`none`), and the result y is a value or the error Ω (`none`). The row (★ⁿ, Ω) is not allowed, so the top
function of arity n is the arrow (none, …, none) → term. A function belongs to an arrow when every row whose
arguments are ★ or in the arrow's arguments returns a value in the arrow's return. -/

namespace Elixir.STTDescrProofsTest.FunSem

variable {V : Type}

abbrev Row (V : Type) := List (Option V) × Option V
abbrev Arrow (V : Type) := List (V → Prop) × (V → Prop)

/-- An argument or a result: a value of the set, or, when not flagged, ★ or Ω. -/
def Opt (flag : Bool) (a : V → Prop) : Option V → Prop
  | none => flag = false
  | some v => a v

/-- The arguments a row passes to an arrow: ★ or members of the arrow's argument types. -/
def InDom : List (V → Prop) → List (Option V) → Prop
  | [], [] => True
  | t :: ts, o :: os => Opt false t o ∧ InDom ts os
  | [], _ :: _ => False
  | _ :: _, [] => False

/-- A row an arrow allows: when the arrow applies, the row returns a value of its return type. -/
def Allows (a : Arrow V) (r : Row V) : Prop :=
  InDom a.1 r.1 → ∃ y, r.2 = some y ∧ a.2 y

/-- The flagged arguments of `phi`: each one is a value of its set, or ★ when not flagged. -/
def Args : List (Bool × (V → Prop)) → List (Option V) → Prop
  | [], [] => True
  | (b, a) :: as, o :: os => Opt b a o ∧ Args as os
  | [], _ :: _ => False
  | _ :: _, [] => False

/-- No row with these arguments and result is allowed by all the arrows. -/
def NoRow (args : List (Bool × (V → Prop))) (ret : Bool × (V → Prop)) (P : List (Arrow V)) : Prop :=
  ∀ x y, Args args x → Opt ret.1 ret.2 y → ¬∀ p ∈ P, Allows p (x, y)

/-- The arguments of the recursive calls that skip an arrow through each of its arguments. -/
def Skips : List (V → Prop) → List (Bool × (V → Prop)) → List (List (Bool × (V → Prop)))
  | u :: us, (b, a) :: as => ((true, fun v => a v ∧ ¬u v) :: as) :: (Skips us as).map ((b, a) :: ·)
  | [], _ => []
  | _ :: _, [] => []

/-- The `phi` recursion over sets, without its shortcuts. -/
def phiS (args : List (Bool × (V → Prop))) (ret : Bool × (V → Prop)) : List (Arrow V) → Prop
  | [] => (∃ p ∈ args, p.1 = true ∧ ∀ v, ¬p.2 v) ∨ (ret.1 = true ∧ ∀ v, ¬ret.2 v)
  | (us, s) :: P => phiS args (true, fun v => ret.2 v ∧ s v) P ∧ ∀ a ∈ Skips us args, phiS a ret P

theorem opt_exists (b : Bool) (a : V → Prop) : (∃ o, Opt b a o) ↔ (b = true → ∃ v, a v) := by
  constructor
  · rintro ⟨o, h⟩ hb
    cases o with
    | none => simp [Opt] at h; simp_all
    | some v => exact ⟨v, h⟩
  · intro h
    cases b
    · exact ⟨none, rfl⟩
    · obtain ⟨v, hv⟩ := h rfl; exact ⟨some v, hv⟩

theorem args_exists : ∀ (args : List (Bool × (V → Prop))),
    (∃ x, Args args x) ↔ ∀ p ∈ args, p.1 = true → ∃ v, p.2 v
  | [] => ⟨fun _ => by simp, fun _ => ⟨[], trivial⟩⟩
  | (b, a) :: as => by
    constructor
    · rintro ⟨x, h⟩
      cases x with
      | nil => cases h
      | cons o os =>
        obtain ⟨ho, hs⟩ := h
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact (opt_exists b a).mp ⟨o, ho⟩
        · exact (args_exists as).mp ⟨os, hs⟩ p hp
    · intro h
      obtain ⟨o, ho⟩ := (opt_exists b a).mpr (h (b, a) (by simp))
      obtain ⟨os, hs⟩ := (args_exists as).mpr fun p hp => h p (by simp [hp])
      exact ⟨o :: os, ho, hs⟩

/-- Arguments outside an arrow's domain are those of a call that skips the arrow through one argument. -/
theorem args_skips : ∀ (us : List (V → Prop)) (args : List (Bool × (V → Prop))) (x : List (Option V)),
    us.length = args.length → ((Args args x ∧ ¬InDom us x) ↔ ∃ a ∈ Skips us args, Args a x)
  | [], [], x, _ => by
    cases x <;> simp [Args, InDom, Skips]
  | u :: us, (b, a) :: as, x, len => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at len
    cases x with
    | nil => simp [Args, Skips]
    | cons o os =>
      have ih := args_skips us as os len
      simp only [Args, InDom, Skips, List.mem_cons, List.mem_map]
      constructor
      · rintro ⟨⟨ho, hs⟩, hn⟩
        by_cases hu : Opt false u o
        · have : ¬InDom us os := fun h => hn ⟨hu, h⟩
          obtain ⟨a', ma, ha⟩ := ih.mp ⟨hs, this⟩
          exact ⟨_, Or.inr ⟨a', ma, rfl⟩, ho, ha⟩
        · cases o with
          | none => exact absurd rfl hu
          | some v => exact ⟨_, Or.inl rfl, ⟨ho, hu⟩, hs⟩
      · rintro ⟨a', ha' | ⟨a'', ma, rfl⟩, hx⟩
        · subst ha'
          obtain ⟨ho, hs⟩ := hx
          cases o with
          | none => cases ho
          | some v => exact ⟨⟨ho.1, hs⟩, fun h => ho.2 h.1⟩
        · obtain ⟨ho, hs⟩ := hx
          obtain ⟨hs', hn⟩ := ih.mpr ⟨a'', ma, hs⟩
          exact ⟨⟨ho, hs'⟩, fun h => hn h.2⟩
  | [], _ :: _, _, len => by simp at len
  | _ :: _, [], _, len => by simp at len

theorem skips_length : ∀ (us : List (V → Prop)) (args : List (Bool × (V → Prop))), ∀ a ∈ Skips us args,
    a.length = args.length
  | u :: us, (b, a) :: as, a', ma => by
    simp only [Skips, List.mem_cons, List.mem_map] at ma
    rcases ma with rfl | ⟨a'', ma, rfl⟩
    · rfl
    · simp [skips_length us as a'' ma]
  | [], _, _, ma => by simp [Skips] at ma
  | _ :: _, [], _, ma => by simp [Skips] at ma

/-- `phi` holds exactly when no row with its arguments and result is allowed by all the arrows. -/
theorem phiS_iff (args : List (Bool × (V → Prop))) (ret : Bool × (V → Prop)) (P : List (Arrow V))
    (len : ∀ p ∈ P, p.1.length = args.length) : phiS args ret P ↔ NoRow args ret P := by
  induction P generalizing args ret with
  | nil =>
    simp only [phiS, NoRow, List.not_mem_nil, false_implies, implies_true, not_true_eq_false, imp_false]
    constructor
    · rintro (⟨p, mp, hb, he⟩ | ⟨hb, he⟩) x y hx hy
      · obtain ⟨v, hv⟩ := (args_exists args).mp ⟨x, hx⟩ p mp hb
        exact he v hv
      · obtain ⟨v, hv⟩ := (opt_exists ret.1 ret.2).mp ⟨y, hy⟩ hb
        exact he v hv
    · intro h
      apply Classical.byContradiction
      intro hn
      simp only [not_or, not_exists, not_and, Classical.not_forall, Classical.not_not] at hn
      obtain ⟨x, hx⟩ := (args_exists args).mpr fun p mp hb => by
        obtain ⟨v, hv⟩ := hn.1 p mp hb; exact ⟨v, hv⟩
      obtain ⟨y, hy⟩ := (opt_exists ret.1 ret.2).mpr fun hb => by
        obtain ⟨v, hv⟩ := hn.2 hb; exact ⟨v, hv⟩
      exact h x y hx hy
  | cons p P ih =>
    obtain ⟨us, s⟩ := p
    have lu : us.length = args.length := len (us, s) (by simp)
    have lP : ∀ p ∈ P, p.1.length = args.length := fun p mp => len p (by simp [mp])
    simp only [phiS]
    rw [ih args _ lP]
    have skips : (∀ a ∈ Skips us args, phiS a ret P) ↔ ∀ a ∈ Skips us args, NoRow a ret P := by
      refine forall₂_congr fun a ma => ih a ret fun p mp => ?_
      rw [skips_length us args a ma]; exact lP p mp
    rw [skips]
    constructor
    · rintro ⟨hu, hs⟩ x y hx hy hall
      by_cases hd : InDom us x
      · obtain ⟨v, rfl, hv⟩ := hall (us, s) (by simp) hd
        exact hu x (some v) hx ⟨hy, hv⟩ fun p mp => hall p (by simp [mp])
      · obtain ⟨a, ma, ha⟩ := (args_skips us args x lu).mp ⟨hx, hd⟩
        exact hs a ma x y ha hy fun p mp => hall p (by simp [mp])
    · intro h
      refine ⟨fun x y hx hy hall => ?_, fun a ma x y ha hy hall => ?_⟩
      · cases y with
        | none => cases hy
        | some v =>
          refine h x (some v) hx hy.1 fun p mp => ?_
          rcases List.mem_cons.mp mp with rfl | mp
          · exact fun _ => ⟨v, rfl, hy.2⟩
          · exact hall p mp
      · have hx := (args_skips us args x lu).mpr ⟨a, ma, ha⟩
        refine h x y hx.1 hy fun p mp => ?_
        rcases List.mem_cons.mp mp with rfl | mp
        · exact fun hd => absurd hd hx.2
        · exact hall p mp

/-! Functions and lines of arrows. -/

/-- Rows of a function of arity n: n arguments, and never the probe input with the error. -/
def ValidRow (n : Nat) (r : Row V) : Prop :=
  r.1.length = n ∧ ¬(r.1 = List.replicate n none ∧ r.2 = none)

/-- A line of arrows is empty when every function of arity n in its positive arrows is in one of its negative ones. -/
def LineEmpty (n : Nat) (P N : List (Arrow V)) : Prop :=
  ∀ g : List (Row V), (∀ r ∈ g, ValidRow n r) → (∀ p ∈ P, ∀ r ∈ g, Allows p r) → ∃ q ∈ N, ∀ r ∈ g, Allows q r

/-- The rows the positive arrows allow, one per negative arrow, that this negative arrow does not allow. -/
theorem witness_rows (n : Nat) (P : List (Arrow V)) : ∀ N : List (Arrow V),
    (∀ q ∈ N, ∃ r, ValidRow n r ∧ (∀ p ∈ P, Allows p r) ∧ ¬Allows q r) →
    ∃ g : List (Row V), (∀ r ∈ g, ValidRow n r ∧ ∀ p ∈ P, Allows p r) ∧ ∀ q ∈ N, ∃ r ∈ g, ¬Allows q r
  | [], _ => ⟨[], by simp, by simp⟩
  | q :: N, h => by
    obtain ⟨r, vr, ar, nr⟩ := h q (by simp)
    obtain ⟨g, hg, ng⟩ := witness_rows n P N fun q' mq => h q' (by simp [mq])
    refine ⟨r :: g, fun r' mr => ?_, fun q' mq => ?_⟩
    · rcases List.mem_cons.mp mr with rfl | mr
      · exact ⟨vr, ar⟩
      · exact hg r' mr
    · rcases List.mem_cons.mp mq with rfl | mq
      · exact ⟨r, by simp, nr⟩
      · obtain ⟨r', mr, nr'⟩ := ng q' mq; exact ⟨r', by simp [mr], nr'⟩

/-- A line is empty exactly when one negative arrow contains the positive arrows on every row. -/
theorem lineEmpty_iff (n : Nat) (P N : List (Arrow V)) :
    LineEmpty n P N ↔ ∃ q ∈ N, ∀ r, ValidRow n r → (∀ p ∈ P, Allows p r) → Allows q r := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    simp only [not_exists, not_and, Classical.not_forall] at hn
    obtain ⟨g, hg, ng⟩ := witness_rows n P N fun q mq => by
      obtain ⟨r, hr⟩ := hn q mq
      exact ⟨r, hr.1, hr.2.1, hr.2.2⟩
    obtain ⟨q, mq, hq⟩ := h g (fun r mr => (hg r mr).1) (fun p mp r mr => (hg r mr).2 p mp)
    obtain ⟨r, mr, nr⟩ := ng q mq
    exact nr (hq r mr)
  · rintro ⟨q, mq, hq⟩ g vg pg
    exact ⟨q, mq, fun r mr => hq r (vg r mr) fun p mp => pg p mp r mr⟩

theorem inDom_args : ∀ (ts : List (V → Prop)) (x : List (Option V)), InDom ts x ↔ Args (ts.map (false, ·)) x
  | [], [] => Iff.rfl
  | t :: ts, o :: os => by simp only [InDom, List.map, Args, inDom_args ts os]
  | [], _ :: _ => Iff.rfl
  | _ :: _, [] => Iff.rfl

theorem inDom_probe : ∀ (ts : List (V → Prop)), InDom ts (List.replicate ts.length none)
  | [] => trivial
  | _ :: ts => ⟨rfl, inDom_probe ts⟩

theorem inDom_length : ∀ {ts : List (V → Prop)} {x : List (Option V)}, InDom ts x → x.length = ts.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [inDom_length h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- With some positive arrow of arity n, a negative arrow contains them on every row exactly when `phi` holds,
starting from its arguments and the complement of its return. -/
theorem neg_iff_phi (n : Nat) (P : List (Arrow V)) (ne : P ≠ []) (lP : ∀ p ∈ P, p.1.length = n)
    (t : List (V → Prop)) (s : V → Prop) (lt : t.length = n) :
    (∀ r, ValidRow n r → (∀ p ∈ P, Allows p r) → Allows (t, s) r) ↔
      phiS (t.map (false, ·)) (false, fun v => ¬s v) P := by
  rw [phiS_iff _ _ _ (fun p mp => by rw [lP p mp]; simp [lt])]
  constructor
  · intro h x y hx hy hall
    have hd : InDom t x := (inDom_args t x).mpr hx
    have lx : x.length = n := by rw [inDom_length hd, lt]
    have valid : ValidRow n (x, y) := by
      refine ⟨lx, fun ⟨ex, ey⟩ => ?_⟩
      dsimp only at ex ey
      obtain ⟨p, mp⟩ := List.exists_mem_of_ne_nil P ne
      have : InDom p.1 x := by rw [ex, ← lP p mp]; exact inDom_probe p.1
      obtain ⟨v, hv, -⟩ := hall p mp this
      rw [ey] at hv; cases hv
    obtain ⟨v, rfl, hv⟩ := h (x, y) valid hall hd
    exact hy hv
  · intro h r vr hall hd
    apply Classical.byContradiction
    intro hn
    refine h r.1 r.2 ((inDom_args t r.1).mp hd) ?_ hall
    cases hr : r.2 with
    | none => rfl
    | some v => exact fun hv => hn ⟨v, hr, hv⟩

/-- The top arrow of arity n allows every row of a function of arity n. -/
def top (n : Nat) : Arrow V := (List.replicate n (fun _ => False), fun _ => True)

theorem inDom_none : ∀ (n : Nat) (x : List (Option V)), InDom (List.replicate n (fun _ : V => False)) x →
    x = List.replicate n none
  | 0, [], _ => rfl
  | n + 1, o :: os, h => by
    obtain ⟨ho, hs⟩ := h
    cases o with
    | none => simp [inDom_none n os hs, List.replicate_succ]
    | some v => exact ho.elim
  | 0, _ :: _, h => by cases h
  | _ + 1, [], h => by cases h

theorem allows_top {n : Nat} {r : Row V} (vr : ValidRow n r) : Allows (top n) r := by
  intro hd
  have ex := inDom_none n r.1 hd
  cases hr : r.2 with
  | none => exact absurd ⟨ex, hr⟩ vr.2
  | some v => exact ⟨v, rfl, trivial⟩

/-- Lines without positive arrows are the lines with the top arrow as their only positive one. -/
theorem lineEmpty_top (n : Nat) (N : List (Arrow V)) : LineEmpty n [] N ↔ LineEmpty n [top n] N := by
  rw [lineEmpty_iff, lineEmpty_iff]
  refine exists_congr fun q => and_congr_right fun _ => forall_congr' fun r => ?_
  constructor
  · intro h vr _; exact h vr (by simp)
  · intro h vr _; exact h vr fun p mp => by simp at mp; subst mp; exact allows_top vr

theorem lineEmpty_nil (n : Nat) : ¬LineEmpty n ([] : List (Arrow V)) [] := by
  intro h
  obtain ⟨q, mq, -⟩ := h [] (by simp) (by simp)
  cases mq

end Elixir.STTDescrProofsTest.FunSem

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Lists of terms: positions and replacements. -/

theorem nth1_cons {k : Int} (hk : k ≠ 1) (h t : Term) :
    Erlang.lists.«nth_1/2» (.integer k) (.cons h t) = Erlang.lists.«nth_1/2» (.integer (k - 1)) t := by
  conv => lhs; rw [Erlang.lists.«nth_1/2».eq_def]
  split
  · rename_i h₁ _; simp only [Term.integer.injEq] at h₁; omega
  · rename_i h₁ _; simp only [Term.cons.injEq] at h₁; obtain ⟨rfl, rfl⟩ := h₁; simp
  · exfalso; simp_all

theorem nth1_list : ∀ (xs : List Term) (j : Nat) (h : j < xs.length),
    Erlang.lists.«nth_1/2» (.integer ((j : Int) + 1)) (Term.list xs) = .ok xs[j]
  | x :: xs, 0, _ => by
    rw [Erlang.lists.«nth_1/2».eq_def]; rfl
  | x :: xs, j + 1, h => by
    have ih := nth1_list xs j (by simp at h; omega)
    rw [show Term.list (x :: xs) = .cons x (Term.list xs) from rfl, nth1_cons (by omega)]
    rw [show ((j + 1 : Nat) : Int) + 1 - 1 = (j : Int) + 1 by omega]
    exact ih

theorem nth_list (xs : List Term) (j : Nat) (h : j < xs.length) :
    Erlang.lists.«nth/2» (.integer ((j : Int) + 1)) (Term.list xs) = .ok xs[j] := by
  match xs, j, h with
  | x :: xs, 0, _ => rfl
  | x :: xs, j + 1, h =>
    have := nth1_list (x :: xs) (j + 1) h
    unfold Erlang.lists.«nth/2»
    split
    · rename_i h₁ _; simp only [Term.integer.injEq] at h₁; omega
    · have gt : ((j + 1 : Nat) : Int) + 1 > 1 := by omega
      have c : Ord.compare ((j : Int) + 1 + 1) 1 = Ordering.gt := by
        first
          | exact Int.compare_eq_gt.mpr (by omega)
          | (simp only [compare, compareOfLessAndEq]; split <;> first | omega | (split <;> first | rfl | omega))
      simp [Term.list, Erlang.erlang.«>/2», Erlang.erlang.«and/2», c] at this ⊢
      exact this

theorem replace_cons {k : Int} (hk : k ≠ 0) (h t v : Term) :
    Elixir.List.«do_replace_at/3» (.cons h t) (.integer k) v = (do
      let r ← Elixir.List.«do_replace_at/3» t (.integer (k - 1)) v
      pure (.cons h r)) := by
  conv => lhs; rw [Elixir.List.«do_replace_at/3».eq_def]
  split
  · rename_i h₁; simp at h₁
  · rename_i h₁; simp only [Term.integer.injEq] at h₁; omega
  · rename_i heq _; simp only [Term.cons.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    rw [Erlang.erlang.«-/2_integers», Lynx.Except.ok_bind]
  · exfalso; simp_all

theorem do_replace_list : ∀ (xs : List Term) (j : Nat) (v : Term), j < xs.length →
    Elixir.List.«do_replace_at/3» (Term.list xs) (.integer j) v = .ok (Term.list (xs.set j v))
  | x :: xs, 0, v, _ => by rw [Elixir.List.«do_replace_at/3».eq_def]; rfl
  | x :: xs, j + 1, v, h => by
    have ih := do_replace_list xs j v (by simp at h; omega)
    rw [show Term.list (x :: xs) = .cons x (Term.list xs) from rfl, replace_cons (by omega)]
    rw [show ((j + 1 : Nat) : Int) - 1 = (j : Int) by omega, ih]
    rfl

theorem replace_list (xs : List Term) (j : Nat) (v : Term) (h : j < xs.length) :
    Elixir.List.«replace_at/3» (Term.list xs) (.integer j) v = .ok (Term.list (xs.set j v)) := by
  have c : Ord.compare (j : Int) 0 ≠ Ordering.lt := by
    first
      | exact fun e => absurd (Int.compare_eq_lt.mp e) (by omega)
      | (simp only [compare, compareOfLessAndEq]; split <;> first | omega | (split <;> simp))
  have run := do_replace_list xs j v h
  unfold Elixir.List.«replace_at/3»
  cases xs with
  | nil => simp at h
  | cons x xs =>
    simp [Erlang.erlang.«is_list/1», Erlang.erlang.«is_integer/1», Erlang.erlang.«</2», c,
      Term.list, Lynx.Except.andAlso] at run ⊢
    exact run

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The terms `phi/5` works on, and the sets they stand for. -/

section
variable {V : Type} (den : Term → V → Prop)

/-- Flagged arguments, as `phi/5` keeps them: a list of `{flag, type}`. -/
def encA (args : List (Bool × Term)) : Term := Term.list (args.map fun p => .tuple #[boolAtom p.1, p.2])

/-- The flagged return, `{flag, type}`. -/
def encR (r : Bool × Term) : Term := .tuple #[boolAtom r.1, r.2]

/-- Positive arrows, as BDD leaves `{key, arguments, return}`. -/
def encP (P : List (Term × List Term × Term)) : Term :=
  Term.list (P.map fun p => .tuple #[p.1, Term.list p.2.1, p.2.2])

def semA (args : List (Bool × Term)) : List (Bool × (V → Prop)) := args.map fun p => (p.1, den p.2)
def semR (r : Bool × Term) : Bool × (V → Prop) := (r.1, den r.2)
def semP (P : List (Term × List Term × Term)) : List (FunSem.Arrow V) := P.map fun p => (p.2.1.map den, den p.2.2)

end

/-- Lists whose elements are equal by comparison, pairwise. -/
inductive CmpEq : List Term → List Term → Prop
  | nil : CmpEq [] []
  | cons {a b : Term} {as bs : List Term} : Term.compare (Term.fuel a b) a b = .eq → CmpEq as bs → CmpEq (a :: as) (b :: bs)

theorem list_cmp : ∀ (xs ys : List Term), Term.compare (Term.fuel (Term.list xs) (Term.list ys)) (Term.list xs) (Term.list ys) = .eq → CmpEq xs ys
  | [], [], _ => .nil
  | x :: xs, ys, e => by
    obtain ⟨y, ys', h, ex, es⟩ := cons_cmp e
    cases ys with
    | nil => simp [Term.list] at h
    | cons y' ys =>
      simp only [Term.list, Term.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .cons ex (list_cmp xs ys es)
  | [], y :: ys, e => by
    have := (nil_compare_eq (Term.list (y :: ys))).mp e
    simp [Term.list] at this

theorem boolAtom_cmp {b b' : Bool} (e : Term.compare (Term.fuel (boolAtom b) (boolAtom b')) (boolAtom b) (boolAtom b') = .eq) : b = b' := by
  have := atom_cmp e
  cases b <;> cases b' <;> simp_all [boolAtom]

section
variable {V : Type} {E : Term → Prop} {den : Term → V → Prop}

/-- Element types equal by comparison stand for the same set. -/
def DenCongr (E : Term → Prop) (den : Term → V → Prop) : Prop :=
  ∀ {a a'}, E a → E a' → Term.compare (Term.fuel a a') a a' = .eq → den a = den a'

theorem semA_f2 (cg : DenCongr E den) : ∀ {args args' : List (Bool × Term)}, (∀ p ∈ args, E p.2) →
    (∀ p ∈ args', E p.2) →
    CmpEq (args.map fun p => .tuple #[boolAtom p.1, p.2]) (args'.map fun p => .tuple #[boolAtom p.1, p.2]) →
      semA den args = semA den args'
  | [], [], _, _, _ => rfl
  | p :: args, p' :: args', h, h', f => by
    simp only [List.map] at f
    obtain _ | ⟨e₀, f⟩ := f
    obtain ⟨eb, ea⟩ := tuple2_cmp e₀
    have tail := semA_f2 cg (fun q mq => h q (by simp [mq])) (fun q mq => h' q (by simp [mq])) f
    simp only [semA, List.map_cons] at tail ⊢
    rw [boolAtom_cmp eb, cg (h p (by simp)) (h' p' (by simp)) ea, tail]
  | [], _ :: _, _, _, f => by simp only [List.map] at f; cases f
  | _ :: _, [], _, _, f => by simp only [List.map] at f; cases f

theorem semA_cmp (cg : DenCongr E den) {args args' : List (Bool × Term)} (h : ∀ p ∈ args, E p.2)
    (h' : ∀ p ∈ args', E p.2) (e : Term.compare (Term.fuel (encA args) (encA args')) (encA args) (encA args') = .eq) : semA den args = semA den args' :=
  semA_f2 cg h h' (list_cmp _ _ e)

theorem map_den_f2 (cg : DenCongr E den) : ∀ {us us' : List Term}, (∀ u ∈ us, E u) → (∀ u ∈ us', E u) →
    CmpEq us us' → us.map den = us'.map den
  | [], [], _, _, _ => rfl
  | u :: us, u' :: us', h, h', .cons e f => by
    simp only [List.map_cons]
    rw [cg (h u (by simp)) (h' u' (by simp)) e,
      map_den_f2 cg (fun q mq => h q (by simp [mq])) (fun q mq => h' q (by simp [mq])) f]

theorem semP_f2 (cg : DenCongr E den) : ∀ {P P' : List (Term × List Term × Term)},
    (∀ p ∈ P, (∀ u ∈ p.2.1, E u) ∧ E p.2.2) → (∀ p ∈ P', (∀ u ∈ p.2.1, E u) ∧ E p.2.2) →
    CmpEq (P.map fun p => .tuple #[p.1, Term.list p.2.1, p.2.2]) (P'.map fun p => .tuple #[p.1, Term.list p.2.1, p.2.2]) →
      semP den P = semP den P'
  | [], [], _, _, _ => rfl
  | p :: P, p' :: P', h, h', f => by
    simp only [List.map] at f
    obtain _ | ⟨e₀, f⟩ := f
    obtain ⟨b₀, b₁, b₂, eq, -, e₁, e₂⟩ := tuple3_cmp e₀
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at eq
    obtain ⟨-, rfl, rfl, -⟩ := eq
    have tail := semP_f2 cg (fun q mq => h q (by simp [mq])) (fun q mq => h' q (by simp [mq])) f
    simp only [semP, List.map_cons] at tail ⊢
    rw [map_den_f2 cg (h p (by simp)).1 (h' p' (by simp)).1 (list_cmp _ _ e₁),
      cg (h p (by simp)).2 (h' p' (by simp)).2 e₂, tail]
  | [], _ :: _, _, _, f => by simp only [List.map] at f; cases f
  | _ :: _, [], _, _, f => by simp only [List.map] at f; cases f

theorem semP_cmp (cg : DenCongr E den) {P P' : List (Term × List Term × Term)}
    (h : ∀ p ∈ P, (∀ u ∈ p.2.1, E u) ∧ E p.2.2) (h' : ∀ p ∈ P', (∀ u ∈ p.2.1, E u) ∧ E p.2.2)
    (e : Term.compare (Term.fuel (encP P) (encP P')) (encP P) (encP P') = .eq) : semP den P = semP den P' :=
  semP_f2 cg h h' (list_cmp _ _ e)

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The cache of `phi/5` and the context it runs in. -/

section
variable {V : Type} (E : Term → Prop) (den : Term → V → Prop)

/-- Whether a set is empty, as a Boolean. -/
noncomputable def isEmpty (a : Term) : Bool := @decide (∀ v, ¬den a v) (Classical.propDecidable _)

theorem isEmpty_iff (a : Term) : isEmpty den a = Bool.true ↔ ∀ v, ¬den a v := by
  simp [isEmpty]

/-- Element types, closed under the operations `phi/5` performs, whose emptiness is decided under `seen`,
from call depth `K`. -/
structure PhiCtx (K : Nat) (seen : Term) : Prop where
  inter : ∀ {a b}, E a → E b → ∃ c, E c ∧ (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) ∧
    ∀ v, den c v ↔ den a v ∧ den b v
  diff : ∀ {a b}, E a → E b → ∃ c, E c ∧ (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c) ∧
    ∀ v, den c v ↔ den a v ∧ ¬den b v
  empty : ∀ {a}, E a → ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a seen = .ok (boolAtom (isEmpty den a))
  congr : DenCongr E den

/-- Arguments, return, and positive arrows of arity `n`, of element types. -/
def PhiOk (n : Nat) (args : List (Bool × Term)) (ret : Bool × Term) (P : List (Term × List Term × Term)) : Prop :=
  (∀ p ∈ args, E p.2) ∧ args.length = n ∧ E ret.2 ∧ ∀ p ∈ P, (∀ u ∈ p.2.1, E u) ∧ E p.2.2 ∧ p.2.1.length = n

/-- Cached answers of `phi/5` are its answers. -/
def CacheOk (n : Nat) (cache : Term) : Prop :=
  ∃ M, cache = .map M ∧ ∀ e ∈ M, ∃ args ret P b, PhiOk E n args ret P ∧
    e.1 = .tuple #[encA args, encR ret, encP P] ∧ e.2 = boolAtom b ∧
    (b = Bool.true ↔ FunSem.phiS (semA den args) (semR den ret) (semP den P))

theorem cacheOk_nil (n : Nat) : CacheOk E den n (.map []) := ⟨[], rfl, by simp⟩

end

section
variable {V : Type} {E : Term → Prop} {den : Term → V → Prop} {n : Nat}

theorem semR_cmp (cg : DenCongr E den) {r r' : Bool × Term} (h : E r.2) (h' : E r'.2)
    (e : Term.compare (Term.fuel (encR r) (encR r')) (encR r) (encR r') = .eq) : semR den r = semR den r' := by
  obtain ⟨eb, ea⟩ := tuple2_cmp e
  simp only [semR, boolAtom_cmp eb, cg h h' ea]

/-- Storing an answer keeps the cache correct. -/
theorem cache_put (cg : DenCongr E den) {cache : Term} (ok : CacheOk E den n cache) {args : List (Bool × Term)}
    {ret : Bool × Term} {P : List (Term × List Term × Term)} (v : PhiOk E n args ret P) {b : Bool}
    (sem : b = Bool.true ↔ FunSem.phiS (semA den args) (semR den ret) (semP den P)) :
    ∃ c, Erlang.maps.«put/3» (.tuple #[encA args, encR ret, encP P]) (boolAtom b) cache = .ok c ∧ CacheOk E den n c := by
  obtain ⟨M, rfl, hM⟩ := ok
  refine ⟨_, rfl, _, rfl, fun e me => ?_⟩
  rcases mem_mapPut_cases me with rfl | me | ⟨⟨w, mw⟩, qe, e2⟩
  · exact ⟨args, ret, P, b, v, rfl, rfl, sem⟩
  · exact hM e me
  · obtain ⟨args', ret', P', b', v', e1, -, -⟩ := hM _ mw
    simp only at e1
    rw [e1] at qe
    have ce := compare_eq_of_compareExact_eq _ _ qe
    obtain ⟨b₀, b₁, b₂, eq, c₀, c₁, c₂⟩ := tuple3_cmp ce
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at eq
    obtain ⟨rfl, rfl, rfl, -⟩ := eq
    refine ⟨args', ret', P', b, v', e1, e2, ?_⟩
    rw [← semA_cmp cg v.1 v'.1 c₀, ← semR_cmp cg v.2.2.1 v'.2.2.1 c₁,
      ← semP_cmp cg (fun p mp => ⟨(v.2.2.2 p mp).1, (v.2.2.2 p mp).2.1⟩)
        (fun p mp => ⟨(v'.2.2.2 p mp).1, (v'.2.2.2 p mp).2.1⟩) c₂]
    exact sem

/-- A cached answer is the answer. -/
theorem cache_get (cg : DenCongr E den) {cache : Term} (ok : CacheOk E den n cache) {args : List (Bool × Term)}
    {ret : Bool × Term} {P : List (Term × List Term × Term)} (v : PhiOk E n args ret P) {w : Term}
    (h : getMapKeys [.tuple #[encA args, encR ret, encP P]] cache = [w]) :
    ∃ b, w = boolAtom b ∧ (b = Bool.true ↔ FunSem.phiS (semA den args) (semR den ret) (semP den P)) := by
  obtain ⟨M, rfl, hM⟩ := ok
  rw [getMapKeys_single] at h
  cases hl : mapLookup M (.tuple #[encA args, encR ret, encP P]) with
  | none => rw [hl] at h; cases h
  | some w' =>
    rw [hl] at h; simp at h; subst h
    simp only [mapLookup, Option.map_eq_some_iff, equalExact_eq_decide] at hl
    obtain ⟨e, he, rfl⟩ := hl
    have me := List.mem_of_find?_eq_some he
    have qe : compareExact (fuel (.tuple #[encA args, encR ret, encP P]) e.1) (.tuple #[encA args, encR ret, encP P]) e.1 = .eq := by simpa using List.find?_some he
    obtain ⟨args', ret', P', b, v', e1, e2, sem⟩ := hM e me
    rw [e1] at qe
    have ce := compare_eq_of_compareExact_eq _ _ qe
    obtain ⟨b₀, b₁, b₂, eq, c₀, c₁, c₂⟩ := tuple3_cmp ce
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at eq
    obtain ⟨rfl, rfl, rfl, -⟩ := eq
    refine ⟨b, e2, ?_⟩
    rw [semA_cmp cg v.1 v'.1 c₀, semR_cmp cg v.2.2.1 v'.2.2.1 c₁,
      semP_cmp cg (fun p mp => ⟨(v.2.2.2 p mp).1, (v.2.2.2 p mp).2.1⟩)
        (fun p mp => ⟨(v'.2.2.2 p mp).1, (v'.2.2.2 p mp).2.1⟩) c₂]
    exact sem

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.FunSem
variable {V : Type}

/-- Skipping an arrow through argument `i`. -/
def skipAt (args : List (Bool × (V → Prop))) (i : Nat) (u : V → Prop) : List (Bool × (V → Prop)) :=
  args.set i (true, fun v => ((args[i]?.map Prod.snd).getD fun _ => False) v ∧ ¬u v)

theorem mem_skips : ∀ (us : List (V → Prop)) (args : List (Bool × (V → Prop))), us.length = args.length →
    ∀ a, a ∈ Skips us args ↔ ∃ i, ∃ h : i < us.length, a = skipAt args i us[i]
  | [], [], _, a => by simp [Skips]
  | u :: us, (b, x) :: as, len, a => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at len
    simp only [Skips, List.mem_cons, List.mem_map, mem_skips us as len]
    constructor
    · rintro (rfl | ⟨a', ⟨i, hi, rfl⟩, rfl⟩)
      · exact ⟨0, by simp, by simp [skipAt]⟩
      · exact ⟨i + 1, by simp; omega, by simp [skipAt]⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => left; simp [skipAt]
      | succ i =>
        have hi' : i < us.length := by simp at hi; omega
        right; exact ⟨skipAt as i us[i], ⟨i, hi', rfl⟩, by simp [skipAt]⟩
  | [], _ :: _, len, _ => by simp at len
  | _ :: _, [], len, _ => by simp at len

end Elixir.STTDescrProofsTest.FunSem

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {V : Type} {E : Term → Prop} {den : Term → V → Prop} {n K : Nat} {seen : Term}

theorem any_congr_mem {α : Type} {f g : α → Bool} : ∀ (l : List α), (∀ p ∈ l, f p = g p) → l.any f = l.any g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.any_cons, h a (by simp), any_congr_mem l fun p mp => h p (by simp [mp])]

theorem semA_set (args : List (Bool × Term)) (i : Nat) (p : Bool × Term) :
    semA den (args.set i p) = (semA den args).set i (p.1, den p.2) := by
  simp [semA, List.map_set]

/-- The answer of `phi/5` when no positive arrow is left. -/
theorem phi_base (ctx : PhiCtx E den K seen) {args : List (Bool × Term)} {ret : Bool × Term}
    (v : PhiOk E n args ret []) {cache : Term} (ok : CacheOk E den n cache) {m : Nat} (hm : K + 1 ≤ m) :
    ∃ b c, Elixir.Module.Types.Descr.«phi/5» (D m) (encA args) (encR ret) (encP []) cache seen =
        .ok (.tuple #[boolAtom b, c]) ∧
      (b = Bool.true ↔ FunSem.phiS (semA den args) (semR den ret) (semP den [])) ∧ CacheOk E den n c := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨vA, vL, vR, -⟩ := v
  let res : Term → Bool := fun x => match x with
    | .tuple ⟨[.atom "true", a]⟩ => isEmpty den a
    | _ => Bool.false
  have hres : ∀ p ∈ args, res (.tuple #[boolAtom p.1, p.2]) = (p.1 && isEmpty den p.2) := by
    intro p _; cases p.1 <;> rfl
  have any := any_list (D (k + 1)) "Elixir.Module.Types.Descr" "-phi/5-fun-0-" #[seen] res
    (args.map fun p => .tuple #[boolAtom p.1, p.2]) (by
      intro x mx
      obtain ⟨p, mp, rfl⟩ := List.mem_map.mp mx
      rw [Erlang.program.«Elixir.Module.Types.Descr:-phi/5-fun-0-/1».pure, hres p mp]
      have e := ctx.empty (vA p mp) k (by omega)
      cases hb : p.1 <;> simp [Elixir.Module.Types.Descr.«-phi/5-fun-0-/2», Lynx.Except.andAlso, boolAtom, e])
  have hany : (args.map fun p => Term.tuple #[boolAtom p.1, p.2]).any res =
      args.any (fun p => p.1 && isEmpty den p.2) := by
    rw [List.any_map]; exact any_congr_mem args fun p mp => hres p mp
  rw [hany] at any
  let r : Bool := args.any (fun p => p.1 && isEmpty den p.2) || (ret.1 && isEmpty den ret.2)
  have sem : r = Bool.true ↔ FunSem.phiS (semA den args) (semR den ret) (semP den []) := by
    simp only [r, semR, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, isEmpty_iff]
    constructor
    · rintro (⟨p, mp, hb, he⟩ | ⟨hb, he⟩)
      · exact Or.inl ⟨(p.1, den p.2), List.mem_map.mpr ⟨p, mp, rfl⟩, hb, he⟩
      · exact Or.inr ⟨hb, he⟩
    · rintro (⟨q, mq, hb, he⟩ | ⟨hb, he⟩)
      · obtain ⟨p, mp, rfl⟩ := List.mem_map.mp mq
        exact Or.inl ⟨p, mp, hb, he⟩
      · exact Or.inr ⟨hb, he⟩
  obtain ⟨c, put, okc⟩ := cache_put ctx.congr ok ⟨vA, vL, vR, by simp⟩ sem
  refine ⟨r, c, ?_, sem, okc⟩
  have er := ctx.empty vR (k + 1) (by omega)
  have v11 : Lynx.Except.orElse (Erlang.lists.«any/2» (D (k + 1))
      (.function false "Elixir.Module.Types.Descr" "-phi/5-fun-0-" 1 #[seen]) (encA args))
      (Lynx.Except.andAlso (pure (boolAtom ret.1)) (Elixir.Module.Types.Descr.«empty_seen?/2» (D (k + 1)) ret.2 seen)
        Bool.true) Bool.true = .ok (boolAtom r) := by
    simp only [encA]; rw [any, er]; simp only [r]
    cases h1 : ret.1 <;> cases h2 : args.any (fun p => p.1 && isEmpty den p.2) <;>
      cases h3 : isEmpty den ret.2 <;> simp [Lynx.Except.orElse, Lynx.Except.andAlso, boolAtom]
  rw [Elixir.Module.Types.Descr.«phi/5».eq_def]
  simp only [encR, encP, List.map_nil, Term.list]
  simp only [pure_bind, v11, Lynx.Except.ok_bind]
  rw [show Term.tuple ⟨[boolAtom ret.1, ret.2]⟩ = encR ret from rfl, show Term.nil = encP [] from rfl, put]
  rfl

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.FunSem
variable {V : Type}

theorem args_set_empty : ∀ (args : List (Bool × (V → Prop))) (j : Nat) (e : V → Prop) (x : List (Option V)),
    j < args.length → (∀ v, ¬e v) → ¬Args (args.set j (true, e)) x
  | (b, a) :: as, 0, e, o :: os, _, he, h => by
    obtain ⟨ho, -⟩ := h
    cases o with
    | none => cases ho
    | some v => exact he v ho
  | (b, a) :: as, j + 1, e, o :: os, hj, he, h =>
    args_set_empty as j e os (by simp at hj; omega) he h.2
  | (b, a) :: as, j, e, [], _, _, h => by
    cases j <;> simp [List.set, Args] at h
  | [], _, _, _, hj, _, _ => by simp at hj

/-- `phi` holds when the return set is flagged and empty. -/
theorem phiS_empty_ret (args : List (Bool × (V → Prop))) (r : V → Prop) (P : List (Arrow V))
    (len : ∀ p ∈ P, p.1.length = args.length) (he : ∀ v, ¬r v) : phiS args (true, r) P := by
  rw [phiS_iff _ _ _ len]
  intro x y _ hy _
  cases y with
  | none => cases hy
  | some v => exact he v hy

/-- `phi` holds when an argument is flagged and empty. -/
theorem phiS_empty_arg (args : List (Bool × (V → Prop))) (j : Nat) (hj : j < args.length) (e : V → Prop)
    (ret : Bool × (V → Prop)) (P : List (Arrow V)) (len : ∀ p ∈ P, p.1.length = args.length) (he : ∀ v, ¬e v) :
    phiS (args.set j (true, e)) ret P := by
  rw [phiS_iff _ _ _ (by simpa using len)]
  intro x y hx
  exact absurd hx (args_set_empty args j e x hj he)

end Elixir.STTDescrProofsTest.FunSem

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {V : Type} {E : Term → Prop} {den : Term → V → Prop} {n K : Nat} {seen : Term}

theorem encA_set (args : List (Bool × Term)) (j : Nat) (p : Bool × Term) :
    Term.list ((args.map fun p => Term.tuple #[boolAtom p.1, p.2]).set j (.tuple #[boolAtom p.1, p.2])) =
      encA (args.set j p) := by
  simp [encA, List.map_set]

theorem guard_member (b : Bool) {α : Type} (f g : Unit → Except Exception α) :
    Lynx.Except.guard (.ok ((boolAtom b).isMember [.atom "false", .atom "nil"])) f g = if b then g () else f () := by
  cases b <;> simp [boolAtom, Term.isMember]

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {V : Type} {E : Term → Prop} {den : Term → V → Prop} {n K : Nat} {seen : Term}

/-- Positive arrows of arity `n` with element types. -/
def PosOk (E : Term → Prop) (n : Nat) (P : List (Term × List Term × Term)) : Prop :=
  ∀ p ∈ P, (∀ u ∈ p.2.1, E u) ∧ E p.2.2 ∧ p.2.1.length = n

theorem semP_len {P : List (Term × List Term × Term)} (hP : PosOk E n P) {args : List (Bool × Term)}
    (len : args.length = n) : ∀ p ∈ semP den P, p.1.length = (semA den args).length := by
  intro p mp
  obtain ⟨q, mq, rfl⟩ := List.mem_map.mp mp
  simp [semA, (hP q mq).2.2, len]

theorem phiArgs_nil (d : Dispatcher) (j args ret P cache seen : Term) :
    Elixir.Module.Types.Descr.«phi_arguments/7» d .nil j args ret P cache seen = .ok (.tuple #[.atom "true", cache]) := by
  rw [Elixir.Module.Types.Descr.«phi_arguments/7».eq_def]; rfl

/-- `phi_arguments/7` checks the skips of an arrow through its remaining arguments, given that `phi/5` answers
for the remaining arrows. -/
theorem phiArgs_run (ctx : PhiCtx E den K seen) {m : Nat} (hm : K ≤ m) {args : List (Bool × Term)}
    (hA : ∀ p ∈ args, E p.2) (lA : args.length = n) {ret : Bool × Term} (hR : E ret.2)
    {P : List (Term × List Term × Term)} (hP : PosOk E n P)
    (ih : ∀ args' cache, (∀ p ∈ args', E p.2) → List.length args' = n → CacheOk E den n cache →
      ∃ b c, Elixir.Module.Types.Descr.«phi/5» (D m) (encA args') (encR ret) (encP P) cache seen =
          .ok (.tuple #[boolAtom b, c]) ∧
        (b = Bool.true ↔ FunSem.phiS (semA den args') (semR den ret) (semP den P)) ∧ CacheOk E den n c) :
    ∀ (suf : List Term) (j : Nat), j + suf.length = n → (∀ u ∈ suf, E u) → ∀ cache, CacheOk E den n cache →
      ∃ b c, Elixir.Module.Types.Descr.«phi_arguments/7» (D m) (Term.list suf) (.integer j) (encA args) (encR ret)
          (encP P) cache seen = .ok (.tuple #[boolAtom b, c]) ∧
        (b = Bool.true ↔ ∀ i (h : i < suf.length),
          FunSem.phiS (FunSem.skipAt (semA den args) (j + i) (den suf[i])) (semR den ret) (semP den P)) ∧
        CacheOk E den n c
  | [], j, _, _, cache, ok => ⟨Bool.true, cache, by simpa [Term.list, boolAtom] using phiArgs_nil _ _ _ _ _ cache seen,
      by simp, ok⟩
  | u :: suf, j, hj, hu, cache, ok => by
    have jn : j < args.length := by simp at hj; omega
    have hu₀ : E u := hu u (by simp)
    obtain ⟨c, hc, rc, sc⟩ := ctx.diff (hA _ (List.getElem_mem jn)) hu₀
    have ec := ctx.empty hc m hm
    -- The first skip.
    have first : ∃ b₁ c₁, (do
          let x ← Elixir.Module.Types.Descr.«empty_seen?/2» (D m) c seen
          Lynx.Except.guard (.ok (x.isMember [.atom "false", .atom "nil"]))
            (fun _ => do
              let a ← Elixir.List.«replace_at/3» (encA args) (.integer j) (.tuple #[.atom "true", c])
              Elixir.Module.Types.Descr.«phi/5» (D m) a (encR ret) (encP P) cache seen)
            fun _ => pure (.tuple #[.atom "true", cache])) = .ok (.tuple #[boolAtom b₁, c₁]) ∧
        (b₁ = Bool.true ↔ FunSem.phiS (FunSem.skipAt (semA den args) j (den u)) (semR den ret) (semP den P)) ∧
        CacheOk E den n c₁ := by
      have skip : FunSem.skipAt (semA den args) j (den u) = semA den (args.set j (Bool.true, c)) := by
        rw [semA_set]
        simp only [FunSem.skipAt]
        congr 2
        funext v
        simp only [semA, List.getElem?_map, jn, List.getElem?_eq_getElem, Option.map_some, Option.getD_some]
        exact propext (sc v).symm
      rw [ec]
      cases he : isEmpty den c
      · have rep := replace_list (args.map fun p => Term.tuple #[boolAtom p.1, p.2]) j (.tuple #[boolAtom Bool.true, c])
          (by simp [jn])
        replace rep : Elixir.List.«replace_at/3» (encA args) (.integer j) (.tuple #[boolAtom Bool.true, c]) =
            .ok (encA (args.set j (Bool.true, c))) := by
          rw [← encA_set]; exact rep
        obtain ⟨b₁, c₁, r₁, s₁, o₁⟩ := ih (args.set j (Bool.true, c)) cache
          (fun p mp => by
            rcases List.mem_or_eq_of_mem_set mp with mp | rfl
            · exact hA p mp
            · exact hc)
          (by simp [lA]) ok
        refine ⟨b₁, c₁, ?_, by rw [skip]; exact s₁, o₁⟩
        simp only [guard_member, Bool.false_eq_true, ite_false, Lynx.Except.ok_bind]
        rw [show Term.tuple #[.atom "true", c] = .tuple #[boolAtom Bool.true, c] from rfl, rep, Lynx.Except.ok_bind]
        exact r₁
      · refine ⟨Bool.true, cache, by simp [boolAtom], ?_, ok⟩
        simp only [true_iff]
        rw [skip, semA_set]
        exact FunSem.phiS_empty_arg _ j (by simp [semA, jn]) (den c) _ _ (semP_len hP lA) ((isEmpty_iff den c).mp he)
    obtain ⟨b₁, c₁, r₁, s₁, o₁⟩ := first
    obtain ⟨b₂, c₂, r₂, s₂, o₂⟩ := phiArgs_run ctx hm hA lA hR hP ih suf (j + 1) (by simp at hj; omega)
      (fun u' mu => hu u' (by simp [mu])) c₁ o₁
    have nth := nth_list (args.map fun p => Term.tuple #[boolAtom p.1, p.2]) j (by simp [jn])
    simp only [List.getElem_map] at nth
    refine ⟨b₁ && b₂, if b₁ then c₂ else c₁, ?_, ?_, ?_⟩
    · rw [Elixir.Module.Types.Descr.«phi_arguments/7».eq_def]
      simp only [Erlang.erlang.«+/2_integers»]
      simp only [encA] at nth r₁ r₂ ⊢
      rw [show ((j + 1 : Nat) : Int) = (j : Int) + 1 by omega] at r₂
      simp only [Lynx.Except.ok_bind]
      rw [nth]
      simp only [rc m hm, Lynx.Except.ok_bind]
      rw [r₁]
      cases b₁ <;> simp [r₂]
    · rw [Bool.and_eq_true, s₁, s₂]
      constructor
      · rintro ⟨h₀, hs⟩ i hi
        cases i with
        | zero => simpa using h₀
        | succ i =>
          have := hs i (by simp at hi; omega)
          rw [show j + 1 + i = j + (i + 1) by omega] at this
          simpa using this
      · intro h
        refine ⟨h 0 (by simp), fun i hi => ?_⟩
        have := h (i + 1) (by simp; omega)
        rw [show j + (i + 1) = j + 1 + i by omega] at this
        simpa using this
    · cases b₁ <;> simp [o₁, o₂]

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

section
variable {V : Type} {E : Term → Prop} {den : Term → V → Prop} {n K : Nat} {seen : Term}

/-- `phi/5` answers whether no row with its arguments and result is allowed by all its arrows. -/
theorem phi_run (ctx : PhiCtx E den K seen) {m : Nat} (hm : K + 1 ≤ m) :
    ∀ (P : List (Term × List Term × Term)), PosOk E n P → ∀ (args : List (Bool × Term)) (ret : Bool × Term) cache,
      (∀ p ∈ args, E p.2) → args.length = n → E ret.2 → CacheOk E den n cache →
      ∃ b c, Elixir.Module.Types.Descr.«phi/5» (D m) (encA args) (encR ret) (encP P) cache seen =
          .ok (.tuple #[boolAtom b, c]) ∧
        (b = Bool.true ↔ FunSem.phiS (semA den args) (semR den ret) (semP den P)) ∧ CacheOk E den n c
  | [], _, args, ret, cache, hA, lA, hR, ok => phi_base ctx ⟨hA, lA, hR, by simp⟩ ok hm
  | (key, us, s) :: P, hP, args, ret, cache, hA, lA, hR, ok => by
    have hP' : PosOk E n P := fun p mp => hP p (by simp [mp])
    obtain ⟨hU, hS, lU⟩ := hP (key, us, s) (by simp)
    have valid : PhiOk E n args ret ((key, us, s) :: P) := ⟨hA, lA, hR, hP⟩
    have ih := phi_run ctx hm P hP'
    have ok2 := ok
    obtain ⟨M, eM, hM⟩ := ok2
    subst eM
    -- What the arrow means.
    have unfoldS : FunSem.phiS (semA den args) (semR den ret) (semP den ((key, us, s) :: P)) ↔
        FunSem.phiS (semA den args) (Bool.true, fun v => den ret.2 v ∧ den s v) (semP den P) ∧
          ∀ i (h : i < us.length), FunSem.phiS (FunSem.skipAt (semA den args) (0 + i) (den us[i])) (semR den ret)
            (semP den P) := by
      simp only [semP, List.map_cons, FunSem.phiS, semR]
      refine and_congr_right fun _ => ?_
      rw [show (P.map fun p => (p.2.1.map den, den p.2.2)) = semP den P from rfl]
      constructor
      · intro h i hi
        exact h _ ((FunSem.mem_skips _ _ (by simp [semA, lU, lA]) _).mpr ⟨i, by simpa using hi, by simp⟩)
      · intro h a ma
        obtain ⟨i, hi, rfl⟩ := (FunSem.mem_skips _ _ (by simp [semA, lU, lA]) _).mp ma
        simpa using h i (by simpa using hi)
    have key_eq : Term.tuple #[encA args, encR ret, encP ((key, us, s) :: P)] =
        .tuple #[encA args, .tuple #[boolAtom ret.1, ret.2], .cons (.tuple #[key, Term.list us, s]) (encP P)] := rfl
    cases hl : mapLookup M (.tuple #[encA args, encR ret, encP ((key, us, s) :: P)]) with
    | some w =>
      obtain ⟨b, rfl, sem⟩ := cache_get ctx.congr ⟨M, rfl, hM⟩ valid (w := w) (by rw [getMapKeys_single, hl]; rfl)
      refine ⟨b, .map M, ?_, sem, ⟨M, rfl, hM⟩⟩
      rw [Elixir.Module.Types.Descr.«phi/5».eq_def]
      rw [key_eq] at hl
      simp only [encR, encP, List.map_cons, Term.list] at hl ⊢
      simp [getMapKeys_single, hl]
    | none =>
      obtain ⟨c, hc, rc, sc⟩ := ctx.inter hR hS
      have ec := ctx.empty hc m (by omega)
      have denc : den c = fun v => den ret.2 v ∧ den s v := funext fun v => propext (sc v)
      -- The arrow used: the return meets the arrow's return.
      have first : ∃ b₁ c₁, (do
            let x ← Elixir.Module.Types.Descr.«empty_seen?/2» (D m) c seen
            Lynx.Except.guard (.ok (x.isMember [.atom "false", .atom "nil"]))
              (fun _ => Elixir.Module.Types.Descr.«phi/5» (D m) (encA args) (.tuple #[.atom "true", c]) (encP P)
                (.map M) seen)
              fun _ => pure (.tuple #[.atom "true", .map M])) = .ok (.tuple #[boolAtom b₁, c₁]) ∧
          (b₁ = Bool.true ↔ FunSem.phiS (semA den args) (Bool.true, fun v => den ret.2 v ∧ den s v) (semP den P)) ∧
          CacheOk E den n c₁ := by
        rw [ec]
        cases he : isEmpty den c
        · obtain ⟨b₁, c₁, r₁, s₁, o₁⟩ := ih args (Bool.true, c) (.map M) hA lA hc ok
          refine ⟨b₁, c₁, ?_, ?_, o₁⟩
          · simp only [Lynx.Except.ok_bind, guard_member, Bool.false_eq_true, ite_false]; exact r₁
          · rw [s₁]; simp [semR, denc]
        · refine ⟨Bool.true, .map M, by simp [boolAtom], ?_, ok⟩
          simp only [true_iff]
          exact FunSem.phiS_empty_ret _ _ _ (semP_len hP' lA) fun v hv =>
            (isEmpty_iff den c).mp he v ((sc v).mpr hv)
      obtain ⟨b₁, c₁, r₁, s₁, o₁⟩ := first
      have miss : getMapKeys [.tuple #[encA args, encR ret, encP ((key, us, s) :: P)]] (.map M) = [] := by
        rw [getMapKeys_single, hl]; rfl
      rw [key_eq] at miss
      cases b₁
      · -- The arrow used is not covered: the answer is false.
        obtain ⟨c', put, o'⟩ := cache_put ctx.congr o₁ valid (b := Bool.false)
          (by simp only [Bool.false_eq_true, false_iff, unfoldS, not_and]; intro h; exact absurd h (by simpa using s₁))
        refine ⟨Bool.false, c', ?_, ?_, o'⟩
        · rw [Elixir.Module.Types.Descr.«phi/5».eq_def]
          rw [key_eq] at put
          simp only [encR, encP, List.map_cons, Term.list] at miss put ⊢
          simp only [pure_bind, miss]
          simp only [encP] at r₁
          rw [rc m (by omega), Lynx.Except.ok_bind, r₁, Lynx.Except.ok_bind]
          simp only [boolAtom_false]
          rw [show Term.atom "false" = boolAtom Bool.false from rfl, put]
          rfl
        · simp only [Bool.false_eq_true, false_iff, unfoldS, not_and]; intro h; exact absurd h (by simpa using s₁)
      · obtain ⟨b₂, c₂, r₂, s₂, o₂⟩ := phiArgs_run ctx (by omega) hA lA hR hP'
          (fun args' cache h l o => ih args' ret cache h l hR o) us 0 (by simp [lU]) hU c₁ o₁
        have sem : b₂ = Bool.true ↔ FunSem.phiS (semA den args) (semR den ret) (semP den ((key, us, s) :: P)) := by
          rw [unfoldS, s₂]; simp only [s₁.mp rfl, true_and]
        obtain ⟨c', put, o'⟩ := cache_put ctx.congr o₂ valid sem
        refine ⟨b₂, c', ?_, sem, o'⟩
        rw [Elixir.Module.Types.Descr.«phi/5».eq_def]
        rw [key_eq] at put
        simp only [encR, encP, List.map_cons, Term.list] at miss put ⊢
        simp only [pure_bind, miss]
        simp only [encP] at r₁ r₂
        rw [rc m (by omega), Lynx.Except.ok_bind, r₁, Lynx.Except.ok_bind]
        simp only [boolAtom_true]
        rw [show ((0 : Nat) : Int) = 0 from rfl] at r₂
        rw [show Term.tuple ⟨[boolAtom ret.1, ret.2]⟩ = encR ret from rfl, r₂, Lynx.Except.ok_bind]
        dsimp only
        rw [show encR ret = Term.tuple #[boolAtom ret.1, ret.2] from rfl, put]
        rfl

end

end Elixir.STTDescrProofsTest.Nest

/-! Application of an intersection of arrows to real argument tuples, and the fast paths of `phi_starter`. -/

namespace Elixir.STTDescrProofsTest.FunSem
variable {V : Type}

/-- Real arguments in an arrow's domain. -/
def InDomR : List (V → Prop) → List V → Prop
  | [], [] => True
  | t :: ts, v :: vs => t v ∧ InDomR ts vs
  | [], _ :: _ => False
  | _ :: _, [] => False

theorem inDom_real : ∀ (ts : List (V → Prop)) (x : List V), InDom ts (x.map some) ↔ InDomR ts x
  | [], [] => Iff.rfl
  | t :: ts, v :: vs => by simp only [List.map, InDom, InDomR, Opt, inDom_real ts vs]
  | [], _ :: _ => Iff.rfl
  | _ :: _, [] => Iff.rfl

/-- Probes replaced by real values. -/
def fill : List (Option V) → List V → List V
  | o :: os, w :: ws => o.getD w :: fill os ws
  | _, _ => []

theorem fill_args : ∀ (t : List (V → Prop)) (x : List (Option V)) (w : List V), InDomR t w →
    Args (t.map (false, ·)) x → InDomR t (fill x w)
  | [], [], [], _, _ => trivial
  | t :: ts, o :: os, w :: ws, ⟨hw, hws⟩, ⟨ho, hos⟩ => by
    refine ⟨?_, fill_args ts os ws hws hos⟩
    cases o with
    | none => exact hw
    | some v => exact ho
  | [], _ :: _, _, _, h => h.elim
  | _ :: _, [], _, _, h => h.elim
  | [], [], _ :: _, h, _ => h.elim
  | _ :: _, _ :: _, [], h, _ => h.elim

/-- Filling probes keeps a row in every domain it was in only through its real values: domains that contain the
filled row contain the row with probes. -/
theorem inDom_fill : ∀ (us : List (V → Prop)) (x : List (Option V)) (w : List V), x.length = w.length →
    InDom us ((fill x w).map some) → InDom us x
  | [], [], [], _, _ => trivial
  | u :: us, o :: os, w :: ws, len, ⟨ho, hos⟩ => by
    refine ⟨?_, inDom_fill us os ws (by simpa using len) hos⟩
    cases o with
    | none => rfl
    | some v => exact ho
  | [], _ :: _, _ :: _, _, h => by simp [fill, InDom] at h
  | _ :: _, [], _, _, h => by simp [fill, InDom] at h
  | _ :: _, _ :: _, [], len, _ => by simp at len
  | [], [], _ :: _, len, _ => by simp at len
  | [], _ :: _, [], len, _ => by simp at len

theorem inDomR_length : ∀ {t : List (V → Prop)} {x : List V}, InDomR t x → x.length = t.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [inDomR_length h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- When every argument has a value, rows with probes can be filled with real arguments: no row exists exactly when
no real row exists. -/
theorem noRow_real (P : List (Arrow V)) (t : List (V → Prop)) (s : V → Prop) (w : List V) (hw : InDomR t w) :
    NoRow (t.map (false, ·)) (false, fun v => ¬s v) P ↔
      ∀ x, InDomR t x → ∀ y, (∀ p ∈ P, Allows p (x.map some, y)) → ∃ v, y = some v ∧ s v := by
  constructor
  · intro h x hx y hall
    apply Classical.byContradiction
    intro hn
    refine h (x.map some) y ((inDom_args t _).mp ((inDom_real t x).mpr hx)) ?_ hall
    cases y with
    | none => rfl
    | some v => exact fun hv => hn ⟨v, rfl, hv⟩
  · intro h x y hx hy hall
    have lx : x.length = w.length := by
      rw [inDom_length ((inDom_args t x).mpr hx), inDomR_length hw]
    have hf := fill_args t x w hw hx
    obtain ⟨v, rfl, hv⟩ := h (fill x w) hf y fun p mp hd => hall p mp (inDom_fill p.1 x w lx hd)
    exact hy hv

/-- The results of applying arrows to arguments in `I`, refined by `r`, as `aux_apply/4` builds them: either an
arrow's domain does not cover the remaining arguments, which are applied to the other arrows, or the arrow applies
and refines the result. -/
def App (I : List V → Prop) (r : V → Prop) : List (Arrow V) → V → Prop
  | [] => r
  | (us, s) :: P => fun v => ((∃ x, I x ∧ ¬InDomR us x) ∧ App (fun x => I x ∧ ¬InDomR us x) r P v) ∨
      App I (fun v => r v ∧ s v) P v

theorem app_iff : ∀ (P : List (Arrow V)) (I : List V → Prop) (r : V → Prop), (∃ x, I x) →
    ∀ v, App I r P v ↔ ∃ x, I x ∧ r v ∧ ∀ p ∈ P, InDomR p.1 x → p.2 v
  | [], I, r, ⟨x, hx⟩, v => ⟨fun h => ⟨x, hx, h, by simp⟩, fun ⟨_, _, h, _⟩ => h⟩
  | (us, s) :: P, I, r, ne, v => by
    simp only [App]
    rw [app_iff P I _ ne]
    constructor
    · rintro (⟨ne', h⟩ | ⟨x, hx, ⟨hr, hs⟩, hall⟩)
      · obtain ⟨x, ⟨hx, hd⟩, hr, hall⟩ := (app_iff P _ r ne' v).mp h
        refine ⟨x, hx, hr, fun p mp hp => ?_⟩
        rcases List.mem_cons.mp mp with rfl | mp
        · exact absurd hp hd
        · exact hall p mp hp
      · refine ⟨x, hx, hr, fun p mp hp => ?_⟩
        rcases List.mem_cons.mp mp with rfl | mp
        · exact hs
        · exact hall p mp hp
    · rintro ⟨x, hx, hr, hall⟩
      by_cases hd : InDomR us x
      · exact Or.inr ⟨x, hx, ⟨hr, hall (us, s) (by simp) hd⟩, fun p mp => hall p (by simp [mp])⟩
      · exact Or.inl ⟨⟨x, hx, hd⟩, (app_iff P _ r ⟨x, hx, hd⟩ v).mpr
          ⟨x, ⟨hx, hd⟩, hr, fun p mp => hall p (by simp [mp])⟩⟩

/-- With non-empty arguments covered by the domains of the positive arrows, a negative arrow contains them exactly
when applying them to its arguments gives results in its return. -/
theorem noRow_app (P : List (Arrow V)) (t : List (V → Prop)) (s : V → Prop) (w : List V) (hw : InDomR t w)
    (cover : ∀ x, InDomR t x → ∃ p ∈ P, InDomR p.1 x) :
    NoRow (t.map (false, ·)) (false, fun v => ¬s v) P ↔ ∀ v, App (InDomR t) (fun _ => True) P v → s v := by
  rw [noRow_real P t s w hw]
  constructor
  · intro h v hv
    obtain ⟨x, hx, -, hall⟩ := (app_iff P _ _ ⟨w, hw⟩ v).mp hv
    obtain ⟨v', e, hs⟩ := h x hx (some v) fun p mp hd => ⟨v, rfl, hall p mp ((inDom_real p.1 x).mp hd)⟩
    cases e; exact hs
  · intro h x hx y hall
    obtain ⟨p, mp, hp⟩ := cover x hx
    obtain ⟨v, rfl, -⟩ := hall p mp ((inDom_real p.1 x).mpr hp)
    refine ⟨v, rfl, h v ((app_iff P _ _ ⟨w, hw⟩ v).mpr ⟨x, hx, trivial, fun q mq hq => ?_⟩)⟩
    obtain ⟨v', e, hv'⟩ := hall q mq ((inDom_real q.1 x).mpr hq)
    cases e; exact hv'

/-- With pairwise disjoint domains, the results are the returns of the arrows whose domain meets the arguments. -/
theorem app_disjoint (P : List (Arrow V)) (I : List V → Prop) (ne : ∃ x, I x)
    (disj : ∀ i j (hi : i < P.length) (hj : j < P.length), i ≠ j → ∀ x, InDomR P[i].1 x → ¬InDomR P[j].1 x)
    (cover : ∀ x, I x → ∃ p ∈ P, InDomR p.1 x) (s : V → Prop) :
    (∀ v, App I (fun _ => True) P v → s v) ↔ ∀ p ∈ P, (∃ x, I x ∧ InDomR p.1 x) → ∀ v, p.2 v → s v := by
  constructor
  · intro h p mp ⟨x, hx, hd⟩ v hv
    refine h v ((app_iff P I _ ne v).mpr ⟨x, hx, trivial, fun q mq hq => ?_⟩)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mq
    by_cases e : i = j
    · subst e; exact hv
    · exact absurd hq (disj i j hi hj e x hd)
  · intro h v hv
    obtain ⟨x, hx, -, hall⟩ := (app_iff P I _ ne v).mp hv
    obtain ⟨p, mp, hp⟩ := cover x hx
    exact h p mp ⟨x, hx, hp⟩ v (hall p mp hp)

end Elixir.STTDescrProofsTest.FunSem

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! What the function checks compute: applications of arrows to domains, and the shortcuts of `phi_starter/4`. -/

/-- A proposition as a Boolean. -/
noncomputable def bp (p : Prop) : Bool := @decide p (Classical.propDecidable p)

@[simp] theorem bp_true {p : Prop} : bp p = Bool.true ↔ p := by simp [bp]
@[simp] theorem bp_false {p : Prop} : bp p = Bool.false ↔ ¬p := by simp [bp]

theorem bp_congr {p q : Prop} (h : p ↔ q) : bp p = bp q := by
  rw [propext h]

section
variable {V : Type}

/-- Element types for the function checks under the seen set `seen`: closed under the operations the checks
perform, with exact emptiness under `seen` and exact subtyping, and sound disjointness, from call depth `K`. -/
structure FunElem (E : Term → Prop) (den : Term → V → Prop) (K : Nat) (seen : Term) : Prop where
  phi : PhiCtx E den K seen
  union : ∀ {a b}, E a → E b → ∃ c, E c ∧ (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c) ∧
    ∀ v, den c v ↔ den a v ∨ den b v
  neg : ∀ {a}, E a → ∃ c, E c ∧ (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_negation/1» (D m) a = .ok c) ∧
    ∀ v, den c v ↔ ¬den a v
  sub : ∀ {a b}, E a → E b → ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (boolAtom (bp (∀ v, den a v → den b v)))
  disj : ∀ {a b}, E a → E b → ∃ s : Bool,
    (∀ m, K ≤ m → Elixir.Module.Types.Descr.«disjoint?/2» (D m) a b = .ok (boolAtom s)) ∧
    (s = Bool.true → ∀ v, den a v → den b v → False)
  sdisj : ∀ {a b}, E a → E b → ∃ s : Bool,
    (∀ m, K ≤ m → Elixir.Module.Types.Descr.«disjoint_seen?/3» (D m) a b seen = .ok (boolAtom s)) ∧
    (s = Bool.true → ∀ v, den a v → den b v → False)
  term : E (.atom "term") ∧ ∀ v, den (.atom "term") v
  none : E (.map []) ∧ ∀ v, ¬den (.map []) v
  empty0 : ∀ {a}, E a → ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map []) = .ok (boolAtom (isEmpty den a))
  empty1 : ∀ {a}, E a → ∀ m, K ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) a = .ok (boolAtom (isEmpty den a))
  ssub : ∀ {a b}, E a → E b → ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«subtype_static?/3» (D m) a b seen = .ok (boolAtom (bp (∀ v, den a v → den b v)))
  gsub : ∀ {a b}, E a → E b → ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«subtype?/3» (D m) a b seen = .ok (boolAtom (bp (∀ v, den a v → den b v)))

/-- Domains of arrows, tuple types of their arguments standing for lists of values `dden`: closed under the
operations the checks perform, with exact emptiness with no seen set and under `seen`, from call depth `K`. The domains
are only needed for the lists of arguments `Args` of the arrows the checks meet. -/
structure FunDom (Dm E : Term → Prop) (den : Term → V → Prop) (dden : Term → List V → Prop) (K : Nat)
    (seen : Term) (Args : List Term → Prop := fun _ => True) : Prop where
  dom : ∀ l : List Term, Args l → (∀ a ∈ l, E a) → ∃ t, Dm t ∧ Elixir.Module.Types.Descr.«args_to_domain/1» (Term.list l) = .ok t ∧
    ∀ x, dden t x ↔ FunSem.InDomR (l.map den) x
  none : Dm (.map []) ∧ ∀ x, ¬dden (.map []) x
  isMap : ∀ {a}, Dm a → ∃ X, a = .map X
  union : ∀ {a b}, Dm a → Dm b → ∃ c, Dm c ∧
    (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c) ∧ ∀ x, dden c x ↔ dden a x ∨ dden b x
  inter : ∀ {a b}, Dm a → Dm b → ∃ c, Dm c ∧
    (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) ∧
    ∀ x, dden c x ↔ dden a x ∧ dden b x
  diff : ∀ {a b}, Dm a → Dm b → ∃ c, Dm c ∧
    (∀ m, K ≤ m → Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c) ∧
    ∀ x, dden c x ↔ dden a x ∧ ¬dden b x
  empty : ∀ {a}, Dm a → ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map []) = .ok (boolAtom (bp (∀ x, ¬dden a x)))
  emptySeen : ∀ {a}, Dm a → ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a seen = .ok (boolAtom (bp (∀ x, ¬dden a x)))
  ssub : ∀ {a b}, Dm a → Dm b → ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«subtype_static?/3» (D m) a b seen = .ok (boolAtom (bp (∀ x, dden a x → dden b x)))

variable {E Dm : Term → Prop} {den : Term → V → Prop} {dden : Term → List V → Prop} {K : Nat} {seen : Term}
  {Args : List Term → Prop}

theorem FunDom.empty1 (fd : FunDom Dm E den dden K seen Args) {a : Term} (ha : Dm a) (m : Nat) (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«empty?/1» (D m) a = .ok (boolAtom (bp (∀ x, ¬dden a x))) := by
  obtain ⟨X, rfl⟩ := fd.isMap ha
  simp only [Elixir.Module.Types.Descr.«empty?/1»]
  exact fd.empty ha m hm

theorem app_congr_I {I I' : List V → Prop} (h : ∀ x, I x ↔ I' x) (r : V → Prop) (P : List (FunSem.Arrow V)) (v : V) :
    FunSem.App I r P v ↔ FunSem.App I' r P v := by
  have : I = I' := funext fun x => propext (h x)
  rw [this]

theorem app_congr_r (I : List V → Prop) {r r' : V → Prop} (h : ∀ v, r v ↔ r' v) (P : List (FunSem.Arrow V)) (v : V) :
    FunSem.App I r P v ↔ FunSem.App I r' P v := by
  have : r = r' := funext fun x => propext (h x)
  rw [this]

theorem inDomR_exists : ∀ (ts : List (V → Prop)), (∀ t ∈ ts, ∃ v, t v) → ∃ w, FunSem.InDomR ts w
  | [], _ => ⟨[], trivial⟩
  | t :: ts, h => by
    obtain ⟨v, hv⟩ := h t List.mem_cons_self
    obtain ⟨w, hw⟩ := inDomR_exists ts fun u mu => h u (List.mem_cons_of_mem _ mu)
    exact ⟨v :: w, hv, hw⟩

theorem inDomR_nil_iff {xs : List V} : FunSem.InDomR [] xs ↔ xs = [] := by
  cases xs <;> simp [FunSem.InDomR]

theorem inDomR_cons_iff {t : V → Prop} {B : List (V → Prop)} {zs : List V} :
    FunSem.InDomR (t :: B) zs ↔ ∃ z zs', zs = z :: zs' ∧ t z ∧ FunSem.InDomR B zs' := by
  cases zs with
  | nil => simp [FunSem.InDomR]
  | cons z zs =>
    simp only [FunSem.InDomR]
    exact ⟨fun h => ⟨z, zs, rfl, h⟩, fun ⟨z', zs', e, h⟩ => by
      simp only [List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact h⟩

theorem inDomR_append : ∀ (A B : List (V → Prop)) (xs : List V),
    FunSem.InDomR (A ++ B) xs ↔ ∃ ys zs, xs = ys ++ zs ∧ FunSem.InDomR A ys ∧ FunSem.InDomR B zs
  | [], B, xs => by
    constructor
    · intro h; exact ⟨[], xs, rfl, trivial, h⟩
    · rintro ⟨ys, zs, rfl, hy, hz⟩
      obtain rfl := inDomR_nil_iff.mp hy
      simpa using hz
  | t :: A, B, xs => by
    rw [List.cons_append, inDomR_cons_iff]
    constructor
    · rintro ⟨x, xs', rfl, hx, h⟩
      obtain ⟨ys, zs, rfl, hy, hz⟩ := (inDomR_append A B xs').mp h
      exact ⟨x :: ys, zs, rfl, inDomR_cons_iff.mpr ⟨x, ys, rfl, hx, hy⟩, hz⟩
    · rintro ⟨ys, zs, rfl, hy, hz⟩
      obtain ⟨y, ys', rfl, hx, hy'⟩ := inDomR_cons_iff.mp hy
      exact ⟨y, ys' ++ zs, rfl, hx, (inDomR_append A B _).mpr ⟨ys', zs, rfl, hy', hz⟩⟩

/-- Lists of values with a prefix in `A`, followed by a value and a rest that satisfy `Q`. -/
def Split (A : List (V → Prop)) (Q : V → List V → Prop) (x : List V) : Prop :=
  ∃ ys z zs, x = ys ++ z :: zs ∧ FunSem.InDomR A ys ∧ Q z zs

theorem split_congr {A : List (V → Prop)} {Q Q' : V → List V → Prop} (h : ∀ z zs, Q z zs ↔ Q' z zs) (x : List V) :
    Split A Q x ↔ Split A Q' x := by
  constructor
  · rintro ⟨ys, z, zs, e, a, q⟩; exact ⟨ys, z, zs, e, a, (h z zs).mp q⟩
  · rintro ⟨ys, z, zs, e, a, q⟩; exact ⟨ys, z, zs, e, a, (h z zs).mpr q⟩

theorem split_or {A : List (V → Prop)} {Q Q' : V → List V → Prop} (x : List V) :
    (Split A Q x ∨ Split A Q' x) ↔ Split A (fun z zs => Q z zs ∨ Q' z zs) x := by
  constructor
  · rintro (⟨ys, z, zs, e, a, q⟩ | ⟨ys, z, zs, e, a, q⟩)
    · exact ⟨ys, z, zs, e, a, Or.inl q⟩
    · exact ⟨ys, z, zs, e, a, Or.inr q⟩
  · rintro ⟨ys, z, zs, e, a, q | q⟩
    · exact Or.inl ⟨ys, z, zs, e, a, q⟩
    · exact Or.inr ⟨ys, z, zs, e, a, q⟩

theorem split_cons {A : List (V → Prop)} {d : V → Prop} {B : List (V → Prop)} (x : List V) :
    FunSem.InDomR (A ++ d :: B) x ↔ Split A (fun z zs => d z ∧ FunSem.InDomR B zs) x := by
  rw [inDomR_append]
  constructor
  · rintro ⟨ys, zs, rfl, hy, hz⟩
    obtain ⟨z, zs', rfl, hd, hb⟩ := inDomR_cons_iff.mp hz
    exact ⟨ys, z, zs', rfl, hy, hd, hb⟩
  · rintro ⟨ys, z, zs, rfl, hy, hd, hb⟩
    exact ⟨ys, z :: zs, rfl, hy, inDomR_cons_iff.mpr ⟨z, zs, rfl, hd, hb⟩⟩

/-- Lists of values in the products of `accm` reversed, followed by values of `types` that are not values of
`args`, position by position. -/
def RestSem (den : Term → V → Prop) (accm types args : List Term) (x : List V) : Prop :=
  ∃ ys zs, x = ys ++ zs ∧ FunSem.InDomR (accm.reverse.map den) ys ∧ FunSem.InDomR (types.map den) zs ∧
    ¬FunSem.InDomR (args.map den) zs

theorem rest_cons (accm types args : List Term) (t a : Term) (x : List V) :
    RestSem den accm (t :: types) (a :: args) x ↔ Split (accm.reverse.map den)
      (fun z zs => den t z ∧ FunSem.InDomR (types.map den) zs ∧ ¬(den a z ∧ FunSem.InDomR (args.map den) zs)) x := by
  constructor
  · rintro ⟨ys, zs, rfl, hy, hz, hn⟩
    obtain ⟨z, zs', rfl, ht, hb⟩ := inDomR_cons_iff.mp (by simpa using hz)
    exact ⟨ys, z, zs', rfl, hy, ht, hb, fun ⟨h₁, h₂⟩ => hn (by simpa using inDomR_cons_iff.mpr ⟨z, zs', rfl, h₁, h₂⟩)⟩
  · rintro ⟨ys, z, zs, rfl, hy, ht, hb, hn⟩
    refine ⟨ys, z :: zs, rfl, hy, by simpa using inDomR_cons_iff.mpr ⟨z, zs, rfl, ht, hb⟩, fun h => hn ?_⟩
    obtain ⟨z', zs', e, h₁, h₂⟩ := inDomR_cons_iff.mp (by simpa using h)
    simp only [List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨h₁, h₂⟩

theorem rest_snoc (m : Term) (accm types args : List Term) (x : List V) :
    RestSem den (m :: accm) types args x ↔ Split (accm.reverse.map den)
      (fun z zs => den m z ∧ FunSem.InDomR (types.map den) zs ∧ ¬FunSem.InDomR (args.map den) zs) x := by
  have e : (m :: accm).reverse.map den = accm.reverse.map den ++ [den m] := by simp
  constructor
  · rintro ⟨ys, zs, rfl, hy, hz, hn⟩
    rw [e] at hy
    obtain ⟨ys₁, ys₂, rfl, h₁, h₂⟩ := (inDomR_append _ _ ys).mp hy
    obtain ⟨z, zs', rfl, hd, hn'⟩ := inDomR_cons_iff.mp h₂
    obtain rfl := inDomR_nil_iff.mp hn'
    exact ⟨ys₁, z, zs, by simp, h₁, hd, hz, hn⟩
  · rintro ⟨ys, z, zs, rfl, hy, hd, hz, hn⟩
    refine ⟨ys ++ [z], zs, by simp, ?_, hz, hn⟩
    rw [e]
    exact (inDomR_append _ _ _).mpr ⟨ys, [z], rfl, hy, inDomR_cons_iff.mpr ⟨z, [], rfl, hd, trivial⟩⟩

theorem rest_nil (types args : List Term) (x : List V) :
    RestSem den [] types args x ↔ FunSem.InDomR (types.map den) x ∧ ¬FunSem.InDomR (args.map den) x := by
  constructor
  · rintro ⟨ys, zs, rfl, hy, hz, hn⟩
    obtain rfl := inDomR_nil_iff.mp (by simpa using hy)
    exact ⟨by simpa using hz, by simpa using hn⟩
  · rintro ⟨hz, hn⟩
    exact ⟨[], x, rfl, by simp [FunSem.InDomR], hz, hn⟩

/-- Products of arguments: lists of `n` element types, each with some value. -/
def ProdOk (E : Term → Prop) (den : Term → V → Prop) (n : Nat) (p : List Term) : Prop :=
  p.length = n ∧ ∀ e ∈ p, E e ∧ ∃ v, den e v

/-- The lists of values of a list of products. -/
def ProdSem (den : Term → V → Prop) (ps : List (List Term)) (x : List V) : Prop :=
  ∃ p ∈ ps, FunSem.InDomR (p.map den) x

theorem prodSem_cons (p : List Term) (ps : List (List Term)) (x : List V) :
    ProdSem den (p :: ps) x ↔ FunSem.InDomR (p.map den) x ∨ ProdSem den ps x := by
  simp [ProdSem]

theorem prodSem_ne {n : Nat} {ps : List (List Term)} (h : ∀ p ∈ ps, ProdOk E den n p) (ne : ps ≠ []) :
    ∃ x, ProdSem den ps x := by
  obtain ⟨p, mp⟩ : ∃ p, p ∈ ps := by
    cases ps with
    | nil => exact absurd rfl ne
    | cons p _ => exact ⟨p, List.mem_cons_self⟩
  obtain ⟨x, hx⟩ := inDomR_exists (p.map den) fun t mt => by
    obtain ⟨a, ma, rfl⟩ := List.mem_map.mp mt
    exact ((h p mp).2 a ma).2
  exact ⟨x, p, mp, hx⟩

/-- Meets of elements with negated elements, position by position, each with some value. -/
def Meets (E : Term → Prop) (den : Term → V → Prop) : List Term → List Term → List Term → Prop
  | [], ts, as => ts = [] ∧ as = []
  | m :: ms, ts, as => ∃ t ts' a as', ts = t :: ts' ∧ as = a :: as' ∧ E m ∧ (∀ v, den m v ↔ den t v ∧ den a v) ∧
      (∃ v, den m v) ∧ Meets E den ms ts' as'

/-- `tuple_elements_meets/4` under the seen set meets a product with the arguments of an arrow, or finds them
disjoint. -/
theorem meets_sem (fe : FunElem E den K seen) : ∀ (nl l acc : List Term), l.length = nl.length →
    (∀ e ∈ l, E e) → (∀ e ∈ nl, E e) →
    ((∀ m, K ≤ m → Elixir.Module.Types.Descr.«tuple_elements_meets/4» (D m) (Term.list l) (Term.list nl)
        (Term.list acc) seen = .ok (.atom "disjoint")) ∧
      ∀ x, FunSem.InDomR (l.map den) x → ¬FunSem.InDomR (nl.map den) x) ∨
    ∃ ms, Meets E den ms l nl ∧ ∀ m, K ≤ m → Elixir.Module.Types.Descr.«tuple_elements_meets/4» (D m)
      (Term.list l) (Term.list nl) (Term.list acc) seen = .ok (Term.list (acc.reverse ++ ms))
  | [], l, acc, hlen, _, _ => by
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    exact Or.inr ⟨[], ⟨rfl, rfl⟩, fun m _ => by simpa using meets_done (D m) _ _ acc⟩
  | nt :: nl, l, acc, hlen, hl, hnl => by
    obtain ⟨ty, es, rfl⟩ : ∃ ty es, l = ty :: es := by
      cases l with
      | nil => simp at hlen
      | cons x xs => exact ⟨x, xs, rfl⟩
    have hty := hl ty List.mem_cons_self
    have hes : ∀ e ∈ es, E e := fun e m => hl e (List.mem_cons_of_mem _ m)
    have hnt := hnl nt List.mem_cons_self
    have hnl' : ∀ e ∈ nl, E e := fun e m => hnl e (List.mem_cons_of_mem _ m)
    obtain ⟨meet, lmeet, hmeet, smeet⟩ := fe.phi.inter hty hnt
    have step := fun m (hm : K ≤ m) => meets_step (D m) acc (ty :: es) nt nl seen ty es (Or.inr rfl) meet
      (hmeet m hm)
    have em := fe.phi.empty lmeet
    rw [list_cons nt nl]
    by_cases ne : ∃ v, den meet v
    · have hb : isEmpty den meet = Bool.false := by
        cases h : isEmpty den meet
        · rfl
        · obtain ⟨v, hv⟩ := ne; exact absurd hv ((isEmpty_iff den meet).mp h v)
      rcases meets_sem fe nl es (meet :: acc) (by simpa using hlen) hes hnl' with ⟨dis, sem⟩ | ⟨ms, hms, run⟩
      · refine Or.inl ⟨fun m hm => by rw [(step m hm).2 (by simpa [hb, boolAtom] using em m hm)]; exact dis m hm, ?_⟩
        intro x h₁ h₂
        cases x with
        | nil => simp [FunSem.InDomR] at h₁
        | cons y ys => exact sem ys h₁.2 h₂.2
      · refine Or.inr ⟨meet :: ms, ⟨ty, es, nt, nl, rfl, rfl, lmeet, smeet, ne, hms⟩, fun m hm => ?_⟩
        rw [(step m hm).2 (by simpa [hb, boolAtom] using em m hm), run m hm]
        simp
    · have hb : isEmpty den meet = Bool.true := (isEmpty_iff den meet).mpr fun v hv => ne ⟨v, hv⟩
      refine Or.inl ⟨fun m hm => (step m hm).1 (by simpa [hb, boolAtom] using em m hm), ?_⟩
      intro x h₁ h₂
      cases x with
      | nil => simp [FunSem.InDomR] at h₁
      | cons y ys => exact ne ⟨y, (smeet y).mpr ⟨h₁.1, h₂.1⟩⟩

/-- `product_difference/5` splits a product minus the arguments of an arrow into products, after the products `acc`
already found. -/
theorem prod_diff_sem (fe : FunElem E den K seen) (n : Nat) :
    ∀ types args meets : List Term, Meets E den meets types args → (∀ e ∈ types, E e ∧ ∃ v, den e v) →
      (∀ e ∈ args, E e) → ∀ accm : List Term, accm.length + types.length = n → (∀ e ∈ accm, E e ∧ ∃ v, den e v) →
      ∀ acc : List (List Term), (∀ p ∈ acc, ProdOk E den n p) →
      ∃ out : List (List Term), (∀ p ∈ out, ProdOk E den n p) ∧ (∀ m, K ≤ m →
        Elixir.Module.Types.Descr.«product_difference/6» (D m) (Term.list types) (Term.list args)
          (Term.list meets) (Term.list accm) (Term.list (acc.map Term.list)) seen =
            .ok (Term.list (out.map Term.list))) ∧
        ∀ x, ProdSem den out x ↔ ProdSem den acc x ∨ RestSem den accm types args x
  | [], args, meets, hM, _, _, accm, _, _, acc, hacc => by
    have hm : meets = [] ∧ args = [] := by
      cases meets with
      | nil => exact ⟨rfl, hM.2⟩
      | cons _ _ => obtain ⟨_, _, _, _, h, -⟩ := hM; cases h
    obtain ⟨rfl, rfl⟩ := hm
    refine ⟨acc, hacc, fun m _ => by rw [Elixir.Module.Types.Descr.«product_difference/6».eq_def]; rfl,
      fun x => ⟨Or.inl, ?_⟩⟩
    rintro (h | ⟨ys, zs, -, -, hz, hn⟩)
    · exact h
    · exact absurd (by simpa using hz) hn
  | ty :: types, args, meets, hM, ht, hargs, accm, hn, haccm, acc, hacc => by
    obtain ⟨mt, meets, rfl⟩ : ∃ mt ms, meets = mt :: ms := by
      cases meets with
      | nil => obtain ⟨h, -⟩ := hM; cases h
      | cons x xs => exact ⟨x, xs, rfl⟩
    obtain ⟨t', ts', a, args', e₁, rfl, lmt, smt, nmt, hM'⟩ := hM
    simp only [List.cons.injEq] at e₁
    obtain ⟨rfl, rfl⟩ := e₁
    have hty := ht ty List.mem_cons_self
    have ht' : ∀ e ∈ types, E e ∧ ∃ v, den e v := fun e m => ht e (List.mem_cons_of_mem _ m)
    have ha := hargs a List.mem_cons_self
    have ha' : ∀ e ∈ args', E e := fun e m => hargs e (List.mem_cons_of_mem _ m)
    obtain ⟨diff, ldiff, hdiff, sdiff⟩ := fe.phi.diff hty.1 ha
    have e1 := fe.phi.empty ldiff
    simp only [List.length_cons] at hn
    by_cases ne : ∃ v, den diff v
    · have hb : isEmpty den diff = Bool.false := by
        cases h : isEmpty den diff
        · rfl
        · obtain ⟨v, hv⟩ := ne; exact absurd hv ((isEmpty_iff den diff).mp h v)
      obtain ⟨out, hout, run, sem⟩ := prod_diff_sem fe n types args' meets hM' ht' ha' (mt :: accm) (by simp; omega)
        (fun e me => by
          rcases List.mem_cons.mp me with rfl | me
          · exact ⟨lmt, nmt⟩
          · exact haccm e me)
        ((accm.reverse ++ diff :: types) :: acc) (fun p mp => by
          rcases List.mem_cons.mp mp with rfl | mp
          · refine ⟨by simp; omega, fun e me => ?_⟩
            simp only [List.mem_append, List.mem_reverse, List.mem_cons] at me
            rcases me with me | rfl | me
            · exact haccm e me
            · exact ⟨ldiff, ne⟩
            · exact ht' e me
          · exact hacc p mp)
      refine ⟨out, hout, fun m hm => ?_, fun x => ?_⟩
      · rw [Elixir.Module.Types.Descr.«product_difference/6».eq_def]
        simp only [Term.list] at run ⊢
        have rev := reverse_list accm (diff :: types)
        simp only [Term.list] at rev
        simp [hdiff m hm, e1 m hm, hb, boolAtom, isMember, rev]
        simpa using run m hm
      · rw [sem x, prodSem_cons, rest_cons, rest_snoc, List.map_append, List.map_cons, split_cons]
        have key : Split (accm.reverse.map den) (fun z zs => den diff z ∧ FunSem.InDomR (types.map den) zs) x ∨
              Split (accm.reverse.map den) (fun z zs => den mt z ∧ FunSem.InDomR (types.map den) zs ∧
                ¬FunSem.InDomR (args'.map den) zs) x ↔
            Split (accm.reverse.map den) (fun z zs => den ty z ∧ FunSem.InDomR (types.map den) zs ∧
              ¬(den a z ∧ FunSem.InDomR (args'.map den) zs)) x := by
          rw [split_or]
          refine split_congr (fun z zs => ?_) x
          rw [sdiff z, smt z]
          constructor
          · rintro (⟨⟨h₁, h₂⟩, h₃⟩ | ⟨⟨h₁, h₂⟩, h₃, h₄⟩)
            · exact ⟨h₁, h₃, fun h => h₂ h.1⟩
            · exact ⟨h₁, h₃, fun h => h₄ h.2⟩
          · rintro ⟨h₁, h₂, h₃⟩
            by_cases h : den a z
            · exact Or.inr ⟨⟨h₁, h⟩, h₂, fun h' => h₃ ⟨h, h'⟩⟩
            · exact Or.inl ⟨⟨h₁, h⟩, h₂⟩
        rw [← key]
        constructor
        · rintro ((h | h) | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
    · have hb : isEmpty den diff = Bool.true := (isEmpty_iff den diff).mpr fun v hv => ne ⟨v, hv⟩
      obtain ⟨out, hout, run, sem⟩ := prod_diff_sem fe n types args' meets hM' ht' ha' (ty :: accm) (by simp; omega)
        (fun e me => by
          rcases List.mem_cons.mp me with rfl | me
          · exact hty
          · exact haccm e me) acc hacc
      refine ⟨out, hout, fun m hm => ?_, fun x => ?_⟩
      · rw [Elixir.Module.Types.Descr.«product_difference/6».eq_def]
        simp only [Term.list] at run ⊢
        simp [hdiff m hm, e1 m hm, hb, boolAtom, isMember]
        simpa using run m hm
      · rw [sem x, rest_cons, rest_snoc]
        refine or_congr Iff.rfl (split_congr (fun z zs => ?_) x)
        constructor
        · rintro ⟨h₁, h₂, h₃⟩; exact ⟨h₁, h₂, fun h => h₃ h.2⟩
        · rintro ⟨h₁, h₂, h₃⟩
          refine ⟨h₁, h₂, fun h => h₃ ⟨?_, h⟩⟩
          exact Classical.byContradiction fun na => ne ⟨z, (sdiff z).mpr ⟨h₁, na⟩⟩

/-- `args_difference/4` subtracts the arguments of an arrow from products: all of them are disjoint from the
arguments, or the products of what remains are found, after the products `acc` already found. -/
theorem args_diff_sem (fe : FunElem E den K seen) (args : List Term) (hargs : ∀ e ∈ args, E e) :
    ∀ products : List (List Term), (∀ p ∈ products, ProdOk E den args.length p) →
      ∀ acc : List (List Term), (∀ p ∈ acc, ProdOk E den args.length p) → ∀ dj : Bool,
      ∃ out : Term, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«args_difference/5» (D m)
          (Term.list (products.map Term.list)) (Term.list args) (Term.list (acc.map Term.list)) (boolAtom dj) seen =
            .ok out) ∧
        ((out = .atom "disjoint" ∧ dj = Bool.true ∧ ∀ x, ProdSem den products x → ¬FunSem.InDomR (args.map den) x) ∨
          ∃ ps, out = Term.list (ps.map Term.list) ∧ (∀ p ∈ ps, ProdOk E den args.length p) ∧
            ∀ x, ProdSem den ps x ↔ ProdSem den acc x ∨ (ProdSem den products x ∧ ¬FunSem.InDomR (args.map den) x)) := by
  intro products
  induction products with
  | nil =>
    intro _ acc hacc dj
    cases dj
    · refine ⟨_, fun m _ => by rw [Elixir.Module.Types.Descr.«args_difference/5».eq_def]; rfl,
        Or.inr ⟨acc, rfl, hacc, fun x => ?_⟩⟩
      simp [ProdSem]
    · exact ⟨_, fun m _ => by rw [Elixir.Module.Types.Descr.«args_difference/5».eq_def]; rfl,
        Or.inl ⟨rfl, rfl, fun x h => by simp [ProdSem] at h⟩⟩
  | cons p products ih =>
    intro hps acc hacc dj
    obtain ⟨hpl, hp⟩ := hps p List.mem_cons_self
    have hps' : ∀ q ∈ products, ProdOk E den args.length q := fun q m => hps q (List.mem_cons_of_mem _ m)
    rcases meets_sem fe args p [] hpl (fun e me => (hp e me).1) hargs with ⟨dis, sem⟩ | ⟨ms, hms, run⟩
    · obtain ⟨out, rout, hout⟩ := ih hps' (p :: acc) (fun q mq => by
        rcases List.mem_cons.mp mq with rfl | mq
        · exact ⟨hpl, hp⟩
        · exact hacc q mq) dj
      refine ⟨out, fun m hm => ?_, ?_⟩
      · have d := dis m hm
        rw [Elixir.Module.Types.Descr.«args_difference/5».eq_def]
        simp [d]
        simpa using rout m hm
      · rcases hout with ⟨e, edj, h⟩ | ⟨ps, e, hps'', h⟩
        · refine Or.inl ⟨e, edj, fun x hx => ?_⟩
          rcases (prodSem_cons p products x).mp hx with hx | hx
          · exact sem x hx
          · exact h x hx
        · refine Or.inr ⟨ps, e, hps'', fun x => ?_⟩
          rw [h x, prodSem_cons, prodSem_cons]
          constructor
          · rintro ((h | h) | ⟨h, n⟩)
            · exact Or.inr ⟨Or.inl h, sem x h⟩
            · exact Or.inl h
            · exact Or.inr ⟨Or.inr h, n⟩
          · rintro (h | ⟨h | h, n⟩)
            · exact Or.inl (Or.inr h)
            · exact Or.inl (Or.inl h)
            · exact Or.inr ⟨h, n⟩
    · obtain ⟨acc', hacc', rpd, spd⟩ := prod_diff_sem fe args.length p args ms hms hp hargs [] (by simp [hpl])
        (by simp) acc hacc
      obtain ⟨out, rout, hout⟩ := ih hps' acc' hacc' Bool.false
      refine ⟨out, fun m hm => ?_, ?_⟩
      · have d := run m hm
        simp only [List.reverse_nil, List.nil_append] at d
        have pd := rpd m hm
        rw [Elixir.Module.Types.Descr.«args_difference/5».eq_def]
        cases ms with
        | nil => simp [d, pd]; simpa [boolAtom] using rout m hm
        | cons x xs => simp [d] at pd ⊢; simp [pd]; simpa [boolAtom] using rout m hm
      · rcases hout with ⟨-, h, -⟩ | ⟨ps, e, hps'', h⟩
        · cases h
        · refine Or.inr ⟨ps, e, hps'', fun x => ?_⟩
          rw [h x, spd x, rest_nil, prodSem_cons]
          constructor
          · rintro ((h | ⟨h, n⟩) | ⟨h, n⟩)
            · exact Or.inl h
            · exact Or.inr ⟨Or.inl h, n⟩
            · exact Or.inr ⟨Or.inr h, n⟩
          · rintro (h | ⟨h | h, n⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr ⟨h, n⟩)
            · exact Or.inr ⟨h, n⟩

theorem app_mono_r : ∀ (P : List (FunSem.Arrow V)) (I : List V → Prop) (r r' : V → Prop), (∀ v, r v → r' v) →
    ∀ v, FunSem.App I r P v → FunSem.App I r' P v
  | [], _, _, _, h, v, a => h v a
  | (us, s) :: P, I, r, r', h, v, a => by
    simp only [FunSem.App] at a ⊢
    rcases a with ⟨ne, a⟩ | a
    · exact Or.inl ⟨ne, app_mono_r P _ r r' h v a⟩
    · exact Or.inr (app_mono_r P I _ _ (fun v ⟨x, y⟩ => ⟨h v x, y⟩) v a)

/-- Applications return values of the returns reached. -/
theorem app_sub_r : ∀ (P : List (FunSem.Arrow V)) (I : List V → Prop) (r : V → Prop) (v : V),
    FunSem.App I r P v → r v
  | [], _, _, _, a => a
  | (us, s) :: P, I, r, v, a => by
    simp only [FunSem.App] at a
    rcases a with ⟨-, a⟩ | a
    · exact app_sub_r P _ r v a
    · exact (app_sub_r P I _ v a).1

/-- `aux_apply/4` unites its result with the application of the arrows to the products, refined by the returns
reached so far. -/
theorem aux_apply_sem (fe : FunElem E den K seen) (n : Nat) :
    ∀ P : List (Term × List Term × Term), PosOk E n P → ∀ result rets (products : List (List Term)), E result →
      E rets → (∀ p ∈ products, ProdOk E den n p) → products ≠ [] →
      ∃ r, E r ∧ (∀ m, K ≤ m → Elixir.Module.Types.Descr.«aux_apply/5» (D m) result
          (Term.list (products.map Term.list)) rets (encP P) seen = .ok r) ∧
        ∀ v, den r v ↔ den result v ∨ FunSem.App (ProdSem den products) (den rets) (semP den P) v := by
  intro P
  induction P with
  | nil =>
    intro _ result rets products hres hrets _ _
    obtain ⟨u, hu, ru, su⟩ := fe.union hres hrets
    by_cases hs : ∀ v, den rets v → den result v
    · refine ⟨result, hres, fun m hm => ?_, fun v => ?_⟩
      · have h := fe.gsub hrets hres m hm
        have hb : bp (∀ v, den rets v → den result v) = Bool.true := bp_true.mpr hs
        unfold Elixir.Module.Types.Descr.«aux_apply/5»
        simp [encP, Term.list, h, hb, isMember]
      · simp only [semP, List.map_nil, FunSem.App]
        exact ⟨Or.inl, fun h => h.elim id (hs v)⟩
    · refine ⟨u, hu, fun m hm => ?_, fun v => ?_⟩
      · have h := fe.gsub hrets hres m hm
        have hb : bp (∀ v, den rets v → den result v) = Bool.false := bp_false.mpr hs
        unfold Elixir.Module.Types.Descr.«aux_apply/5»
        simp [encP, Term.list, h, hb, isMember, ru m hm]
      · simp only [semP, List.map_nil, FunSem.App]
        exact su v
  | cons p rest ih =>
    intro hP result rets products hres hrets hps nep
    obtain ⟨key, args, ret⟩ := p
    obtain ⟨hargs, hret, hlen⟩ := hP _ List.mem_cons_self
    have ih' := ih fun q mq => hP q (List.mem_cons_of_mem _ mq)
    have hps' : ∀ q ∈ products, ProdOk E den args.length q := fun q mq => ⟨by rw [(hps q mq).1, hlen], (hps q mq).2⟩
    obtain ⟨refine, hrefine, rrefine, srefine⟩ := fe.phi.inter hrets hret
    obtain ⟨x₀, hx₀⟩ := prodSem_ne hps nep
    have app : ∀ v, FunSem.App (ProdSem den products) (den rets) (semP den ((key, args, ret) :: rest)) v ↔
        ((∃ x, ProdSem den products x ∧ ¬FunSem.InDomR (args.map den) x) ∧
          FunSem.App (fun x => ProdSem den products x ∧ ¬FunSem.InDomR (args.map den) x) (den rets) (semP den rest) v) ∨
          FunSem.App (ProdSem den products) (den refine) (semP den rest) v := by
      intro v
      simp only [semP, List.map_cons, FunSem.App]
      exact or_congr Iff.rfl (app_congr_r _ (fun v => (srefine v).symm) _ v)
    obtain ⟨out, rout, hout⟩ := args_diff_sem fe args hargs products hps' [] (by simp) Bool.true
    have runs : ∀ m, K ≤ m → Elixir.Module.Types.Descr.«args_difference/5» (D m) (Term.list (products.map Term.list))
        (Term.list args) .nil (.atom "true") seen = .ok out := fun m hm => by simpa [boolAtom] using rout m hm
    rcases hout with ⟨rfl, -, dis⟩ | ⟨ps, rfl, hps'', sps⟩
    · -- the products are disjoint from the domain of the arrow, which is skipped
      obtain ⟨r, hr, run, s⟩ := ih' result rets products hres hrets hps nep
      refine ⟨r, hr, fun m hm => ?_, fun v => ?_⟩
      · unfold Elixir.Module.Types.Descr.«aux_apply/5»
        simp only [encP, List.map_cons, Term.list] at run ⊢
        simp [runs m hm]
        exact run m hm
      · rw [s, app]
        have same : ∀ x, ProdSem den products x ∧ ¬FunSem.InDomR (args.map den) x ↔ ProdSem den products x :=
          fun x => ⟨And.left, fun h => ⟨h, dis x h⟩⟩
        rw [app_congr_I same]
        refine or_congr Iff.rfl ⟨fun h => Or.inl ⟨⟨x₀, hx₀, dis x₀ hx₀⟩, h⟩, ?_⟩
        rintro (⟨-, h⟩ | h)
        · exact h
        · exact app_mono_r _ _ _ _ (fun v h => ((srefine v).mp h).1) v h
    cases ps with
    | nil =>
      -- the domain of the arrow covers the products: the return is refined
      obtain ⟨r, hr, run, s⟩ := ih' result refine products hres hrefine hps nep
      refine ⟨r, hr, fun m hm => ?_, fun v => ?_⟩
      · unfold Elixir.Module.Types.Descr.«aux_apply/5»
        simp only [encP, List.map_cons, Term.list] at run ⊢
        simp [runs m hm, rrefine m hm]
        exact run m hm
      · rw [s, app]
        refine or_congr Iff.rfl ⟨Or.inr, ?_⟩
        rintro (⟨⟨x, hx, hn⟩, -⟩ | h)
        · exact absurd ((sps x).mpr (Or.inr ⟨hx, hn⟩)) (by simp [ProdSem])
        · exact h
    | cons q qs =>
      -- the products are split: the uncovered ones go on, and the return is refined on all of them
      have uncovered : ∀ x, ProdSem den (q :: qs) x ↔ ProdSem den products x ∧ ¬FunSem.InDomR (args.map den) x :=
        fun x => by rw [sps x]; simp [ProdSem]
      have hq : ∀ x ∈ q :: qs, ProdOk E den n x := fun x mx => ⟨by rw [(hps'' x mx).1, hlen], (hps'' x mx).2⟩
      obtain ⟨r₁, hr₁, run₁, s₁⟩ := ih' result rets (q :: qs) hres hrets hq (by simp)
      obtain ⟨r₂, hr₂, run₂, s₂⟩ := ih' r₁ refine products hr₁ hrefine hps nep
      obtain ⟨y₀, hy₀⟩ := prodSem_ne hq (by simp)
      have first : ∀ v, den r₁ v ↔ den result v ∨
          ((∃ x, ProdSem den products x ∧ ¬FunSem.InDomR (args.map den) x) ∧
            FunSem.App (fun x => ProdSem den products x ∧ ¬FunSem.InDomR (args.map den) x) (den rets)
              (semP den rest) v) := fun v => by
        rw [s₁, app_congr_I uncovered]
        exact or_congr Iff.rfl ⟨fun h => ⟨⟨y₀, (uncovered y₀).mp hy₀⟩, h⟩, And.right⟩
      by_cases sb : ∀ v, den refine v → den r₁ v
      · refine ⟨r₁, hr₁, fun m hm => ?_, fun v => ?_⟩
        · have h := fe.gsub hrefine hr₁ m hm
          have hb : bp (∀ v, den refine v → den r₁ v) = Bool.true := bp_true.mpr sb
          have r1 := run₁ m hm
          simp only [List.map_cons] at r1
          unfold Elixir.Module.Types.Descr.«aux_apply/5»
          simp only [encP, List.map_cons, Term.list] at r1 ⊢
          simp [runs m hm, rrefine m hm, r1, h, hb, isMember]
        · rw [first, app]
          constructor
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · rintro (h | h | h)
            · exact Or.inl h
            · exact Or.inr h
            · exact (first v).mp (sb v (app_sub_r _ _ _ v h))
      · refine ⟨r₂, hr₂, fun m hm => ?_, fun v => ?_⟩
        · have h := fe.gsub hrefine hr₁ m hm
          have hb : bp (∀ v, den refine v → den r₁ v) = Bool.false := bp_false.mpr sb
          have r1 := run₁ m hm
          simp only [List.map_cons] at r1
          unfold Elixir.Module.Types.Descr.«aux_apply/5»
          simp only [encP, List.map_cons, Term.list] at r1 run₂ ⊢
          simp [runs m hm, rrefine m hm, r1, h, hb, isMember, run₂ m hm]
        · rw [s₂, first, app]
          constructor
          · rintro ((h | h) | h)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          · rintro (h | h | h)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr h

/-- Folds that unite into their accumulator, at every call depth from `K`. -/
theorem foldl1_or {W : Type} (K : Nat) (f : Term) (Inv : Term → Prop) (sem : Term → W → Prop) (G : Term → W → Prop) :
    ∀ l : List Term, (∀ x ∈ l, ∀ a, Inv a → ∃ a', Inv a' ∧ (∀ m, K ≤ m → (D m).pure f #[x, a] = .ok a') ∧
      ∀ w, sem a' w ↔ sem a w ∨ G x w) →
      ∀ acc, Inv acc → ∃ r, Inv r ∧ (∀ m, K ≤ m → Erlang.lists.«foldl_1/3» (D m) f acc (Term.list l) = .ok r) ∧
        ∀ w, sem r w ↔ sem acc w ∨ ∃ x ∈ l, G x w := by
  intro l
  induction l with
  | nil => exact fun _ acc h => ⟨acc, h, fun m _ => by simp [Erlang.lists.«foldl_1/3»], fun w => by simp⟩
  | cons x xs ih =>
    intro step acc hacc
    obtain ⟨a', ha', run, s'⟩ := step x List.mem_cons_self acc hacc
    obtain ⟨r, hr, rest, s⟩ := ih (fun y my => step y (List.mem_cons_of_mem _ my)) a' ha'
    refine ⟨r, hr, fun m hm => ?_, fun w => ?_⟩
    · rw [Erlang.lists.«foldl_1/3».eq_def]
      simp only [run m hm, Lynx.Except.ok_bind]
      exact rest m hm
    · rw [s, s']
      constructor
      · rintro ((h | h) | ⟨y, my, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨x, List.mem_cons_self, h⟩
        · exact Or.inr ⟨y, List.mem_cons_of_mem _ my, h⟩
      · rintro (h | ⟨y, my, h⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp my with rfl | my
          · exact Or.inl (Or.inr h)
          · exact Or.inr ⟨y, my, h⟩

theorem foldl_or {W : Type} (K : Nat) (mo nm : String) (caps : Array Term) (Inv : Term → Prop) (sem : Term → W → Prop)
    (G : Term → W → Prop) (l : List Term)
    (step : ∀ x ∈ l, ∀ a, Inv a → ∃ a', Inv a' ∧ (∀ m, K ≤ m → (D m).pure (.function false mo nm 2 caps) #[x, a] = .ok a') ∧
      ∀ w, sem a' w ↔ sem a w ∨ G x w) (acc : Term) (hacc : Inv acc) :
    ∃ r, Inv r ∧ (∀ m, K ≤ m →
      Erlang.lists.«foldl/3» (D m) (.function false mo nm 2 caps) acc (Term.list l) = .ok r) ∧
      ∀ w, sem r w ↔ sem acc w ∨ ∃ x ∈ l, G x w := by
  obtain ⟨r, hr, run, s⟩ := foldl1_or K _ Inv sem G l step acc hacc
  refine ⟨r, hr, fun m hm => ?_, s⟩
  have := run m hm
  cases l with
  | nil =>
    have e : acc = r := by simpa [Term.list, Erlang.lists.«foldl_1/3», pure, Except.pure] using this
    subst e
    simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  | cons x xs =>
    rw [Erlang.lists.«foldl_1/3».eq_def] at this
    simpa [Erlang.lists.«foldl/3», Lynx.Except.guard, Erlang.erlang.«is_function/2», Term.list] using this

theorem enc_inj {a b a' b' : Term} {l l' : List Term}
    (e : Term.tuple #[a, Term.list l, b] = .tuple #[a', Term.list l', b']) : a = a' ∧ l = l' ∧ b = b' := by
  simp only [Term.tuple.injEq] at e
  have e₀ := congrArg (fun a : Array Term => a[0]?) e
  have e₁ := congrArg (fun a : Array Term => a[1]?) e
  have e₂ := congrArg (fun a : Array Term => a[2]?) e
  simp at e₀ e₁ e₂
  exact ⟨e₀, list_inj e₁, e₂⟩

/-- `fetch_domain/1` unites the domains of the positive arrows. -/
theorem fetch_domain_sem (fd : FunDom Dm E den dden K seen Args) (n : Nat) (P : List (Term × List Term × Term))
    (hP : PosOk E n P) (hA : ∀ p ∈ P, Args p.2.1 := by intros; trivial) :
    ∃ fdom, Dm fdom ∧ (∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«fetch_domain/1» (D m) (encP P) = .ok fdom) ∧
      ∀ x, dden fdom x ↔ ∃ p ∈ semP den P, FunSem.InDomR p.1 x := by
  let G : Term → List V → Prop := fun t x => ∃ p ∈ P, t = .tuple #[p.1, Term.list p.2.1, p.2.2] ∧
    FunSem.InDomR (p.2.1.map den) x
  obtain ⟨r, hr, run, s⟩ := foldl_or (K + 1) "Elixir.Module.Types.Descr" "-fetch_domain/1-fun-0-" #[] Dm dden G
    (P.map fun p => .tuple #[p.1, Term.list p.2.1, p.2.2]) (by
      intro t mt a ha
      obtain ⟨p, mp, rfl⟩ := List.mem_map.mp mt
      obtain ⟨hargs, -, -⟩ := hP p mp
      obtain ⟨dom, hdom, rdom, sdom⟩ := fd.dom p.2.1 (hA p mp) hargs
      obtain ⟨u, hu, ru, su⟩ := fd.union ha hdom
      refine ⟨u, hu, fun m hm => ?_, fun x => ?_⟩
      · obtain ⟨m', rfl, hm'⟩ := succ_of_le hm
        rw [Erlang.program.«Elixir.Module.Types.Descr:-fetch_domain/1-fun-0-/2».pure]
        simp [Elixir.Module.Types.Descr.«-fetch_domain/1-fun-0-/2», rdom, ru m' hm']
      · rw [su, sdom]
        refine or_congr Iff.rfl ⟨fun h => ⟨p, mp, rfl, h⟩, fun ⟨q, mq, e, h⟩ => ?_⟩
        obtain ⟨-, el, -⟩ := enc_inj e
        rw [el]; exact h) (.map []) fd.none.1
  refine ⟨r, hr, fun m hm => by unfold Elixir.Module.Types.Descr.«fetch_domain/1»; exact run m hm, fun x => ?_⟩
  rw [s]
  simp only [fd.none.2, false_or, List.mem_map, semP, G]
  constructor
  · rintro ⟨_, ⟨p, mp, rfl⟩, q, mq, e, h⟩
    exact ⟨_, ⟨q, mq, rfl⟩, h⟩
  · rintro ⟨_, ⟨p, mp, rfl⟩, h⟩
    exact ⟨_, ⟨p, mp, rfl⟩, p, mp, rfl, h⟩

/-- `fun_apply_static/2` applies the positive arrows to nonempty arguments. -/
theorem apply_static_sem (fe : FunElem E den K seen) (n : Nat) (args : List Term) (hargs : ∀ a ∈ args, E a)
    (ne : ∀ a ∈ args, ∃ v, den a v) (len : args.length = n) (P : List (Term × List Term × Term)) (hP : PosOk E n P) :
    ∃ r, E r ∧ (∀ m, K + 1 ≤ m →
      Elixir.Module.Types.Descr.«fun_apply_static/3» (D m) (Term.list args) (Term.list [encP P]) seen = .ok r) ∧
      ∀ v, den r v ↔ FunSem.App (FunSem.InDomR (args.map den)) (fun _ => True) (semP den P) v := by
  let G : Term → V → Prop := fun t v => t = encP P ∧ FunSem.App (FunSem.InDomR (args.map den)) (fun _ => True) (semP den P) v
  have prod : ∀ x, ProdSem den [args] x ↔ FunSem.InDomR (args.map den) x := fun x => by simp [ProdSem]
  obtain ⟨r, hr, run, s⟩ := foldl_or (K + 1) "Elixir.Module.Types.Descr" "-fun_apply_static/3-fun-0-"
    #[Term.list args, seen] E den G [encP P] (by
      intro t mt a ha
      rw [List.mem_singleton.mp mt]
      obtain ⟨r, hr, run, s⟩ := aux_apply_sem fe n P hP a (.atom "term") [args] ha fe.term.1
        (fun p mp => by
          rw [List.mem_singleton.mp mp]
          exact ⟨len, fun e me => ⟨hargs e me, ne e me⟩⟩) (by simp)
      refine ⟨r, hr, fun m hm => ?_, fun v => ?_⟩
      · obtain ⟨m', rfl, hm'⟩ := succ_of_le hm
        rw [Erlang.program.«Elixir.Module.Types.Descr:-fun_apply_static/3-fun-0-/2».pure]
        simpa [Elixir.Module.Types.Descr.«-fun_apply_static/3-fun-0-/4»] using run m' hm'
      · rw [s, app_congr_I prod, app_congr_r _ (fun v => iff_true_intro (fe.term.2 v))]
        simp [G]) (.map []) fe.none.1
  refine ⟨r, hr, fun m hm => by unfold Elixir.Module.Types.Descr.«fun_apply_static/3»; simpa using run m hm,
    fun v => ?_⟩
  rw [s]
  simp [fe.none.2, G]

/-- `apply_disjoint/2` unites the returns of the positive arrows whose domain meets the arguments. -/
theorem apply_disjoint_sem (fe : FunElem E den K seen) (fd : FunDom Dm E den dden K seen Args) (n : Nat) (args : List Term)
    (hargs : ∀ a ∈ args, E a) (P : List (Term × List Term × Term)) (hP : PosOk E n P)
    (hargsA : Args args := by trivial) (hA : ∀ p ∈ P, Args p.2.1 := by intros; trivial) :
    ∃ r, E r ∧ (∀ m, K + 1 ≤ m →
      Elixir.Module.Types.Descr.«apply_disjoint/3» (D m) (Term.list args) (encP P) seen = .ok r) ∧
      ∀ v, den r v ↔ ∃ p ∈ semP den P, (∃ x, FunSem.InDomR (args.map den) x ∧ FunSem.InDomR p.1 x) ∧ p.2 v := by
  obtain ⟨dom, hdom, rdom, sdom⟩ := fd.dom args hargsA hargs
  let G : Term → V → Prop := fun t v => ∃ p ∈ P, t = .tuple #[p.1, Term.list p.2.1, p.2.2] ∧
    (∃ x, FunSem.InDomR (args.map den) x ∧ FunSem.InDomR (p.2.1.map den) x) ∧ den p.2.2 v
  have G_enc : ∀ p ∈ P, ∀ v, G (.tuple #[p.1, Term.list p.2.1, p.2.2]) v ↔
      (∃ x, FunSem.InDomR (args.map den) x ∧ FunSem.InDomR (p.2.1.map den) x) ∧ den p.2.2 v := by
    intro p mp v
    constructor
    · rintro ⟨q, mq, e, h⟩
      obtain ⟨-, el, er⟩ := enc_inj e
      rw [el, er]; exact h
    · exact fun h => ⟨p, mp, rfl, h⟩
  obtain ⟨r, hr, run, s⟩ := foldl_or (K + 1) "Elixir.Module.Types.Descr" "-apply_disjoint/3-fun-0-" #[seen, dom] E den G
    (P.map fun p => .tuple #[p.1, Term.list p.2.1, p.2.2]) (by
      intro t mt a ha
      obtain ⟨p, mp, rfl⟩ := List.mem_map.mp mt
      obtain ⟨hargs', hret', -⟩ := hP p mp
      obtain ⟨dom', hdom', rdom', sdom'⟩ := fd.dom p.2.1 (hA p mp) hargs'
      obtain ⟨i, hi, ri, si⟩ := fd.inter hdom' hdom
      have ei := fd.emptySeen hi
      obtain ⟨u, hu, ru, su⟩ := fe.union ha hret'
      by_cases meet : ∃ x, FunSem.InDomR (args.map den) x ∧ FunSem.InDomR (p.2.1.map den) x
      · have hb : bp (∀ x, ¬dden i x) = Bool.false := bp_false.mpr fun h => by
          obtain ⟨x, h₁, h₂⟩ := meet
          exact h x ((si x).mpr ⟨(sdom' x).mpr h₂, (sdom x).mpr h₁⟩)
        refine ⟨u, hu, fun m hm => ?_, fun v => ?_⟩
        · obtain ⟨m', rfl, hm'⟩ := succ_of_le hm
          rw [Erlang.program.«Elixir.Module.Types.Descr:-apply_disjoint/3-fun-0-/2».pure]
          simp [Elixir.Module.Types.Descr.«-apply_disjoint/3-fun-0-/4», rdom', ri m' hm', ei m' hm', hb,
            isMember, ru m' hm']
        · rw [su, G_enc p mp]
          exact or_congr Iff.rfl ⟨fun h => ⟨meet, h⟩, fun h => h.2⟩
      · have hb : bp (∀ x, ¬dden i x) = Bool.true := bp_true.mpr fun x hx => by
          rw [si, sdom, sdom'] at hx
          exact meet ⟨x, hx.2, hx.1⟩
        refine ⟨a, ha, fun m hm => ?_, fun v => ?_⟩
        · obtain ⟨m', rfl, hm'⟩ := succ_of_le hm
          rw [Erlang.program.«Elixir.Module.Types.Descr:-apply_disjoint/3-fun-0-/2».pure]
          simp [Elixir.Module.Types.Descr.«-apply_disjoint/3-fun-0-/4», rdom', ri m' hm', ei m' hm', hb,
            isMember]
        · rw [G_enc p mp]
          exact ⟨Or.inl, fun h => h.elim id fun h => absurd h.1 meet⟩) (.map []) fe.none.1
  refine ⟨r, hr, fun m hm => by
    unfold Elixir.Module.Types.Descr.«apply_disjoint/3»; simp [rdom, encP, run m hm], fun v => ?_⟩
  rw [s]
  simp only [fe.none.2, false_or, List.mem_map, semP]
  constructor
  · rintro ⟨_, ⟨p, mp, rfl⟩, h⟩
    exact ⟨_, ⟨p, mp, rfl⟩, (G_enc p mp v).mp h⟩
  · rintro ⟨_, ⟨p, mp, rfl⟩, h⟩
    exact ⟨_, ⟨p, mp, rfl⟩, (G_enc p mp v).mpr h⟩

/-- Arguments with no row are covered by the domains of the positive arrows. -/
theorem noRow_cover (P : List (FunSem.Arrow V)) (t : List (V → Prop)) (s : V → Prop)
    (h : FunSem.NoRow (t.map (false, ·)) (false, fun v => ¬s v) P) :
    ∀ x, FunSem.InDomR t x → ∃ p ∈ P, FunSem.InDomR p.1 x := by
  intro x hx
  apply Classical.byContradiction
  intro hn
  refine h (x.map some) none ((FunSem.inDom_args t _).mp ((FunSem.inDom_real t x).mpr hx)) rfl fun p mp hd => ?_
  exact absurd ⟨p, mp, (FunSem.inDom_real p.1 x).mp hd⟩ hn

/-- Arguments in disjoint domains, position by position. -/
def DisjDom (a b : FunSem.Arrow V) : Prop := ∀ x, FunSem.InDomR a.1 x → FunSem.InDomR b.1 x → False

theorem disjoint_args_sem (fe : FunElem E den K seen) : ∀ (l₁ l₂ : List Term), (∀ a ∈ l₁, E a) → (∀ a ∈ l₂, E a) →
    l₁.length = l₂.length → ∃ b : Bool,
      (∀ m, K ≤ m → Elixir.Module.Types.Descr.«disjoint_arguments?/3» (D m) (Term.list l₁) (Term.list l₂) seen =
        .ok (boolAtom b)) ∧
      (b = Bool.true → ∀ x, FunSem.InDomR (l₁.map den) x → FunSem.InDomR (l₂.map den) x → False)
  | [], [], _, _, _ => ⟨Bool.false, fun m _ => by
      unfold Elixir.Module.Types.Descr.«disjoint_arguments?/3»; simp, by simp⟩
  | a :: l₁, b :: l₂, h₁, h₂, len => by
    obtain ⟨d, hd, sd⟩ := fe.sdisj (h₁ a List.mem_cons_self) (h₂ b List.mem_cons_self)
    obtain ⟨r, hr, sr⟩ := disjoint_args_sem fe l₁ l₂ (fun x m => h₁ x (List.mem_cons_of_mem _ m))
      (fun x m => h₂ x (List.mem_cons_of_mem _ m)) (by simpa using len)
    refine ⟨d || r, fun m hm => ?_, fun hb x hx hy => ?_⟩
    · unfold Elixir.Module.Types.Descr.«disjoint_arguments?/3»
      rw [hd m hm, hr m hm]
      cases d <;> cases r <;> simp [Lynx.Except.orElse, boolAtom]
    · cases x with
      | nil => exact hx.elim
      | cons v x =>
        obtain ⟨hv₁, hx₁⟩ := hx
        obtain ⟨hv₂, hx₂⟩ := hy
        rcases Bool.or_eq_true _ _ |>.mp hb with h | h
        · exact sd h v hv₁ hv₂
        · exact sr h x hx₁ hx₂
  | [], _ :: _, _, _, len => by simp at len
  | _ :: _, [], _, _, len => by simp at len

theorem all_disjoint_sem (fe : FunElem E den K seen) (n : Nat) : ∀ P : List (Term × List Term × Term), PosOk E n P →
    ∃ b : Bool, (∀ m, K + 1 ≤ m →
      Elixir.Module.Types.Descr.«all_disjoint_arguments?/2» (D m) (encP P) seen = .ok (boolAtom b)) ∧
      (b = Bool.true → List.Pairwise DisjDom (semP den P))
  | [], _ => ⟨Bool.true, fun m _ => by
      unfold Elixir.Module.Types.Descr.«all_disjoint_arguments?/2»; simp [encP, Term.list], fun _ => by simp [semP]⟩
  | p :: rest, hP => by
    obtain ⟨hargs, -, plen⟩ := hP p List.mem_cons_self
    have hrest : PosOk E n rest := fun q mq => hP q (List.mem_cons_of_mem _ mq)
    obtain ⟨b₂, r₂, s₂⟩ := all_disjoint_sem fe n rest hrest
    let res : Term → Bool := fun t => bp (∃ q ∈ rest, t = .tuple #[q.1, Term.list q.2.1, q.2.2] ∧
      ∃ b : Bool, b = Bool.true ∧ ∀ m, K ≤ m → Elixir.Module.Types.Descr.«disjoint_arguments?/3» (D m)
        (Term.list p.2.1) (Term.list q.2.1) seen = .ok (boolAtom b))
    have each : ∀ q ∈ rest, ∃ b : Bool, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«disjoint_arguments?/3» (D m)
        (Term.list p.2.1) (Term.list q.2.1) seen = .ok (boolAtom b)) ∧ res (.tuple #[q.1, Term.list q.2.1, q.2.2]) = b ∧
        (b = Bool.true → DisjDom (p.2.1.map den, den p.2.2) (q.2.1.map den, den q.2.2)) := by
      intro q mq
      obtain ⟨hargs', -, qlen⟩ := hrest q mq
      obtain ⟨b, hb, sb⟩ := disjoint_args_sem fe p.2.1 q.2.1 hargs hargs' (by omega)
      refine ⟨b, hb, ?_, fun h x hx hy => sb h x hx hy⟩
      cases b
      · refine bp_false.mpr fun ⟨q', mq', e, b', hb', run⟩ => ?_
        obtain ⟨-, el, -⟩ := enc_inj e
        rw [← el] at run
        have := (run K (Nat.le_refl _)).symm.trans (hb K (Nat.le_refl _))
        subst hb'
        simp [boolAtom] at this
      · exact bp_true.mpr ⟨q, mq, rfl, Bool.true, rfl, hb⟩
    let b₁ := (rest.map fun q => Term.tuple #[q.1, Term.list q.2.1, q.2.2]).all res
    refine ⟨b₁ && b₂, fun m hm => ?_, fun hb => ?_⟩
    · obtain ⟨m', rfl, hm'⟩ := succ_of_le hm
      have run₁ := all_list (D (m' + 1)) "Elixir.Module.Types.Descr" "-all_disjoint_arguments?/2-fun-0-"
        #[seen, Term.list p.2.1] res (rest.map fun q => Term.tuple #[q.1, Term.list q.2.1, q.2.2]) (by
          intro t mt
          obtain ⟨q, mq, rfl⟩ := List.mem_map.mp mt
          obtain ⟨b, hb, rb, -⟩ := each q mq
          rw [Erlang.program.«Elixir.Module.Types.Descr:-all_disjoint_arguments?/2-fun-0-/1».pure, rb]
          simp only [Elixir.Module.Types.Descr.«-all_disjoint_arguments?/2-fun-0-/3»]
          exact hb m' hm')
      unfold Elixir.Module.Types.Descr.«all_disjoint_arguments?/2»
      simp only [encP, List.map_cons, Term.list] at run₁ r₂ ⊢
      simp only [pure_bind, run₁, r₂ (m' + 1) hm, andAlso_bool]; rfl
    · obtain ⟨h₁, h₂⟩ := Bool.and_eq_true _ _ |>.mp hb
      simp only [semP, List.map_cons, List.pairwise_cons]
      refine ⟨fun a ma => ?_, s₂ h₂⟩
      obtain ⟨q, mq, rfl⟩ := List.mem_map.mp ma
      obtain ⟨b, -, rb, sb⟩ := each q mq
      have : res (.tuple #[q.1, Term.list q.2.1, q.2.2]) = Bool.true :=
        List.all_eq_true.mp h₁ _ (List.mem_map.mpr ⟨q, mq, rfl⟩)
      rw [rb] at this
      exact sb this

theorem nonempty_args_sem (fe : FunElem E den K seen) (args : List Term) (hargs : ∀ a ∈ args, E a)
    (name : String) (lam : ∀ d a, (D (d + 1)).pure (.function false "Elixir.Module.Types.Descr" name 1 #[seen]) #[a] =
      (do let e ← Elixir.Module.Types.Descr.«empty_seen?/2» (D d) a seen; Erlang.erlang.«not/1» e))
    {m : Nat} (hm : K + 1 ≤ m) :
    Erlang.lists.«all/2» (D m) (.function false "Elixir.Module.Types.Descr" name 1 #[seen]) (Term.list args) =
      .ok (boolAtom (bp (∀ a ∈ args, ∃ v, den a v))) := by
  obtain ⟨m', rfl, hm'⟩ := succ_of_le hm
  have run := all_list (D (m' + 1)) "Elixir.Module.Types.Descr" name #[seen] (fun a => !isEmpty den a) args
    (fun a ma => by
      rw [lam, fe.phi.empty (hargs a ma) m' hm']
      cases isEmpty den a <;> rfl)
  rw [run]
  congr 2
  cases h : args.all (fun a => !isEmpty den a)
  · symm; refine bp_false.mpr fun hall => ?_
    obtain ⟨a, ma, ha⟩ := List.all_eq_false.mp h
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at ha
    obtain ⟨v, hv⟩ := hall a ma
    exact absurd hv ((isEmpty_iff den a).mp (by simpa using ha) v)
  · symm; refine bp_true.mpr fun a ma => ?_
    have := List.all_eq_true.mp h a ma
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
    apply Classical.byContradiction
    intro hn
    have : isEmpty den a = Bool.true := (isEmpty_iff den a).mpr fun v hv => hn ⟨v, hv⟩
    simp_all

/-- `disjoint_non_empty_domains?/3` takes a shortcut only when the arguments are not empty, and the disjoint one
only when the domains of the positive arrows are disjoint. -/
theorem domains_sem (fe : FunElem E den K seen) (n : Nat) (args : List Term) (hargs : ∀ a ∈ args, E a)
    (P : List (Term × List Term × Term)) (hP : PosOk E n P) :
    ∃ v, (∀ m, K + 2 ≤ m →
      Elixir.Module.Types.Descr.«disjoint_non_empty_domains?/3» (D m) (Term.list args) (encP P) seen = .ok v) ∧
      (v = .atom "nil" ∨ ((∀ a ∈ args, ∃ x, den a x) ∧
        (v = .atom "non_empty" ∨ (v = .atom "disjoint_non_empty" ∧ List.Pairwise DisjDom (semP den P))))) := by
  let a₁ := bp (∀ a ∈ args, ∃ v, den a v)
  have h₁ : ∀ m, K + 1 ≤ m → Erlang.lists.«all/2» (D m)
      (.function false "Elixir.Module.Types.Descr" "-disjoint_non_empty_domains?/3-fun-0-" 1 #[seen]) (Term.list args) =
      .ok (boolAtom a₁) := fun m hm => nonempty_args_sem fe args hargs _ (fun d a => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-disjoint_non_empty_domains?/3-fun-0-/1».pure]; rfl) hm
  obtain ⟨a₂, h₂⟩ := all_uni (K + 2) "Elixir.Module.Types.Descr" "-all_non_empty_arguments?/2-fun-1-" #[seen]
    (P.map fun p => .tuple #[p.1, Term.list p.2.1, p.2.2]) (fun t mt => by
      obtain ⟨p, mp, rfl⟩ := List.mem_map.mp mt
      obtain ⟨hargs', -, -⟩ := hP p mp
      refine ⟨bp (∀ a ∈ p.2.1, ∃ v, den a v), fun m hm => ?_⟩
      obtain ⟨m', rfl, hm'⟩ := succ_of_le hm
      dsimp only
      rw [Erlang.program.«Elixir.Module.Types.Descr:-all_non_empty_arguments?/2-fun-1-/1».pure]
      simp only [Elixir.Module.Types.Descr.«-all_non_empty_arguments?/2-fun-1-/2»]
      exact nonempty_args_sem fe p.2.1 hargs' _ (fun d a => by
        rw [Erlang.program.«Elixir.Module.Types.Descr:-all_non_empty_arguments?/2-fun-0-/1».pure]; rfl) (by omega))
  obtain ⟨dj, hdj, sdj⟩ := all_disjoint_sem fe n P hP
  refine ⟨if a₁ && a₂ then (if dj then .atom "disjoint_non_empty" else .atom "non_empty") else .atom "nil",
    fun m hm => ?_, ?_⟩
  · have e₁ := h₁ m (by omega)
    have e₂ := h₂ m hm
    have e₃ := hdj m (by omega)
    dsimp only at e₂
    unfold Elixir.Module.Types.Descr.«disjoint_non_empty_domains?/3»
    simp only [Elixir.Module.Types.Descr.«all_non_empty_arguments?/2», pure_bind, e₁, encP, e₂, andAlso_bool]
    simp only [encP] at e₃
    cases a₁ <;> cases a₂ <;> cases dj <;>
      simp [e₃, Lynx.Except.andAlso, Erlang.erlang.«/=/2», boolAtom]
  · by_cases ha : (a₁ && a₂) = Bool.true
    · have ne : ∀ a ∈ args, ∃ x, den a x := bp_true.mp (Bool.and_eq_true _ _ |>.mp ha).1
      rw [ite_eq_left ha]
      cases dj
      · exact Or.inr ⟨ne, Or.inl rfl⟩
      · exact Or.inr ⟨ne, Or.inr ⟨rfl, sdj rfl⟩⟩
    · have ha' : (a₁ && a₂) = Bool.false := by simpa using ha
      simp [ha']

/-- `phi_starter/4` decides whether the positive arrows are in the arrow from `args` to `ret`, when the domains of
the positive arrows cover the arguments: by `phi/5`, or by its shortcuts. -/
theorem phi_starter_sem (fe : FunElem E den K seen) (fd : FunDom Dm E den dden K seen Args) (n : Nat) (args : List Term)
    (hargs : ∀ a ∈ args, E a) (len : args.length = n) {ret : Term} (hret : E ret) (P : List (Term × List Term × Term))
    (hP : PosOk E n P) (hargsA : Args args := by trivial) (hA : ∀ p ∈ P, Args p.2.1 := by intros; trivial) :
    ∃ b : Bool, (∀ m, K + 2 ≤ m →
      Elixir.Module.Types.Descr.«phi_starter/4» (D m) (Term.list args) ret (encP P) seen = .ok (boolAtom b)) ∧
      ((∀ x, FunSem.InDomR (args.map den) x → ∃ p ∈ semP den P, FunSem.InDomR p.1 x) →
        (b = Bool.true ↔ FunSem.NoRow ((args.map den).map (Bool.false, ·)) (Bool.false, fun v => ¬den ret v) (semP den P))) := by
  obtain ⟨v, rv, hv⟩ := domains_sem fe n args hargs P hP
  have lP : ∀ p ∈ semP den P, p.1.length = ((args.map den).map (Bool.false, ·)).length := by
    intro p mp
    obtain ⟨q, mq, rfl⟩ := List.mem_map.mp mp
    simp [(hP q mq).2.2, len]
  rcases hv with rfl | ⟨ne, rfl | ⟨rfl, disj⟩⟩
  · obtain ⟨neg, hneg, rneg, sneg⟩ := fe.neg hret
    have margs : ∀ m, Erlang.lists.«map/2» (D m) (.function false "Elixir.Module.Types.Descr" "-phi_starter/4-fun-0-" 1 #[])
        (Term.list args) = .ok (encA (args.map fun x => (Bool.false, x))) := fun m => by
      have := map_list (D m) "Elixir.Module.Types.Descr" "-phi_starter/4-fun-0-" #[]
        (fun x => .tuple #[boolAtom Bool.false, x]) args fun x _ => by
          rw [Erlang.program.«Elixir.Module.Types.Descr:-phi_starter/4-fun-0-/1».pure]; rfl
      rw [this]; simp only [encA, List.map_map]; rfl
    obtain ⟨b, c, run, sb, -⟩ := phi_run fe.phi (m := K + 2) (by omega) P hP (args.map fun x => (Bool.false, x))
      (Bool.false, neg) (.map []) (by simpa using hargs) (by simpa using len) hneg (cacheOk_nil E den n)
    have dneg : den neg = fun v => ¬den ret v := funext fun v => propext (sneg v)
    have sem : FunSem.phiS (semA den (args.map fun x => (Bool.false, x))) (semR den (Bool.false, neg)) (semP den P) ↔
        FunSem.NoRow ((args.map den).map (Bool.false, ·)) (Bool.false, fun v => ¬den ret v) (semP den P) := by
      have e : semA den (args.map fun x => (Bool.false, x)) = (args.map den).map (Bool.false, ·) := by simp [semA]
      rw [e, semR, dneg]
      exact FunSem.phiS_iff _ _ _ lP
    refine ⟨b, fun m hm => ?_, fun _ => sb.trans sem⟩
    obtain ⟨b', c', run', sb', -⟩ := phi_run fe.phi (m := m) (by omega) P hP (args.map fun x => (Bool.false, x))
      (Bool.false, neg) (.map []) (by simpa using hargs) (by simpa using len) hneg (cacheOk_nil E den n)
    have bb : b' = b := by
      cases b <;> cases b' <;> simp_all
    subst bb
    unfold Elixir.Module.Types.Descr.«phi_starter/4»
    simp only [encR, boolAtom_false] at run'
    simp [rv m hm, margs, rneg m (by omega), run']
  · obtain ⟨w, hw⟩ := inDomR_exists (args.map den) fun t mt => by
      obtain ⟨a, ma, rfl⟩ := List.mem_map.mp mt; exact ne a ma
    obtain ⟨r, hr, ra, sr⟩ := apply_static_sem fe n args hargs ne len P hP
    refine ⟨bp (∀ v, den r v → den ret v), fun m hm => ?_, fun cover => ?_⟩
    · unfold Elixir.Module.Types.Descr.«phi_starter/4»
      simp [rv m hm, ra m (by omega), fe.ssub hr hret m (by omega)]
    · rw [bp_true, FunSem.noRow_app _ _ _ w hw cover]
      exact forall_congr' fun v => imp_congr_left (sr v)
  · obtain ⟨w, hw⟩ := inDomR_exists (args.map den) fun t mt => by
      obtain ⟨a, ma, rfl⟩ := List.mem_map.mp mt; exact ne a ma
    obtain ⟨r, hr, ra, sr⟩ := apply_disjoint_sem fe fd n args hargs P hP hargsA hA
    refine ⟨bp (∀ v, den r v → den ret v), fun m hm => ?_, fun cover => ?_⟩
    · unfold Elixir.Module.Types.Descr.«phi_starter/4»
      simp [rv m hm, ra m (by omega), fe.ssub hr hret m (by omega)]
    · have dj : ∀ i j (hi : i < (semP den P).length) (hj : j < (semP den P).length), i ≠ j →
          ∀ x, FunSem.InDomR (semP den P)[i].1 x → ¬FunSem.InDomR (semP den P)[j].1 x := by
        intro i j hi hj ne x h₁ h₂
        have pw := List.pairwise_iff_getElem.mp disj
        rcases Nat.lt_or_gt_of_ne ne with lt | lt
        · exact pw i j hi hj lt x h₁ h₂
        · exact pw j i hj hi lt x h₂ h₁
      rw [bp_true, FunSem.noRow_app _ _ _ w hw cover,
        FunSem.app_disjoint _ _ ⟨w, hw⟩ dj cover]
      constructor
      · intro h p mp hx v hv
        exact h v ((sr v).mpr ⟨p, mp, hx, hv⟩)
      · intro h v hv
        obtain ⟨p, mp, hx, hp⟩ := (sr v).mp hv
        exact h p mp hx v hp

/-- The negative arrows a line of positive arrows `P` is contained in, as `phi` sees them. -/
def NegIn (_n : Nat) (den : Term → V → Prop) (P : List (Term × List Term × Term)) (q : Term × List Term × Term) : Prop :=
  FunSem.NoRow ((q.2.1.map den).map (Bool.false, ·)) (Bool.false, fun v => ¬den q.2.2 v) (semP den P)

/-- Lines with positive arrows: the line is empty exactly when some negative arrow contains the positive ones. -/
theorem fun_line_pos_sem (fe : FunElem E den K seen) (fd : FunDom Dm E den dden K seen Args) (n : Nat)
    (P N : List (Term × List Term × Term)) (hP : PosOk E n P) (hN : PosOk E n N) (ne : P ≠ [])
    (hA : ∀ p ∈ P, Args p.2.1 := by intros; trivial) (hNA : ∀ q ∈ N, Args q.2.1 := by intros; trivial) :
    ∃ b : Bool, (∀ m, K + 3 ≤ m →
      Elixir.Module.Types.Descr.«fun_line_empty?/3» (D m) (encP P) (encP N) seen = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∃ q ∈ N, NegIn n den P q) := by
  obtain ⟨fdom, hfdom, rfdom, sfdom⟩ := fetch_domain_sem fd n P hP hA
  let res : Term → Bool := fun t => bp (∃ q ∈ N, t = .tuple #[q.1, Term.list q.2.1, q.2.2] ∧ NegIn n den P q)
  have each : ∀ q ∈ N, res (.tuple #[q.1, Term.list q.2.1, q.2.2]) = bp (NegIn n den P q) ∧ ∀ m, K + 2 ≤ m →
      (Elixir.Module.Types.Descr.«-fun_line_empty?/3-fun-1-/3» (D m) (encP P) seen
        (.tuple #[q.1, Term.list q.2.1, q.2.2])) = .ok (boolAtom (bp (NegIn n den P q))) := by
    intro q mq
    refine ⟨bp_congr ⟨fun ⟨q', mq', e, h⟩ => ?_, fun h => ⟨q, mq, rfl, h⟩⟩, fun m hm => ?_⟩
    · obtain ⟨-, el, er⟩ := enc_inj e
      simp only [NegIn] at h ⊢
      rw [el, er]; exact h
    obtain ⟨hargs, hret, len⟩ := hN q mq
    obtain ⟨dom, hdom, rdom, sdom⟩ := fd.dom q.2.1 (hNA q mq) hargs
    obtain ⟨b, rb, sb⟩ := phi_starter_sem fe fd n q.2.1 hargs len hret P hP (hNA q mq) hA
    have cover : bp (∀ x, dden dom x → dden fdom x) = Bool.true ↔
        ∀ x, FunSem.InDomR (q.2.1.map den) x → ∃ p ∈ semP den P, FunSem.InDomR p.1 x := by
      rw [bp_true]
      refine forall_congr' fun x => ?_
      rw [sdom, sfdom]
    simp only [Elixir.Module.Types.Descr.«-fun_line_empty?/3-fun-1-/3», rdom, rfdom m (by omega),
      fd.ssub hdom hfdom m (by omega), rb m hm, Lynx.Except.ok_bind, andAlso_bool]
    congr 2
    cases hcv : bp (∀ x, dden dom x → dden fdom x)
    · symm; refine bp_false.mpr fun h => ?_
      have := cover.mpr (noRow_cover _ _ _ h)
      rw [hcv] at this; cases this
    · have cv := cover.mp hcv
      cases hb : b
      · symm; exact bp_false.mpr fun h => by have := (sb cv).mpr h; rw [hb] at this; cases this
      · symm; exact bp_true.mpr ((sb cv).mp hb)
  have run : ∀ m, K + 3 ≤ m → Erlang.lists.«any/2» (D m)
      (.function false "Elixir.Module.Types.Descr" "-fun_line_empty?/3-fun-1-" 1 #[encP P, seen])
      (Term.list (N.map fun q => .tuple #[q.1, Term.list q.2.1, q.2.2])) =
      .ok (boolAtom ((N.map fun q => Term.tuple #[q.1, Term.list q.2.1, q.2.2]).any res)) := fun m hm => by
    obtain ⟨m', rfl, hm'⟩ := succ_of_le hm
    refine any_list _ _ _ _ res _ fun t mt => ?_
    obtain ⟨q, mq, rfl⟩ := List.mem_map.mp mt
    rw [Erlang.program.«Elixir.Module.Types.Descr:-fun_line_empty?/3-fun-1-/1».pure, (each q mq).2 m' hm',
      (each q mq).1]
  refine ⟨(N.map fun q => Term.tuple #[q.1, Term.list q.2.1, q.2.2]).any res, fun m hm => ?_, ?_⟩
  · obtain ⟨p, rest, rfl⟩ := List.exists_cons_of_ne_nil ne
    rw [Elixir.Module.Types.Descr.«fun_line_empty?/3».eq_def]
    have r := run m hm
    simp only [encP, List.map_cons, Term.list] at r ⊢
    simp only [pure_bind]
    exact r
  · rw [List.any_eq_true]
    constructor
    · rintro ⟨t, mt, ht⟩
      obtain ⟨q, mq, rfl⟩ := List.mem_map.mp mt
      rw [(each q mq).1, bp_true] at ht
      exact ⟨q, mq, ht⟩
    · rintro ⟨q, mq, h⟩
      exact ⟨_, List.mem_map.mpr ⟨q, mq, rfl⟩, by rw [(each q mq).1, bp_true]; exact h⟩

theorem lineEmpty_negIn (n : Nat) (P N : List (Term × List Term × Term)) (hP : PosOk E n P) (hN : PosOk E n N)
    (ne : P ≠ []) : FunSem.LineEmpty n (semP den P) (semP den N) ↔ ∃ q ∈ N, NegIn n den P q := by
  have lP : ∀ p ∈ semP den P, p.1.length = n := by
    intro p mp
    obtain ⟨q, mq, rfl⟩ := List.mem_map.mp mp
    simp [(hP q mq).2.2]
  rw [FunSem.lineEmpty_iff]
  constructor
  · rintro ⟨q', mq', h⟩
    obtain ⟨q, mq, rfl⟩ := List.mem_map.mp mq'
    have lt : (q.2.1.map den).length = n := by simp [(hN q mq).2.2]
    refine ⟨q, mq, ?_⟩
    have := (FunSem.neg_iff_phi n _ (by simpa [semP] using ne) lP _ _ lt).mp h
    exact (FunSem.phiS_iff _ _ _ (fun p mp => by rw [lP p mp]; simp [(hN q mq).2.2])).mp this
  · rintro ⟨q, mq, h⟩
    have lt : (q.2.1.map den).length = n := by simp [(hN q mq).2.2]
    refine ⟨_, List.mem_map.mpr ⟨q, mq, rfl⟩, ?_⟩
    refine (FunSem.neg_iff_phi n _ (by simpa [semP] using ne) lP _ _ lt).mpr ?_
    exact (FunSem.phiS_iff _ _ _ (fun p mp => by rw [lP p mp]; simp [(hN q mq).2.2])).mpr h

/-- `fun_line_empty?/3` decides whether a line of arrows of arity `n` is empty, from call depth `K + 3`. -/
theorem fun_line_sem (fe : FunElem E den K seen) (fd : FunDom Dm E den dden K seen Args) (n : Nat)
    (P N : List (Term × List Term × Term)) (hP : PosOk E n P) (hN : PosOk E n N)
    (hA : ∀ p ∈ P, Args p.2.1 := by intros; trivial) (hNA : ∀ q ∈ N, Args q.2.1 := by intros; trivial)
    (hTA : ∀ q ∈ N, Args (q.2.1.map fun _ => .map []) := by intros; trivial) :
    ∃ b : Bool, (∀ m, K + 3 ≤ m →
      Elixir.Module.Types.Descr.«fun_line_empty?/3» (D m) (encP P) (encP N) seen = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ FunSem.LineEmpty n (semP den P) (semP den N)) := by
  by_cases ne : P ≠ []
  · obtain ⟨b, rb, sb⟩ := fun_line_pos_sem fe fd n P N hP hN ne hA hNA
    exact ⟨b, rb, sb.trans (lineEmpty_negIn n P N hP hN ne).symm⟩
  simp only [ne_eq, Decidable.not_not] at ne
  subst ne
  cases N with
  | nil =>
    refine ⟨Bool.false, fun m _ => ?_, ?_⟩
    · rw [Elixir.Module.Types.Descr.«fun_line_empty?/3».eq_def]; simp [encP, Term.list]
    · simp only [semP, List.map_nil]
      exact ⟨fun h => (by cases h), fun h => absurd h (FunSem.lineEmpty_nil n)⟩
  | cons q qs =>
    obtain ⟨hargs, -, len⟩ := hN q List.mem_cons_self
    obtain ⟨kt, leaf⟩ := leaf_fun (q.2.1.map fun _ => .map [])
    let top : Term × List Term × Term := (.integer kt, q.2.1.map fun _ => .map [], .atom "term")
    have hT : PosOk E n [top] := fun t mt => by
      rw [List.mem_singleton.mp mt]
      exact ⟨fun a ma => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ma; exact fe.none.1, fe.term.1, by simp [top, len]⟩
    obtain ⟨b, rb, sb⟩ := fun_line_pos_sem fe fd n [top] (q :: qs) hT hN (by simp)
      (fun p mp => by rw [List.mem_singleton.mp mp]; exact hTA q List.mem_cons_self) hNA
    have margs : ∀ m, Erlang.lists.«map/2» (D m) (.function false "Elixir.Module.Types.Descr" "-fun_line_empty?/3-fun-0-" 1 #[])
        (Term.list q.2.1) = .ok (Term.list (q.2.1.map fun _ => .map [])) := fun m =>
      map_list (D m) _ _ _ _ _ fun x _ => by
        rw [Erlang.program.«Elixir.Module.Types.Descr:-fun_line_empty?/3-fun-0-/1».pure]; rfl
    have semT : semP den [top] = [FunSem.top n] := by
      simp only [semP, List.map_cons, List.map_nil, List.map_map, FunSem.top, top]
      have e₁ : (den ∘ fun _ : Term => Term.map []) = fun _ => fun _ => False :=
        funext fun _ => funext fun v => propext (iff_false_intro (fe.none.2 v))
      have e₂ : den (.atom "term") = fun _ => True := funext fun v => propext (iff_true_intro (fe.term.2 v))
      rw [e₁, e₂, List.map_const', len]
    refine ⟨b, fun m hm => ?_, ?_⟩
    · have r := rb m hm
      rw [Elixir.Module.Types.Descr.«fun_line_empty?/3».eq_def]
      simp only [encP, List.map_cons, List.map_nil, Term.list, top] at r ⊢
      simp [margs, leaf]
      exact r
    · rw [sb, ← lineEmpty_negIn n [top] (q :: qs) hT hN (by simp), semT]
      simp only [semP, List.map_nil]
      exact (FunSem.lineEmpty_top n _).symm

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Function types hold function values: the valuation of arrows a function induces, and the emptiness of a BDD of
arrows of one arity. -/

section
variable {V : Type} {E : Term → Prop} {den : Term → V → Prop}

/-- The valuation of function literals that a function `g` induces, up to comparison: a literal holds when every
row of `g` is one its arrow allows. -/
noncomputable def valF (E : Term → Prop) (den : Term → V → Prop) (g : List (FunSem.Row V)) (t : Term) : Bool :=
  bp (∃ (k : Term) (args : List Term) (ret : Term), Term.compare (Term.fuel t (.tuple #[k, Term.list args, ret])) t (.tuple #[k, Term.list args, ret]) = .eq ∧
    (∀ a ∈ args, E a) ∧ E ret ∧ ∀ r ∈ g, FunSem.Allows (args.map den, den ret) r)

theorem valF_resp (g : List (FunSem.Row V)) : Resp (valF E den g) := by
  intro a b h
  simp only [valF]
  congr 1
  apply propext
  constructor
  · rintro ⟨k, args, ret, e, rest⟩; exact ⟨k, args, ret, Lynx.Term.compare_eq_trans (Lynx.Term.compare_eq_symm h) e, rest⟩
  · rintro ⟨k, args, ret, e, rest⟩; exact ⟨k, args, ret, Lynx.Term.compare_eq_trans h e, rest⟩

theorem valF_iff (cg : DenCongr E den) (g : List (FunSem.Row V)) {k : Term} {args : List Term} {ret : Term}
    (hargs : ∀ a ∈ args, E a) (hret : E ret) :
    valF E den g (.tuple #[k, Term.list args, ret]) = Bool.true ↔ ∀ r ∈ g, FunSem.Allows (args.map den, den ret) r := by
  simp only [valF, bp_true]
  constructor
  · rintro ⟨k', args', ret', e, hargs', hret', h⟩
    obtain ⟨b₀, b₁, b₂, eq, -, e₁, e₂⟩ := tuple3_cmp e
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at eq
    obtain ⟨-, rfl, rfl, -⟩ := eq
    rw [map_den_f2 cg hargs hargs' (list_cmp _ _ e₁), cg hret hret' e₂]
    exact h
  · exact fun h => ⟨k, args, ret, compare_self _, hargs, hret, h⟩

/-- Literals of arity `n` as `phi/5` and the line checks take them. -/
theorem lits_enc {n : Nat} : ∀ (pos : List Term), (∀ t ∈ pos, FunLit E n t) →
    ∃ P : List (Term × List Term × Term), pos = P.map (fun p => .tuple #[p.1, Term.list p.2.1, p.2.2]) ∧ PosOk E n P
  | [], _ => ⟨[], rfl, by simp [PosOk]⟩
  | t :: pos, h => by
    obtain ⟨k, args, ret, rfl, len, hargs, hret⟩ := h t List.mem_cons_self
    obtain ⟨P, rfl, hP⟩ := lits_enc pos fun u mu => h u (List.mem_cons_of_mem _ mu)
    refine ⟨(.integer k, args, ret) :: P, rfl, fun p mp => ?_⟩
    rcases List.mem_cons.mp mp with rfl | mp
    · exact ⟨hargs, hret, by simp only; omega⟩
    · exact hP p mp

/-- A function satisfies a line exactly when the positive arrows allow its rows and no negative arrow does. -/
theorem lineSat_valF (cg : DenCongr E den) (g : List (FunSem.Row V)) {n : Nat} (P N : List (Term × List Term × Term))
    (hP : PosOk E n P) (hN : PosOk E n N) :
    LineSat (valF E den g) (.tuple #[encP P, encP N]) ↔
      (∀ p ∈ semP den P, ∀ r ∈ g, FunSem.Allows p r) ∧ ∀ q ∈ semP den N, ¬∀ r ∈ g, FunSem.Allows q r := by
  constructor
  · rintro ⟨pos, negs, e, hp, hn⟩
    obtain ⟨el, er⟩ := line_inj e
    subst el; subst er
    refine ⟨fun p mp => ?_, fun q mq => ?_⟩
    · obtain ⟨p', mp', rfl⟩ := List.mem_map.mp mp
      exact (valF_iff cg g (hP p' mp').1 (hP p' mp').2.1).mp (hp _ (List.mem_map.mpr ⟨p', mp', rfl⟩))
    · obtain ⟨q', mq', rfl⟩ := List.mem_map.mp mq
      intro h
      have := hn _ (List.mem_map.mpr ⟨q', mq', rfl⟩)
      rw [(valF_iff cg g (hN q' mq').1 (hN q' mq').2.1).mpr h] at this
      cases this
  · rintro ⟨hp, hn⟩
    refine ⟨_, _, rfl, fun t mt => ?_, fun t mt => ?_⟩
    · obtain ⟨p, mp, rfl⟩ := List.mem_map.mp mt
      exact (valF_iff cg g (hP p mp).1 (hP p mp).2.1).mpr (hp _ (List.mem_map.mpr ⟨p, mp, rfl⟩))
    · obtain ⟨q, mq, rfl⟩ := List.mem_map.mp mt
      cases h : valF E den g (.tuple #[q.1, Term.list q.2.1, q.2.2])
      · rfl
      · exact absurd ((valF_iff cg g (hN q mq).1 (hN q mq).2.1).mp h) (hn _ (List.mem_map.mpr ⟨q, mq, rfl⟩))

/-- Lines of literals `L` of arity `n`, as `phi/5` and the line checks take them. -/
theorem lines_enc {n : Nat} {L : Term → Prop} (hL : ∀ t, L t → FunLit E n t) : ∀ (lines : List Term),
    (∀ l ∈ lines, LineOk L l) → ∃ ls : List (List (Term × List Term × Term) × List (Term × List Term × Term)),
      lines = ls.map (fun l => .tuple #[encP l.1, encP l.2]) ∧
      ∀ l ∈ ls, PosOk E n l.1 ∧ PosOk E n l.2 ∧ (∀ p ∈ l.1, L (.tuple #[p.1, Term.list p.2.1, p.2.2])) ∧
        ∀ p ∈ l.2, L (.tuple #[p.1, Term.list p.2.1, p.2.2])
  | [], _ => ⟨[], rfl, by simp⟩
  | l :: lines, h => by
    obtain ⟨pos, negs, rfl, hp, hn⟩ := h l List.mem_cons_self
    obtain ⟨P, rfl, hP⟩ := lits_enc (E := E) pos fun t mt => hL t (hp t mt)
    obtain ⟨N, rfl, hN⟩ := lits_enc (E := E) negs fun t mt => hL t (hn t mt)
    obtain ⟨ls, rfl, hls⟩ := lines_enc hL lines fun l ml => h l (List.mem_cons_of_mem _ ml)
    refine ⟨(P, N) :: ls, rfl, fun l ml => ?_⟩
    rcases List.mem_cons.mp ml with rfl | ml
    · exact ⟨hP, hN, fun p mp => hp _ (List.mem_map.mpr ⟨p, mp, rfl⟩),
        fun p mp => hn _ (List.mem_map.mpr ⟨p, mp, rfl⟩)⟩
    · exact hls l ml

/-- A BDD of arrows of arity `n` holds no function of arity `n` exactly when each of its lines is empty. -/
theorem bdd_empty_lines (cg : DenCongr E den) {n : Nat} {L : Term → Prop} (hL : ∀ t, L t → FunLit E n t) {b : Term}
    (wb : Bdd L b) :
    ∃ ls : List (List (Term × List Term × Term) × List (Term × List Term × Term)),
      Elixir.Module.Types.Descr.«bdd_to_dnf/4» (Term.list []) (Term.list []) (Term.list []) b =
        .ok (Term.list (ls.map (fun l => .tuple #[encP l.1, encP l.2]))) ∧
      (∀ l ∈ ls, PosOk E n l.1 ∧ PosOk E n l.2 ∧ (∀ p ∈ l.1, L (.tuple #[p.1, Term.list p.2.1, p.2.2])) ∧
        ∀ p ∈ l.2, L (.tuple #[p.1, Term.list p.2.1, p.2.2])) ∧
      ((∀ g : List (FunSem.Row V), (∀ r ∈ g, FunSem.ValidRow n r) → eval (valF E den g) b = Bool.false) ↔
        ∀ l ∈ ls, FunSem.LineEmpty n (semP den l.1) (semP den l.2)) := by
  obtain ⟨lines, run, hlines⟩ := dnf_lines wb L (fun _ h => h) [] [] [] (by simp) (by simp) (by simp)
  obtain ⟨ls, rfl, hls⟩ := lines_enc (E := E) hL lines hlines
  obtain ⟨lines₁, run₁, sat⟩ := dnf_sat wb [] [] []
  obtain ⟨lines₂, run₂, -, cover⟩ := nl_dnf_cover wb [] [] []
  rw [run] at run₁ run₂
  have e₁ := list_inj (Except.ok.inj run₁)
  have e₂ := list_inj (Except.ok.inj run₂)
  rw [← e₁] at sat
  rw [← e₂] at cover
  refine ⟨ls, run, hls, ⟨fun h l ml g vg allP => ?_, fun h g vg => ?_⟩⟩
  · apply Classical.byContradiction
    intro hn
    simp only [not_exists, not_and] at hn
    have ls₁ : LineSat (valF E den g) (.tuple #[encP l.1, encP l.2]) :=
      (lineSat_valF cg g l.1 l.2 (hls l ml).1 (hls l ml).2.1).mpr ⟨allP, fun q mq hq => hn q mq hq⟩
    rcases sat _ (List.mem_map.mpr ⟨l, ml, rfl⟩) with m | sat
    · simp at m
    · have := (sat _ ls₁).2.2
      rw [h g vg] at this; cases this
  · cases he : eval (valF E den g) b
    · rfl
    · obtain ⟨t, mt, lt⟩ := cover _ (by simp) (by simp) he
      obtain ⟨l, ml, rfl⟩ := List.mem_map.mp mt
      obtain ⟨allP, noN⟩ := (lineSat_valF cg g l.1 l.2 (hls l ml).1 (hls l ml).2.1).mp lt
      obtain ⟨q, mq, hq⟩ := h l ml g vg allP
      exact absurd hq (noN q mq)

theorem encP_inj : ∀ {P P' : List (Term × List Term × Term)}, encP P = encP P' → P = P'
  | [], [], _ => rfl
  | p :: P, p' :: P', h => by
    simp only [encP, List.map_cons, Term.list, Term.cons.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    obtain ⟨e₁, e₂, e₃⟩ := enc_inj h₁
    rw [encP_inj (P := P) (P' := P') h₂]
    obtain ⟨a, b, c⟩ := p
    obtain ⟨a', b', c'⟩ := p'
    simp_all
  | [], _ :: _, h => by simp [encP, Term.list] at h
  | _ :: _, [], h => by simp [encP, Term.list] at h

theorem lookup_entry {R : List (Term × Term)} {q b : Term} (h : mapLookup R q = some b) :
    ∃ e ∈ mapEntries R, compareExact (fuel q e.1) q e.1 = .eq ∧ e.2 = b := by
  rw [← mapLookup_mapEntries] at h
  simp only [mapLookup, Option.map_eq_some_iff, equalExact_eq_decide] at h
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e, List.mem_of_find?_eq_some he, by simpa using List.find?_some he, rfl⟩

/-- `fun_empty?/2` on a union of arities: no function of any arity is in it, when the seen set does not hold its
BDDs and the lines of each BDD are decided under the seen set with that BDD, from call depth `K`. -/
theorem fun_union_sem (cg : DenCongr E den) {K : Nat} (R S : List (Term × Term)) (L : Term → Nat → Term → Prop)
    (hL : ∀ b n t, L b n t → FunLit E n t)
    (hR : ∀ e ∈ mapEntries R, ∃ n : Nat, e.1 = .integer n ∧ Bdd (L e.2 n) e.2)
    (fresh : ∀ e ∈ mapEntries R, S.any (fun s => decide (Term.compareExact (Term.fuel (.cons e.1 e.2) s.1) (.cons e.1 e.2) s.1 = .eq)) = Bool.false)
    (lines : ∀ e ∈ mapEntries R, ∀ n : Nat, e.1 = .integer n → ∀ P N, PosOk E n P → PosOk E n N →
      (∀ p ∈ P, L e.2 n (.tuple #[p.1, Term.list p.2.1, p.2.2])) →
      (∀ p ∈ N, L e.2 n (.tuple #[p.1, Term.list p.2.1, p.2.2])) →
      ∃ b : Bool, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«fun_line_empty?/3» (D m) (encP P) (encP N)
        (.map (S ++ [(.cons e.1 e.2, .atom "true")])) = .ok (boolAtom b)) ∧
        (b = Bool.true ↔ FunSem.LineEmpty n (semP den P) (semP den N))) :
    ∃ b : Bool, (∀ m, K + 2 ≤ m →
      Elixir.Module.Types.Descr.«fun_empty?/2» (D m) (.tuple #[.atom "union", .map R]) (.map S) = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ (n : Nat) (g : List (FunSem.Row V)), (∀ r ∈ g, FunSem.ValidRow n r) →
        evalR R (.integer n) (valF E den g) = Bool.false) := by
  -- What each entry answers.
  let ES : Term × Term → Prop := fun e => ∀ (n : Nat), e.1 = .integer n → ∀ g : List (FunSem.Row V),
    (∀ r ∈ g, FunSem.ValidRow n r) → eval (valF E den g) e.2 = Bool.false
  let res : Term → Bool := fun t => bp (∃ e ∈ mapEntries R, t = .tuple #[e.1, e.2] ∧ ES e)
  have each : ∀ e ∈ mapEntries R, res (.tuple #[e.1, e.2]) = bp (ES e) ∧ ∀ m, K + 2 ≤ m →
      (D m).pure (.function false "Elixir.Module.Types.Descr" "-fun_empty?/2-fun-1-" 1 #[.map S]) #[.tuple #[e.1, e.2]] =
        .ok (boolAtom (bp (ES e))) := by
    intro e me
    refine ⟨bp_congr ⟨fun ⟨e', me', h, es⟩ => ?_, fun h => ⟨e, me, rfl, h⟩⟩, fun m hm => ?_⟩
    · have h₀ := congrArg (fun a : Term => match a with | .tuple ⟨[x, _]⟩ => x | _ => .nil) h
      have h₁ := congrArg (fun a : Term => match a with | .tuple ⟨[_, y]⟩ => y | _ => .nil) h
      simp only at h₀ h₁
      intro n hn g vg
      rw [h₁]; exact es n (h₀ ▸ hn) g vg
    obtain ⟨n, hn, wb⟩ := hR e me
    obtain ⟨ls, dnf, hls, sem⟩ := bdd_empty_lines (E := E) cg (hL e.2 n) wb
    have ES_iff : ES e ↔ ∀ l ∈ ls, FunSem.LineEmpty n (semP den l.1) (semP den l.2) := by
      rw [← sem]
      constructor
      · exact fun h => h n hn
      · intro h n' hn' g vg
        rw [hn] at hn'
        simp only [Term.integer.injEq] at hn'
        obtain rfl : n' = n := by omega
        exact h g vg
    let resL : Term → Bool := fun t => bp (∃ l ∈ ls, t = .tuple #[encP l.1, encP l.2] ∧
      FunSem.LineEmpty n (semP den l.1) (semP den l.2))
    obtain ⟨m', rfl, hm'⟩ := succ_of_le hm
    have all := all_list (D m') "Elixir.Module.Types.Descr" "-fun_empty?/2-fun-0-"
      #[.map (S ++ [(.cons e.1 e.2, .atom "true")])] resL (ls.map fun l => .tuple #[encP l.1, encP l.2]) (by
        intro t mt
        obtain ⟨l, ml, rfl⟩ := List.mem_map.mp mt
        obtain ⟨hP, hN, LP, LN⟩ := hls l ml
        obtain ⟨b, rb, sb⟩ := lines e me n hn l.1 l.2 hP hN LP LN
        obtain ⟨m'', rfl, hm''⟩ := succ_of_le hm'
        rw [Erlang.program.«Elixir.Module.Types.Descr:-fun_empty?/2-fun-0-/1».pure]
        simp only [Elixir.Module.Types.Descr.«-fun_empty?/2-fun-0-/2»]
        rw [rb m'' hm'']
        congr 2
        cases b
        · symm; refine bp_false.mpr fun ⟨l', ml', e', h⟩ => ?_
          have e'' := congrArg (fun a : Term => match a with | .tuple ⟨[x, y]⟩ => (x, y) | _ => (.nil, .nil)) e'
          simp only [Prod.mk.injEq] at e''
          rw [← encP_inj e''.1, ← encP_inj e''.2] at h
          exact absurd (sb.mpr h) (by simp)
        · symm; exact bp_true.mpr ⟨l, ml, rfl, sb.mp rfl⟩)
    have allIff : (ls.map fun l => Term.tuple #[encP l.1, encP l.2]).all resL = bp (ES e) := by
      rw [bp_congr ES_iff]
      cases h : (ls.map fun l => Term.tuple #[encP l.1, encP l.2]).all resL
      · symm; refine bp_false.mpr fun hall => ?_
        obtain ⟨t, mt, ht⟩ := List.all_eq_false.mp h
        obtain ⟨l, ml, rfl⟩ := List.mem_map.mp mt
        have : resL (.tuple #[encP l.1, encP l.2]) = Bool.true := bp_true.mpr ⟨l, ml, rfl, hall l ml⟩
        simp_all
      · symm; refine bp_true.mpr fun l ml => ?_
        have := List.all_eq_true.mp h _ (List.mem_map.mpr ⟨l, ml, rfl⟩)
        obtain ⟨l', ml', e', h'⟩ := bp_true.mp this
        have e'' := congrArg (fun a : Term => match a with | .tuple ⟨[x, y]⟩ => (x, y) | _ => (.nil, .nil)) e'
        simp only [Prod.mk.injEq] at e''
        rw [encP_inj e''.1, encP_inj e''.2]; exact h'
    simp only [Term.list] at dnf
    rw [Erlang.program.«Elixir.Module.Types.Descr:-fun_empty?/2-fun-1-/1».pure]
    simp [Elixir.Module.Types.Descr.«-fun_empty?/2-fun-1-/2», Elixir.Module.Types.Descr.«empty_bdd_seen_key/2»,
      Erlang.erlang.«is_map_key/2», fresh e me, Term.false, Erlang.maps.«put/3», mapPut_fresh (fresh e me),
      Elixir.Module.Types.Descr.«bdd_to_dnf/1», dnf, all, allIff]
  have run : ∀ m, K + 2 ≤ m → Erlang.lists.«all/2» (D m)
      (.function false "Elixir.Module.Types.Descr" "-fun_empty?/2-fun-1-" 1 #[.map S])
      (Term.list ((mapEntries R).map fun e => .tuple #[e.1, e.2])) =
      .ok (boolAtom (((mapEntries R).map fun e => Term.tuple #[e.1, e.2]).all res)) := fun m hm =>
    all_list _ _ _ _ res _ fun t mt => by
      obtain ⟨e, me, rfl⟩ := List.mem_map.mp mt
      rw [(each e me).2 m hm, (each e me).1]
  refine ⟨((mapEntries R).map fun e => Term.tuple #[e.1, e.2]).all res, fun m hm => ?_, ?_⟩
  · unfold Elixir.Module.Types.Descr.«fun_empty?/2»
    simpa [Erlang.maps.«to_list/1»] using run m hm
  · rw [List.all_eq_true]
    constructor
    · intro h n g vg
      cases hl : mapLookup R (.integer n) with
      | none => simp [evalR, hl]
      | some b =>
        obtain ⟨e, me, ek, rfl⟩ := lookup_entry hl
        have := h _ (List.mem_map.mpr ⟨e, me, rfl⟩)
        rw [(each e me).1, bp_true] at this
        simp only [evalR, hl, Option.elim]
        exact this n ((integer_compareExact_eq n e.1).mp ek) g vg
    · intro h t mt
      obtain ⟨e, me, rfl⟩ := List.mem_map.mp mt
      rw [(each e me).1, bp_true]
      intro n hn g vg
      have := h n g vg
      simp only [evalR, ← hn, mapLookup_of_mem_mapEntries me, Option.elim] at this
      exact this

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Element types hold only the top function type in their function fields. -/

def funTopT : Term := .tuple #[.atom "negation", .map []]

def FunTop (x : Term) : Prop := x = funTopT

theorem fun_top_inter (n : Nat) :
    Elixir.Module.Types.Descr.«bare_intersection/3» (D (n + 1)) (.atom "fun") funTopT funTopT = .ok funTopT := by
  have mrun := merge_with_eq (D (n + 1)) "Elixir.Module.Types.Descr" "-fun_repr_union/2-fun-0-" #[] [] []
    (fun _ _ _ => .nil) (by intro e me; simp at me)
  simp only [mergeList, mapEntries_nil] at mrun
  simp [funTopT, Elixir.Module.Types.Descr.«bare_intersection/3», Elixir.Module.Types.Descr.«fun_intersection/2»,
    Elixir.Module.Types.Descr.«fun_repr_union/2», Elixir.Module.Types.Descr.«symmetrical_merge/3», mrun, Erlang.erlang.«==/2»]

theorem fun_top_diff (n : Nat) :
    Elixir.Module.Types.Descr.«bare_difference/3» (D n) (.atom "fun") funTopT funTopT = .ok (.integer 0) := by
  simp [funTopT, Elixir.Module.Types.Descr.«bare_difference/3», Elixir.Module.Types.Descr.«fun_difference/2»,
    Elixir.Module.Types.Descr.«fun_repr_difference/2», Erlang.maps.«fold/3»,
    Erlang.erlang.«==/2», Erlang.erlang.«map_size/1»]

theorem fun_top_ne (d : Dispatcher) (S : Term) :
    Elixir.Module.Types.Descr.«empty_key?/3» d (.atom "fun") funTopT S = .ok (.atom "false") := by
  simp [funTopT, Elixir.Module.Types.Descr.«empty_key?/3», Elixir.Module.Types.Descr.«fun_empty?/2»]

theorem funF_top : FunF funTopT := ⟨Bool.false, [], rfl, fun q v h => by simp [mapLookup] at h⟩

theorem lh_funTop : lh funTopT = 0 := by
  have := lh_nil_map
  simp [funTopT, lh] at this ⊢
  exact this

theorem dn_funTop (p : Point) : dn "fun" (some funTopT) p = Bool.true := by
  simp [dn, funTopT, arityOf, mapLookup]

theorem funTopC {K : Nat} {FV : Term → (Term → Bool) → Prop} (hK : 1 ≤ K) (wit : ∃ a ρ, Resp ρ ∧ FV a ρ) :
    FunC K FunTop FV (fun _ => True) True where
  funF := fun h => h ▸ funF_top
  union := fun {x y} hx hy m w hm run => by
    subst hx; subst hy
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [funTopT, fun_top_union] at run
    cases run
    exact ⟨rfl, fun _ => by rw [← funTopT, lh_funTop]; simp⟩
  inter := fun {x y} hx hy m w hm run _ => by
    subst hx; subst hy
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [fun_top_inter] at run
    cases run
    exact ⟨rfl, fun _ => by simp [lh_funTop]⟩
  diff := fun {x y} hx hy m w hm run k => by
    subst hx; subst hy
    rw [fun_top_diff] at run
    cases run
    simp [kept] at k
  empty := fun {x} S {m} hx _ _ => by
    subst hx
    refine ⟨fun N _ _ h => ?_, fun _ => ⟨Bool.false, by simpa [boolAtom] using fun_top_ne (D m) (.map S),
      fun _ _ _ h => by cases h⟩⟩
    obtain ⟨a, ρ, r, f⟩ := wit
    have := h (0, a, ρ) r f
    rw [dn_funTop] at this
    cases this

/-! Element types are nested types of the plain laws, below their height. -/

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

theorem tfield_nest {x : Term} (fx : TField E x) {N : Nat} (h : lh x < N) : OField (TupleOk (EB E N)) x := by
  rcases fx with top | wx
  · exact Or.inl top
  refine Or.inr ((bdd_lh_le wx (fun _ h => h) (lh x) (Nat.le_refl _)).mono fun t ⟨ht, le⟩ => ?_)
  obtain ⟨-, below⟩ := tlit_lh ht
  obtain ⟨⟨⟨k, tag, l, rfl, g, els⟩, nt⟩, -⟩ := ht
  exact ⟨⟨k, tag, l, rfl, g, fun e me => ⟨els e me, by have := (below k tag l rfl e me).1; omega⟩⟩, nt⟩

theorem mfield_nest {x : Term} (fx : MField E x) {N : Nat} (h : lh x < N) : OField (MapOk (EB E N)) x := by
  rcases fx with top | wx
  · exact Or.inl top
  refine Or.inr ((mbdd_lh_le wx (fun _ h => h) (lh x) (Nat.le_refl _)).mono fun t ⟨ht, le⟩ => ?_)
  obtain ⟨-, below⟩ := mlit_lh ht
  obtain ⟨⟨k, tag, l, rfl, g, ⟨fs, -⟩⟩, nt, -⟩ := ht
  obtain ⟨bf, bd⟩ := below k tag l rfl
  refine ⟨⟨k, tag, l, rfl, ?_, fun e me => ?_⟩, nt⟩
  · rcases g with rfl | rfl | ⟨dl, rfl, dv⟩
    · exact MapTag.atom_open
    · exact MapTag.atom_closed
    · refine Or.inr (Or.inr ⟨dl, rfl, fun e me => ⟨(dv.1 e me).2, ?_⟩⟩)
      have := bd e (by rw [domFields_fieldsTerm]; exact me); omega
  · obtain ⟨u, o, eu, hu⟩ := (fs e me).2
    exact ⟨u, o, eu, hu, by have := bf e me u o eu; omega⟩

theorem lf_nest (ef : EF nd E V den tl K) {x : Term} (fx : LF E x) {N : Nat} (hN : 0 < N) (h : lh x < N) :
    Bdd (LLit (EB E N)) x := by
  refine (nl_lit_le ef.base fx (fun _ h => h) (max (lh x) 1) (by omega) (fun _ => by omega)).mono fun t ⟨ht, le⟩ => ?_
  obtain ⟨k, a, b, rfl, ha, hb⟩ := ht
  rw [litH_eq] at le
  exact ⟨k, a, b, rfl, ⟨ha, by omega⟩, ⟨hb, by omega⟩⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Function types of element types: arrows between element types, whose points are functions. -/

section
variable {V : Type} {E : Term → Prop} {den : Term → V → Prop}

/-- Literals of the BDD of the arity `q`: arrows with that many arguments, for arities that are natural numbers. -/
def FunArityN (E : Term → Prop) (q t : Term) : Prop := ∃ n : Nat, q = .integer n ∧ FunLit E n t

/-- Arities: maps whose keys are natural numbers. -/
def NatKeys (R : List (Term × Term)) : Prop := ∀ q, (mapLookup R q).isSome → ∃ n : Nat, q = .integer n

/-- Function types of element types: unions of some arities, or negations, of maps from arities to BDDs of arrows. -/
def FunA (E : Term → Prop) (x : Term) : Prop :=
  ∃ (pos : Bool) (R : List (Term × Term)), x = .tuple #[.atom (if pos then "union" else "negation"), .map R] ∧
    (pos = Bool.true → R ≠ []) ∧ AllBddP (FunArityN E) R ∧ NatKeys R

/-- Points of function types of element types: an arity and the valuation of arrows a function of that arity
induces. -/
def FVal (E : Term → Prop) (den : Term → V → Prop) (a : Term) (ρ : Term → Bool) : Prop :=
  ∃ (n : Nat) (g : List (FunSem.Row V)), a = .integer n ∧ (∀ r ∈ g, FunSem.ValidRow n r) ∧ ρ = valF E den g

theorem fVal_wit : ∃ a ρ, Resp ρ ∧ FVal E den a ρ :=
  ⟨.integer 0, valF E den [], valF_resp [], 0, [], rfl, by simp, rfl⟩

theorem FunA.funF {x : Term} (h : FunA E x) : FunF x :=
  let ⟨p, R, e, _, b, _⟩ := h
  ⟨p, R, e, fun q v h => (b q v h).mono fun _ _ => trivial⟩

theorem funA_top : FunA E funTopT :=
  ⟨Bool.false, [], rfl, by simp, fun q v h => by simp [mapLookup] at h, fun q h => by simp [mapLookup] at h⟩

theorem funLit_mono {E' : Term → Prop} (h : ∀ a, E a → E' a) {n : Int} {t : Term} (ht : FunLit E n t) :
    FunLit E' n t :=
  let ⟨k, args, ret, e, len, ha, hr⟩ := ht
  ⟨k, args, ret, e, len, fun a ma => h a (ha a ma), h ret hr⟩

/-! Heights of function literals and BDDs. -/

theorem lh_flit (k : Int) (args : List Term) (ret : Term) :
    lh (.tuple #[.integer k, Term.list args, ret]) = max (lh (Term.list args)) (lh ret) + 1 := by
  refine lh_leaf _ _ _ ?_ ?_ ?_ ?_
  · rintro ⟨h, -⟩; cases args <;> simp [Term.list] at h
  · rintro ⟨-, h, -⟩; cases args <;> simp [Term.list] at h
  · rintro ⟨h, -⟩; cases args <;> simp [Term.list] at h
  · rintro ⟨r, a, -, h, -⟩; cases args <;> simp [Term.list] at h

theorem flit_node_lh (h k : Int) (args : List Term) (ret c u d : Term) :
    lh (.tuple #[.integer h, .tuple #[.integer k, Term.list args, ret], c, u, d]) =
      max (lh (.tuple #[.integer k, Term.list args, ret])) (max (lh c) (max (lh u) (lh d))) := by
  refine lh_node_lit _ _ _ _ _ _ _ ?_ ?_ ?_
  · rintro ⟨h, -⟩; cases args <;> simp [Term.list] at h
  · rintro ⟨-, h, -⟩; cases args <;> simp [Term.list] at h
  · rintro ⟨r, a, -, h, -⟩; cases args <;> simp [Term.list] at h

theorem lh_list_le : ∀ (l : List Term) {M : Nat}, (∀ a ∈ l, lh a ≤ M) → lh (Term.list l) ≤ M
  | [], _, _ => by simp [Term.list, lh]
  | a :: l, M, h => by
    simp only [Term.list, lh]
    have := lh_list_le l fun b mb => h b (List.mem_cons_of_mem _ mb)
    have := h a List.mem_cons_self
    omega

theorem le_lh_list : ∀ {l : List Term} {a : Term}, a ∈ l → lh a ≤ lh (Term.list l)
  | b :: l, a, m => by
    simp only [Term.list, lh]
    rcases List.mem_cons.mp m with rfl | m
    · omega
    · have := le_lh_list m; omega

/-- Function literals. -/
def FShape (t : Term) : Prop := ∃ (k : Int) (args : List Term) (ret : Term), t = .tuple #[.integer k, Term.list args, ret]

theorem FunLit.shape {n : Int} {t : Term} (h : FunLit E n t) : FShape t :=
  let ⟨k, args, ret, e, _⟩ := h
  ⟨k, args, ret, e⟩

/-- Literals of function BDDs are no higher than the BDD. -/
theorem fbdd_lh_le {ok : Term → Prop} {x : Term} (wx : Bdd ok x) (lits : ∀ t, ok t → FShape t) :
    ∀ M, lh x ≤ M → Bdd (fun t => ok t ∧ lh t ≤ M) x := by
  revert lits
  refine Bdd.induction (P := fun ok x => (∀ t, ok t → FShape t) → ∀ M, lh x ≤ M → Bdd (fun t => ok t ∧ lh t ≤ M) x)
    ?_ ?_ ?_ ?_ ok x wx
  · intro _ _ _ _; exact Bdd.top
  · intro _ _ _ _; exact Bdd.bot
  · intro ok k x y okl _ M le
    exact Bdd.leaf_iff.mpr ⟨okl, le⟩
  · intro ok h lit c u d leaf okl hc hu hd ic iu idd lits M le
    obtain ⟨k', args, ret, rfl⟩ := lits _ okl
    rw [flit_node_lh] at le
    have hlit : lh (.tuple #[.integer k', Term.list args, ret]) ≤ M := by omega
    have hc' : lh c ≤ M ∧ lh u ≤ M ∧ lh d ≤ M := by omega
    have lits' : ∀ t, Above ok (.tuple #[.integer k', Term.list args, ret]) t → FShape t := fun t ht => lits t ht.1
    obtain ⟨isLeaf, -⟩ := Bdd.node_iff.mp (show Bdd ok (.tuple #[.integer h, .tuple #[.integer k', Term.list args, ret], c, u, d])
      from Bdd.node_iff.mpr ⟨⟨_, _, _, rfl⟩, okl, hc, hu, hd⟩)
    refine Bdd.node_iff.mpr ⟨isLeaf, ⟨okl, hlit⟩, ?_, ?_, ?_⟩
    · exact (ic lits' M hc'.1).mono fun t ht => ⟨⟨ht.1.1, ht.2⟩, ht.1.2⟩
    · exact (iu lits' M hc'.2.1).mono fun t ht => ⟨⟨ht.1.1, ht.2⟩, ht.1.2⟩
    · exact (idd lits' M hc'.2.2).mono fun t ht => ⟨⟨ht.1.1, ht.2⟩, ht.1.2⟩

/-- Function BDDs whose literals are below a positive height are below it. -/
theorem fbdd_lh_bound {ok : Term → Prop} {r : Term} (wr : Bdd ok r) {M : Nat}
    (lits : ∀ t, ok t → FShape t ∧ lh t ≤ M) (top : 1 ≤ M) : lh r ≤ M := by
  revert lits top
  refine Bdd.induction (P := fun ok r => (∀ t, ok t → FShape t ∧ lh t ≤ M) → 1 ≤ M → lh r ≤ M)
    ?_ ?_ ?_ ?_ ok r wr
  · intro _ _ top; simpa [lh] using top
  · intro _ _ top; simpa [lh] using top
  · intro ok k x y okl lits _
    exact (lits _ okl).2
  · intro ok h lit c u d leaf okl _ _ _ ic iu idd lits one
    obtain ⟨⟨k', args, ret, rfl⟩, le⟩ := lits _ okl
    have lits' : ∀ t, Above ok (.tuple #[.integer k', Term.list args, ret]) t → FShape t ∧ lh t ≤ M :=
      fun t ht => lits t ht.1
    have hc := ic lits' one
    have hu := iu lits' one
    have hd := idd lits' one
    rw [flit_node_lh]
    omega

/-- Function BDDs have a height. -/
theorem fbdd_pos {ok : Term → Prop} {r : Term} (wr : Bdd ok r) (lits : ∀ t, ok t → FShape t) :
    1 ≤ lh r := by
  revert lits
  refine Bdd.induction (P := fun ok r => (∀ t, ok t → FShape t) → 1 ≤ lh r) ?_ ?_ ?_ ?_ ok r wr
  · intro _ _; simp [lh]
  · intro _ _; simp [lh]
  · intro ok k x y okl lits
    obtain ⟨k', args, ret, e⟩ := lits _ okl
    rw [e, lh_flit]; omega
  · intro ok h lit c u d leaf okl _ _ _ _ _ _ lits
    obtain ⟨k', args, ret, rfl⟩ := lits _ okl
    rw [flit_node_lh, lh_flit]; omega

/-! Plain operations on function types of element types. -/

/-- Literals of arity `q` below the height `L`. -/
abbrev FunArityL (E : Term → Prop) (L : Nat) (q t : Term) : Prop := FunArityN E q t ∧ lh t ≤ L

theorem lh_tag (p : Bool) (M : List (Term × Term)) :
    lh (.tuple #[.atom (if p then "union" else "negation"), .map M]) = lh (.map M) := by
  have : lh (.atom (if p then "union" else "negation")) = 0 := by cases p <;> simp [lh]
  simp [lh, this]

theorem lh_union (M : List (Term × Term)) : lh (.tuple #[.atom "union", .map M]) = lh (.map M) := lh_tag Bool.true M
theorem lh_negation (M : List (Term × Term)) : lh (.tuple #[.atom "negation", .map M]) = lh (.map M) :=
  lh_tag Bool.false M

theorem funArity_shape {q t : Term} (h : FunArityN E q t) : FShape t :=
  let ⟨_, _, lit⟩ := h
  FunLit.shape lit

theorem lookup_lh {R : List (Term × Term)} {q v : Term} (h : mapLookup R q = some v) : lh v ≤ lh (.map R) := by
  obtain ⟨e, me, -, rfl⟩ := lookup_entry h
  exact le_lh_map me

/-- Maps of BDDs of literals below a positive height are below it. -/
theorem allBdd_lh {R : List (Term × Term)} {L : Nat} (b : AllBddP (FunArityL E L) R) (one : 1 ≤ L) :
    lh (.map R) ≤ L :=
  lh_map_le.mpr fun _e me =>
    fbdd_lh_bound (b _ _ (mapLookup_of_mem_mapEntries me)) (fun _t ht => ⟨funArity_shape ht.1, ht.2⟩) one

theorem allBdd_bound {R : List (Term × Term)} (b : AllBddP (FunArityN E) R) {L : Nat} (le : lh (.map R) ≤ L) :
    AllBddP (FunArityL E L) R := fun q v h =>
  fbdd_lh_le (b q v h) (fun _ ht => funArity_shape ht) L (by have := lookup_lh h; omega)

theorem allBdd_unbound {R : List (Term × Term)} {L : Nat} (b : AllBddP (FunArityL E L) R) : AllBddP (FunArityN E) R :=
  fun q v h => (b q v h).mono fun _ ht => ht.1

/-- Function types of element types of height zero are the top function type. -/
theorem funA_lh0 {x : Term} (fx : FunA E x) (h : lh x = 0) : x = funTopT := by
  obtain ⟨p, R, rfl, ne, b, -⟩ := fx
  rw [lh_tag] at h
  have nil : R = [] := by
    cases R with
    | nil => rfl
    | cons e rest =>
      exfalso
      have hl : mapLookup (e :: rest) e.1 = some e.2 := by simp [mapLookup]
      have := lookup_lh hl
      have := fbdd_pos (b _ _ hl) (fun _ ht => funArity_shape ht)
      omega
  subst nil
  cases p
  · rfl
  · exact absurd rfl (ne rfl)

theorem funA_ne {R : List (Term × Term)} (h : R ≠ []) : ∃ a, (mapLookup R a).isSome := by
  cases R with
  | nil => exact absurd rfl h
  | cons e rest => exact ⟨e.1, by simp [mapLookup]⟩

theorem ne_of_some {M : List (Term × Term)} {a : Term} (h : (mapLookup M a).isSome) : M ≠ [] := by
  rintro rfl; simp [mapLookup] at h

/-- Function results whose unions have no arities become `0`. -/
theorem funA_result {pos : Bool} {M : List (Term × Term)} {L : Nat} (bM : AllBddP (FunArityL E L) M) (kM : NatKeys M)
    (one : 1 ≤ L)
    (e : Nat → Except Exception Term)
    (h₁ : pos = Bool.false → ∀ n, e n = .ok (.tuple #[.atom "negation", .map M]))
    (h₂ : pos = Bool.true → M = [] → ∀ n, e n = .ok (.integer 0))
    (h₃ : pos = Bool.true → M ≠ [] → ∀ n, e n = .ok (.tuple #[.atom "union", .map M])) :
    ∃ r, (∀ n, e n = .ok r) ∧ (kept (.atom "fun", r) = Bool.true → FunA E r ∧ lh r ≤ L) := by
  cases pos
  · exact ⟨_, h₁ rfl, fun _ => ⟨⟨Bool.false, M, rfl, by simp, allBdd_unbound bM, kM⟩, by
      rw [lh_negation]; exact allBdd_lh bM one⟩⟩
  · by_cases hM : M = []
    · exact ⟨_, h₂ rfl hM, fun k => by simp [kept] at k⟩
    · exact ⟨_, h₃ rfl hM, fun _ => ⟨⟨Bool.true, M, rfl, fun _ => hM, allBdd_unbound bM, kM⟩, by
        rw [lh_union]; exact allBdd_lh bM one⟩⟩

theorem funA_bounded {x : Term} (fx : FunA E x) {L : Nat} (le : lh x ≤ L) :
    ∃ (p : Bool) (R : List (Term × Term)), x = .tuple #[.atom (if p then "union" else "negation"), .map R] ∧
      (p = Bool.true → R ≠ []) ∧ AllBddP (FunArityL E L) R ∧ NatKeys R := by
  obtain ⟨p, R, rfl, ne, b, k⟩ := fx
  rw [lh_tag] at le
  exact ⟨p, R, rfl, ne, allBdd_bound b le, k⟩

theorem natKeys_of {M R : List (Term × Term)} (k : NatKeys R) (h : ∀ a, (mapLookup M a).isSome → (mapLookup R a).isSome) :
    NatKeys M := fun q hq => k q (h q hq)

theorem natKeys_or {M R₁ R₂ : List (Term × Term)} (k₁ : NatKeys R₁) (k₂ : NatKeys R₂)
    (h : ∀ a, (mapLookup M a).isSome → (mapLookup R₁ a).isSome ∨ (mapLookup R₂ a).isSome) : NatKeys M :=
  fun q hq => (h q hq).elim (k₁ q) (k₂ q)

theorem funA_union {x y : Term} (fx : FunA E x) (fy : FunA E y) :
    ∃ w, (∀ n, Elixir.Module.Types.Descr.«bare_union/3» (D (n + 1)) (.atom "fun") x y = .ok w) ∧ FunA E w ∧
      lh w ≤ max (lh x) (lh y) := by
  by_cases z : max (lh x) (lh y) = 0
  · rw [funA_lh0 fx (by omega), funA_lh0 fy (by omega)]
    exact ⟨funTopT, fun n => fun_top_union n, funA_top, by rw [lh_funTop]; omega⟩
  have one : 1 ≤ max (lh x) (lh y) := by omega
  obtain ⟨p₁, R₁, rfl, n₁, b₁, k₁⟩ := funA_bounded fx (Nat.le_max_left _ (lh y))
  obtain ⟨p₂, R₂, rfl, n₂, b₂, k₂⟩ := funA_bounded fy (Nat.le_max_right (lh (.tuple #[.atom (if p₁ then "union" else "negation"), .map R₁])) _)
  generalize max (lh (Term.tuple #[.atom (if p₁ then "union" else "negation"), .map R₁]))
    (lh (Term.tuple #[.atom (if p₂ then "union" else "negation"), .map R₂])) = L at one b₁ b₂ ⊢
  cases p₁ <;> cases p₂
  · obtain ⟨M, bM, run, keys⟩ := repr_inter_uniform b₁ b₂
    exact ⟨_, fun n => by simp [Elixir.Module.Types.Descr.«bare_union/3», Elixir.Module.Types.Descr.«fun_union/2», run],
      ⟨Bool.false, M, rfl, by simp, allBdd_unbound bM, natKeys_of k₁ keys⟩, by rw [lh_tag]; exact allBdd_lh bM one⟩
  · obtain ⟨M, bM, run, keys⟩ := repr_diff_uniform b₁ b₂
    exact ⟨_, fun n => by simp [Elixir.Module.Types.Descr.«bare_union/3», Elixir.Module.Types.Descr.«fun_union/2», run],
      ⟨Bool.false, M, rfl, by simp, allBdd_unbound bM, natKeys_of k₁ keys⟩, by rw [lh_tag]; exact allBdd_lh bM one⟩
  · obtain ⟨M, bM, run, keys⟩ := repr_diff_uniform b₂ b₁
    exact ⟨_, fun n => by simp [Elixir.Module.Types.Descr.«bare_union/3», Elixir.Module.Types.Descr.«fun_union/2», run],
      ⟨Bool.false, M, rfl, by simp, allBdd_unbound bM, natKeys_of k₂ keys⟩, by rw [lh_tag]; exact allBdd_lh bM one⟩
  · obtain ⟨M, bM, run, keys, keys'⟩ := repr_union_uniform b₁ b₂
    obtain ⟨a, ha⟩ := funA_ne (n₁ rfl)
    exact ⟨_, fun n => by simp [Elixir.Module.Types.Descr.«bare_union/3», Elixir.Module.Types.Descr.«fun_union/2», run],
      ⟨Bool.true, M, rfl, fun _ => ne_of_some (keys a ha), allBdd_unbound bM, natKeys_or k₁ k₂ keys'⟩,
      by rw [lh_tag]; exact allBdd_lh bM one⟩

theorem funA_inter {x y : Term} (fx : FunA E x) (fy : FunA E y) :
    ∃ w, (∀ n, Elixir.Module.Types.Descr.«bare_intersection/3» (D (n + 1)) (.atom "fun") x y = .ok w) ∧
      (kept (.atom "fun", w) = Bool.true → FunA E w ∧ lh w ≤ max (lh x) (lh y)) := by
  by_cases z : max (lh x) (lh y) = 0
  · rw [funA_lh0 fx (by omega), funA_lh0 fy (by omega)]
    exact ⟨funTopT, fun n => fun_top_inter n, fun _ => ⟨funA_top, by rw [lh_funTop]; omega⟩⟩
  have one : 1 ≤ max (lh x) (lh y) := by omega
  obtain ⟨p₁, R₁, rfl, n₁, b₁, k₁⟩ := funA_bounded fx (Nat.le_max_left _ (lh y))
  obtain ⟨p₂, R₂, rfl, n₂, b₂, k₂⟩ := funA_bounded fy (Nat.le_max_right (lh (.tuple #[.atom (if p₁ then "union" else "negation"), .map R₁])) _)
  generalize max (lh (Term.tuple #[.atom (if p₁ then "union" else "negation"), .map R₁]))
    (lh (Term.tuple #[.atom (if p₂ then "union" else "negation"), .map R₂])) = L at one b₁ b₂ ⊢
  cases p₁ <;> cases p₂
  · obtain ⟨M, bM, run, -, keys⟩ := repr_union_uniform b₁ b₂
    refine funA_result (pos := Bool.false) bM (natKeys_or k₁ k₂ keys) one _ (fun _ n => ?_) (fun h => by cases h) (fun h => by cases h)
    simp [Elixir.Module.Types.Descr.«bare_intersection/3», Elixir.Module.Types.Descr.«fun_intersection/2», run,
      Erlang.erlang.«==/2», Lynx.Except.andAlso]
  · obtain ⟨M, bM, run, keys⟩ := repr_diff_uniform b₂ b₁
    refine funA_result (pos := Bool.true) bM (natKeys_of k₂ keys) one _ (fun h => by cases h) (fun _ hM n => ?_) (fun _ hM n => ?_)
    · subst hM
      simp [Elixir.Module.Types.Descr.«bare_intersection/3», Elixir.Module.Types.Descr.«fun_intersection/2», run,
        Erlang.erlang.«==/2», Lynx.Except.andAlso, Erlang.erlang.«map_size/1»]
    · obtain ⟨s, ne, sz⟩ := map_size_ne hM
      have : (s : Int) ≠ 0 := by omega
      simp [Elixir.Module.Types.Descr.«bare_intersection/3», Elixir.Module.Types.Descr.«fun_intersection/2», run,
        Erlang.erlang.«==/2», Lynx.Except.andAlso, sz, ne]
  · obtain ⟨M, bM, run, keys⟩ := repr_diff_uniform b₁ b₂
    refine funA_result (pos := Bool.true) bM (natKeys_of k₁ keys) one _ (fun h => by cases h) (fun _ hM n => ?_) (fun _ hM n => ?_)
    · subst hM
      simp [Elixir.Module.Types.Descr.«bare_intersection/3», Elixir.Module.Types.Descr.«fun_intersection/2», run,
        Erlang.erlang.«==/2», Lynx.Except.andAlso, Erlang.erlang.«map_size/1»]
    · obtain ⟨s, ne, sz⟩ := map_size_ne hM
      have : (s : Int) ≠ 0 := by omega
      simp [Elixir.Module.Types.Descr.«bare_intersection/3», Elixir.Module.Types.Descr.«fun_intersection/2», run,
        Erlang.erlang.«==/2», Lynx.Except.andAlso, sz, ne]
  · obtain ⟨M, bM, run, keys⟩ := repr_inter_uniform b₁ b₂
    refine funA_result (pos := Bool.true) bM (natKeys_of k₁ keys) one _ (fun h => by cases h) (fun _ hM n => ?_) (fun _ hM n => ?_)
    · subst hM
      simp [Elixir.Module.Types.Descr.«bare_intersection/3», Elixir.Module.Types.Descr.«fun_intersection/2», run,
        Erlang.erlang.«==/2», Lynx.Except.andAlso, Erlang.erlang.«map_size/1»]
    · obtain ⟨s, ne, sz⟩ := map_size_ne hM
      have : (s : Int) ≠ 0 := by omega
      simp [Elixir.Module.Types.Descr.«bare_intersection/3», Elixir.Module.Types.Descr.«fun_intersection/2», run,
        Erlang.erlang.«==/2», Lynx.Except.andAlso, sz, ne]

theorem funA_diff {x y : Term} (fx : FunA E x) (fy : FunA E y) :
    ∃ w, (∀ n, Elixir.Module.Types.Descr.«bare_difference/3» (D (n + 1)) (.atom "fun") x y = .ok w) ∧
      (kept (.atom "fun", w) = Bool.true → FunA E w ∧ lh w ≤ max (lh x) (lh y)) := by
  by_cases z : max (lh x) (lh y) = 0
  · rw [funA_lh0 fx (by omega), funA_lh0 fy (by omega)]
    exact ⟨.integer 0, fun n => fun_top_diff (n + 1), fun k => by simp [kept] at k⟩
  have one : 1 ≤ max (lh x) (lh y) := by omega
  obtain ⟨p₁, R₁, rfl, n₁, b₁, k₁⟩ := funA_bounded fx (Nat.le_max_left _ (lh y))
  obtain ⟨p₂, R₂, rfl, n₂, b₂, k₂⟩ := funA_bounded fy (Nat.le_max_right (lh (.tuple #[.atom (if p₁ then "union" else "negation"), .map R₁])) _)
  generalize max (lh (Term.tuple #[.atom (if p₁ then "union" else "negation"), .map R₁]))
    (lh (Term.tuple #[.atom (if p₂ then "union" else "negation"), .map R₂])) = L at one b₁ b₂ ⊢
  cases p₁ <;> cases p₂
  · obtain ⟨M, bM, run, keys⟩ := repr_diff_uniform b₂ b₁
    refine funA_result (pos := Bool.true) bM (natKeys_of k₂ keys) one _ (fun h => by cases h) (fun _ hM n => ?_) (fun _ hM n => ?_)
    · subst hM
      simp [Elixir.Module.Types.Descr.«bare_difference/3», Elixir.Module.Types.Descr.«fun_difference/2», run,
        Erlang.erlang.«==/2», Lynx.Except.andAlso, Erlang.erlang.«map_size/1»]
    · obtain ⟨s, ne, sz⟩ := map_size_ne hM
      have : (s : Int) ≠ 0 := by omega
      simp [Elixir.Module.Types.Descr.«bare_difference/3», Elixir.Module.Types.Descr.«fun_difference/2», run,
        Erlang.erlang.«==/2», Lynx.Except.andAlso, sz, ne]
  · obtain ⟨M, bM, run, -, keys⟩ := repr_union_uniform b₁ b₂
    refine funA_result (pos := Bool.false) bM (natKeys_or k₁ k₂ keys) one _ (fun _ n => ?_) (fun h => by cases h) (fun h => by cases h)
    simp [Elixir.Module.Types.Descr.«bare_difference/3», Elixir.Module.Types.Descr.«fun_difference/2», run,
      Erlang.erlang.«==/2», Lynx.Except.andAlso]
  · obtain ⟨M, bM, run, keys⟩ := repr_inter_uniform b₁ b₂
    refine funA_result (pos := Bool.true) bM (natKeys_of k₁ keys) one _ (fun h => by cases h) (fun _ hM n => ?_) (fun _ hM n => ?_)
    · subst hM
      simp [Elixir.Module.Types.Descr.«bare_difference/3», Elixir.Module.Types.Descr.«fun_difference/2», run,
        Erlang.erlang.«==/2», Lynx.Except.andAlso, Erlang.erlang.«map_size/1»]
    · obtain ⟨s, ne, sz⟩ := map_size_ne hM
      have : (s : Int) ≠ 0 := by omega
      simp [Elixir.Module.Types.Descr.«bare_difference/3», Elixir.Module.Types.Descr.«fun_difference/2», run,
        Erlang.erlang.«==/2», Lynx.Except.andAlso, sz, ne]
  · obtain ⟨M, bM, run, keys⟩ := repr_diff_uniform b₁ b₂
    refine funA_result (pos := Bool.true) bM (natKeys_of k₁ keys) one _ (fun h => by cases h) (fun _ hM n => ?_) (fun _ hM n => ?_)
    · subst hM
      simp [Elixir.Module.Types.Descr.«bare_difference/3», Elixir.Module.Types.Descr.«fun_difference/2», run,
        Erlang.erlang.«==/2», Lynx.Except.andAlso, Erlang.erlang.«map_size/1»]
    · obtain ⟨s, ne, sz⟩ := map_size_ne hM
      have : (s : Int) ≠ 0 := by omega
      simp [Elixir.Module.Types.Descr.«bare_difference/3», Elixir.Module.Types.Descr.«fun_difference/2», run,
        Erlang.erlang.«==/2», Lynx.Except.andAlso, sz, ne]

/-- Literals of arity `n` of the function BDD `b`, whose types are below `b`. -/
abbrev LitB (E : Term → Prop) (b : Term) (n : Nat) (t : Term) : Prop := FunLit (EB E (lh b)) n t

theorem litB_of {q b : Term} (wb : Bdd (FunArityN E q) b) {n : Nat} (hq : q = .integer n) : Bdd (LitB E b n) b := by
  refine (fbdd_lh_le wb (fun _ ht => funArity_shape ht) (lh b) (Nat.le_refl _)).mono fun t ⟨⟨n', e', lit⟩, le⟩ => ?_
  rw [hq] at e'
  simp only [Term.integer.injEq] at e'
  obtain rfl : n' = n := by omega
  obtain ⟨k, args, ret, rfl, len, ha, hr⟩ := lit
  rw [lh_flit] at le
  refine ⟨k, args, ret, rfl, len, fun a ma => ⟨ha a ma, ?_⟩, hr, ?_⟩
  · have := le_lh_list ma; omega
  · omega

/-- Function types of element types below a height are nested function types of element types below it. -/
theorem funA_ffield {x : Term} (fx : FunA E x) {N : Nat} (h : lh x < N) : FField (EB E N) x := by
  obtain ⟨p, R, rfl, -, bR, kR⟩ := fx
  refine ⟨p, R, rfl, fun q v hv => ?_⟩
  obtain ⟨n, hn⟩ := kR q (by rw [hv]; rfl)
  have le : lh v ≤ lh (.tuple #[.atom (if p then "union" else "negation"), .map R]) := by
    rw [lh_tag]; exact lookup_lh hv
  exact (litB_of (bR q v hv) hn).mono fun t ht =>
    ⟨n, hn, funLit_mono (fun a ha => ⟨ha.1, by have := ha.2; omega⟩) ht⟩


/-- The element types of the next level, below a height. -/
theorem descr_nest (ef : EF nd E V den tl K) {X : List (Term × Term)}
    (sX : DescrC (FunA E) (TField E) (LF E) (MField E) X) {N : Nat} (h : lh (.map X) < N) : NestFields (EB E N) X := by
  refine ⟨fun q hq => ?_, fun name w hw => ?_⟩
  · obtain ⟨name, m, rfl⟩ := sX.keys q hq
    simp [names] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have le := lh_field_le hw
    rcases sX.fields name w hw with ⟨rfl, b⟩ | ⟨rfl, a⟩ | ⟨rfl, f⟩ | ⟨rfl, l⟩ | ⟨rfl, t⟩ | ⟨rfl, m⟩
    · exact Or.inl ⟨by simp, by simp, by simp, by simp, Or.inl ⟨rfl, b⟩⟩
    · exact Or.inl ⟨by simp, by simp, by simp, by simp, Or.inr (Or.inl ⟨rfl, a⟩)⟩
    · exact Or.inr (Or.inl ⟨rfl, funA_ffield f (by omega)⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, lf_nest ef l (by omega) (by omega)⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, tfield_nest t (by omega)⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, mfield_nest m (by omega)⟩)))

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The top type and `:term` operands, for types over the structural kinds. -/

section
variable {K : Nat} {Fn TF LF MF : Term → Prop} {TV LV MV : (Term → Bool) → Prop} {FV : Term → (Term → Bool) → Prop}

theorem topAt_fieldC (ks : KindsOps K TF LF MF TV LV MV) (ftop : Fn funTopT) {name : String} {t : Term}
    (ht : TopAt name t) :
    FieldC Fn TF LF MF name t ∧ lh t = 0 ∧ ∀ p, PtOkC TV LV MV FV name p → dn name (some t) p = Bool.true := by
  have plain : name = "bitmap" ∨ name = "atom" ∨ name = "fun" →
      ∀ p, PtOkC TV LV MV FV name p → dn name (some t) p = Bool.true := fun h p ok =>
    (top_field (E := fun _ => True) ht).2.1 p ⟨ok.1, ok.2.1, fun e => by rcases h with rfl | rfl | rfl <;> simp at e⟩
  rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩
  · exact ⟨Or.inl ⟨rfl, 255, rfl, by decide, by decide⟩, lh_int _, plain (Or.inl rfl)⟩
  · refine ⟨Or.inr (Or.inl ⟨rfl, ⟨⟨Bool.false, [], rfl, no_atoms⟩, .nil, by simp [amemV, mapLookup]⟩⟩), ?_,
      plain (Or.inr (Or.inl rfl))⟩
    have := lh_nil_map
    simp [lh] at this ⊢; exact this
  · exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, ftop⟩)), lh_funTop, plain (Or.inr (Or.inr rfl))⟩
  · obtain ⟨f, l, d⟩ := ks.l.top t (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, e⟩))))
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f⟩))), l, fun p ok => d p (ok.2.2.1 rfl)⟩
  · obtain ⟨f, l, d⟩ := ks.t.top t (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, e⟩)))))
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f⟩)))), l, fun p ok => d p (ok.2.2.2.1 rfl)⟩
  · obtain ⟨f, l, d⟩ := ks.m.top t (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, e⟩)))))
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, f⟩)))), l, fun p ok => d p (ok.2.2.2.2.1 rfl)⟩

/-- The unfolded top type holds every point, at no height. -/
theorem termC (ks : KindsOps K TF LF MF TV LV MV) (ftop : Fn funTopT) :
    ∃ T, Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T) ∧
    DescrC Fn TF LF MF T ∧ T ≠ [] ∧ lh (.map T) = 0 ∧
    ∀ name ∈ names, ∀ p, PtOkC TV LV MV FV name p → dn name (mapLookup T (.atom name)) p = Bool.true := by
  obtain ⟨T, term, -⟩ := unfolded_term_fields
  have keys : ∀ q, (mapLookup T q).isSome → ∃ name ∈ names, q = .atom name := fun q h => by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨name, m, e, -⟩ := term_top term ht
    exact ⟨name, m, e⟩
  have fields : ∀ name t, mapLookup T (.atom name) = some t → TopAt name t := fun name t h => by
    obtain ⟨name', -, e, ht⟩ := term_top term h
    simp only [Term.atom.injEq] at e
    subst e; exact ht
  refine ⟨T, term, ⟨keys, fun name t h => (topAt_fieldC (FV := FV) ks ftop (fields name t h)).1⟩, term_ne_nil term,
    Nat.le_zero.mp (lh_descr_le keys fun name t h => by rw [(topAt_fieldC (FV := FV) ks ftop (fields name t h)).2.1]; omega),
    fun name m p ok => ?_⟩
  obtain ⟨t, ht, top⟩ := term_at term m
  rw [ht]
  exact (topAt_fieldC ks ftop top).2.2 p ok

end

theorem diff_term_left (d : Dispatcher) {T B : List (Term × Term)}
    (term : Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T)) (sT : mapLookup T (.atom "dynamic") = none)
    (sB : mapLookup B (.atom "dynamic") = none) (ne : B ≠ []) :
    Elixir.Module.Types.Descr.«bare_difference/2» d (.atom "term") (.map B) =
      Elixir.Module.Types.Descr.«bare_difference/2» d (.map T) (.map B) := by
  unfold Elixir.Module.Types.Descr.«bare_difference/2»
  simp [Erlang.erlang.«==/2», unfold_map, static_map sT, static_map sB, ne]
  unfold Elixir.Module.Types.Descr.«dynamic_difference/3»
  simp [Erlang.erlang.«==/2», ne, term]

theorem opt_diff_term_left (d : Dispatcher) {T B : List (Term × Term)} (S : Term)
    (term : Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T)) (sT : mapLookup T (.atom "dynamic") = none)
    (sB : mapLookup B (.atom "dynamic") = none) (ne : B ≠ []) :
    Elixir.Module.Types.Descr.«opt_difference/3» d (.atom "term") (.map B) S =
      Elixir.Module.Types.Descr.«opt_difference/3» d (.map T) (.map B) S := by
  unfold Elixir.Module.Types.Descr.«opt_difference/3»
  simp [Erlang.erlang.«==/2», unfold_map, static_map sT, static_map sB, ne]
  unfold Elixir.Module.Types.Descr.«dynamic_difference/3»
  simp [Erlang.erlang.«==/2», ne, term]

theorem opt_union_term_r (d : Dispatcher) (a S : Term) :
    Elixir.Module.Types.Descr.«opt_union/3» d a (.atom "term") S = .ok (.atom "term") := by
  unfold Elixir.Module.Types.Descr.«opt_union/3»; split <;> simp_all

theorem opt_inter_term_r (d : Dispatcher) (a S : Term) :
    Elixir.Module.Types.Descr.«opt_intersection/3» d a (.atom "term") S = .ok a := by
  unfold Elixir.Module.Types.Descr.«opt_intersection/3»; split <;> simp_all

theorem fuse_term_l (d : Dispatcher) (b n : Term) :
    Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3» d (.atom "term") b n = .ok (.atom "nil") := by
  unfold Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3»
  simp [Elixir.Module.Types.Descr.«atom_or_bitmap_only?/1», getMapKeys]

theorem fuse_term_r (d : Dispatcher) (A : List (Term × Term)) (n : Term) :
    Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3» d (.map A) (.atom "term") n = .ok (.atom "nil") := by
  unfold Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3»
  simp only [Elixir.Module.Types.Descr.«atom_or_bitmap_only?/1», getMapKeys, equalExact_eq_decide]
  repeat' split
  all_goals simp_all [Lynx.Except.andAlso, Erlang.erlang.«==/2», Erlang.erlang.«map_size/1»]
  all_goals (repeat' split) <;> simp_all

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The element types of the next level: the top type and types over the structural kinds of element types. -/

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

theorem EF.funB (ef : EF nd E V den tl K) (N : Nat) : ElemFun (EB E N) K where
  static := fun ha => (ef.static ha.1).g
  union := fun ha hb => let ⟨c, hc, run, _, h⟩ := ef.union ha.1 hb.1; ⟨c, ⟨hc, h N ha.2 hb.2⟩, run⟩
  sub := fun ha hb => let ⟨s, run, _⟩ := ef.sub ha.1 hb.1; ⟨s, run⟩
  disj := fun ha hb => let ⟨s, run, _⟩ := ef.disj ha.1 hb.1; ⟨s, run⟩

theorem EF.tailB (ef : EF nd E V den tl K) (N : Nat) : TailOk (EB E N) := fun _ he =>
  let ⟨e', run, he', _, hl⟩ := ef.tail he.1
  ⟨e', fun m hm => run m (by omega), he', by have := he.2; omega⟩

/-- Types over function fields `Fn` and fields `TF`, `LF`, and `MF`. -/
def DEG (Fn TF LF MF : Term → Prop) (a : Term) : Prop :=
  a = .atom "term" ∨ ∃ X, a = .map X ∧ DescrC Fn TF LF MF X

/-- Element types of the next level. -/
abbrev DE (E : Term → Prop) : Term → Prop := DEG (FunA E) (TField E) (LF E) (MField E)

/-- Points of types: a field name and a point valid there. -/
abbrev PtG (TV LV MV : (Term → Bool) → Prop) (FV : Term → (Term → Bool) → Prop) : Type :=
  {q : String × Point // q.1 ∈ names ∧ PtOkC TV LV MV FV q.1 q.2}

/-- Points of the next level. -/
abbrev PtOkD (E : Term → Prop) (den : Term → V → Prop) (tl : V → Prop) (FV : Term → (Term → Bool) → Prop)
    (name : String) (p : Point) : Prop :=
  PtOkC (ValT E den) (ValLN E den tl) (ValMN E den) FV name p

abbrev PtD (E : Term → Prop) (den : Term → V → Prop) (tl : V → Prop) (FV : Term → (Term → Bool) → Prop) : Type :=
  PtG (ValT E den) (ValLN E den tl) (ValMN E den) FV

section
variable {C : Nat → Term → Prop} {TF LF MF : Term → Prop} {TV LV MV : (Term → Bool) → Prop}
  {FV : Term → (Term → Bool) → Prop}

def denD (a : Term) (q : PtG TV LV MV FV) : Prop :=
  a = .atom "term" ∨ ∃ X, a = .map X ∧ dn q.1.1 (mapLookup X (.atom q.1.1)) q.1.2 = Bool.true

def tlD (q : PtG TV LV MV FV) : Prop := q.1.1 = "list"

theorem denD_term (q : PtG TV LV MV FV) : denD (.atom "term") q := Or.inl rfl

theorem denD_map {X : List (Term × Term)} (q : PtG TV LV MV FV) :
    denD (.map X) q ↔ dn q.1.1 (mapLookup X (.atom q.1.1)) q.1.2 = Bool.true := by
  simp [denD]

end

theorem de_nest (ef : EF nd E V den tl K) {a : Term} (ha : DE E a) {N : Nat} (h : lh a < N) : NestC (EB E N) a := by
  rcases ha with rfl | ⟨X, rfl, sX⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨X, rfl, descr_nest ef sX h⟩

/-- The plain operations on element types of the next level, below a height, at every call depth. -/
theorem nest_ops (ef : EF nd E V den tl K) (hnone : E (.map [])) {N : Nat} (hN : 0 < N) :
    ElemOk (NestC (EB E N)) (K + 8) ∧ ElemDiff (NestC (EB E N)) (K + 3) ∧ ElemFun (NestC (EB E N)) (K + 14) := by
  have none : EB E N (.map []) := ⟨hnone, by rw [lh_nil_map]; exact hN⟩
  have term : EB E N (.atom "term") := ⟨ef.term, by simp [lh]; exact hN⟩
  exact ⟨nestOk (ef.ops N hN) (ef.dops N) ((ef.jops N).mono (by omega)) (ef.funB N) none (ef.tailB N), nestDiff term K,
    nestFun (ef.ops N hN) (ef.dops N) ((ef.jops N).mono (by omega)) (ef.funB N) none (ef.tailB N)⟩

/-- Disjointness on element types of the next level, below a height, is a Boolean at every call depth. -/
theorem nest_disj (ef : EF nd E V den tl K) (hnone : E (.map [])) {N : Nat} (hN : 0 < N) :
    ElemDisj (NestC (EB E N)) (K + 8 + 3) :=
  nestDisj (ef.ops N hN) (ef.dops N) ((ef.jops N).mono (by omega)) (ef.funB N) ⟨hnone, by rw [lh_nil_map]; exact hN⟩
    (ef.tailB N)

theorem lh_term_zero : lh (.atom "term") = 0 := by simp [lh]

theorem fcOf (K : Nat) : FunC (K + 2) FunTop FVT (fun _ => True) True :=
  funTopC (by omega) ⟨.nil, fun _ => Bool.true, resp_const _, trivial⟩

/-- What the step to the next level needs: kinds of fields, function fields `Fn` whose points `FV` allows, holding
the top function type as their only fields of height zero, and the plain operations on a class `C N` of types
holding the types over those fields below each height `N`. -/
structure StepOk (nd : Term) (C : Nat → Term → Prop) (K : Nat) (Fn TF LF MF : Term → Prop)
    (TV LV MV : (Term → Bool) → Prop) (FV : Term → (Term → Bool) → Prop) : Prop where
  ks : Kinds (K + 2) TF LF MF TV LV MV
  fc : FunC (K + 2) Fn FV (fun _ => True) True
  ftop : Fn funTopT
  fz : ∀ {x}, Fn x → lh x = 0 → x = funTopT
  fvw : ∃ a ρ, Resp ρ ∧ FV a ρ
  nest : ∀ {a N}, DEG Fn TF LF MF a → lh a < N → C N a
  ops : ∀ {N}, 0 < N → ElemOk (C N) (K + 8) ∧ ElemDiff (C N) (K + 3) ∧ ElemFun (C N) (K + 14)
  jops : ∀ {N}, 0 < N → ElemDisj (C N) (K + 11)
  tz : ∀ {x}, TF x → lh x = 0 → ∃ k : Int, x = .tuple #[.integer k, .atom "open", .nil]
  lz : ∀ {x}, LF x → lh x = 0 → x = .tuple #[.integer 46675407, .atom "term", .atom "term"]
  mz : ∀ {x}, MF x → lh x = 0 → ∃ k : Int, x = .tuple #[.integer k, .atom "open", .nil]
  treal : ∀ (c : Bool) {x}, TF x → OField (PureLit nd) x → ∃ ρ, TV ρ ∧ denO x ρ = denO x (fun _ => c)

theorem tz_of {x : Term} (fx : TField E x) (z : lh x = 0) : ∃ k : Int, x = .tuple #[.integer k, .atom "open", .nil] := by
  rcases fx with ⟨k, rfl⟩ | wx
  · exact ⟨k, rfl⟩
  · have := tbdd_pos wx; omega

theorem mz_of {x : Term} (fx : MField E x) (z : lh x = 0) : ∃ k : Int, x = .tuple #[.integer k, .atom "open", .nil] := by
  rcases fx with ⟨k, rfl⟩ | wx
  · exact ⟨k, rfl⟩
  · have := mbdd_pos wx; omega

theorem lz_of (ef : EF nd E V den tl K) {x : Term} (wx : LF E x) (z : lh x = 0) :
    x = .tuple #[.integer 46675407, .atom "term", .atom "term"] := by
  rcases wx.shape with rfl | rfl | ⟨k, a, c, rfl⟩ | ⟨h, lit, c, u, d, rfl⟩
  · simp [lh] at z
  · simp [lh] at z
  · obtain ⟨k', a', c', e, ha, hc⟩ := Bdd.leaf_iff.mp wx
    obtain ⟨-, e₂, e₃⟩ := tuple3_inj e
    subst e₂ e₃
    by_cases nt : k = 46675407 ∧ a = .atom "term" ∧ c = .atom "term"
    · obtain ⟨rfl, rfl, rfl⟩ := nt; rfl
    · rw [nl_lh_leaf (ef.shape ha) (ef.shape hc) nt] at z; omega
  · obtain ⟨-, okl, -⟩ := Bdd.node_iff.mp wx
    obtain ⟨k', a', c', rfl, ha', -⟩ := okl
    rw [nl_lh_node (ef.shape ha')] at z
    omega

/-- Tuple valuations of element types hold or leave out the expansion literal of the node, as wanted. -/
theorem treal_of (ef : EF nd E V den tl K) (c : Bool) {x : Term} (fx : TField E x) (px : OField (PureLit nd) x) :
    ∃ ρ, ValT E den ρ ∧ denO x ρ = denO x (fun _ => c) := by
  rcases pure_cases px with ⟨k, rfl⟩ | rfl | rfl | ⟨e, he, rfl⟩ | ⟨j, e, c', u, d, he, rfl⟩
  · exact ⟨_, ⟨[], rfl⟩, by simp [denO_top]⟩
  · exact ⟨_, ⟨[], rfl⟩, rfl⟩
  · exact ⟨_, ⟨[], rfl⟩, rfl⟩
  · have hl : TLit E (litN e (keyOf nd)) := by
      rcases fx with ⟨k, h⟩ | wx
      · simp [litN, Term.list] at h
      · exact Bdd.leaf_iff.mp wx
    obtain ⟨⟨v₁, h₁⟩, ⟨v₀, h₀⟩⟩ := ef.litN_vals (litN_el hl) he (keyOf nd)
    cases c
    · exact ⟨_, ⟨v₀, rfl⟩, by simp [denO, isOpenTop, litN, Term.list] at h₀ ⊢; exact h₀⟩
    · exact ⟨_, ⟨v₁, rfl⟩, by simp [denO, isOpenTop, litN, Term.list] at h₁ ⊢; exact h₁⟩
  · have hl : TLit E (litN e (keyOf nd)) := by
      rcases fx with ⟨k, h⟩ | wx
      · simp at h
      · exact (Bdd.node_iff.mp wx).2.1
    obtain ⟨⟨v₁, h₁⟩, ⟨v₀, h₀⟩⟩ := ef.litN_vals (litN_el hl) he (keyOf nd)
    cases c
    · refine ⟨_, ⟨v₀, rfl⟩, ?_⟩
      simp only [litN, Term.list] at h₀
      cases c' <;> cases u <;> cases d <;> simp [denO, isOpenTop, eval, bt, litN, Term.list, h₀]
    · refine ⟨_, ⟨v₁, rfl⟩, ?_⟩
      simp only [litN, Term.list] at h₁
      cases c' <;> cases u <;> cases d <;> simp [denO, isOpenTop, eval, bt, litN, Term.list, h₁]

end

section
variable {nd : Term} {C : Nat → Term → Prop} {K : Nat} {Fn TF LF MF : Term → Prop} {TV LV MV : (Term → Bool) → Prop}
  {FV : Term → (Term → Bool) → Prop}

/-- Unions of element types of the next level. -/
theorem de_union (st : StepOk nd C K Fn TF LF MF TV LV MV FV) {a b : Term} (ha : DEG Fn TF LF MF a) (hb : DEG Fn TF LF MF b) :
    ∃ c, DEG Fn TF LF MF c ∧ (∀ m, K + 14 ≤ m → Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c) ∧
      (∀ v : PtG TV LV MV FV, denD c v ↔ denD a v ∨ denD b v) ∧ ∀ N, lh a < N → lh b < N → lh c < N := by
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · exact ⟨_, Or.inl rfl, fun m _ => union_term_l _ _, fun v => by simp [denD_term],
      fun N h _ => h⟩
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · exact ⟨_, Or.inl rfl, fun m _ => union_term_r _ _, fun v => by simp [denD_term],
      fun N _ h => h⟩
  have hN : 0 < max (lh (.map A)) (lh (.map B)) + 1 := by omega
  obtain ⟨c, -, run⟩ := (st.ops hN).2.2.union (st.nest (Or.inr ⟨A, rfl, sA⟩) (by omega))
    (st.nest (Or.inr ⟨B, rfl, sB⟩) (by omega))
  obtain ⟨U, run', sU, sem, le'⟩ := descr_union (FV := FV) st.ks.ops st.fc.toFunCOps (m := K + 14) (by omega) sA sB
  have le := le' trivial
  have e := (run (K + 15) (by omega)).symm.trans run'
  simp only [Except.ok.injEq] at e
  subst e
  refine ⟨_, Or.inr ⟨U, rfl, sU⟩, run, fun v => ?_, fun N h₁ h₂ => by omega⟩
  simp only [denD_map, sem _ _ v.2.2, Bool.or_eq_true]

/-- Intersections of element types of the next level. -/
theorem de_inter (st : StepOk nd C K Fn TF LF MF TV LV MV FV) {a b : Term} (ha : DEG Fn TF LF MF a) (hb : DEG Fn TF LF MF b) :
    ∃ c, DEG Fn TF LF MF c ∧ (∀ m, K + 8 ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) ∧
      (∀ v : PtG TV LV MV FV, denD c v ↔ denD a v ∧ denD b v) ∧ ∀ N, lh a < N → lh b < N → lh c < N := by
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · exact ⟨b, hb, fun m _ => inter_term_left _ _, fun v => by simp [denD_term], fun N _ h => h⟩
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · exact ⟨_, Or.inr ⟨A, rfl, sA⟩, fun m _ => inter_term_right _ _, fun v => by simp [denD_term],
      fun N h _ => h⟩
  have hN : 0 < max (lh (.map A)) (lh (.map B)) + 1 := by omega
  obtain ⟨c, -, run⟩ := (st.ops hN).1.inter (st.nest (Or.inr ⟨A, rfl, sA⟩) (by omega))
    (st.nest (Or.inr ⟨B, rfl, sB⟩) (by omega))
  obtain ⟨U, run', sU, sem, le'⟩ := descr_inter (FV := FV) st.ks.ops st.fc.toFunCOps (m := K + 8) (by omega) sA sB
  have le := le' trivial
  have e := (run (K + 9) (by omega)).symm.trans run'
  simp only [Except.ok.injEq] at e
  subst e
  refine ⟨_, Or.inr ⟨U, rfl, sU⟩, run, fun v => ?_, fun N h₁ h₂ => by omega⟩
  simp only [denD_map, sem _ _ v.2.2, Bool.and_eq_true]

theorem descrC_nil : DescrC Fn TF LF MF [] :=
  ⟨fun q h => by simp [mapLookup] at h, fun name w h => by simp [mapLookup] at h⟩

theorem lookup_out {X : List (Term × Term)} (sX : DescrC Fn TF LF MF X) {name : String}
    (h : name ∉ names) : mapLookup X (.atom name) = none := by
  cases hx : mapLookup X (.atom name) with
  | none => rfl
  | some x =>
    obtain ⟨name', m, e⟩ := sX.keys _ (by rw [hx]; rfl)
    simp only [Term.atom.injEq] at e
    subst e; exact absurd m h

def ptWit : PtG TV LV MV FV := ⟨("atom", (0, .nil, fun _ => Bool.true)), by simp [names],
  ⟨resp_const _, by simp, by simp, by simp, by simp⟩⟩

theorem diff_none_right (d : Dispatcher) {a : Term} (ha : DEG Fn TF LF MF a) :
    Elixir.Module.Types.Descr.«bare_difference/2» d a (.map []) = .ok a := by
  unfold Elixir.Module.Types.Descr.«bare_difference/2»
  rcases ha with rfl | ⟨A, rfl, -⟩ <;> simp [Erlang.erlang.«==/2»]

/-- Differences of element types of the next level. -/
theorem de_diff (st : StepOk nd C K Fn TF LF MF TV LV MV FV) {a b : Term} (ha : DEG Fn TF LF MF a) (hb : DEG Fn TF LF MF b) :
    ∃ c, DEG Fn TF LF MF c ∧ (∀ m, K + 6 ≤ m → Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c) ∧
      (∀ v : PtG TV LV MV FV, denD c v ↔ denD a v ∧ ¬denD b v) ∧ ∀ N, lh a < N → lh b < N → lh c < N := by
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · refine ⟨_, Or.inr ⟨[], rfl, descrC_nil⟩, fun m _ => diff_term_right _ _, fun v => ?_,
      fun N _ _ => by rw [lh_nil_map]; omega⟩
    simp [denD_map, mapLookup, dn_none, denD_term]
  by_cases nB : B = []
  · subst nB
    exact ⟨a, ha, fun m _ => diff_none_right _ ha, fun v => by simp [denD_map, mapLookup, dn_none],
      fun N h _ => h⟩
  have hN : 0 < max (lh a) (lh (.map B)) + 1 := by omega
  obtain ⟨c, -, run⟩ := (st.ops hN).2.1.diff (st.nest ha (by omega))
    (st.nest (Or.inr ⟨B, rfl, sB⟩) (by omega))
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · obtain ⟨T, term, sT, -, lT, all⟩ := termC (FV := FV) st.ks.ops st.ftop
    obtain ⟨U, run', sU, sem, le'⟩ := descr_diff (FV := FV) st.ks.ops st.fc.toFunCOps (m := K + 4) (by omega) sT sB
    have le := le' trivial
    have e := (run (K + 6) (by omega)).symm.trans
      ((diff_term_left _ term sT.static sB.static nB).trans run')
    simp only [Except.ok.injEq] at e
    subst e
    refine ⟨_, Or.inr ⟨U, rfl, sU⟩, fun m hm => run m (by omega), fun v => ?_, fun N h₁ h₂ => by omega⟩
    simp only [denD_map, sem _ _ v.2.2, all _ v.2.1 _ v.2.2, denD_term, true_and, Bool.true_and,
      Bool.not_eq_true']
    cases dn v.1.1 (mapLookup B (.atom v.1.1)) v.1.2 <;> simp
  · obtain ⟨U, run', sU, sem, le'⟩ := descr_diff (FV := FV) st.ks.ops st.fc.toFunCOps (m := K + 4) (by omega) sA sB
    have le := le' trivial
    have e := (run (K + 6) (by omega)).symm.trans run'
    simp only [Except.ok.injEq] at e
    subst e
    refine ⟨_, Or.inr ⟨U, rfl, sU⟩, fun m hm => run m (by omega), fun v => ?_, fun N h₁ h₂ => by omega⟩
    simp only [denD_map, sem _ _ v.2.2]
    cases dn v.1.1 (mapLookup A (.atom v.1.1)) v.1.2 <;> cases dn v.1.1 (mapLookup B (.atom v.1.1)) v.1.2 <;> simp

/-- Emptiness of element types of the next level, exact under safe seen sets. -/
theorem de_empty (st : StepOk nd C K Fn TF LF MF TV LV MV FV) {a : Term} (S : List (Term × Term)) (ha : DEG Fn TF LF MF a) :
    ∃ b : Bool, (∀ m, K + 8 ≤ m → Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S) = .ok (boolAtom b)) ∧
      ∀ N, lh a < N → SafeN N S → (b = Bool.true ↔ ∀ v : PtG TV LV MV FV, ¬denD a v) := by
  rcases ha with rfl | ⟨X, rfl, sX⟩
  · refine ⟨Bool.false, fun m _ => by simpa [boolAtom] using empty_term _ _, fun N _ _ => ?_⟩
    refine ⟨fun h => absurd h (by simp), fun h => absurd (denD_term ptWit) (h ptWit)⟩
  have hN : 0 < lh (.map X) + 1 := by omega
  obtain ⟨b, run⟩ := (st.ops hN).1.empty (st.nest (Or.inr ⟨X, rfl, sX⟩) (by omega)) S
  obtain ⟨b', run', ex⟩ := descr_empty st.ks st.fc trivial (m := K + 8) (by omega) sX S trivial
  have e := (run (K + 8) (by omega)).symm.trans run'
  have : b = b' := by cases b <;> cases b' <;> simp_all [boolAtom]
  subst this
  refine ⟨b, run, fun N hl hS => ?_⟩
  obtain ⟨comp, sound⟩ := ex N hl hS
  constructor
  · intro bt v hv
    have := sound bt v.1.1 v.1.2 v.2.2
    rw [denD_map, this] at hv
    cases hv
  · intro none
    refine comp fun name p ok => ?_
    by_cases m : name ∈ names
    · have := none ⟨(name, p), m, ok⟩
      simpa [denD] using this
    · rw [lookup_out sX m, dn_none]

theorem empty_map_seen (d : Dispatcher) (A : List (Term × Term)) :
    Elixir.Module.Types.Descr.«empty?/1» d (.map A) = Elixir.Module.Types.Descr.«empty_seen?/2» d (.map A) (.map []) := by
  unfold Elixir.Module.Types.Descr.«empty?/1»; rfl

theorem bool_run {r : Except Exception Term} {s b : Bool} (h₁ : r = .ok (boolAtom s)) (h₂ : r = .ok (boolAtom b)) :
    s = b := by
  have := h₁.symm.trans h₂
  cases s <;> cases b <;> simp_all [boolAtom]

/-- Optimized unions of element types of the next level, the same at every call depth. -/
theorem de_opt_unionU (st : StepOk nd C K Fn TF LF MF TV LV MV FV) {a b : Term} (S : List (Term × Term))
    (ha : DEG Fn TF LF MF a) (hb : DEG Fn TF LF MF b) : ∃ c, DEG Fn TF LF MF c ∧
      (∀ m, K + 4 ≤ m → Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map S) = .ok c) ∧
      ∀ v : PtG TV LV MV FV, denD c v ↔ denD a v ∨ denD b v := by
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · exact ⟨_, Or.inl rfl, fun _ _ => opt_union_term_left _ _ _, fun v => by simp [denD_term]⟩
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · exact ⟨_, Or.inl rfl, fun _ _ => opt_union_term_r _ _ _, fun v => by simp [denD_term]⟩
  obtain ⟨U, run, sU, sem⟩ := descr_opt_unionU st.ks.toZ st.fc sA sB S
  refine ⟨_, Or.inr ⟨U, rfl, sU⟩, fun m hm => ?_, fun v => by simp only [denD_map, sem _ _ v.2.2, Bool.or_eq_true]⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact run n (by omega)

/-- Optimized unions of element types of the next level. -/
theorem de_opt_union (st : StepOk nd C K Fn TF LF MF TV LV MV FV) {a b : Term} (S : List (Term × Term)) {m : Nat} (ha : DEG Fn TF LF MF a)
    (hb : DEG Fn TF LF MF b) (hm : K + 4 ≤ m) : ∃ c, DEG Fn TF LF MF c ∧
      Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map S) = .ok c ∧
      ∀ v : PtG TV LV MV FV, denD c v ↔ denD a v ∨ denD b v :=
  let ⟨c, hc, run, sem⟩ := de_opt_unionU st S ha hb; ⟨c, hc, run m hm, sem⟩

/-- Optimized intersections of element types of the next level, the same at every call depth. -/
theorem de_opt_interU (st : StepOk nd C K Fn TF LF MF TV LV MV FV) {a b : Term} (S : List (Term × Term))
    (ha : DEG Fn TF LF MF a) (hb : DEG Fn TF LF MF b) : ∃ c, DEG Fn TF LF MF c ∧
      (∀ m, K + 4 ≤ m → Elixir.Module.Types.Descr.«opt_intersection/3» (D m) a b (.map S) = .ok c) ∧
      ∀ v : PtG TV LV MV FV, denD c v ↔ denD a v ∧ denD b v := by
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · exact ⟨b, hb, fun _ _ => opt_inter_term_l _ _ _, fun v => by simp [denD_term]⟩
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · exact ⟨_, Or.inr ⟨A, rfl, sA⟩, fun _ _ => opt_inter_term_r _ _ _, fun v => by simp [denD_term]⟩
  obtain ⟨U, run, sU, sem⟩ := descr_opt_interU st.ks.toZ st.fc sA sB S
  refine ⟨_, Or.inr ⟨U, rfl, sU⟩, fun m hm => ?_, fun v => by simp only [denD_map, sem _ _ v.2.2, Bool.and_eq_true]⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact run n (by omega)

/-- Optimized intersections of element types of the next level. -/
theorem de_opt_inter (st : StepOk nd C K Fn TF LF MF TV LV MV FV) {a b : Term} (S : List (Term × Term)) {m : Nat} (ha : DEG Fn TF LF MF a)
    (hb : DEG Fn TF LF MF b) (hm : K + 4 ≤ m) : ∃ c, DEG Fn TF LF MF c ∧
      Elixir.Module.Types.Descr.«opt_intersection/3» (D m) a b (.map S) = .ok c ∧
      ∀ v : PtG TV LV MV FV, denD c v ↔ denD a v ∧ denD b v :=
  let ⟨c, hc, run, sem⟩ := de_opt_interU st S ha hb; ⟨c, hc, run m hm, sem⟩

/-- Optimized differences of element types of the next level, the same at every call depth. -/
theorem de_opt_diffU (st : StepOk nd C K Fn TF LF MF TV LV MV FV) {a b : Term} (S : List (Term × Term))
    (ha : DEG Fn TF LF MF a) (hb : DEG Fn TF LF MF b) : ∃ c, DEG Fn TF LF MF c ∧
      (∀ m, K + 6 ≤ m → Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c) ∧
      ∀ v : PtG TV LV MV FV, denD c v ↔ denD a v ∧ ¬denD b v := by
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · refine ⟨_, Or.inr ⟨[], rfl, descrC_nil⟩, fun _ _ => difference_term_term _ _ _, fun v => ?_⟩
    simp [denD_map, mapLookup, dn_none, denD_term]
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · by_cases nB : B = []
    · subst nB
      exact ⟨_, Or.inl rfl, fun _ _ => difference_term_none _ _, fun v => by simp [denD_map, mapLookup, dn_none, denD_term]⟩
    obtain ⟨T, term, sT, -, -, all⟩ := termC (FV := FV) st.ks.ops st.ftop
    obtain ⟨U, run, sU, sem⟩ := descr_opt_diffU st.ks.toZ st.fc sT sB S
    refine ⟨_, Or.inr ⟨U, rfl, sU⟩, fun m hm => ?_, fun v => ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
      exact (opt_diff_term_left _ _ term sT.static sB.static nB).trans (run n (by omega))
    simp only [denD_map, sem _ _ v.2.2, all _ v.2.1 _ v.2.2, denD_term, true_and, Bool.true_and]
    cases dn v.1.1 (mapLookup B (.atom v.1.1)) v.1.2 <;> simp
  · obtain ⟨U, run, sU, sem⟩ := descr_opt_diffU st.ks.toZ st.fc sA sB S
    refine ⟨_, Or.inr ⟨U, rfl, sU⟩, fun m hm => ?_, fun v => ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
      exact run n (by omega)
    simp only [denD_map, sem _ _ v.2.2]
    cases dn v.1.1 (mapLookup A (.atom v.1.1)) v.1.2 <;> cases dn v.1.1 (mapLookup B (.atom v.1.1)) v.1.2 <;> simp

/-- Optimized differences of element types of the next level. -/
theorem de_opt_diff (st : StepOk nd C K Fn TF LF MF TV LV MV FV) {a b : Term} (S : List (Term × Term)) {m : Nat} (ha : DEG Fn TF LF MF a)
    (hb : DEG Fn TF LF MF b) (hm : K + 6 ≤ m) : ∃ c, DEG Fn TF LF MF c ∧
      Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c ∧
      ∀ v : PtG TV LV MV FV, denD c v ↔ denD a v ∧ ¬denD b v :=
  let ⟨c, hc, run, sem⟩ := de_opt_diffU st S ha hb; ⟨c, hc, run m hm, sem⟩

/-- Subtyping of element types of the next level: a uniform answer, sound. -/
theorem de_sub (st : StepOk nd C K Fn TF LF MF TV LV MV FV) {a b : Term} (ha : DEG Fn TF LF MF a) (hb : DEG Fn TF LF MF b) :
    ∃ s : Bool, (∀ m, K + 14 ≤ m → Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (boolAtom s)) ∧
      (s = Bool.true → ∀ v : PtG TV LV MV FV, denD a v → denD b v) := by
  have hN : 0 < max (lh a) (lh b) + 1 := by omega
  obtain ⟨s, run⟩ := (st.ops hN).2.2.sub (st.nest ha (by omega)) (st.nest hb (by omega))
  refine ⟨s, run, fun st v hv => ?_⟩
  subst st
  have h : Elixir.Module.Types.Descr.«subtype?/2» (D (K + 14)) a b = .ok (boolAtom Bool.true) := run (K + 14) (by omega)
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · exact denD_term v
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · obtain ⟨T, term, sT, -, -, all⟩ := termC (FV := FV) st.ks.ops st.ftop
    rw [subtype_term_l term] at h
    have := descr_sub_sound st.ks st.fc trivial trivial (by omega) sT sB h v.1.1 v.1.2 v.2.2
      (all _ v.2.1 _ v.2.2)
    exact (denD_map v).mpr this
  · exact (denD_map v).mpr (descr_sub_sound st.ks st.fc trivial trivial (by omega) sA sB h v.1.1 v.1.2 v.2.2
      ((denD_map v).mp hv))

theorem descr_incl {A B : List (Term × Term)} (sA : DescrC Fn TF LF MF A)
    (h : ∀ v : PtG TV LV MV FV, denD (.map A) v → denD (.map B) v) :
    ∀ name p, PtOkC TV LV MV FV name p → dn name (mapLookup A (.atom name)) p = Bool.true →
      dn name (mapLookup B (.atom name)) p = Bool.true := by
  intro name p ok hx
  by_cases mn : name ∈ names
  · exact (denD_map ⟨(name, p), mn, ok⟩).mp (h _ ((denD_map _).mpr hx))
  · cases ha : mapLookup A (.atom name) with
    | none => rw [ha, dn_none] at hx; cases hx
    | some x =>
      obtain ⟨name', m', e⟩ := sA.keys _ (by rw [ha]; rfl)
      simp only [Term.atom.injEq] at e
      subst e; exact absurd m' mn

/-- Subtyping of element types of the next level is complete. -/
theorem de_subc (st : StepOk nd C K Fn TF LF MF TV LV MV FV) {a b : Term} (ha : DEG Fn TF LF MF a)
    (hb : DEG Fn TF LF MF b) (incl : ∀ v : PtG TV LV MV FV, denD a v → denD b v) {m : Nat} (hm : K + 14 ≤ m) :
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true") := by
  obtain ⟨T, term, sT, -, -, all⟩ := termC (FV := FV) st.ks.ops st.ftop
  have toT : ∀ v : PtG TV LV MV FV, denD (.map T) v := fun v => (denD_map v).mpr (all _ v.2.1 _ v.2.2)
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · rw [subtype_term_r term]
    rcases ha with rfl | ⟨A, rfl, sA⟩
    · rw [subtype_term_l term]
      exact descr_sub_complete st.ks.toZ st.fc trivial (by omega) sT sT fun _ _ _ h => h
    · exact descr_sub_complete st.ks.toZ st.fc trivial (by omega) sA sT (descr_incl sA fun v _ => toT v)
  · rcases ha with rfl | ⟨A, rfl, sA⟩
    · rw [subtype_term_l term]
      exact descr_sub_complete st.ks.toZ st.fc trivial (by omega) sT sB (descr_incl sT fun v _ => incl v (denD_term v))
    · exact descr_sub_complete st.ks.toZ st.fc trivial (by omega) sA sB (descr_incl sA incl)

theorem de_empty_sound (st : StepOk nd C K Fn TF LF MF TV LV MV FV) {B : List (Term × Term)}
    (sB : DescrC Fn TF LF MF B) {m : Nat} (hm : K + 8 ≤ m)
    (h : Elixir.Module.Types.Descr.«empty?/1» (D m) (.map B) = .ok (boolAtom Bool.true)) :
    ∀ v : PtG TV LV MV FV, ¬denD (.map B) v := by
  obtain ⟨b, run, ex⟩ := de_empty st [] (Or.inr ⟨B, rfl, sB⟩)
  rw [empty_map_seen] at h
  have := bool_run (run m hm) h
  subst this
  exact (ex _ (Nat.lt_succ_self _) (safeN_nil _)).mp rfl

/-- Disjointness of element types of the next level: a uniform answer, sound. -/
theorem de_disj (st : StepOk nd C K Fn TF LF MF TV LV MV FV) {a b : Term} (ha : DEG Fn TF LF MF a) (hb : DEG Fn TF LF MF b) :
    ∃ s : Bool, (∀ m, K + 14 ≤ m → Elixir.Module.Types.Descr.«disjoint?/2» (D m) a b = .ok (boolAtom s)) ∧
      (s = Bool.true → ∀ v : PtG TV LV MV FV, denD a v → denD b v → False) := by
  have hN : 0 < max (lh a) (lh b) + 1 := by omega
  obtain ⟨s, run⟩ := (st.ops hN).2.2.disj (st.nest ha (by omega)) (st.nest hb (by omega))
  refine ⟨s, run, fun st v hva hvb => ?_⟩
  subst st
  have h : Elixir.Module.Types.Descr.«disjoint?/2» (D (K + 14)) a b = .ok (boolAtom Bool.true) := run (K + 14) (by omega)
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · rw [disjoint_term_l] at h
    rcases hb with rfl | ⟨B, rfl, sB⟩
    · rw [empty_term_false] at h; simp [boolAtom] at h
    · exact de_empty_sound st sB (by omega) h v hvb
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · rw [disjoint_term_r] at h
    exact de_empty_sound st sA (by omega) h v hva
  have := descr_disj_sound st.ks st.fc trivial trivial (by omega) sA sB h v.1.1 v.1.2 v.2.2
  rw [(denD_map v).mp hva, (denD_map v).mp hvb] at this
  cases this

theorem de_resp (st : StepOk nd C K Fn TF LF MF TV LV MV FV) {e e' : Term} {v : PtG TV LV MV FV} (he : DEG Fn TF LF MF e) (he' : DEG Fn TF LF MF e')
    (h : Term.compare (Term.fuel e e') e e' = .eq) (d : denD e' v) : denD e v := by
  rcases he with rfl | ⟨A, rfl, sA⟩
  · exact denD_term v
  rcases he' with rfl | ⟨B, rfl, sB⟩
  · obtain ⟨Y, e⟩ := map_cmp_shape h; cases e
  rw [denD_map] at d ⊢
  rw [descr_congr (FV := FV) st.ks.cg st.fc.funF sA sB h v.1.1 v.1.2 v.2.2, d]

theorem noList_atom (M : List (Term × Term)) (name : String) :
    mapLookup (noList M) (.atom name) = if name = "list" then none else mapLookup M (.atom name) := by
  simp only [noList, mapLookup_remove, compareExact_eq_atom, Term.atom.injEq]

/-- Types without their list field. -/
theorem descr_noList {X : List (Term × Term)} (sX : DescrC Fn TF LF MF X) :
    DescrC Fn TF LF MF (noList X) ∧ lh (.map (noList X)) ≤ lh (.map X) ∧
      ∀ v : PtG TV LV MV FV, denD (.map (noList X)) v ↔ denD (.map X) v ∧ ¬tlD v := by
  have keys : ∀ q, (mapLookup (noList X) q).isSome → ∃ name ∈ names, q = .atom name := fun q h =>
    sX.keys q (by rw [← noList_lookup X q h]; exact h)
  refine ⟨⟨keys, fun name w h => ?_⟩, lh_descr_le keys fun name w h => ?_, fun v => ?_⟩
  · rw [noList_lookup X _ (by rw [h]; rfl)] at h; exact sX.fields name w h
  · rw [noList_lookup X _ (by rw [h]; rfl)] at h; exact lh_field_le h
  · rw [denD_map, denD_map, noList_atom]
    unfold tlD
    split <;> simp_all [dn_none]

theorem tailTerm_noList {T : List (Term × Term)} (term : Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map T))
    (name : String) : mapLookup tailTerm (.atom name) = mapLookup (noList T) (.atom name) := by
  simp only [Elixir.Module.Types.Descr.«unfolded_term/0»] at term
  cases term
  rw [noList_atom]
  simp only [mapLookup, List.find?, tailTerm, compareExact_eq_atom, Term.atom.injEq, equalExact_eq_decide]
  by_cases b : name = "bitmap" <;> by_cases t : name = "tuple" <;> by_cases f : name = "fun" <;>
    by_cases m : name = "map" <;> by_cases a : name = "atom" <;> by_cases l : name = "list" <;> simp_all

/-- `list_tail_unfold/1` of element types of the next level. -/
theorem de_tail (st : StepOk nd C K Fn TF LF MF TV LV MV FV) {e : Term} (he : DEG Fn TF LF MF e) :
    ∃ e', (∀ d, Elixir.Module.Types.Descr.«list_tail_unfold/1» d e = .ok e') ∧ DEG Fn TF LF MF e' ∧
      (∀ v : PtG TV LV MV FV, denD e' v ↔ denD e v ∧ ¬tlD v) ∧ lh e' ≤ lh e := by
  rcases he with rfl | ⟨X, rfl, sX⟩
  · obtain ⟨T', run, look⟩ := tail_term_lookup
    obtain ⟨T, term, sT, -, lT, all⟩ := termC (FV := FV) st.ks.ops st.ftop
    obtain ⟨sN, lN, semN⟩ := descr_noList (TV := TV) (LV := LV) (MV := MV) sT
    have eq : ∀ name, mapLookup T' (.atom name) = mapLookup (noList T) (.atom name) := fun name =>
      (look _).trans (tailTerm_noList term name)
    have keys : ∀ q, (mapLookup T' q).isSome → ∃ name ∈ names, q = .atom name := fun q h => by
      rw [look] at h
      rcases tailTerm_basic.keys q h with e | e | e | e | e | e <;> exact ⟨_, by simp [names], e⟩
    refine ⟨_, run, Or.inr ⟨T', rfl, keys, fun name w h => sN.fields name w (by rw [← eq]; exact h)⟩, fun v => ?_,
      lh_descr_le keys fun name w h => ?_⟩
    · rw [denD_map, eq, ← denD_map, semN v, denD_map, all _ v.2.1 _ v.2.2]
      simp [denD_term]
    · rw [eq] at h; have := lh_field_le h; rw [lh_term_zero]; omega
  · obtain ⟨sN, lN, semN⟩ := descr_noList (TV := TV) (LV := LV) (MV := MV) sX
    exact ⟨_, fun d => tail_map d X, Or.inr ⟨_, rfl, sN⟩, semN, lN⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Fusing element types of the next level. -/

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- Tuple fields that are 3-tuples are leaves: the top leaf or tuple literals. -/
theorem tfield_three {x a b c : Term} (fx : TField E x) (h : x = .tuple ⟨[a, b, c]⟩) :
    ∃ (k : Int) (tag : String) (l : List Term), x = .tuple #[.integer k, .atom tag, Term.list l] ∧
      (tag = "open" ∨ tag = "closed") ∧ (∀ e ∈ l, E e) := by
  rcases fx with ⟨k, rfl⟩ | wx
  · exact ⟨k, "open", [], rfl, Or.inl rfl, by simp⟩
  rcases wx.shape with rfl | rfl | ⟨k, y, z, rfl⟩ | ⟨h', lit, c', u, d, rfl⟩
  · cases h
  · cases h
  · obtain ⟨⟨⟨k', tag, l, e, g, els⟩, -⟩, key⟩ := Bdd.leaf_iff.mp wx
    exact ⟨k', tag, l, e, g, els⟩
  · simp at h

theorem denTF_leaf (ef : OptBase E V den K) {k : Int} {tag : String} {l : List Term} (g : tag = "open" ∨ tag = "closed")
    (hl : ∀ e ∈ l, E e) (v : List V) :
    denTF E den (.tuple #[.integer k, .atom tag, Term.list l]) v = valT E den v (.tuple #[.integer k, .atom tag, Term.list l]) := by
  by_cases top : tag = "open" ∧ l = []
  · obtain ⟨rfl, rfl⟩ := top
    have : valT E den v (.tuple #[.integer k, .atom "open", Term.list []]) = Bool.true := by
      rw [vT_lit ef g hl]
      cases v <;> simp [InT]
    rw [this]; exact denTF_top _ _
  · have nt : isOpenTop (.tuple #[.integer k, .atom tag, Term.list l]) = Bool.false := by
      cases l with
      | nil =>
        have : tag ≠ "open" := fun e => top ⟨e, rfl⟩
        simp only [Term.list]
        unfold isOpenTop
        split
        · rename_i heq; simp at heq; exact absurd heq.2 this
        · rfl
      | cons _ _ => simp [isOpenTop, Term.list]
    simp [denTF, denO, nt]

/-- A single tuple leaf, as a type of the next level. -/
theorem fused_de {k : Int} {tag : String} {l : List Term} (g : tag = "open" ∨ tag = "closed") (hl : ∀ e ∈ l, E e)
    (key : KeyOk (.tuple #[.integer k, .atom tag, Term.list l])) :
    DE E (.map [(.atom "tuple", .tuple #[.integer k, .atom tag, Term.list l])]) := by
  refine Or.inr ⟨_, rfl, fun q h => ?_, fun name w h => ?_⟩
  · simp only [mapLookup, List.find?_cons, List.find?_nil, equalExact_eq_decide] at h
    by_cases e : compareExact (fuel q (.atom "tuple")) q (.atom "tuple") = .eq
    · exact ⟨"tuple", by simp [names], (compareExact_eq_atom _ _).mp e⟩
    · simp [e] at h
  · simp only [mapLookup, List.find?_cons, List.find?_nil, compareExact_eq_atom, Term.atom.injEq, equalExact_eq_decide] at h
    by_cases e : name = "tuple"
    · subst e
      simp at h
      subst h
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))))
      by_cases top : tag = "open" ∧ l = []
      · obtain ⟨rfl, rfl⟩ := top; exact Or.inl ⟨k, rfl⟩
      · refine Or.inr (Bdd.leaf_iff.mpr ⟨⟨⟨k, tag, l, rfl, g, hl⟩, fun ⟨k', e⟩ => top ?_⟩, key⟩)
        simp only [Term.tuple.injEq] at e
        have e₁ := congrArg (fun a : Array Term => a[1]?) e
        have e₂ := congrArg (fun a : Array Term => a[2]?) e
        simp [list_eq_nil] at e₁ e₂
        exact ⟨e₁, e₂⟩
    · simp [e] at h

theorem single_other {A : List (Term × Term)} {x : Term} (size : Erlang.erlang.«map_size/1» (.map A) = .ok (.integer 1))
    (hx : mapLookup A (.atom "tuple") = some x) {name : String} (hn : name ≠ "tuple") : mapLookup A (.atom name) = none := by
  cases h : mapLookup A (.atom name) with
  | none => rfl
  | some y => exact absurd ((compareExact_eq_atom _ _).mp (size_one_keys size h hx)) (by simpa using hn)

/-- The fused single tuple leaf holds the values of both single tuple leaves. -/
theorem fused_sem (ef : EF nd E V den tl K) {A B : List (Term × Term)} {kA kB k : Int} {t : String} {lA lB l : List Term}
    (g : t = "open" ∨ t = "closed") (hA : ∀ e ∈ lA, E e) (hB : ∀ e ∈ lB, E e) (hl : ∀ e ∈ l, E e)
    (tA : mapLookup A (.atom "tuple") = some (.tuple #[.integer kA, .atom t, Term.list lA]))
    (sA : Erlang.erlang.«map_size/1» (.map A) = .ok (.integer 1))
    (tB : mapLookup B (.atom "tuple") = some (.tuple #[.integer kB, .atom t, Term.list lB]))
    (sB : Erlang.erlang.«map_size/1» (.map B) = .ok (.integer 1))
    (sem : ∀ w, InT den (t == "closed") l w ↔ InT den (t == "closed") lA w ∨ InT den (t == "closed") lB w)
    (v : PtD E den tl (FVal E den)) :
    denD (.map [(.atom "tuple", .tuple #[.integer k, .atom t, Term.list l])]) v ↔ denD (.map A) v ∨ denD (.map B) v := by
  obtain ⟨⟨name, p⟩, m, ok⟩ := v
  simp only [denD_map]
  by_cases hn : name = "tuple"
  · subst hn
    obtain ⟨w, hw⟩ := ok.2.2.2.1 rfl
    have one : mapLookup [(.atom "tuple", .tuple #[.integer k, .atom t, Term.list l])] (.atom "tuple") =
        some (.tuple #[.integer k, .atom t, Term.list l]) := by simp [mapLookup]
    rw [one, tA, tB, dn_tupleT hw, dn_tupleT hw, dn_tupleT hw, denTF_leaf ef.optBase g hl, denTF_leaf ef.optBase g hA,
      denTF_leaf ef.optBase g hB, vT_fused ef.optBase (k₁ := kA) (k₂ := kB) g g hA hB hl sem, Bool.or_eq_true]
  · have none : mapLookup [(.atom "tuple", .tuple #[.integer k, .atom t, Term.list l])] (.atom name) = none := by
      simp [mapLookup, hn]
    rw [none, single_other sA tA hn, single_other sB tB hn]
    simp [dn_none]

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Element types as the function checks use them, under seen sets above them. -/

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

theorem EF.den_none (ef : EF nd E V den tl K) (v : V) : ¬den (.map []) v := by
  obtain ⟨b, run, ex⟩ := ef.empty [] ef.none
  have r := run K (Nat.le_refl _)
  rw [empty_none_seen] at r
  have : b = Bool.true := by cases b <;> simp_all [boolAtom]
  subst this
  exact (ex 1 (by rw [lh_nil_map]; omega) (safeN_nil _)).mp rfl v

theorem EF.den_none' (ef : EF nd E V den tl K) {a : Term} (ha : E a) (none : Term.compare (Term.fuel a (.map [])) a (.map []) = .eq) (v : V) :
    ¬den a v := fun d => ef.den_none v (ef.resp ef.none ha (Lynx.Term.compare_eq_symm none) d)

theorem EF.congr (ef : EF nd E V den tl K) {N : Nat} : DenCongr (EB E N) den := by
  intro a a' ha ha' e
  funext v
  exact propext ⟨fun d => ef.resp ha'.1 ha.1 (Lynx.Term.compare_eq_symm e) d, fun d => ef.resp ha.1 ha'.1 e d⟩

/-- Emptiness of element types below a height, with no seen set, is exact. -/
theorem EF.empty0 (ef : EF nd E V den tl K) {H : Nat} {a : Term} (ha : EB E H a) {m : Nat} (hm : K ≤ m) :
    Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map []) = .ok (boolAtom (isEmpty den a)) := by
  obtain ⟨b, run, ex⟩ := ef.empty [] ha.1
  rw [run m hm]
  congr 2
  cases b
  · symm; exact Bool.eq_false_iff.mpr fun h => by
      have := (ex H ha.2 (safeN_nil H)).mpr ((isEmpty_iff den a).mp h); cases this
  · symm; exact (isEmpty_iff den a).mpr ((ex H ha.2 (safeN_nil H)).mp rfl)

theorem bool_bp {s : Bool} {p : Prop} (h : s = Bool.true ↔ p) : s = bp p := by
  cases s
  · symm; exact bp_false.mpr fun hp => absurd (h.mpr hp) (by decide)
  · symm; exact bp_true.mpr (h.mp rfl)

/-- Element types below the height `H` are element types of the function checks under seen sets above them, given
complete subtyping. -/
theorem felem (ef : EF nd E V den tl K)
    (subc : ∀ {a b}, E a → E b → (∀ v, den a v → den b v) → ∀ m, K ≤ m →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true"))
    {H : Nat} (one : 1 ≤ H) {S : List (Term × Term)} (hS : SafeN H S) : FunElem (EB E H) den K (.map S) where
  phi := {
    inter := fun ha hb => let ⟨c, hc, run, sem, h⟩ := ef.inter ha.1 hb.1; ⟨c, ⟨hc, h H ha.2 hb.2⟩, run, sem⟩
    diff := fun ha hb => let ⟨c, hc, run, sem, h⟩ := ef.diff ha.1 hb.1; ⟨c, ⟨hc, h H ha.2 hb.2⟩, run, sem⟩
    empty := fun {a} ha m hm => by
      obtain ⟨b, run, ex⟩ := ef.empty S ha.1
      rw [run m hm]
      congr 2
      cases b
      · symm; exact Bool.eq_false_iff.mpr fun h => by
          have := (ex H ha.2 hS).mpr ((isEmpty_iff den a).mp h); cases this
      · symm; exact (isEmpty_iff den a).mpr ((ex H ha.2 hS).mp rfl)
    congr := ef.congr }
  empty0 := fun ha m hm => ef.empty0 ha hm
  empty1 := fun ha m hm => by rw [empty1_static (ef.static ha.1)]; exact ef.empty0 ha hm
  union := fun ha hb => let ⟨c, hc, run, sem, h⟩ := ef.union ha.1 hb.1; ⟨c, ⟨hc, h H ha.2 hb.2⟩, run, sem⟩
  neg := fun {a} ha => by
    rcases ef.static ha.1 with rfl | ⟨X, rfl, -⟩ | ⟨r, x', st, rfl⟩
    · refine ⟨.map [], ⟨ef.none, by rw [lh_nil_map]; omega⟩, fun m _ => by
        unfold Elixir.Module.Types.Descr.«bare_negation/1»; rfl, fun v => ?_⟩
      exact ⟨fun d => absurd d (ef.den_none v), fun d => absurd (ef.den_term v) d⟩
    all_goals
      obtain ⟨c, hc, run, sem, h⟩ := ef.diff ef.term ha.1
      exact ⟨c, ⟨hc, h H (by simp [lh]; omega) ha.2⟩, fun m hm => by
        unfold Elixir.Module.Types.Descr.«bare_negation/1»; exact run m hm,
        fun v => by rw [sem]; exact ⟨fun h => h.2, fun h => ⟨ef.den_term v, h⟩⟩⟩
  sub := fun {a b} ha hb m hm => by
    obtain ⟨s, run, sound⟩ := ef.sub ha.1 hb.1
    rw [run m hm]
    congr 2
    cases s
    · symm; refine bp_false.mpr fun incl => ?_
      have := (run m hm).symm.trans (subc ha.1 hb.1 incl m hm)
      simp [boolAtom] at this
    · symm; exact bp_true.mpr (sound rfl)
  disj := fun ha hb => let ⟨s, run, sound⟩ := ef.disj ha.1 hb.1; ⟨s, run, sound⟩
  sdisj := fun ha hb => let ⟨s, run, ex⟩ := ef.sdisj S ha.1 hb.1
    ⟨s, run, fun h v da db => (ex H ha.2 hb.2 hS).mp h v da db⟩
  term := ⟨⟨ef.term, by simp [lh]; omega⟩, ef.den_term⟩
  none := ⟨⟨ef.none, by rw [lh_nil_map]; omega⟩, ef.den_none⟩
  ssub := fun {a b} ha hb m hm => by
    obtain ⟨s, run, ex⟩ := ef.esub S ha.1 hb.1
    rw [Elixir.Module.Types.Descr.«subtype_static?/3».eq_def]
    by_cases same : compareExact (fuel b a) b a = .eq
    · have : bp (∀ v, den a v → den b v) = Bool.true :=
        bp_true.mpr fun v hv => ef.resp hb.1 ha.1 (compare_eq_of_compareExact_eq _ _ same) hv
      simp [Erlang.erlang.«=:=/2», same, this, boolAtom]
    · simp [Erlang.erlang.«=:=/2», same, run m hm, bool_bp (ex H ha.2 hb.2 hS)]
  gsub := fun {a b} ha hb m hm => by
    obtain ⟨s, run, ex⟩ := ef.gsub S ha.1 hb.1
    rw [run m hm, bool_bp (ex H ha.2 hb.2 hS)]

end

/-! Domains of arrows of element types: tuple types of them, standing for the lists of values they hold. -/

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- Domains of arrows of element types below the height `H`: tuple types of the next level, no higher than `H`. -/
def DomA (E : Term → Prop) (H : Nat) (t : Term) : Prop :=
  TupC (EB E H) t ∧ ∃ X, t = .map X ∧ DescrC FunTop (TField E) (LF E) (MField E) X ∧ lh (.map X) ≤ H

/-- The lists of values a domain holds. -/
def ddenA (E : Term → Prop) (den : Term → V → Prop) (t : Term) (x : List V) : Prop :=
  ∃ X, t = .map X ∧ dn "tuple" (mapLookup X (.atom "tuple")) (0, .nil, valT E den x) = Bool.true

theorem inT_dom : ∀ (l : List Term) (x : List V), InT den Bool.true l x ↔ FunSem.InDomR (l.map den) x
  | [], [] => by simp [InT, FunSem.InDomR]
  | [], _ :: _ => by simp [InT, FunSem.InDomR]
  | _ :: _, [] => by simp [InT, FunSem.InDomR]
  | e :: l, v :: x => by simp only [InT, List.map_cons, FunSem.InDomR, inT_dom l x]

/-- The domain of arguments: the closed tuple of them, keyed as Descr keys closed literals. -/
theorem args_domain_key (l : List Term) (hl : ∀ e ∈ l, Static e) : ∃ k : Int,
    Elixir.Module.Types.Descr.«args_to_domain/1» (Term.list l) =
      .ok (.map [(.atom "tuple", .tuple #[.integer k, .atom "closed", Term.list l])]) ∧
    KeyOk (.tuple #[.integer k, .atom "closed", Term.list l]) := by
  obtain ⟨se, run⟩ := descr_fields l hl [] [] Bool.false
  obtain ⟨k, leaf, key⟩ := leaf_new_key "closed" (Or.inr rfl) l
  refine ⟨k, ?_, key⟩
  have rev : Erlang.lists.«reverse/1» (Term.list l.reverse) = .ok (Term.list l) := by
    simpa using reverse1_list l.reverse
  simp only [Term.list, List.append_nil, boolAtom_false] at run
  unfold Elixir.Module.Types.Descr.«args_to_domain/1»
  cases l <;> simp_all [Erlang.erlang.«is_list/1», Elixir.Module.Types.Descr.«tuple/1»,
    Elixir.Module.Types.Descr.«tuple_descr/2», Elixir.Module.Types.Descr.«tuple_descr_static/2»,
    Elixir.Module.Types.Descr.«tuple_new/2», Term.list]

theorem lh_closed_le {k : Int} {l : List Term} {H : Nat} (one : 1 ≤ H) (hl : ∀ e ∈ l, lh e < H) :
    lh (.tuple #[.integer k, .atom "closed", Term.list l]) ≤ H := by
  by_cases ne : ExpEls "closed" l
  · obtain ⟨-, r, a, rfl⟩ := ne
    have : lh (.tuple ⟨[.integer r, .tuple ⟨[.atom "var", .atom "t"]⟩, .map a]⟩) = 1 := by rw [lh]
    simp only [Term.list]
    rw [show (#[Term.integer k, .atom "closed", .cons (.atom "term") (.cons (.tuple #[.integer r, .tuple #[.atom "var", .atom "t"], .map a]) .nil)] :
      Array Term) = ⟨[Term.integer k, .atom "closed", .cons (.atom "term") (.cons (.tuple ⟨[.integer r, .tuple ⟨[.atom "var", .atom "t"]⟩, .map a]⟩) .nil)]⟩
      from rfl, lh_nodeLit, this]
    exact one
  · rw [lh_lit (Or.inr rfl) (by simp) ne]
    have := lh_list_le l (M := H - 1) fun e me => by have := hl e me; omega
    omega

theorem tupC_keys {H : Nat} {X : List (Term × Term)} (h : TupC (EB E H) (.map X)) {name : String} (ne : name ≠ "tuple") :
    mapLookup X (.atom name) = Option.none := by
  obtain ⟨X', e, -, keys⟩ := h
  simp only [Term.map.injEq] at e
  subst e
  cases hx : mapLookup X (.atom name) with
  | none => rfl
  | some x =>
    have := keys _ (by rw [hx]; rfl)
    simp only [Term.atom.injEq] at this
    exact absurd this ne

/-- Emptiness of domains: exact under seen sets above them, or keyed by an arity, as high. -/
theorem domA_empty (ef : EF nd E V den tl K) {H : Nat} {a : Term} (ha : DomA E H a) (S : List (Term × Term))
    (hS : SafeT (H + 1) S) {m : Nat} (hm : K + 1 ≤ m) :
    Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S) = .ok (boolAtom (bp (∀ x, ¬ddenA E den a x))) := by
  obtain ⟨tc, X, rfl, sX, lX⟩ := ha
  by_cases ne : X = []
  · subst ne
    rw [empty_none_seen]
    have : bp (∀ x, ¬ddenA E den (.map []) x) = Bool.true := bp_true.mpr fun x ⟨Y, e, d⟩ => by
      simp only [Term.map.injEq] at e; subst e; simp [mapLookup, dn_none] at d
    rw [this]; rfl
  obtain ⟨xt, hxt⟩ : ∃ xt, mapLookup X (.atom "tuple") = some xt := by
    cases X with
    | nil => exact absurd rfl ne
    | cons e rest =>
      obtain ⟨X', eX, -, keys⟩ := tc
      simp only [Term.map.injEq] at eX
      have h1 : (mapLookup (e :: rest) e.1).isSome := by simp [mapLookup]
      have q := keys e.1 (by rw [← eX]; exact h1)
      rw [q] at h1
      exact Option.isSome_iff_exists.mp h1
  have fx : TField E xt := fieldC_tuple (sX.fields "tuple" xt hxt)
  obtain ⟨bt, run, ex⟩ := tuple_empty_exact ef fx S
  have lt : lh xt < H + 1 := by have := lh_field_le hxt; omega
  have r := descr_empty_run (D m) (S := .map S) (bt := bt) (bm := Bool.true) (bl := Bool.true) (bf := Bool.true)
    sX.static ne (fun x h => by rw [hxt] at h; cases h; exact run m hm)
    (fun x h => by rw [tupC_keys (name := "map") tc (by decide)] at h; cases h)
    (fun x h => by rw [tupC_keys (name := "list") tc (by decide)] at h; cases h)
    (fun x h => by rw [tupC_keys (name := "fun") tc (by decide)] at h; cases h)
  rw [r, tupC_keys (name := "atom") tc (by decide), tupC_keys (name := "bitmap") tc (by decide),
    tupC_keys (name := "map") tc (by decide), tupC_keys (name := "list") tc (by decide),
    tupC_keys (name := "fun") tc (by decide), hxt]
  simp only [Option.isSome_none, Bool.not_false, Bool.true_and, Option.isNone_some, Bool.false_or, Option.isNone_none,
    Bool.true_or, Bool.and_true]
  congr 2
  have sem : (∀ x, ¬ddenA E den (.map X) x) ↔ ∀ v, denTF E den xt v = Bool.false := by
    constructor
    · intro h v
      cases hv : denTF E den xt v
      · rfl
      · exact absurd ⟨X, rfl, by rw [hxt, dn_tupleT rfl]; exact hv⟩ (h v)
    · rintro h x ⟨Y, e, d⟩
      simp only [Term.map.injEq] at e; subst e
      rw [hxt, dn_tupleT rfl, h x] at d; cases d
  cases bt
  · symm; refine bp_false.mpr fun h => ?_
    have := (ex (H + 1) lt hS).mpr (sem.mp h); cases this
  · symm; exact bp_true.mpr (sem.mpr ((ex (H + 1) lt hS).mp rfl))

theorem safeT_nil (N : Nat) : SafeT N [] := fun _ h => by simp at h

/-- Points of tuple fields at the values `x`. -/
theorem ptTup' (ef : EF nd E V den tl K) (x : List V) :
    PtOkC (ValT E den) (ValLN E den tl) (ValMN E den) FVT "tuple" (0, .nil, valT E den x) :=
  ptOk_tuple (kinds ef) ⟨x, rfl⟩

/-- Subtyping of domains under seen sets above them, or keyed by an arity, as high, compares the lists of values
they hold. -/
theorem domA_ssub (ef : EF nd E V den tl K) {H : Nat} {a b : Term} (ha : DomA E H a) (hb : DomA E H b)
    (S : List (Term × Term)) (hS : SafeT (H + 1) S) {s : Bool} {m : Nat} (hm : K + 6 ≤ m)
    (run : Elixir.Module.Types.Descr.«subtype_static?/3» (D m) a b (.map S) = .ok (boolAtom s)) :
    s = bp (∀ x, ddenA E den a x → ddenA E den b x) := by
  obtain ⟨tA, X, rfl, sX, lX⟩ := ha
  obtain ⟨tB, Y, rfl, sY, lY⟩ := hb
  have ddenM : ∀ {X : List (Term × Term)} (x : List V), ddenA E den (.map X) x ↔
      dn "tuple" (mapLookup X (.atom "tuple")) (0, .nil, valT E den x) = Bool.true := by
    intro X x
    constructor
    · rintro ⟨U', e, d⟩; simp only [Term.map.injEq] at e; subst e; exact d
    · intro h; exact ⟨X, rfl, h⟩
  -- inclusion of domains is inclusion of their tuple fields at every point
  have incl : (∀ x, ddenA E den (.map X) x → ddenA E den (.map Y) x) ↔
      ∀ name p, PtOkC (ValT E den) (ValLN E den tl) (ValMN E den) FVT name p →
        dn name (mapLookup X (.atom name)) p = Bool.true → dn name (mapLookup Y (.atom name)) p = Bool.true := by
    constructor
    · intro h name p ok hx
      by_cases nt : name = "tuple"
      · subst nt
        obtain ⟨v, ev⟩ := ok.2.2.2.1 rfl
        have hp : p = (p.1, p.2.1, valT E den v) := by rw [← ev]
        cases hX : mapLookup X (.atom "tuple") with
        | none => rw [hX, dn_none] at hx; cases hx
        | some x =>
          rw [hX, dn_tupleT ev] at hx
          have := (ddenM v).mp (h v ((ddenM v).mpr (by rw [hX, dn_tupleT rfl]; exact hx)))
          cases hY : mapLookup Y (.atom "tuple") with
          | none => rw [hY, dn_none] at this; cases this
          | some y => rw [hY, dn_tupleT rfl] at this; rw [dn_tupleT ev]; exact this
      · rw [tupC_keys tA nt, dn_none] at hx; cases hx
    · intro h x hx
      exact (ddenM x).mpr (h "tuple" _ (ptTup' ef x) ((ddenM x).mp hx))
  rw [Elixir.Module.Types.Descr.«subtype_static?/3».eq_def] at run
  by_cases same : compareExact (fuel (.map Y) (.map X)) (.map Y) (.map X) = .eq
  · simp [Erlang.erlang.«=:=/2», same] at run
    have : s = Bool.true := by revert run; cases s <;> simp [boolAtom]
    subst this
    symm; refine bp_true.mpr (incl.mpr fun name p ok hx => ?_)
    rw [descr_congr (FV := FVT) (kinds ef).cg (fcOf (K + 2)).funF sY sX (compare_eq_of_compareExact_eq _ _ same) name p ok]
    exact hx
  simp [Erlang.erlang.«=:=/2», same] at run
  have ex : ∀ name, (mapLookup X (.atom name)).isSome →
      KeyEx (ValT E den) (ValLN E den tl) (ValMN E den) FVT (FieldC FunTop (TField E) (LF E) (MField E) name) m S
        (H + 1) name := by
    intro name hn w fw lw
    by_cases nt : name = "tuple"
    · subst nt
      obtain ⟨bt, rt, et⟩ := tuple_empty_exact ef (fieldC_tuple fw) S
      have e := et (H + 1) lw hS
      refine ⟨bt, by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using rt m (by omega), fun h => ?_, fun h p ok => ?_⟩
      · refine e.mpr fun v => ?_
        have := h _ (ptTup' ef v)
        rwa [dn_tupleT rfl] at this
      · obtain ⟨v, ev⟩ := ok.2.2.2.1 rfl
        rw [dn_tupleT ev]; exact e.mp h v
    · rw [tupC_keys tA nt] at hn; cases hn
  rw [propext incl]
  apply bool_bp
  constructor
  · intro hs
    subst hs
    exact descr_edsub_sound_ex (kinds ef).toZ (fcOf (K + 2)) trivial (m := m) (by omega) sX sY (by omega) (by omega) ex run
  · intro h
    have := descr_edsub_complete_ex (kinds ef).toZ (fcOf (K + 2)) trivial (m := m) (by omega) sX sY (by omega) (by omega)
      ex h
    rw [this] at run
    revert run; cases s <;> simp [boolAtom]

/-- Points of tuple fields at the values `x`. -/
theorem ptTup (ef : EF nd E V den tl K) (x : List V) :
    PtOkC (ValT E den) (ValLN E den tl) (ValMN E den) FVT "tuple" (0, .nil, valT E den x) :=
  ptOk_tuple (kinds ef) ⟨x, rfl⟩

/-- Domains of arrows of element types below the height `H` are domains of the function checks under seen sets
above them, or keyed by an arity, as high. -/
theorem fdom (ef : EF nd E V den tl K) {H : Nat} (one : 1 ≤ H) {S : List (Term × Term)} (hS : SafeT (H + 1) S) :
    FunDom (DomA E H) (EB E H) den (ddenA E den) (K + 6) (.map S) := by
  have hnone : EB E H (.map []) := ⟨ef.none, by rw [lh_nil_map]; omega⟩
  have dm := domOk (ef.ops H (by omega)) (ef.dops H) (ef.funB H) hnone (ef.tailB H)
  have sem2 : ∀ {X Y : List (Term × Term)} {U : List (Term × Term)} (f : Bool → Bool → Bool),
      (∀ name p, PtOkC (ValT E den) (ValLN E den tl) (ValMN E den) FVT name p →
        dn name (mapLookup U (.atom name)) p = f (dn name (mapLookup X (.atom name)) p) (dn name (mapLookup Y (.atom name)) p)) →
      ∀ x, ddenA E den (.map U) x ↔ f (dn "tuple" (mapLookup X (.atom "tuple")) (0, .nil, valT E den x))
        (dn "tuple" (mapLookup Y (.atom "tuple")) (0, .nil, valT E den x)) = Bool.true := by
    intro X Y U f sem x
    constructor
    · rintro ⟨U', e, d⟩
      simp only [Term.map.injEq] at e; subst e
      rw [← sem _ _ (ptTup ef x)]; exact d
    · intro h; exact ⟨U, rfl, by rw [sem _ _ (ptTup ef x)]; exact h⟩
  have ddenM : ∀ {X : List (Term × Term)} (x : List V), ddenA E den (.map X) x ↔
      dn "tuple" (mapLookup X (.atom "tuple")) (0, .nil, valT E den x) = Bool.true := by
    intro X x
    constructor
    · rintro ⟨U', e, d⟩; simp only [Term.map.injEq] at e; subst e; exact d
    · intro h; exact ⟨X, rfl, h⟩
  refine ⟨fun l _ hl => ?_, ⟨⟨dm.none, [], rfl, descrC_nil, by rw [lh_nil_map]; omega⟩, fun x ⟨Y, e, d⟩ => ?_⟩,
    fun ha => dm.isMap ha.1, fun {a b} ha hb => ?_, fun {a b} ha hb => ?_, fun {a b} ha hb => ?_,
    fun ha m hm => domA_empty ef ha [] (safeT_nil _) (by omega), fun ha m hm => domA_empty ef ha S hS (by omega),
    fun {a b} ha hb m hm => ?_⟩
  rotate_right
  · obtain ⟨s, run⟩ := dm.sub ha.1 hb.1 S
    rw [run m (by omega), domA_ssub ef ha hb S hS (by omega) (run m (by omega))]
  · obtain ⟨k, run, key⟩ := args_domain_key l fun e me => ef.static (hl e me).1
    obtain ⟨t, tc, run'⟩ := dm.dom l hl
    rw [run] at run'; cases run'
    have look : ∀ q, mapLookup [(Term.atom "tuple", Term.tuple #[.integer k, .atom "closed", Term.list l])] q =
        if compareExact (fuel q (.atom "tuple")) q (.atom "tuple") = .eq then some (.tuple #[.integer k, .atom "closed", Term.list l])
        else Option.none := by
      intro q; by_cases e : compareExact (fuel q (.atom "tuple")) q (.atom "tuple") = .eq <;> simp [mapLookup, e]
    have lit : TLit E (.tuple #[.integer k, .atom "closed", Term.list l]) :=
      ⟨⟨⟨k, "closed", l, rfl, Or.inr rfl, fun e me => (hl e me).1⟩, fun ⟨_, e⟩ => by simp at e⟩, key⟩
    refine ⟨_, ⟨tc, _, rfl, ⟨fun q h => ?_, fun name w h => ?_⟩, ?_⟩, run, fun x => ?_⟩
    · rw [look] at h; split at h
      · rename_i e; exact ⟨"tuple", by simp [names], (compareExact_eq_atom _ _).mp e⟩
      · simp at h
    · rw [look] at h; split at h
      · rename_i e
        simp only [atom_compareExact_eq, Term.atom.injEq] at e
        subst e
        simp at h; subst h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Bdd.leaf_iff.mpr lit)⟩))))
      · simp at h
    · refine lh_map_le.mpr fun e me => ?_
      simp only [mapEntries_singleton, List.mem_singleton] at me
      subst me
      exact lh_closed_le one fun e me => (hl e me).2
    · rw [ddenM, show mapLookup [(Term.atom "tuple", Term.tuple #[.integer k, .atom "closed", Term.list l])] (.atom "tuple") =
          some (.tuple #[.integer k, .atom "closed", Term.list l]) by simp [mapLookup], dn_tupleT rfl,
        denTF_leaf ef.optBase (Or.inr rfl) (fun e me => (hl e me).1), vT_lit ef.optBase (Or.inr rfl) (fun e me => (hl e me).1)]
      exact inT_dom l x
  · simp only [Term.map.injEq] at e; subst e; simp [mapLookup, dn_none] at d
  · obtain ⟨c, tc, run⟩ := dm.union ha.1 hb.1
    obtain ⟨-, A, rfl, sA, lA⟩ := ha
    obtain ⟨-, B, rfl, sB, lB⟩ := hb
    obtain ⟨U, run', sU, sem, le⟩ := descr_union (kinds ef).ops (fcOf (K + 2)).toFunCOps (m := K + 7) (by omega) sA sB
    rw [run (K + 8) (by omega)] at run'; cases run'
    refine ⟨_, ⟨tc, U, rfl, sU, by have := le trivial; omega⟩, fun m hm => run m (by omega), fun x => ?_⟩
    rw [sem2 (· || ·) sem x, ddenM, ddenM, Bool.or_eq_true]
  · obtain ⟨c, tc, run⟩ := dm.inter ha.1 hb.1
    obtain ⟨-, A, rfl, sA, lA⟩ := ha
    obtain ⟨-, B, rfl, sB, lB⟩ := hb
    obtain ⟨U, run', sU, sem, le⟩ := descr_inter (kinds ef).ops (fcOf (K + 2)).toFunCOps (m := K + 7) (by omega) sA sB
    rw [run (K + 8) (by omega)] at run'; cases run'
    refine ⟨_, ⟨tc, U, rfl, sU, by have := le trivial; omega⟩, fun m hm => run m (by omega), fun x => ?_⟩
    rw [sem2 (· && ·) sem x, ddenM, ddenM, Bool.and_eq_true]
  · obtain ⟨c, tc, run⟩ := dm.diff ha.1 hb.1
    obtain ⟨-, A, rfl, sA, lA⟩ := ha
    obtain ⟨-, B, rfl, sB, lB⟩ := hb
    obtain ⟨U, run', sU, sem, le⟩ := descr_diff (kinds ef).ops (fcOf (K + 2)).toFunCOps (m := K + 6) (by omega) sA sB
    rw [run (K + 8) (by omega)] at run'; cases run'
    refine ⟨_, ⟨tc, U, rfl, sU, by have := le trivial; omega⟩, fun m hm => run m (by omega), fun x => ?_⟩
    rw [sem2 (fun a b => a && !b) sem x, ddenM, ddenM]
    simp

end

/-! Emptiness of function types of element types: exact on functions, under seen sets above them. -/

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

theorem FunElem.mono {E : Term → Prop} {den : Term → V → Prop} {K K' : Nat} {seen : Term}
    (fe : FunElem E den K seen) (le : K ≤ K') : FunElem E den K' seen where
  phi := {
    inter := fun ha hb => let ⟨c, hc, run, sem⟩ := fe.phi.inter ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩
    diff := fun ha hb => let ⟨c, hc, run, sem⟩ := fe.phi.diff ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩
    empty := fun ha m hm => fe.phi.empty ha m (by omega)
    congr := fe.phi.congr }
  union := fun ha hb => let ⟨c, hc, run, sem⟩ := fe.union ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩
  neg := fun ha => let ⟨c, hc, run, sem⟩ := fe.neg ha; ⟨c, hc, fun m hm => run m (by omega), sem⟩
  sub := fun ha hb m hm => fe.sub ha hb m (by omega)
  disj := fun ha hb => let ⟨s, run, sem⟩ := fe.disj ha hb; ⟨s, fun m hm => run m (by omega), sem⟩
  sdisj := fun ha hb => let ⟨s, run, sem⟩ := fe.sdisj ha hb; ⟨s, fun m hm => run m (by omega), sem⟩
  term := fe.term
  none := fe.none
  empty0 := fun ha m hm => fe.empty0 ha m (by omega)
  empty1 := fun ha m hm => fe.empty1 ha m (by omega)
  ssub := fun ha hb m hm => fe.ssub ha hb m (by omega)
  gsub := fun ha hb m hm => fe.gsub ha hb m (by omega)

theorem EF.congrE (ef : EF nd E V den tl K) : DenCongr E den := by
  intro a a' ha ha' e
  funext v
  exact propext ⟨fun d => ef.resp ha' ha (Lynx.Term.compare_eq_symm e) d, fun d => ef.resp ha ha' e d⟩

theorem fresh_arities : ∀ (R : List (Term × Term)), ∃ n : Nat, ∀ m, n ≤ m → mapLookup R (.integer m) = Option.none
  | [] => ⟨0, fun _ _ => rfl⟩
  | e :: R => by
    obtain ⟨n, hn⟩ := fresh_arities R
    obtain ⟨j, hj⟩ : ∃ j : Nat, ∀ m : Nat, j ≤ m → e.1 ≠ .integer m := by
      cases h : e.1 with
      | integer i => exact ⟨i.toNat + 1, fun m hm e' => by simp only [Term.integer.injEq] at e'; omega⟩
      | _ => exact ⟨0, fun m _ e' => by cases e'⟩
    refine ⟨max n j, fun m hm => ?_⟩
    have ne : ¬compareExact (fuel (.integer (m : Int)) e.1) (.integer (m : Int)) e.1 = .eq := by
      rw [integer_compareExact_eq]; exact hj m (by omega)
    simpa [mapLookup, List.find?_cons, ne] using hn m (by omega)

theorem posOk_of {E' : Term → Prop} {n : Nat} {P : List (Term × List Term × Term)}
    (h : ∀ p ∈ P, FunLit E' n (.tuple #[p.1, Term.list p.2.1, p.2.2])) : PosOk E' n P := by
  intro p mp
  obtain ⟨k, args, ret, e, len, ha, hr⟩ := h p mp
  obtain ⟨-, el, er⟩ := enc_inj e
  rw [el, er]
  exact ⟨ha, hr, by omega⟩

theorem not_seen_any {N : Nat} {S : List (Term × Term)} (hS : SafeN N S) {h x : Term} (hx : lh x < N) :
    S.any (fun e => decide (Term.compareExact (Term.fuel (.cons h x) e.1) (.cons h x) e.1 = .eq)) = Bool.false := by
  simp only [List.any_eq_false, decide_eq_true_eq]
  intro e me hit
  obtain ⟨h', b, e₁, one, hb⟩ := hS e me
  rw [e₁, compareExact_cons, Ordering.then_eq_eq] at hit
  have := lh_exact _ _ _ (Nat.lt_succ_self _) hit.2
  omega

/-- Function types of element types decide whether they hold functions, under seen sets above them, given
complete subtyping of element types. -/
theorem funA_empty (ef : EF nd E V den tl K)
    (subc : ∀ {a b}, E a → E b → (∀ v, den a v → den b v) → ∀ m, K ≤ m →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true"))
    {x : Term} (fx : FunA E x) (S : List (Term × Term)) :
    ∃ b : Bool, (∀ m, K + 11 ≤ m → Elixir.Module.Types.Descr.«fun_empty?/2» (D m) x (.map S) = .ok (boolAtom b)) ∧
      ∀ N, lh x < N → SafeN N S → (b = Bool.true ↔ ∀ (n : Nat) (g : List (FunSem.Row V)),
        (∀ r ∈ g, FunSem.ValidRow n r) → arityOf x (.integer n) (valF E den g) = Bool.false) := by
  have fx' := fx
  obtain ⟨p, R, rfl, ne, bR, kR⟩ := fx'
  -- Totality, for any seen set.
  generalize hH0 : lh (.tuple #[.atom (if p then "union" else "negation"), .map R]) + 1 = H0
  have hnone : EB E H0 (.map []) := ⟨ef.none, by rw [lh_nil_map]; omega⟩
  have ff : FField (EB E H0) (.tuple #[.atom (if p then "union" else "negation"), .map R]) := by
    refine ⟨p, R, rfl, fun q v h => ?_⟩
    obtain ⟨n, hn⟩ := kR q (by rw [h]; rfl)
    have le : lh v ≤ lh (.tuple #[.atom (if p then "union" else "negation"), .map R]) := by
      rw [lh_tag]; exact lookup_lh h
    refine (litB_of (bR q v h) hn).mono fun t ht => ⟨n, hn, funLit_mono (fun a ha => ⟨ha.1, ?_⟩) ht⟩
    have := ha.2; omega
  obtain ⟨b₀, run₀⟩ := fun_total ((ef.ops H0 (by omega)).mono (by omega : K ≤ K + 3)) ((ef.dops H0).mono (by omega))
    ((ef.funB H0).mono (by omega)) (ef.jops H0) (Nat.le_refl _)
    (domOk (ef.ops H0 (by omega)) (ef.dops H0) (ef.funB H0) hnone (ef.tailB H0)) hnone ff S
  refine ⟨b₀, fun m hm => run₀ m (by omega), fun N hx hS => ?_⟩
  cases p
  · have : b₀ = Bool.false := by
      have := run₀ (K + 8) (Nat.le_refl _)
      unfold Elixir.Module.Types.Descr.«fun_empty?/2» at this
      cases b₀ <;> simp_all [boolAtom]
    subst this
    obtain ⟨n₀, hn₀⟩ := fresh_arities R
    refine ⟨fun h => (by cases h), fun h => ?_⟩
    have := h n₀ [] (by simp)
    simp [arityOf, hn₀ n₀ (Nat.le_refl _)] at this
  · have hl : ∀ b n t, LitB E b n t → FunLit E n t := fun _ _ _ h => funLit_mono (fun a ha => ha.1) h
    have hR : ∀ e ∈ mapEntries R, ∃ n : Nat, e.1 = .integer n ∧ Bdd (LitB E e.2 n) e.2 := by
      intro e me
      have h := mapLookup_of_mem_mapEntries me
      obtain ⟨n, hn⟩ := kR e.1 (by rw [h]; rfl)
      exact ⟨n, hn, litB_of (bR _ _ h) hn⟩
    have below : ∀ e ∈ mapEntries R, lh e.2 < N := by
      intro e me
      have := le_lh_map me
      rw [lh_tag] at hx
      omega
    obtain ⟨b₁, run₁, sem₁⟩ := fun_union_sem (K := K + 9) ef.congrE R S (LitB E) hl hR
      (fun e me => not_seen_any hS (below e me)) (by
        intro e me n hn P N' hP hN LP LN
        have one : 1 ≤ lh e.2 := fbdd_pos (bR _ _ (mapLookup_of_mem_mapEntries me)) fun _ ht => funArity_shape ht
        have hS' : SafeN (lh e.2) (S ++ [(.cons e.1 e.2, .atom "true")]) := by
          intro s ms
          rcases mem_put_seen.mp ms with rfl | ms
          · exact ⟨e.1, e.2, rfl, one, Nat.le_refl _⟩
          · obtain ⟨h', b', e₁, one', hb'⟩ := hS s ms
            exact ⟨h', b', e₁, one', by have := below e me; omega⟩
        have hT : SafeT (lh e.2 + 1) (S ++ [(.cons e.1 e.2, .atom "true")]) := by
          intro s ms
          rcases mem_put_seen.mp ms with rfl | ms
          · exact ⟨e.1, e.2, rfl, one, Or.inr ⟨⟨n, hn⟩, Nat.le_refl _⟩⟩
          · obtain ⟨h', b', e₁, one', hb'⟩ := hS s ms
            exact ⟨h', b', e₁, one', Or.inl (by have := below e me; omega)⟩
        exact fun_line_sem ((felem ef subc one hS').mono (by omega : K ≤ K + 6)) (fdom ef one hT) n P N'
          (posOk_of LP) (posOk_of LN))
    have : b₀ = b₁ := by
      have := (run₀ (K + 11) (by omega)).symm.trans (run₁ (K + 11) (by omega))
      cases b₀ <;> cases b₁ <;> simp_all [boolAtom]
    subst this
    rw [sem₁]
    exact forall_congr' fun n => forall_congr' fun g => imp_congr_right fun _ => by rw [arity_tag]; simp

/-- Function types of element types, whose points are functions: closed under plain operations, which keep literal
heights, with exact emptiness under seen sets above them, given complete subtyping of element types. -/
theorem funAC (ef : EF nd E V den tl K)
    (subc : ∀ {a b}, E a → E b → (∀ v, den a v → den b v) → ∀ m, K ≤ m →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true")) :
    FunC (K + 11) (FunA E) (FVal E den) (fun _ => True) True where
  funF := FunA.funF
  union := fun {x y} hx hy m w hm run => by
    obtain ⟨w', run', fw, le⟩ := funA_union hx hy
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [run'] at run; cases run
    exact ⟨fw, fun _ => le⟩
  inter := fun {x y} hx hy m w hm run kw => by
    obtain ⟨w', run', k⟩ := funA_inter hx hy
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [run'] at run; cases run
    exact ⟨(k kw).1, fun _ => (k kw).2⟩
  diff := fun {x y} hx hy m w hm run kw => by
    obtain ⟨w', run', k⟩ := funA_diff hx hy
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [run'] at run; cases run
    exact ⟨(k kw).1, fun _ => (k kw).2⟩
  empty := fun {x} S {m} hx _ hm => by
    obtain ⟨b, run, ex⟩ := funA_empty ef subc hx S
    have key : Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom "fun") x (.map S) = .ok (boolAtom b) := by
      simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using run m hm
    refine ⟨fun N hN hS none => ?_, fun _ => ⟨b, key, fun N hN hS hb p r f => ?_⟩⟩
    · have : b = Bool.true := (ex N hN hS).mpr fun n g vg => by
        have := none (0, .integer n, valF E den g) (valF_resp g) ⟨n, g, rfl, vg, rfl⟩
        rwa [dn_fun] at this
      rw [key, this]; rfl
    · obtain ⟨n, g, ha, vg, hρ⟩ := f
      rw [dn_fun, ha, hρ]
      exact (ex N hN hS).mp hb n g vg

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Element types of one level give element types of the next. -/

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

theorem de_none : DE E (.map []) := Or.inr ⟨[], rfl, descrC_nil⟩

end

section
variable {nd : Term} {C : Nat → Term → Prop} {K : Nat} {Fn TF LF MF : Term → Prop} {TV LV MV : (Term → Bool) → Prop}
  {FV : Term → (Term → Bool) → Prop}

/-- Maps that combine the node with types of height zero: a tuple field of the expansion literal of `nd`, and
other fields of height zero. -/
def ComboMap (nd : Term) (X : List (Term × Term)) : Prop :=
  (∀ w, mapLookup X (.atom "tuple") = some w → OField (PureLit nd) w) ∧
    ∀ name w, name ≠ "tuple" → mapLookup X (.atom name) = some w → lh w = 0

theorem isT_map {nd : Term} {X : List (Term × Term)} : ¬IsT nd (.map X) := by
  rintro ⟨-, ⟨k, h⟩, -⟩
  cases h

theorem combo_map {nd : Term} {X : List (Term × Term)} : Combo nd (.map X) ↔ ComboMap nd X := by
  constructor
  · rintro (h | h | ⟨Y, h, ct, co⟩)
    · cases h
    · exact absurd h isT_map
    · cases h; exact ⟨ct, co⟩
  · exact fun ⟨ct, co⟩ => Or.inr (Or.inr ⟨X, rfl, ct, co⟩)

/-- Pure tuple fields of `TF`. -/
abbrev TFc (nd : Term) (TF : Term → Prop) (x : Term) : Prop := TF x ∧ OField (PureLit nd) x

/-- Fields of height zero of `F`. -/
abbrev ZF (F : Term → Prop) (x : Term) : Prop := F x ∧ lh x = 0

theorem comboMap_descr {nd : Term} {Fn TF LF MF : Term → Prop} {X : List (Term × Term)}
    (fz : ∀ {x}, Fn x → lh x = 0 → x = funTopT)
    (sX : DescrC Fn TF LF MF X) (c : ComboMap nd X) : DescrC FunTop (TFc nd TF) (ZF LF) (ZF MF) X := by
  refine ⟨sX.keys, fun name x hx => ?_⟩
  have f := sX.fields name x hx
  by_cases nt : name = "tuple"
  · subst nt; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fieldC_tuple f, c.1 x hx⟩))))
  have z := c.2 name x nt hx
  rcases f with ⟨h, f⟩ | ⟨h, f⟩ | ⟨h, f⟩ | ⟨h, f⟩ | ⟨h, f⟩ | ⟨h, f⟩
  · exact Or.inl ⟨h, f⟩
  · exact Or.inr (Or.inl ⟨h, f⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, fz f z⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, f, z⟩)))
  · exact absurd h nt
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, f, z⟩))))

theorem descr_comboMap {nd : Term} {TF LF MF : Term → Prop} {X : List (Term × Term)}
    (sX : DescrC FunTop (TFc nd TF) (ZF LF) (ZF MF) X) : ComboMap nd X := by
  refine ⟨fun w hw => (fieldC_tuple (sX.fields _ w hw)).2, fun name w nt hw => ?_⟩
  rcases sX.fields name w hw with ⟨-, f⟩ | ⟨-, f⟩ | ⟨-, f⟩ | ⟨-, f⟩ | ⟨h, -⟩ | ⟨-, f⟩
  · exact lh_bitF f
  · exact lh_atomF f
  · rw [show w = funTopT from f]; exact lh_funTop
  · exact f.2
  · exact absurd h nt
  · exact f.2

theorem descr_unrestrict' {nd : Term} {TF LF MF : Term → Prop} {name : String} {x : Term}
    (f : FieldC FunTop (TFc nd TF) (ZF LF) (ZF MF) name x) : FieldC FunTop TF LF MF name x := by
  rcases f with ⟨h, f⟩ | ⟨h, f⟩ | ⟨h, f⟩ | ⟨h, f⟩ | ⟨h, f⟩ | ⟨h, f⟩
  · exact Or.inl ⟨h, f⟩
  · exact Or.inr (Or.inl ⟨h, f⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, f⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, f.1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, f.1⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, f.1⟩))))

/-- Plain operations on fields keep pure tuple fields pure and fields of height zero at height zero. -/
theorem restrict_field {nd : Term} {TF LF MF : Term → Prop} {name : String} {x y w : Term}
    (fx : FieldC FunTop (TFc nd TF) (ZF LF) (ZF MF) name x) (fy : FieldC FunTop (TFc nd TF) (ZF LF) (ZF MF) name y)
    (fw : FieldC FunTop TF LF MF name w) (lw : lh w ≤ max (lh x) (lh y))
    (pw : name = "tuple" → OField (PureLit nd) w) : FieldC FunTop (TFc nd TF) (ZF LF) (ZF MF) name w := by
  rcases fw with ⟨h, f⟩ | ⟨h, f⟩ | ⟨h, f⟩ | ⟨h, f⟩ | ⟨h, f⟩ | ⟨h, f⟩
  · exact Or.inl ⟨h, f⟩
  · exact Or.inr (Or.inl ⟨h, f⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, f⟩))
  · subst h
    have := (fieldC_list fx).2
    have := (fieldC_list fy).2
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, f, pw h⟩))))
  · subst h
    have := (fieldC_map fx).2
    have := (fieldC_map fy).2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, f, by omega⟩))))

/-- Plain intersections of combinations of the node with types of height zero are such combinations. -/
theorem combo_inter {nd : Term} {K : Nat} {Fn TF LF MF : Term → Prop} {TV LV MV : (Term → Bool) → Prop}
    (ks : Kinds K TF LF MF TV LV MV) (fc : FunC K FunTop FVT (fun _ => True) True)
    (fz : ∀ {x}, Fn x → lh x = 0 → x = funTopT) {m : Nat} (hm : K + 1 ≤ m)
    {A B I : List (Term × Term)} (sA : DescrC Fn TF LF MF A) (sB : DescrC Fn TF LF MF B)
    (cA : ComboMap nd A) (cB : ComboMap nd B)
    (run : Elixir.Module.Types.Descr.«bare_intersection/2» (D (m + 1)) (.map A) (.map B) = .ok (.map I)) :
    ComboMap nd I := by
  have sA' := comboMap_descr fz sA cA
  have sB' := comboMap_descr fz sB cB
  obtain ⟨I', run', look, keysI⟩ := inter_lookup m A B sA.static sB.static fun q x y hx hy => by
    obtain ⟨name, -, rfl⟩ := sA.keys q (by simp [hx])
    obtain ⟨w, run, -⟩ := fieldC_inter (FV := FVT) ks.ops fc.toFunCOps hm (descr_unrestrict' (sA'.fields name x hx))
      (descr_unrestrict' (sB'.fields name y hy))
    exact ⟨w, run⟩
  have e := run.symm.trans run'
  simp only [Except.ok.injEq, Term.map.injEq] at e
  subst e
  obtain ⟨cI, -, -⟩ := inter_gen (slh := True) (TV := TV) (LV := LV) (MV := MV) sA' sB'
    (fun q x y => Elixir.Module.Types.Descr.«bare_intersection/3» (D m) q x y)
    (fun name => ⟨(look name).1, (look name).2.1, fun x y w hx hy r => by rw [(look name).2.2 x y w hx hy r]; rfl⟩)
    keysI (fun name x y fx fy => by
      obtain ⟨w, run, k, sem⟩ := fieldC_inter (FV := FVT) ks.ops fc.toFunCOps hm (descr_unrestrict' fx) (descr_unrestrict' fy)
      refine ⟨w, run, fun kw => ⟨restrict_field fx fy (k kw).1 ((k kw).2 trivial) fun h => ?_, fun _ => (k kw).2 trivial⟩,
        sem⟩
      subst h
      obtain ⟨w', run'', kk, -⟩ := open_inter_spec pureLit_not _ tuple_inter_shape.1 tuple_inter_shape.2.1
        tuple_inter_shape.2.2 (.atom "tuple") (fieldC_tuple fx).2 (fieldC_tuple fy).2
      have : w = w' := by
        have := run.symm.trans (by simpa [Elixir.Module.Types.Descr.«bare_intersection/3»] using run'')
        simpa using this
      subst this
      exact (kk kw).1)
  exact descr_comboMap cI

/-- Plain differences of combinations of the node with types of height zero are such combinations. -/
theorem combo_diff {nd : Term} {K : Nat} {Fn TF LF MF : Term → Prop} {TV LV MV : (Term → Bool) → Prop}
    (ks : Kinds K TF LF MF TV LV MV) (fc : FunC K FunTop FVT (fun _ => True) True)
    (fz : ∀ {x}, Fn x → lh x = 0 → x = funTopT) {m : Nat} (hm : K + 2 ≤ m)
    {A B O : List (Term × Term)} (sA : DescrC Fn TF LF MF A) (sB : DescrC Fn TF LF MF B)
    (cA : ComboMap nd A) (cB : ComboMap nd B)
    (run : Elixir.Module.Types.Descr.«bare_difference/2» (D (m + 2)) (.map A) (.map B) = .ok (.map O)) :
    ComboMap nd O := by
  by_cases nB : B = []
  · subst nB
    have : Elixir.Module.Types.Descr.«bare_difference/2» (D (m + 2)) (.map A) (.map []) = .ok (.map A) := by
      unfold Elixir.Module.Types.Descr.«bare_difference/2»; simp [Erlang.erlang.«==/2»]
    rw [this] at run
    simp only [Except.ok.injEq, Term.map.injEq] at run
    subst run
    exact cA
  have sA' := comboMap_descr fz sA cA
  have sB' := comboMap_descr fz sB cB
  obtain ⟨O', fold, sO, -, -⟩ := diff_gen (slh := True) (TV := TV) (LV := LV) (MV := MV) m
    (.function false "Elixir.Module.Types.Descr" "bare_difference" 3 #[])
    (fun q x y => Elixir.Module.Types.Descr.«bare_difference/3» (D m) q x y) sA' sB'
    (fun q x y => by rw [Erlang.program.«Elixir.Module.Types.Descr:bare_difference/3».pure])
    (fun name x y fx fy => by
      obtain ⟨w, run, k, sem⟩ := fieldC_diff (FV := FVT) ks.ops fc.toFunCOps hm (descr_unrestrict' fx) (descr_unrestrict' fy)
      refine ⟨w, run, fun kw => ⟨restrict_field fx fy (k kw).1 ((k kw).2 trivial) fun h => ?_, fun _ => (k kw).2 trivial⟩,
        sem⟩
      subst h
      obtain ⟨w', run'', fw', -⟩ := pure_diff_sem (fieldC_tuple fx).2 (fieldC_tuple fy).2
      have : w = w' := by
        have := run.symm.trans (by simpa [Elixir.Module.Types.Descr.«bare_difference/3»] using run'')
        simpa using this
      subst this
      exact fw')
  have run' : Elixir.Module.Types.Descr.«bare_difference/2» (D (m + 2)) (.map A) (.map B) = .ok (.map O') := by
    unfold Elixir.Module.Types.Descr.«bare_difference/2»
    simp [Erlang.erlang.«==/2», unfold_map, static_map sA.static, static_map sB.static, nB]
    unfold Elixir.Module.Types.Descr.«dynamic_difference/3»
    simp [Erlang.erlang.«==/2», nB, Erlang.maps.«fold/3»]
    simpa using fold
  have e := run.symm.trans run'
  simp only [Except.ok.injEq, Term.map.injEq] at e
  subst e
  exact descr_comboMap sO

section
variable {nd : Term} {C : Nat → Term → Prop} {K : Nat} {Fn TF LF MF : Term → Prop} {TV LV MV : (Term → Bool) → Prop}
  {FV : Term → (Term → Bool) → Prop}

theorem dg_low (st : StepOk nd C K Fn TF LF MF TV LV MV FV) {a : Term} (ha : DEG Fn TF LF MF a) (z : lh a = 0) : Combo nd a := by
  rcases ha with rfl | ⟨X, rfl, sX⟩
  · exact Or.inl rfl
  refine combo_map.mpr ⟨fun w hw => ?_, fun name w _ hw => ?_⟩
  · obtain ⟨k, rfl⟩ := st.tz (fieldC_tuple (sX.fields _ w hw)) (by have := lh_field_le hw; omega)
    exact Or.inl ⟨k, rfl⟩
  · have := lh_field_le hw; omega

theorem dg_cinter (st : StepOk nd C K Fn TF LF MF TV LV MV FV) {a b c : Term} {m : Nat} (ha : DEG Fn TF LF MF a)
    (hb : DEG Fn TF LF MF b) (ca : Combo nd a) (cb : Combo nd b) (hm : K + 14 ≤ m)
    (run : Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) : Combo nd c := by
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · rw [inter_term_left] at run; cases run; exact cb
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · rw [inter_term_right] at run; cases run; exact ca
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨I, runI, -, -, -⟩ := descr_inter (FV := FV) st.ks.ops st.fc.toFunCOps (m := m') (by omega) sA sB
  rw [runI] at run; cases run
  exact combo_map.mpr (combo_inter st.ks (fcOf K) st.fz (by omega) sA sB (combo_map.mp ca) (combo_map.mp cb) runI)

theorem dg_cdiff (st : StepOk nd C K Fn TF LF MF TV LV MV FV) {a b c : Term} {m : Nat} (ha : DEG Fn TF LF MF a)
    (hb : DEG Fn TF LF MF b) (ca : Combo nd a) (cb : Combo nd b) (hm : K + 14 ≤ m)
    (run : Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c) : Combo nd c := by
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · rw [diff_term_right] at run; cases run; exact combo_none nd
  by_cases nB : B = []
  · subst nB
    rw [diff_none_right _ ha] at run; cases run; exact ca
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · obtain ⟨T, term, sT, -, lT, -⟩ := termC (FV := FV) st.ks.ops st.ftop
    rw [diff_term_left _ term sT.static sB.static nB] at run
    obtain ⟨O, runO, -, -, -⟩ := descr_diff (FV := FV) st.ks.ops st.fc.toFunCOps (m := m') (by omega) sT sB
    rw [runO] at run; cases run
    have cT : ComboMap nd T := ⟨fun w hw => by
        obtain ⟨k, rfl⟩ := st.tz (fieldC_tuple (sT.fields _ w hw)) (by have := lh_field_le hw; omega)
        exact Or.inl ⟨k, rfl⟩,
      fun name w _ hw => by have := lh_field_le hw; omega⟩
    exact combo_map.mpr (combo_diff st.ks (fcOf K) st.fz (by omega) sT sB cT (combo_map.mp cb) runO)
  · obtain ⟨O, runO, -, -, -⟩ := descr_diff (FV := FV) st.ks.ops st.fc.toFunCOps (m := m') (by omega) sA sB
    rw [runO] at run; cases run
    exact combo_map.mpr (combo_diff st.ks (fcOf K) st.fz (by omega) sA sB (combo_map.mp ca) (combo_map.mp cb) runO)

theorem map_topk_nonempty (d : Dispatcher) (k : Int) {S : List (Term × Term)}
    (fresh : S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom "map") (.tuple #[.integer k, .atom "open", .nil])) e.1) (.cons (.atom "map") (.tuple #[.integer k, .atom "open", .nil])) e.1 = .eq)) =
      Bool.false) :
    Elixir.Module.Types.Descr.«map_empty?/2» d (.tuple #[.integer k, .atom "open", .nil]) (.map S) = .ok (.atom "false") := by
  unfold Elixir.Module.Types.Descr.«map_empty?/2» Elixir.Module.Types.Descr.«bdd_empty?/3»
      Elixir.Module.Types.Descr.«bdd_line_top/1»
  simp [Elixir.Module.Types.Descr.«empty_bdd_seen_key/2», Erlang.erlang.«is_map_key/2», fresh,
    Term.false, Erlang.maps.«put/3»]
  rw [Elixir.Module.Types.Descr.«bdd_lines_empty?/6».eq_def]
  have line := line_inter_open d k .nil
  simp [line, Elixir.Module.Types.Descr.«bdd_line_intersection/4», Elixir.Module.Types.Descr.«bdd_lines_empty?/6»,
    Elixir.Module.Types.Descr.«bdd_line_empty?/4», Elixir.Module.Types.Descr.«map_line_empty?/4»,
    Elixir.Module.Types.Descr.«map_line_avoids_negs?/2», any_nil]
  rw [Elixir.Module.Types.Descr.«map_line_negs_empty?/4».eq_def]
  simp

/-- Combinations of the node with types of height zero decide their emptiness exactly, when no seen BDD is a tuple
BDD of the expansion literal. -/
theorem dg_cempty (st : StepOk nd C K Fn TF LF MF TV LV MV FV) {a : Term} {S : List (Term × Term)} {m : Nat} {b : Bool}
    (ha : DEG Fn TF LF MF a) (ca : Combo nd a) (hS : Safe1 nd S) (hm : K + 14 ≤ m)
    (run : Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S) = .ok (boolAtom b)) :
    b = Bool.true ↔ ∀ v : PtG TV LV MV FV, ¬denD a v := by
  rcases ha with rfl | ⟨X, rfl, sX⟩
  · rw [empty_term] at run
    have : b = Bool.false := by cases b <;> simp_all [boolAtom]
    subst this
    exact ⟨fun h => absurd h (by decide), fun h => absurd (denD_term ptWit) (h ptWit)⟩
  have cX := combo_map.mp ca
  by_cases ne : X = []
  · subst ne
    rw [empty_none_seen] at run
    have : b = Bool.true := by cases b <;> simp_all [boolAtom]
    subst this
    exact ⟨fun _ v => by simp [denD_map, mapLookup, dn_none], fun _ => rfl⟩
  have fresh : ∀ x, OField (PureLit nd) x →
      S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom "tuple") x) e.1) (.cons (.atom "tuple") x) e.1 = .eq)) = Bool.false := by
    intro x px
    simp only [List.any_eq_false, decide_eq_true_eq]
    exact fun e me => hS.2 e me x px
  have ht : ∀ x, mapLookup X (.atom "tuple") = some x → Elixir.Module.Types.Descr.«tuple_empty?/2» (D m) x (.map S) =
      .ok (boolAtom (!denO x (fun _ => Bool.true) && !denO x (fun _ => Bool.false))) := fun x hx =>
    pure_empty_val (cX.1 x hx) (fresh x (cX.1 x hx)) (safeN_noid hS.1 _) (by omega)
  have hmf : ∀ x, mapLookup X (.atom "map") = some x → Elixir.Module.Types.Descr.«map_empty?/2» (D m) x (.map S) =
      .ok (boolAtom Bool.false) := fun x hx => by
    obtain ⟨k, rfl⟩ := st.mz (fieldC_map (sX.fields _ x hx)) (cX.2 "map" x (by decide) hx)
    exact map_topk_nonempty _ k (not_seen hS.1 (by simp [lh]) "map")
  have hl : ∀ x, mapLookup X (.atom "list") = some x → Elixir.Module.Types.Descr.«list_empty?/2» (D m) x (.map S) =
      .ok (boolAtom Bool.false) := fun x hx => by
    rw [st.lz (fieldC_list (sX.fields _ x hx)) (cX.2 "list" x (by decide) hx)]
    exact list_top_nonempty _ _
  have hf : ∀ x, mapLookup X (.atom "fun") = some x → Elixir.Module.Types.Descr.«fun_empty?/2» (D m) x (.map S) =
      .ok (boolAtom Bool.false) := fun x hx => by
    have hx' : FunTop x := st.fz (fieldC_fun (sX.fields _ x hx)) (cX.2 "fun" x (by decide) hx)
    rw [hx']
    exact fun_top_nonempty _ _
  obtain ⟨bt, ht', hbt⟩ : ∃ bt : Bool, (∀ x, mapLookup X (.atom "tuple") = some x →
      Elixir.Module.Types.Descr.«tuple_empty?/2» (D m) x (.map S) = .ok (boolAtom bt)) ∧
      ∀ x, mapLookup X (.atom "tuple") = some x → bt = (!denO x (fun _ => Bool.true) && !denO x (fun _ => Bool.false)) := by
    cases h : mapLookup X (.atom "tuple") with
    | none => exact ⟨Bool.true, fun x hx => by simp at hx, fun x hx => by simp at hx⟩
    | some x =>
      refine ⟨(!denO x (fun _ => Bool.true) && !denO x (fun _ => Bool.false)), fun x' hx' => ?_, fun x' hx' => ?_⟩
      · simp only [Option.some.injEq] at hx'; subst hx'; exact ht x h
      · simp only [Option.some.injEq] at hx'; subst hx'; rfl
  rw [descr_empty_run (D m) sX.static ne ht' hmf hl hf] at run
  have hb : b = (!(mapLookup X (.atom "atom")).isSome && !(mapLookup X (.atom "bitmap")).isSome &&
      ((mapLookup X (.atom "tuple")).isNone || bt) && (mapLookup X (.atom "map")).isNone &&
      (mapLookup X (.atom "list")).isNone && (mapLookup X (.atom "fun")).isNone) := by
    simp only [boolAtom, Except.ok.injEq] at run
    cases b <;> cases h : (!(mapLookup X (.atom "atom")).isSome && !(mapLookup X (.atom "bitmap")).isSome &&
      ((mapLookup X (.atom "tuple")).isNone || bt) && (mapLookup X (.atom "map")).isNone &&
      (mapLookup X (.atom "list")).isNone && (mapLookup X (.atom "fun")).isNone) <;> simp_all
  subst hb
  have pt : ∀ (name : String) (p : Point), name ∈ names → PtOkC TV LV MV FV name p →
      dn name (mapLookup X (.atom name)) p = Bool.true → ∃ v : PtG TV LV MV FV, denD (.map X) v :=
    fun name p mn ok h => ⟨⟨(name, p), mn, ok⟩, (denD_map _).mpr h⟩
  constructor
  · intro h v hv
    rw [denD_map] at hv
    obtain ⟨⟨name, p⟩, mn, ok⟩ := v
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isSome_eq_false_iff, Option.isNone_iff_eq_none,
      Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨⟨ha, hbm⟩, htp⟩, hmp⟩, hlp⟩, hfp⟩ := h
    rcases names_mem mn with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [hbm, dn_none] at hv
    · simp [ha, dn_none] at hv
    · simp [hfp, dn_none] at hv
    · simp [hlp, dn_none] at hv
    · cases hx : mapLookup X (.atom "tuple") with
      | none => simp [hx, dn_none] at hv
      | some x =>
        rw [hx] at htp hv
        simp only [reduceCtorEq, false_or] at htp
        rw [hbt x hx] at htp
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at htp
        rw [dn_tuple] at hv
        obtain ⟨c, hc⟩ := pure_val (cX.1 x hx) (st.ks.t.resp _ (ok.2.2.2.1 rfl))
        rw [hc] at hv
        cases c
        · rw [htp.2] at hv; cases hv
        · rw [htp.1] at hv; cases hv
    · simp [hmp, dn_none] at hv
  · intro h
    have no : ∀ (name : String) (p : Point), name ∈ names → PtOkC TV LV MV FV name p →
        dn name (mapLookup X (.atom name)) p = Bool.true → False := fun name p mn ok d => by
      obtain ⟨v, hv⟩ := pt name p mn ok d
      exact h v hv
    have atomN : mapLookup X (.atom "atom") = none := by
      cases hx : mapLookup X (.atom "atom") with
      | none => rfl
      | some x =>
        obtain ⟨p, ok, d⟩ := atom_full (TV := TV) (LV := LV) (MV := MV) sX hx
        exact (no "atom" p (by simp [names]) ok (by rw [hx]; exact d)).elim
    have bitN : mapLookup X (.atom "bitmap") = none := by
      cases hx : mapLookup X (.atom "bitmap") with
      | none => rfl
      | some x =>
        obtain ⟨p, ok, d⟩ := bitmap_full (TV := TV) (LV := LV) (MV := MV) sX hx
        exact (no "bitmap" p (by simp [names]) ok (by rw [hx]; exact d)).elim
    have funN : mapLookup X (.atom "fun") = none := by
      cases hx : mapLookup X (.atom "fun") with
      | none => rfl
      | some x =>
        have hx' : FunTop x := st.fz (fieldC_fun (sX.fields _ x hx)) (cX.2 "fun" x (by decide) hx)
        obtain ⟨a, ρ, r, f⟩ := st.fvw
        refine (no "fun" (0, a, ρ) (by simp [names]) (ptOk_fun r f) ?_).elim
        rw [hx, hx', dn_fun]
        simp [funTopT, arityOf, mapLookup]
    have listN : mapLookup X (.atom "list") = none := by
      cases hx : mapLookup X (.atom "list") with
      | none => rfl
      | some x =>
        rw [st.lz (fieldC_list (sX.fields _ x hx)) (cX.2 "list" x (by decide) hx)] at hx
        obtain ⟨ρ, hρ⟩ := st.ks.l.wit
        refine (no "list" (0, .nil, ρ) (by simp [names])
          ⟨st.ks.l.resp ρ hρ, by simp, fun _ => hρ, by simp, by simp⟩ ?_).elim
        rw [hx, dn_list, denL_top]
    have mapN : mapLookup X (.atom "map") = none := by
      cases hx : mapLookup X (.atom "map") with
      | none => rfl
      | some x =>
        obtain ⟨k, rfl⟩ := st.mz (fieldC_map (sX.fields _ x hx)) (cX.2 "map" x (by decide) hx)
        obtain ⟨ρ, hρ⟩ := st.ks.m.wit
        refine (no "map" (0, .nil, ρ) (by simp [names])
          ⟨st.ks.m.resp ρ hρ, by simp, by simp, by simp, fun _ => hρ, by simp⟩ ?_).elim
        rw [hx, dn_map, denO_top]
    have tupB : (mapLookup X (.atom "tuple")).isNone || bt := by
      cases hx : mapLookup X (.atom "tuple") with
      | none => rfl
      | some x =>
        rw [hbt x hx]
        have fx := fieldC_tuple (sX.fields _ x hx)
        have none : ∀ c : Bool, denO x (fun _ => c) = Bool.false := by
          intro c
          cases hc : denO x (fun _ => c)
          · rfl
          · obtain ⟨ρ, hρ, e⟩ := st.treal c fx (cX.1 x hx)
            refine (no "tuple" (0, .nil, ρ) (by simp [names])
              ⟨st.ks.t.resp ρ hρ, by simp, by simp, fun _ => hρ, by simp⟩ ?_).elim
            rw [hx, dn_tuple, e, hc]
        simp [none]
    simp [atomN, bitN, funN, listN, mapN, tupB]

end

/-- Disjointness of element types of the next level under seen sets: a uniform answer, exact when the seen BDDs are
higher than the types. -/
theorem de_sdisj (st : StepOk nd C K Fn TF LF MF TV LV MV FV) {a b : Term} (S : List (Term × Term))
    (ha : DEG Fn TF LF MF a) (hb : DEG Fn TF LF MF b) :
    ∃ s : Bool, (∀ m, K + 14 ≤ m →
        Elixir.Module.Types.Descr.«disjoint_seen?/3» (D m) a b (.map S) = .ok (boolAtom s)) ∧
      ∀ N, lh a < N → lh b < N → SafeN N S →
        (s = Bool.true ↔ ∀ v : PtG TV LV MV FV, denD a v → denD b v → False) := by
  have hN : 0 < max (lh a) (lh b) + 1 := by omega
  obtain ⟨s, run⟩ := (st.jops hN).disj (st.nest ha (by omega)) (st.nest hb (by omega)) S
  refine ⟨s, run, fun N la lb safe => ?_⟩
  have r := run (K + 14) (by omega)
  dsimp only at r
  -- with the top type, `disjoint_seen?/3` checks the emptiness of the intersection
  have viaInter : Elixir.Module.Types.Descr.«disjoint_seen?/3» (D (K + 14)) a b (.map S) =
      (Elixir.Module.Types.Descr.«bare_intersection/2» (D (K + 14)) a b).bind
        (fun c => Elixir.Module.Types.Descr.«empty_seen?/2» (D (K + 14)) c (.map S)) →
      (s = Bool.true ↔ ∀ v : PtG TV LV MV FV, denD a v → denD b v → False) := by
    intro e
    obtain ⟨c, hc, rc, sc, lc⟩ := de_inter st ha hb
    obtain ⟨be, re, ee⟩ := de_empty st S hc
    rw [e, rc (K + 14) (by omega)] at r
    have r' : Elixir.Module.Types.Descr.«empty_seen?/2» (D (K + 14)) c (.map S) = .ok (boolAtom s) := r
    rw [re (K + 14) (by omega)] at r'
    have : be = s := by cases be <;> cases s <;> simp_all [boolAtom]
    subst this
    rw [ee N (lc N la lb) safe]
    exact ⟨fun h v h₁ h₂ => h v ((sc v).mpr ⟨h₁, h₂⟩), fun h v hv => h v ((sc v).mp hv).1 ((sc v).mp hv).2⟩
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · exact viaInter (disj_seen_term_l _ _ _)
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · exact viaInter (disj_seen_term_r _ _ _)
  constructor
  · intro hs v hva hvb
    subst hs
    have := descr_sdisj_sound st.ks st.fc trivial trivial safe (m := K + 14) (by omega) sA sB la lb r v.1.1 v.1.2 v.2.2
    rw [(denD_map v).mp hva, (denD_map v).mp hvb] at this
    cases this
  · intro h
    have c := descr_sdisj_complete st.ks st.fc trivial trivial safe (m := K + 14) (by omega) sA sB la lb
      fun name p ok => by
        by_cases mem : name ∈ names
        · have := h ⟨(name, p), mem, ok⟩
          simp only [denD_map] at this
          cases h₁ : dn name (mapLookup A (.atom name)) p <;> cases h₂ : dn name (mapLookup B (.atom name)) p <;>
            simp_all
        · have : mapLookup A (.atom name) = none := by
            cases hx : mapLookup A (.atom name)
            · rfl
            · obtain ⟨name', m', e⟩ := sA.keys (.atom name) (by simp [hx])
              simp only [Term.atom.injEq] at e; subst e; exact absurd m' mem
          simp [this, dn_none]
    rw [c] at r
    cases s <;> simp_all [boolAtom]

/-- `empty_difference_subtype?/3` of maps of the next level decides inclusion, when the seen BDDs are higher. -/
theorem de_edsub_maps (st : StepOk nd C K Fn TF LF MF TV LV MV FV) {A B : List (Term × Term)}
    (sA : DescrC Fn TF LF MF A) (sB : DescrC Fn TF LF MF B) {S : List (Term × Term)} {N : Nat}
    (lA : lh (.map A) < N) (lB : lh (.map B) < N) (safe : SafeN N S) {m : Nat} (hm : K + 14 ≤ m) {s : Bool}
    (r : Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) (.map A) (.map B) (.map S) = .ok (boolAtom s)) :
    s = Bool.true ↔ ∀ v : PtG TV LV MV FV, denD (.map A) v → denD (.map B) v := by
  constructor
  · intro hs v hv
    subst hs
    exact (denD_map v).mpr (descr_edsub_sound st.ks st.fc trivial trivial safe (by omega) sA sB lA lB r
      v.1.1 v.1.2 v.2.2 ((denD_map v).mp hv))
  · intro incl
    have := descr_edsub_complete st.ks st.fc trivial trivial safe (m := m) (by omega) sA sB lA lB
      (descr_incl sA incl)
    rw [this] at r
    cases s <;> simp_all [boolAtom]

/-- Types of the next level as maps: `term()` as its unfolding. -/
theorem de_as_map (st : StepOk nd C K Fn TF LF MF TV LV MV FV) {a : Term} (ha : DEG Fn TF LF MF a) :
    ∃ A, DescrC Fn TF LF MF A ∧ lh (.map A) ≤ lh a ∧
      ((a = .atom "term" ∧ Elixir.Module.Types.Descr.«unfolded_term/0» = .ok (.map A)) ∨ a = .map A) ∧
      ∀ v : PtG TV LV MV FV, denD a v ↔ denD (.map A) v := by
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · obtain ⟨T, term, sT, -, lT, all⟩ := termC (FV := FV) st.ks.ops st.ftop
    exact ⟨T, sT, by omega, Or.inl ⟨rfl, term⟩,
      fun v => ⟨fun _ => (denD_map v).mpr (all _ v.2.1 _ v.2.2), fun _ => denD_term v⟩⟩
  · exact ⟨A, sA, Nat.le_refl _, Or.inr rfl, fun _ => Iff.rfl⟩

/-- `empty_difference_subtype?/3` on types of the next level: a uniform answer, exact when the seen BDDs are higher. -/
theorem de_esub (st : StepOk nd C K Fn TF LF MF TV LV MV FV) {a b : Term} (S : List (Term × Term))
    (ha : DEG Fn TF LF MF a) (hb : DEG Fn TF LF MF b) :
    ∃ s : Bool, (∀ m, K + 14 ≤ m →
        Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a b (.map S) = .ok (boolAtom s)) ∧
      ∀ N, lh a < N → lh b < N → SafeN N S →
        (s = Bool.true ↔ ∀ v : PtG TV LV MV FV, denD a v → denD b v) := by
  have hN : 0 < max (lh a) (lh b) + 1 := by omega
  obtain ⟨s, run⟩ := (st.ops hN).1.sub (st.nest ha (by omega)) (st.nest hb (by omega)) S
  refine ⟨s, fun m hm => run m (by omega), fun N la lb safe => ?_⟩
  have r := run (K + 14) (by omega)
  obtain ⟨A, sA, lA, eA, dA⟩ := de_as_map st ha
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · have hA : a = .atom "term" ∨ ∃ A, a = .map A ∧ mapLookup A (.atom "dynamic") = Option.none := by
      rcases eA with ⟨rfl, -⟩ | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨A, rfl, sA.static⟩
    rw [edsub_term_right _ _ hA] at r
    have : s = Bool.true := by cases s <;> simp_all [boolAtom]
    subst this
    exact ⟨fun _ v _ => denD_term v, fun _ => rfl⟩
  have e : Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D (K + 14)) a (.map B) (.map S) =
      Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D (K + 14)) (.map A) (.map B) (.map S) := by
    rcases eA with ⟨rfl, term⟩ | rfl
    · rw [edsub_walk_term _ B _ term, edsub_walk _ A B _ sA.static]
    · rfl
  rw [e] at r
  rw [de_edsub_maps st sA sB (by omega) lb safe (Nat.le_refl _) r]
  exact ⟨fun h v hv => h v ((dA v).mp hv), fun h v hv => h v ((dA v).mpr hv)⟩

/-- `subtype?/3` on types of the next level: a uniform answer, exact when the seen BDDs are higher. -/
theorem de_gsub (st : StepOk nd C K Fn TF LF MF TV LV MV FV) {a b : Term} (S : List (Term × Term))
    (ha : DEG Fn TF LF MF a) (hb : DEG Fn TF LF MF b) :
    ∃ s : Bool, (∀ m, K + 14 ≤ m →
        Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map S) = .ok (boolAtom s)) ∧
      ∀ N, lh a < N → lh b < N → SafeN N S →
        (s = Bool.true ↔ ∀ v : PtG TV LV MV FV, denD a v → denD b v) := by
  have hN : 0 < max (lh a) (lh b) + 1 := by omega
  obtain ⟨s, run⟩ := (st.ops hN).1.gsub (st.nest ha (by omega)) (st.nest hb (by omega)) S
  refine ⟨s, fun m hm => run m (by omega), fun N la lb safe => ?_⟩
  have r := run (K + 14) (by omega)
  obtain ⟨A, sA, lA, eA, dA⟩ := de_as_map st ha
  obtain ⟨B, sB, lB, eB, dB⟩ := de_as_map st hb
  rw [sub3_static _ _ _ _ eA eB sA.static sB.static] at r
  have incl : (∀ v : PtG TV LV MV FV, denD a v → denD b v) ↔
      ∀ v : PtG TV LV MV FV, denD (.map A) v → denD (.map B) v :=
    ⟨fun h v hv => (dB v).mp (h v ((dA v).mpr hv)), fun h v hv => (dB v).mpr (h v ((dA v).mp hv))⟩
  rw [incl]
  rw [Elixir.Module.Types.Descr.«subtype_static?/3».eq_def] at r
  by_cases same : compareExact (fuel (.map B) (.map A)) (.map B) (.map A) = .eq
  · simp [Erlang.erlang.«=:=/2», same] at r
    have : s = Bool.true := by revert r; cases s <;> simp [boolAtom]
    subst this
    refine ⟨fun _ v hv => ?_, fun _ => rfl⟩
    rw [denD_map] at hv ⊢
    rw [descr_congr (FV := FV) st.ks.cg st.fc.funF sB sA (compare_eq_of_compareExact_eq _ _ same) v.1.1 v.1.2 v.2.2]
    exact hv
  · simp [Erlang.erlang.«=:=/2», same] at r
    exact de_edsub_maps st sA sB (by omega) (by omega) safe (Nat.le_refl _) r

/-- Fusing types over fields `TF`, `LF`, and `MF`. -/
def FuseOk (K : Nat) (Fn TF LF MF : Term → Prop) (TV LV MV : (Term → Bool) → Prop)
    (FV : Term → (Term → Bool) → Prop) : Prop :=
  ∀ {a b : Term} (n : Int), DEG Fn TF LF MF a → DEG Fn TF LF MF b → compareExact (fuel a b) a b ≠ .eq → ∃ r,
    (∀ m, K + 14 ≤ m → Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3» (D m) a b (.integer n) = .ok r) ∧
      (r = .atom "nil" ∨ (DEG Fn TF LF MF r ∧ ∀ v : PtG TV LV MV FV, denD r v ↔ denD a v ∨ denD b v))

/-- Types over the fields of a step are element types. -/
theorem ef_gen (st : StepOk nd C K Fn TF LF MF TV LV MV FV) (fu : FuseOk K Fn TF LF MF TV LV MV FV) :
    EF nd (DEG Fn TF LF MF) (PtG TV LV MV FV) denD tlD (K + 14) where
  pos := by omega
  term := Or.inl rfl
  none := Or.inr ⟨[], rfl, descrC_nil⟩
  den_term := denD_term
  static := fun {a} ha => by
    rcases ha with rfl | ⟨X, rfl, sX⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨X, rfl, sX.static⟩)
  node := fun {a} ha hn => by
    rcases ha with rfl | ⟨X, rfl, -⟩ <;> obtain ⟨r, st, g, h⟩ := hn <;> simp at h
  low := fun ha z => dg_low st ha z
  cinter := fun ha hb ca cb hm run => dg_cinter st ha hb ca cb hm run
  cdiff := fun ha hb ca cb hm run => dg_cdiff st ha hb ca cb hm run
  cempty := fun ha ca hS hm run => dg_cempty st ha ca hS (by omega) run
  inhabited := ⟨ptWit⟩
  resp := fun he he' h d => de_resp st he he' h d
  union := fun ha hb => de_union st ha hb
  inter := fun ha hb =>
    let ⟨c, hc, run, sem, l⟩ := de_inter st ha hb
    ⟨c, hc, fun m hm => run m (by omega), sem, l⟩
  diff := fun ha hb =>
    let ⟨c, hc, run, sem, l⟩ := de_diff st ha hb
    ⟨c, hc, fun m hm => run m (by omega), sem, l⟩
  opt_unionU := fun S ha hb =>
    let ⟨c, hc, run, sem⟩ := de_opt_unionU st S ha hb
    ⟨c, hc, fun m hm => run m (by omega), sem⟩
  opt_interU := fun S ha hb =>
    let ⟨c, hc, run, sem⟩ := de_opt_interU st S ha hb
    ⟨c, hc, fun m hm => run m (by omega), sem⟩
  opt_diffU := fun S ha hb =>
    let ⟨c, hc, run, sem⟩ := de_opt_diffU st S ha hb
    ⟨c, hc, fun m hm => run m (by omega), sem⟩
  empty := fun S ha =>
    let ⟨b, run, ex⟩ := de_empty st S ha
    ⟨b, fun m hm => run m (by omega), ex⟩
  sub := fun ha hb => de_sub st ha hb
  subc := fun ha hb incl m hm => de_subc st ha hb incl hm
  disj := fun ha hb => de_disj st ha hb
  sdisj := fun S ha hb => de_sdisj st S ha hb
  esub := fun S ha hb => de_esub st S ha hb
  gsub := fun S ha hb => de_gsub st S ha hb
  fuseU := fun n ha hb ne => fu n ha hb ne
  tail := fun he => let ⟨e', run, he', sem, l⟩ := de_tail st he; ⟨e', fun m _ => run (D m), he', sem, l⟩
  tl_witness := ⟨ptWit, by simp [tlD, ptWit]⟩

end

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

theorem stepOf (ef : EF nd E V den tl K) (hnone : E (.map [])) :
    StepOk nd (fun N => NestC (EB E N)) (K + 9) (FunA E) (TField E) (LF E) (MField E) (ValT E den) (ValLN E den tl)
      (ValMN E den) (FVal E den) :=
  ⟨(kinds ef).mono (by omega), funAC ef ef.subc, funA_top, fun hx z => funA_lh0 hx z, fVal_wit,
    fun ha h => de_nest ef ha h,
    fun hN => let ⟨o, d, f⟩ := nest_ops ef hnone hN; ⟨o.mono (by omega), d.mono (by omega), f.mono (by omega)⟩,
    fun hN => (nest_disj ef hnone hN).mono (by omega),
    tz_of, lz_of ef, mz_of, fun c _ fx px => treal_of ef c fx px⟩

theorem de_fuse (ef : EF nd E V den tl K) (hnone : E (.map [])) {a b : Term} (n : Int) {m : Nat} (ha : DE E a)
    (hb : DE E b) (ne : compareExact (fuel a b) a b ≠ .eq) (hm : K + 23 ≤ m) : ∃ r,
    Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3» (D m) a b (.integer n) = .ok r ∧
      (r = .atom "nil" ∨ (DE E r ∧ ∀ v : PtD E den tl (FVal E den), denD r v ↔ denD a v ∨ denD b v)) := by
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · exact ⟨_, fuse_term_l _ _ _, Or.inl rfl⟩
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · exact ⟨_, fuse_term_r _ _ _, Or.inl rfl⟩
  obtain ⟨u, hu, urun, usem, -⟩ := de_union (stepOf ef hnone) (Or.inr ⟨A, rfl, sA⟩) (Or.inr ⟨B, rfl, sB⟩)
  have run := urun m hm
  obtain ⟨c₁, r₁⟩ := aob_bool (.map A)
  obtain ⟨c₂, r₂⟩ := aob_bool (.map B)
  have second : ∃ r, (do
      let _19 ← Lynx.Except.andAlso (Elixir.Module.Types.Descr.«atom_or_bitmap_only?/1» (.map A))
        (Elixir.Module.Types.Descr.«atom_or_bitmap_only?/1» (.map B)) Bool.true
      Lynx.Except.guard (Except.ok (_19.isMember [Term.atom "false", Term.atom "nil"]))
        (fun _ => pure (Term.atom "nil")) fun _ => Elixir.Module.Types.Descr.«bare_union/2» (D m) (.map A) (.map B)) = .ok r ∧
      (r = .atom "nil" ∨ (DE E r ∧ ∀ v : PtD E den tl (FVal E den), denD r v ↔ denD (.map A) v ∨ denD (.map B) v)) := by
    rw [r₁, r₂]
    cases c₁ <;> cases c₂ <;>
      simp [Lynx.Except.andAlso, boolAtom, isMember, run, hu, usem]
  rw [Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3».eq_def]
  simp only [getMapKeys_single]
  split
  · rename_i k₀ tag e₁ hA
    have hxA : mapLookup A (.atom "tuple") = some (.tuple ⟨[k₀, tag, e₁]⟩) := by
      cases h : mapLookup A (.atom "tuple") <;> simp_all
    obtain ⟨kA, tA, lA, eA, gA, elA⟩ := tfield_three (fieldC_tuple (sA.fields _ _ hxA)) rfl
    obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj eA
    split
    · rename_i k₁ tag₂ e₂ hB
      have hxB : mapLookup B (.atom "tuple") = some (.tuple ⟨[k₁, tag₂, e₂]⟩) := by
        cases h : mapLookup B (.atom "tuple") <;> simp_all
      obtain ⟨kB, tB, lB, eB, gB, elB⟩ := tfield_three (fieldC_tuple (sB.fields _ _ hxB)) rfl
      obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj eB
      obtain ⟨sa, hsa⟩ : ∃ sa : Int, Erlang.erlang.«map_size/1» (.map A) = .ok (.integer sa) :=
        ⟨_, by simp [Erlang.erlang.«map_size/1»]; rfl⟩
      obtain ⟨sb, hsb⟩ : ∃ sb : Int, Erlang.erlang.«map_size/1» (.map B) = .ok (.integer sb) :=
        ⟨_, by simp [Erlang.erlang.«map_size/1»]; rfl⟩
      have fallback : ∀ (x : Except Exception Term),
          (∀ c₁ c₂ : Bool, Elixir.Module.Types.Descr.«atom_or_bitmap_only?/1» (.map A) = .ok (boolAtom c₁) →
            Elixir.Module.Types.Descr.«atom_or_bitmap_only?/1» (.map B) = .ok (boolAtom c₂) →
            x = .ok (if c₁ && c₂ then u else .atom "nil")) →
          ∃ r, x = .ok r ∧ (r = .atom "nil" ∨ (DE E r ∧ ∀ v : PtD E den tl (FVal E den), denD r v ↔ denD (.map A) v ∨ denD (.map B) v)) := by
        intro x hx
        refine ⟨_, hx c₁ c₂ r₁ r₂, ?_⟩
        cases c₁ <;> cases c₂ <;> simp [hu, usem]
      by_cases G : tB = tA ∧ sa = 1 ∧ sb = 1 ∧ 0 < n
      · obtain ⟨rfl, rfl, rfl, pos⟩ := G
        have sub : Erlang.erlang.«-/2» (.integer n) (.integer 1) = .ok (.integer (n - 1)) := by
          rw [Erlang.erlang.«-/2_integers»]
        have pc : compare n 0 = Ordering.gt := by exact Int.compare_eq_gt.mpr pos
        obtain ⟨r, rr, out⟩ := fuse_elements_sem ef.optBase id ef.fuseAt (m := m) (by omega) (n - 1) lA lB [] elA elB (by simp)
        rcases out with rfl | ⟨l, rfl, hl, ll, sl⟩
        · refine ⟨_, ?_, Or.inl rfl⟩
          simp only [Term.list] at rr
          simp [hsa, hsb, Erlang.erlang.«=:=/2», Lynx.Except.andAlso,
            Erlang.erlang.«and/2», Erlang.erlang.«==/2», Erlang.erlang.«>/2», pc, rr, isMember]
        · obtain ⟨k, hk, key⟩ := leaf_new_key tB gA l
          have nf : Term.compareExact (Term.fuel (Term.list l) (.atom "false")) (Term.list l) (.atom "false") ≠ .eq ∧ Term.compareExact (Term.fuel (Term.list l) (.atom "nil")) (Term.list l) (.atom "nil") ≠ .eq := by
            cases l <;> simp [Term.list]
          refine ⟨_, ?_, Or.inr ⟨fused_de gA hl key,
            fused_sem ef gA elA elB hl hxA hsa hxB hsb fun w => by simpa using sl (tB == "closed") w⟩⟩
          simp [hsa, hsb, Erlang.erlang.«=:=/2», Lynx.Except.andAlso,
            Erlang.erlang.«and/2», Erlang.erlang.«==/2», Erlang.erlang.«>/2», pc, rr, isMember, hk, nf.1, nf.2]
      · refine fallback _ fun c₁ c₂ r₁ r₂ => ?_
        have pc : compare n 0 = Ordering.gt ↔ 0 < n := Int.compare_eq_gt
        by_cases e₁ : tB = tA <;> by_cases e₂ : sa = 1 <;> by_cases e₃ : sb = 1 <;> by_cases e₄ : 0 < n <;>
          simp only [e₁, e₂, e₃, e₄, and_self, not_true_eq_false] at G <;>
          cases c₁ <;> cases c₂ <;>
          simp [hsa, hsb, e₁, e₂, e₃, e₄, pc, r₁, r₂, run, Erlang.erlang.«=:=/2»,
            Lynx.Except.andAlso, Erlang.erlang.«and/2», Erlang.erlang.«==/2»,
            Erlang.erlang.«>/2», isMember, boolAtom]
    · exact second
  · exact second

/-- Fusing element types of the next level gives the same result at every call depth. -/
theorem de_fuseU (ef : EF nd E V den tl K) (hnone : E (.map [])) {a b : Term} (n : Int) (ha : DE E a)
    (hb : DE E b) (ne : compareExact (fuel a b) a b ≠ .eq) : ∃ r,
    (∀ m, K + 23 ≤ m → Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3» (D m) a b (.integer n) = .ok r) ∧
      (r = .atom "nil" ∨ (DE E r ∧ ∀ v : PtD E den tl (FVal E den), denD r v ↔ denD a v ∨ denD b v)) := by
  obtain ⟨r, run, out⟩ := de_fuse ef hnone n ha hb ne (Nat.le_refl _)
  refine ⟨r, fun m hm => ?_, out⟩
  rw [← run]
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · rw [fuse_term_l, fuse_term_l]
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · rw [fuse_term_r, fuse_term_r]
  obtain ⟨u, -, urun, -, -⟩ := de_union (stepOf ef hnone) (Or.inr ⟨A, rfl, sA⟩) (Or.inr ⟨B, rfl, sB⟩)
  have u₁ := urun m hm
  have u₂ := urun (K + 23) (Nat.le_refl _)
  rw [Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3».eq_def,
    Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3».eq_def]
  simp only [getMapKeys_single]
  split
  · rename_i k₀ tag e₁ hA
    have hxA : mapLookup A (.atom "tuple") = some (.tuple ⟨[k₀, tag, e₁]⟩) := by
      cases h : mapLookup A (.atom "tuple") <;> simp_all
    obtain ⟨kA, tA, lA, eA, gA, elA⟩ := tfield_three (fieldC_tuple (sA.fields _ _ hxA)) rfl
    obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj eA
    split
    · rename_i k₁ tag₂ e₂ hB
      have hxB : mapLookup B (.atom "tuple") = some (.tuple ⟨[k₁, tag₂, e₂]⟩) := by
        cases h : mapLookup B (.atom "tuple") <;> simp_all
      obtain ⟨kB, tB, lB, eB, gB, elB⟩ := tfield_three (fieldC_tuple (sB.fields _ _ hxB)) rfl
      obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj eB
      obtain ⟨r', rr, -⟩ := fuse_elements_semU ef.optBase id ef.fuseAt (n - 1) lA lB [] elA elB (by simp)
      have r₁ := rr m (by omega)
      have r₂ := rr (K + 23) (by omega)
      simp only [Term.list] at r₁ r₂
      simp [Erlang.erlang.«-/2_integers», r₁, r₂, u₁, u₂]
    · simp [u₁, u₂]
  · simp [u₁, u₂]

/-- The step from element types to types over them. -/
theorem ef_step (ef : EF nd E V den tl K) (hnone : E (.map [])) :
    EF nd (DE E) (PtD E den tl (FVal E den)) denD tlD (K + 23) :=
  ef_gen (stepOf ef hnone) fun {_ _} n ha hb ne => de_fuseU ef hnone n ha hb ne

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Element types with the node: operations on the node compute on its expansion. -/

theorem opt_union_node_l {nk : Int} {e : Term} (h : NodeAt nk e) (m : Nat) {k : Int}
    (run : Elixir.Module.Types.Descr.«expand_node/1» (D (m + 1)) e = .ok (expN e k)) (b S : Term)
    (hb : b ≠ .atom "term") (none : ¬Term.compare (Term.fuel b (.map [])) b (.map []) = .eq) :
    Elixir.Module.Types.Descr.«opt_union/3» (D (m + 1)) e b S =
      Elixir.Module.Types.Descr.«opt_union/3» (D (m + 1)) (expN e k) b S := by
  have ne := node_ne_none h
  have ne' := expN_ne_none e k
  subst h
  rw [Elixir.Module.Types.Descr.«opt_union/3».eq_def, Elixir.Module.Types.Descr.«opt_union/3».eq_def]
  cases b
  case atom name =>
    by_cases ht : name = "term"
    · exact absurd (by rw [ht]) hb
    · simp_all [Erlang.erlang.«==/2», unfold_map, expN]
  all_goals simp_all [Erlang.erlang.«==/2», unfold_map, expN]

theorem opt_union_node_r {nk : Int} {e : Term} (h : NodeAt nk e) (m : Nat) {k : Int}
    (run : Elixir.Module.Types.Descr.«expand_node/1» (D (m + 1)) e = .ok (expN e k)) (a S : Term)
    (ha : a ≠ .atom "term") (none : ¬Term.compare (Term.fuel a (.map [])) a (.map []) = .eq) :
    Elixir.Module.Types.Descr.«opt_union/3» (D (m + 1)) a e S =
      Elixir.Module.Types.Descr.«opt_union/3» (D (m + 1)) a (expN e k) S := by
  have ne := node_ne_none h
  have ne' := expN_ne_none e k
  subst h
  rw [Elixir.Module.Types.Descr.«opt_union/3».eq_def, Elixir.Module.Types.Descr.«opt_union/3».eq_def]
  cases a
  case atom name =>
    by_cases ht : name = "term"
    · exact absurd (by rw [ht]) ha
    · simp_all [Erlang.erlang.«==/2», unfold_map, expN]
  all_goals simp_all [Erlang.erlang.«==/2», unfold_map, expN]

theorem opt_inter_node_l {nk : Int} {e : Term} (h : NodeAt nk e) (m : Nat) {k : Int}
    (run : Elixir.Module.Types.Descr.«expand_node/1» (D (m + 1)) e = .ok (expN e k)) (b S : Term)
    (hb : b ≠ .atom "term") :
    Elixir.Module.Types.Descr.«opt_intersection/3» (D (m + 1)) e b S =
      Elixir.Module.Types.Descr.«opt_intersection/3» (D (m + 1)) (expN e k) b S := by
  subst h
  rw [Elixir.Module.Types.Descr.«opt_intersection/3».eq_def, Elixir.Module.Types.Descr.«opt_intersection/3».eq_def]
  cases b
  case atom name =>
    by_cases ht : name = "term"
    · exact absurd (by rw [ht]) hb
    · simp_all [unfold_map, expN]
  all_goals simp_all [unfold_map, expN]

theorem opt_inter_node_r {nk : Int} {e : Term} (h : NodeAt nk e) (m : Nat) {k : Int}
    (run : Elixir.Module.Types.Descr.«expand_node/1» (D (m + 1)) e = .ok (expN e k)) (a S : Term)
    (ha : a ≠ .atom "term") :
    Elixir.Module.Types.Descr.«opt_intersection/3» (D (m + 1)) a e S =
      Elixir.Module.Types.Descr.«opt_intersection/3» (D (m + 1)) a (expN e k) S := by
  subst h
  rw [Elixir.Module.Types.Descr.«opt_intersection/3».eq_def, Elixir.Module.Types.Descr.«opt_intersection/3».eq_def]
  cases a
  case atom name =>
    by_cases ht : name = "term"
    · exact absurd (by rw [ht]) ha
    · simp_all [unfold_map, expN]
  all_goals simp_all [unfold_map, expN]

theorem opt_diff_node_l {nk : Int} {e : Term} (h : NodeAt nk e) (m : Nat) {k : Int}
    (run : Elixir.Module.Types.Descr.«expand_node/1» (D (m + 1)) e = .ok (expN e k)) (b S : Term)
    (hb : b ≠ .atom "term") (none : ¬Term.compare (Term.fuel b (.map [])) b (.map []) = .eq) :
    Elixir.Module.Types.Descr.«opt_difference/3» (D (m + 1)) e b S =
      Elixir.Module.Types.Descr.«opt_difference/3» (D (m + 1)) (expN e k) b S := by
  subst h
  have tne : Term.compare (Term.fuel (Term.tuple #[.integer nk, varT, envT]) (.atom "term")) (Term.tuple #[.integer nk, varT, envT]) (.atom "term") ≠ .eq := by
    rw [Term.compare_step]; simp [Compare.compareStep]
  have ene : Term.compare (Term.fuel (expN (.tuple #[.integer nk, varT, envT]) k) (.atom "term")) (expN (.tuple #[.integer nk, varT, envT]) k) (.atom "term") ≠ .eq := by
    simp only [expN]; rw [Term.compare_step]; simp [Compare.compareStep]
  rw [Elixir.Module.Types.Descr.«opt_difference/3».eq_def, Elixir.Module.Types.Descr.«opt_difference/3».eq_def]
  cases b
  case atom name =>
    by_cases ht : name = "term"
    · exact absurd (by rw [ht]) hb
    · simp_all [Erlang.erlang.«==/2», unfold_map, expN, Elixir.Module.Types.Descr.«unfold/1»]
  all_goals simp_all [Erlang.erlang.«==/2», unfold_map, expN, Elixir.Module.Types.Descr.«unfold/1»]

theorem opt_diff_node_r {nk : Int} {e : Term} (h : NodeAt nk e) (m : Nat) {k : Int}
    (run : Elixir.Module.Types.Descr.«expand_node/1» (D (m + 1)) e = .ok (expN e k)) (a S : Term) :
    Elixir.Module.Types.Descr.«opt_difference/3» (D (m + 1)) a e S =
      Elixir.Module.Types.Descr.«opt_difference/3» (D (m + 1)) a (expN e k) S := by
  have ne := node_ne_none h
  have ne' := expN_ne_none e k
  subst h
  rw [Elixir.Module.Types.Descr.«opt_difference/3».eq_def, Elixir.Module.Types.Descr.«opt_difference/3».eq_def]
  simp_all [Erlang.erlang.«==/2», unfold_map, expN]

theorem opt_union_none_l (d : Dispatcher) {a b S : Term} (at' : a ≠ .atom "term") (bt : b ≠ .atom "term")
    (none : Term.compare (Term.fuel a (.map [])) a (.map []) = .eq) : Elixir.Module.Types.Descr.«opt_union/3» d a b S = .ok b := by
  rw [Elixir.Module.Types.Descr.«opt_union/3».eq_def]
  split
  · exact absurd rfl at'
  · exact absurd rfl bt
  · simp_all [Erlang.erlang.«==/2»]

theorem opt_union_none_r (d : Dispatcher) {a b S : Term} (at' : a ≠ .atom "term") (bt : b ≠ .atom "term")
    (na : ¬Term.compare (Term.fuel a (.map [])) a (.map []) = .eq) (none : Term.compare (Term.fuel b (.map [])) b (.map []) = .eq) :
    Elixir.Module.Types.Descr.«opt_union/3» d a b S = .ok a := by
  rw [Elixir.Module.Types.Descr.«opt_union/3».eq_def]
  split
  · exact absurd rfl at'
  · exact absurd rfl bt
  · simp_all [Erlang.erlang.«==/2»]

theorem opt_diff_none_r (d : Dispatcher) {a b S : Term} (bt : b ≠ .atom "term") (none : Term.compare (Term.fuel b (.map [])) b (.map []) = .eq) :
    Elixir.Module.Types.Descr.«opt_difference/3» d a b S = .ok a := by
  rw [Elixir.Module.Types.Descr.«opt_difference/3».eq_def]
  cases b
  case atom name =>
    by_cases ht : name = "term"
    · exact absurd (by rw [ht]) bt
    · simp_all [Erlang.erlang.«==/2»]
  all_goals simp_all [Erlang.erlang.«==/2»]

theorem fuse_node_l {nk : Int} {e : Term} (h : NodeAt nk e) (d : Dispatcher) (b n : Term) :
    Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3» d e b n = .ok (.atom "nil") := by
  subst h
  unfold Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3»
  simp [Elixir.Module.Types.Descr.«atom_or_bitmap_only?/1», getMapKeys]
  repeat' split
  all_goals simp_all [Lynx.Except.andAlso, Erlang.erlang.«==/2», Erlang.erlang.«map_size/1»]

theorem aob_node {a b c : Term} :
    Elixir.Module.Types.Descr.«atom_or_bitmap_only?/1» (.tuple #[a, b, c]) = .ok (.atom "false") := by
  unfold Elixir.Module.Types.Descr.«atom_or_bitmap_only?/1»
  simp [getMapKeys]

theorem fuse_node_r {nk : Int} {e : Term} (h : NodeAt nk e) (d : Dispatcher) (a n : Term) :
    Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3» d a e n = .ok (.atom "nil") := by
  subst h
  obtain ⟨c, rc⟩ := aob_bool a
  rw [Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3».eq_def]
  simp only [getMapKeys_tuple]
  split <;> cases c <;> simp [rc, aob_node, Lynx.Except.andAlso, boolAtom, isMember]

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- Element types and the node `nd`. -/
def DENT (nd : Term) (E : Term → Prop) (a : Term) : Prop := E a ∨ IsT nd a

/-- The node holds the values of its expansion. -/
def denNT (nd : Term) (den : Term → V → Prop) (a : Term) (v : V) : Prop :=
  (IsT nd a ∧ den (expN a (keyOf nd)) v) ∨ (¬IsT nd a ∧ den a v)

/-- Classes that hold the expansions of the node `nd`, and no node. -/
structure NodeOkT (nd : Term) (E : Term → Prop) : Prop where
  exp : ∀ {e}, IsT nd e → E (expN e (keyOf nd))
  notN : ∀ {a}, E a → ¬IsT nd a

theorem isT_term : ¬IsT nd (.atom "term") := fun he => node_ne_term he rfl

theorem lh_expN {e : Term} (he : IsT nd e) : lh (expN e (keyOf nd)) = 1 := by
  apply Nat.le_antisymm
  · refine lh_map_le.mpr fun x mx => ?_
    have := mem_of_mem_mapEntries mx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at this
    have la : lh (.tuple #[.atom "union", .map [(.atom "nil", .nil)]]) = 0 :=
      lh_atomF ⟨⟨Bool.true, [(.atom "nil", .nil)], rfl, by simp [Lynx.Sets.elements?]⟩, .atom "nil",
        by simp [amemV, mapLookup]⟩
    rcases this with rfl | rfl
    · simp only [la]; omega
    · exact Nat.le_of_eq (lh_litN he _)
  · have := lh_field_le (X := [(.atom "atom", .tuple #[.atom "union",
      .map [(.atom "nil", .nil)]]), (.atom "tuple", litN e (keyOf nd))]) (q := .atom "tuple") (x := litN e (keyOf nd)) (by simp [mapLookup])
    rw [lh_litN he _] at this
    exact this

theorem combo_expN {e : Term} (he : IsT nd e) : Combo nd (expN e (keyOf nd)) := by
  refine combo_map.mpr ⟨fun w hw => ?_, fun name w nt hw => ?_⟩
  · simp [mapLookup] at hw
    subst hw
    exact Or.inr (Bdd.leaf_iff.mpr ⟨e, he, rfl⟩)
  · simp only [mapLookup, List.find?_cons, compareExact_eq_atom, Term.atom.injEq, equalExact_eq_decide] at hw
    by_cases t : name = "tuple"
    · exact absurd t nt
    · by_cases a : name = "atom"
      · subst a; simp at hw; subst hw
        exact lh_atomF ⟨⟨Bool.true, [(.atom "nil", .nil)], rfl, by simp [Lynx.Sets.elements?]⟩, .atom "nil",
          by simp [amemV, mapLookup]⟩
      · simp [t, a] at hw

theorem denNT_of {a : Term} {v : V} (hn : ¬IsT nd a) : denNT nd den a v ↔ den a v := by
  simp [denNT, hn]

theorem denNT_node {a : Term} {v : V} (hn : IsT nd a) : denNT nd den a v ↔ den (expN a (keyOf nd)) v := by
  simp [denNT, hn]

/-- A type of the class with the node, as a type of the class: the node as its expansion. -/
theorem NodeOkT.red (h : NodeOkT nd E) {a : Term} (ha : DENT nd E a) : ∃ A, E A ∧ (∀ v, denNT nd den a v ↔ den A v) ∧
    lh A = lh a ∧ (Combo nd a → Combo nd A) ∧ (a = A ∨ (IsT nd a ∧ A = expN a (keyOf nd))) := by
  rcases ha with ha | ha
  · exact ⟨a, ha, fun v => denNT_of (h.notN ha), rfl, id, Or.inl rfl⟩
  · exact ⟨_, h.exp ha, fun v => denNT_node ha, by rw [lh_expN ha, lh_isT ha], fun _ => combo_expN ha, Or.inr ⟨ha, rfl⟩⟩

theorem DENT.ne_term {a A : Term} (r : a = A ∨ (IsT nd a ∧ A = expN a (keyOf nd))) (at' : a ≠ .atom "term") :
    A ≠ .atom "term" := by
  rcases r with rfl | ⟨-, rfl⟩
  · exact at'
  · exact expN_ne_term _ _

theorem DENT.ne_none {a A : Term} (r : a = A ∨ (IsT nd a ∧ A = expN a (keyOf nd)))
    (na : ¬Term.compare (Term.fuel a (.map [])) a (.map []) = .eq) : ¬Term.compare (Term.fuel A (.map [])) A (.map []) = .eq := by
  rcases r with rfl | ⟨-, rfl⟩
  · exact na
  · exact expN_ne_none _ _

theorem isT_ne_none {a : Term} (ha : IsT nd a) : ¬Term.compare (Term.fuel a (.map [])) a (.map []) = .eq := node_ne_none ha.node

theorem red_inter {a b A B : Term} (ra : a = A ∨ (IsT nd a ∧ A = expN a (keyOf nd)))
    (rb : b = B ∨ (IsT nd b ∧ B = expN b (keyOf nd))) (bt : b ≠ .atom "term") (nA : A ≠ .atom "term") (m : Nat) :
    Elixir.Module.Types.Descr.«bare_intersection/2» (D (m + 1)) a b =
      Elixir.Module.Types.Descr.«bare_intersection/2» (D (m + 1)) A B := by
  have e₁ : Elixir.Module.Types.Descr.«bare_intersection/2» (D (m + 1)) a b =
      Elixir.Module.Types.Descr.«bare_intersection/2» (D (m + 1)) A b := by
    rcases ra with rfl | ⟨t, rfl⟩
    · rfl
    · exact inter_node_l t.node m (expand_isT t m) b bt
  rw [e₁]
  rcases rb with rfl | ⟨t, rfl⟩
  · rfl
  · exact inter_node_r t.node m (expand_isT t m) A nA

theorem red_diff {a b A B : Term} (ra : a = A ∨ (IsT nd a ∧ A = expN a (keyOf nd)))
    (rb : b = B ∨ (IsT nd b ∧ B = expN b (keyOf nd))) (nB : B ≠ .atom "term") (eB : ¬Term.compare (Term.fuel B (.map [])) B (.map []) = .eq)
    (m : Nat) :
    Elixir.Module.Types.Descr.«bare_difference/2» (D (m + 1)) a b =
      Elixir.Module.Types.Descr.«bare_difference/2» (D (m + 1)) A B := by
  have e₁ : Elixir.Module.Types.Descr.«bare_difference/2» (D (m + 1)) a b =
      Elixir.Module.Types.Descr.«bare_difference/2» (D (m + 1)) a B := by
    rcases rb with rfl | ⟨t, rfl⟩
    · rfl
    · exact diff_node_r t.node m (expand_isT t m) a
  rw [e₁]
  rcases ra with rfl | ⟨t, rfl⟩
  · rfl
  · exact diff_node_l t.node m (expand_isT t m) B nB eB

theorem an_inter (ef : EF nd E V den tl K) (h : NodeOkT nd E) {a b : Term} (ha : DENT nd E a) (hb : DENT nd E b) :
    ∃ c, DENT nd E c ∧ (∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) ∧
      (∀ v, denNT nd den c v ↔ denNT nd den a v ∧ denNT nd den b v) ∧ ∀ N, lh a < N → lh b < N → lh c < N := by
  have dt := fun v => (denNT_of (nd := nd) (den := den) isT_term (v := v)).mpr (ef.den_term v)
  by_cases bt : b = .atom "term"
  · subst bt
    exact ⟨a, ha, fun m _ => inter_term_right _ _, fun v => ⟨fun x => ⟨x, dt v⟩, fun x => x.1⟩, fun N h₁ _ => h₁⟩
  by_cases at' : a = .atom "term"
  · subst at'
    exact ⟨b, hb, fun m _ => inter_term_left _ _, fun v => ⟨fun x => ⟨dt v, x⟩, fun x => x.2⟩, fun N _ h₂ => h₂⟩
  obtain ⟨A, eA, sA, lA, -, rA⟩ := h.red (den := den) ha
  obtain ⟨B, eB, sB, lB, -, rB⟩ := h.red (den := den) hb
  obtain ⟨c, hc, run, sem, lc⟩ := ef.inter eA eB
  refine ⟨c, Or.inl hc, fun m hm => ?_, fun v => ?_, fun N h₁ h₂ => lc N (by omega) (by omega)⟩
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [red_inter rA rB bt (DENT.ne_term rA at') m']
    exact run _ (by omega)
  · rw [denNT_of (h.notN hc), sA, sB]; exact sem v

theorem an_diff (ef : EF nd E V den tl K) (h : NodeOkT nd E) {a b : Term} (ha : DENT nd E a) (hb : DENT nd E b) :
    ∃ c, DENT nd E c ∧ (∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c) ∧
      (∀ v, denNT nd den c v ↔ denNT nd den a v ∧ ¬denNT nd den b v) ∧ ∀ N, lh a < N → lh b < N → lh c < N := by
  have dt := fun v => (denNT_of (nd := nd) (den := den) isT_term (v := v)).mpr (ef.den_term v)
  have dn0 : ∀ v, ¬denNT nd den (.map []) v := fun v d =>
    ef.den_none v ((denNT_of (fun t => isT_map t)).mp d)
  by_cases bt : b = .atom "term"
  · subst bt
    exact ⟨_, Or.inl ef.none, fun m _ => diff_term_right _ _, fun v => ⟨fun x => absurd x (dn0 v),
      fun x => absurd (dt v) x.2⟩, fun N _ _ => by rw [lh_nil_map]; omega⟩
  obtain ⟨B, eB, sB, lB, -, rB⟩ := h.red (den := den) hb
  by_cases none : Term.compare (Term.fuel b (.map [])) b (.map []) = .eq
  · have nb : ∀ v, ¬denNT nd den b v := by
      rcases rB with rfl | ⟨t, -⟩
      · exact fun v d => ef.den_none' eB none v ((sB v).mp d)
      · exact absurd none (isT_ne_none t)
    exact ⟨a, ha, fun m _ => diff_none _ a b bt none, fun v => ⟨fun x => ⟨x, nb v⟩, fun x => x.1⟩, fun N h₁ _ => h₁⟩
  obtain ⟨A, eA, sA, lA, -, rA⟩ := h.red (den := den) ha
  obtain ⟨c, hc, run, sem, lc⟩ := ef.diff eA eB
  refine ⟨c, Or.inl hc, fun m hm => ?_, fun v => ?_, fun N h₁ h₂ => lc N (by omega) (by omega)⟩
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [red_diff rA rB (DENT.ne_term rB bt) (DENT.ne_none rB none) m']
    exact run _ (by omega)
  · rw [denNT_of (h.notN hc), sA, sB]; exact sem v

theorem an_union (ef : EF nd E V den tl K) (h : NodeOkT nd E) {a b : Term} (ha : DENT nd E a) (hb : DENT nd E b) :
    ∃ c, DENT nd E c ∧ (∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«bare_union/2» (D m) a b = .ok c) ∧
      (∀ v, denNT nd den c v ↔ denNT nd den a v ∨ denNT nd den b v) ∧ ∀ N, lh a < N → lh b < N → lh c < N := by
  have dt := fun v => (denNT_of (nd := nd) (den := den) isT_term (v := v)).mpr (ef.den_term v)
  by_cases at' : a = .atom "term"
  · subst at'
    exact ⟨_, Or.inl ef.term, fun m _ => union_term_l _ _, fun v => ⟨fun _ => Or.inl (dt v), fun _ => dt v⟩,
      fun N h₁ _ => h₁⟩
  by_cases bt : b = .atom "term"
  · subst bt
    exact ⟨_, Or.inl ef.term, fun m _ => union_any_term _ _, fun v => ⟨fun _ => Or.inr (dt v), fun _ => dt v⟩,
      fun N _ h₂ => h₂⟩
  obtain ⟨A, eA, sA, lA, -, rA⟩ := h.red (den := den) ha
  obtain ⟨B, eB, sB, lB, -, rB⟩ := h.red (den := den) hb
  have nemp : ∀ {x X}, DENT nd E x → Term.compare (Term.fuel x (.map [])) x (.map []) = .eq → (x = X ∨ (IsT nd x ∧ X = expN x (keyOf nd))) →
      E X → (∀ v, denNT nd den x v ↔ den X v) → ∀ v, ¬denNT nd den x v := by
    intro x X _ none r eX s v d
    rcases r with rfl | ⟨t, -⟩
    · exact ef.den_none' eX none v ((s v).mp d)
    · exact absurd none (isT_ne_none t)
  by_cases na : Term.compare (Term.fuel a (.map [])) a (.map []) = .eq
  · exact ⟨b, hb, fun m _ => union_none _ a b at' bt na,
      fun v => ⟨Or.inr, fun x => x.elim (fun d => absurd d (nemp ha na rA eA sA v)) id⟩, fun N _ h₂ => h₂⟩
  by_cases nb : Term.compare (Term.fuel b (.map [])) b (.map []) = .eq
  · exact ⟨a, ha, fun m _ => union_none_r _ a b at' bt na nb,
      fun v => ⟨Or.inl, fun x => x.elim id (fun d => absurd d (nemp hb nb rB eB sB v))⟩, fun N h₁ _ => h₁⟩
  obtain ⟨c, hc, run, sem, lc⟩ := ef.union eA eB
  refine ⟨c, Or.inl hc, fun m hm => ?_, fun v => ?_, fun N h₁ h₂ => lc N (by omega) (by omega)⟩
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have e₁ : Elixir.Module.Types.Descr.«bare_union/2» (D (m' + 1)) a b =
        Elixir.Module.Types.Descr.«bare_union/2» (D (m' + 1)) A b := by
      rcases rA with rfl | ⟨t, rfl⟩
      · rfl
      · exact union_node_l t.node m' (expand_isT t m') b bt nb
    have e₂ : Elixir.Module.Types.Descr.«bare_union/2» (D (m' + 1)) A b =
        Elixir.Module.Types.Descr.«bare_union/2» (D (m' + 1)) A B := by
      rcases rB with rfl | ⟨t, rfl⟩
      · rfl
      · exact union_node_r t.node m' (expand_isT t m') A (DENT.ne_term rA at') (DENT.ne_none rA na)
    rw [e₁, e₂]
    exact run _ (by omega)
  · rw [denNT_of (h.notN hc), sA, sB]; exact sem v

theorem an_opt_unionU (ef : EF nd E V den tl K) (h : NodeOkT nd E) {a b : Term} (S : List (Term × Term))
    (ha : DENT nd E a) (hb : DENT nd E b) : ∃ c, DENT nd E c ∧
      (∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map S) = .ok c) ∧
      ∀ v, denNT nd den c v ↔ denNT nd den a v ∨ denNT nd den b v := by
  have dt := fun v => (denNT_of (nd := nd) (den := den) isT_term (v := v)).mpr (ef.den_term v)
  by_cases at' : a = .atom "term"
  · subst at'
    exact ⟨_, Or.inl ef.term, fun _ _ => opt_union_term_left _ _ _, fun v => ⟨fun _ => Or.inl (dt v), fun _ => dt v⟩⟩
  by_cases bt : b = .atom "term"
  · subst bt
    exact ⟨_, Or.inl ef.term, fun _ _ => opt_union_term_r _ _ _, fun v => ⟨fun _ => Or.inr (dt v), fun _ => dt v⟩⟩
  obtain ⟨A, eA, sA, lA, -, rA⟩ := h.red (den := den) ha
  obtain ⟨B, eB, sB, lB, -, rB⟩ := h.red (den := den) hb
  have nemp : ∀ {x X}, DENT nd E x → Term.compare (Term.fuel x (.map [])) x (.map []) = .eq → (x = X ∨ (IsT nd x ∧ X = expN x (keyOf nd))) →
      E X → (∀ v, denNT nd den x v ↔ den X v) → ∀ v, ¬denNT nd den x v := by
    intro x X _ none r eX s v d
    rcases r with rfl | ⟨t, -⟩
    · exact ef.den_none' eX none v ((s v).mp d)
    · exact absurd none (isT_ne_none t)
  by_cases na : Term.compare (Term.fuel a (.map [])) a (.map []) = .eq
  · exact ⟨b, hb, fun _ _ => opt_union_none_l _ at' bt na,
      fun v => ⟨Or.inr, fun x => x.elim (fun d => absurd d (nemp ha na rA eA sA v)) id⟩⟩
  by_cases nb : Term.compare (Term.fuel b (.map [])) b (.map []) = .eq
  · exact ⟨a, ha, fun _ _ => opt_union_none_r _ at' bt na nb,
      fun v => ⟨Or.inl, fun x => x.elim id (fun d => absurd d (nemp hb nb rB eB sB v))⟩⟩
  obtain ⟨c, hc, run, sem⟩ := ef.opt_unionU S eA eB
  refine ⟨c, Or.inl hc, fun m hm => ?_, fun v => ?_⟩
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have e₁ : Elixir.Module.Types.Descr.«opt_union/3» (D (m' + 1)) a b (.map S) =
        Elixir.Module.Types.Descr.«opt_union/3» (D (m' + 1)) A b (.map S) := by
      rcases rA with rfl | ⟨t, rfl⟩
      · rfl
      · exact opt_union_node_l t.node m' (expand_isT t m') b _ bt nb
    have e₂ : Elixir.Module.Types.Descr.«opt_union/3» (D (m' + 1)) A b (.map S) =
        Elixir.Module.Types.Descr.«opt_union/3» (D (m' + 1)) A B (.map S) := by
      rcases rB with rfl | ⟨t, rfl⟩
      · rfl
      · exact opt_union_node_r t.node m' (expand_isT t m') A _ (DENT.ne_term rA at') (DENT.ne_none rA na)
    rw [e₁, e₂, run (m' + 1) (by omega)]
  · rw [denNT_of (h.notN hc), sA, sB]; exact sem v

theorem an_opt_union (ef : EF nd E V den tl K) (h : NodeOkT nd E) {a b : Term} (S : List (Term × Term)) {m : Nat}
    (ha : DENT nd E a) (hb : DENT nd E b) (hm : K + 1 ≤ m) : ∃ c, DENT nd E c ∧
      Elixir.Module.Types.Descr.«opt_union/3» (D m) a b (.map S) = .ok c ∧
      ∀ v, denNT nd den c v ↔ denNT nd den a v ∨ denNT nd den b v :=
  let ⟨c, hc, run, sem⟩ := an_opt_unionU ef h S ha hb; ⟨c, hc, run m hm, sem⟩

theorem an_opt_interU (ef : EF nd E V den tl K) (h : NodeOkT nd E) {a b : Term} (S : List (Term × Term))
    (ha : DENT nd E a) (hb : DENT nd E b) : ∃ c, DENT nd E c ∧
      (∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«opt_intersection/3» (D m) a b (.map S) = .ok c) ∧
      ∀ v, denNT nd den c v ↔ denNT nd den a v ∧ denNT nd den b v := by
  have dt := fun v => (denNT_of (nd := nd) (den := den) isT_term (v := v)).mpr (ef.den_term v)
  by_cases at' : a = .atom "term"
  · subst at'
    exact ⟨b, hb, fun _ _ => opt_inter_term_l _ _ _, fun v => ⟨fun x => ⟨dt v, x⟩, fun x => x.2⟩⟩
  by_cases bt : b = .atom "term"
  · subst bt
    exact ⟨a, ha, fun _ _ => opt_inter_term_r _ _ _, fun v => ⟨fun x => ⟨x, dt v⟩, fun x => x.1⟩⟩
  obtain ⟨A, eA, sA, lA, -, rA⟩ := h.red (den := den) ha
  obtain ⟨B, eB, sB, lB, -, rB⟩ := h.red (den := den) hb
  obtain ⟨c, hc, run, sem⟩ := ef.opt_interU S eA eB
  refine ⟨c, Or.inl hc, fun m hm => ?_, fun v => ?_⟩
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have e₁ : Elixir.Module.Types.Descr.«opt_intersection/3» (D (m' + 1)) a b (.map S) =
        Elixir.Module.Types.Descr.«opt_intersection/3» (D (m' + 1)) A b (.map S) := by
      rcases rA with rfl | ⟨t, rfl⟩
      · rfl
      · exact opt_inter_node_l t.node m' (expand_isT t m') b _ bt
    have e₂ : Elixir.Module.Types.Descr.«opt_intersection/3» (D (m' + 1)) A b (.map S) =
        Elixir.Module.Types.Descr.«opt_intersection/3» (D (m' + 1)) A B (.map S) := by
      rcases rB with rfl | ⟨t, rfl⟩
      · rfl
      · exact opt_inter_node_r t.node m' (expand_isT t m') A _ (DENT.ne_term rA at')
    rw [e₁, e₂, run (m' + 1) (by omega)]
  · rw [denNT_of (h.notN hc), sA, sB]; exact sem v

theorem an_opt_inter (ef : EF nd E V den tl K) (h : NodeOkT nd E) {a b : Term} (S : List (Term × Term)) {m : Nat}
    (ha : DENT nd E a) (hb : DENT nd E b) (hm : K + 1 ≤ m) : ∃ c, DENT nd E c ∧
      Elixir.Module.Types.Descr.«opt_intersection/3» (D m) a b (.map S) = .ok c ∧
      ∀ v, denNT nd den c v ↔ denNT nd den a v ∧ denNT nd den b v :=
  let ⟨c, hc, run, sem⟩ := an_opt_interU ef h S ha hb; ⟨c, hc, run m hm, sem⟩

theorem an_opt_diffU (ef : EF nd E V den tl K) (h : NodeOkT nd E) {a b : Term} (S : List (Term × Term))
    (ha : DENT nd E a) (hb : DENT nd E b) : ∃ c, DENT nd E c ∧
      (∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c) ∧
      ∀ v, denNT nd den c v ↔ denNT nd den a v ∧ ¬denNT nd den b v := by
  have dt := fun v => (denNT_of (nd := nd) (den := den) isT_term (v := v)).mpr (ef.den_term v)
  have dn0 : ∀ v, ¬denNT nd den (.map []) v := fun v d =>
    ef.den_none v ((denNT_of (fun t => isT_map t)).mp d)
  by_cases bt : b = .atom "term"
  · subst bt
    exact ⟨_, Or.inl ef.none, fun _ _ => difference_term_term _ _ _, fun v => ⟨fun x => absurd x (dn0 v),
      fun x => absurd (dt v) x.2⟩⟩
  obtain ⟨B, eB, sB, lB, -, rB⟩ := h.red (den := den) hb
  by_cases none : Term.compare (Term.fuel b (.map [])) b (.map []) = .eq
  · have nb : ∀ v, ¬denNT nd den b v := by
      rcases rB with rfl | ⟨t, -⟩
      · exact fun v d => ef.den_none' eB none v ((sB v).mp d)
      · exact absurd none (isT_ne_none t)
    exact ⟨a, ha, fun _ _ => opt_diff_none_r _ bt none, fun v => ⟨fun x => ⟨x, nb v⟩, fun x => x.1⟩⟩
  obtain ⟨A, eA, sA, lA, -, rA⟩ := h.red (den := den) ha
  obtain ⟨c, hc, run, sem⟩ := ef.opt_diffU S eA eB
  refine ⟨c, Or.inl hc, fun m hm => ?_, fun v => ?_⟩
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have e₁ : Elixir.Module.Types.Descr.«opt_difference/3» (D (m' + 1)) a b (.map S) =
        Elixir.Module.Types.Descr.«opt_difference/3» (D (m' + 1)) a B (.map S) := by
      rcases rB with rfl | ⟨t, rfl⟩
      · rfl
      · exact opt_diff_node_r t.node m' (expand_isT t m') a _
    have e₂ : Elixir.Module.Types.Descr.«opt_difference/3» (D (m' + 1)) a B (.map S) =
        Elixir.Module.Types.Descr.«opt_difference/3» (D (m' + 1)) A B (.map S) := by
      rcases rA with rfl | ⟨t, rfl⟩
      · rfl
      · exact opt_diff_node_l t.node m' (expand_isT t m') B _ (DENT.ne_term rB bt) (DENT.ne_none rB none)
    rw [e₁, e₂, run (m' + 1) (by omega)]
  · rw [denNT_of (h.notN hc), sA, sB]; exact sem v

theorem an_opt_diff (ef : EF nd E V den tl K) (h : NodeOkT nd E) {a b : Term} (S : List (Term × Term)) {m : Nat}
    (ha : DENT nd E a) (hb : DENT nd E b) (hm : K + 1 ≤ m) : ∃ c, DENT nd E c ∧
      Elixir.Module.Types.Descr.«opt_difference/3» (D m) a b (.map S) = .ok c ∧
      ∀ v, denNT nd den c v ↔ denNT nd den a v ∧ ¬denNT nd den b v :=
  let ⟨c, hc, run, sem⟩ := an_opt_diffU ef h S ha hb; ⟨c, hc, run m hm, sem⟩

theorem an_cinter (ef : EF nd E V den tl K) (h : NodeOkT nd E) {a b c : Term} {m : Nat} (ha : DENT nd E a)
    (hb : DENT nd E b) (ca : Combo nd a) (cb : Combo nd b) (hm : K + 1 ≤ m)
    (run : Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c) : Combo nd c := by
  by_cases bt : b = .atom "term"
  · subst bt; rw [inter_term_right] at run; cases run; exact ca
  by_cases at' : a = .atom "term"
  · subst at'; rw [inter_term_left] at run; cases run; exact cb
  obtain ⟨A, eA, -, -, cA, rA⟩ := h.red (den := den) ha
  obtain ⟨B, eB, -, -, cB, rB⟩ := h.red (den := den) hb
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [red_inter rA rB bt (DENT.ne_term rA at') m'] at run
  exact ef.cinter eA eB (cA ca) (cB cb) (by omega) run

theorem an_cdiff (ef : EF nd E V den tl K) (h : NodeOkT nd E) {a b c : Term} {m : Nat} (ha : DENT nd E a)
    (hb : DENT nd E b) (ca : Combo nd a) (cb : Combo nd b) (hm : K + 1 ≤ m)
    (run : Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c) : Combo nd c := by
  by_cases bt : b = .atom "term"
  · subst bt; rw [diff_term_right] at run; cases run; exact combo_none nd
  by_cases none : Term.compare (Term.fuel b (.map [])) b (.map []) = .eq
  · rw [diff_none _ a b bt none] at run; cases run; exact ca
  obtain ⟨A, eA, -, -, cA, rA⟩ := h.red (den := den) ha
  obtain ⟨B, eB, -, -, cB, rB⟩ := h.red (den := den) hb
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [red_diff rA rB (DENT.ne_term rB bt) (DENT.ne_none rB none) m'] at run
  exact ef.cdiff eA eB (cA ca) (cB cb) (by omega) run

/-- Expansions of the node hold values: nil. -/
theorem EF.expN_inh (ef : EF nd E V den tl K) {e : Term} (he : E (expN e (keyOf nd))) :
    ∃ v, den (expN e (keyOf nd)) v := by
  obtain ⟨b, run, ex⟩ := ef.empty [] he
  have r := run K (Nat.le_refl _)
  rw [empty_expN] at r
  have : b = Bool.false := by cases b <;> simp_all [boolAtom]
  subst this
  have hx := ex (lh (expN e (keyOf nd)) + 1) (Nat.lt_succ_self _) (safeN_nil _)
  exact Classical.byContradiction fun hn => absurd (hx.mpr fun w hw => hn ⟨w, hw⟩) (by decide)

theorem an_empty (ef : EF nd E V den tl K) (h : NodeOkT nd E) {a : Term} (S : List (Term × Term)) (ha : DENT nd E a) :
    ∃ b : Bool, (∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S) = .ok (boolAtom b)) ∧
      ∀ N, lh a < N → SafeN N S → (b = Bool.true ↔ ∀ v, ¬denNT nd den a v) := by
  rcases ha with ha | ha
  · obtain ⟨b, run, ex⟩ := ef.empty S ha
    refine ⟨b, fun m hm => run m (by omega), fun N hN hS => ?_⟩
    rw [ex N hN hS]
    exact ⟨fun x v d => x v ((denNT_of (h.notN ha)).mp d), fun x v d => x v ((denNT_of (h.notN ha)).mpr d)⟩
  · refine ⟨idIn (nodeOf nd) S, fun m hm => ?_, fun N _ hS => ?_⟩
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      exact empty_isT ha m' S
    · rw [safeN_noid hS]
      obtain ⟨v, hv⟩ := ef.expN_inh (h.exp ha)
      exact ⟨fun x => absurd x (by decide), fun x => absurd ((denNT_node ha).mpr hv) (x v)⟩

theorem an_cempty (ef : EF nd E V den tl K) (h : NodeOkT nd E) {a : Term} {S : List (Term × Term)} {m : Nat} {b : Bool}
    (ha : DENT nd E a) (ca : Combo nd a) (hS : Safe1 nd S) (hm : K + 1 ≤ m)
    (run : Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S) = .ok (boolAtom b)) :
    b = Bool.true ↔ ∀ v, ¬denNT nd den a v := by
  rcases ha with ha | ha
  · rw [ef.cempty ha ca hS (by omega) run]
    exact ⟨fun x v d => x v ((denNT_of (h.notN ha)).mp d), fun x v d => x v ((denNT_of (h.notN ha)).mpr d)⟩
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [empty_isT ha m' S] at run
    have := safeN_noid hS.1 nd
    rw [this] at run
    have : b = Bool.false := by cases b <;> simp_all [boolAtom]
    subst this
    obtain ⟨v, hv⟩ := ef.expN_inh (h.exp ha)
    exact ⟨fun x => absurd x (by decide), fun x => absurd ((denNT_node ha).mpr hv) (x v)⟩

theorem an_sub (ef : EF nd E V den tl K) (h : NodeOkT nd E) {a b : Term} (ha : DENT nd E a) (hb : DENT nd E b) :
    ∃ s : Bool, (∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (boolAtom s)) ∧
      (s = Bool.true → ∀ v, denNT nd den a v → denNT nd den b v) := by
  obtain ⟨A, eA, sA, -, -, rA⟩ := h.red (den := den) ha
  obtain ⟨B, eB, sB, -, -, rB⟩ := h.red (den := den) hb
  obtain ⟨s, run, sound⟩ := ef.sub eA eB
  refine ⟨s, fun m hm => ?_, fun st v d => (sB v).mpr (sound st v ((sA v).mp d))⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have e₁ : Elixir.Module.Types.Descr.«subtype?/2» (D (m' + 1)) a b =
      Elixir.Module.Types.Descr.«subtype?/2» (D (m' + 1)) A b := by
    rcases rA with rfl | ⟨t, rfl⟩
    · rfl
    · exact sub_node_l t.node m' (expand_isT t m') b
  have e₂ : Elixir.Module.Types.Descr.«subtype?/2» (D (m' + 1)) A b =
      Elixir.Module.Types.Descr.«subtype?/2» (D (m' + 1)) A B := by
    rcases rB with rfl | ⟨t, rfl⟩
    · rfl
    · exact sub_node_r t.node m' (expand_isT t m') A
  rw [e₁, e₂]
  exact run _ (by omega)

theorem an_subc (ef : EF nd E V den tl K) (h : NodeOkT nd E) {a b : Term} (ha : DENT nd E a) (hb : DENT nd E b)
    (incl : ∀ v, denNT nd den a v → denNT nd den b v) {m : Nat} (hm : K + 1 ≤ m) :
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true") := by
  obtain ⟨A, eA, sA, -, -, rA⟩ := h.red (den := den) ha
  obtain ⟨B, eB, sB, -, -, rB⟩ := h.red (den := den) hb
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have e₁ : Elixir.Module.Types.Descr.«subtype?/2» (D (m' + 1)) a b =
      Elixir.Module.Types.Descr.«subtype?/2» (D (m' + 1)) A b := by
    rcases rA with rfl | ⟨t, rfl⟩
    · rfl
    · exact sub_node_l t.node m' (expand_isT t m') b
  have e₂ : Elixir.Module.Types.Descr.«subtype?/2» (D (m' + 1)) A b =
      Elixir.Module.Types.Descr.«subtype?/2» (D (m' + 1)) A B := by
    rcases rB with rfl | ⟨t, rfl⟩
    · rfl
    · exact sub_node_r t.node m' (expand_isT t m') A
  rw [e₁, e₂]
  exact ef.subc eA eB (fun v d => (sB v).mp (incl v ((sA v).mpr d))) _ (by omega)

theorem static_map_of (ef : EF nd E V den tl K) {b : Term} (hb : DENT nd E b) :
    ∀ X, b = .map X → mapLookup X (.atom "dynamic") = none := by
  intro X e
  subst e
  rcases hb with hb | hb
  · rcases ef.static hb with h | ⟨Y, h, sY⟩ | ⟨r, x, st, h⟩
    · cases h
    · cases h; exact sY
    · cases h
  · exact absurd hb isT_map

theorem an_disj (ef : EF nd E V den tl K) (h : NodeOkT nd E) {a b : Term} (ha : DENT nd E a) (hb : DENT nd E b) :
    ∃ s : Bool, (∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«disjoint?/2» (D m) a b = .ok (boolAtom s)) ∧
      (s = Bool.true → ∀ v, denNT nd den a v → denNT nd den b v → False) := by
  -- the top type and the node: `disjoint?/2` checks the emptiness of the node, which holds nil
  by_cases ct : (a = .atom "term" ∧ IsT nd b) ∨ (IsT nd a ∧ b = .atom "term")
  · refine ⟨Bool.false, fun m hm => ?_, fun st => by cases st⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rcases ct with ⟨rfl, hb⟩ | ⟨ha, rfl⟩
    · rw [disjoint_term_l, empty_any_node hb m']; rfl
    · rw [disj_term_r, empty_any_node ha m']; rfl
  obtain ⟨A, eA, sA, -, -, rA⟩ := h.red (den := den) ha
  obtain ⟨B, eB, sB, -, -, rB⟩ := h.red (den := den) hb
  obtain ⟨s, run, sound⟩ := ef.disj eA eB
  refine ⟨s, fun m hm => ?_, fun st v da db => sound st v ((sA v).mp da) ((sB v).mp db)⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [← run (m' + 1) (by omega)]
  by_cases at' : a = .atom "term"
  · subst at'
    rcases rA with rfl | ⟨t, -⟩
    · rcases rB with rfl | ⟨t, -⟩
      · rfl
      · exact absurd (Or.inl ⟨rfl, t⟩) ct
    · exact absurd t isT_term
  by_cases bt : b = .atom "term"
  · subst bt
    rcases rB with rfl | ⟨t, -⟩
    · rcases rA with rfl | ⟨t, -⟩
      · rfl
      · exact absurd (Or.inr ⟨t, rfl⟩) ct
    · exact absurd t isT_term
  have e₁ : Elixir.Module.Types.Descr.«disjoint?/2» (D (m' + 1)) a b =
      Elixir.Module.Types.Descr.«disjoint?/2» (D (m' + 1)) A b := by
    rcases rA with rfl | ⟨t, rfl⟩
    · rfl
    · exact disj_node_l t.node m' (expand_isT t m') b bt (static_map_of ef hb)
  have e₂ : Elixir.Module.Types.Descr.«disjoint?/2» (D (m' + 1)) A b =
      Elixir.Module.Types.Descr.«disjoint?/2» (D (m' + 1)) A B := by
    rcases rB with rfl | ⟨t, rfl⟩
    · rfl
    · refine disj_node_r t.node m' (expand_isT t m') A (DENT.ne_term rA at') fun X e => ?_
      rcases rA with rfl | ⟨t', rfl⟩
      · exact static_map_of ef ha X e
      · simp [expN] at e; subst e; simp [mapLookup]
  rw [e₁, e₂]

/-- Disjointness under seen sets: on element types as before, and with the node, the emptiness of the
intersection, which computes on its expansion. -/
theorem an_sdisj (ef : EF nd E V den tl K) (h : NodeOkT nd E) {a b : Term} (S : List (Term × Term))
    (ha : DENT nd E a) (hb : DENT nd E b) :
    ∃ s : Bool, (∀ m, K + 1 ≤ m →
        Elixir.Module.Types.Descr.«disjoint_seen?/3» (D m) a b (.map S) = .ok (boolAtom s)) ∧
      ∀ N, lh a < N → lh b < N → SafeN N S → (s = Bool.true ↔ ∀ v, denNT nd den a v → denNT nd den b v → False) := by
  -- with the node, `disjoint_seen?/3` checks the emptiness of the intersection
  have viaInter : (∀ m, Elixir.Module.Types.Descr.«disjoint_seen?/3» (D m) a b (.map S) =
      (Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b).bind
        (fun c => Elixir.Module.Types.Descr.«empty_seen?/2» (D m) c (.map S))) →
      ∃ s : Bool, (∀ m, K + 1 ≤ m →
        Elixir.Module.Types.Descr.«disjoint_seen?/3» (D m) a b (.map S) = .ok (boolAtom s)) ∧
      ∀ N, lh a < N → lh b < N → SafeN N S →
        (s = Bool.true ↔ ∀ v, denNT nd den a v → denNT nd den b v → False) := by
    intro e
    obtain ⟨c, hc, rc, sc, lc⟩ := an_inter ef h ha hb
    obtain ⟨be, re, ee⟩ := an_empty ef h S hc
    refine ⟨be, fun m hm => ?_, fun N la lb safe => ?_⟩
    · rw [e, rc m hm]; exact re m hm
    · rw [ee N (lc N la lb) safe]
      exact ⟨fun h' v h₁ h₂ => h' v ((sc v).mpr ⟨h₁, h₂⟩), fun h' v hv => h' v ((sc v).mp hv).1 ((sc v).mp hv).2⟩
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · obtain ⟨s, run, ex⟩ := ef.sdisj S ha hb
      refine ⟨s, fun m hm => run m (by omega), fun N la lb safe => ?_⟩
      rw [ex N la lb safe]
      exact ⟨fun h' v h₁ h₂ => h' v ((denNT_of (h.notN ha)).mp h₁) ((denNT_of (h.notN hb)).mp h₂),
        fun h' v h₁ h₂ => h' v ((denNT_of (h.notN ha)).mpr h₁) ((denNT_of (h.notN hb)).mpr h₂)⟩
    · exact viaInter fun m => disj_seen_nonmap_r (D m) a (.map S) (node_nonmap hb)
  · exact viaInter fun m => disj_seen_nonmap_l (D m) b (.map S) (node_nonmap ha)

/-- `empty_difference_subtype?/3` with the node computes on its expansion. -/
theorem an_esub (ef : EF nd E V den tl K) (h : NodeOkT nd E) {a b : Term} (S : List (Term × Term))
    (ha : DENT nd E a) (hb : DENT nd E b) :
    ∃ s : Bool, (∀ m, K + 1 ≤ m →
        Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a b (.map S) = .ok (boolAtom s)) ∧
      ∀ N, lh a < N → lh b < N → SafeN N S → (s = Bool.true ↔ ∀ v, denNT nd den a v → denNT nd den b v) := by
  obtain ⟨A, eA, sA, lA, -, rA⟩ := h.red (den := den) ha
  obtain ⟨B, eB, sB, lB, -, rB⟩ := h.red (den := den) hb
  obtain ⟨s, run, ex⟩ := ef.esub S eA eB
  refine ⟨s, fun m hm => ?_, fun N la lb safe => ?_⟩
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have e₁ : Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D (m' + 1)) a b (.map S) =
        Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D (m' + 1)) A b (.map S) := by
      rcases rA with rfl | ⟨t, rfl⟩
      · rfl
      · exact edsub_node_l t.node m' (expand_isT t m') b _
    have e₂ : Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D (m' + 1)) A b (.map S) =
        Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D (m' + 1)) A B (.map S) := by
      rcases rB with rfl | ⟨t, rfl⟩
      · rfl
      · exact edsub_node_r t.node m' (expand_isT t m') A _
    rw [e₁, e₂]; exact run _ (by omega)
  · rw [ex N (by omega) (by omega) safe]
    exact ⟨fun h' v hv => (sB v).mpr (h' v ((sA v).mp hv)), fun h' v hv => (sB v).mp (h' v ((sA v).mpr hv))⟩

/-- `subtype?/3` with the node computes on its expansion. -/
theorem an_gsub (ef : EF nd E V den tl K) (h : NodeOkT nd E) {a b : Term} (S : List (Term × Term))
    (ha : DENT nd E a) (hb : DENT nd E b) :
    ∃ s : Bool, (∀ m, K + 1 ≤ m →
        Elixir.Module.Types.Descr.«subtype?/3» (D m) a b (.map S) = .ok (boolAtom s)) ∧
      ∀ N, lh a < N → lh b < N → SafeN N S → (s = Bool.true ↔ ∀ v, denNT nd den a v → denNT nd den b v) := by
  obtain ⟨A, eA, sA, lA, -, rA⟩ := h.red (den := den) ha
  obtain ⟨B, eB, sB, lB, -, rB⟩ := h.red (den := den) hb
  obtain ⟨s, run, ex⟩ := ef.gsub S eA eB
  refine ⟨s, fun m hm => ?_, fun N la lb safe => ?_⟩
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have e₁ : Elixir.Module.Types.Descr.«subtype?/3» (D (m' + 1)) a b (.map S) =
        Elixir.Module.Types.Descr.«subtype?/3» (D (m' + 1)) A b (.map S) := by
      rcases rA with rfl | ⟨t, rfl⟩
      · rfl
      · exact sub3_node_l t.node m' (expand_isT t m') b _
    have e₂ : Elixir.Module.Types.Descr.«subtype?/3» (D (m' + 1)) A b (.map S) =
        Elixir.Module.Types.Descr.«subtype?/3» (D (m' + 1)) A B (.map S) := by
      rcases rB with rfl | ⟨t, rfl⟩
      · rfl
      · exact sub3_node_r t.node m' (expand_isT t m') A _
    rw [e₁, e₂]; exact run _ (by omega)
  · rw [ex N (by omega) (by omega) safe]
    exact ⟨fun h' v hv => (sB v).mpr (h' v ((sA v).mp hv)), fun h' v hv => (sB v).mp (h' v ((sA v).mpr hv))⟩

theorem an_fuseU (ef : EF nd E V den tl K) (h : NodeOkT nd E) {a b : Term} (n : Int) (ha : DENT nd E a)
    (hb : DENT nd E b) (ne : compareExact (fuel a b) a b ≠ .eq) : ∃ r,
    (∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3» (D m) a b (.integer n) = .ok r) ∧
      (r = .atom "nil" ∨ (DENT nd E r ∧ ∀ v, denNT nd den r v ↔ denNT nd den a v ∨ denNT nd den b v)) := by
  rcases ha with ha | ha
  rotate_left
  · exact ⟨_, fun _ _ => fuse_node_l ha.node _ _ _, Or.inl rfl⟩
  rcases hb with hb | hb
  rotate_left
  · exact ⟨_, fun _ _ => fuse_node_r hb.node _ _ _, Or.inl rfl⟩
  obtain ⟨r, run, out⟩ := ef.fuseU n ha hb ne
  refine ⟨r, fun m hm => run m (by omega), out.imp id fun ⟨hr, sem⟩ => ⟨Or.inl hr, fun v => ?_⟩⟩
  rw [denNT_of (h.notN hr), denNT_of (h.notN ha), denNT_of (h.notN hb)]
  exact sem v

theorem an_fuse (ef : EF nd E V den tl K) (h : NodeOkT nd E) {a b : Term} (n : Int) {m : Nat} (ha : DENT nd E a)
    (hb : DENT nd E b) (ne : compareExact (fuel a b) a b ≠ .eq) (hm : K + 1 ≤ m) : ∃ r,
    Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3» (D m) a b (.integer n) = .ok r ∧
      (r = .atom "nil" ∨ (DENT nd E r ∧ ∀ v, denNT nd den r v ↔ denNT nd den a v ∨ denNT nd den b v)) :=
  let ⟨r, run, out⟩ := an_fuseU ef h n ha hb ne; ⟨r, run m hm, out⟩

theorem noList_expN (e : Term) (k : Int) :
    noList [(.atom "atom", .tuple #[.atom "union", .map [(.atom "nil", .nil)]]), (.atom "tuple", litN e k)] =
      [(.atom "atom", .tuple #[.atom "union", .map [(.atom "nil", .nil)]]), (.atom "tuple", litN e k)] := by
  simp [noList]

theorem an_tail (ef : EF nd E V den tl K) (h : NodeOkT nd E) {e : Term} (he : DENT nd E e) :
    ∃ e', (∀ m, 1 ≤ m → Elixir.Module.Types.Descr.«list_tail_unfold/1» (D m) e = .ok e') ∧ DENT nd E e' ∧
      (∀ v, denNT nd den e' v ↔ denNT nd den e v ∧ ¬tl v) ∧ lh e' ≤ lh e := by
  rcases he with he | he
  · obtain ⟨e', run, he', sem, l⟩ := ef.tail he
    refine ⟨e', run, Or.inl he', fun v => ?_, l⟩
    rw [denNT_of (h.notN he'), denNT_of (h.notN he)]
    exact sem v
  · obtain ⟨e'', run'', -, sem'', -⟩ := ef.tail (h.exp he)
    have r := run'' 1 (Nat.le_refl _)
    simp only [expN] at r
    rw [tail_map, noList_expN] at r
    simp only [Except.ok.injEq] at r
    subst r
    refine ⟨_, fun m hm => ?_, Or.inl (h.exp he), fun v => ?_, Nat.le_of_eq (by rw [lh_expN he, lh_isT he])⟩
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      exact tail_node he.node m' (expand_isT he m')
    · rw [denNT_of (h.notN (h.exp he)), denNT_node he]
      simp only [expN] at sem'' ⊢
      exact ⟨fun d => ⟨d, ((sem'' v).mp d).2⟩, fun d => d.1⟩

/-- Element types equal to a node are nodes. -/
theorem node_cmp {n x : Term} (hn : ∃ xs, n = .tuple xs) (hx : x = .atom "term" ∨ (∃ X, x = .map X) ∨ IsNode x)
    (h : Term.compare (Term.fuel n x) n x = .eq) : IsNode x := by
  obtain ⟨xs, rfl⟩ := hn
  rcases hx with rfl | ⟨X, rfl⟩ | hx
  · rw [compare_step] at h; simp [Compare.compareStep] at h
  · rw [compare_step] at h; simp [Compare.compareStep] at h
  · exact hx

theorem expN_exact {e e' : Term} (he : IsT nd e) (he' : IsT nd e') (k : Int) :
    compareExact (fuel (expN e k) (expN e' k)) (expN e k) (expN e' k) = .eq := by
  have ee := isT_exact he he'
  apply map_compareExact_eq_of_lookup
  intro q
  simp only [mapLookup, equalExact_eq_decide, List.find?_cons, List.find?_nil]
  by_cases a : compareExact (fuel q (.atom "atom")) q (.atom "atom") = .eq
  · simp [a]
  by_cases t : compareExact (fuel q (.atom "tuple")) q (.atom "tuple") = .eq
  · simp [t, a, litN, Term.list, compareExact_tuple, List.compareLex_cons_cons, compareExact_cons, ee,
      List.compareLex_nil_nil]
  · simp [t, a]

theorem an_resp (ef : EF nd E V den tl K) (h : NodeOkT nd E) {e e' : Term} {v : V} (he : DENT nd E e)
    (he' : DENT nd E e') (c : Term.compare (Term.fuel e e') e e' = .eq) (d : denNT nd den e' v) : denNT nd den e v := by
  rcases he with he | he <;> rcases he' with he' | he'
  · rw [denNT_of (h.notN he')] at d
    rw [denNT_of (h.notN he)]
    exact ef.resp he he' c d
  · obtain rfl := he'.eq
    exact absurd (ef.node he (node_cmp ⟨_, rfl⟩ (ef.shape he) (Lynx.Term.compare_eq_symm c))) (h.notN he)
  · obtain rfl := he.eq
    exact absurd (ef.node he' (node_cmp ⟨_, rfl⟩ (ef.shape he') c)) (h.notN he')
  · rw [denNT_node he'] at d
    rw [denNT_node he]
    exact ef.resp (h.exp he) (h.exp he') (compare_eq_of_compareExact_eq _ _ (expN_exact he he' _)) d

/-- Element types with the node: operations on the node compute on its expansion. -/
theorem addNode (ef : EF nd E V den tl K) (h : NodeOkT nd E) :
    EF nd (DENT nd E) V (denNT nd den) tl (K + 1) where
  pos := by omega
  term := Or.inl ef.term
  none := Or.inl ef.none
  den_term := fun v => (denNT_of isT_term).mpr (ef.den_term v)
  static := fun {a} ha => by
    rcases ha with ha | ha
    · exact ef.static ha
    · exact Or.inr (Or.inr ⟨_, _, _, ha.eq⟩)
  node := fun {a} ha hn => by
    rcases ha with ha | ha
    · exact ef.node ha hn
    · exact ha
  low := fun {a} ha z => by
    rcases ha with ha | ha
    · exact ef.low ha z
    · rw [lh_isT ha] at z; cases z
  cinter := fun ha hb ca cb hm run => an_cinter ef h ha hb ca cb hm run
  cdiff := fun ha hb ca cb hm run => an_cdiff ef h ha hb ca cb hm run
  cempty := fun ha ca hS hm run => an_cempty ef h ha ca hS hm run
  inhabited := ef.inhabited
  resp := fun he he' c d => an_resp ef h he he' c d
  union := fun ha hb => an_union ef h ha hb
  inter := fun ha hb => an_inter ef h ha hb
  diff := fun ha hb => an_diff ef h ha hb
  opt_unionU := fun S ha hb => an_opt_unionU ef h S ha hb
  opt_interU := fun S ha hb => an_opt_interU ef h S ha hb
  opt_diffU := fun S ha hb => an_opt_diffU ef h S ha hb
  empty := fun S ha => an_empty ef h S ha
  sub := fun ha hb => an_sub ef h ha hb
  subc := fun ha hb incl m hm => an_subc ef h ha hb incl (by omega)
  disj := fun ha hb => an_disj ef h ha hb
  sdisj := fun S ha hb => an_sdisj ef h S ha hb
  esub := fun S ha hb => an_esub ef h S ha hb
  gsub := fun S ha hb => an_gsub ef h S ha hb
  fuseU := fun n ha hb ne => an_fuseU ef h n ha hb ne
  tail := fun he => an_tail ef h he
  tl_witness := ef.tl_witness

end


/-! The bottom level: types over pure tuple fields, top list and map fields, and the node. -/

theorem pure_of_descr {nd : Term} {X : List (Term × Term)}
    (sX : DescrC FunTop (OField (PureLit nd)) (FieldOk "list") (FieldOk "map") X) : PureMap nd X := by
  refine ⟨fun q h => ?_, fun name w hw => ?_⟩
  · obtain ⟨name, m, rfl⟩ := sX.keys q h
    rcases names_mem m with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rcases sX.fields name w hw with ⟨rfl, f⟩ | ⟨rfl, f⟩ | ⟨rfl, f⟩ | ⟨rfl, f⟩ | ⟨rfl, f⟩ | ⟨rfl, f⟩
    · obtain ⟨b, rfl, h₁, h₂⟩ := f
      exact Or.inl (Or.inl ⟨rfl, b, rfl, h₁, h₂⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨rfl, f.1, f.2⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨by decide, by decide, by rw [show w = funTopT from f]; rfl⟩))
    · exact Or.inl f
    · exact Or.inr ⟨rfl, f⟩
    · exact Or.inl f

/-- The step to the bottom level. -/
theorem step0 (nd : Term) : StepOk nd (fun _ => Pure nd) 8 FunTop (OField (PureLit nd)) (FieldOk "list")
    (FieldOk "map") Resp Resp Resp FVT where
  ks := kinds0 nd (by omega)
  fc := fcOf 8
  ftop := rfl
  fz := fun hx _ => hx
  fvw := ⟨.nil, fun _ => Bool.true, resp_const _, trivial⟩
  nest := fun {a N} ha _ => by
    rcases ha with rfl | ⟨X, rfl, sX⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨X, rfl, pure_of_descr sX⟩)
  ops := fun _ => ⟨(pureOk nd).mono (by omega), (pureDiff nd).mono (by omega), (pureFun nd).mono (by omega)⟩
  jops := fun _ => (pureDisj nd).mono (by omega)
  tz := fun {x} fx z => by
    rcases fx with ⟨k, rfl⟩ | wx
    · exact ⟨k, rfl⟩
    · have := pure_one (Or.inr wx) (fun k h => by subst h; exact absurd (Bdd.leaf_iff.mp wx) (pureLit_not _ · ⟨_, rfl⟩))
      omega
  lz := fun {x} fx _ => by
    have := topF_of (Or.inl rfl) fx
    simp [topValue] at this
    exact this.symm
  mz := fun {x} fx _ => by
    have := topF_of (Or.inr rfl) fx
    simp [topValue] at this
    exact ⟨_, this.symm⟩
  treal := fun c {x} _ _ => ⟨fun _ => c, resp_const c, rfl⟩

/-- Maps of a single tuple field are exactly equal when their fields are. -/
theorem single_exact {A B : List (Term × Term)} {x y : Term}
    (tA : mapLookup A (.atom "tuple") = some x) (tB : mapLookup B (.atom "tuple") = some y)
    (sA : Erlang.erlang.«map_size/1» (.map A) = .ok (.integer 1))
    (sB : Erlang.erlang.«map_size/1» (.map B) = .ok (.integer 1)) (e : compareExact (fuel x y) x y = .eq) :
    compareExact (fuel (.map A) (.map B)) (.map A) (.map B) = .eq := by
  apply map_compareExact_eq_of_lookup
  intro q
  by_cases hq : compareExact (fuel q (.atom "tuple")) q (.atom "tuple") = .eq
  · rw [mapLookup_congr hq, mapLookup_congr hq, tA, tB]
    exact Option.Rel.some e
  · have nA : mapLookup A q = none := by
      cases h : mapLookup A q with
      | none => rfl
      | some x => exact absurd (size_one_keys sA h tA) hq
    have nB : mapLookup B q = none := by
      cases h : mapLookup B q with
      | none => rfl
      | some x => exact absurd (size_one_keys sB h tB) hq
    rw [nA, nB]; exact Option.Rel.none

/-- Maps of a single top tuple field hold exactly the tuples. -/
theorem den_single_top {A : List (Term × Term)} {k : Term}
    (tA : mapLookup A (.atom "tuple") = some (.tuple #[k, .atom "open", .nil]))
    (sA : Erlang.erlang.«map_size/1» (.map A) = .ok (.integer 1)) (v : PtG Resp Resp Resp FVT) :
    denD (.map A) v ↔ v.1.1 = "tuple" := by
  obtain ⟨⟨name, p⟩, -, -⟩ := v
  rw [denD_map]
  by_cases hn : name = "tuple"
  · subst hn; simp [tA, dn_tuple, denO_top]
  · simp [single_other sA tA hn, dn_none, hn]

/-- Leaves of pure tuple fields: the top leaf or the expansion literal. -/
theorem pure3 {nd k tag e : Term} (h : OField (PureLit nd) (.tuple ⟨[k, tag, e]⟩)) :
    (tag = .atom "open" ∧ e = .nil) ∨
      ∃ e₀, IsT nd e₀ ∧ k = .integer (keyOf nd) ∧ tag = .atom "closed" ∧ e = Term.list [.atom "term", e₀] := by
  rcases pure_cases h with ⟨k', ex⟩ | ex | ex | ⟨e₀, h₀, ex⟩ | ⟨j, e₀, c, u, d, h₀, ex⟩
  · simp at ex; exact Or.inl ⟨ex.2.1, ex.2.2⟩
  · cases ex
  · cases ex
  · simp [litN] at ex; exact Or.inr ⟨e₀, h₀, ex.1, ex.2.1, ex.2.2⟩
  · simp at ex

/-- Fusing the elements of pure tuple fields of the bottom level does not depend on the dispatcher. -/
theorem pure_elems_congr {nd e₁ e₂ : Term}
    (h₁ : e₁ = .nil ∨ ∃ e₀, IsT nd e₀ ∧ e₁ = Term.list [.atom "term", e₀])
    (h₂ : e₂ = .nil ∨ ∃ e₀, IsT nd e₀ ∧ e₂ = Term.list [.atom "term", e₀]) (d d' : Dispatcher) (z : Term) :
    Elixir.Module.Types.Descr.«opt_tuple_fuse_elements/4» d e₁ e₂ .nil z =
      Elixir.Module.Types.Descr.«opt_tuple_fuse_elements/4» d' e₁ e₂ .nil z := by
  rcases h₁ with rfl | ⟨a, ha, rfl⟩ <;> rcases h₂ with rfl | ⟨b, hb, rfl⟩
  all_goals try simp only [Term.list]
  all_goals unfold Elixir.Module.Types.Descr.«opt_tuple_fuse_elements/4»
  all_goals try simp [Erlang.erlang.«=:=/2»]
  have ee := isT_exact hb ha
  unfold Elixir.Module.Types.Descr.«opt_tuple_fuse_elements/4»
  simp [Erlang.erlang.«=:=/2», ee]
  unfold Elixir.Module.Types.Descr.«opt_tuple_fuse_elements/4»
  simp

/-- Fusing types of the bottom level, at one call depth. -/
theorem fuse0_at (nd : Term) {a b : Term} (n : Int) {m : Nat}
    (ha : DEG FunTop (OField (PureLit nd)) (FieldOk "list") (FieldOk "map") a)
    (hb : DEG FunTop (OField (PureLit nd)) (FieldOk "list") (FieldOk "map") b)
    (ne : compareExact (fuel a b) a b ≠ .eq) (hm : 8 + 14 ≤ m) : ∃ r,
    Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3» (D m) a b (.integer n) = .ok r ∧
      (r = .atom "nil" ∨ (DEG FunTop (OField (PureLit nd)) (FieldOk "list") (FieldOk "map") r ∧
        ∀ v : PtG Resp Resp Resp FVT, denD r v ↔ denD a v ∨ denD b v)) := by
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · exact ⟨_, fuse_term_l _ _ _, Or.inl rfl⟩
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · exact ⟨_, fuse_term_r _ _ _, Or.inl rfl⟩
  obtain ⟨u, hu, urun, usem, -⟩ := de_union (step0 nd) (Or.inr ⟨A, rfl, sA⟩) (Or.inr ⟨B, rfl, sB⟩)
  have run := urun m hm
  obtain ⟨c₁, r₁⟩ := aob_bool (.map A)
  obtain ⟨c₂, r₂⟩ := aob_bool (.map B)
  have second : ∃ r, (do
      let _19 ← Lynx.Except.andAlso (Elixir.Module.Types.Descr.«atom_or_bitmap_only?/1» (.map A))
        (Elixir.Module.Types.Descr.«atom_or_bitmap_only?/1» (.map B)) Bool.true
      Lynx.Except.guard (Except.ok (_19.isMember [Term.atom "false", Term.atom "nil"]))
        (fun _ => pure (Term.atom "nil")) fun _ => Elixir.Module.Types.Descr.«bare_union/2» (D m) (.map A) (.map B)) = .ok r ∧
      (r = .atom "nil" ∨ (DEG FunTop (OField (PureLit nd)) (FieldOk "list") (FieldOk "map") r ∧
        ∀ v : PtG Resp Resp Resp FVT, denD r v ↔ denD (.map A) v ∨ denD (.map B) v)) := by
    rw [r₁, r₂]
    cases c₁ <;> cases c₂ <;>
      simp [Lynx.Except.andAlso, boolAtom, isMember, run, hu, usem]
  rw [Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3».eq_def]
  simp only [getMapKeys_single]
  split
  · rename_i k₀ tag e₁ hA
    have hxA : mapLookup A (.atom "tuple") = some (.tuple ⟨[k₀, tag, e₁]⟩) := by
      cases h : mapLookup A (.atom "tuple") <;> simp_all
    split
    · rename_i k₁ tag₂ e₂ hB
      have hxB : mapLookup B (.atom "tuple") = some (.tuple ⟨[k₁, tag₂, e₂]⟩) := by
        cases h : mapLookup B (.atom "tuple") <;> simp_all
      obtain ⟨sa, hsa⟩ : ∃ sa : Int, Erlang.erlang.«map_size/1» (.map A) = .ok (.integer sa) :=
        ⟨_, by simp [Erlang.erlang.«map_size/1»]; rfl⟩
      obtain ⟨sb, hsb⟩ : ∃ sb : Int, Erlang.erlang.«map_size/1» (.map B) = .ok (.integer sb) :=
        ⟨_, by simp [Erlang.erlang.«map_size/1»]; rfl⟩
      have pA := fieldC_tuple (sA.fields _ _ hxA)
      have pB := fieldC_tuple (sB.fields _ _ hxB)
      have fallback : ∀ (x : Except Exception Term),
          (∀ c₁ c₂ : Bool, Elixir.Module.Types.Descr.«atom_or_bitmap_only?/1» (.map A) = .ok (boolAtom c₁) →
            Elixir.Module.Types.Descr.«atom_or_bitmap_only?/1» (.map B) = .ok (boolAtom c₂) →
            x = .ok (if c₁ && c₂ then u else .atom "nil")) →
          ∃ r, x = .ok r ∧ (r = .atom "nil" ∨ (DEG FunTop (OField (PureLit nd)) (FieldOk "list") (FieldOk "map") r ∧
            ∀ v : PtG Resp Resp Resp FVT, denD r v ↔ denD (.map A) v ∨ denD (.map B) v)) := by
        intro x hx
        refine ⟨_, hx c₁ c₂ r₁ r₂, ?_⟩
        cases c₁ <;> cases c₂ <;> simp [hu, usem]
      by_cases G : compareExact (fuel tag₂ tag) tag₂ tag = .eq ∧ sa = 1 ∧ sb = 1 ∧ 0 < n
      · obtain ⟨et, rfl, rfl, pos⟩ := G
        have sub : Erlang.erlang.«-/2» (.integer n) (.integer 1) = .ok (.integer (n - 1)) := by
          rw [Erlang.erlang.«-/2_integers»]
        have pc : compare n 0 = Ordering.gt := by exact Int.compare_eq_gt.mpr pos
        rcases pure3 pA with ⟨rfl, rfl⟩ | ⟨eA₀, hA₀, rfl, rfl, rfl⟩ <;>
          rcases pure3 pB with ⟨rfl, rfl⟩ | ⟨eB₀, hB₀, rfl, rfl, rfl⟩ <;> simp at et
        · obtain ⟨kf, hk, -⟩ := leaf_new_key "open" (Or.inl rfl) []
          simp only [Term.list] at hk
          refine ⟨_, ?_, Or.inr ⟨Or.inr ⟨[(.atom "tuple", .tuple #[.integer kf, .atom "open", .nil])], rfl,
            ⟨fun q h => ?_, fun name w h => ?_⟩⟩, fun v => ?_⟩⟩
          · simp [hsa, hsb, Erlang.erlang.«=:=/2», Lynx.Except.andAlso,
              Erlang.erlang.«and/2», Erlang.erlang.«==/2», Erlang.erlang.«>/2», pc, isMember]
            rw [Elixir.Module.Types.Descr.«opt_tuple_fuse_elements/4».eq_def]
            simp [Erlang.lists.«reverse/1», hk]
          · simp only [mapLookup, List.find?_cons, List.find?_nil, equalExact_eq_decide] at h
            by_cases e : compareExact (fuel q (.atom "tuple")) q (.atom "tuple") = .eq
            · exact ⟨"tuple", by simp [names], (compareExact_eq_atom _ _).mp e⟩
            · simp [e] at h
          · simp only [mapLookup, List.find?_cons, List.find?_nil, compareExact_eq_atom, Term.atom.injEq, equalExact_eq_decide] at h
            by_cases e : name = "tuple"
            · subst e; simp at h; subst h
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨kf, rfl⟩⟩))))
            · simp [e] at h
          · have one : mapLookup [(.atom "tuple", .tuple #[.integer kf, .atom "open", .nil])] (.atom "tuple") =
                some (.tuple #[.integer kf, .atom "open", .nil]) := by simp [mapLookup]
            rw [den_single_top one (by simp [Erlang.erlang.«map_size/1»]; rfl), den_single_top hxA hsa,
              den_single_top hxB hsb, or_self]
        · exfalso
          apply ne
          refine single_exact hxA hxB hsa hsb ?_
          have := pureLit_exact ⟨eB₀, hB₀, rfl⟩ ⟨eA₀, hA₀, rfl⟩
          simpa [litN, Term.list] using this
      · refine fallback _ fun c₁ c₂ r₁ r₂ => ?_
        have pc : compare n 0 = Ordering.gt ↔ 0 < n := Int.compare_eq_gt
        by_cases e₁ : compareExact (fuel tag₂ tag) tag₂ tag = .eq <;> by_cases e₂ : sa = 1 <;> by_cases e₃ : sb = 1 <;> by_cases e₄ : 0 < n <;>
          simp only [e₁, e₂, e₃, e₄, and_self, not_true_eq_false] at G <;>
          cases c₁ <;> cases c₂ <;>
          simp [hsa, hsb, e₁, e₂, e₃, e₄, pc, r₁, r₂, run, Erlang.erlang.«=:=/2»,
            Lynx.Except.andAlso, Erlang.erlang.«and/2», Erlang.erlang.«==/2»,
            Erlang.erlang.«>/2», isMember, boolAtom]
    · exact second
  · exact second

/-- Fusing types of the bottom level. -/
theorem fuse0 (nd : Term) : FuseOk 8 FunTop (OField (PureLit nd)) (FieldOk "list") (FieldOk "map") Resp Resp Resp FVT := by
  intro a b n ha hb ne
  obtain ⟨r, run, out⟩ := fuse0_at nd n ha hb ne (Nat.le_refl _)
  refine ⟨r, fun m hm => ?_, out⟩
  rw [← run]
  rcases ha with rfl | ⟨A, rfl, sA⟩
  · rw [fuse_term_l, fuse_term_l]
  rcases hb with rfl | ⟨B, rfl, sB⟩
  · rw [fuse_term_r, fuse_term_r]
  obtain ⟨u, -, urun, -, -⟩ := de_union (step0 nd) (Or.inr ⟨A, rfl, sA⟩) (Or.inr ⟨B, rfl, sB⟩)
  have u₁ := urun m (by omega)
  have u₂ := urun (8 + 14) (by omega)
  rw [Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3».eq_def,
    Elixir.Module.Types.Descr.«opt_tuple_fuse_element/3».eq_def]
  simp only [getMapKeys_single]
  split
  · rename_i k₀ tag e₁ hA
    have hxA : mapLookup A (.atom "tuple") = some (.tuple ⟨[k₀, tag, e₁]⟩) := by
      cases h : mapLookup A (.atom "tuple") <;> simp_all
    split
    · rename_i k₁ tag₂ e₂ hB
      have hxB : mapLookup B (.atom "tuple") = some (.tuple ⟨[k₁, tag₂, e₂]⟩) := by
        cases h : mapLookup B (.atom "tuple") <;> simp_all
      have q₁ : e₁ = .nil ∨ ∃ e₀, IsT nd e₀ ∧ e₁ = Term.list [.atom "term", e₀] := by
        rcases pure3 (fieldC_tuple (sA.fields _ _ hxA)) with ⟨-, h⟩ | ⟨e₀, h₀, -, -, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨e₀, h₀, h⟩
      have q₂ : e₂ = .nil ∨ ∃ e₀, IsT nd e₀ ∧ e₂ = Term.list [.atom "term", e₀] := by
        rcases pure3 (fieldC_tuple (sB.fields _ _ hxB)) with ⟨-, h⟩ | ⟨e₀, h₀, -, -, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨e₀, h₀, h⟩
      simp only [u₁, u₂, pure_elems_congr q₁ q₂ (D m) (D (8 + 14))]
    · simp [u₁, u₂]
  · simp [u₁, u₂]

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-- Classes indexed by levels that grow with the level grow along any climb. -/
theorem lvl_le {F : Nat → Term → Prop} (mono : ∀ {i a}, F i a → F (i + 1) a) {i j : Nat} {a : Term} (le : i ≤ j)
    (h : F i a) : F j a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  induction k with
  | zero => exact h
  | succ k ih => exact mono (ih (by omega))

/-! Optimized differences of map types whose literals climb levels: the comparison of two map literals whose fields
hold elements of a class `Fin` answers with differences and intersections whose fields hold elements of a class `Fd`,
and with unions whose fields hold elements of a class `Fu`; with all three the levels of a family of classes,
`bdd_difference/3` on map BDDs climbs a number of levels bounded by the numbers of literals of its BDDs
(`diff3C_ok`). -/

theorem leafOrBot_mono {ok ok' : Term → Prop} (h : ∀ {t}, ok t → ok' t) {t : Term} (ht : LeafOrBot ok t) :
    LeafOrBot ok' t := by
  rcases ht with rfl | ⟨k, x, y, rfl, okt⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨k, x, y, rfl, h okt⟩

/-! Differences guided by comparing leaves whose answers all climb levels: the comparison of two leaves of a level
answers with differences, intersections and unions one level higher. Then `bdd_difference/3` climbs at most a number
of levels that only depends on how many literals its two BDDs have (their literals are ordered along every path, so
the number of literals bounds the paths, and the results of the bare operations only have literals of their
operands), and its result has at most a number of literals that only depends on those two numbers. -/

/-- Leaf comparisons of the levels below `M` answer with leaves one level up. -/
def CmpSpecC (Val : (Term → Bool) → Prop) (ok : Nat → Term → Prop) (M : Nat) {ι : Type} (I : ι → Prop)
    (ds : ι → Dispatcher) (cmp : Term) : Prop :=
  ∀ i, i < M → ∀ a₁ a₂ type, TypeOk type → ok i a₁ → ok i a₂ →
    ∃ res, (∀ ix, I ix → (ds ix).pure cmp #[a₁, a₂, type] = .ok res) ∧ CmpOkG Val (ok (i + 1)) (ok (i + 1)) a₁ a₂ type res

/-- What `bdd_difference/3` guarantees, with a bound on the literals of its result. -/
def Diff3C (Val : (Term → Bool) → Prop) (ok : Term → Prop) (t : Nat) {ι : Type} (I : ι → Prop) (ds : ι → Dispatcher)
    (cmp a b : Term) : Prop :=
  ∃ r, (∀ ix, I ix → Elixir.Module.Types.Descr.«bdd_difference/3» (ds ix) a b cmp = .ok r) ∧ Bdd ok r ∧ LitsLe t r ∧
    ∀ ρ, Val ρ → eval ρ r = (eval ρ a && !eval ρ b)

theorem Diff3C.mono {Val : (Term → Bool) → Prop} {ok ok' : Term → Prop} {t t' : Nat} {ι : Type} {I : ι → Prop}
    {ds : ι → Dispatcher} {cmp a b : Term} (h : Diff3C Val ok t I ds cmp a b) (hok : ∀ x, ok x → ok' x) (ht : t ≤ t') :
    Diff3C Val ok' t' I ds cmp a b :=
  let ⟨r, run, w, u, s⟩ := h
  ⟨r, run, w.mono hok, u.mono ht, s⟩

theorem diff3C_plain {Val : (Term → Bool) → Prop} (resp : ∀ ρ, Val ρ → Resp ρ) {ok : Term → Prop} {ι : Type}
    {I : ι → Prop} {ds : ι → Dispatcher}
    {cmp a b : Term} {na nb : Nat} (wa : Bdd ok a) (wb : Bdd ok b) (ua : LitsLe na a) (ub : LitsLe nb b)
    (run : ∀ ix, I ix → Elixir.Module.Types.Descr.«bdd_difference/3» (ds ix) a b cmp =
      Elixir.Module.Types.Descr.«bdd_difference/2» a b) :
    Diff3C Val ok (na + nb) I ds cmp a b := by
  obtain ⟨r, hr, okr, semr⟩ := diff_ok wa wb
  exact ⟨r, fun ix hix => by rw [run ix hix, hr], okr ok wa wb, litsLe_op (fun ok => okr ok) ua ub, fun ρ v => semr ρ (resp ρ v)⟩

/-- How many literals `bdd_difference/3` of a BDD with `n` literals minus a leaf gives at most. -/
def climbT : Nat → Nat
  | 0 => 1
  | n + 1 => n + 2 + 2 * climbT n

theorem climbT_ge : ∀ n, n + 1 ≤ climbT n
  | 0 => by simp [climbT]
  | n + 1 => by have := climbT_ge n; simp only [climbT]; omega

theorem bdd_liftL {ok : Nat → Term → Prop} (mono : ∀ {i t}, ok i t → ok (i + 1) t) {i j : Nat} {b : Term}
    (le : i ≤ j) (w : Bdd (ok i) b) : Bdd (ok j) b :=
  w.mono fun _ h => lvl_le (F := ok) mono le h

section
variable {Val : (Term → Bool) → Prop} {ok : Nat → Term → Prop}
  (resp : ∀ ρ, Val ρ → Resp ρ) (mono : ∀ {i t}, ok i t → ok (i + 1) t)
include resp mono

/-- Leaves minus leaves, one level up. -/
theorem diff3C_leaves {ι : Type} {I : ι → Prop} {ds : ι → Dispatcher} {cmp : Term} {M : Nat}
    (spec : CmpSpecC Val ok M I ds cmp) {i n : Nat}
    (hi : i < M) (k₁ : Int) (x₁ y₁ : Term) (k₂ : Int) (x₂ y₂ : Term)
    (h₁ : ok i (.tuple #[.integer k₁, x₁, y₁])) (h₂ : ok i (.tuple #[.integer k₂, x₂, y₂]))
    (u₁ : LitsLe n (.tuple #[.integer k₁, x₁, y₁])) :
    Diff3C Val (ok (i + 1)) (n + 1) I ds cmp (.tuple #[.integer k₁, x₁, y₁]) (.tuple #[.integer k₂, x₂, y₂]) := by
  obtain ⟨res, run, cmpOk⟩ := spec i hi _ _ (.atom "none") (Or.inl rfl) h₁ h₂
  have w₁ : Bdd (ok (i + 1)) (.tuple #[.integer k₁, x₁, y₁]) := Bdd.leaf_iff.mpr (mono h₁)
  have w₂ : Bdd (ok (i + 1)) (.tuple #[.integer k₂, x₂, y₂]) := Bdd.leaf_iff.mpr (mono h₂)
  have p := litsLe_leaf_pos u₁
  rcases cmpOk with ⟨rfl, disj⟩ | ⟨rfl, sub⟩ | ⟨ad, at', rfl, had, -, -, sad, -, -, -⟩ | rfl
  · refine ⟨_, fun ix hix => ?_, w₁, u₁.mono (by omega), fun ρ v => ?_⟩
    · rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]; simp only [run ix hix, Lynx.Except.ok_bind]; rfl
    · have := disj ρ v
      simp only [eval_leaf] at this ⊢
      revert this; cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k₂, x₂, y₂]) <;> simp
  · refine ⟨_, fun ix hix => ?_, Bdd.bot, litsLe_bot.mono (Nat.zero_le _), fun ρ v => ?_⟩
    · rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]; simp only [run ix hix, Lynx.Except.ok_bind]; rfl
    · have := sub ρ v
      simp only [eval_leaf] at this ⊢
      revert this; cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k₂, x₂, y₂]) <;> simp
  · refine ⟨ad, fun ix hix => ?_, had.bdd, (litsLe_leafOrBot had).mono (by omega),
      fun ρ v => by simp only [eval_leaf]; exact sad ρ v⟩
    rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]; simp only [run ix hix, Lynx.Except.ok_bind]; rfl
  · refine diff3C_plain resp w₁ w₂ u₁ (litsLe_leaf k₂ x₂ y₂) fun ix hix => ?_
    rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]; simp only [run ix hix, Lynx.Except.ok_bind]

/-- BDDs with `n` literals of a level minus leaves of that level climb at most `n` levels, along the dual branches
(where the answers' unions are subtracted). -/
theorem diff3C_left {ι : Type} {I : ι → Prop} {ds : ι → Dispatcher} {cmp : Term} {M : Nat}
    (spec : CmpSpecC Val ok M I ds cmp) :
    ∀ n i, i + n ≤ M → ∀ b₁, Bdd (ok i) b₁ → LitsLe n b₁ → ∀ (k : Int) x y, ok i (.tuple #[.integer k, x, y]) →
      Diff3C Val (ok (i + n)) (climbT n) I ds cmp b₁ (.tuple #[.integer k, x, y]) := by
  intro n
  induction n with
  | zero =>
    intro i _ b₁ w₁ u₁ k x y h₂
    have w₂ : Bdd (ok i) (.tuple #[.integer k, x, y]) := Bdd.leaf_iff.mpr h₂
    rcases w₁.shape with rfl | rfl | ⟨k₁, x₁, y₁, rfl⟩ | ⟨h₁, l₁, c₁, u₁', d₁, rfl⟩
    · exact (diff3C_plain resp w₁ w₂ u₁ (litsLe_leaf k x y) (fun _ _ => d3_top_left _ _ _)).mono (fun _ h => h) (by simp [climbT])
    · exact (diff3C_plain resp w₁ w₂ u₁ (litsLe_leaf k x y) (fun _ _ => d3_bot_left _ _ _)).mono (fun _ h => h) (by simp [climbT])
    · exact absurd (litsLe_leaf_pos u₁) (by omega)
    · exact absurd (litsLe_node u₁).1 (by omega)
  | succ n ih =>
    intro i hi b₁ w₁ ub₁ k x y h₂
    have w₂ : Bdd (ok i) (.tuple #[.integer k, x, y]) := Bdd.leaf_iff.mpr h₂
    have hT := climbT_ge n
    have lup : ∀ {j : Nat} {b : Term}, j ≤ i + (n + 1) → Bdd (ok j) b → Bdd (ok (i + (n + 1))) b :=
      fun le w => bdd_liftL mono le w
    rcases w₁.shape with rfl | rfl | ⟨k₁, x₁, y₁, rfl⟩ | ⟨hh, a₁, c₁, u₁, d₁, rfl⟩
    · exact (diff3C_plain resp w₁ w₂ ub₁ (litsLe_leaf k x y) (fun _ _ => d3_top_left _ _ _)).mono
        (fun _ h => lvl_le mono (by omega) h) (by simp only [climbT]; omega)
    · exact (diff3C_plain resp w₁ w₂ ub₁ (litsLe_leaf k x y) (fun _ _ => d3_bot_left _ _ _)).mono
        (fun _ h => lvl_le mono (by omega) h) (by simp only [climbT]; omega)
    · exact (diff3C_leaves resp mono spec (by omega) k₁ x₁ y₁ k x y (Bdd.leaf_iff.mp w₁) h₂ ub₁).mono
        (fun _ h => lvl_le mono (by omega) h) (by simp only [climbT]; omega)
    obtain ⟨isLeaf, oka, hc, hu, hd⟩ := Bdd.node_iff.mp w₁
    obtain ⟨-, uc, uu, ud⟩ := litsLe_node ub₁
    simp only [Nat.add_sub_cancel] at uc uu ud
    have wc : Bdd (ok i) c₁ := hc.mono fun t ht => ht.1
    have wu : Bdd (ok i) u₁ := hu.mono fun t ht => ht.1
    have wd : Bdd (ok i) d₁ := hd.mono fun t ht => ht.1
    obtain ⟨k₁, x₁, y₁, rfl⟩ := isLeaf
    classical
    let type : Term := .atom (if d₁ = .atom "bdd_bot" then "none" else "union")
    obtain ⟨res, run, cmpOk⟩ := spec i (by omega) _ _ type (by simp only [type]; split <;> simp [TypeOk]) oka h₂
    obtain ⟨ru, hru, okru, uru, semru⟩ := ih i (by omega) u₁ wu uu k x y h₂
    have okru' := lup (by omega) okru
    rcases cmpOk with ⟨rfl, -⟩ | ⟨rfl, sb⟩ | ⟨ad, au, rfl, had, -, hau', sad, -, sau, snone⟩ | rfl
    · obtain ⟨hn, runn⟩ := node_new (.tuple #[.integer k₁, x₁, y₁]) c₁ (.atom "bdd_bot") d₁ ⟨k₁, x₁, y₁, rfl⟩ hc
        (Bdd.bot (ok := ok i)) hd
      have wn : Bdd (ok i) (.tuple #[.integer hn, .tuple #[.integer k₁, x₁, y₁], c₁, .atom "bdd_bot", d₁]) :=
        Bdd.node_iff.mpr ⟨⟨k₁, x₁, y₁, rfl⟩, oka, hc, Bdd.bot, hd⟩
      have un := litsLe_node_bot (h' := hn) ub₁
      obtain ⟨r₂, hr₂, okr₂, semr₂⟩ := diff_ok wn w₂
      have ur₂ := litsLe_op (fun ok => okr₂ ok) un (litsLe_leaf k x y)
      obtain ⟨r, hr, okr, semr⟩ := union_ok okru (okr₂ _ wn w₂)
      refine ⟨r, fun ix hix => ?_, okr _ okru' (lup (by omega) (okr₂ _ wn w₂)),
        (litsLe_op (fun ok => okr ok) uru ur₂).mono (by simp only [climbT]; omega), fun ρ v => ?_⟩
      · have run := run ix hix
        have hru := hru ix hix
        rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
        simp only [eq_bot_atom]
        by_cases e : d₁ = .atom "bdd_bot"
        · simp only [ite_eq_left e, type] at run ⊢; simp [run, hru, runn, hr₂, hr]
        · simp only [ite_eq_right e, type] at run ⊢; simp [run, hru, runn, hr₂, hr]
      · rw [semr ρ (resp ρ v), semru ρ v, semr₂ ρ (resp ρ v)]
        simp only [eval]
        cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k, x, y]) <;> cases eval ρ c₁ <;>
          cases eval ρ u₁ <;> cases eval ρ d₁ <;> rfl
    · obtain ⟨rd, hrd, okrd, urd, semrd⟩ := ih i (by omega) d₁ wd ud k x y h₂
      obtain ⟨r, hr, okr, semr⟩ := union_ok okru okrd
      refine ⟨r, fun ix hix => ?_, okr _ okru' (lup (by omega) okrd),
        (litsLe_op (fun ok => okr ok) uru urd).mono (by simp only [climbT]; omega), fun ρ v => ?_⟩
      · have run := run ix hix
        have hru := hru ix hix
        have hrd := hrd ix hix
        rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
        simp only [eq_bot_atom]
        by_cases e : d₁ = .atom "bdd_bot"
        · simp only [ite_eq_left e, type] at run ⊢; simp [run, hru, hrd, hr]
        · simp only [ite_eq_right e, type] at run ⊢; simp [run, hru, hrd, hr]
      · rw [semr ρ (resp ρ v), semru ρ v, semrd ρ v]
        have := sb ρ v
        simp only [eval_node, eval_leaf]
        revert this
        cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k, x, y]) <;> cases eval ρ c₁ <;>
          cases eval ρ u₁ <;> cases eval ρ d₁ <;> simp
    · have wc' : Bdd (ok (i + 1)) c₁ := bdd_liftL mono (by omega) wc
      obtain ⟨ri, hri, okri, semri⟩ := inter_ok had.bdd wc'
      have uri := litsLe_op (fun ok => okri ok) (litsLe_leafOrBot had) (uc.mono (Nat.le_succ n))
      obtain ⟨r₁, hr₁, okr₁, semr₁⟩ := union_ok (okri _ had.bdd wc') okru
      have ur₁ := litsLe_op (fun ok => okr₁ ok) uri uru
      have ok₁ := okr₁ _ (lup (by omega) (okri _ had.bdd wc')) okru'
      obtain ⟨rd, hrd, okrd, urd, semrd⟩ : Diff3C Val (ok (i + (n + 1))) (climbT n) I ds cmp d₁ au := by
        by_cases e : d₁ = .atom "bdd_bot"
        · subst e
          have := snone (by simp [type])
          subst this
          exact (diff3C_plain resp Bdd.bot Bdd.bot litsLe_bot (litsLe_bot) (fun _ _ => d3_bot_left _ _ _)).mono
            (fun _ h => h) (Nat.zero_le _)
        · rcases hau' (by simp [type, e]) with rfl | ⟨k', x', y', rfl, okau⟩
          · exact (diff3C_plain resp (lup (by omega) wd) Bdd.bot ud litsLe_bot (fun _ _ => d3_atom_right _ wd _ _)).mono
              (fun _ h => h) (by omega)
          · exact (ih (i + 1) (by omega) d₁ (bdd_liftL mono (by omega) wd) ud k' x' y' okau).mono
              (fun _ h => lvl_le mono (by omega) h) (by omega)
      obtain ⟨r, hr, okr, semr⟩ := union_ok ok₁ okrd
      refine ⟨r, fun ix hix => ?_, okr _ ok₁ okrd, (litsLe_op (fun ok => okr ok) ur₁ urd).mono (by simp only [climbT]; omega),
        fun ρ v => ?_⟩
      · have run := run ix hix
        have hru := hru ix hix
        have hrd := hrd ix hix
        rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
        simp only [eq_bot_atom]
        by_cases e : d₁ = .atom "bdd_bot"
        · simp only [ite_eq_left e, type] at run ⊢; simp [run, hri, hru, hr₁, hrd, hr]
        · simp only [ite_eq_right e, type] at run ⊢; simp [run, hri, hru, hr₁, hrd, hr]
      · rw [semr ρ (resp ρ v), semr₁ ρ (resp ρ v), semri ρ (resp ρ v), semru ρ v, semrd ρ v, sad ρ v]
        simp only [eval_node, eval_leaf]
        by_cases e : d₁ = .atom "bdd_bot"
        · have := snone (by simp [type, e])
          subst this e
          try simp only [eval]
          cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k, x, y]) <;> cases eval ρ c₁ <;>
            cases eval ρ u₁ <;> rfl
        · rw [sau (by simp [type, e]) ρ v]
          cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k, x, y]) <;> cases eval ρ c₁ <;>
            cases eval ρ u₁ <;> cases eval ρ d₁ <;> rfl
    · refine (diff3C_plain resp w₁ w₂ ub₁ (litsLe_leaf k x y) fun ix hix => ?_).mono (fun _ h => lvl_le mono (by omega) h)
        (by simp only [climbT]; omega)
      have run := run ix hix
      rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
      simp only [eq_bot_atom]
      by_cases e : d₁ = .atom "bdd_bot"
      · simp only [ite_eq_left e, type] at run ⊢; simp [run]
      · simp only [ite_eq_right e, type] at run ⊢; simp [run]

end

/-- `bdd_difference/3` subtracts BDDs exactly, climbing at most a number of levels that only depends on how many
literals its BDDs have, into a BDD with at most a number of literals that only depends on them too, for the valuations
its leaf comparisons are right about. -/
theorem diff3C_ok : ∀ m n, ∃ c t, ∀ {Val : (Term → Bool) → Prop} {ok : Nat → Term → Prop},
    (∀ ρ, Val ρ → Resp ρ) → (∀ {i t}, ok i t → ok (i + 1) t) → ∀ {ι : Type} (I : ι → Prop) (ds : ι → Dispatcher)
    (cmp : Term) (M : Nat), CmpSpecC Val ok M I ds cmp →
    ∀ i, i + c ≤ M → ∀ b₂, Bdd (ok i) b₂ → LitsLe m b₂ → ∀ b₁, Bdd (ok i) b₁ → LitsLe n b₁ →
      Diff3C Val (ok (i + c)) t I ds cmp b₁ b₂ := by
  intro m
  induction m with
  | zero =>
    intro n
    refine ⟨0, n, fun {Val ok} resp mono {ι} I ds cmp M _ i _ b₂ w₂ u₂ b₁ w₁ u₁ => ?_⟩
    rcases w₂.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h, l, c, u, d', rfl⟩
    · exact (diff3C_plain resp w₁ w₂ u₁ u₂ (fun _ _ => d3_atom_right _ w₁ _ _)).mono (fun _ h => h) (by omega)
    · exact (diff3C_plain resp w₁ w₂ u₁ u₂ (fun _ _ => d3_atom_right _ w₁ _ _)).mono (fun _ h => h) (by omega)
    · exact absurd (litsLe_leaf_pos u₂) (by omega)
    · exact absurd (litsLe_node u₂).1 (by omega)
  | succ m ih =>
    intro n
    obtain ⟨c₁, t₁, h₁⟩ := ih 1
    obtain ⟨c₂, t₂, h₂⟩ := ih t₁
    refine ⟨n + 1 + c₁ + c₂, climbT n + (n + (m + 1)) + 2 * t₂,
      fun {Val ok} resp mono {ι} I ds cmp M spec i hi b₂ w₂ u₂ b₁ w₁ u₁ => ?_⟩
    have lup : ∀ {j : Nat} {b : Term}, j ≤ i + (n + 1 + c₁ + c₂) → Bdd (ok j) b →
        Bdd (ok (i + (n + 1 + c₁ + c₂))) b := fun le w => bdd_liftL mono le w
    have plain : (∀ ix, I ix → Elixir.Module.Types.Descr.«bdd_difference/3» (ds ix) b₁ b₂ cmp =
        Elixir.Module.Types.Descr.«bdd_difference/2» b₁ b₂) →
        Diff3C Val (ok (i + (n + 1 + c₁ + c₂))) (climbT n + (n + (m + 1)) + 2 * t₂) I ds cmp b₁ b₂ :=
      fun run => (diff3C_plain resp w₁ w₂ u₁ u₂ run).mono (fun _ h => lvl_le mono (by omega) h) (by omega)
    rcases w₂.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨hh, a₂, c₂', u₂', d₂, rfl⟩
    · exact plain (fun _ _ => d3_atom_right _ w₁ _ _)
    · exact plain (fun _ _ => d3_atom_right _ w₁ _ _)
    · exact (diff3C_left resp mono spec n i (by omega) b₁ w₁ u₁ k x y (Bdd.leaf_iff.mp w₂)).mono
        (fun _ h => lvl_le mono (by omega) h) (by omega)
    obtain ⟨isLeaf, oka, hc, hu, hd⟩ := Bdd.node_iff.mp w₂
    obtain ⟨-, uc, uu, ud⟩ := litsLe_node u₂
    simp only [Nat.add_sub_cancel] at uc uu ud
    have wc : ∀ {j}, i ≤ j → Bdd (ok j) c₂' := fun le => bdd_liftL mono le (hc.mono fun t ht => ht.1)
    have wu : ∀ {j}, i ≤ j → Bdd (ok j) u₂' := fun le => bdd_liftL mono le (hu.mono fun t ht => ht.1)
    have wd : ∀ {j}, i ≤ j → Bdd (ok j) d₂ := fun le => bdd_liftL mono le (hd.mono fun t ht => ht.1)
    obtain ⟨k₂, x₂, y₂, rfl⟩ := isLeaf
    rcases w₁.shape with rfl | rfl | ⟨k₁, x₁, y₁, rfl⟩ | ⟨h₁, l₁, c₁', u₁', d₁', rfl⟩
    · exact plain (fun _ _ => d3_top_left _ _ _)
    · exact plain (fun _ _ => d3_bot_left _ _ _)
    rotate_left
    · exact plain (fun _ _ => by rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def])
    have ha₁ : ok i (.tuple #[.integer k₁, x₁, y₁]) := Bdd.leaf_iff.mp w₁
    classical
    let type : Term := .atom (if c₂' = .atom "bdd_top" then "none" else "intersection")
    obtain ⟨res, run, cmpOk⟩ := spec i (by omega) _ _ type (by simp only [type]; split <;> simp [TypeOk]) ha₁ oka
    rcases cmpOk with ⟨rfl, dj⟩ | ⟨rfl, sb⟩ | ⟨ad, ai, rfl, had, hai, -, sad, sai, -, snone⟩ | rfl
    · obtain ⟨r₁, hr₁, okr₁, ur₁, semr₁⟩ := h₁ resp mono I ds cmp M spec i (by omega) d₂ (wd (Nat.le_refl _)) ud _ w₁
        (litsLe_leaf k₁ x₁ y₁)
      obtain ⟨r, hr, okr, ur, semr⟩ := h₂ resp mono I ds cmp M spec (i + c₁) (by omega) u₂' (wu (by omega)) uu _ okr₁ ur₁
      refine ⟨r, fun ix hix => ?_, lup (by omega) okr, ur.mono (by omega), fun ρ v => ?_⟩
      · have run := run ix hix
        have hr₁ := hr₁ ix hix
        have hr := hr ix hix
        rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
        simp only [eq_top_atom]
        by_cases e : c₂' = .atom "bdd_top"
        · simp only [ite_eq_left e, type] at run ⊢; simp [run, hr₁, hr]
        · simp only [ite_eq_right e, type] at run ⊢; simp [run, hr₁, hr]
      · rw [semr ρ v, semr₁ ρ v]
        have := dj ρ v
        simp only [eval_node, eval_leaf] at this ⊢
        revert this
        cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k₂, x₂, y₂]) <;> cases eval ρ c₂' <;>
          cases eval ρ u₂' <;> cases eval ρ d₂ <;> simp
    · obtain ⟨r₁, hr₁, okr₁, ur₁, semr₁⟩ := h₁ resp mono I ds cmp M spec i (by omega) c₂' (wc (Nat.le_refl _)) uc _ w₁
        (litsLe_leaf k₁ x₁ y₁)
      obtain ⟨r, hr, okr, ur, semr⟩ := h₂ resp mono I ds cmp M spec (i + c₁) (by omega) u₂' (wu (by omega)) uu _ okr₁ ur₁
      refine ⟨r, fun ix hix => ?_, lup (by omega) okr, ur.mono (by omega), fun ρ v => ?_⟩
      · have run := run ix hix
        have hr₁ := hr₁ ix hix
        have hr := hr ix hix
        rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
        simp only [eq_top_atom]
        by_cases e : c₂' = .atom "bdd_top"
        · simp only [ite_eq_left e, type] at run ⊢; simp [run, hr₁, hr]
        · simp only [ite_eq_right e, type] at run ⊢; simp [run, hr₁, hr]
      · rw [semr ρ v, semr₁ ρ v]
        have := sb ρ v
        simp only [eval_node, eval_leaf] at this ⊢
        revert this
        cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k₂, x₂, y₂]) <;> cases eval ρ c₂' <;>
          cases eval ρ u₂' <;> cases eval ρ d₂ <;> simp
    · have hai' := hai (by simp only [type]; split <;> simp)
      obtain ⟨r₁, hr₁, okr₁, ur₁, semr₁⟩ := h₁ resp mono I ds cmp M spec (i + 1) (by omega) d₂ (wd (by omega)) ud _ had.bdd
        (litsLe_leafOrBot had)
      obtain ⟨r₂, hr₂, okr₂, ur₂, semr₂⟩ := h₂ resp mono I ds cmp M spec (i + 1 + c₁) (by omega) u₂' (wu (by omega)) uu _ okr₁ ur₁
      obtain ⟨r₃, hr₃, okr₃, ur₃, semr₃⟩ := h₁ resp mono I ds cmp M spec (i + 1) (by omega) c₂' (wc (by omega)) uc _ hai'.bdd
        (litsLe_leafOrBot hai')
      obtain ⟨r₄, hr₄, okr₄, ur₄, semr₄⟩ := h₂ resp mono I ds cmp M spec (i + 1 + c₁) (by omega) u₂' (wu (by omega)) uu _ okr₃ ur₃
      have o₂ := lup (by omega) okr₂
      have o₄ := lup (by omega) okr₄
      obtain ⟨r, hr, okr, semr⟩ := union_ok o₂ o₄
      refine ⟨r, fun ix hix => ?_, okr _ o₂ o₄, (litsLe_op (fun ok => okr ok) ur₂ ur₄).mono (by omega), fun ρ v => ?_⟩
      · have run := run ix hix
        have hr₁ := hr₁ ix hix
        have hr₂ := hr₂ ix hix
        have hr₃ := hr₃ ix hix
        have hr₄ := hr₄ ix hix
        rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
        simp only [eq_top_atom]
        by_cases e : c₂' = .atom "bdd_top"
        · simp only [ite_eq_left e, type] at run ⊢; simp [run, hr₁, hr₂, hr₃, hr₄, hr]
        · simp only [ite_eq_right e, type] at run ⊢; simp [run, hr₁, hr₂, hr₃, hr₄, hr]
      · rw [semr ρ (resp ρ v), semr₂ ρ v, semr₁ ρ v, semr₄ ρ v, semr₃ ρ v, sad ρ v]
        simp only [eval_node, eval_leaf]
        by_cases e : c₂' = .atom "bdd_top"
        · have := snone (by simp [type, e])
          subst this e
          simp only [eval]
          cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k₂, x₂, y₂]) <;>
            cases eval ρ u₂' <;> cases eval ρ d₂ <;> rfl
        · rw [sai (by simp [type, e]) ρ v]
          cases ρ (.tuple #[.integer k₁, x₁, y₁]) <;> cases ρ (.tuple #[.integer k₂, x₂, y₂]) <;> cases eval ρ c₂' <;>
            cases eval ρ u₂' <;> cases eval ρ d₂ <;> rfl
    · refine plain fun ix hix => ?_
      have run := run ix hix
      rw [Elixir.Module.Types.Descr.«bdd_difference/3».eq_def]
      simp only [eq_top_atom]
      by_cases e : c₂' = .atom "bdd_top"
      · simp only [ite_eq_left e, type] at run ⊢; simp [run]
      · simp only [ite_eq_right e, type] at run ⊢; simp [run]

/-- The leaf comparisons of the optimized differences of map types whose literals hold elements of the levels of a
family of classes, whose optimized differences, intersections and unions all climb one level, at the seen sets of the
walks. -/
def LevelOpsC (F : Nat → Term → Prop) (V : Type) (den : Term → V → Prop) (K M : Nat) (S : List (Term × Term)) : Prop :=
  ∀ i, i < M → OptDAt (F i) (F i) (F (i + 1)) V den K S ∧ OptIAt (F i) (F i) (F (i + 1)) V den K S ∧
    OptUAt (F i) (F i) (F (i + 1)) V den K S

theorem LevelOpsC.mono {F : Nat → Term → Prop} {V : Type} {den : Term → V → Prop} {K M M' : Nat}
    {S : List (Term × Term)} (h : LevelOpsC F V den K M S) (le : M' ≤ M) : LevelOpsC F V den K M' S :=
  fun i hi => h i (by omega)

/-- Optimized differences of map types whose literals hold elements of the bottom level of a family of classes, whose
optimized differences, intersections and unions all climb one level: for map types with at most `mx` and `my`
literals, the literals of the difference hold elements of a level `c` and the difference has at most `t` literals, with
`c` and `t` only depending on `mx` and `my`, given the operations of the elements of the levels below `c` at the seen
sets of the walk. -/
theorem opt_map_diff_valC : ∀ mx my : Nat, ∃ c t, ∀ {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}
    (_ef : OptBase E V den K) {F : Nat → Term → Prop} (_inc : ∀ {i a}, F i a → E a)
    (_mono : ∀ {i a}, F i a → F (i + 1) a) (_fT : ∀ i, F i (.atom "term")) (_fN : ∀ i, F i (.map []))
    {x y : Term} (_fx : MField (F 0) x) (_fy : MField (F 0) y)
    (_lx : LitsLe mx x) (_ly : LitsLe my y) (S : List (Term × Term))
    (_oe : OptSeen (LevelOpsC F V den K c) S "map_difference" (MField (F 0)) (MField (F 0))),
    ∃ w, (∀ n, K ≤ n → Elixir.Module.Types.Descr.«opt_map_difference/3» (D (n + 1)) x y (.map S) = .ok w) ∧
      LitsLe t w ∧
      (kept (.atom "map", w) = Bool.true →
        MField (F c) w ∧ ∀ v, denMF E den w v = (denMF E den x v && !denMF E den y v)) ∧
      (kept (.atom "map", w) = Bool.false → ∀ v, (denMF E den x v && !denMF E den y v) = Bool.false) := by
  intro mx my
  obtain ⟨c₀, t₀, climb⟩ := diff3C_ok my mx
  refine ⟨c₀ + 1, t₀ + (mx + my + 1), fun {E V den K} ef {F} inc mono fT fN {x y} fx fy lx ly S oe => ?_⟩
  have lift : ∀ {i j a}, i ≤ j → F i a → F j a := fun le h => lvl_le (F := F) mono le h
  rcases fy with ⟨k, rfl⟩ | wy
  · exact ⟨.atom "bdd_bot", fun n _ => by unfold Elixir.Module.Types.Descr.«opt_map_difference/3»; rfl,
      litsLe_bot.mono (Nat.zero_le _), fun kw => by simp [kept] at kw, fun _ v => by rw [denMF_top]; simp⟩
  rcases fx with ⟨k₀, rfl⟩ | wx
  · obtain ⟨w, run, k, d, lw⟩ := map_neg_valKU ef (Ein := F 0) (Fr := F (c₀ + 1)) (fun h => lift (Nat.zero_le _) h) inc
      k₀ (Or.inr wy) S
      (fun a b S' pa pb run => ((oe a b S' pa pb run) 0 (by omega)).1.restrict (fun h => h ▸ fT 0) id
        (fun h => lift (by omega) h) (Nat.le_refl _))
    exact ⟨w, fun n hn => run (n + 1) (by omega), (lw my ly).mono (by omega), fun kw => ⟨(k kw).1, fun v => by rw [(k kw).2 v, denMF_top]; simp⟩,
      fun kw v => by rw [d kw v]; simp⟩
  have wxV : Bdd (MLit E) x := wx.mono fun _ => MLit.mono fun _ => inc
  have wyV : Bdd (MLit E) y := wy.mono fun _ => MLit.mono fun _ => inc
  have wxM : Bdd (MLit (F (c₀ + 1))) x := wx.mono fun _ => MLit.mono fun _ h => lift (Nat.zero_le _) h
  have wyM : Bdd (MLit (F (c₀ + 1))) y := wy.mono fun _ => MLit.mono fun _ h => lift (Nat.zero_le _) h
  have nx := not_top_of_ok wxV mlit_not
  have ny := not_top_of_ok wyV mlit_not
  by_cases same : ∃ a b c, x = .tuple #[a, b, c] ∧ compareExact (fuel y x) y x = .eq
  · obtain ⟨a, b, c, rfl, e⟩ := same
    exact ⟨.atom "bdd_bot", fun n _ => opt_map_diff_same ny e, litsLe_bot.mono (Nat.zero_le _), fun kw => by simp [kept] at kw, fun _ v => by
      rw [denMF_exact (Or.inr wxV) (Or.inr wyV) e, Bool.and_not_self]⟩
  have ne : ∀ a b c, x = .tuple #[a, b, c] → compareExact (fuel y x) y x ≠ .eq := fun a b c ex e => same ⟨a, b, c, ex, e⟩
  rcases opt_bdd_seen_map S (.atom "map_difference") x y with seen | ⟨S', ok⟩
  · obtain ⟨w, run, fw, sem⟩ := map_diff_val (den := den) (Or.inr wxV) (Or.inr wyV)
    obtain ⟨w', run', fw', -⟩ := map_diff_val (den := den) (Or.inr wxM) (Or.inr wyM)
    have ew : w' = w := by rw [run] at run'; cases run'; rfl
    rw [ew] at fw'
    obtain ⟨w₂, run₂, keep₂, -⟩ := diff_ok wxV wyV
    have ew₂ : w₂ = w := by rw [map_difference_bdd nx ny, run₂] at run; cases run; rfl
    rw [ew₂] at keep₂
    refine ⟨w, fun n _ => by rw [opt_map_seen nx ny ne seen, run], (litsLe_op (fun ok => keep₂ ok) lx ly).mono (by omega),
      fun _ => ⟨fw', sem⟩, fun kw v => ?_⟩
    rw [← sem v]
    rcases fw with ⟨k', rfl⟩ | ww
    · simp [kept] at kw
    · rw [denMF_bdd ww]; exact drop_bdd ww kw _
  · have ops := oe _ _ S' (Or.inr wx) (Or.inr wy) ok
    obtain ⟨r, hr, okr, ur, semr⟩ := climb (Val := ValM E den) (ok := fun i t => MLit (F i) t) valM_respM
      (fun h => MLit.mono (fun _ h => mono h) h) (fun n => K ≤ n) (fun n => D (n + 1))
      (.function false "Elixir.Module.Types.Descr" "-opt_map_difference/3-fun-0-" 3 #[.map S']) c₀
      (fun i hi a₁ a₂ type ht h₁ h₂ => by
        obtain ⟨od, oi, ou⟩ := ops i (by omega)
        obtain ⟨res, run, cmp⟩ := map_leaf_cmpU ef (Fin := F i) (Fd := F (i + 1)) (Fu := F (i + 1)) (fun h => mono h)
          (fun h => mono h) (fun h => inc h) (fun h => inc h) (fT i) (fN i) a₁ a₂ type S' od oi ou ht h₁ h₂
        refine ⟨res, fun n hn => ?_, cmp⟩
        rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_map_difference/3-fun-0-/3».pure]
        simpa [Elixir.Module.Types.Descr.«-opt_map_difference/3-fun-0-/4»] using run n hn)
      0 (by omega) y wy ly x wx lx
    have okrE : Bdd (MLit E) r := okr.mono fun _ => MLit.mono fun _ => inc
    have okrM : Bdd (MLit (F (c₀ + 1))) r := okr.mono fun _ => MLit.mono fun _ h => lift (by omega) h
    have sem : ∀ v, denMF E den r v = (denMF E den x v && !denMF E den y v) := fun v => by
      rw [denMF_bdd okrE, denMF_bdd wxV, denMF_bdd wyV, semr _ ⟨v, rfl⟩]
    refine ⟨r, fun n hn => by rw [opt_map_ok nx ny ne ok, hr n hn], ur.mono (by omega), fun _ => ⟨Or.inr okrM, sem⟩, fun kw v => ?_⟩
    rw [← sem v, denMF_bdd okrE]; exact drop_bdd okrE kw _


/-! Optimized differences of nested types whose map fields have literals, one depth more, given leveled operations of
their literal elements: the map fields subtract by `opt_map_diff_valC`, the other fields as without map literals. -/

/-- How many levels the optimized difference of map types with at most `mx` and `my` literals climbs. -/
noncomputable def mapClimb (mx my : Nat) : Nat := (opt_map_diff_valC mx my).choose

/-- How many literals the optimized difference of map types with at most `mx` and `my` literals has at most. -/
noncomputable def mapLitsB (mx my : Nat) : Nat := (opt_map_diff_valC mx my).choose_spec.choose

theorem opt_map_diff_climbU (mx my : Nat) {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}
    (ef : OptBase E V den K) {F : Nat → Term → Prop} (inc : ∀ {i a}, F i a → E a)
    (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
    {x y : Term} (fx : MField (F 0) x) (fy : MField (F 0) y)
    (lx : LitsLe mx x) (ly : LitsLe my y) (S : List (Term × Term))
    (oe : OptSeen (LevelOpsC F V den K (mapClimb mx my)) S "map_difference" (MField (F 0)) (MField (F 0))) :
    ∃ w, (∀ n, K ≤ n → Elixir.Module.Types.Descr.«opt_map_difference/3» (D (n + 1)) x y (.map S) = .ok w) ∧
      LitsLe (mapLitsB mx my) w ∧
      (kept (.atom "map", w) = Bool.true →
        MField (F (mapClimb mx my)) w ∧ ∀ v, denMF E den w v = (denMF E den x v && !denMF E den y v)) ∧
      (kept (.atom "map", w) = Bool.false → ∀ v, (denMF E den x v && !denMF E den y v) = Bool.false) :=
  (opt_map_diff_valC mx my).choose_spec.choose_spec ef inc mono fT fN fx fy lx ly S oe

theorem opt_map_diff_climb (mx my : Nat) {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}
    (ef : OptBase E V den K) {F : Nat → Term → Prop} (inc : ∀ {i a}, F i a → E a)
    (mono : ∀ {i a}, F i a → F (i + 1) a) (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
    {n : Nat} (hn : K ≤ n) {x y : Term} (fx : MField (F 0) x) (fy : MField (F 0) y)
    (lx : LitsLe mx x) (ly : LitsLe my y) (S : List (Term × Term))
    (oe : OptSeen (LevelOpsC F V den K (mapClimb mx my)) S "map_difference" (MField (F 0)) (MField (F 0))) :
    ∃ w, Elixir.Module.Types.Descr.«opt_map_difference/3» (D (n + 1)) x y (.map S) = .ok w ∧
      LitsLe (mapLitsB mx my) w ∧
      (kept (.atom "map", w) = Bool.true →
        MField (F (mapClimb mx my)) w ∧ ∀ v, denMF E den w v = (denMF E den x v && !denMF E den y v)) ∧
      (kept (.atom "map", w) = Bool.false → ∀ v, (denMF E den x v && !denMF E den y v) = Bool.false) :=
  let ⟨w, run, rest⟩ := opt_map_diff_climbU mx my ef inc mono fT fN fx fy lx ly S oe; ⟨w, run n hn, rest⟩


/-! Bounds on the literals of the results of the optimized unions and intersections of map fields: they keep the
literals of their operands, but for literals they build from a pair of leaves, one per pair. -/

/-- The literals of `r` are among those of `x` and `y`, or `r` is a single leaf. -/
def KeepL (x y r : Term) : Prop :=
  (∀ ok : Term → Prop, OField ok x → OField ok y → OField ok r) ∨ ∃ (k : Int) (tg f : Term), r = .tuple #[.integer k, tg, f]

theorem litsLe_ofield {n : Nat} {x : Term} (h : LitsLe n x) : ∃ U : List Term, U.length ≤ n ∧ OField (· ∈ U) x :=
  let ⟨U, l, w⟩ := h; ⟨U, l, Or.inr w⟩

theorem ofield_litsLe {U : List Term} {x : Term} (h : OField (· ∈ U) x) : LitsLe (U.length + 1) x := by
  rcases h with ⟨k, rfl⟩ | w
  · exact (litsLe_leaf _ _ _).mono (by omega)
  · exact ⟨U, by omega, w⟩

theorem KeepL.lits {x y r : Term} (h : KeepL x y r) {nx ny : Nat} (lx : LitsLe nx x) (ly : LitsLe ny y) :
    LitsLe (nx + ny + 1) r := by
  rcases h with k | ⟨k, tg, f, rfl⟩
  · obtain ⟨U, lU, oU⟩ := litsLe_ofield lx
    obtain ⟨V, lV, oV⟩ := litsLe_ofield ly
    have := ofield_litsLe (k (· ∈ U ++ V) (OField.mono (fun _ h => List.mem_append_left _ h) oU)
      (OField.mono (fun _ h => List.mem_append_right _ h) oV))
    exact this.mono (by simp; omega)
  · exact (litsLe_leaf _ _ _).mono (by omega)

variable {E Ein : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

theorem opt_map_union_lits (ef : OptBase E V den K) (inc : ∀ {a}, Ein a → E a) {m : Nat} (hm : K + 2 ≤ m)
    {x y : Term} (hx₀ : MField Ein x) (hy₀ : MField Ein y) (S : List (Term × Term))
    (oe : OptSeen (OptUAt Ein Ein E V den K) S "map_union" (MLit Ein) (MLit Ein)) :
    ∃ r, Elixir.Module.Types.Descr.«opt_map_union/3» (D m) x y (.map S) = .ok r ∧ MField E r ∧
      KeepL x y r ∧
      ∀ w, denMF E den r w = (denMF E den x w || denMF E den y w) := by
  have up : ∀ t, MLit Ein t → MLit E t := fun _ => MLit.mono fun _ => inc
  have hx : MField E x := OField.mono up hx₀
  have hy : MField E y := OField.mono up hy₀
  obtain ⟨r₀, run₀, f₀, k₀, sem₀⟩ := map_union_field hx hy
  by_cases leaves : (∃ a b c, x = .tuple #[a, b, c]) ∧ (∃ a b c, y = .tuple #[a, b, c])
  · obtain ⟨⟨a₁, b₁, c₁, rfl⟩, ⟨a₂, b₂, c₂, rfl⟩⟩ := leaves
    obtain ⟨k₁, l₁, rfl, rfl, g₁₀, s₁₀, el₁⟩ := leafE hx₀
    obtain ⟨k₂, l₂, rfl, rfl, g₂₀, s₂₀, el₂⟩ := leafE hy₀
    have g₁ := TagV.mono (fun _ => inc) g₁₀
    have g₂ := TagV.mono (fun _ => inc) g₂₀
    have s₁ := FieldsV.mono (fun _ => inc) s₁₀
    have s₂ := FieldsV.mono (fun _ => inc) s₂₀
    by_cases n₁ : b₁ = .atom "open" ∧ l₁ = []
    · obtain ⟨rfl, rfl⟩ := n₁
      refine ⟨_, by unfold Elixir.Module.Types.Descr.«opt_map_union/3»; rfl, hx, Or.inl fun _ ox _ => ox, fun w => ?_⟩
      have top := denMF_top (E := E) (den := den) (.integer k₁) w
      simp only [fieldsTerm, Term.list, List.map] at top ⊢
      rw [top]; rfl
    by_cases n₂ : b₂ = .atom "open" ∧ l₂ = []
    · obtain ⟨rfl, rfl⟩ := n₂
      refine ⟨_, ?_, hy, Or.inl fun _ _ oy => oy, fun w => ?_⟩
      · unfold Elixir.Module.Types.Descr.«opt_map_union/3»
        split
        · rename_i heq; exact (leaf_not_top n₁ heq).elim
        · simp_all
        · rename_i h; exact (h (.integer k₂) (by simp [fieldsTerm, Term.list])).elim
      · have top := denMF_top (E := E) (den := den) (.integer k₂) w
        simp only [fieldsTerm, Term.list, List.map] at top ⊢
        rw [top]; simp
    have w₁ : Bdd (MLit E) (.tuple #[.integer k₁, b₁, fieldsTerm l₁]) :=
      hx.resolve_left fun ⟨k, e⟩ => leaf_not_top n₁ e
    have w₂ : Bdd (MLit E) (.tuple #[.integer k₂, b₂, fieldsTerm l₂]) :=
      hy.resolve_left fun ⟨k, e⟩ => leaf_not_top n₂ e
    by_cases same : compareExact (fuel (.tuple #[.integer k₂, b₂, fieldsTerm l₂]) (.tuple #[.integer k₁, b₁, fieldsTerm l₁])) (.tuple #[.integer k₂, b₂, fieldsTerm l₂]) (.tuple #[.integer k₁, b₁, fieldsTerm l₁]) = .eq
    · refine ⟨_, ?_, hx, Or.inl fun _ ox _ => ox, fun w => by rw [denMF_exact hx hy same, Bool.or_self]⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_left (by simpa using same)]
      rfl
    rcases opt_bdd_seen_map S (.atom "map_union") (.tuple #[.integer k₁, b₁, fieldsTerm l₁])
      (.tuple #[.integer k₂, b₂, fieldsTerm l₂]) with seen | ⟨S', ok⟩
    · refine ⟨r₀, ?_, f₀, Or.inl fun ok => k₀ ok, sem₀⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_right (by simpa using same)]
      simp [seen, run₀]
    have d₁ := fun w => denMF_leaf ef (k := k₁) s₁ g₁ w
    have d₂ := fun w => denMF_leaf ef (k := k₂) s₂ g₂ w
    -- leaves with domains are unioned as BDDs
    by_cases atoms : ¬∃ t₁ t₂ : String, b₁ = .atom t₁ ∧ b₂ = .atom t₂
    · refine ⟨r₀, ?_, f₀, Or.inl fun ok => k₀ ok, sem₀⟩
      rw [← run₀, map_union_bdd (not_top_of_ok w₁ mlit_not) (not_top_of_ok w₂ mlit_not)]
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_right (by simpa using same)]
      simp [ok, atoms_guard g₁ g₂ atoms]
    obtain ⟨t₁, t₂, rfl, rfl⟩ := Classical.not_not.mp atoms
    replace g₁ := g₁.of_atom
    replace g₂ := g₂.of_atom
    obtain ⟨st, run, strat⟩ := strat_val ef inc id (m := m) (by omega) (field_sub_ok ef (m := m) (by omega)) g₁ g₂ s₁₀ s₂₀
      (fieldsV_elem s₁₀) (fieldsV_elem s₂₀) S'
      (oe _ _ S' (Bdd.leaf_iff.mp (hx₀.resolve_left fun ⟨k, e⟩ => leaf_not_top n₁ e))
        (Bdd.leaf_iff.mp (hy₀.resolve_left fun ⟨k, e⟩ => leaf_not_top n₂ e)) ok)
    rcases strat with ⟨key, v₁, v₂, f, l, rfl, rf, rs, sl, el, sem⟩ | ⟨rfl, sub⟩ | ⟨rfl, sub⟩ | rfl
    · obtain ⟨len, ⟨s, rfl, ls, look⟩, sem⟩ := sem
      obtain ⟨k, hk, key⟩ := leaf_new_key t₁ g₁ (l.map fun e => .tuple #[e.1, e.2])
      have nt : ¬(Term.atom t₁ = .atom "open" ∧ l = []) := by
        rintro ⟨-, rfl⟩
        cases l₁ with
        | nil => simp [mapLookup] at ls
        | cons _ _ => simp at len
      refine ⟨.tuple #[.integer k, .atom t₁, fieldsTerm l], ?_, leaf_field (TagV.atom g₁) sl key,
        Or.inr ⟨k, _, _, rfl⟩, fun w => ?_⟩
      · unfold Elixir.Module.Types.Descr.«opt_map_union/3»
        split
        · rename_i heq; exact (leaf_not_top n₁ heq).elim
        · rename_i heq _; exact (leaf_not_top n₂ heq).elim
        simp only [leaf_guard]
        rw [ite_eq_right (by simpa using same)]
        have hk' : Elixir.Module.Types.Descr.«bdd_leaf_new/2» (.atom t₁) (fieldsTerm l) =
            .ok (.tuple #[.integer k, .atom t₁, fieldsTerm l]) := hk
        simp [ok, run, Erlang.erlang.«is_atom/1», Lynx.Except.andAlso, rf, rs, hk']
      · apply Bool.eq_iff_iff.mpr
        rw [Bool.or_eq_true, denMF_leaf ef sl (TagV.atom g₁) w, d₁, d₂]
        exact sem w
    · refine ⟨_, ?_, hy, Or.inl fun _ _ oy => oy, fun w => ?_⟩
      · unfold Elixir.Module.Types.Descr.«opt_map_union/3»
        split
        · rename_i heq; exact (leaf_not_top n₁ heq).elim
        · rename_i heq _; exact (leaf_not_top n₂ heq).elim
        simp only [leaf_guard]
        rw [ite_eq_right (by simpa using same)]
        simp [ok, run, Erlang.erlang.«is_atom/1», Lynx.Except.andAlso]
      · apply Bool.eq_iff_iff.mpr
        rw [Bool.or_eq_true, d₁, d₂]
        exact ⟨Or.inr, fun h => h.elim (sub w) id⟩
    · refine ⟨_, ?_, hx, Or.inl fun _ ox _ => ox, fun w => ?_⟩
      · unfold Elixir.Module.Types.Descr.«opt_map_union/3»
        split
        · rename_i heq; exact (leaf_not_top n₁ heq).elim
        · rename_i heq _; exact (leaf_not_top n₂ heq).elim
        simp only [leaf_guard]
        rw [ite_eq_right (by simpa using same)]
        simp [ok, run, Erlang.erlang.«is_atom/1», Lynx.Except.andAlso]
      · apply Bool.eq_iff_iff.mpr
        rw [Bool.or_eq_true, d₁, d₂]
        exact ⟨Or.inl, fun h => h.elim id (sub w)⟩
    · obtain ⟨r, hr, okr, semr⟩ := union_ok w₁ w₂
      refine ⟨r, ?_, Or.inr (okr _ w₁ w₂), Or.inl fun ok ox oy => ?_, fun w => ?_⟩
      · unfold Elixir.Module.Types.Descr.«opt_map_union/3»
        split
        · rename_i heq; exact (leaf_not_top n₁ heq).elim
        · rename_i heq _; exact (leaf_not_top n₂ heq).elim
        simp only [leaf_guard]
        rw [ite_eq_right (by simpa using same)]
        simp [ok, run, Erlang.erlang.«is_atom/1», Lynx.Except.andAlso, hr]
      · rcases ox with ⟨k', e⟩ | ox
        · exact absurd e (leaf_not_top n₁)
        rcases oy with ⟨k', e⟩ | oy
        · exact absurd e (leaf_not_top n₂)
        exact Or.inr (okr _ ox oy)
      · rw [denMF_bdd (okr _ w₁ w₂), denMF_bdd w₁, denMF_bdd w₂, semr _ (valM_resp w)]
  -- A leaf and a node: the node is walked to unite the leaf into it.
  have walk : ∀ {a b : Term}, MField E a → Bdd (MLit E) b → (∃ (k : Int) (tg f : Term), a = .tuple #[.integer k, tg, f]) →
      (∃ h lit c u e, b = .tuple #[h, lit, c, u, e]) →
      (∃ r, Elixir.Module.Types.Descr.«opt_map_union/3» (D m) a b (.map S) = .ok r ∧ MField E r ∧
        KeepL a b r ∧
        ∀ w, denMF E den r w = (denMF E den a w || denMF E den b w)) ∧
      (∃ r, Elixir.Module.Types.Descr.«opt_map_union/3» (D m) b a (.map S) = .ok r ∧ MField E r ∧
        KeepL b a r ∧
        ∀ w, denMF E den r w = (denMF E den b w || denMF E den a w)) := by
    rintro a b ha wb ⟨k, tag, f, rfl⟩ ⟨h, lit, c, u, e, rfl⟩
    obtain ⟨k, l₁, ek, rfl, g₁, s₁, el₁⟩ := leafE ha
    cases ek
    by_cases n₁ : tag = .atom "open" ∧ l₁ = []
    · obtain ⟨rfl, rfl⟩ := n₁
      have top := fun w => denMF_top (E := E) (den := den) (.integer k) w
      simp only [fieldsTerm, Term.list, List.map] at top ha ⊢
      refine ⟨⟨_, by unfold Elixir.Module.Types.Descr.«opt_map_union/3»; rfl, ha, Or.inl fun _ oa _ => oa,
        fun w => by rw [top]; rfl⟩, ⟨_, ?_, ha, Or.inl fun _ _ oa => oa, fun w => by rw [top]; simp⟩⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · exfalso; simp_all
      · simp_all [pure, Except.pure]
      · rename_i h₂; exact (h₂ _ rfl).elim
    have wa : Bdd (MLit E) (.tuple #[.integer k, tag, fieldsTerm l₁]) :=
      ha.resolve_left fun ⟨k, e⟩ => leaf_not_top n₁ e
    have ma := Bdd.leaf_iff.mp wa
    obtain ⟨r, run, keep, sem⟩ := union_leaf_spec (d := D m)
      (fn := .function false "Elixir.Module.Types.Descr" "opt_map_union_leaf" 2 #[]) (Q := MLit E)
      (R := fun ρ => ∃ w, ρ = valM E den w) (fun ρ ⟨w, e⟩ => e ▸ valM_resp w) ⟨k, _, _, rfl⟩
      (fun a' ma' la' => map_union_leaf_spec ef (by omega) ma a' ma' la') _ _ wb (fun _ h => h)
    have wr := keep _ wb ma
    have ok_r : ∀ ok : Term → Prop, OField ok (.tuple #[.integer k, tag, fieldsTerm l₁]) →
        OField ok (.tuple #[h, lit, c, u, e]) → OField ok r := by
      intro ok oa ob
      rcases oa with ⟨k', e'⟩ | oa
      · exact absurd e' (leaf_not_top n₁)
      rcases ob with ⟨k', e'⟩ | ob
      · simp at e'
      exact Or.inr (keep ok ob (Bdd.leaf_iff.mp oa))
    have sem_r : ∀ w, denMF E den r w = (denMF E den (.tuple #[h, lit, c, u, e]) w ||
        denMF E den (.tuple #[.integer k, tag, fieldsTerm l₁]) w) := fun w => by
      rw [denMF_bdd wr, sem _ ⟨w, rfl⟩, denMF_bdd wb, denMF_bdd wa, eval_leaf]
    exact ⟨⟨r, by rw [opt_map_union_leaf_node _ (fun _ => leaf_not_top n₁)]; exact run, Or.inr wr,
        Or.inl fun ok oa ob => ok_r ok oa ob, fun w => by rw [sem_r, Bool.or_comm]⟩,
      ⟨r, by rw [opt_map_union_node_leaf _ (fun _ => leaf_not_top n₁)]; exact run, Or.inr wr,
        Or.inl fun ok ob oa => ok_r ok oa ob, sem_r⟩⟩
  by_cases ln : (∃ (k : Int) (tg f : Term), x = .tuple #[.integer k, tg, f]) ∧ ∃ h lit c u e, y = .tuple #[h, lit, c, u, e]
  · exact (walk hx (hy.resolve_left fun ⟨k, e⟩ => by obtain ⟨h, lit, c, u, e', rfl⟩ := ln.2; simp at e) ln.1 ln.2).1
  by_cases nl : (∃ h lit c u e, x = .tuple #[h, lit, c, u, e]) ∧ ∃ (k : Int) (tg f : Term), y = .tuple #[.integer k, tg, f]
  · exact (walk hy (hx.resolve_left fun ⟨k, e⟩ => by obtain ⟨h, lit, c, u, e', rfl⟩ := nl.1; simp at e) nl.2 nl.1).2
  -- Anything else is a plain union.
  have leafI : ∀ {z : Term}, MField E z → (∃ a b c, z = .tuple #[a, b, c]) → ∃ (k : Int) (tg f : Term), z = .tuple #[.integer k, tg, f] := by
    rintro z hz ⟨a, b, c, rfl⟩
    obtain ⟨k, l, rfl, -⟩ := leafE hz
    exact ⟨k, b, c, rfl⟩
  refine ⟨r₀, ?_, f₀, Or.inl fun ok => k₀ ok, sem₀⟩
  rw [opt_map_union_fallback _ _ _ _ (by
      by_cases h : ∃ a b c, x = .tuple #[a, b, c]
      · exact Or.inr fun a b c e => leaves ⟨h, a, b, c, e⟩
      · exact Or.inl fun a b c e => h ⟨a, b, c, e⟩) (by
      by_cases h : ∃ a b c, x = .tuple #[a, b, c]
      · exact Or.inr fun a b c e f ey => ln ⟨leafI hx h, a, b, c, e, f, ey⟩
      · exact Or.inl fun a b c e => h ⟨a, b, c, e⟩) (by
      by_cases h : ∃ a b c, y = .tuple #[a, b, c]
      · exact Or.inl fun a b c e f ex => nl ⟨⟨a, b, c, e, f, ex⟩, leafI hy h⟩
      · exact Or.inr fun a b c e => h ⟨a, b, c, e⟩)]
  exact run₀


/-- The results of a function on the literals of a list have their literals in one list. -/
theorem lits_collect {c : Nat} {P : Term → Prop} {Q : Term → Term → Prop} :
    ∀ U : List Term, (∀ a ∈ U, P a → ∃ r, Q a r ∧ LitsLe c r) →
      ∃ W : List Term, W.length ≤ c * U.length ∧ ∀ a ∈ U, P a → ∃ r, Q a r ∧ Bdd (· ∈ W) r
  | [], _ => ⟨[], by simp, fun a h => by simp at h⟩
  | a :: U, h => by
    obtain ⟨W, lW, hW⟩ := lits_collect U (fun b hb pb => h b (List.mem_cons_of_mem _ hb) pb)
    by_cases pa : P a
    · obtain ⟨r, q, V, lV, wV⟩ := h a (List.mem_cons_self ..) pa
      refine ⟨V ++ W, by simp only [List.length_append, List.length_cons, Nat.mul_succ]; omega, fun b hb pb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨r, q, wV.mono fun _ h => List.mem_append_left _ h⟩
      · obtain ⟨r', q', w'⟩ := hW b hb pb
        exact ⟨r', q', w'.mono fun _ h => List.mem_append_right _ h⟩
    · refine ⟨W, by simp only [List.length_cons, Nat.mul_succ]; omega, fun b hb pb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd pb pa
      · exact hW b hb pb

/-- Optimized intersections of two map leaves have at most two literals. -/
theorem leaf_inter_lits (ef : OptBase E V den K) (inc : ∀ {a}, Ein a → E a) (tin : Ein (.atom "term"))
    (nin : Ein (.map [])) {m : Nat} (hm : K + 2 ≤ m) {k₁ k₂ : Int} {a₁ b₁ a₂ b₂ : Term}
    (lx₀ : MLit Ein (.tuple #[.integer k₁, a₁, b₁])) (ly₀ : MLit Ein (.tuple #[.integer k₂, a₂, b₂]))
    (S : List (Term × Term)) (oe : OptSeen (OptIAt Ein Ein E V den K) S "map_intersection" (MLit Ein) (MLit Ein)) :
    ∃ r, Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) (.tuple #[.integer k₁, a₁, b₁])
        (.tuple #[.integer k₂, a₂, b₂]) (.map S) = .ok r ∧ LitsLe 2 r := by
  have lx := MLit.mono (fun _ => inc) lx₀
  have ly := MLit.mono (fun _ => inc) ly₀
  obtain ⟨l₁, rfl, g₁₀, s₁₀, n₁, -, c₁⟩ := mlit_leaf lx₀
  obtain ⟨l₂, rfl, g₂₀, s₂₀, n₂, -, c₂⟩ := mlit_leaf ly₀
  by_cases same : compareExact (fuel (.tuple #[.integer k₂, a₂, fieldsTerm l₂]) (.tuple #[.integer k₁, a₁, fieldsTerm l₁])) (.tuple #[.integer k₂, a₂, fieldsTerm l₂]) (.tuple #[.integer k₁, a₁, fieldsTerm l₁]) = .eq
  · exact ⟨_, opt_map_inter_sameG n₁ n₂ same, (litsLe_leaf _ _ _).mono (by omega)⟩
  rcases opt_bdd_seen_map S (.atom "map_intersection") (.tuple #[.integer k₁, a₁, fieldsTerm l₁])
      (.tuple #[.integer k₂, a₂, fieldsTerm l₂]) with seen | ⟨S', ok⟩
  · have wx := Bdd.leaf_iff.mpr lx
    have wy := Bdd.leaf_iff.mpr ly
    obtain ⟨r, hr, keep, -⟩ := inter_ok wx wy
    exact ⟨r, by rw [(opt_map_inter_leavesG n₁ n₂ same).1 seen, map_intersection_bdd (not_top_of_ok wx mlit_not)
      (not_top_of_ok wy mlit_not), hr], litsLe_op (fun ok => keep ok) (litsLe_leaf _ _ _) (litsLe_leaf _ _ _)⟩
  rw [(opt_map_inter_leavesG n₁ n₂ same).2 _ ok]
  rcases literal_valI ef.mopsE ef.mdopsE ef.msemZ.sound (Kf := K + 1) (show K + 1 + 1 ≤ m by omega) (by omega)
    inc id tin nin (opt_ifun S' (oe _ _ S' lx₀ ly₀ ok)) (fun ha hb => ef.mopsE.bi (inc ha) (inc hb)) (S := []) rfl g₁₀ g₂₀ s₁₀ s₂₀ with ⟨tR, l, run, gR, sl, sem⟩ | ⟨disj, run⟩
  · obtain ⟨k, hk, key⟩ := leaf_new_keyM gR (l.map fun e => .tuple #[e.1, e.2])
    have hk' : Elixir.Module.Types.Descr.«bdd_leaf_new/2» tR (fieldsTerm l) =
        .ok (.tuple #[.integer k, tR, fieldsTerm l]) := hk
    refine ⟨.tuple #[.integer k, tR, fieldsTerm l], ?_, (litsLe_leaf _ _ _).mono (by omega)⟩
    simp only [optMapIFun] at run
    simp [Elixir.Module.Types.Descr.«opt_map_leaf_intersection/3», run, hk']
  · refine ⟨.atom "bdd_bot", ?_, litsLe_bot.mono (Nat.zero_le _)⟩
    simp only [optMapIFun] at run
    simp [Elixir.Module.Types.Descr.«opt_map_leaf_intersection/3», run, Lynx.Except.tryWith,
      Lynx.Exception.classTerm, Lynx.Exception.reason]

/-- Pushing an open map literal below closed literals keeps the literals of both. -/
theorem push_lits (ef : OptBase E V den K) {m : Nat} (hm : K + 1 ≤ m) {H : Int} {lo : List (Term × Term)}
    (hL : MLit E (.tuple #[.integer H, .atom "open", fieldsTerm lo])) (hH : 0 ≤ H) {b : Term} (wb : Bdd (MLit E) b) :
    ∃ r, Elixir.Module.Types.Descr.«bdd_open_leaf_intersection/3» (D m) b (.tuple #[.integer H, .atom "open", fieldsTerm lo])
        (.function false "Elixir.Module.Types.Descr" "map_closed_subtype_of_open?" 2 #[]) = .ok r ∧
      ∀ U : List Term, Bdd (· ∈ U) b → Bdd (· ∈ .tuple #[.integer H, .atom "open", fieldsTerm lo] :: U) r := by
  obtain ⟨n, rfl, hn⟩ := succ_of_le hm
  have so : FieldsV E lo := by
    obtain ⟨⟨_, _, l', e, -, sl'⟩, -⟩ := hL
    obtain ⟨-, -, e₂⟩ := tuple3_eq e
    rwa [fieldsTerm_inj e₂]
  have gen := open_leaf_ok (Val := fun ρ => ∃ w, ρ = valM E den w) (fun ρ ⟨w, e⟩ => e ▸ valM_resp w)
    (ok := MLit E) (d := D (n + 1)) hL
    (fun k cl h => by
      obtain ⟨l, -, -, -, -, -, kc⟩ := mlit_leaf h
      exact closed_lt_openM (kc rfl) hH cl _)
    (fun k cl h => by
      obtain ⟨⟨k', tag, l, e, -, sl⟩, -⟩ := h
      obtain ⟨-, e₁, e₂⟩ := tuple3_eq e
      subst e₂ e₁
      obtain ⟨c, runc, sound⟩ := cso_val ef (m := n) (by omega) _ l _ (Nat.le_refl _) sl so
      refine ⟨c, by
        rw [Erlang.program.«Elixir.Module.Types.Descr:map_closed_subtype_of_open?/2».pure (external := false)]
        exact runc, fun cc ρ ⟨w, hw⟩ hρ => ?_⟩
      subst hw
      have lit : MapLitV E (.tuple #[.integer k, .atom "closed", fieldsTerm l]) := MapLitV.atom (Or.inr rfl) sl
      have ns := nsem_lit.mp ((valM_iff ef.mopsE ef.mdopsE ef.semR lit).mp hρ)
      exact (valM_iff ef.mopsE ef.mdopsE ef.semR hL.1).mpr (nsem_lit.mpr ⟨fun s => sound cc s _ (ns s), fun k i => Or.inl rfl⟩))
  obtain ⟨r, run, -, -⟩ := gen (MLit E) b wb (fun t h => h)
  refine ⟨r, run, fun U wU => ?_⟩
  obtain ⟨r', run', okr', -⟩ := gen (fun t => t ∈ U ∧ MLit E t) b (Bdd.and wU wb) (fun t h => h.2)
  rw [run] at run'
  cases run'
  exact okr' _ (fun t h => List.mem_cons_of_mem _ h.1) (List.mem_cons_self ..)

/-- Optimized intersections of a BDD of map literals with a closed literal have at most three literals per literal of
the BDD, and one more. -/
theorem closed_lits (ef : OptBase E V den K) (inc : ∀ {a}, Ein a → E a) (tin : Ein (.atom "term"))
    (nin : Ein (.map [])) {m : Nat} (hm : K + 3 ≤ m) {k : Int} {l : List (Term × Term)}
    (ll₀ : MLit Ein (.tuple #[.integer k, .atom "closed", fieldsTerm l])) {b : Term} (wb : Bdd (MLit Ein) b)
    (S : List (Term × Term)) (f : Term)
    (hpure : ∀ n a, (D (n + 1)).pure f #[a, .tuple #[.integer k, .atom "closed", fieldsTerm l]] =
      Elixir.Module.Types.Descr.«opt_map_intersection/3» (D n) a (.tuple #[.integer k, .atom "closed", fieldsTerm l])
        (.map S))
    (oe : OptSeen (OptIAt Ein Ein E V den K) S "map_intersection" (MLit Ein) (MLit Ein)) :
    ∃ r, Elixir.Module.Types.Descr.«bdd_closed_leaf_intersection/3» (D m) b
        (.tuple #[.integer k, .atom "closed", fieldsTerm l]) f = .ok r ∧
      ∀ n, LitsLe n b → LitsLe (3 * n + 1) r := by
  obtain ⟨r, run, -, -⟩ := closed_map_val ef inc id tin nin (fun ha hb => ef.mopsE.bi (inc ha) (inc hb)) hm ll₀ wb S f hpure oe
  refine ⟨r, run, fun nb ⟨U, lU, wU⟩ => ?_⟩
  obtain ⟨n, rfl, hn⟩ := succ_of_le (show K + 2 + 1 ≤ m by omega)
  obtain ⟨W, lW, hW⟩ := lits_collect (c := 2) (P := MLit Ein)
    (Q := fun a r => (D (n + 1)).pure f #[a, .tuple #[.integer k, .atom "closed", fieldsTerm l]] = .ok r) U
    (fun a _ ha => by
      have ha₀ := ha
      obtain ⟨⟨k', tag', l'', rfl, -, -⟩, -, -⟩ := ha
      obtain ⟨r, run, lr⟩ := leaf_inter_lits ef inc tin nin (m := n) (by omega) ha₀ ll₀ S oe
      exact ⟨r, by rw [hpure]; exact run, lr⟩)
  let W' := Term.tuple #[.integer k, .atom "closed", fieldsTerm l] :: (U ++ W)
  obtain ⟨r', run', wr', -⟩ := closed_leaf_semI (D (n + 1)) f _ (fun t => t ∈ U ∧ MLit Ein t) (· ∈ W')
    (fun t h => List.mem_cons_of_mem _ (List.mem_append_left _ h.1)) (fun _ => False) (fun _ h => h.elim)
    (List.mem_cons_self ..) ⟨k, _, _, rfl⟩
    (fun a ⟨ma, ha⟩ => by
      obtain ⟨r, q, w⟩ := hW a ma ha
      exact ⟨r, q, w.mono fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h), fun _ h => h.elim⟩)
    _ b (Bdd.and wU wb) (fun t h => h)
  rw [run] at run'
  cases run'
  exact ⟨W', by simp only [W', List.length_cons, List.length_append]; omega, wr'⟩

/-- Optimized intersections of map types have a number of literals bounded by those of their operands. -/
theorem opt_map_inter_lits (ef : OptBase E V den K) (inc : ∀ {a}, Ein a → E a) (tin : Ein (.atom "term"))
    (nin : Ein (.map [])) {m : Nat} (hm : K + 3 ≤ m) {x y : Term} (fx : MField Ein x)
    (fy : MField Ein y) (S : List (Term × Term))
    (oe : OptSeen (OptIAt Ein Ein E V den K) S "map_intersection" (MLit Ein) (MLit Ein)) :
    ∃ r, Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) = .ok r ∧
      ∀ nx ny, LitsLe nx x → LitsLe ny y → LitsLe (3 * (nx + ny) + 3) r := by
  have up : ∀ t, MLit Ein t → MLit E t := fun _ => MLit.mono fun _ => inc
  rcases fx with ⟨k, rfl⟩ | wx
  · exact ⟨y, by unfold Elixir.Module.Types.Descr.«opt_map_intersection/3»; rfl, fun _ _ _ ly => ly.mono (by omega)⟩
  rcases fy with ⟨k, rfl⟩ | wy
  · exact ⟨x, opt_map_inter_top_eqG (not_top_of_ok wx mlit_not), fun _ _ lx _ => lx.mono (by omega)⟩
  have wxE : Bdd (MLit E) x := wx.mono up
  have wyE : Bdd (MLit E) y := wy.mono up
  have tx := not_top_of_ok wx mlit_not
  have ty := not_top_of_ok wy mlit_not
  have plain : Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) =
      Elixir.Module.Types.Descr.«map_intersection/2» x y →
      ∃ r, Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) = .ok r ∧
        ∀ nx ny, LitsLe nx x → LitsLe ny y → LitsLe (3 * (nx + ny) + 3) r := by
    intro e
    obtain ⟨r, hr, keep, -⟩ := inter_ok wxE wyE
    exact ⟨r, by rw [e, map_intersection_bdd (not_top_of_ok wxE mlit_not) (not_top_of_ok wyE mlit_not), hr],
      fun _ _ lx ly => (litsLe_op (fun ok => keep ok) lx ly).mono (by omega)⟩
  have plainEq := fun h3 h4 h5 => plain (opt_map_inter_plain_eqG (d := D m) (S := .map S) tx ty h3 h4 h5)
  have xAtom : ∀ {s : String}, x = .atom s → ∃ r, Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) =
      .ok r ∧ ∀ nx ny, LitsLe nx x → LitsLe ny y → LitsLe (3 * (nx + ny) + 3) r := fun e => by
    subst e
    exact plainEq (fun _ _ _ _ _ _ e _ => by cases e) (fun _ _ _ _ _ _ _ _ _ e _ => by cases e)
      (fun _ _ _ _ _ _ _ _ _ _ e => by cases e)
  have yAtom : ∀ {s : String}, y = .atom s → ∃ r, Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) =
      .ok r ∧ ∀ nx ny, LitsLe nx x → LitsLe ny y → LitsLe (3 * (nx + ny) + 3) r := fun e => by
    subst e
    exact plainEq (fun _ _ _ _ _ _ _ e => by cases e) (fun _ _ _ _ _ _ _ _ _ _ e => by cases e)
      (fun _ _ _ _ _ _ _ _ _ e _ => by cases e)
  rcases wx.shape with ex | ex | ⟨k₁, a₁, b₁, rfl⟩ | ⟨h₁, lit₁, c₁, u₁, d₁, rfl⟩
  · exact xAtom ex
  · exact xAtom ex
  all_goals rcases wy.shape with ey | ey | ⟨k₂, a₂, b₂, rfl⟩ | ⟨h₂, lit₂, c₂, u₂, d₂, rfl⟩
  all_goals try exact yAtom ey
  -- two leaves
  · obtain ⟨r, run, lr⟩ := leaf_inter_lits ef inc tin nin (m := m) (by omega) ((Bdd.leaf_iff).mp wx) ((Bdd.leaf_iff).mp wy) S oe
    exact ⟨r, run, fun _ _ _ _ => lr.mono (by omega)⟩
  -- a leaf and a node
  · have lx := (Bdd.leaf_iff).mp wx
    obtain ⟨l, rfl, g, sl, nl, op, -⟩ := mlit_leaf lx
    rcases g with rfl | rfl | ⟨dl, rfl, -⟩
    · have ne : l ≠ [] := fun e => nl ⟨rfl, e⟩
      obtain ⟨r, hr, kr⟩ := push_lits ef (show K + 1 ≤ m by omega) (up _ lx) (op rfl) wyE
      refine ⟨r, ?_, fun _ _ _ ⟨U, lU, wU⟩ => ⟨_, by simp; omega, kr U wU⟩⟩
      rw [opt_map_inter_push_lG (fun e => ne (fieldsTerm_eq_nil.mp e))]
      exact hr
    · obtain ⟨r, run, lr⟩ := closed_lits ef inc tin nin (m := m) hm lx wy S _ (fun n a => by
        rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_map_intersection/3-fun-0-/2».pure]; rfl) oe
      exact ⟨r, by rw [opt_map_inter_closed_lG]; exact run, fun _ _ _ ly => (lr _ ly).mono (by omega)⟩
    · exact plainEq (fun _ _ _ _ _ _ _ e => by simp at e)
        (fun _ tg _ _ _ _ _ _ htg e _ => by
          obtain ⟨-, e₂, -⟩ := tuple3_eq e
          rcases htg with rfl | rfl <;> simp [fieldsTerm_ne_atom] at e₂)
        (fun _ _ _ _ _ _ _ _ _ _ e => by simp at e)
  -- a node and a leaf
  · have ly := (Bdd.leaf_iff).mp wy
    obtain ⟨l, rfl, g, sl, nl, op, -⟩ := mlit_leaf ly
    rcases g with rfl | rfl | ⟨dl, rfl, -⟩
    · have ne : l ≠ [] := fun e => nl ⟨rfl, e⟩
      obtain ⟨r, hr, kr⟩ := push_lits ef (show K + 1 ≤ m by omega) (up _ ly) (op rfl) wxE
      refine ⟨r, ?_, fun _ _ ⟨U, lU, wU⟩ _ => ⟨_, by simp; omega, kr U wU⟩⟩
      rw [opt_map_inter_push_rG (fun e => ne (fieldsTerm_eq_nil.mp e))]
      exact hr
    · obtain ⟨r, run, lr⟩ := closed_lits ef inc tin nin (m := m) hm ly wx S _ (fun n a => by
        rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_map_intersection/3-fun-1-/2».pure]; rfl) oe
      exact ⟨r, by rw [opt_map_inter_closed_rG]; exact run, fun _ _ lx _ => (lr _ lx).mono (by omega)⟩
    · exact plainEq (fun _ _ _ _ _ _ e _ => by simp at e) (fun _ _ _ _ _ _ _ _ _ e _ => by simp at e)
        (fun _ tg _ _ _ _ _ _ htg e _ => by
          obtain ⟨-, e₂, -⟩ := tuple3_eq e
          rcases htg with rfl | rfl <;> simp [fieldsTerm_ne_atom] at e₂)
  -- two nodes
  · exact plainEq (fun _ _ _ _ _ _ e _ => by simp at e) (fun _ _ _ _ _ _ _ _ _ e _ => by simp at e)
      (fun _ _ _ _ _ _ _ _ _ e _ => by simp at e)

/-- Optimized intersections of map types hold the maps of both, with a number of literals bounded by those of their
operands. -/
theorem opt_map_inter_valL (ef : OptBase E V den K) (inc : ∀ {a}, Ein a → E a) (tin : Ein (.atom "term"))
    (nin : Ein (.map [])) {m : Nat} (hm : K + 3 ≤ m) {x y : Term} (fx : MField Ein x)
    (fy : MField Ein y) (S : List (Term × Term))
    (oe : OptSeen (OptIAt Ein Ein E V den K) S "map_intersection" (MLit Ein) (MLit Ein)) :
    ∃ r, Elixir.Module.Types.Descr.«opt_map_intersection/3» (D m) x y (.map S) = .ok r ∧ MField E r ∧
      (∀ nx ny, LitsLe nx x → LitsLe ny y → LitsLe (3 * (nx + ny) + 3) r) ∧
      ∀ w, denMF E den r w = (denMF E den x w && denMF E den y w) := by
  obtain ⟨r, run, fr, sem⟩ := opt_map_inter_val ef inc id tin nin (fun ha hb => ef.mopsE.bi (inc ha) (inc hb)) hm fx fy S oe
  obtain ⟨r', run', lr⟩ := opt_map_inter_lits ef inc tin nin hm fx fy S oe
  rw [run] at run'
  cases run'
  exact ⟨r, run, fr, lr, sem⟩


section
variable {E Ein R : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}
  (ef : OptBase E V den K) (inR : ∀ {a}, Ein a → R a) (rE : ∀ {a}, R a → E a)
include ef inR rE

/-- Optimized unions of map types: their literals are kept, or merge one into the other at one key with the
elements' union there. -/
theorem opt_map_union_semC {m : Nat} (hm : K + 2 ≤ m)
    {x y : Term} (hx₀ : MField Ein x) (hy₀ : MField Ein y) (S : List (Term × Term))
    (oe : OptSeen (OptUAt Ein Ein R V den K) S "map_union" (MLit Ein) (MLit Ein)) :
    ∃ r, Elixir.Module.Types.Descr.«opt_map_union/3» (D m) x y (.map S) = .ok r ∧ MField R r := by
  have up : ∀ t, MLit Ein t → MLit R t := fun _ => MLit.mono fun _ => inR
  have upE : ∀ t, MLit R t → MLit E t := fun _ => MLit.mono fun _ => rE
  have hx : MField R x := OField.mono up hx₀
  have hy : MField R y := OField.mono up hy₀
  obtain ⟨r₀, run₀, f₀, -, -⟩ := map_union_field (den := den) hx hy
  by_cases leaves : (∃ a b c, x = .tuple #[a, b, c]) ∧ (∃ a b c, y = .tuple #[a, b, c])
  · obtain ⟨⟨a₁, b₁, c₁, rfl⟩, ⟨a₂, b₂, c₂, rfl⟩⟩ := leaves
    obtain ⟨k₁, l₁, rfl, rfl, g₁₀, s₁₀, el₁⟩ := leafE hx₀
    obtain ⟨k₂, l₂, rfl, rfl, g₂₀, s₂₀, el₂⟩ := leafE hy₀
    by_cases n₁ : b₁ = .atom "open" ∧ l₁ = []
    · obtain ⟨rfl, rfl⟩ := n₁
      exact ⟨_, by unfold Elixir.Module.Types.Descr.«opt_map_union/3»; rfl, hx⟩
    by_cases n₂ : b₂ = .atom "open" ∧ l₂ = []
    · obtain ⟨rfl, rfl⟩ := n₂
      refine ⟨_, ?_, hy⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · simp_all
      · rename_i h; exact (h (.integer k₂) (by simp [fieldsTerm, Term.list])).elim
    have w₁ : Bdd (MLit R) (.tuple #[.integer k₁, b₁, fieldsTerm l₁]) :=
      hx.resolve_left fun ⟨k, e⟩ => leaf_not_top n₁ e
    have w₂ : Bdd (MLit R) (.tuple #[.integer k₂, b₂, fieldsTerm l₂]) :=
      hy.resolve_left fun ⟨k, e⟩ => leaf_not_top n₂ e
    by_cases same : compareExact (fuel (.tuple #[.integer k₂, b₂, fieldsTerm l₂]) (.tuple #[.integer k₁, b₁, fieldsTerm l₁])) (.tuple #[.integer k₂, b₂, fieldsTerm l₂]) (.tuple #[.integer k₁, b₁, fieldsTerm l₁]) = .eq
    · refine ⟨_, ?_, hx⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_left (by simpa using same)]
      rfl
    rcases opt_bdd_seen_map S (.atom "map_union") (.tuple #[.integer k₁, b₁, fieldsTerm l₁])
      (.tuple #[.integer k₂, b₂, fieldsTerm l₂]) with seen | ⟨S', ok⟩
    · refine ⟨r₀, ?_, f₀⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_right (by simpa using same)]
      simp [seen, run₀]
    by_cases atoms : ¬∃ t₁ t₂ : String, b₁ = .atom t₁ ∧ b₂ = .atom t₂
    · refine ⟨r₀, ?_, f₀⟩
      rw [← run₀, map_union_bdd (not_top_of_ok w₁ mlit_not) (not_top_of_ok w₂ mlit_not)]
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_right (by simpa using same)]
      simp [ok, atoms_guard g₁₀ g₂₀ atoms]
    obtain ⟨t₁, t₂, rfl, rfl⟩ := Classical.not_not.mp atoms
    have g₁ := g₁₀.of_atom
    have g₂ := g₂₀.of_atom
    obtain ⟨st, run, strat⟩ := strat_val ef inR rE (m := m) (by omega) (field_sub_ok ef (m := m) (by omega)) g₁ g₂
      s₁₀ s₂₀ (fieldsV_elem s₁₀) (fieldsV_elem s₂₀) S'
      (oe _ _ S' (Bdd.leaf_iff.mp (hx₀.resolve_left fun ⟨k, e⟩ => leaf_not_top n₁ e))
        (Bdd.leaf_iff.mp (hy₀.resolve_left fun ⟨k, e⟩ => leaf_not_top n₂ e)) ok)
    rcases strat with ⟨key, v₁, v₂, f, l, rfl, rf, rs, sl, el, sem⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | rfl
    · obtain ⟨len, ⟨s, rfl, ls, look⟩, -⟩ := sem
      obtain ⟨k, hk, key⟩ := leaf_new_key t₁ g₁ (l.map fun e => .tuple #[e.1, e.2])
      refine ⟨.tuple #[.integer k, .atom t₁, fieldsTerm l], ?_, leaf_field (TagV.atom g₁) sl key⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_right (by simpa using same)]
      have hk' : Elixir.Module.Types.Descr.«bdd_leaf_new/2» (.atom t₁) (fieldsTerm l) =
          .ok (.tuple #[.integer k, .atom t₁, fieldsTerm l]) := hk
      simp [ok, run, Erlang.erlang.«is_atom/1», Lynx.Except.andAlso, rf, rs, hk']
    · refine ⟨_, ?_, hy⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_right (by simpa using same)]
      simp [ok, run, Erlang.erlang.«is_atom/1», Lynx.Except.andAlso]
    · refine ⟨_, ?_, hx⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_right (by simpa using same)]
      simp [ok, run, Erlang.erlang.«is_atom/1», Lynx.Except.andAlso]
    · obtain ⟨r, hr, okr, -⟩ := union_ok w₁ w₂
      refine ⟨r, ?_, Or.inr (okr _ w₁ w₂)⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · rename_i heq; exact (leaf_not_top n₁ heq).elim
      · rename_i heq _; exact (leaf_not_top n₂ heq).elim
      simp only [leaf_guard]
      rw [ite_eq_right (by simpa using same)]
      simp [ok, run, Erlang.erlang.«is_atom/1», Lynx.Except.andAlso, hr]
  -- A leaf and a node: the node is walked to unite the leaf into it.
  have walk : ∀ {a b : Term}, MField R a → Bdd (MLit R) b → (∃ (k : Int) (tg f : Term), a = .tuple #[.integer k, tg, f]) →
      (∃ h lit c u e, b = .tuple #[h, lit, c, u, e]) →
      (∃ r, Elixir.Module.Types.Descr.«opt_map_union/3» (D m) a b (.map S) = .ok r ∧ MField R r) ∧
      (∃ r, Elixir.Module.Types.Descr.«opt_map_union/3» (D m) b a (.map S) = .ok r ∧ MField R r) := by
    rintro a b ha wb ⟨k, tag, f, rfl⟩ ⟨h, lit, c, u, e, rfl⟩
    obtain ⟨k, l₁, ek, rfl, g₁, s₁, el₁⟩ := leafE ha
    cases ek
    by_cases n₁ : tag = .atom "open" ∧ l₁ = []
    · obtain ⟨rfl, rfl⟩ := n₁
      simp only [fieldsTerm, Term.list, List.map] at ha ⊢
      refine ⟨⟨_, by unfold Elixir.Module.Types.Descr.«opt_map_union/3»; rfl, ha⟩, ⟨_, ?_, ha⟩⟩
      unfold Elixir.Module.Types.Descr.«opt_map_union/3»
      split
      · exfalso; simp_all
      · simp_all [pure, Except.pure]
      · rename_i h₂; exact (h₂ _ rfl).elim
    have wa : Bdd (MLit R) (.tuple #[.integer k, tag, fieldsTerm l₁]) :=
      ha.resolve_left fun ⟨k, e⟩ => leaf_not_top n₁ e
    have ma := Bdd.leaf_iff.mp wa
    obtain ⟨r, run, keep, -⟩ := union_leaf_spec (d := D m)
      (fn := .function false "Elixir.Module.Types.Descr" "opt_map_union_leaf" 2 #[]) (Q := MLit E)
      (R := fun _ => False) (fun _ h => h.elim) ⟨k, _, _, rfl⟩
      (fun a' ma' la' => by
        obtain ⟨r, run, hr⟩ := map_union_leaf_spec (den := den) ef (m := m) (by omega) (upE _ ma) a' ma' la'
        refine ⟨r, run, ?_⟩
        rcases hr with h | ⟨h, -⟩ | ⟨h, -⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨h, fun _ h => h.elim⟩)
        · exact Or.inr (Or.inr ⟨h, fun _ h => h.elim⟩)) _ _ wb (fun t h => upE t h)
    have wr := keep _ wb ma
    exact ⟨⟨r, by rw [opt_map_union_leaf_node _ (fun _ => leaf_not_top n₁)]; exact run, Or.inr wr⟩,
      ⟨r, by rw [opt_map_union_node_leaf _ (fun _ => leaf_not_top n₁)]; exact run, Or.inr wr⟩⟩
  by_cases ln : (∃ (k : Int) (tg f : Term), x = .tuple #[.integer k, tg, f]) ∧ ∃ h lit c u e, y = .tuple #[h, lit, c, u, e]
  · exact (walk hx (hy.resolve_left fun ⟨k, e⟩ => by obtain ⟨h, lit, c, u, e', rfl⟩ := ln.2; simp at e) ln.1 ln.2).1
  by_cases nl : (∃ h lit c u e, x = .tuple #[h, lit, c, u, e]) ∧ ∃ (k : Int) (tg f : Term), y = .tuple #[.integer k, tg, f]
  · exact (walk hy (hx.resolve_left fun ⟨k, e⟩ => by obtain ⟨h, lit, c, u, e', rfl⟩ := nl.1; simp at e) nl.2 nl.1).2
  have leafI : ∀ {z : Term}, MField R z → (∃ a b c, z = .tuple #[a, b, c]) → ∃ (k : Int) (tg f : Term), z = .tuple #[.integer k, tg, f] := by
    rintro z hz ⟨a, b, c, rfl⟩
    obtain ⟨k, l, rfl, -⟩ := leafE hz
    exact ⟨k, b, c, rfl⟩
  refine ⟨r₀, ?_, f₀⟩
  rw [opt_map_union_fallback _ _ _ _ (by
      by_cases h : ∃ a b c, x = .tuple #[a, b, c]
      · exact Or.inr fun a b c e => leaves ⟨h, a, b, c, e⟩
      · exact Or.inl fun a b c e => h ⟨a, b, c, e⟩) (by
      by_cases h : ∃ a b c, x = .tuple #[a, b, c]
      · exact Or.inr fun a b c e f ey => ln ⟨leafI hx h, a, b, c, e, f, ey⟩
      · exact Or.inl fun a b c e => h ⟨a, b, c, e⟩) (by
      by_cases h : ∃ a b c, y = .tuple #[a, b, c]
      · exact Or.inl fun a b c e f ex => nl ⟨⟨a, b, c, e, f, ex⟩, leafI hy h⟩
      · exact Or.inr fun a b c e => h ⟨a, b, c, e⟩)]
  exact run₀

end

theorem bdd_and {ok₁ : Term → Prop} {b : Term} (w₁ : Bdd ok₁ b) :
    ∀ {ok₂ : Term → Prop}, Bdd ok₂ b → Bdd (fun t => ok₁ t ∧ ok₂ t) b := by
  refine Bdd.induction (P := fun ok₁ b => ∀ {ok₂ : Term → Prop}, Bdd ok₂ b → Bdd (fun t => ok₁ t ∧ ok₂ t) b)
    ?_ ?_ ?_ ?_ ok₁ b w₁
  · intros; exact Bdd.top
  · intros; exact Bdd.bot
  · intro ok k x y h ok₂ w₂; exact Bdd.leaf_iff.mpr ⟨h, Bdd.leaf_iff.mp w₂⟩
  · intro ok h lit c u d isLeaf okLit _ _ _ ihc ihu ihd ok₂ w₂
    obtain ⟨-, ol₂, wc₂, wu₂, wd₂⟩ := Bdd.node_iff.mp w₂
    refine Bdd.node_iff.mpr ⟨isLeaf, ⟨okLit, ol₂⟩, ?_, ?_, ?_⟩
    · exact (ihc wc₂).mono fun t ⟨⟨o, c₁⟩, ⟨o', _⟩⟩ => ⟨⟨o, o'⟩, c₁⟩
    · exact (ihu wu₂).mono fun t ⟨⟨o, c₁⟩, ⟨o', _⟩⟩ => ⟨⟨o, o'⟩, c₁⟩
    · exact (ihd wd₂).mono fun t ⟨⟨o, c₁⟩, ⟨o', _⟩⟩ => ⟨⟨o, o'⟩, c₁⟩

end Elixir.STTDescrProofsTest.Nest
