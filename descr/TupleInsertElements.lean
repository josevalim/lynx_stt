module

public import Erlang.program
public import Levels

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Inserting elements into tuple types. -/

theorem split3_list : ∀ (l acc : List Term) (i : Nat), i ≤ l.length →
    Erlang.lists.«split/3» (.integer i) (Term.list l) (Term.list acc) =
      .ok (.tuple #[Term.list (acc.reverse ++ l.take i), Term.list (l.drop i)])
  | l, acc, 0, _ => by
    have := reverse_list acc []
    rw [Erlang.lists.«split/3».eq_def]
    simp only [List.append_nil] at this
    simp [Term.list] at this
    simp [this]
  | [], _, _ + 1, h => by simp at h
  | x :: l, acc, j + 1, h => by
    have ih := split3_list l (x :: acc) j (by simp at h; omega)
    rw [Erlang.lists.«split/3».eq_def]
    simp only [Term.list] at ih ⊢
    simp [Erlang.erlang.«-/2_integers», ih]

theorem split3_short : ∀ (l acc : List Term) (i : Nat), l.length < i →
    Erlang.lists.«split/3» (.integer i) (Term.list l) (Term.list acc) = .ok (.atom "badarg")
  | _, _, 0, h => by simp at h
  | [], acc, j + 1, _ => by
    have ne : ¬((j : Int) + 1 = 0) := by omega
    rw [Erlang.lists.«split/3».eq_def]
    split <;> simp_all [Term.list]
  | x :: l, acc, j + 1, h => by
    have ih := split3_short l (x :: acc) j (by simp at h; omega)
    rw [Erlang.lists.«split/3».eq_def]
    simp only [Term.list] at ih ⊢
    simp [Erlang.erlang.«-/2_integers», ih]

theorem is_list_l (l : List Term) : Erlang.erlang.«is_list/1» (Term.list l) = .ok (.atom "true") := by
  cases l <;> rfl

theorem split_list (l : List Term) (i : Nat) (h : i ≤ l.length) :
    Erlang.lists.«split/2» (.integer i) (Term.list l) = .ok (.tuple #[Term.list (l.take i), Term.list (l.drop i)]) := by
  have := split3_list l [] i h
  simp only [List.reverse_nil, List.nil_append] at this
  simp [Erlang.lists.«split/2», Erlang.erlang.«>=/2», Int.isGE_compare,
    is_list_l, Erlang.erlang.«and/2», this]

theorem split_short (l : List Term) (i : Nat) (h : l.length < i) (r : Term) :
    Erlang.lists.«split/2» (.integer i) (Term.list l) ≠ .ok r := by
  have := split3_short l [] i h
  simp [Erlang.lists.«split/2», Erlang.erlang.«>=/2», Int.isGE_compare,
    is_list_l, Erlang.erlang.«and/2», this, Erlang.erlang.«error/2»]

/-- The elements of a literal an element is inserted into: open literals are filled with top types up to the index. -/
def fillT (tag : String) (l : List Term) (i : Nat) : List Term :=
  if tag = "open" ∧ l.length < i then l ++ List.replicate (i - l.length) (Term.atom "term") else l

/-- The elements of a literal with an element inserted at an index. -/
def insL (tag : String) (l : List Term) (i : Nat) (x : Term) : List Term :=
  (fillT tag l i).take i ++ x :: (fillT tag l i).drop i

theorem fillT_len {tag : String} {l : List Term} {i : Nat} (fits : tag = "open" ∨ i ≤ l.length) :
    i ≤ (fillT tag l i).length := by
  unfold fillT
  split
  · simp only [List.length_append, List.length_replicate]; omega
  · rcases fits with rfl | h
    · simp_all
    · exact h

/-- `tuple_insert_leaf/4` inserts an element into a literal, and skips closed literals that are too short. -/
theorem insert_leaf_run {tag : String} (g : tag = "open" ∨ tag = "closed") (l : List Term) (i : Nat) (x : Term) :
    (tag = "closed" ∧ l.length < i ∧ Elixir.Module.Types.Descr.«tuple_insert_leaf/4» (.atom tag) (Term.list l)
        (.integer i) x = .ok (.atom "bdd_bot")) ∨
      ((tag = "open" ∨ i ≤ l.length) ∧ ∃ k : Int, Elixir.Module.Types.Descr.«tuple_insert_leaf/4» (.atom tag) (Term.list l)
        (.integer i) x = .ok (.tuple #[.integer k, .atom tag, Term.list (insL tag l i x)]) ∧
        KeyOk (.tuple #[.integer k, .atom tag, Term.list (insL tag l i x)])) := by
  obtain ⟨k, run, key⟩ := leaf_new_key tag g (insL tag l i x)
  rcases g with rfl | rfl
  · right
    refine ⟨Or.inl rfl, k, ?_, key⟩
    by_cases short : l.length < i
    · have fill := fill_list l i (by omega)
      have sp := split_list (l ++ List.replicate (i - l.length) (.atom "term")) i (by simp; omega)
      have e : fillT "open" l i = l ++ List.replicate (i - l.length) (.atom "term") := by simp [fillT, short]
      rw [insL, e] at run
      simp [Elixir.Module.Types.Descr.«tuple_insert_leaf/4», Lynx.Except.andAlso, length_list, Erlang.erlang.«</2»,
        Int.compare_eq_lt, short, fill, sp, ← list_cons, Erlang.erlang.«==/2», insL, e]
      rw [append_list, Lynx.Except.ok_bind, run]
    · have sp := split_list l i (by omega)
      have e : fillT "open" l i = l := by simp [fillT, short]
      rw [insL, e] at run
      have nlt : ¬(l.length : Int) < i := by omega
      simp [Elixir.Module.Types.Descr.«tuple_insert_leaf/4», Lynx.Except.andAlso, length_list, Erlang.erlang.«</2»,
        Int.compare_eq_lt, nlt, sp, ← list_cons, Erlang.erlang.«==/2», insL, e]
      rw [append_list, Lynx.Except.ok_bind, run]
  · have e : fillT "closed" l i = l := by simp [fillT]
    by_cases short : l.length < i
    · left
      refine ⟨rfl, short, ?_⟩
      have lt : (l.length : Int) < i := by omega
      simp [Elixir.Module.Types.Descr.«tuple_insert_leaf/4», length_list,
        Erlang.erlang.«</2», Int.compare_eq_lt, lt, pure, Except.pure]
    · right
      have sp := split_list l i (by omega)
      rw [insL, e] at run
      refine ⟨Or.inr (by omega), k, ?_, key⟩
      have nlt : ¬(l.length : Int) < i := by omega
      simp [Elixir.Module.Types.Descr.«tuple_insert_leaf/4», Lynx.Except.andAlso, sp, ← list_cons,
        Erlang.erlang.«==/2», insL, e, length_list, Erlang.erlang.«</2»,
        Int.compare_eq_lt, nlt]
      rw [append_list, Lynx.Except.ok_bind, run]

section
variable {V : Type} {den : Term → V → Prop}

/-- Tuples of values with a value inserted at an index. -/
def Ins (P : List V → Prop) (i : Nat) (Q : V → Prop) (w : List V) : Prop :=
  ∃ w₁ y w₂, w = w₁ ++ y :: w₂ ∧ List.length w₁ = i ∧ Q y ∧ P (w₁ ++ w₂)

theorem ins_or {P P' : List V → Prop} {i : Nat} {Q : V → Prop} {w : List V} :
    Ins (fun u => P u ∨ P' u) i Q w ↔ Ins P i Q w ∨ Ins P' i Q w := by
  constructor
  · rintro ⟨w₁, y, w₂, e, len, hy, h | h⟩
    · exact Or.inl ⟨w₁, y, w₂, e, len, hy, h⟩
    · exact Or.inr ⟨w₁, y, w₂, e, len, hy, h⟩
  · rintro (⟨w₁, y, w₂, e, len, hy, h⟩ | ⟨w₁, y, w₂, e, len, hy, h⟩)
    · exact ⟨w₁, y, w₂, e, len, hy, Or.inl h⟩
    · exact ⟨w₁, y, w₂, e, len, hy, Or.inr h⟩

theorem ins_congr {P P' : List V → Prop} {i : Nat} {Q : V → Prop} {w : List V} (h : ∀ u, P u ↔ P' u) :
    Ins P i Q w ↔ Ins P' i Q w := by
  simp only [Ins, h]

/-- The values of a literal with an element inserted. -/
theorem inT_insL (hterm : ∀ y, den (.atom "term") y) {tag : String} (l : List Term) (i : Nat) (x : Term)
    (fits : tag = "open" ∨ i ≤ l.length) (w : List V) :
    InT den (tag == "closed") (insL tag l i x) w ↔ Ins (InT den (tag == "closed") l) i (den x) w := by
  have hL := fillT_len (l := l) fits
  have same : ∀ u : List V, i ≤ u.length → (InT den (tag == "closed") (fillT tag l i) u ↔ InT den (tag == "closed") l u) := by
    intro u lu
    unfold fillT
    split
    · rename_i h
      obtain ⟨rfl, short⟩ := h
      simp only [show ("open" == "closed") = Bool.false from rfl]
      exact ⟨fun h => (InT.fill_open h).1, fun h => inT_fill_open _ h (by omega) hterm⟩
    · exact Iff.rfl
  have sp : fillT tag l i = (fillT tag l i).take i ++ (fillT tag l i).drop i := (List.take_append_drop _ _).symm
  have lt : ((fillT tag l i).take i).length = i := by simp; omega
  constructor
  · intro h
    have len := h.length_le
    simp only [insL, List.length_append, List.length_cons] at len
    obtain ⟨w₁, y, w₂, rfl, l₁⟩ : ∃ w₁ y w₂, w = w₁ ++ y :: w₂ ∧ List.length w₁ = i :=
      ⟨w.take i, w[i]'(by omega), w.drop (i + 1), by simp, by simp; omega⟩
    rw [insL, InT.split _ x _ w₁ y w₂ (by omega), ← sp] at h
    exact ⟨w₁, y, w₂, rfl, l₁, h.1, (same _ (by simp; omega)).mp h.2⟩
  · rintro ⟨w₁, y, w₂, rfl, l₁, hy, h⟩
    rw [insL, InT.split _ x _ w₁ y w₂ (by omega), ← sp]
    exact ⟨hy, (same _ (by simp; omega)).mpr h⟩

end

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

theorem insL_els {tag : String} {l : List Term} {i : Nat} {x : Term} (ef : OptBase E V den K) (hl : ∀ e ∈ l, E e)
    (hx : E x) : ∀ e ∈ insL tag l i x, E e := by
  have hf : ∀ e ∈ fillT tag l i, E e := by
    intro e me
    unfold fillT at me
    split at me
    · rcases List.mem_append.mp me with me | me
      · exact hl e me
      · rw [List.eq_of_mem_replicate me]; exact ef.term
    · exact hl e me
  intro e me
  rcases List.mem_append.mp me with me | me
  · exact hf e (List.mem_of_mem_take me)
  · rcases List.mem_cons.mp me with rfl | me
    · exact hx
    · exact hf e (List.mem_of_mem_drop me)

/-- An inserted literal, as a tuple field, with the values of the literal with a value inserted. -/
theorem insert_leaf (ef : OptBase E V den K) {tag : String} (g : tag = "open" ∨ tag = "closed") {l : List Term}
    (hl : ∀ e ∈ l, E e) {x : Term} (hx : E x) (i : Nat) {r : Term}
    (run : Elixir.Module.Types.Descr.«tuple_insert_leaf/4» (.atom tag) (Term.list l) (.integer i) x = .ok r) :
    TField E r ∧ ∀ w, denTF E den r w = Bool.true ↔ Ins (InT den (tag == "closed") l) i (den x) w := by
  rcases insert_leaf_run g l i x with ⟨rfl, short, run'⟩ | ⟨fits, k, run', key⟩
  · rw [run'] at run
    cases run
    refine ⟨Or.inr Bdd.bot, fun w => ?_⟩
    rw [denTF_bot]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨w₁, y, w₂, -, len, -, h⟩
    have := InT.closed_length h
    simp at this; omega
  rw [run'] at run
  cases run
  have hl' := insL_els (i := i) (x := x) (tag := tag) ef hl hx
  refine ⟨tleaf_field g hl' key, fun w => ?_⟩
  rw [denTF_leaf ef g hl', vT_lit ef g hl']
  exact inT_insL ef.den_term l i x fits w

/-- `tuple_insert_leaves/4` inserts an element into the literals of a union of literals, and fails on other BDDs. -/
theorem insert_leaves (ef : OptBase E V den K) {x : Term} (hx : E x) (i : Nat) :
    ∀ (ok : Term → Prop) (r : Term), Bdd ok r → (∀ t, ok t → TupleLit E t) → ∀ (acc res : Term), TField E acc →
      Elixir.Module.Types.Descr.«tuple_insert_leaves/4» r (.integer i) x acc = .ok res →
      TField E res ∧ ∀ w, denTF E den res w = Bool.true ↔
        denTF E den acc w = Bool.true ∨ Ins (fun u => eval (valT E den u) r = Bool.true) i (den x) w := by
  refine Bdd.induction (P := fun ok r => (∀ t, ok t → TupleLit E t) → ∀ (acc res : Term), TField E acc →
      Elixir.Module.Types.Descr.«tuple_insert_leaves/4» r (.integer i) x acc = .ok res →
      TField E res ∧ ∀ w, denTF E den res w = Bool.true ↔
        denTF E den acc w = Bool.true ∨ Ins (fun u => eval (valT E den u) r = Bool.true) i (den x) w) ?_ ?_ ?_ ?_
  · intro ok _ acc res _ run
    simp [Elixir.Module.Types.Descr.«tuple_insert_leaves/4»] at run
  · intro ok _ acc res ha run
    simp only [Elixir.Module.Types.Descr.«tuple_insert_leaves/4», pure, Except.pure, Except.ok.injEq] at run
    subst run
    refine ⟨ha, fun w => ?_⟩
    simp [Ins]
  · intro ok k a b okl okLit acc res ha run
    obtain ⟨k', tag, l, e, g, hl⟩ := okLit _ okl
    rw [e] at run ⊢
    simp only [Elixir.Module.Types.Descr.«tuple_insert_leaves/4»] at run
    cases hr : Elixir.Module.Types.Descr.«tuple_insert_leaf/4» (.atom tag) (Term.list l) (.integer i) x with
    | error _ => simp [hr] at run
    | ok r =>
      rw [hr, Lynx.Except.ok_bind] at run
      obtain ⟨fr, sr⟩ := insert_leaf (den := den) ef g hl hx i hr
      obtain ⟨u, ru, tu, su, -⟩ := tuple_union_lh (den := den) fr ha
      rw [ru] at run
      cases run
      refine ⟨tu, fun w => ?_⟩
      rw [su, Bool.or_eq_true, sr, or_comm]
      refine or_congr Iff.rfl (ins_congr fun u => ?_)
      rw [eval_leaf, vT_lit ef g hl]
  · intro ok h lit c u d leaf okl hc hu hd ic iu idd okLit acc res ha run
    have okLit' : ∀ t, Above ok lit t → TupleLit E t := fun t ht => okLit t ht.1
    obtain ⟨k', tag, l, rfl, g, hl⟩ := okLit _ okl
    by_cases shape : c = .atom "bdd_top" ∧ d = .atom "bdd_bot"
    · obtain ⟨rfl, rfl⟩ := shape
      simp only [Elixir.Module.Types.Descr.«tuple_insert_leaves/4»] at run
      cases hr : Elixir.Module.Types.Descr.«tuple_insert_leaf/4» (.atom tag) (Term.list l) (.integer i) x with
      | error _ => simp [hr] at run
      | ok r =>
        rw [hr, Lynx.Except.ok_bind] at run
        obtain ⟨fr, sr⟩ := insert_leaf (den := den) ef g hl hx i hr
        obtain ⟨a, ra, ta, sa, -⟩ := tuple_union_lh (den := den) fr ha
        rw [ra, Lynx.Except.ok_bind] at run
        obtain ⟨tres, sres⟩ := iu okLit' a res ta run
        refine ⟨tres, fun w => ?_⟩
        rw [sres, sa, Bool.or_eq_true, sr]
        have ev : ∀ v : List V, eval (valT E den v) (.tuple #[.integer h, .tuple #[.integer k', .atom tag, Term.list l],
            .atom "bdd_top", u, .atom "bdd_bot"]) = Bool.true ↔
            InT den (tag == "closed") l v ∨ eval (valT E den v) u = Bool.true := fun v => by
          simp [eval, vT_lit ef g hl]
        rw [ins_congr ev, ins_or, or_assoc]
        exact or_left_comm
    · exfalso
      rw [Elixir.Module.Types.Descr.«tuple_insert_leaves/4».eq_def] at run
      split at run
      all_goals first
        | (rename_i heq; simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at heq; simp_all; done)
        | (simp_all; done)
        | skip

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Tuple types as unions of literals without negations. -/

/-- `dedup_contiguous/1` keeps elements of a list, and one equal to each of them. -/
theorem dedup_run : ∀ (n : Nat) (l : List Term), l.length ≤ n → ∃ l',
    Elixir.Module.Types.Descr.«dedup_contiguous/1» (Term.list l) = .ok (Term.list l') ∧ (∀ y ∈ l', y ∈ l) ∧
      ∀ x ∈ l, ∃ y ∈ l', compare (fuel x y) x y = .eq
  | _, [], _ => ⟨[], by rw [Elixir.Module.Types.Descr.«dedup_contiguous/1».eq_def]; rfl, by simp, by simp⟩
  | n, [x], _ => by
    refine ⟨[x], ?_, by simp, by simp [compare_self]⟩
    rw [Elixir.Module.Types.Descr.«dedup_contiguous/1».eq_def]
    simp only [Term.list]
    rw [Elixir.Module.Types.Descr.«dedup_contiguous/1».eq_def]
    rfl
  | 0, _ :: _ :: _, h => by simp at h
  | n + 1, x :: y :: rest, h => by
    by_cases same : compareExact (fuel y x) y x = .eq
    · obtain ⟨l', run, sub, cover⟩ := dedup_run n (x :: rest) (by simp at h ⊢; omega)
      refine ⟨l', ?_, fun z mz => ?_, fun z mz => ?_⟩
      · rw [Elixir.Module.Types.Descr.«dedup_contiguous/1».eq_def]
        simp only [Term.list] at run ⊢
        simp [Erlang.erlang.«=:=/2», same, run]
      · rcases List.mem_cons.mp (sub z mz) with rfl | mz'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mz')
      · rcases List.mem_cons.mp mz with rfl | mz
        · exact cover z List.mem_cons_self
        rcases List.mem_cons.mp mz with rfl | mz
        · obtain ⟨w, mw, cw⟩ := cover x List.mem_cons_self
          exact ⟨w, mw, Lynx.Term.compare_eq_trans (compare_eq_of_compareExact_eq _ _ same) cw⟩
        · exact cover z (List.mem_cons_of_mem _ mz)
    · obtain ⟨l', run, sub, cover⟩ := dedup_run n (y :: rest) (by simp at h ⊢; omega)
      refine ⟨x :: l', ?_, fun z mz => ?_, fun z mz => ?_⟩
      · rw [Elixir.Module.Types.Descr.«dedup_contiguous/1».eq_def]
        simp only [Term.list] at run ⊢
        simp [Erlang.erlang.«=:=/2», same, run]
      · rcases List.mem_cons.mp mz with rfl | mz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (sub z mz)
      · rcases List.mem_cons.mp mz with rfl | mz
        · exact ⟨z, List.mem_cons_self, compare_self z⟩
        · obtain ⟨w, mw, cw⟩ := cover z mz
          exact ⟨w, List.mem_cons_of_mem _ mw, cw⟩

/-- `lists:flatmap/2` with steps that return lists. -/
theorem flatmap1_lists {m : Nat} (f : Term) (h : Term → List Term) :
    ∀ l : List Term, (∀ x ∈ l, (D m).pure f #[x] = .ok (Term.list (h x))) →
      Erlang.lists.«flatmap_1/2» (D m) f (Term.list l) = .ok (Term.list (l.flatMap h)) := by
  intro l
  induction l with
  | nil => intro _; simp [Erlang.lists.«flatmap_1/2»]
  | cons x xs ih =>
    intro step
    have tail := ih (fun y my => step y (List.mem_cons_of_mem _ my))
    rw [Erlang.lists.«flatmap_1/2».eq_def]
    simp only at tail ⊢
    simp only [step x List.mem_cons_self, Lynx.Except.ok_bind, List.flatMap_cons]
    rcases hx : h x with _ | ⟨a, _ | ⟨b, r⟩⟩
    · simpa [Term.list] using tail
    · simp [Term.list, tail]
    · have := append_list (a :: b :: r) (xs.flatMap h)
      simp only [Term.list] at this
      simp [Term.list, tail, this]

theorem flatmap_lists {m : Nat} (mo nm : String) (caps : Array Term) (h : Term → List Term) (l : List Term)
    (step : ∀ x ∈ l, (D m).pure (.function false mo nm 1 caps) #[x] = .ok (Term.list (h x))) :
    Erlang.lists.«flatmap/2» (D m) (.function false mo nm 1 caps) (Term.list l) = .ok (Term.list (l.flatMap h)) := by
  have := flatmap1_lists (.function false mo nm 1 caps) h l step
  simp [Erlang.lists.«flatmap/2», Erlang.erlang.«is_function/2», this]

/-- Folds whose steps may fail, keeping a relation when they succeed. -/
theorem foldl1_ok {m : Nat} (f : Term) (R : List Term → Term → Prop) (l : List Term)
    (step : ∀ pre x a a', x ∈ l → R pre a → (D m).pure f #[x, a] = .ok a' → R (pre ++ [x]) a') :
    ∀ (rest pre : List Term) acc r, (∀ x ∈ rest, x ∈ l) → R pre acc →
      Erlang.lists.«foldl_1/3» (D m) f acc (Term.list rest) = .ok r → R (pre ++ rest) r := by
  intro rest
  induction rest with
  | nil =>
    intro pre acc r _ h run
    simp [Erlang.lists.«foldl_1/3», pure, Except.pure] at run
    subst run; simpa using h
  | cons x xs ih =>
    intro pre acc r sub h run
    rw [Erlang.lists.«foldl_1/3».eq_def] at run
    simp only at run ih
    cases hs : (D m).pure f #[x, acc] with
    | error _ => rw [hs] at run; cases run
    | ok a' =>
      rw [hs, Lynx.Except.ok_bind] at run
      have := ih (pre ++ [x]) a' r (fun y my => sub y (List.mem_cons_of_mem _ my))
        (step pre x acc a' (sub x List.mem_cons_self) h hs) run
      simpa using this

theorem foldl_ok {m : Nat} (mo nm : String) (caps : Array Term) (R : List Term → Term → Prop) (l : List Term)
    (step : ∀ pre x a a', x ∈ l → R pre a → (D m).pure (.function false mo nm 2 caps) #[x, a] = .ok a' → R (pre ++ [x]) a')
    (acc : Term) (h : R [] acc) (r : Term)
    (run : Erlang.lists.«foldl/3» (D m) (.function false mo nm 2 caps) acc (Term.list l) = .ok r) : R l r := by
  have := foldl1_ok (.function false mo nm 2 caps) R l step l [] acc r (fun _ h => h) h
  simp only [List.nil_append] at this
  apply this
  cases l with
  | nil => simpa [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», Term.list, Erlang.lists.«foldl_1/3»] using run
  | cons x xs =>
    rw [Erlang.lists.«foldl_1/3».eq_def]
    simp only [Term.list] at run ⊢
    simpa [Erlang.lists.«foldl/3», Lynx.Except.guard, Erlang.erlang.«is_function/2»] using run

section
variable {E : Term → Prop} {V : Type} {den : Term → V → Prop}

/-- Literals without negations or keys: a tag and element types. -/
def Piece (E : Term → Prop) (p : Term) : Prop :=
  ∃ (tag : String) (l : List Term), p = .tuple #[.atom tag, Term.list l] ∧ (tag = "open" ∨ tag = "closed") ∧ ∀ e ∈ l, E e

/-- Tuples of values in a literal without negations. -/
def PieceIn (den : Term → V → Prop) (p : Term) (w : List V) : Prop :=
  ∃ (tag : String) (l : List Term), p = .tuple #[.atom tag, Term.list l] ∧ InT den (tag == "closed") l w

theorem pieceIn_iff {tag : String} {l : List Term} {w : List V} :
    PieceIn den (.tuple #[.atom tag, Term.list l]) w ↔ InT den (tag == "closed") l w := by
  constructor
  · rintro ⟨tag', l', e, h⟩
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.atom.injEq, and_true] at e
    obtain ⟨rfl, e⟩ := e
    rwa [list_inj e]
  · intro h; exact ⟨tag, l, rfl, h⟩

/-- Literals without negations equal up to comparison hold the same tuples. -/
theorem pieceIn_congr {K : Nat} {Safe : List (Term × Term) → Prop} (sem : ElemSem E K V den Safe) {p q : Term}
    (hp : Piece E p) (hq : Piece E q) (c : compare (fuel p q) p q = .eq) {w : List V} (h : PieceIn den q w) : PieceIn den p w := by
  obtain ⟨t₁, l₁, rfl, -, h₁⟩ := hp
  obtain ⟨t₂, l₂, rfl, -, h₂⟩ := hq
  rw [compare_tuple] at c
  simp [List.compareLex] at c
  split at c <;> try cases c
  rename_i e₁
  split at c <;> try cases c
  rename_i e₂
  have t : t₁ = t₂ := by have := (compare_eq_atom (.atom t₁) t₂).mp e₁; simpa using this
  subst t
  rw [pieceIn_iff] at h ⊢
  exact list_compare_inT sem h₁ h₂ e₂ h

end

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- Tuples of values outside element types at some position of both. -/
def Differs (den : Term → V → Prop) : List Term → List V → Prop
  | n :: ns, y :: u => ¬den n y ∨ Differs den ns u
  | _, _ => False

/-- The tuples of a literal: long enough, nowhere outside its elements, and of its size when closed. -/
theorem inT_iff_differs {c : Bool} : ∀ (l : List Term) (w : List V),
    InT den c l w ↔ l.length ≤ w.length ∧ ¬Differs den l w ∧ (c = Bool.true → w.length = l.length)
  | [], [] => by simp [InT, Differs]
  | [], _ :: _ => by cases c <;> simp [InT, Differs]
  | _ :: _, [] => by simp [InT]
  | e :: l, y :: w => by
    have ih := inT_iff_differs (c := c) l w
    simp only [InT, Differs, List.length_cons, ih, not_or, Classical.not_not]
    constructor
    · rintro ⟨hy, a, b, c'⟩; exact ⟨by omega, ⟨hy, b⟩, fun h => by rw [c' h]⟩
    · rintro ⟨a, ⟨hy, b⟩, c'⟩; exact ⟨hy, by omega, b, fun h => by have := c' h; omega⟩

theorem inT_last {x : Term} : ∀ (A : List Term) (v : List V),
    InT den Bool.true (A ++ [x]) v ↔ ∃ v₁ y, v = v₁ ++ [y] ∧ InT den Bool.true A v₁ ∧ den x y := by
  intro A v
  rw [InT.mid]
  constructor
  · rintro ⟨v₁, y, v₂, rfl, h₁, hy, h₂⟩
    have : v₂ = [] := by cases v₂ <;> simp_all [InT]
    subst this
    exact ⟨v₁, y, rfl, h₁, hy⟩
  · rintro ⟨v₁, y, rfl, h₁, hy⟩
    exact ⟨v₁, y, [], rfl, h₁, hy, trivial⟩

/-- `zip_empty_intersection?/2` finds a position where two literals have disjoint elements. -/
theorem zip_empty_run (ef : OptBase E V den K) :
    ∀ (l₁ l₂ : List Term), (∀ e ∈ l₁, E e) → (∀ e ∈ l₂, E e) → ∃ b : Bool,
      (∀ m, K ≤ m → Elixir.Module.Types.Descr.«zip_empty_intersection?/2» (D m) (Term.list l₁) (Term.list l₂) =
        .ok (boolAtom b)) ∧
      (b = Bool.true → ∀ w, InT den Bool.false l₁ w → InT den Bool.false l₂ w → False)
  | [], l₂, _, _ => ⟨Bool.false, fun m _ => by simp [Elixir.Module.Types.Descr.«zip_empty_intersection?/2», boolAtom],
      by simp⟩
  | x :: l₁, [], _, _ => ⟨Bool.false, fun m _ => by
      simp [Elixir.Module.Types.Descr.«zip_empty_intersection?/2», boolAtom], by simp⟩
  | x :: l₁, y :: l₂, h₁, h₂ => by
    obtain ⟨c, hc, rc, sc⟩ := ef.inter (h₁ x List.mem_cons_self) (h₂ y List.mem_cons_self)
    obtain ⟨e, re, se⟩ := ef.empty_pub hc
    cases e
    · obtain ⟨b, rb, sb⟩ := zip_empty_run ef l₁ l₂ (fun e me => h₁ e (List.mem_cons_of_mem _ me))
        (fun e me => h₂ e (List.mem_cons_of_mem _ me))
      refine ⟨b, fun m hm => ?_, fun hb w i₁ i₂ => ?_⟩
      · have rb := rb m hm
        rw [Elixir.Module.Types.Descr.«zip_empty_intersection?/2».eq_def]
        simp only at rb ⊢
        simp [rc m hm, re m hm, rb, boolAtom]
      · cases w with
        | nil => exact i₁
        | cons z w => exact sb hb w i₁.2 i₂.2
    · refine ⟨Bool.true, fun m hm => ?_, fun _ w i₁ i₂ => ?_⟩
      · rw [Elixir.Module.Types.Descr.«zip_empty_intersection?/2».eq_def]
        simp [rc m hm, re m hm, boolAtom]
      · cases w with
        | nil => exact i₁
        | cons z w => exact se.mp rfl z ((sc z).mpr ⟨i₁.1, i₂.1⟩)

theorem content_nil (d : Dispatcher) (acc tag neg nl : Term) :
    Elixir.Module.Types.Descr.«tuple_elim_content/4» d acc tag .nil (.cons neg nl) =
      Elixir.Module.Types.Descr.«tuple_elim_content/4» d acc tag (Term.list [.atom "term"]) (.cons neg nl) := by
  rw [Elixir.Module.Types.Descr.«tuple_elim_content/4».eq_def]
  conv => rhs; rw [Elixir.Module.Types.Descr.«tuple_elim_content/4».eq_def]

/-- `tuple_elim_content/4` splits the tuples of a literal outside a negated one at the first position outside it. -/
theorem elim_content (ef : OptBase E V den K) {tag : String} (g : tag = "open" ∨ tag = "closed") :
    ∀ (nl acc l : List Term), (∀ e ∈ nl, E e) → (∀ e ∈ acc, E e) → (∀ e ∈ l, E e) →
      (tag = "closed" → nl.length ≤ l.length) →
      ∃ P, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«tuple_elim_content/4» (D m) (Term.list acc) (.atom tag) (Term.list l)
          (Term.list nl) = .ok (Term.list P)) ∧ (∀ p ∈ P, Piece E p) ∧
        ∀ w, (∃ p ∈ P, PieceIn den p w) ↔
          ∃ v₁ u, w = v₁ ++ u ∧ InT den Bool.true acc.reverse v₁ ∧ InT den (tag == "closed") l u ∧ Differs den nl u := by
  intro nl
  induction nl with
  | nil =>
    intro acc l _ _ _ _
    refine ⟨[], fun m _ => ?_, by simp, fun w => by simp [Differs]⟩
    rw [Elixir.Module.Types.Descr.«tuple_elim_content/4».eq_def]
    rfl
  | cons neg nl ih =>
    intro acc l hnl hacc hl fit
    have hneg := hnl neg List.mem_cons_self
    have hnl' : ∀ e ∈ nl, E e := fun e me => hnl e (List.mem_cons_of_mem _ me)
    -- The elements, with a top type past the end of open ones.
    obtain ⟨ty, rest, hty, hrest, run₀, same, fit'⟩ : ∃ ty rest, E ty ∧ (∀ e ∈ rest, E e) ∧
        (∀ m, Elixir.Module.Types.Descr.«tuple_elim_content/4» (D m) (Term.list acc) (.atom tag) (Term.list l)
          (Term.list (neg :: nl)) =
        Elixir.Module.Types.Descr.«tuple_elim_content/4» (D m) (Term.list acc) (.atom tag) (Term.list (ty :: rest))
          (Term.list (neg :: nl))) ∧
        (∀ u, (InT den (tag == "closed") l u ∧ Differs den (neg :: nl) u) ↔
          (InT den (tag == "closed") (ty :: rest) u ∧ Differs den (neg :: nl) u)) ∧
        (tag = "closed" → nl.length ≤ rest.length) := by
      cases l with
      | nil =>
        have op : tag = "open" := by
          rcases g with h | rfl
          · exact h
          · have := fit rfl; simp at this
        subst op
        refine ⟨.atom "term", [], ef.term, by simp, ?_, fun u => ?_, by simp⟩
        · intro m; simp only [Term.list]; exact content_nil _ _ _ _ _
        · cases u with
          | nil => simp [Differs]
          | cons y u => simp [InT, ef.den_term y, InT.open_nil]
      | cons ty rest =>
        exact ⟨ty, rest, hl ty List.mem_cons_self, fun e me => hl e (List.mem_cons_of_mem _ me), fun _ => rfl,
          fun _ => Iff.rfl,
          fun h => by have := fit h; simp at this; omega⟩
    obtain ⟨df, hdf, rdf, sdf⟩ := ef.diff hty hneg
    obtain ⟨mt, hmt, rmt, smt⟩ := ef.inter hty hneg
    obtain ⟨ed, red, sed⟩ := ef.empty_pub hdf
    obtain ⟨em, rem, sem⟩ := ef.empty_pub hmt
    -- The pieces whose first position outside the negated literal is this one.
    obtain ⟨H, rH, tH, sH⟩ : ∃ H : List Term, (ed = Bool.false ∧ H = [.tuple #[.atom tag, Term.list (acc.reverse ++ df :: rest)]] ∨
        ed = Bool.true ∧ H = []) ∧ (∀ p ∈ H, Piece E p) ∧
        ∀ w, (∃ p ∈ H, PieceIn den p w) ↔ InT den (tag == "closed") (acc.reverse ++ df :: rest) w := by
      cases ed
      · refine ⟨_, Or.inl ⟨rfl, rfl⟩, fun p mp => ?_, fun w => by simp [pieceIn_iff]⟩
        simp at mp; subst mp
        refine ⟨tag, _, rfl, g, fun e me => ?_⟩
        rcases List.mem_append.mp me with me | me
        · exact hacc e (List.mem_reverse.mp me)
        · rcases List.mem_cons.mp me with rfl | me
          · exact hdf
          · exact hrest e me
      · refine ⟨[], Or.inr ⟨rfl, rfl⟩, by simp, fun w => ?_⟩
        simp only [List.not_mem_nil, false_and, exists_false, false_iff]
        intro h
        obtain ⟨v₁, y, v₂, -, -, hy, -⟩ := (InT.mid _ _ _).mp h
        exact sed.mp rfl y hy
    -- The pieces whose first position outside the negated literal is a later one.
    obtain ⟨L, rL, tL, sL⟩ : ∃ L : List Term, (em = Bool.false ∧ (∀ m, K ≤ m →
          Elixir.Module.Types.Descr.«tuple_elim_content/4» (D m) (Term.list (mt :: acc)) (.atom tag) (Term.list rest)
            (Term.list nl) = .ok (Term.list L)) ∨ em = Bool.true ∧ L = []) ∧
        (∀ p ∈ L, Piece E p) ∧ ∀ w, (∃ p ∈ L, PieceIn den p w) ↔
          ∃ v₁ y v₂, w = v₁ ++ y :: v₂ ∧ InT den Bool.true acc.reverse v₁ ∧ den mt y ∧ InT den (tag == "closed") rest v₂ ∧
            Differs den nl v₂ := by
      cases em
      · obtain ⟨L, rL, tL, sL⟩ := ih (mt :: acc) rest hnl' (fun e me => by
          rcases List.mem_cons.mp me with rfl | me
          · exact hmt
          · exact hacc e me) hrest fit'
        refine ⟨L, Or.inl ⟨rfl, rL⟩, tL, fun w => ?_⟩
        rw [sL]
        simp only [List.reverse_cons]
        constructor
        · rintro ⟨v₁', u, rfl, h₁, h₂, h₃⟩
          obtain ⟨v₁, y, rfl, h₁, hy⟩ := (inT_last _ _).mp h₁
          exact ⟨v₁, y, u, by simp, h₁, hy, h₂, h₃⟩
        · rintro ⟨v₁, y, v₂, rfl, h₁, hy, h₂, h₃⟩
          exact ⟨v₁ ++ [y], v₂, by simp, (inT_last _ _).mpr ⟨v₁, y, rfl, h₁, hy⟩, h₂, h₃⟩
      · refine ⟨[], Or.inr ⟨rfl, rfl⟩, by simp, fun w => ?_⟩
        simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_exists, not_and]
        intro _ y _ _ _ hy
        exact absurd hy (sem.mp rfl y)
    refine ⟨H ++ L, fun m hm => ?_, fun p mp => ?_, fun w => ?_⟩
    · rw [run₀, Elixir.Module.Types.Descr.«tuple_elim_content/4».eq_def]
      simp only [Term.list]
      have red := red m hm
      have rem := rem m hm
      rcases rH with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases rL with ⟨rfl, rL⟩ | ⟨rfl, rfl⟩
      · have rL := rL m hm
        have rev := reverse_list acc (df :: rest)
        have app := append_list [.tuple #[.atom tag, Term.list (acc.reverse ++ df :: rest)]] L
        simp only [Term.list] at rL rev app
        simp [rdf m hm, rmt m hm, red, rem, Lynx.Term.isMember, boolAtom, rev, rL, app]
      · have rev := reverse_list acc (df :: rest)
        have app := append_list [.tuple #[.atom tag, Term.list (acc.reverse ++ df :: rest)]] []
        simp only [Term.list] at rev app
        simp [rdf m hm, rmt m hm, red, rem, Lynx.Term.isMember, boolAtom, rev, app]
      · have rL := rL m hm
        have app := append_list [] L
        simp only [Term.list] at rL app
        simp [rdf m hm, rmt m hm, red, rem, Lynx.Term.isMember, boolAtom, rL, app]
      · simp [rdf m hm, rmt m hm, red, rem, Lynx.Term.isMember, boolAtom, Erlang.erlang.«++/2»]
    · rcases List.mem_append.mp mp with mp | mp
      · exact tH p mp
      · exact tL p mp
    · have split : (∃ p ∈ H ++ L, PieceIn den p w) ↔ (∃ p ∈ H, PieceIn den p w) ∨ ∃ p ∈ L, PieceIn den p w := by
        simp only [List.mem_append, or_and_right, exists_or]
      rw [split, sH, sL, InT.mid]
      constructor
      · rintro (⟨v₁, y, v₂, rfl, h₁, hy, h₂⟩ | ⟨v₁, y, v₂, rfl, h₁, hy, h₂, h₃⟩)
        · obtain ⟨a, b⟩ := (sdf y).mp hy
          exact ⟨v₁, y :: v₂, rfl, h₁, ((same (y :: v₂)).mpr ⟨⟨a, h₂⟩, Or.inl b⟩).1, ((same (y :: v₂)).mpr ⟨⟨a, h₂⟩, Or.inl b⟩).2⟩
        · obtain ⟨a, b⟩ := (smt y).mp hy
          exact ⟨v₁, y :: v₂, rfl, h₁, ((same (y :: v₂)).mpr ⟨⟨a, h₂⟩, Or.inr h₃⟩).1, ((same (y :: v₂)).mpr ⟨⟨a, h₂⟩, Or.inr h₃⟩).2⟩
      · rintro ⟨v₁, u, rfl, h₁, h₂, h₃⟩
        have := (same u).mp ⟨h₂, h₃⟩
        cases u with
        | nil => exact this.2.elim
        | cons y v₂ =>
          obtain ⟨⟨a, b⟩, c⟩ := this
          by_cases hn : den neg y
          · rcases c with c | c
            · exact absurd hn c
            · exact Or.inr ⟨v₁, y, v₂, rfl, h₁, (smt y).mpr ⟨a, hn⟩, b, c⟩
          · exact Or.inl ⟨v₁, y, v₂, rfl, h₁, (sdf y).mpr ⟨a, hn⟩, b⟩
end

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- A closed literal of elements filled with top types up to a size. -/
def closedFill (l : List Term) (j : Nat) : Term :=
  .tuple #[.atom "closed", Term.list (l ++ List.replicate (j - l.length) (Term.atom "term"))]

theorem elim_sizes_run (l : List Term) (m : Nat) : ∀ (k i : Nat), m - i = k → l.length ≤ i → ∀ acc : List Term,
    Elixir.Module.Types.Descr.«tuple_elim_sizes/4» (.integer i) (.integer m) (Term.list l) (Term.list acc) =
      .ok (Term.list (((List.range' i (m - i)).map (closedFill l)).reverse ++ acc))
  | 0, i, hk, _, acc => by
    have : ¬(i : Int) < m := by omega
    rw [Elixir.Module.Types.Descr.«tuple_elim_sizes/4».eq_def]
    simp [Erlang.erlang.«</2», Int.compare_eq_lt, this, hk]
  | k + 1, i, hk, hl, acc => by
    have lt : (i : Int) < m := by omega
    have ih := elim_sizes_run l m k (i + 1) (by omega) (by omega) (closedFill l i :: acc)
    have range : List.range' i (m - i) = i :: List.range' (i + 1) (m - (i + 1)) := by
      rw [show m - i = (m - (i + 1)) + 1 by omega, List.range'_succ]
    rw [Elixir.Module.Types.Descr.«tuple_elim_sizes/4».eq_def]
    rw [show (((i + 1 : Nat) : Int)) = (i : Int) + 1 by omega] at ih
    simp only [Term.list, closedFill] at ih
    simp [Erlang.erlang.«</2», Int.compare_eq_lt, lt, fill_list l i hl, ih, range,
      closedFill]

theorem pieceIn_closedFill {l : List Term} {j : Nat} (hl : l.length ≤ j) (hterm : ∀ y, den (.atom "term") y)
    (w : List V) : PieceIn den (closedFill l j) w ↔ InT den Bool.false l w ∧ w.length = j := by
  rw [closedFill, pieceIn_iff]
  simp only [show ("closed" == "closed") = Bool.true from rfl]
  constructor
  · intro h
    obtain ⟨a, b⟩ := InT.fill h
    exact ⟨a, by omega⟩
  · rintro ⟨h, rfl⟩
    exact inT_fill_closed h hterm

theorem sizes_sem {l : List Term} {i m : Nat} (hl : l.length ≤ i) (hterm : ∀ y, den (.atom "term") y) (w : List V) :
    (∃ p ∈ ((List.range' i (m - i)).map (closedFill l)).reverse, PieceIn den p w) ↔
      InT den Bool.false l w ∧ i ≤ w.length ∧ w.length < m := by
  simp only [List.mem_reverse, List.mem_map, List.mem_range']
  constructor
  · rintro ⟨p, ⟨j, ⟨k, hk, rfl⟩, rfl⟩, hp⟩
    obtain ⟨a, b⟩ := (pieceIn_closedFill (by omega) hterm w).mp hp
    exact ⟨a, by omega, by omega⟩
  · rintro ⟨a, b, c⟩
    exact ⟨_, ⟨w.length, ⟨w.length - i, by omega, by omega⟩, rfl⟩,
      (pieceIn_closedFill (by omega) hterm w).mpr ⟨a, rfl⟩⟩

theorem sizes_piece (ef : OptBase E V den K) {l : List Term} (hl : ∀ e ∈ l, E e) {i m : Nat} :
    ∀ p ∈ ((List.range' i (m - i)).map (closedFill l)).reverse, Piece E p := by
  intro p mp
  simp only [List.mem_reverse, List.mem_map] at mp
  obtain ⟨j, -, rfl⟩ := mp
  refine ⟨"closed", _, rfl, Or.inr rfl, fun e me => ?_⟩
  rcases List.mem_append.mp me with me | me
  · exact hl e me
  · rw [List.eq_of_mem_replicate me]; exact ef.term

/-- `tuple_elim_size/5` gives the tuples of an open literal of sizes outside a negated literal. -/
theorem elim_size_open (ef : OptBase E V den K) {ntag : String} (ng : ntag = "open" ∨ ntag = "closed") {l : List Term}
    (hl : ∀ e ∈ l, E e) (m : Nat) (fit : ntag = "closed" → l.length ≤ m + 1) :
    ∃ P, Elixir.Module.Types.Descr.«tuple_elim_size/5» (.integer l.length) (.integer m) (.atom "open") (Term.list l)
        (.atom ntag) = .ok (Term.list P) ∧ (∀ p ∈ P, Piece E p) ∧
      ∀ w, (∃ p ∈ P, PieceIn den p w) ↔ InT den Bool.false l w ∧ (List.length w < m ∨ (ntag = "closed" ∧ m + 1 ≤ List.length w)) := by
  have sizes := elim_sizes_run l m (m - l.length) l.length rfl (Nat.le_refl _)
  rcases ng with rfl | rfl
  · refine ⟨((List.range' l.length (m - l.length)).map (closedFill l)).reverse ++ [], ?_, ?_, fun w => ?_⟩
    · have := sizes []
      simp [Elixir.Module.Types.Descr.«tuple_elim_size/5», Erlang.erlang.«==/2», Term.list] at this ⊢
      exact this
    · simpa using sizes_piece ef hl
    · rw [List.append_nil, sizes_sem (Nat.le_refl _) ef.den_term w]
      constructor
      · rintro ⟨a, -, c⟩; exact ⟨a, Or.inl c⟩
      · rintro ⟨a, c | ⟨h, -⟩⟩
        · exact ⟨a, a.length_le, c⟩
        · simp at h
  · have hf := fit rfl
    let top : Term := .tuple #[.atom "open", Term.list (l ++ List.replicate (m + 1 - l.length) (.atom "term"))]
    refine ⟨((List.range' l.length (m - l.length)).map (closedFill l)).reverse ++ [top], ?_, ?_, fun w => ?_⟩
    · have := sizes [top]
      have fl : Elixir.Module.Types.Descr.«tuple_fill/2» (Term.list l) (.integer ((m : Int) + 1)) =
          .ok (Term.list (l ++ List.replicate (m + 1 - l.length) (.atom "term"))) := by
        simpa using fill_list l (m + 1) hf
      simp [Elixir.Module.Types.Descr.«tuple_elim_size/5», Erlang.erlang.«==/2», fl] at this ⊢
      exact this
    · intro p mp
      rcases List.mem_append.mp mp with mp | mp
      · exact sizes_piece ef hl p mp
      · simp at mp; subst mp
        refine ⟨"open", _, rfl, Or.inl rfl, fun e me => ?_⟩
        rcases List.mem_append.mp me with me | me
        · exact hl e me
        · rw [List.eq_of_mem_replicate me]; exact ef.term
    · have split : (∃ p ∈ ((List.range' l.length (m - l.length)).map (closedFill l)).reverse ++ [top], PieceIn den p w) ↔
          (∃ p ∈ ((List.range' l.length (m - l.length)).map (closedFill l)).reverse, PieceIn den p w) ∨
            PieceIn den top w := by
        simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
      rw [split, sizes_sem (Nat.le_refl _) ef.den_term w, pieceIn_iff]
      simp only [show ("open" == "closed") = Bool.false from rfl, true_and]
      constructor
      · rintro (⟨a, -, c⟩ | h)
        · exact ⟨a, Or.inl c⟩
        · obtain ⟨a, b⟩ := InT.fill_open h
          exact ⟨a, Or.inr (by omega)⟩
      · rintro ⟨a, c | c⟩
        · exact Or.inl ⟨a, a.length_le, c⟩
        · exact Or.inr (inT_fill_open _ a (by omega) ef.den_term)

end

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

theorem orElse_bool (a : Bool) (x : Except Exception Term) :
    Lynx.Except.orElse (.ok (boolAtom a)) x = if a then .ok (.atom "true") else x := by
  cases a <;> rfl

theorem tag_closed {tag : String} (g : tag = "open" ∨ tag = "closed") :
    Erlang.erlang.«==/2» (.atom tag) (.atom "closed") = .ok (boolAtom (decide (tag = "closed"))) := by
  rcases g with rfl | rfl <;> simp [Erlang.erlang.«==/2», boolAtom]

/-- `tuple_eliminate_single_negation/3` gives literals holding the tuples of a literal outside a negated literal. -/
theorem elim_single (ef : OptBase E V den K) {tag ntag : String} (g : tag = "open" ∨ tag = "closed")
    (ng : ntag = "open" ∨ ntag = "closed") {l nl : List Term} (hl : ∀ e ∈ l, E e) (hnl : ∀ e ∈ nl, E e) :
    ∃ P, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«tuple_eliminate_single_negation/3» (D m) (.atom tag) (Term.list l)
        (.tuple #[.atom ntag, Term.list nl]) = .ok (Term.list P)) ∧ (∀ p ∈ P, Piece E p) ∧
      ∀ w, (∃ p ∈ P, PieceIn den p w) ↔ InT den (tag == "closed") l w ∧ ¬InT den (ntag == "closed") nl w := by
  obtain ⟨zb, rz, sz⟩ := zip_empty_run (den := den) ef l nl hl hnl
  have c₁ : Lynx.Except.andAlso (Erlang.erlang.«==/2» (.atom tag) (.atom "closed"))
      (Erlang.erlang.«</2» (.integer l.length) (.integer nl.length)) =
        .ok (boolAtom (decide (tag = "closed" ∧ l.length < nl.length))) := by
    rw [tag_closed g]
    by_cases h₁ : tag = "closed" <;> by_cases h₂ : l.length < nl.length <;>
      simp [Lynx.Except.andAlso, boolAtom, h₁, h₂, Erlang.erlang.«</2», Int.compare_eq_lt]
  have c₂ : Lynx.Except.andAlso (Erlang.erlang.«==/2» (.atom ntag) (.atom "closed"))
      (Erlang.erlang.«>/2» (.integer l.length) (.integer nl.length)) =
        .ok (boolAtom (decide (ntag = "closed" ∧ nl.length < l.length))) := by
    rw [tag_closed ng]
    by_cases h₁ : ntag = "closed" <;> by_cases h₂ : nl.length < l.length <;>
      simp [Lynx.Except.andAlso, boolAtom, h₁, h₂, Erlang.erlang.«>/2», Int.compare_eq_gt]
  have closedLen : ∀ {w : List V}, InT den (tag == "closed") l w → tag = "closed" → w.length = l.length := by
    intro w h c; subst c; exact h.closed_length
  by_cases cond : (tag = "closed" ∧ l.length < nl.length) ∨ (ntag = "closed" ∧ nl.length < l.length) ∨ zb = Bool.true
  · refine ⟨[.tuple #[.atom tag, Term.list l]], fun m hm => ?_, fun p mp => ?_, fun w => ?_⟩
    · simp only [Elixir.Module.Types.Descr.«tuple_eliminate_single_negation/3», length_list, Lynx.Except.ok_bind, c₁, c₂,
        orElse_bool, rz m hm]
      rcases cond with h | h | h
      · simp [h, boolAtom, Lynx.Term.isMember, Term.list]
      · by_cases h' : tag = "closed" ∧ l.length < nl.length
        · simp [h', boolAtom, Lynx.Term.isMember, Term.list]
        · simp [h, h', boolAtom, Lynx.Term.isMember, Term.list]
      · by_cases h' : tag = "closed" ∧ l.length < nl.length
        · simp [h', boolAtom, Lynx.Term.isMember, Term.list]
        by_cases h'' : ntag = "closed" ∧ nl.length < l.length
        · simp [h', h'', boolAtom, Lynx.Term.isMember, Term.list]
        · simp [h, h', h'', boolAtom, Lynx.Term.isMember, Term.list]
    · simp at mp; subst mp; exact ⟨tag, l, rfl, g, hl⟩
    · simp only [List.mem_singleton, exists_eq_left, pieceIn_iff]
      refine ⟨fun h => ⟨h, fun hn => ?_⟩, fun h => h.1⟩
      rcases cond with ⟨c, lt⟩ | ⟨c, lt⟩ | z
      · have := closedLen h c; have := hn.length_le; omega
      · subst c; have := hn.closed_length; have := h.length_le; omega
      · exact sz z w (InT.iff_open.mp h).1 (InT.iff_open.mp hn).1
  · simp only [not_or, not_and, Nat.not_lt, Bool.not_eq_true] at cond
    obtain ⟨n₁, n₂, rfl⟩ := cond
    -- The sizes outside the negated literal.
    obtain ⟨S, rS, tS, sS⟩ : ∃ S, Elixir.Module.Types.Descr.«tuple_elim_size/5» (.integer l.length) (.integer nl.length)
        (.atom tag) (Term.list l) (.atom ntag) = .ok (Term.list S) ∧ (∀ p ∈ S, Piece E p) ∧
        ∀ w, (∃ p ∈ S, PieceIn den p w) ↔ tag = "open" ∧ InT den Bool.false l w ∧
          (List.length w < nl.length ∨ (ntag = "closed" ∧ nl.length + 1 ≤ List.length w)) := by
      rcases g with rfl | rfl
      · obtain ⟨S, rS, tS, sS⟩ := elim_size_open (den := den) ef ng hl nl.length (fun h => by have := n₂ h; omega)
        exact ⟨S, rS, tS, fun w => by rw [sS]; simp⟩
      · exact ⟨[], by simp [Elixir.Module.Types.Descr.«tuple_elim_size/5», Term.list], by simp, by simp⟩
    obtain ⟨C, rC, tC, sC⟩ := elim_content (den := den) ef g nl [] l hnl (by simp) hl n₁
    refine ⟨S ++ C, fun m hm => ?_, fun p mp => ?_, fun w => ?_⟩
    · have app := append_list S C
      have d₁ : decide (tag = "closed" ∧ l.length < nl.length) = Bool.false := by
        simp only [decide_eq_false_iff_not, not_and, Nat.not_lt]; exact n₁
      have d₂ : decide (ntag = "closed" ∧ nl.length < l.length) = Bool.false := by
        simp only [decide_eq_false_iff_not, not_and, Nat.not_lt]; exact n₂
      simp only [Elixir.Module.Types.Descr.«tuple_eliminate_single_negation/3», length_list, Lynx.Except.ok_bind, c₁, c₂,
        d₁, d₂, orElse_bool, rz m hm]
      simp [boolAtom, Lynx.Term.isMember, rS, rC m hm, app]
    · rcases List.mem_append.mp mp with mp | mp
      · exact tS p mp
      · exact tC p mp
    · have split : (∃ p ∈ S ++ C, PieceIn den p w) ↔ (∃ p ∈ S, PieceIn den p w) ∨ ∃ p ∈ C, PieceIn den p w := by
        simp only [List.mem_append, or_and_right, exists_or]
      have content : (∃ p ∈ C, PieceIn den p w) ↔ InT den (tag == "closed") l w ∧ Differs den nl w := by
        rw [sC]
        constructor
        · rintro ⟨v₁, u, rfl, h₁, h₂, h₃⟩
          have : v₁ = [] := by cases v₁ <;> simp_all [InT]
          subst this; exact ⟨h₂, h₃⟩
        · rintro ⟨h₂, h₃⟩; exact ⟨[], w, rfl, trivial, h₂, h₃⟩
      rw [split, sS, content, inT_iff_differs nl w]
      constructor
      · rintro (⟨rfl, h, c⟩ | ⟨h, d⟩)
        · refine ⟨h, fun ⟨a, _, b⟩ => ?_⟩
          rcases c with c | ⟨rfl, c⟩
          · omega
          · have := b rfl; omega
        · exact ⟨h, fun hh => hh.2.1 d⟩
      · rintro ⟨h, hn⟩
        by_cases d : Differs den nl w
        · exact Or.inr ⟨h, d⟩
        · left
          have hn' : ¬(nl.length ≤ w.length ∧ ((ntag == "closed") = Bool.true → w.length = nl.length)) :=
            fun ⟨a, b⟩ => hn ⟨a, d, b⟩
          rcases g with rfl | rfl
          · refine ⟨rfl, h, ?_⟩
            by_cases lt : w.length < nl.length
            · exact Or.inl lt
            · rcases ng with rfl | rfl
              · exact absurd ⟨by omega, fun h => by simp at h⟩ hn'
              · exact Or.inr ⟨rfl, by
                  by_cases e : w.length = nl.length
                  · exact absurd ⟨by omega, fun _ => e⟩ hn'
                  · omega⟩
          · exfalso
            have len := closedLen h rfl
            have := n₁ rfl
            rcases ng with rfl | rfl
            · exact hn' ⟨by omega, fun h => by simp at h⟩
            · have := n₂ rfl; exact hn' ⟨by omega, fun _ => by omega⟩

end

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

theorem foldl1_rel_atU {K : Nat} (f : Term) (R : List Term → Term → Prop) (l : List Term)
    (step : ∀ pre x a, x ∈ l → R pre a → ∃ a', R (pre ++ [x]) a' ∧ ∀ m, K ≤ m → (D m).pure f #[x, a] = .ok a') :
    ∀ (rest pre : List Term) acc, (∀ x ∈ rest, x ∈ l) → R pre acc →
      ∃ r, R (pre ++ rest) r ∧ ∀ m, K ≤ m → Erlang.lists.«foldl_1/3» (D m) f acc (Term.list rest) = .ok r := by
  intro rest
  induction rest with
  | nil => intro pre acc _ h; exact ⟨acc, by simpa using h, fun m _ => by simp [Erlang.lists.«foldl_1/3»]⟩
  | cons x xs ih =>
    intro pre acc sub h
    obtain ⟨a', h', run⟩ := step pre x acc (sub x List.mem_cons_self) h
    obtain ⟨r, hr, rest⟩ := ih (pre ++ [x]) a' (fun y my => sub y (List.mem_cons_of_mem _ my)) h'
    refine ⟨r, by simpa using hr, fun m hm => ?_⟩
    have rest := rest m hm
    rw [Erlang.lists.«foldl_1/3».eq_def]
    simp only at rest ⊢
    simp only [run m hm, Lynx.Except.ok_bind]
    exact rest

/-- Folds whose steps keep a relation between the elements folded so far and the accumulator, with the same steps at
every call depth from `K`. -/
theorem foldl_rel_atU {K : Nat} (mo nm : String) (caps : Array Term) (R : List Term → Term → Prop) (l : List Term)
    (step : ∀ pre x a, x ∈ l → R pre a → ∃ a', R (pre ++ [x]) a' ∧
      ∀ m, K ≤ m → (D m).pure (.function false mo nm 2 caps) #[x, a] = .ok a') (acc : Term) (h : R [] acc) :
    ∃ r, R l r ∧ ∀ m, K ≤ m → Erlang.lists.«foldl/3» (D m) (.function false mo nm 2 caps) acc (Term.list l) = .ok r := by
  obtain ⟨r, hr, run⟩ := foldl1_rel_atU (.function false mo nm 2 caps) R l step l [] acc (fun _ h => h) h
  refine ⟨r, by simpa using hr, fun m hm => ?_⟩
  have run := run m hm
  cases l with
  | nil =>
    have e : acc = r := by simpa [Term.list, Erlang.lists.«foldl_1/3», pure, Except.pure] using run
    subst e
    simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  | cons x xs =>
    rw [Erlang.lists.«foldl_1/3».eq_def] at run
    simpa [Erlang.lists.«foldl/3», Lynx.Except.guard, Erlang.erlang.«is_function/2», Term.list] using run

/-- `tuple_eliminate_negations/3` gives literals holding the tuples of a line, the same at every call depth. -/
theorem elim_negs (ef : OptBase E V den K) {tag : String} (g : tag = "open" ∨ tag = "closed")
    {l : List Term} (hl : ∀ e ∈ l, E e) (negs : List Term) (lits : ∀ N ∈ negs, TupleLit E N) :
    ∃ P, (∀ n, K ≤ n → Elixir.Module.Types.Descr.«tuple_eliminate_negations/3» (D (n + 2)) (.atom tag) (Term.list l)
        (Term.list negs) = .ok (Term.list P)) ∧ (∀ p ∈ P, Piece E p) ∧
      ∀ w, (∃ p ∈ P, PieceIn den p w) ↔ InT den (tag == "closed") l w ∧ ∀ N ∈ negs, ¬LitSem den N w := by
  obtain ⟨r, ⟨P, rfl, tP, sP⟩, run⟩ := foldl_rel_atU (K := K + 2) "Elixir.Module.Types.Descr"
    "-tuple_eliminate_negations/3-fun-1-" #[]
    (fun pre a => ∃ P, a = Term.list P ∧ (∀ p ∈ P, Piece E p) ∧
      ∀ w, (∃ p ∈ P, PieceIn den p w) ↔ InT den (tag == "closed") l w ∧ ∀ N ∈ pre, ¬LitSem den N w) negs
    (fun pre x a mx ⟨A, ea, tA, sA⟩ => by
      subst ea
      obtain ⟨k, ntag, nl, rfl, ng, hnl⟩ := lits x mx
      have each : ∀ p ∈ A, ∃ Q, (∀ n, K ≤ n → Elixir.Module.Types.Descr.«-tuple_eliminate_negations/3-fun-0-/3» (D n)
          (Term.list nl) (.atom ntag) p = .ok (Term.list Q)) ∧ (∀ q ∈ Q, Piece E q) ∧
          ∀ w, (∃ q ∈ Q, PieceIn den q w) ↔ PieceIn den p w ∧ ¬InT den (ntag == "closed") nl w := by
        intro p mp
        obtain ⟨tag', l', rfl, g', hl'⟩ := tA p mp
        obtain ⟨Q, rQ, tQ, sQ⟩ := elim_single (den := den) ef g' ng hl' hnl
        refine ⟨Q, fun n hn => ?_, tQ, fun w => by rw [sQ, pieceIn_iff]⟩
        simpa [Elixir.Module.Types.Descr.«-tuple_eliminate_negations/3-fun-0-/3»] using rQ n hn
      classical
      let h : Term → List Term := fun p => if hp : p ∈ A then Classical.choose (each p hp) else []
      have hh : ∀ p ∈ A, (∀ n, K ≤ n → Elixir.Module.Types.Descr.«-tuple_eliminate_negations/3-fun-0-/3» (D n)
          (Term.list nl) (.atom ntag) p = .ok (Term.list (h p))) ∧ (∀ q ∈ h p, Piece E q) ∧
          ∀ w, (∃ q ∈ h p, PieceIn den q w) ↔ PieceIn den p w ∧ ¬InT den (ntag == "closed") nl w := by
        intro p mp
        simp only [h, dite_eq_left mp]
        exact Classical.choose_spec (each p mp)
      have fm : ∀ n, K ≤ n → Erlang.lists.«flatmap/2» (D (n + 1)) (.function false "Elixir.Module.Types.Descr"
          "-tuple_eliminate_negations/3-fun-0-" 1 #[Term.list nl, .atom ntag]) (Term.list A) =
          .ok (Term.list (A.flatMap h)) := fun n hn =>
        flatmap_lists (m := n + 1) "Elixir.Module.Types.Descr" "-tuple_eliminate_negations/3-fun-0-"
          #[Term.list nl, .atom ntag] h A (fun p mp => by
            rw [Erlang.program.«Elixir.Module.Types.Descr:-tuple_eliminate_negations/3-fun-0-/1».pure]
            exact (hh p mp).1 n hn)
      refine ⟨Term.list (A.flatMap h), ⟨A.flatMap h, rfl, fun q mq => ?_, fun w => ?_⟩, fun m hm => ?_⟩
      · obtain ⟨p, mp, mq⟩ := List.mem_flatMap.mp mq
        exact (hh p mp).2.1 q mq
      · have lit : LitSem den (.tuple #[.integer k, .atom ntag, Term.list nl]) w ↔ InT den (ntag == "closed") nl w :=
          ⟨lit_sem, fun h => ⟨k, ntag, nl, rfl, h⟩⟩
        constructor
        · rintro ⟨q, mq, hq⟩
          obtain ⟨p, mp, mq⟩ := List.mem_flatMap.mp mq
          obtain ⟨hp, hn⟩ := ((hh p mp).2.2 w).mp ⟨q, mq, hq⟩
          obtain ⟨a, b⟩ := (sA w).mp ⟨p, mp, hp⟩
          refine ⟨a, fun N mN => ?_⟩
          rcases List.mem_append.mp mN with mN | mN
          · exact b N mN
          · simp at mN; subst mN; rw [lit]; exact hn
        · rintro ⟨a, b⟩
          obtain ⟨p, mp, hp⟩ := (sA w).mpr ⟨a, fun N mN => b N (List.mem_append_left _ mN)⟩
          obtain ⟨q, mq, hq⟩ := ((hh p mp).2.2 w).mpr ⟨hp, fun hn => b _ (by simp) (lit.mpr hn)⟩
          exact ⟨q, List.mem_flatMap.mpr ⟨p, mp, mq⟩, hq⟩
      · obtain ⟨n, rfl, hn⟩ : ∃ n, m = n + 2 ∧ K ≤ n := ⟨m - 2, by omega, by omega⟩
        rw [Erlang.program.«Elixir.Module.Types.Descr:-tuple_eliminate_negations/3-fun-1-/2».pure]
        simpa [Elixir.Module.Types.Descr.«-tuple_eliminate_negations/3-fun-1-/2»] using fm n hn)
    (Term.list [.tuple #[.atom tag, Term.list l]])
    ⟨[.tuple #[.atom tag, Term.list l]], rfl, fun p mp => by simp at mp; subst mp; exact ⟨tag, l, rfl, g, hl⟩,
      fun w => by simp [pieceIn_iff]⟩
  exact ⟨P, fun n hn => by simpa [Elixir.Module.Types.Descr.«tuple_eliminate_negations/3»] using run (n + 2) (by omega),
    tP, sP⟩

/-- `tuple_bdd_to_dnf_no_negations/1` gives literals holding the tuples of a BDD, the same at every call depth. -/
theorem no_negsU (ef : OptBase E V den K) {r : Term} (wr : Bdd (TLit E) r) :
    ∃ P, (∀ n, K ≤ n → Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_no_negations/1» (D (n + 3)) r = .ok (Term.list P)) ∧
      (∀ p ∈ P, Piece E p) ∧ ∀ w, (∃ p ∈ P, PieceIn den p w) ↔ eval (valT E den w) r = Bool.true := by
  obtain ⟨all, run, tl', sl⟩ := dnf_tupleU (den := den) ef.opsU ef.msemZ wr (fun t h => h.1) []
    (.tuple #[.atom "open", .nil]) [] ⟨"open", [], rfl, Or.inl rfl, by simp⟩ (by simp)
  have each : ∀ L ∈ all, ∃ Q, (∀ n, K ≤ n → Elixir.Module.Types.Descr.«-tuple_bdd_to_dnf_no_negations/1-fun-0-/1»
      (D (n + 2)) L = .ok (Term.list Q)) ∧ (∀ q ∈ Q, Piece E q) ∧
      ∀ w, (∃ q ∈ Q, PieceIn den q w) ↔ InLine den L w := by
    intro L mL
    obtain ⟨tag, l, negs, rfl, g, hl, lits⟩ := tl' L mL
    obtain ⟨b, check, -, empty⟩ := elements_exact ef.opsU ef.msemZ rfl l hl
    cases b
    · obtain ⟨Q, rQ, tQ, sQ⟩ := elim_negs (den := den) ef g hl negs lits
      refine ⟨Q, fun n hn => ?_, tQ, fun w => by rw [sQ, inLine_iff]⟩
      simp [Elixir.Module.Types.Descr.«-tuple_bdd_to_dnf_no_negations/1-fun-0-/1», check (n + 2) (by omega), boolAtom,
        Lynx.Term.isMember, rQ n hn]
    · refine ⟨[], fun n _ => ?_, by simp, fun w => ?_⟩
      · simp [Elixir.Module.Types.Descr.«-tuple_bdd_to_dnf_no_negations/1-fun-0-/1», check (n + 2) (by omega), boolAtom,
          Lynx.Term.isMember, Term.list]
      · simp only [List.not_mem_nil, false_and, exists_false, false_iff]
        intro hv
        obtain ⟨hv, -⟩ := inLine_iff.mp hv
        obtain ⟨e, me, he⟩ := empty rfl
        obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem me
        obtain ⟨v₁, y, v₂, -, -, hy, -⟩ := (InT.mid l₁ e l₂).mp hv
        exact he y hy
  classical
  let h : Term → List Term := fun L => if hL : L ∈ all then Classical.choose (each L hL) else []
  have hh : ∀ L ∈ all, (∀ n, K ≤ n → Elixir.Module.Types.Descr.«-tuple_bdd_to_dnf_no_negations/1-fun-0-/1» (D (n + 2))
      L = .ok (Term.list (h L))) ∧ (∀ q ∈ h L, Piece E q) ∧ ∀ w, (∃ q ∈ h L, PieceIn den q w) ↔ InLine den L w := by
    intro L mL
    simp only [h, dite_eq_left mL]
    exact Classical.choose_spec (each L mL)
  have fm : ∀ n, K ≤ n → Erlang.lists.«flatmap/2» (D (n + 3)) (.function false "Elixir.Module.Types.Descr"
      "-tuple_bdd_to_dnf_no_negations/1-fun-0-" 1 #[]) (Term.list all) = .ok (Term.list (all.flatMap h)) := fun n hn =>
    flatmap_lists (m := n + 3) "Elixir.Module.Types.Descr" "-tuple_bdd_to_dnf_no_negations/1-fun-0-" #[] h all
      (fun L mL => by
        rw [Erlang.program.«Elixir.Module.Types.Descr:-tuple_bdd_to_dnf_no_negations/1-fun-0-/1».pure]
        exact (hh L mL).1 n hn)
  obtain ⟨P, rd, sub, cover⟩ := dedup_run _ (all.flatMap h) (Nat.le_refl _)
  have pieces : ∀ q ∈ all.flatMap h, Piece E q := fun q mq => by
    obtain ⟨L, mL, mq⟩ := List.mem_flatMap.mp mq
    exact (hh L mL).2.1 q mq
  refine ⟨P, fun n hn => ?_, fun p mp => pieces p (sub p mp), fun w => ?_⟩
  · have run' : Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6» (D (n + 3)) (.atom "tuple") .nil
        (.tuple #[.atom "open", .nil]) .nil r (.map []) = .ok (Term.list all) := by simpa using run (n + 3) (by omega)
    simp [Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_no_negations/1», run', fm n hn, rd]
  · have hp : InPos den (.tuple #[.atom "open", .nil]) w := ⟨"open", [], rfl, InT.open_nil w⟩
    rw [← (by simpa [hp] using sl w : (∃ L ∈ all, InLine den L w) ↔ eval (valT E den w) r = Bool.true)]
    constructor
    · rintro ⟨p, mp, hp⟩
      obtain ⟨L, mL, mq⟩ := List.mem_flatMap.mp (sub p mp)
      exact ⟨L, mL, ((hh L mL).2.2 w).mp ⟨p, mq, hp⟩⟩
    · rintro ⟨L, mL, hL⟩
      obtain ⟨q, mq, hq⟩ := ((hh L mL).2.2 w).mpr hL
      have mq' : q ∈ all.flatMap h := List.mem_flatMap.mpr ⟨L, mL, mq⟩
      obtain ⟨p, mp, c⟩ := cover q mq'
      exact ⟨p, mp, pieceIn_congr ef.msemZ (pieces p (sub p mp)) (pieces q mq') (Lynx.Term.compare_eq_symm c) hq⟩

/-- `tuple_bdd_to_dnf_no_negations/1` gives literals holding the tuples of a BDD. -/
theorem no_negs (ef : OptBase E V den K) {n : Nat} (hn : K ≤ n) {r : Term} (wr : Bdd (TLit E) r) :
    ∃ P, Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_no_negations/1» (D (n + 3)) r = .ok (Term.list P) ∧
      (∀ p ∈ P, Piece E p) ∧ ∀ w, (∃ p ∈ P, PieceIn den p w) ↔ eval (valT E den w) r = Bool.true :=
  let ⟨P, run, rest⟩ := no_negsU ef wr
  ⟨P, run n hn, rest⟩

end

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-- `tuple_bdd_positive?/1` answers a boolean on BDDs. -/
theorem positive_run : ∀ (ok : Term → Prop) (b : Term), Bdd ok b →
    ∃ q : Bool, Elixir.Module.Types.Descr.«tuple_bdd_positive?/1» b = .ok (boolAtom q) := by
  refine Bdd.induction (P := fun _ b => ∃ q : Bool, Elixir.Module.Types.Descr.«tuple_bdd_positive?/1» b = .ok (boolAtom q))
    ?_ ?_ ?_ ?_
  · intro _; exact ⟨Bool.false, by simp [Elixir.Module.Types.Descr.«tuple_bdd_positive?/1», boolAtom]⟩
  · intro _; exact ⟨Bool.true, by simp [Elixir.Module.Types.Descr.«tuple_bdd_positive?/1», boolAtom]⟩
  · intro _ k x y _; exact ⟨Bool.true, by simp [Elixir.Module.Types.Descr.«tuple_bdd_positive?/1», boolAtom]⟩
  · intro ok h lit c u d _ _ _ _ _ _ ⟨q, hq⟩ _
    by_cases shape : c = .atom "bdd_top" ∧ d = .atom "bdd_bot"
    · obtain ⟨rfl, rfl⟩ := shape
      exact ⟨q, by rw [Elixir.Module.Types.Descr.«tuple_bdd_positive?/1».eq_def]; simpa using hq⟩
    · refine ⟨Bool.false, ?_⟩
      rw [Elixir.Module.Types.Descr.«tuple_bdd_positive?/1».eq_def]
      split
      all_goals first
        | (rename_i heq; simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at heq; simp_all; done)
        | (simp_all [boolAtom]; done)
        | rfl

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

theorem ins_exists {P : List Term} {Q : Term → List V → Prop} {i : Nat} {R : V → Prop} {w : List V} :
    Ins (fun u => ∃ p ∈ P, Q p u) i R w ↔ ∃ p ∈ P, Ins (Q p) i R w := by
  constructor
  · rintro ⟨w₁, y, w₂, e, len, hy, p, mp, h⟩; exact ⟨p, mp, w₁, y, w₂, e, len, hy, h⟩
  · rintro ⟨p, mp, w₁, y, w₂, e, len, hy, h⟩; exact ⟨w₁, y, w₂, e, len, hy, p, mp, h⟩

/-- The fold of `tuple_insert_static/3` inserts an element into each literal and unites them. -/
theorem insert_pieces (ef : OptBase E V den K) {x : Term} (hx : E x) (i : Nat) (P : List Term) (tP : ∀ p ∈ P, Piece E p)
    {m : Nat} {res : Term}
    (run : Erlang.lists.«foldl/3» (D m) (.function false "Elixir.Module.Types.Descr" "-tuple_insert_static/3-fun-0-" 2
      #[.integer i, x]) (.atom "bdd_bot") (Term.list P) = .ok res) :
    TField E res ∧ ∀ w, denTF E den res w = Bool.true ↔ ∃ p ∈ P, Ins (PieceIn den p) i (den x) w := by
  refine foldl_ok (m := m) _ _ _ (fun pre a => TField E a ∧ ∀ w, denTF E den a w = Bool.true ↔
      ∃ p ∈ pre, Ins (PieceIn den p) i (den x) w) P (fun pre p a a' mp ⟨ta, sa⟩ step => ?_) _
    ⟨Or.inr Bdd.bot, fun w => by simp [denTF_bot]⟩ res run
  obtain ⟨tag, l, rfl, g, hl⟩ := tP p mp
  rw [Erlang.program.«Elixir.Module.Types.Descr:-tuple_insert_static/3-fun-0-/2».pure] at step
  simp only [Elixir.Module.Types.Descr.«-tuple_insert_static/3-fun-0-/4»] at step
  cases hr : Elixir.Module.Types.Descr.«tuple_insert_leaf/4» (.atom tag) (Term.list l) (.integer i) x with
  | error _ => simp [hr] at step
  | ok r =>
    rw [hr, Lynx.Except.ok_bind] at step
    obtain ⟨fr, sr⟩ := insert_leaf (den := den) ef g hl hx i hr
    obtain ⟨u, ru, tu, su, -⟩ := tuple_union_lh (den := den) fr ta
    rw [ru] at step
    cases step
    refine ⟨tu, fun w => ?_⟩
    rw [su, Bool.or_eq_true, sr, sa]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro (h | ⟨q, mq, hq⟩)
      · exact ⟨_, Or.inr rfl, (ins_congr fun u => pieceIn_iff).mpr h⟩
      · exact ⟨q, Or.inl mq, hq⟩
    · rintro ⟨q, mq | rfl, hq⟩
      · exact Or.inr ⟨q, mq, hq⟩
      · exact Or.inl ((ins_congr fun u => pieceIn_iff).mp hq)

/-- `tuple_insert_static/3` inserts an element into the tuple field of a map. -/
theorem insert_static (ef : OptBase E V den K) {n : Nat} (hn : K ≤ n) {X : List (Term × Term)} {b : Term}
    (hb : mapLookup X (.atom "tuple") = some b) (fb : TField E b) {x : Term} (hx : E x) (i : Nat) {res : Term}
    (run : Elixir.Module.Types.Descr.«tuple_insert_static/3» (D (n + 3)) (.map X) (.integer i) x = .ok res) :
    ∃ b', res = .map (mapPut (.atom "tuple") b' X) ∧ TField E b' ∧
      ∀ w, denTF E den b' w = Bool.true ↔ Ins (fun u => denTF E den b u = Bool.true) i (den x) w := by
  have upd : ∀ b', Erlang.maps.«update/3» (.atom "tuple") b' (.map X) = .ok (.map (mapPut (.atom "tuple") b' X)) := by
    intro b'
    have : (X.find? fun entry => decide (compareExact (fuel (.atom "tuple") entry.1) (.atom "tuple") entry.1 = .eq)).isSome := by
      have := congrArg Option.isSome hb
      simpa [mapLookup] using this
    simp [Erlang.maps.«update/3», this]
  -- The positive path, on any tuple field.
  have positive : ∀ (ok : Term → Prop), Bdd ok b → (∀ t, ok t → TupleLit E t) → (∀ w, denTF E den b w = eval (valT E den w) b) →
      ∀ r, Elixir.Module.Types.Descr.«tuple_insert_leaves/4» b (.integer i) x (.atom "bdd_bot") = .ok r →
      TField E r ∧ ∀ w, denTF E den r w = Bool.true ↔ Ins (fun u => denTF E den b u = Bool.true) i (den x) w := by
    intro ok wb okT same r hr
    obtain ⟨tr, sr⟩ := insert_leaves (den := den) ef hx i ok b wb okT (.atom "bdd_bot") r (Or.inr Bdd.bot) hr
    refine ⟨tr, fun w => ?_⟩
    rw [sr, denTF_bot]
    simp only [Bool.false_eq_true, false_or]
    exact ins_congr fun u => by rw [same u]
  rcases fb with ⟨k, rfl⟩ | wb
  · simp only [Elixir.Module.Types.Descr.«tuple_insert_static/3», getMapKeys_single, hb, Option.toList_some] at run
    simp [Elixir.Module.Types.Descr.«tuple_bdd_positive?/1», Lynx.Term.isMember, Lynx.Except.guard] at run
    cases hr : Elixir.Module.Types.Descr.«tuple_insert_leaves/4» (.tuple #[.integer k, .atom "open", .nil]) (.integer i) x
        (.atom "bdd_bot") with
    | error _ => simp [hr] at run
    | ok r =>
      simp [hr, Erlang.erlang.«is_map/1», upd] at run
      subst run
      have lit : TupleLit E (.tuple #[.integer k, .atom "open", .nil]) := ⟨k, "open", [], rfl, Or.inl rfl, by simp⟩
      obtain ⟨tr, sr⟩ := positive (TupleLit E) (Bdd.leaf_iff.mpr lit) (fun t h => h) (fun w => by
        rw [denTF_top, eval_leaf]
        have := (vT_lit (den := den) (v := w) ef (Or.inl rfl) (l := []) (k := k) (by simp)).mpr (InT.open_nil w)
        exact this.symm) r hr
      exact ⟨r, rfl, tr, sr⟩
  · obtain ⟨q, rq⟩ := positive_run _ b wb
    have hb' : Lynx.Term.getMapKeys [.atom "tuple"] (.map X) = [b] := by simp [getMapKeys_single, hb]
    cases q
    · obtain ⟨P, rP, tP, sP⟩ := no_negs (den := den) ef hn wb
      unfold Elixir.Module.Types.Descr.«tuple_insert_static/3» at run
      simp only [hb', rq, rP] at run
      simp [Lynx.Term.isMember, Lynx.Except.guard, boolAtom] at run
      cases hr : Erlang.lists.«foldl/3» (D (n + 3))
          (.function false "Elixir.Module.Types.Descr" "-tuple_insert_static/3-fun-0-" 2 #[.integer i, x]) (.atom "bdd_bot")
          (Term.list P) with
      | error _ => simp [hr] at run
      | ok r =>
        simp [hr, Erlang.erlang.«is_map/1», upd] at run
        subst run
        obtain ⟨tr, sr⟩ := insert_pieces (den := den) ef hx i P tP hr
        refine ⟨r, rfl, tr, fun w => ?_⟩
        rw [sr, ← ins_exists]
        exact ins_congr fun u => by rw [sP u, denTF_bdd wb]
    · unfold Elixir.Module.Types.Descr.«tuple_insert_static/3» at run
      simp only [hb', rq] at run
      simp [Lynx.Term.isMember, Lynx.Except.guard, boolAtom] at run
      cases hr : Elixir.Module.Types.Descr.«tuple_insert_leaves/4» b (.integer i) x (.atom "bdd_bot") with
      | error _ => simp [hr] at run
      | ok r =>
        simp [hr, Erlang.erlang.«is_map/1», upd] at run
        subst run
        obtain ⟨tr, sr⟩ := positive (TLit E) wb (fun t h => h.1.1) (fun w => denTF_bdd wb w) r hr
        exact ⟨r, rfl, tr, sr⟩

end

theorem lookup_put (X : List (Term × Term)) (b' : Term) (name : String) :
    mapLookup (mapPut (.atom "tuple") b' X) (.atom name) = if name = "tuple" then some b' else mapLookup X (.atom name) := by
  by_cases h : name = "tuple" <;> simp [h]

theorem descrC_put {Fn TF LF MF : Term → Prop} {X : List (Term × Term)} (sX : DescrC Fn TF LF MF X) {b' : Term}
    (tb : TF b') : DescrC Fn TF LF MF (mapPut (.atom "tuple") b' X) where
  keys q h := by
    by_cases e : compareExact (fuel q (.atom "tuple")) q (.atom "tuple") = .eq
    · exact ⟨"tuple", by simp [names], (compareExact_eq_atom _ _).mp e⟩
    · have : (mapLookup X q).isSome := by simpa [e] using h
      exact sX.keys q this
  fields name x h := by
    rw [lookup_put] at h
    split at h
    · rename_i e; subst e
      simp only [Option.some.injEq] at h; subst h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, tb⟩))))
    · exact sX.fields name x h

theorem size_map (d : Dispatcher) {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "tuple") = some b)
    (i : Term) : Elixir.Module.Types.Descr.«tuple_of_size_at_least_static?/2» d (.map X) i =
      Elixir.Module.Types.Descr.«tuple_of_size_at_least_static?/2» d (.map [(.atom "tuple", b)]) i := by
  unfold Elixir.Module.Types.Descr.«tuple_of_size_at_least_static?/2»
  simp only [getMapKeys_single, hb, Option.toList_some]
  simp [mapLookup]


end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-- `tuple_insert_at/3` checks static element types right away. -/
theorem insert_at_static (d : Dispatcher) (X : List (Term × Term)) (i : Nat) {x : Term}
    (sx : x = .atom "term" ∨ ∃ Z, x = .map Z ∧ mapLookup Z (.atom "dynamic") = none) :
    Elixir.Module.Types.Descr.«tuple_insert_at/3» d (.map X) (.integer i) x =
      Elixir.Module.Types.Descr.«tuple_insert_at_checked/3» d (.map X) (.integer i) x := by
  rcases sx with rfl | ⟨Z, rfl, sZ⟩
  · rw [Elixir.Module.Types.Descr.«tuple_insert_at/3».eq_def]
    simp [Lynx.Except.andAlso, Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2», Int.isGE_compare,
      Elixir.Module.Types.Descr.«unfolded_term/0», Erlang.maps.«take/2», mapLookup]
  · rw [Elixir.Module.Types.Descr.«tuple_insert_at/3».eq_def]
    simp [Lynx.Except.andAlso, Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2», Int.isGE_compare,
      Erlang.maps.«take/2», sZ]

theorem insert_at_neg (d : Dispatcher) (X : List (Term × Term)) (x : Term) {z : Int} (h : z < 0) :
    Elixir.Module.Types.Descr.«tuple_insert_at/3» d (.map X) (.integer z) x = .ok (.atom "badindex") := by
  have : ¬0 ≤ z := by omega
  rw [Elixir.Module.Types.Descr.«tuple_insert_at/3».eq_def]
  simp [Lynx.Except.andAlso, Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2», Int.isGE_compare, this]

theorem insert_at_term (d : Dispatcher) (i x : Term) :
    Elixir.Module.Types.Descr.«tuple_insert_at/3» d (.atom "term") i x = .ok (.atom "badtuple") := by
  rw [Elixir.Module.Types.Descr.«tuple_insert_at/3».eq_def]
  rfl


end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Deleting elements from tuple types: the remaining tuples of each line at an index. -/

section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- The tuples of a line without the element at an index. -/
def Proj (den : Term → V → Prop) (L : Term) (i : Nat) (w : List V) : Prop :=
  ∃ v₁ y v₂, w = v₁ ++ v₂ ∧ List.length v₁ = i ∧ InLine den L (v₁ ++ y :: v₂)

theorem split_at {i : Nat} {w : List V} (h : i ≤ w.length) : ∃ w₁ w₂, w = w₁ ++ w₂ ∧ List.length w₁ = i :=
  ⟨w.take i, w.drop i, by simp, by simp; omega⟩

end



end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Deleting and replacing elements of tuple types, and fetching from the results. -/

section
variable {V : Type}

/-- Lists split around an index are lists with the element at the index erased. -/
theorem split_erase {P : List V → Prop} {i : Nat} {w : List V} :
    (∃ v₁ y v₂, w = v₁ ++ v₂ ∧ List.length v₁ = i ∧ P (v₁ ++ y :: v₂)) ↔ ∃ x, P x ∧ i < List.length x ∧ w = x.eraseIdx i := by
  constructor
  · rintro ⟨v₁, y, v₂, rfl, rfl, h⟩
    refine ⟨_, h, by simp, ?_⟩
    rw [List.eraseIdx_append_of_length_le (Nat.le_refl _)]
    simp
  · rintro ⟨x, h, lx, rfl⟩
    refine ⟨x.take i, x[i], x.drop (i + 1), ?_, by simp; omega, by simpa using h⟩
    rw [List.eraseIdx_eq_take_drop_succ]

/-- Lists with a value inserted at an index. -/
theorem ins_insert {P : List V → Prop} {i : Nat} {Q : V → Prop} {w : List V} :
    Ins P i Q w ↔ ∃ x y, P x ∧ i ≤ List.length x ∧ Q y ∧ w = x.take i ++ y :: x.drop i := by
  constructor
  · rintro ⟨w₁, y, w₂, rfl, rfl, hy, h⟩
    exact ⟨_, y, h, by simp, hy, by simp⟩
  · rintro ⟨x, y, h, lx, hy, rfl⟩
    exact ⟨x.take i, y, x.drop i, rfl, by simp; omega, hy, by simpa using h⟩

theorem insert_length {x : List V} {i : Nat} (lx : i ≤ x.length) (y : V) :
    (x.take i ++ y :: x.drop i).length = x.length + 1 := by
  simp; omega

theorem insert_getElem {x : List V} {i : Nat} (lx : i ≤ x.length) (y : V) (o : Nat) :
    (x.take i ++ y :: x.drop i)[o]? = if o < i then x[o]? else if o = i then some y else x[o - 1]? := by
  have lt : (x.take i).length = i := by simp; omega
  split
  · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega)]
  · rw [List.getElem?_append_right (by omega), lt]
    split
    · subst_vars; simp
    · obtain ⟨k, hk⟩ : ∃ k, o - i = k + 1 := ⟨o - i - 1, by omega⟩
      rw [hk, List.getElem?_cons_succ, List.getElem?_drop]
      congr 1; omega

/-- Values at an index of lists, through lookups. -/
theorem split_getElem {P : List V → Prop} {i : Nat} {y : V} :
    (∃ v₁ v₂, List.length v₁ = i ∧ P (v₁ ++ y :: v₂)) ↔ ∃ w, P w ∧ w[i]? = some y := by
  constructor
  · rintro ⟨v₁, v₂, rfl, h⟩
    exact ⟨_, h, by simp⟩
  · rintro ⟨w, h, hy⟩
    obtain ⟨lw, e⟩ := List.getElem?_eq_some_iff.mp hy
    refine ⟨w.take i, w.drop (i + 1), by simp; omega, ?_⟩
    rw [← e, ← List.drop_eq_getElem_cons lw]
    simpa using h

/-- Inserting a value where an element was erased sets the element. -/
theorem erase_insert {x : List V} {i : Nat} (lx : i < x.length) (y : V) :
    (x.eraseIdx i).take i ++ y :: (x.eraseIdx i).drop i = x.set i y := by
  have le : i ≤ (x.eraseIdx i).length := by rw [List.length_eraseIdx]; split <;> omega
  apply List.ext_getElem?
  intro o
  rw [insert_getElem le, List.getElem?_set]
  by_cases hoi : o < i
  · simp only [hoi, ↓reduceIte, List.getElem?_eraseIdx_of_lt hoi, show i ≠ o by omega]
  · simp only [hoi, ↓reduceIte]
    by_cases e : o = i
    · subst e; simp [lx]
    · simp only [e, Ne.symm e, ↓reduceIte]
      rw [List.getElem?_eraseIdx_of_ge (show i ≤ o - 1 by omega)]
      congr 1; omega

end


section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- `tuple_insert_leaf/4` gives a tuple field on any literal. -/
theorem insert_leaf_ok (ef : OptBase E V den K) {tag : String} (g : tag = "open" ∨ tag = "closed") {l : List Term}
    (hl : ∀ e ∈ l, E e) {x : Term} (hx : E x) (i : Nat) :
    ∃ r, Elixir.Module.Types.Descr.«tuple_insert_leaf/4» (.atom tag) (Term.list l) (.integer i) x = .ok r ∧
      TField E r ∧ ∀ w, denTF E den r w = Bool.true ↔ Ins (InT den (tag == "closed") l) i (den x) w := by
  rcases insert_leaf_run g l i x with ⟨-, -, run⟩ | ⟨-, k, run, -⟩
  · exact ⟨_, run, insert_leaf ef g hl hx i run⟩
  · exact ⟨_, run, insert_leaf ef g hl hx i run⟩

/-- `tuple_insert_leaves/4` gives a type on the unions of literals `tuple_bdd_positive?/1` accepts. -/
theorem insert_leaves_ok (ef : OptBase E V den K) {x : Term} (hx : E x) (i : Nat) :
    ∀ (ok : Term → Prop) (r : Term), Bdd ok r → (∀ t, ok t → TupleLit E t) →
      Elixir.Module.Types.Descr.«tuple_bdd_positive?/1» r = .ok (boolAtom Bool.true) → ∀ acc, TField E acc →
      ∃ res, Elixir.Module.Types.Descr.«tuple_insert_leaves/4» r (.integer i) x acc = .ok res := by
  refine Bdd.induction (P := fun ok r => (∀ t, ok t → TupleLit E t) →
      Elixir.Module.Types.Descr.«tuple_bdd_positive?/1» r = .ok (boolAtom Bool.true) → ∀ acc, TField E acc →
      ∃ res, Elixir.Module.Types.Descr.«tuple_insert_leaves/4» r (.integer i) x acc = .ok res) ?_ ?_ ?_ ?_
  · intro ok _ pos acc _
    simp [Elixir.Module.Types.Descr.«tuple_bdd_positive?/1», boolAtom] at pos
  · intro ok _ _ acc _
    exact ⟨acc, by simp [Elixir.Module.Types.Descr.«tuple_insert_leaves/4», pure, Except.pure]⟩
  · intro ok k a b okl okLit _ acc ha
    obtain ⟨k', tag, l, e, g, hl⟩ := okLit _ okl
    rw [e]
    obtain ⟨r, rr, fr, -⟩ := insert_leaf_ok (den := den) ef g hl hx i
    obtain ⟨u, ru, -⟩ := tuple_union_lh (den := den) fr ha
    exact ⟨u, by simp [Elixir.Module.Types.Descr.«tuple_insert_leaves/4», rr, ru]⟩
  · intro ok h lit c u d leaf okl hc hu hd ic iu idd okLit pos acc ha
    have okLit' : ∀ t, Above ok lit t → TupleLit E t := fun t ht => okLit t ht.1
    obtain ⟨k', tag, l, rfl, g, hl⟩ := okLit _ okl
    by_cases shape : c = .atom "bdd_top" ∧ d = .atom "bdd_bot"
    · obtain ⟨rfl, rfl⟩ := shape
      rw [Elixir.Module.Types.Descr.«tuple_bdd_positive?/1».eq_def] at pos
      simp only at pos
      obtain ⟨r, rr, fr, -⟩ := insert_leaf_ok (den := den) ef g hl hx i
      obtain ⟨a, ra, ta, -⟩ := tuple_union_lh (den := den) fr ha
      obtain ⟨res, run⟩ := iu okLit' pos a ta
      exact ⟨res, by simp [Elixir.Module.Types.Descr.«tuple_insert_leaves/4», rr, ra, run]⟩
    · exfalso
      rw [Elixir.Module.Types.Descr.«tuple_bdd_positive?/1».eq_def] at pos
      split at pos
      all_goals first
        | (rename_i heq; simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at heq; simp_all [boolAtom]; done)
        | (simp_all [boolAtom]; done)
        | skip

/-- The fold of `tuple_insert_static/3` over literals without negations gives a type, the same at every call depth. -/
theorem insert_pieces_ok (ef : OptBase E V den K) {x : Term} (hx : E x) (i : Nat) (P : List Term)
    (tP : ∀ p ∈ P, Piece E p) :
    ∃ res, ∀ m, Erlang.lists.«foldl/3» (D m) (.function false "Elixir.Module.Types.Descr" "-tuple_insert_static/3-fun-0-" 2
      #[.integer i, x]) (.atom "bdd_bot") (Term.list P) = .ok res := by
  obtain ⟨r, -, run⟩ := foldl_rel_atU (K := 0) "Elixir.Module.Types.Descr" "-tuple_insert_static/3-fun-0-"
    #[.integer i, x] (fun _ a => TField E a) P (fun pre p a mp ta => by
      obtain ⟨tag, l, rfl, g, hl⟩ := tP p mp
      obtain ⟨r, rr, fr, -⟩ := insert_leaf_ok (den := den) ef g hl hx i
      obtain ⟨u, ru, tu, -⟩ := tuple_union_lh (den := den) fr ta
      refine ⟨u, tu, fun m _ => ?_⟩
      rw [Erlang.program.«Elixir.Module.Types.Descr:-tuple_insert_static/3-fun-0-/2».pure]
      simp [Elixir.Module.Types.Descr.«-tuple_insert_static/3-fun-0-/4», rr, ru])
    (.atom "bdd_bot") (Or.inr Bdd.bot)
  exact ⟨r, fun m => run m (Nat.zero_le _)⟩

/-- `tuple_insert_static/3` gives a type on any tuple field, the same at every call depth. -/
theorem insert_static_okU (ef : OptBase E V den K) {X : List (Term × Term)} {b : Term}
    (hb : mapLookup X (.atom "tuple") = some b) (fb : TField E b) {x : Term} (hx : E x) (i : Nat) :
    ∃ res, ∀ n, K ≤ n → Elixir.Module.Types.Descr.«tuple_insert_static/3» (D (n + 3)) (.map X) (.integer i) x =
      .ok res := by
  have upd : ∀ b', Erlang.maps.«update/3» (.atom "tuple") b' (.map X) = .ok (.map (mapPut (.atom "tuple") b' X)) := by
    intro b'
    have : (X.find? fun entry => decide (compareExact (fuel (.atom "tuple") entry.1) (.atom "tuple") entry.1 = .eq)).isSome := by
      have := congrArg Option.isSome hb
      simpa [mapLookup] using this
    simp [Erlang.maps.«update/3», this]
  have hb' : Lynx.Term.getMapKeys [.atom "tuple"] (.map X) = [b] := by simp [getMapKeys_single, hb]
  rcases fb with ⟨k, rfl⟩ | wb
  · have lit : TupleLit E (.tuple #[.integer k, .atom "open", .nil]) := ⟨k, "open", [], rfl, Or.inl rfl, by simp⟩
    obtain ⟨r, run⟩ := insert_leaves_ok (den := den) ef hx i (TupleLit E) _ (Bdd.leaf_iff.mpr lit) (fun t h => h)
      (by simp [Elixir.Module.Types.Descr.«tuple_bdd_positive?/1», boolAtom]) (.atom "bdd_bot") (Or.inr Bdd.bot)
    exact ⟨.map (mapPut (.atom "tuple") r X), fun n _ => by
      simp [Elixir.Module.Types.Descr.«tuple_insert_static/3», getMapKeys_single, hb,
        Elixir.Module.Types.Descr.«tuple_bdd_positive?/1», Lynx.Term.isMember, run,
        Erlang.erlang.«is_map/1», upd]⟩
  · obtain ⟨q, rq⟩ := positive_run _ b wb
    cases q
    · obtain ⟨P, rP, tP, -⟩ := no_negsU (den := den) ef wb
      obtain ⟨r, run⟩ := insert_pieces_ok (den := den) ef hx i P tP
      exact ⟨.map (mapPut (.atom "tuple") r X), fun n hn => by
        unfold Elixir.Module.Types.Descr.«tuple_insert_static/3»
        simp [hb', rq, rP n hn, Lynx.Term.isMember, boolAtom, run (n + 3), Erlang.erlang.«is_map/1», upd]⟩
    · obtain ⟨r, run⟩ := insert_leaves_ok (den := den) ef hx i _ b wb (fun t h => h.1.1) rq (.atom "bdd_bot")
        (Or.inr Bdd.bot)
      exact ⟨.map (mapPut (.atom "tuple") r X), fun n _ => by
        unfold Elixir.Module.Types.Descr.«tuple_insert_static/3»
        simp [hb', rq, Lynx.Term.isMember, boolAtom, run, Erlang.erlang.«is_map/1», upd]⟩

/-- `tuple_insert_static/3` gives a type on any tuple field. -/
theorem insert_static_ok (ef : OptBase E V den K) {n : Nat} (hn : K ≤ n) {X : List (Term × Term)} {b : Term}
    (hb : mapLookup X (.atom "tuple") = some b) (fb : TField E b) {x : Term} (hx : E x) (i : Nat) :
    ∃ res, Elixir.Module.Types.Descr.«tuple_insert_static/3» (D (n + 3)) (.map X) (.integer i) x = .ok res :=
  let ⟨res, run⟩ := insert_static_okU ef hb fb hx i
  ⟨res, run n hn⟩

end

section
variable {t : Term} {n : Nat}

/-- Values at an index of the tuples of a tuple type. -/
def El (t : Term) (n : Nat) (X : List (Term × Term)) (i : Nat) (y : (level t n).V) : Prop :=
  ∃ v₁ v₂, List.length v₁ = i ∧ TT t n X (v₁ ++ y :: v₂)

theorem replace_neg (d : Dispatcher) (a x : Term) {z : Int} (h : z < 0) :
    Elixir.Module.Types.Descr.«tuple_replace_at/3» d a (.integer z) x = .ok (.atom "badindex") := by
  have : ¬0 ≤ z := by omega
  simp [Elixir.Module.Types.Descr.«tuple_replace_at/3», Lynx.Except.andAlso, Erlang.erlang.«is_integer/1»,
    Erlang.erlang.«>=/2», Int.isGE_compare, this, pure, Except.pure]

theorem replace_term (d : Dispatcher) (i : Nat) (x : Term) :
    Elixir.Module.Types.Descr.«tuple_replace_at/3» d (.atom "term") (.integer i) x = .ok (.atom "badtuple") := by
  simp [Elixir.Module.Types.Descr.«tuple_replace_at/3», Lynx.Except.andAlso, Erlang.erlang.«is_integer/1»,
    Erlang.erlang.«>=/2», Int.isGE_compare, Elixir.Module.Types.Descr.«tuple_delete_at/2».eq_def,
    Lynx.Except.orElse, Erlang.erlang.«is_map/1», Erlang.erlang.«==/2», pure, Except.pure]

end

end Elixir.STTDescrProofsTest.Nest
