module

public import Erlang.program
public import RecDepth

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term

/-! Terms without floats: comparing them is comparing them exactly. -/

/-- Terms built from integers, atoms, lists, tuples, and maps, without floats (but in map keys, which compare exactly). -/
inductive FF : Term → Prop
  | integer (n : Int) : FF (.integer n)
  | atom (s : String) : FF (.atom s)
  | nil : FF .nil
  | cons {h t : Term} : FF h → FF t → FF (.cons h t)
  | tuple (es : Array Term) : (∀ x ∈ es, FF x) → FF (.tuple es)
  | map (es : List (Term × Term)) : (∀ e ∈ es, FF e.2) → FF (.map es)

theorem mapViewInsert_sub (c : Term → Term → Ordering) (e : Term × Term) :
    ∀ (xs : List (Term × Term)) (p : Term × Term), p ∈ Compare.mapViewInsert c e xs → p = e ∨ p ∈ xs
  | [], p, h => by simp [Compare.mapViewInsert] at h; exact Or.inl h
  | q :: xs, p, h => by
    simp only [Compare.mapViewInsert] at h
    split at h
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inl h
      · exact Or.inr h
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inr (h ▸ List.mem_cons_self)
      · rcases mapViewInsert_sub c e xs p h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)

theorem mapView_sub (c : Term → Term → Ordering) :
    ∀ (xs : List (Term × Term)) (p : Term × Term), p ∈ Compare.mapView c xs → p ∈ xs
  | [], p, h => by simp [Compare.mapView] at h
  | e :: xs, p, h => by
    simp only [Compare.mapView] at h
    rcases mapViewInsert_sub c e _ p h with h | h
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mapView_sub c xs p h)

theorem compareLex_eq_mono {c c' : Term → Term → Ordering} :
    ∀ {xs ys : List Term}, List.compareLex c xs ys = .eq →
      (∀ x ∈ xs, ∀ y ∈ ys, c x y = .eq → c' x y = .eq) → List.compareLex c' xs ys = .eq
  | [], [], _, _ => by simp [List.compareLex_nil_nil]
  | [], _ :: _, h, _ => by simp [List.compareLex_nil_cons] at h
  | _ :: _, [], h, _ => by simp [List.compareLex_cons_nil] at h
  | x :: xs, y :: ys, h, mono => by
    simp only [List.compareLex_cons_cons, Ordering.then_eq_eq] at h ⊢
    exact ⟨mono x List.mem_cons_self y List.mem_cons_self h.1,
      compareLex_eq_mono h.2 fun a ma b mb => mono a (List.mem_cons_of_mem _ ma) b (List.mem_cons_of_mem _ mb)⟩

theorem ratCompare_int_eq {a b : Int} (h : Compare.ratCompare (a : Rat) (b : Rat) = .eq) : a = b := by
  unfold Compare.ratCompare compareOfLessAndEq at h
  split at h
  · cases h
  · split at h
    · rename_i e; exact Rat.intCast_inj.mp e
    · cases h

/-- Comparing terms without floats is comparing them exactly. -/
theorem compare_ff (n : Nat) : ∀ {a b : Term}, FF a → FF b → compare n a b = .eq → compareExact n a b = .eq := by
  induction n with
  | zero => intro _ _ _ _ _; rfl
  | succ n ih =>
    intro a b fa fb h
    simp only [Lynx.Term.compare, Lynx.Term.compareExact] at h ⊢
    cases fa with
    | integer x =>
      cases fb <;> simp [Compare.compareStep] at h ⊢
      exact ratCompare_int_eq h
    | atom s => cases fb <;> simp [Compare.compareStep] at h ⊢; exact h
    | nil => cases fb <;> simp [Compare.compareStep] at h ⊢
    | cons fh ft =>
      cases fb with
      | cons gh gt =>
        simp only [Compare.compareStep, Ordering.then_eq_eq] at h ⊢
        exact ⟨ih fh gh h.1, ih ft gt h.2⟩
      | _ => simp [Compare.compareStep] at h
    | tuple es fes =>
      cases fb with
      | tuple es' fes' =>
        simp only [Compare.compareStep, Ordering.then_eq_eq] at h ⊢
        exact ⟨h.1, compareLex_eq_mono h.2 fun x mx y my e =>
          ih (fes x (by simpa using mx)) (fes' y (by simpa using my)) e⟩
      | _ => simp [Compare.compareStep] at h
    | map es fes =>
      cases fb with
      | map es' fes' =>
        simp only [Compare.compareStep, Compare.compareMapViews, compareLex, Compare.compareOn,
          Ordering.then_eq_eq] at h ⊢
        refine ⟨h.1, h.2.1, compareLex_eq_mono h.2.2 fun x mx y my e => ?_⟩
        obtain ⟨p, mp, rfl⟩ := List.mem_map.mp mx
        obtain ⟨q, mq, rfl⟩ := List.mem_map.mp my
        exact ih (fes p (mapView_sub _ _ p mp)) (fes' q (mapView_sub _ _ q mq)) e
      | _ => simp [Compare.compareStep] at h

/-- Canonical terms without floats that compare equal are equal. -/
theorem eq_of_compare_ff {a b : Term} (fa : FF a) (fb : FF b) (ca : Canonical a) (cb : Canonical b)
    (h : compare (fuel a b) a b = .eq) : a = b :=
  eq_of_canonical ca cb (compare_ff _ fa fb h)

theorem ff_list : ∀ {l : List Term}, (∀ a ∈ l, FF a) → FF (Term.list l)
  | [], _ => FF.nil
  | a :: _l, h => FF.cons (h a List.mem_cons_self) (ff_list fun x mx => h x (List.mem_cons_of_mem _ mx))

theorem ff_tuple {l : List Term} (h : ∀ a ∈ l, FF a) : FF (.tuple ⟨l⟩) := FF.tuple _ fun x mx => h x (by simpa using mx)

theorem lookup_sorted : ∀ {X : List (Term × Term)}, X.Pairwise (fun a b => compareExact (fuel a.1 b.1) a.1 b.1 = .lt) →
    ∀ {p : Term × Term}, p ∈ X → mapLookup X p.1 = some p.2
  | [], _, _, hp => by cases hp
  | q :: rest, sorted, p, hp => by
    rw [List.pairwise_cons] at sorted
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [mapLookup]
    · have lt := sorted.1 p hp
      have ne : compareExact (fuel p.1 q.1) p.1 q.1 ≠ .eq := by
        rw [compareExact_gt_iff_lt.mpr lt]; simp
      have := lookup_sorted sorted.2 hp
      simp only [mapLookup, List.find?_cons, equalExact_eq_decide, ne, decide_false] at this ⊢
      exact this

/-- The bindings of a canonical map are its enumerated bindings. -/
theorem canon_mem_entries {X : List (Term × Term)} (c : Canonical (.map X)) {p : Term × Term} (hp : p ∈ X) :
    p ∈ mapEntries X := by
  have sorted : X.Pairwise (fun a b => compareExact (fuel a.1 b.1) a.1 b.1 = .lt) := by cases c; assumption
  obtain ⟨r, mr, e, v⟩ := lookup_found _ _ _ (by rw [mapLookup_mapEntries]; exact lookup_sorted sorted hp)
  have cr := (canon_map c r (mem_of_mem_mapEntries mr)).1
  have cp := (canon_map c p hp).1
  have : p.1 = r.1 := eq_of_canonical cp cr e
  obtain ⟨p1, p2⟩ := p
  obtain ⟨r1, r2⟩ := r
  simp only at this v
  subst this v
  exact mr

/-- Valid types hold no floats. -/
theorem valid_ff {d : Term} (cd : Canonical d) (h : «valid?/1» d = .ok Term.true) : FF d := by
  obtain ⟨X, rfl, v⟩ := valid_map d h
  refine FF.map _ fun p mp => ?_
  have look := mapLookup_of_mem_mapEntries (canon_mem_entries cd mp)
  rcases v.keys p.1 (by rw [look]; rfl) with k | k
  · obtain ⟨b, e, -⟩ := v.bitmap p.2 (k ▸ look)
    rw [e]; exact FF.integer _
  · obtain ⟨pos, S, e, set⟩ := v.atom p.2 (k ▸ look)
    rw [e]
    have cS : Canonical (.map S) := by
      have := (canon_map cd p mp).2
      rw [e] at this
      exact canon_tuple this _ (by simp)
    refine ff_tuple fun a ma => ?_
    simp at ma
    rcases ma with rfl | rfl
    · exact FF.atom _
    · refine FF.map _ fun q mq => ?_
      simp only [Lynx.Sets.elements?] at set
      split at set
      · rename_i all
        have := List.all_eq_true.mp all q (canon_mem_entries cS mq)
        revert this
        cases q.2 <;> simp
        exact FF.nil
      · cases set

theorem Syn.mono {Nm : Term → Prop} {A A' : List Term} {F : Prop} {b : Bool} {x : Term} (h : Syn Nm A F b x)
    (sub : ∀ a ∈ A, a ∈ A') : Syn Nm A' F b x := by
  induction h with
  | leaf arg e => exact .leaf arg e
  | var arg n => exact .var arg n
  | or arg _ _ il ir => exact .or arg il ir
  | and arg _ _ il ir => exact .and arg il ir
  | diff arg _ _ il ir => exact .diff arg il ir
  | not arg _ ih => exact .not arg ih
  | list arg mx _ ih => exact .list arg (sub _ mx) ih
  | nel arg mx _ ih => exact .nel arg (sub _ mx) ih
  | nelt arg mx my _ _ ix iy => exact .nelt arg (sub _ mx) (sub _ my) ix iy
  | tuple arg ml _ ih => exact .tuple arg (fun a m => sub _ (ml a m)) ih
  | otuple arg ml _ ih => exact .otuple arg (fun a m => sub _ (ml a m)) ih
  | fn arg f ml _ mr _ ih ir => exact .fn arg f (fun a m => sub _ (ml a m)) ih (sub _ mr) ir

/-! What `recursive_node?/1` checks. -/

section
variable {S : List (Term × Term)}

/-- Constructor arguments of the equations `S`, closed under their own arguments, without floats. -/
def ArgsCl (S : List (Term × Term)) (A : List Term) : Prop :=
  ∀ a ∈ A, FF a ∧ Canonical a ∧ Syn (VarOf S) A False Bool.true a

theorem argsCl_mono {A A' : List Term} (h : ArgsCl S A) (sub : ∀ a ∈ A, a ∈ A') :
    ∀ a ∈ A, FF a ∧ Canonical a ∧ Syn (VarOf S) A' False Bool.true a :=
  fun a ma => let ⟨f, c, s⟩ := h a ma; ⟨f, c, s.mono sub⟩

theorem argsCl_nil : ArgsCl S [] := fun _ m => by cases m

theorem argsCl_append {A B : List Term} (ha : ArgsCl S A) (hb : ArgsCl S B) : ArgsCl S (A ++ B) := by
  intro a ma
  rcases List.mem_append.mp ma with ma | mb
  · exact argsCl_mono ha (fun x m => List.mem_append_left _ m) a ma
  · exact argsCl_mono hb (fun x m => List.mem_append_right _ m) a mb

/-- What `equation?/2` checks of an equation of `S`: no floats, and the syntax of equations over constructor
arguments closed under their own arguments. -/
def EqOk (S : List (Term × Term)) (x : Term) : Prop :=
  FF x ∧ ∃ A, ArgsCl S A ∧ ∀ b, Syn (VarOf S) A False b x

/-- A checked argument and its own arguments. -/
theorem eqOk_arg {x : Term} (cx : Canonical x) (h : EqOk S x) :
    ∃ A, ArgsCl S A ∧ x ∈ A ∧ Syn (VarOf S) A False Bool.true x := by
  obtain ⟨fx, A, cl, syn⟩ := h
  have sub : ∀ a ∈ A, a ∈ x :: A := fun a m => List.mem_cons_of_mem _ m
  refine ⟨x :: A, fun a ma => ?_, List.mem_cons_self, (syn _).mono sub⟩
  rcases List.mem_cons.mp ma with rfl | ma
  · exact ⟨fx, cx, (syn _).mono sub⟩
  · exact argsCl_mono cl sub a ma

theorem eqOk_args : ∀ {l : List Term}, (∀ a ∈ l, Canonical a ∧ EqOk S a) →
    ∃ A, ArgsCl S A ∧ ∀ a ∈ l, a ∈ A ∧ Syn (VarOf S) A False Bool.true a
  | [], _ => ⟨[], argsCl_nil, fun _ m => by cases m⟩
  | x :: l, h => by
    obtain ⟨A, cl, mx, sx⟩ := eqOk_arg (h x List.mem_cons_self).1 (h x List.mem_cons_self).2
    obtain ⟨B, clB, hl⟩ := eqOk_args fun a ma => h a (List.mem_cons_of_mem _ ma)
    refine ⟨A ++ B, argsCl_append cl clB, fun a ma => ?_⟩
    rcases List.mem_cons.mp ma with rfl | ma
    · exact ⟨List.mem_append_left _ mx, sx.mono fun _ m => List.mem_append_left _ m⟩
    · exact ⟨List.mem_append_right _ (hl a ma).1, (hl a ma).2.mono fun _ m => List.mem_append_right _ m⟩

theorem is_map_key_true {q : Term} (h : Erlang.erlang.«is_map_key/2» q (.map S) = .ok Term.true) : VarOf S q := by
  unfold Erlang.erlang.«is_map_key/2» at h
  simp only [VarOf]
  simp [equalExact_eq_decide, Term.true, Term.false] at h
  obtain ⟨a, ⟨x, mx⟩, e⟩ := h
  exact (mapLookup_isSome S q).mpr ⟨(a, x), mx, e⟩

theorem sizeOf_lt_tuple2 (a b : Term) : sizeOf b < sizeOf (Term.tuple ⟨[a, b]⟩) := by
  simp only [Term.tuple.sizeOf_spec, Array.mk.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega

theorem sizeOf_lt_tuple3 (a b c : Term) :
    sizeOf b < sizeOf (Term.tuple ⟨[a, b, c]⟩) ∧ sizeOf c < sizeOf (Term.tuple ⟨[a, b, c]⟩) := by
  simp only [Term.tuple.sizeOf_spec, Array.mk.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega

theorem sizeOf_lt_list : ∀ {l : List Term} {a : Term}, a ∈ l → sizeOf a < sizeOf (Term.list l)
  | x :: l, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp only [Term.list, Term.cons.sizeOf_spec]; omega
    · have := sizeOf_lt_list h
      simp only [Term.list, Term.cons.sizeOf_spec] at this ⊢; omega

/-- What `equation_list?/2` checks: a list of checked equations. -/
theorem equation_list_spec : ∀ (ts : Term), «equation_list?/2» ts (.map S) = .ok Term.true →
    ∃ l, ts = Term.list l ∧ ∀ a ∈ l, «equation?/2» a (.map S) = .ok Term.true
  | ts, h => by
    rw [«equation_list?/2».eq_def] at h
    split at h
    · rename_i a rest
      simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
      obtain ⟨l, rfl, hl⟩ := equation_list_spec rest h.2
      refine ⟨a :: l, rfl, fun x mx => ?_⟩
      rcases List.mem_cons.mp mx with rfl | mx
      · exact h.1
      · exact hl x mx
    · exact ⟨[], rfl, by simp⟩
    · simp [Term.true] at h

theorem eqOk_tuple {x : Term} {l : List Term} (cx : Canonical x) (tag : String) (e : x = .tuple ⟨[.atom tag, Term.list l]⟩)
    (each : ∀ a ∈ l, EqOk S a)
    (mk : ∀ {A : List Term} {b : Bool}, (∀ a ∈ l, a ∈ A) → (∀ a ∈ l, Syn (VarOf S) A False Bool.true a) →
      Syn (VarOf S) A False b x) : EqOk S x := by
  subst e
  have cl : ∀ a ∈ l, Canonical a := canon_list (canon_tuple cx _ (by simp))
  obtain ⟨A, clA, hA⟩ := eqOk_args fun a ma => ⟨cl a ma, each a ma⟩
  exact ⟨ff_tuple (by simp [FF.atom _, ff_list fun a ma => (each a ma).1]), A, clA,
    fun b => mk (fun a ma => (hA a ma).1) (fun a ma => (hA a ma).2)⟩

/-- What `equation?/2` checks of a canonical equation of `S`. -/
theorem equation_spec : ∀ (n : Nat) (x : Term), sizeOf x ≤ n → Canonical x →
    «equation?/2» x (.map S) = .ok Term.true → EqOk S x
  | n, x, hs, cx, h => by
    have bin : ∀ (l r : Term) (tag : String),
        (∀ {A : List Term} {b : Bool}, Syn (VarOf S) A False Bool.false l → Syn (VarOf S) A False Bool.false r →
          Syn (VarOf S) A False b x) →
        x = .tuple ⟨[.atom tag, l, r]⟩ →
        Lynx.Except.andAlso («equation?/2» l (.map S)) («equation?/2» r (.map S)) true = .ok Term.true → EqOk S x := by
      intro l r tag mk e hh
      subst e
      obtain ⟨sl, sr⟩ := sizeOf_lt_tuple3 (.atom tag) l r
      have cl := canon_tuple cx l (by simp)
      have cr := canon_tuple cx r (by simp)
      simp only [Term.true, Lynx.Except.andAlso_eq_true] at hh
      obtain ⟨fl, A, clA, syl⟩ := equation_spec (n - 1) l (by omega) cl hh.1
      obtain ⟨fr, B, clB, syr⟩ := equation_spec (n - 1) r (by omega) cr hh.2
      refine ⟨ff_tuple (by simp [FF.atom _, fl, fr]), A ++ B, argsCl_append clA clB, fun b => mk ?_ ?_⟩
      · exact (syl _).mono fun _ m => List.mem_append_left _ m
      · exact (syr _).mono fun _ m => List.mem_append_right _ m
    have one : ∀ (y : Term) (tag : String),
        (∀ {A : List Term} {b : Bool}, y ∈ A → Syn (VarOf S) A False Bool.true y → Syn (VarOf S) A False b x) →
        x = .tuple ⟨[.atom tag, y]⟩ → «equation?/2» y (.map S) = .ok Term.true → EqOk S x := by
      intro y tag mk e hh
      subst e
      have sy := sizeOf_lt_tuple2 (.atom tag) y
      have cy := canon_tuple cx y (by simp)
      have ey := equation_spec (n - 1) y (by omega) cy hh
      obtain ⟨A, cl, my, syy⟩ := eqOk_arg cy ey
      exact ⟨ff_tuple (by simp [FF.atom _, ey.1]), A, cl, fun b => mk my syy⟩
    have tup : ∀ (ts : Term) (tag : String),
        (∀ {l : List Term} {A : List Term} {b : Bool}, ts = Term.list l → (∀ a ∈ l, a ∈ A) →
          (∀ a ∈ l, Syn (VarOf S) A False Bool.true a) → Syn (VarOf S) A False b x) →
        x = .tuple ⟨[.atom tag, ts]⟩ → «equation_list?/2» ts (.map S) = .ok Term.true → EqOk S x := by
      intro ts tag mk e hh
      subst e
      have st := sizeOf_lt_tuple2 (.atom tag) ts
      obtain ⟨l, rfl, hl⟩ := equation_list_spec ts hh
      have cl : ∀ a ∈ l, Canonical a := canon_list (canon_tuple cx _ (by simp))
      exact eqOk_tuple cx tag rfl (fun a ma => equation_spec (n - 1) a (by have := sizeOf_lt_list ma; omega) (cl a ma)
        (hl a ma)) (fun m s => mk rfl m s)
    rw [«equation?/2».eq_def] at h
    split at h
    · exact ⟨FF.atom _, [], argsCl_nil, fun b => .leaf b (Or.inl rfl)⟩
    · rename_i name
      simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
      cases name <;> simp [Erlang.erlang.«is_atom/1», Term.true, Term.false] at h
      exact ⟨ff_tuple (by simp [FF.atom _]), [], argsCl_nil, fun b => .var b (is_map_key_true h)⟩
    · rename_i l r; exact bin l r "or" (fun hl hr => .or _ hl hr) rfl h
    · rename_i l r; exact bin l r "and" (fun hl hr => .and _ hl hr) rfl h
    · rename_i l r; exact bin l r "diff" (fun hl hr => .diff _ hl hr) rfl h
    · rename_i y
      have sy := sizeOf_lt_tuple2 (.atom "not") y
      obtain ⟨fy, A, cl, syn⟩ := equation_spec (n - 1) y (by omega) (canon_tuple cx y (by simp)) h
      exact ⟨ff_tuple (by simp [FF.atom _, fy]), A, cl, fun b => .not b (syn _)⟩
    · rename_i y; exact one y "list" (fun m s => .list _ m s) rfl h
    · rename_i y; exact one y "non_empty_list" (fun m s => .nel _ m s) rfl h
    · rename_i y z
      obtain ⟨sy, sz⟩ := sizeOf_lt_tuple3 (.atom "non_empty_list") y z
      simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
      have cy := canon_tuple cx y (by simp)
      have cz := canon_tuple cx z (by simp)
      have ey := equation_spec (n - 1) y (by omega) cy h.1
      have ez := equation_spec (n - 1) z (by omega) cz h.2
      obtain ⟨A, cl, hl⟩ := eqOk_args (S := S) (l := [y, z]) (by simp [cy, cz, ey, ez])
      refine ⟨ff_tuple (by simp [FF.atom _, ey.1, ez.1]), A, cl, fun b => ?_⟩
      exact .nelt b (hl y (by simp)).1 (hl z (by simp)).1 (hl y (by simp)).2 (hl z (by simp)).2
    · rename_i ts; exact tup ts "tuple" (fun e m s => e ▸ .tuple _ m s) rfl h
    · rename_i ts; exact tup ts "open_tuple" (fun e m s => e ▸ .otuple _ m s) rfl h
    · obtain ⟨X, rfl, v⟩ := valid_map _ h
      exact ⟨valid_ff cx h, [], argsCl_nil, fun b => .leaf b (Or.inr ⟨X, rfl, v⟩)⟩
  termination_by n => n
  decreasing_by all_goals omega

end

/-! Contractive equations: `guarded?/3` gives a rank to the variables. -/

section
variable {S : List (Term × Term)}

/-- The variables outside constructors of `x` stop within the steps of `f`. -/
abbrev GOk (S : List (Term × Term)) (x : Term) (f : List Term) : Prop :=
  «guarded?/3» x (.map S) (Term.list f) = .ok Term.true

theorem map_get_ok {n v : Term} (h : Erlang.erlang.«map_get/2» n (.map S) = .ok v) : mapLookup S n = some v := by
  unfold Erlang.erlang.«map_get/2» at h
  simp only [mapLookup, equalExact_eq_decide] at h ⊢
  cases hf : List.find? (fun entry => decide (compareExact (Term.fuel n entry.1) n entry.1 = .eq)) S with
  | none => rw [hf] at h; cases h
  | some e => rw [hf] at h; simp at h; simp [h]

theorem guarded_var_nil {m : Term} : ¬GOk S (.tuple #[.atom "var", m]) [] := by
  intro h
  unfold GOk at h
  rw [«guarded?/3».eq_def] at h
  simp [Term.true] at h

theorem guarded_var_cons {m q : Term} {f : List Term} (h : GOk S (.tuple #[.atom "var", m]) (q :: f)) :
    ∃ v, mapLookup S m = some v ∧ GOk S v f := by
  unfold GOk at h
  rw [«guarded?/3».eq_def] at h
  simp only [Term.list] at h
  cases hg : Erlang.erlang.«map_get/2» m (.map S) with
  | error e => simp [hg] at h
  | ok v => simp [hg] at h; exact ⟨v, map_get_ok hg, h⟩

theorem guarded_var_of {m v q : Term} {f : List Term} (hl : mapLookup S m = some v) (h : GOk S v f) :
    GOk S (.tuple #[.atom "var", m]) (q :: f) := by
  unfold GOk
  rw [«guarded?/3».eq_def]
  simp only [Term.list]
  simp [map_get_lookup hl]
  exact h

theorem guarded_ung {x m : Term} (u : Ung x m) : ∀ {f : List Term}, GOk S x f → GOk S (.tuple #[.atom "var", m]) f := by
  induction u with
  | var n => exact id
  | orl _ ih | orr _ ih | andl _ ih | andr _ ih | diffl _ ih | diffr _ ih =>
    intro f h
    unfold GOk at h
    rw [«guarded?/3».eq_def] at h
    simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
    first | exact ih h.1 | exact ih h.2
  | not _ ih =>
    intro f h
    unfold GOk at h
    rw [«guarded?/3».eq_def] at h
    exact ih h

/-- What `contractive?/2` checks: each listed variable stops within as many steps as the equations have. -/
theorem contractive_spec : ∀ (names : List Term),
    «contractive?/2» (Term.list names) (.map S) = .ok Term.true →
      ∀ n ∈ names, GOk S (.tuple #[.atom "var", n]) ((mapEntries S).map Prod.fst)
  | [], _ => by simp
  | x :: names, h => by
    rw [«contractive?/2».eq_def] at h
    simp only [Erlang.maps.«keys/1»] at h
    simp only [Lynx.Except.ok_bind, Term.true, Lynx.Except.andAlso_eq_true] at h
    intro n mn
    rcases List.mem_cons.mp mn with rfl | mn
    · exact h.1
    · exact contractive_spec names h.2 n mn

/-- The variables of contractive equations stop within as many steps as the equations have. -/
theorem guarded_varOf (h : «contractive?/2» (Term.list ((mapEntries S).map Prod.fst)) (.map S) = .ok Term.true)
    {n : Term} (hn : VarOf S n) : GOk S (.tuple #[.atom "var", n]) ((mapEntries S).map Prod.fst) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hn
  obtain ⟨p, mp, -, rfl⟩ := lookup_found _ _ _ (by rw [mapLookup_mapEntries]; exact hv)
  have hp := contractive_spec _ h p.1 (List.mem_map.mpr ⟨p, mp, rfl⟩)
  cases hk : (mapEntries S).map Prod.fst with
  | nil => rw [hk] at hp; exact absurd hp guarded_var_nil
  | cons q f =>
    rw [hk] at hp
    obtain ⟨v', hv', g⟩ := guarded_var_cons hp
    rw [mapLookup_of_mem_mapEntries mp] at hv'
    cases hv'
    exact guarded_var_of hv g

open Classical in
/-- The least number up to `b` that satisfies `P`, or `b`. -/
noncomputable def leastN (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | b + 1 => if P (leastN P b) then leastN P b else b + 1

theorem leastN_spec (P : Nat → Prop) : ∀ b, leastN P b ≤ b ∧ ((∃ j ≤ b, P j) → P (leastN P b)) ∧
    ∀ j, j ≤ b → P j → leastN P b ≤ j
  | 0 => by
    refine ⟨Nat.le_refl _, fun ⟨j, hj, pj⟩ => ?_, fun j _ _ => Nat.zero_le _⟩
    have : j = 0 := by omega
    subst this; exact pj
  | b + 1 => by
    obtain ⟨le, ex, least⟩ := leastN_spec P b
    by_cases h : P (leastN P b)
    · have e : leastN P (b + 1) = leastN P b := ite_eq_left h
      rw [e]
      refine ⟨by omega, fun _ => h, fun j hj pj => ?_⟩
      by_cases jb : j ≤ b
      · exact least j jb pj
      · omega
    · have e : leastN P (b + 1) = b + 1 := ite_eq_right h
      rw [e]
      refine ⟨Nat.le_refl _, fun ⟨j, hj, pj⟩ => ?_, fun j hj pj => ?_⟩
      · by_cases jb : j ≤ b
        · exact absurd (ex ⟨j, jb, pj⟩) h
        · have : j = b + 1 := by omega
          subst this; exact pj
      · by_cases jb : j ≤ b
        · exact absurd (ex ⟨j, jb, pj⟩) h
        · omega

/-- The rank of a variable: the fewest steps within which its variables outside constructors stop, up to the
number of equations. -/
noncomputable def grank (S : List (Term × Term)) (m : Term) : Nat :=
  leastN (fun k => ∃ f : List Term, f.length = k ∧ GOk S (.tuple #[.atom "var", m]) f) (mapEntries S).length

theorem grank_le {m : Term} {f : List Term} (h : GOk S (.tuple #[.atom "var", m]) f)
    (hf : f.length ≤ (mapEntries S).length) : grank S m ≤ f.length :=
  (leastN_spec _ _).2.2 _ hf ⟨f, rfl, h⟩

theorem grank_spec {m : Term} {f : List Term} (h : GOk S (.tuple #[.atom "var", m]) f)
    (hf : f.length ≤ (mapEntries S).length) :
    ∃ f' : List Term, f'.length = grank S m ∧ GOk S (.tuple #[.atom "var", m]) f' :=
  (leastN_spec (fun k => ∃ f : List Term, f.length = k ∧ GOk S (.tuple #[.atom "var", m]) f) _).2.1 ⟨f.length, hf, f, rfl, h⟩

/-- Equations that `contractive?/2` accepts are contractive. -/
theorem contractive_of (h : «contractive?/2» (Term.list ((mapEntries S).map Prod.fst)) (.map S) = .ok Term.true) :
    Contractive S (grank S) ∧ ∀ n, VarOf S n → grank S n < (mapEntries S).length + 1 := by
  have bound : ∀ n, grank S n ≤ (mapEntries S).length := fun n => (leastN_spec _ _).1
  refine ⟨fun n v m hl u => ?_, fun n hn => by have := bound n; omega⟩
  obtain ⟨f, ef, g⟩ := grank_spec (guarded_varOf h (n := n) (by simp [VarOf, hl])) (by simp)
  cases f with
  | nil => exact absurd g guarded_var_nil
  | cons q f =>
    obtain ⟨v', hv', g'⟩ := guarded_var_cons g
    rw [hl] at hv'
    cases hv'
    have bn := bound n
    simp only [List.length_cons] at ef
    have := grank_le (guarded_ung u g') (by omega)
    omega

end

/-! The nodes `recursive_node?/1` accepts. -/

section
variable {S : List (Term × Term)}

theorem equations_spec : ∀ (es : List (Term × Term)),
    «equations?/2» (Term.list (es.map fun e => .tuple #[e.1, e.2])) (.map S) = .ok Term.true →
      ∀ p ∈ es, «equation?/2» p.2 (.map S) = .ok Term.true
  | [], _ => by simp
  | e :: es, h => by
    rw [«equations?/2».eq_def] at h
    simp only [List.map_cons, Term.list, Term.true, Lynx.Except.andAlso_eq_true] at h
    intro p mp
    rcases List.mem_cons.mp mp with rfl | mp
    · exact h.1
    · exact equations_spec es h.2 p mp

theorem env_args : ∀ (es : List (Term × Term)), (∀ p ∈ es, EqOk S p.2) →
    ∃ A, ArgsCl S A ∧ ∀ p ∈ es, ∀ b, Syn (VarOf S) A False b p.2
  | [], _ => ⟨[], argsCl_nil, fun _ m => by cases m⟩
  | e :: es, h => by
    obtain ⟨-, A, cl, syn⟩ := h e List.mem_cons_self
    obtain ⟨B, clB, hB⟩ := env_args es fun p mp => h p (List.mem_cons_of_mem _ mp)
    refine ⟨A ++ B, argsCl_append cl clB, fun p mp b => ?_⟩
    rcases List.mem_cons.mp mp with rfl | mp
    · exact (syn b).mono fun _ m => List.mem_append_left _ m
    · exact (hB p mp b).mono fun _ m => List.mem_append_right _ m

/-- The nodes `recursive_node?/1` accepts: nodes of contractive equations over basic types, lists and tuples, whose
constructor arguments compare equal only when equal. -/
theorem recursive_node_spec {e : Term} (ce : Canonical e) (h : «recursive_node?/1» e = .ok Term.true) :
    ∃ (k : Int) (n : Term) (S : List (Term × Term)) (A : List Term),
      e = .tuple #[.integer k, .tuple #[.atom "var", n], .map S] ∧ EnvOk False S A ∧ VarOf S n ∧
        ArgsDistinct A n := by
  rw [«recursive_node?/1».eq_def] at h
  split at h
  · rename_i key name env
    simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hk, hn⟩, hm⟩, hkey⟩, heqs⟩, hc⟩ := h
    obtain ⟨k, rfl⟩ : ∃ k, key = .integer k := by
      revert hk; cases key <;> simp [Erlang.erlang.«is_integer/1», Term.true, Term.false]
    obtain ⟨s, rfl⟩ : ∃ s, name = .atom s := by
      revert hn; cases name <;> simp [Erlang.erlang.«is_atom/1», Term.true, Term.false]
    obtain ⟨S, rfl⟩ : ∃ S, env = .map S := by
      revert hm; cases env <;> simp [Erlang.erlang.«is_map/1», Term.true, Term.false]
    have cS : Canonical (.map S) := canon_tuple ce _ (by simp)
    simp only [Erlang.maps.«to_list/1», Erlang.maps.«keys/1», Lynx.Except.ok_bind] at heqs hc
    have each : ∀ p ∈ mapEntries S, EqOk S p.2 := fun p mp =>
      equation_spec _ p.2 (Nat.le_refl _) (canon_map cS p (mem_of_mem_mapEntries mp)).2
        (equations_spec _ heqs p mp)
    obtain ⟨A, cl, syn⟩ := env_args _ each
    obtain ⟨contr, bound⟩ := contractive_of hc
    refine ⟨k, .atom s, S, A, rfl, ⟨fun n v hl => ?_, fun a ma => (cl a ma).2.2, grank S, _, contr, bound⟩,
      is_map_key_true hkey, fun a ma a' ma' c => ?_⟩
    · obtain ⟨p, mp, -, rfl⟩ := lookup_found _ _ _ (by rw [mapLookup_mapEntries]; exact hl)
      exact syn p mp _
    · have fc : ∀ x ∈ groupArgs A (.atom s), FF x ∧ Canonical x := by
        intro x mx
        rcases List.mem_cons.mp mx with rfl | mx
        · exact ⟨ff_tuple (by simp [FF.atom _]), canon_tuple ce _ (by simp)⟩
        · have := cl x (List.mem_filter.mp mx).1
          exact ⟨this.1, this.2.1⟩
      exact eq_of_compare_ff (fc a ma).1 (fc a' ma').1 (fc a ma).2 (fc a' ma').2 c
  · simp [Term.true] at h

end

/-- The nodes `recursive_node?/1` accepts are nodes of their group, whose types of every nesting depth, with their
literals hashed by a group covering the terms `extra`, have exact emptiness, subtyping and disjointness checks with
no seen set. -/
theorem recursive_node_exact {e : Term} (ce : Canonical e) (h : «recursive_node?/1» e = .ok Term.true)
    (extra : List Term) :
    ∃ (k : Int) (n : Term) (S : List (Term × Term)) (A : List Term),
      e = .tuple #[.integer k, .tuple #[.atom "var", n], .map S] ∧ e ∈ groupNodes k S A n ∧
      ∃ L N, (∀ t ∈ extra, HashD N (· ∈ L) t) ∧ ∀ d, ∃ K,
        ElemSemS (TDH (groupNodes k S A n) L N d) K GW
          (gdw (TDH (groupNodes k S A n) L N d) (groupNodes k S A n) nodeExp) (· = []) ∧
        ElemDisjSem (TDH (groupNodes k S A n) L N d) K GW
          (gdw (TDH (groupNodes k S A n) L N d) (groupNodes k S A n) nodeExp) (· = []) := by
  obtain ⟨k, n, S, A, rfl, env, hn, dis⟩ := recursive_node_spec ce h
  exact ⟨k, n, S, A, rfl, root_mem, depth_exact env hn dis extra⟩

/-! The nested types of the laws whose node is any recursive node. -/

/-- Nested types of a depth with the recursive node `t`: flat element types at depth 0, and the node, when
`recursive_node?/1` accepts it, at every depth. -/
def NestG (t : Term) : Nat → Term → Prop
  | 0 => fun e => ElemTerm e ∨ (e = t ∧ «recursive_node?/1» e = .ok Term.true)
  | d + 1 => fun e => NestOf (NestG t d) e ∨ (e = t ∧ «recursive_node?/1» e = .ok Term.true)

/-- The node clause of `nested?/2` accepts only the node of the depth, when it is a recursive node. -/
theorem nested_node_group {e t : Term} {d : Nat} (ct : Canonical t) (ce : Canonical e)
    (h : «nested?/2» e (.tuple #[.integer d, t]) = .ok Term.true)
    (shape : ∃ a b c, e = .tuple #[a, b, c]) : e = t ∧ «recursive_node?/1» e = .ok Term.true := by
  obtain ⟨a, b, c, rfl⟩ := shape
  unfold «nested?/2» at h
  simp only [Lynx.Except.guard, Erlang.erlang.«=:=/2», equalExact_eq_decide] at h
  by_cases hc : Term.compareExact (Term.fuel (Term.tuple #[a, b, c]) t) (Term.tuple #[a, b, c]) t = .eq
  · simp only [hc] at h
    exact ⟨eq_of_canonical ce ct hc, by simpa [Lynx.Except.tryWith] using h⟩
  · simp [hc, Term.true, Term.false] at h
    split at h
    · simp [«valid?/1»] at h
    · rename_i heq _; cases heq
    · simp at h

/-- `nested?/2` accepts nested types of its depth, with any recursive node. -/
theorem nested_spec_group (t : Term) (ct : Canonical t) : ∀ (d : Nat), NestedOk (NestG t d) (.tuple #[.integer d, t])
  | d, e, ce, h => by
    by_cases shape : ∃ a b c, e = .tuple #[a, b, c]
    · cases d <;> exact Or.inr (nested_node_group ct ce h shape)
    have notNode : ∀ a b c, e ≠ .tuple #[a, b, c] := fun a b c he => shape ⟨a, b, c, he⟩
    cases d with
    | zero =>
      cases e
      case atom name =>
        by_cases top : name = "term"
        · subst top; exact Or.inl (Or.inl rfl)
        · simp [«nested?/2», top, «valid?/1»] at h
      case map X =>
        unfold «nested?/2» at h
        simp at h
        obtain ⟨X', e, valid⟩ := valid_map _ h
        exact Or.inl (Or.inr ⟨X', e, valid⟩)
      case tuple ts =>
        obtain ⟨l⟩ := ts
        match l, notNode with
        | [a, b, c], notNode => exact absurd rfl (notNode a b c)
        | [], _ | [_], _ | [_, _], _ | _ :: _ :: _ :: _ :: _, _ =>
          unfold «nested?/2» at h; simp [«valid?/1»] at h
      all_goals (unfold «nested?/2» at h; simp [«valid?/1»] at h)
    | succ d =>
      have notMap : ∀ {e : Term}, (∀ X, e ≠ .map X) → (∀ a b c, e ≠ .tuple #[a, b, c]) → e ≠ .atom "term" →
          «nested?/2» e (.tuple #[.integer ↑(d + 1), t]) ≠ .ok Term.true := by
        intro e nm nn nt h
        unfold «nested?/2» at h
        split at h
        · exact nt rfl
        simp only [Lynx.Except.guard] at h
        split at h
        · rename_i heq _; cases heq; exact nn _ _ _ rfl
        split at h
        · first | (simp_all; omega) | simp_all
        · exact nm _ rfl
        · simp [Term.true] at h
      cases e
      case atom name =>
        by_cases top : name = "term"
        · subst top; exact Or.inl (Or.inl rfl)
        · exact absurd h (notMap (fun _ h => by cases h) (fun _ _ _ h => by cases h) (by simpa using top))
      case map X =>
        unfold «nested?/2» at h
        simp only [Erlang.maps.«to_list/1», Lynx.Except.ok_bind] at h
        have sub : Erlang.erlang.«-/2» (.integer ↑(d + 1)) (.integer 1) = .ok (.integer ↑d) := by
          rw [Erlang.erlang.«-/2_integers»]; congr 2; omega
        rw [sub, Lynx.Except.ok_bind] at h
        exact Or.inl (Or.inr ⟨X, rfl, nest_map (nested_spec_group t ct d) X ce h⟩)
      case tuple ts =>
        obtain ⟨l⟩ := ts
        exact absurd h (notMap (fun _ h => by cases h) notNode (fun h => by cases h))
      all_goals exact absurd h (notMap (fun _ h => by cases h) notNode (fun h => by cases h))

end Elixir.STTDescrProofsTest.Nest
