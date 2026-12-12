module

public import Erlang.program
public import MapSwapKeys
public import KeySortedLists
public import ListsRukeymerge

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs
variable {nd : Term} {E E' Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- The old and new types of a key update, as `map_update_box/6` pairs them. -/
def keyPair : Term → Term
  | .tuple ⟨[_, .tuple ⟨[o, _]⟩, .tuple ⟨[n, _]⟩]⟩ => .tuple #[o, n]
  | _ => .nil

/-- The old and new types of a domain update, as `map_update_box/6` and `map_update_widen/3` pair them. -/
def domPair : Term → Term
  | .tuple ⟨[_, o, n]⟩ => .tuple #[o, n]
  | _ => .nil

theorem keyPair_eval (m : Nat) (Q : List Term)
    (hQ : ∀ q ∈ Q, ∃ s o oo n no, q = .tuple #[s, .tuple #[o, oo], .tuple #[n, no]]) :
    Erlang.lists.«map/2» (D m) (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-9-" 1 #[])
      (Term.list Q) = .ok (Term.list (Q.map keyPair)) :=
  map_list _ _ _ _ keyPair Q fun q mq => by
    obtain ⟨s, o, oo, n, no, rfl⟩ := hQ q mq
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_box/6-fun-9-/1».pure]
    simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-9-/1», keyPair]

theorem domPair_eval (m : Nat) (U : List Term) (hU : ∀ u ∈ U, ∃ d o n, u = .tuple #[d, o, n]) :
    Erlang.lists.«map/2» (D m) (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-8-" 1 #[])
      (Term.list U) = .ok (Term.list (U.map domPair)) :=
  map_list _ _ _ _ domPair U fun u mu => by
    obtain ⟨d, o, n, rfl⟩ := hU u mu
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_box/6-fun-8-/1».pure]
    simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-8-/1», domPair]

theorem widenPair_eval (m : Nat) (U : List Term) (hU : ∀ u ∈ U, ∃ d o n, u = .tuple #[d, o, n]) :
    Erlang.lists.«map/2» (D m) (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-2-" 1 #[])
      (Term.list U) = .ok (Term.list (U.map domPair)) :=
  map_list _ _ _ _ domPair U fun u mu => by
    obtain ⟨d, o, n, rfl⟩ := hU u mu
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_widen/3-fun-2-/1».pure]
    simp [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-2-/1», domPair]

/-- `map_update_present?/3` when not keeping: whether some update has a non-empty new type. -/
theorem present_any {Ty : Term → Prop} (ef : LB E Ty V den K) {m : Nat} (hm : K ≤ m) (c : Term) (md : String)
    (hmd : md = "force" ∨ md = "reject") (dnf : Term) (ups : List Term)
    (hu : ∀ p ∈ ups, ∃ o n, p = .tuple #[o, n] ∧ E n) :
    ∃ b : Bool, Elixir.Module.Types.Descr.«map_update_present?/3» (D (m + 1)) (.tuple #[c, .atom md]) dnf
        (Term.list ups) = .ok (boolAtom b) ∧ (b = Bool.true ↔ ∃ p ∈ ups, ∃ o n, p = .tuple #[o, n] ∧ ∃ x, den n x) := by
  obtain ⟨b, rb, sb⟩ := any_sem (m := m + 1) "Elixir.Module.Types.Descr" "-map_update_present?/3-fun-5-" #[]
    (fun p => ∃ o n, p = .tuple #[o, n] ∧ ∃ x, den n x) ups (fun p mp => by
      obtain ⟨o, n, rfl, hn⟩ := hu p mp
      obtain ⟨e, re, se⟩ := ef.empty1 (m := m) hm hn
      refine ⟨!e, ?_, ?_⟩
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_present?/3-fun-5-/1».pure]
        cases e <;> simp [Elixir.Module.Types.Descr.«-map_update_present?/3-fun-5-/1», re, Erlang.erlang.«not/1»,
          boolAtom]
      · constructor
        · intro h
          cases e
          · exact ⟨o, n, rfl, Classical.byContradiction fun nx => by
              have := se.mpr fun y hy => nx ⟨y, hy⟩; cases this⟩
          · cases h
        · rintro ⟨o', n', e', x, hx⟩
          obtain ⟨-, rfl⟩ : o' = o ∧ n' = n := by simp at e'; exact ⟨e'.1.symm, e'.2.symm⟩
          cases e
          · rfl
          · exact absurd hx (se.mp rfl x))
  refine ⟨b, ?_, sb⟩
  rcases hmd with rfl | rfl <;> simpa [Elixir.Module.Types.Descr.«map_update_present?/3»] using rb

/-- Keys of a dictionary all before a key. -/
def KeysBelow (dl : List (Term × Term)) (d : Term) : Prop := ∀ e ∈ dl, Term.compare (Term.fuel e.1 d) e.1 d = .lt

/-- `orddict:store/3` of a key after every key of a dictionary appends it. -/
theorem store_last (d T : Term) : ∀ (dl : List (Term × Term)), KeysBelow dl d →
    Erlang.orddict.«store/3» d T (fieldsTerm dl) = .ok (fieldsTerm (dl ++ [(d, T)]))
  | [], _ => by rw [Erlang.orddict.«store/3».eq_def]; simp [fieldsTerm, Term.list]
  | (k, t) :: rest, h => by
    have lt : Term.compare (Term.fuel k d) k d = .lt := h _ List.mem_cons_self
    have gt : Term.compare (Term.fuel d k) d k = .gt := Lynx.Term.compare_gt_iff_lt.mpr lt
    have ih := store_last d T rest fun e me => h e (List.mem_cons_of_mem _ me)
    simp only [fieldsTerm] at ih ⊢
    rw [Erlang.orddict.«store/3».eq_def]
    simp [Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2», gt, ih]

/-- `orddict:erase/2` of a key after every key of a dictionary leaves it unchanged. -/
theorem erase_last (d : Term) : ∀ (dl : List (Term × Term)), KeysBelow dl d →
    Erlang.orddict.«erase/2» d (fieldsTerm dl) = .ok (fieldsTerm dl)
  | [], _ => by rw [Erlang.orddict.«erase/2».eq_def]; simp [fieldsTerm, Term.list]
  | (k, t) :: rest, h => by
    have lt : Term.compare (Term.fuel k d) k d = .lt := h _ List.mem_cons_self
    have gt : Term.compare (Term.fuel d k) d k = .gt := Lynx.Term.compare_gt_iff_lt.mpr lt
    have ih := erase_last d rest fun e me => h e (List.mem_cons_of_mem _ me)
    simp only [fieldsTerm] at ih ⊢
    rw [Erlang.orddict.«erase/2».eq_def]
    simp [Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2», gt, ih]

/-- Tags built in increasing order of kinds: closed, or domains before a kind. -/
def LowTag (E : Term → Prop) (tag d : Term) : Prop :=
  tag = .atom "closed" ∨ ∃ dl, tag = fieldsTerm dl ∧ DomsV E dl ∧ KeysBelow dl d

theorem lowTag_tagV {tag d : Term} (h : LowTag E tag d) : TagV E tag := by
  rcases h with rfl | ⟨dl, rfl, dv, -⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨dl, rfl, dv⟩)

theorem eqq_val (x y : Term) : Erlang.erlang.«==/2» x y = .ok (boolAtom (Term.compare (Term.fuel x y) x y == .eq)) := by
  simp only [Erlang.erlang.«==/2», equal_eq_decide]; by_cases h : Term.compare (Term.fuel x y) x y = .eq <;> simp [h, boolAtom]

/-- `map_replace_domain/3` on a tag built before a kind sets the type of the kind. -/
theorem replace_domain (ef : LB E Ty V den K) {tag : Term} {d : String} (hd : d ∈ domainKinds)
    (ht : LowTag E tag (.atom d)) {type : Term} (hty : E type) :
    ∃ T, (∀ m, Elixir.Module.Types.Descr.«map_replace_domain/3» (D m) tag (.atom d) type = .ok T) ∧
      (∀ d', Term.compare (Term.fuel (.atom d) d') (.atom d) d' = .lt → LowTag E T d') ∧
      ∀ kind x, den (tagType T kind) x ↔ if kind = d then den type x else den (tagType tag kind) x := by
  have nn : ∀ x, ¬den (.map []) x := fun x h => ef.den_none x h
  -- An empty type is dropped.
  have drop : Term.compare (Term.fuel type (.map [])) type (.map []) = .eq → ∀ x, ¬den type x := fun e x h =>
    nn x (ef.resp ef.none hty (Lynx.Term.compare_eq_symm e) h)
  rcases ht with rfl | ⟨dl, rfl, dv, below⟩
  · by_cases e : Term.compare (Term.fuel type (.map [])) type (.map []) = .eq
    · refine ⟨.atom "closed", fun m => ?_, fun _ _ => Or.inl rfl, fun kind x => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_replace_domain/3».eq_def]; simp [eqq_val, e, boolAtom]
      · by_cases k : kind = d <;> simp [k, tagType, nn, drop e]
    · refine ⟨fieldsTerm [(.atom d, type)], fun m => ?_, fun d' lt => Or.inr ⟨_, rfl, ?_, ?_⟩, fun kind x => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_replace_domain/3».eq_def]
        simp [eqq_val, e, boolAtom, usort_cons_nil, Erlang.lists.«map/2», Erlang.lists.«map_1/2», Erlang.erlang.«is_function/2», fieldsTerm, Term.list,
          Erlang.program.«Elixir.Module.Types.Descr:-map_replace_domain/3-anonymous-1-/1».pure,
          Elixir.Module.Types.Descr.«-map_replace_domain/3-anonymous-1-/2»]
      · exact ⟨fun e me => by simp at me; subst me; exact ⟨⟨d, rfl, hd⟩, hty⟩, by simp⟩
      · intro e me; simp at me; subst me; exact lt
      · rw [tagType_dom]
        by_cases k : kind = d
        · subst k; simp [lookup_cons_atom]
        · simp [k, mapLookup, tagType, nn]
  · have keyOf : ∀ e ∈ dl, ∃ s, e.1 = .atom s := fun e me => ⟨_, (dv.1 e me).1.choose_spec.1⟩
    have look_d : mapLookup dl (.atom d) = none := by
      cases h : mapLookup dl (.atom d) with
      | none => rfl
      | some f =>
        exfalso
        unfold mapLookup at h
        simp only [equalExact_eq_decide] at h
        obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp h
        have me := List.mem_of_find?_eq_some he
        have ex := List.find?_some he
        simp only [decide_eq_true_eq] at ex
        have := below e me
        rw [show e.1 = .atom d from (compareExact_eq_atom _ _).mp (compareExact_eq_symm ex)] at this
        exact cmp_lt_ne this rfl
    have notAtom : ∀ a : String, fieldsTerm dl ≠ .atom a := fun a h => fieldsTerm_ne_atom dl a h
    by_cases e : Term.compare (Term.fuel type (.map [])) type (.map []) = .eq
    · refine ⟨fieldsTerm dl, fun m => ?_, fun d' lt => Or.inr ⟨dl, rfl, dv, fun e' me => cmp_lt_trans (below e' me) lt⟩,
        fun kind x => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_replace_domain/3».eq_def]
        cases dl with
        | nil =>
          simp [fieldsTerm, Term.list, Erlang.erlang.«is_list/1», eqq_val, e, boolAtom]
          simpa [fieldsTerm, Term.list] using erase_last (.atom d) [] (by simp [KeysBelow])
        | cons hd tl =>
          simp [fieldsTerm, Term.list, Erlang.erlang.«is_list/1», eqq_val, e, boolAtom]
          simpa [fieldsTerm] using erase_last (.atom d) (hd :: tl) below
      · by_cases k : kind = d
        · subst k; rw [tagType_dom, look_d]; simp [nn, drop e]
        · simp [k]
    · refine ⟨fieldsTerm (dl ++ [(.atom d, type)]), fun m => ?_, fun d' lt => Or.inr ⟨_, rfl, ?_, ?_⟩, fun kind x => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_replace_domain/3».eq_def]
        cases dl with
        | nil => simp [fieldsTerm, Term.list, Erlang.erlang.«is_list/1», eqq_val, e, boolAtom,
            Erlang.orddict.«store/3».eq_def]
        | cons hd tl =>
          simp [fieldsTerm, Term.list, Erlang.erlang.«is_list/1», eqq_val, e, boolAtom]
          simpa [fieldsTerm] using store_last (.atom d) type (hd :: tl) below
      · refine ⟨fun e' me => ?_, List.pairwise_append.mpr ⟨dv.2, by simp, fun a ma b mb => ?_⟩⟩
        · rcases List.mem_append.mp me with me | me
          · exact dv.1 e' me
          · simp at me; subst me; exact ⟨⟨d, rfl, hd⟩, hty⟩
        · simp at mb; subst mb; exact below a ma
      · intro e' me
        rcases List.mem_append.mp me with me | me
        · exact cmp_lt_trans (below e' me) lt
        · simp at me; subst me; exact lt
      · rw [tagType_dom, tagType_dom, lookup_append]
        by_cases k : kind = d
        · subst k; simp [look_d, lookup_cons_atom]
        · simp [k, mapLookup]

theorem foldl1_prefix_at {m : Nat} (f : Term) (R : List Term → Term → Prop) (l : List Term)
    (step : ∀ pre x rest a, pre ++ x :: rest = l → R pre a → ∃ a', R (pre ++ [x]) a' ∧ (D m).pure f #[x, a] = .ok a') :
    ∀ (rest pre : List Term) acc, pre ++ rest = l → R pre acc →
      ∃ r, R l r ∧ Erlang.lists.«foldl_1/3» (D m) f acc (Term.list rest) = .ok r := by
  intro rest
  induction rest with
  | nil => intro pre acc e h; exact ⟨acc, by simpa [← e] using h, by simp [Erlang.lists.«foldl_1/3»]⟩
  | cons x xs ih =>
    intro pre acc e h
    obtain ⟨a', h', run⟩ := step pre x xs acc e h
    obtain ⟨r, hr, rest⟩ := ih (pre ++ [x]) a' (by simpa using e) h'
    refine ⟨r, hr, ?_⟩
    rw [Erlang.lists.«foldl_1/3».eq_def]
    simp only at rest ⊢
    simp only [run, Lynx.Except.ok_bind]
    exact rest

/-- Folds whose steps know the elements folded before and after the current one. -/
theorem foldl_prefix_at {m : Nat} (mo nm : String) (caps : Array Term) (R : List Term → Term → Prop) (l : List Term)
    (step : ∀ pre x rest a, pre ++ x :: rest = l → R pre a → ∃ a', R (pre ++ [x]) a' ∧
      (D m).pure (.function false mo nm 2 caps) #[x, a] = .ok a') (acc : Term) (h : R [] acc) :
    ∃ r, R l r ∧ Erlang.lists.«foldl/3» (D m) (.function false mo nm 2 caps) acc (Term.list l) = .ok r := by
  obtain ⟨r, hr, run⟩ := foldl1_prefix_at (.function false mo nm 2 caps) R l step l [] acc (by simp) h
  refine ⟨r, hr, ?_⟩
  cases l with
  | nil =>
    have e : acc = r := by simpa [Term.list, Erlang.lists.«foldl_1/3», pure, Except.pure] using run
    subst e
    simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  | cons x xs =>
    rw [Erlang.lists.«foldl_1/3».eq_def] at run
    simpa [Erlang.lists.«foldl/3», Lynx.Except.guard, Erlang.erlang.«is_function/2», Term.list] using run

theorem kinds_sorted : (domainKinds.map Term.atom).Pairwise
    (fun a b => Term.compare (Term.fuel a b) a b = .lt) := by
  simp only [domainKinds, List.map, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, atoms_cmp, List.Pairwise.nil, and_true]
  and_intros <;> first | rfl | (intro _ h; exact h.elim)

/-- `orddict:fold/3` consing the keys of fields, with either of the two key-collecting functions of
`map_update_box/6`. -/
theorem box_key_fold (nm : String) (hnm : nm = "-map_update_box/6-fun-0-" ∨ nm = "-map_update_box/6-fun-1-")
    (m : Nat) : ∀ (l : List (Term × Term)), FieldsV E l → ∀ acc : List Term,
    ∃ ks, Erlang.orddict.«fold/3» (D (m + 1)) (.function false "Elixir.Module.Types.Descr" nm 3 #[]) (Term.list acc)
        (fieldsTerm l) = .ok (Term.list (ks ++ acc)) ∧ (∀ s ∈ keyStrs l, .atom s ∈ ks) ∧
      ∀ k ∈ ks, ∃ s, k = .atom s ∧ s ∈ keyStrs l
  | [], _, acc => ⟨[], by rw [Erlang.orddict.«fold/3».eq_def]; simp [fieldsTerm, Term.list,
      Erlang.erlang.«is_function/2»], by simp [keyStrs], by simp⟩
  | (k, f) :: t, sl, acc => by
    obtain ⟨⟨b, rfl⟩, -⟩ := sl.1 _ List.mem_cons_self
    obtain ⟨ks, run, hk, ha⟩ := box_key_fold nm hnm m t (fieldsV_tail sl) (.atom b :: acc)
    refine ⟨ks ++ [.atom b], ?_, fun s ms => ?_, fun k mk => ?_⟩
    · rw [Erlang.orddict.«fold/3».eq_def]
      have step : (D (m + 1)).pure (.function false "Elixir.Module.Types.Descr" nm 3 #[]) #[.atom b, f, Term.list acc] =
          .ok (Term.list (.atom b :: acc)) := by
        rcases hnm with rfl | rfl
        · rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_box/6-fun-0-/3».pure]
          simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-0-/3», Term.list]
        · rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_box/6-fun-1-/3».pure]
          simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-1-/3», Term.list]
      simp [fieldsTerm_cons, step]
      simpa [Term.list] using run
    · simp only [keyStrs, List.filterMap_cons, List.mem_cons] at ms
      rcases ms with rfl | ms
      · simp
      · exact List.mem_append_left _ (hk s ms)
    · rcases List.mem_append.mp mk with mk | mk
      · obtain ⟨s, rfl, hs⟩ := ha k mk
        exact ⟨s, rfl, by simp only [keyStrs, List.filterMap_cons, List.mem_cons] at hs ⊢; exact Or.inr hs⟩
      · simp at mk; exact ⟨b, mk, by simp [keyStrs]⟩

/-- Atoms a line names, in its fields or in those of its negations. -/
def LineNames (L : Term) (s : String) : Prop :=
  ∃ (tag : Term) (l : List (Term × Term)) (negs : List Term), L = .tuple #[tag, fieldsTerm l, Term.list negs] ∧
    (s ∈ keyStrs l ∨ ∃ N ∈ negs, ∃ (k : Int) (t : Term) (l' : List (Term × Term)),
      N = .tuple #[.integer k, t, fieldsTerm l'] ∧ s ∈ keyStrs l')

/-- The fold of `map_update_box/6` collecting the atoms the lines name. -/
theorem box_names (m : Nat) (lines : List Term) (hl : ∀ L ∈ lines, MLine E L) (acc : List Term) :
    ∃ X, Erlang.lists.«foldl/3» (D (m + 3)) (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-3-" 2 #[])
        (Term.list acc) (Term.list lines) = .ok (Term.list X) ∧ (∀ a ∈ acc, a ∈ X) ∧
      (∀ L ∈ lines, ∀ s, LineNames L s → .atom s ∈ X) ∧
      ∀ k ∈ X, k ∈ acc ∨ ∃ L ∈ lines, ∃ s, k = .atom s ∧ LineNames L s := by
  obtain ⟨r, ⟨X, rfl, hacc, hn, hk⟩, run⟩ := foldl_rel_at (m := m + 3) "Elixir.Module.Types.Descr"
    "-map_update_box/6-fun-3-" #[]
    (fun pre a => ∃ X, a = Term.list X ∧ (∀ a ∈ acc, a ∈ X) ∧ (∀ L ∈ pre, ∀ s, LineNames L s → .atom s ∈ X) ∧
      ∀ k ∈ X, k ∈ acc ∨ ∃ L ∈ pre, ∃ s, k = .atom s ∧ LineNames L s) lines
    (fun pre L a mL ⟨X, ha, hacc, hn, hk⟩ => by
      subst ha
      obtain ⟨tag, l, negs, rfl, -, sl, lits⟩ := hl L mL
      obtain ⟨ks, rks, hks, aks⟩ := box_key_fold (E := E) _ (Or.inl rfl) (m + 1) l sl X
      -- The negations.
      obtain ⟨Y, ⟨ys, rfl, -, nys, ays⟩, rY⟩ := foldl_rel_at (m := m + 2) "Elixir.Module.Types.Descr"
        "-map_update_box/6-fun-2-" #[]
        (fun pre' a => ∃ ys, a = Term.list (ys ++ ks ++ X) ∧ True ∧
          (∀ N ∈ pre', ∀ (k : Int) (t : Term) (l' : List (Term × Term)), N = .tuple #[.integer k, t, fieldsTerm l'] →
            ∀ s ∈ keyStrs l', .atom s ∈ ys) ∧
          ∀ k ∈ ys, ∃ s, k = .atom s ∧ ∃ N ∈ pre', ∃ (k : Int) (t : Term) (l' : List (Term × Term)),
            N = .tuple #[.integer k, t, fieldsTerm l'] ∧ s ∈ keyStrs l') negs
        (fun pre' N a mN ⟨ys, ha, _, hys, ays⟩ => by
          subst ha
          obtain ⟨k, t, l', rfl, -, sl'⟩ := lits N mN
          obtain ⟨zs, rzs, hzs, azs⟩ := box_key_fold (E := E) _ (Or.inr rfl) m l' sl' (ys ++ ks ++ X)
          refine ⟨Term.list (zs ++ ys ++ ks ++ X), ⟨zs ++ ys, by simp, trivial, fun N' mN' k' t' l'' e s ms => ?_,
            fun k' mk => ?_⟩, ?_⟩
          · rcases List.mem_append.mp mN' with mN' | mN'
            · exact List.mem_append_right _ (hys N' mN' k' t' l'' e s ms)
            · simp at mN'; subst mN'
              obtain ⟨-, -, e₃⟩ := tuple3_inj e
              rw [← fieldsTerm_inj e₃] at ms
              exact List.mem_append_left _ (hzs s ms)
          · rcases List.mem_append.mp mk with mk | mk
            · obtain ⟨s, rfl, hs⟩ := azs k' mk
              exact ⟨s, rfl, _, by simp, k, t, l', rfl, hs⟩
            · obtain ⟨s, rfl, N', mN', h⟩ := ays k' mk
              exact ⟨s, rfl, N', List.mem_append_left _ mN', h⟩
          · rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_box/6-fun-2-/2».pure]
            simpa [Elixir.Module.Types.Descr.«-map_update_box/6-fun-2-/2»] using rzs)
        (Term.list (ks ++ X)) ⟨[], by simp, trivial, fun N m => by simp at m, by simp⟩
      refine ⟨_, ⟨ys ++ ks ++ X, rfl, fun a ma => by simp [hacc a ma], fun L' mL' s hs => ?_, fun k mk => ?_⟩, ?_⟩
      · rcases List.mem_append.mp mL' with mL' | mL'
        · simp [hn L' mL' s hs]
        · simp at mL'; subst mL'
          obtain ⟨tag', l', negs', e, h⟩ := hs
          obtain ⟨rfl, e₂, e₃⟩ := tuple3_inj e
          have := fieldsTerm_inj e₂; subst this
          have : negs' = negs := list_inj e₃.symm
          subst this
          rcases h with h | ⟨N, mN, k, t, l'', e', ms⟩
          · simp [hks s h]
          · simp [nys N mN k t l'' e' s ms]
      · simp only [List.mem_append] at mk
        rcases mk with (mk | mk) | mk
        · obtain ⟨s, rfl, N, mN, k, t, l', e, ms⟩ := ays k mk
          exact Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), s, rfl, tag, l, negs, rfl,
            Or.inr ⟨N, mN, k, t, l', e, ms⟩⟩
        · obtain ⟨s, rfl, ms⟩ := aks k mk
          exact Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), s, rfl, tag, l, negs, rfl, Or.inl ms⟩
        · rcases hk k mk with h | ⟨L', mL', h⟩
          · exact Or.inl h
          · exact Or.inr ⟨L', List.mem_append_left _ mL', h⟩
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_box/6-fun-3-/2».pure]
        simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-3-/2», rks, rY])
    (Term.list acc) ⟨acc, rfl, fun a m => m, fun L m => by simp at m, fun k m => Or.inl m⟩
  exact ⟨X, run, hacc, hn, hk⟩

theorem foldr1_rel_at {Q : Nat → Prop} (f : Term) (R : List Term → Term → Prop) (l : List Term)
    (step : ∀ pre x suf a, pre ++ x :: suf = l → R suf a → ∃ a', R (x :: suf) a' ∧
      ∀ m, Q m → (D m).pure f #[x, a] = .ok a')
    (acc : Term) (h : R [] acc) : ∀ (rest pre : List Term), pre ++ rest = l →
      ∃ r, R rest r ∧ ∀ m, Q m → Erlang.lists.«foldr_1/3» (D m) f acc (Term.list rest) = .ok r := by
  intro rest
  induction rest with
  | nil => intro _ _; exact ⟨acc, h, fun m _ => by simp [Erlang.lists.«foldr_1/3»]⟩
  | cons x xs ih =>
    intro pre e
    obtain ⟨a, ha, run⟩ := ih (pre ++ [x]) (by simpa using e)
    obtain ⟨a', ha', run'⟩ := step pre x xs a e ha
    refine ⟨a', ha', fun m hm => ?_⟩
    have r := run m hm
    rw [Erlang.lists.«foldr_1/3».eq_def]
    simp only at r ⊢
    simp [r, run' m hm]

/-- Right folds whose steps keep a relation between the elements folded so far and the accumulator, with the same
steps at every call depth satisfying `Q`. -/
theorem foldr_rel_at {Q : Nat → Prop} (mo nm : String) (caps : Array Term) (R : List Term → Term → Prop) (l : List Term)
    (step : ∀ pre x suf a, pre ++ x :: suf = l → R suf a → ∃ a', R (x :: suf) a' ∧
      ∀ m, Q m → (D m).pure (.function false mo nm 2 caps) #[x, a] = .ok a') (acc : Term) (h : R [] acc) :
    ∃ r, R l r ∧ ∀ m, Q m → Erlang.lists.«foldr/3» (D m) (.function false mo nm 2 caps) acc (Term.list l) = .ok r := by
  obtain ⟨r, hr, run⟩ := foldr1_rel_at (.function false mo nm 2 caps) R l step acc h l [] rfl
  exact ⟨r, hr, fun m hm => by simpa [Erlang.lists.«foldr/3», Erlang.erlang.«is_function/2»] using run m hm⟩

theorem member_atoms (s : String) : ∀ ks : List String,
    Erlang.lists.«member/2» (.atom s) (Term.list (ks.map Term.atom)) = .ok (if s ∈ ks then Term.true else Term.false)
  | [] => by simp [Term.list, Erlang.lists.«member/2»]
  | k :: t => by
    have ih := member_atoms s t
    by_cases h : s = k
    · subst h; simp [Term.list, Erlang.lists.«member/2»]
    · simp only [Term.list, List.map] at ih ⊢
      simp [Erlang.lists.«member/2», h, ih]

/-- The key of an update. -/
def updKey : Term → Term
  | .tuple ⟨[k, _, _]⟩ => k
  | _ => .nil

/-- The new field of an update. -/
def updNew : Term → Term
  | .tuple ⟨[_, _, new]⟩ => new
  | _ => .nil

/-- The fold of `map_update_box/6` storing each update, when not replacing: the old field, the field of the key,
united with the new one. -/
theorem box_store (ef : LC E E' Ty V den K) {P : List (Term × Term)} (sP : FieldsV E P)
    (Q : List Term) (uQ : ∀ q ∈ Q, ∃ (s : String) (old new : Term), q = .tuple #[.atom s, old, new] ∧
      FieldValue E old ∧ FieldValue E new ∧ ∃ f, mapLookup P (.atom s) = some f ∧ ∀ o, FieldSem den old o ↔ FieldSem den f o)
    (nQ : (Q.map updKey).Nodup) :
    ∃ P2, (∀ m, K ≤ m → Erlang.lists.«foldl/3» (D (m + 1)) (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-11-" 2
        #[.atom "false"]) (fieldsTerm P) (Term.list Q) = .ok (fieldsTerm P2)) ∧ FieldsV E' P2 ∧
      (∀ s, mapLookup P2 (.atom s) = none ↔ mapLookup P (.atom s) = none) ∧
      ∀ s o, (∃ f, mapLookup P2 (.atom s) = some f ∧ FieldSem den f o) ↔
        (∃ f, mapLookup P (.atom s) = some f ∧ FieldSem den f o) ∨
        ∃ q ∈ Q, ∃ old new, q = .tuple #[.atom s, old, new] ∧ FieldSem den new o := by
  obtain ⟨r, ⟨P2, rfl, sP2, keys, look⟩, run⟩ := foldl_rel_atBU (K := K + 1) "Elixir.Module.Types.Descr"
    "-map_update_box/6-fun-11-" #[.atom "false"]
    (fun pre a => ∃ P2, a = fieldsTerm P2 ∧ FieldsV E' P2 ∧
      (∀ s, mapLookup P2 (.atom s) = none ↔ mapLookup P (.atom s) = none) ∧ ∀ s o,
      (∃ f, mapLookup P2 (.atom s) = some f ∧ FieldSem den f o) ↔
        (∃ f, mapLookup P (.atom s) = some f ∧ FieldSem den f o) ∨
        ∃ q ∈ pre, ∃ old new, q = .tuple #[.atom s, old, new] ∧ FieldSem den new o) Q
    (fun pre q a ⟨rest, e⟩ ⟨P2, ha, sP2, keys, look⟩ => by
      subst ha
      have mq : q ∈ Q := by rw [← e]; simp
      obtain ⟨s, old, new, rfl, ⟨t₁, o₁, rfl, h₁⟩, ⟨t₂, o₂, rfl, h₂⟩, f₀, lf₀, sf₀⟩ := uQ _ mq
      -- No update before has the key.
      have fresh : ∀ q' ∈ pre, updKey q' ≠ .atom s := by
        have := nQ; rw [← e, List.map_append, List.map_cons] at this
        intro q' mq' eq
        exact (List.nodup_append.mp this).2.2 _ (List.mem_map_of_mem mq') _ List.mem_cons_self
          (eq.trans (by simp [updKey]))
      obtain ⟨t, ht, rt, st⟩ := field_opt_union_valUni (den := den) (oa := (ef.optAt []).toU) rfl rfl h₁ h₂ []
      obtain ⟨P3, rP3, sP3, -, look3⟩ := store_val s ⟨t, _, rfl, ht⟩ sP2
      refine ⟨_, ⟨P3, rfl, sP3, fun s' => ?_, fun s' o => ?_⟩, fun m hm => ?_⟩
      · rw [look3 s']
        by_cases es : s = s'
        · subst es; simp [lf₀]
        · simp only [es, ↓reduceIte]; exact keys s'
      · rw [look3 s']
        by_cases es : s = s'
        · subst es
          simp only [↓reduceIte, Option.some.injEq, exists_eq_left']
          rw [st, sf₀]
          constructor
          · rintro (h | h)
            · exact Or.inl ⟨f₀, lf₀, h⟩
            · exact Or.inr ⟨.tuple #[.atom s, .tuple #[t₁, boolAtom o₁], .tuple #[t₂, boolAtom o₂]], by simp, _, _, rfl, h⟩
          · rintro (⟨f, lf, h⟩ | ⟨q', mq', old', new', e', h⟩)
            · rw [lf₀] at lf; cases lf; exact Or.inl h
            · rcases List.mem_append.mp mq' with mq' | mq'
              · exact absurd (by rw [e']; simp [updKey]) (fresh q' mq')
              · simp at mq'; subst mq'
                obtain ⟨-, -, e₃⟩ := tuple3_inj e'
                rw [e₃]; exact Or.inr h
        · simp only [es, ↓reduceIte]
          rw [look s' o]
          constructor
          · rintro (h | ⟨q', mq', old', new', e', h⟩)
            · exact Or.inl h
            · exact Or.inr ⟨q', by simp [mq'], old', new', e', h⟩
          · rintro (h | ⟨q', mq', old', new', e', h⟩)
            · exact Or.inl h
            · rcases List.mem_append.mp mq' with mq' | mq'
              · exact Or.inr ⟨q', mq', old', new', e', h⟩
              · simp at mq'; subst mq'
                obtain ⟨e₁, -, -⟩ := tuple3_inj e'
                exact absurd (Term.atom.inj e₁) es
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_box/6-fun-11-/2».pure]
        simp [Elixir.Module.Types.Descr.«-map_update_box/6-fun-11-/3», Lynx.Term.isMember, rt k (by omega), rP3])
    (fieldsTerm P) ⟨P, rfl, FieldsV.mono (fun _ h => ef.inc h) sP, fun s => Iff.rfl, fun s o => by simp⟩
  exact ⟨P2, fun m hm => run (m + 1) (by omega), sP2, keys, look⟩

/-- `map_new/2` makes a map field of the maps of a literal. -/
theorem map_new_leaf (ef : LB E Ty V den K) {tag : Term} (g : TagV E tag) {l : List (Term × Term)}
    (sl : FieldsV E l) :
    ∃ b, Elixir.Module.Types.Descr.«map_new/2» tag (fieldsTerm l) = .ok b ∧ MField E b ∧ LitsLe 1 b ∧
      ∀ w, denMF Ty den b w = Bool.true ↔ MSem den tag l w := by
  obtain ⟨k, leaf, key⟩ := leaf_new_keyM g (l.map fun e => .tuple #[e.1, e.2])
  refine ⟨.tuple #[.integer k, tag, fieldsTerm l], by simpa [Elixir.Module.Types.Descr.«map_new/2», fieldsTerm] using leaf,
    ?_, litsLe_leaf _ _ _,
    fun w => denMF_leaf ef.ob (FieldsV.mono (fun _ h => ef.up h) sl) (TagV.mono (fun _ h => ef.up h) g) w⟩
  by_cases top : tag = .atom "open" ∧ l = []
  · obtain ⟨rfl, rfl⟩ := top
    exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Bdd.leaf_iff.mpr ⟨⟨k, tag, l, rfl, g, sl⟩, fun ⟨_, e⟩ => leaf_not_top top e, key⟩)

/-- `opt_negation/1` of `term()` or a static type of maps. -/
theorem opt_neg_val (ef : LC E E' Ty V den K) {v : Term} (hv : E v)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z) :
    ∃ c, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«opt_negation/1» (D m) v = .ok c) ∧ E' c ∧
      ∀ x, den c x ↔ ¬den v x := by
  rcases sv with rfl | ⟨Z, rfl⟩
  · refine ⟨.map [], fun m hm => ?_, ef.lb'.none, fun x => ⟨fun h => absurd h (ef.den_none x), fun h => absurd (ef.den_term x) h⟩⟩
    rw [Elixir.Module.Types.Descr.«opt_negation/1».eq_def]; simp
  · obtain ⟨c, hc, run, sem⟩ := (ef.optAt []).opt_diffU ef.term hv
    refine ⟨c, fun m hm => ?_, hc, fun x => by rw [sem]; simp [ef.den_term x]⟩
    rw [Elixir.Module.Types.Descr.«opt_negation/1».eq_def]
    simpa [Elixir.Module.Types.Descr.«opt_difference/2», Elixir.Module.Types.Descr.«term/0», unfold_map] using run m hm

/-- Strictly sorted lists with the same elements are equal. -/
theorem sak_uniq : ∀ {l₁ l₂ : List Term}, SAK l₁ → SAK l₂ → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, e => absurd ((e b).mpr List.mem_cons_self) (by simp)
  | a :: _, [], _, _, e => absurd ((e a).mp List.mem_cons_self) (by simp)
  | a :: t₁, b :: t₂, h₁, h₂, e => by
    have h₁' := List.pairwise_cons.mp h₁
    have h₂' := List.pairwise_cons.mp h₂
    have ab : a = b := by
      by_cases ne : a = b
      · exact ne
      exfalso
      have ma : a ∈ t₂ := by
        rcases List.mem_cons.mp ((e a).mp List.mem_cons_self) with h | h
        · exact absurd h ne
        · exact h
      have mb : b ∈ t₁ := by
        rcases List.mem_cons.mp ((e b).mpr List.mem_cons_self) with h | h
        · exact absurd h.symm ne
        · exact h
      exact cmp_lt_ne (cmp_lt_trans (h₁'.1 b mb) (h₂'.1 a ma)) rfl
    subst ab
    congr 1
    refine sak_uniq h₁'.2 h₂'.2 fun x => ⟨fun m => ?_, fun m => ?_⟩
    · rcases List.mem_cons.mp ((e x).mp (List.mem_cons_of_mem _ m)) with rfl | h
      · exact absurd (h₁'.1 _ m) (fun h => cmp_lt_ne h rfl)
      · exact h
    · rcases List.mem_cons.mp ((e x).mpr (List.mem_cons_of_mem _ m)) with rfl | h
      · exact absurd (h₂'.1 _ m) (fun h => cmp_lt_ne h rfl)
      · exact h

/-- `lists:usort/1` of a strictly sorted list of atoms is the list. -/
theorem usort_sorted (A : List String) (sA : USort.SA (fun x : Term => x) (A.map Term.atom)) :
    Erlang.lists.«usort/1» (Term.list (A.map Term.atom)) = .ok (Term.list (A.map Term.atom)) := by
  obtain ⟨R, run, sR, mR⟩ := usort_atoms (A.map Term.atom) fun x mx => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp mx; exact ⟨s, rfl⟩
  rw [run, sak_uniq sR sA mR]

/-- Dictionaries of atoms that compare equal hold equal-comparing values at each key. -/
theorem fields_cmp_lookup : ∀ (A B : List (Term × Term)), (∀ e ∈ A, ∃ s, e.1 = .atom s) →
    Term.compare (Term.fuel (fieldsTerm A) (fieldsTerm B)) (fieldsTerm A) (fieldsTerm B) = .eq →
    ∀ s t, mapLookup B (.atom s) = some t → ∃ t', mapLookup A (.atom s) = some t' ∧ Term.compare (Term.fuel t' t) t' t = .eq
  | [], B, _, e, s, t, h => by
    cases B with
    | nil => simp [mapLookup] at h
    | cons b B => simp [fieldsTerm, Term.list] at e
  | (k, v) :: A, B, hA, e, s, t, h => by
    obtain ⟨s₀, rfl⟩ := hA _ List.mem_cons_self
    obtain ⟨y, ys, ey, c, cs⟩ := cons_cmp (by simpa [fieldsTerm_cons] using e)
    cases B with
    | nil => simp [fieldsTerm, Term.list] at ey
    | cons b B =>
      simp only [fieldsTerm_cons, Term.cons.injEq] at ey
      obtain ⟨rfl, rfl⟩ := ey
      obtain ⟨ck, cv⟩ := tuple2_cmp c
      obtain ⟨k', v'⟩ := b
      have : k' = .atom s₀ := atom_cmp ck
      subst this
      rw [lookup_cons_atom] at h ⊢
      by_cases e₀ : s₀ = s
      · simp only [e₀, ↓reduceIte, Option.some.injEq] at h ⊢; subst h; exact ⟨v, rfl, cv⟩
      · simp only [e₀, ↓reduceIte] at h ⊢
        exact fields_cmp_lookup A B (fun e me => hA e (List.mem_cons_of_mem _ me)) cs s t h

/-- Every kind of keys with `term()`. -/
def allTerm : Term := fieldsTerm (domainKinds.map fun k => (.atom k, .atom "term"))

theorem kinds_sa : USort.SA (fun x : Term => x) (domainKinds.map Term.atom) := kinds_sorted

/-- The map of `fields_from_keys(@domain_key_types, term())` in `map_update_box/6` and `map_replace_domain/3`. -/
theorem all_term_run (nm : String)
    (hnm : nm = "-map_update_box/6-anonymous-0-" ∨ nm = "-map_replace_domain/3-anonymous-0-") (m : Nat) :
    (do
      let l ← Erlang.lists.«usort/1» (Term.list (domainKinds.map Term.atom))
      Erlang.lists.«map/2» (D (m + 1)) (.function false "Elixir.Module.Types.Descr" nm 1 #[]) l) = .ok allTerm := by
  rw [usort_sorted _ kinds_sa]
  rcases hnm with rfl | rfl <;>
    simp [domainKinds, Term.list, allTerm, fieldsTerm, Erlang.lists.«map/2», Erlang.lists.«map_1/2»,
      Erlang.erlang.«is_function/2», Erlang.program.«Elixir.Module.Types.Descr:-map_update_box/6-anonymous-0-/1».pure,
      Erlang.program.«Elixir.Module.Types.Descr:-map_replace_domain/3-anonymous-0-/1».pure,
      Elixir.Module.Types.Descr.«-map_update_box/6-anonymous-0-/1»,
      Elixir.Module.Types.Descr.«-map_replace_domain/3-anonymous-0-/1»]

theorem lookup_term_map {kind : String} : ∀ {L : List String}, kind ∈ L →
    mapLookup (L.map fun k => (Term.atom k, Term.atom "term")) (.atom kind) = some (.atom "term")
  | [], h => by simp at h
  | k :: t, h => by
    rw [List.map_cons, lookup_cons_atom]
    by_cases e : k = kind
    · simp [e]
    · simp only [e, ↓reduceIte]
      exact lookup_term_map (by simpa [Ne.symm e] using h)

/-- Dictionaries of atom keys in increasing order whose entries satisfy a predicate. -/
def DictV (Q : Term × Term → Prop) (l : List (Term × Term)) : Prop :=
  (∀ e ∈ l, (∃ s : String, e.1 = .atom s) ∧ Q e) ∧ l.Pairwise (fun a b => Term.compare (Term.fuel a.1 b.1) a.1 b.1 = .lt)

theorem dictV_tail {Q : Term × Term → Prop} {x : Term × Term} {l : List (Term × Term)} (h : DictV Q (x :: l)) : DictV Q l :=
  ⟨fun e me => h.1 e (List.mem_cons_of_mem _ me), (List.pairwise_cons.mp h.2).2⟩

theorem dictV_cons {Q : Term × Term → Prop} {k f : Term} {l : List (Term × Term)} (hk : ∃ s : String, k = .atom s)
    (hq : Q (k, f)) (hl : DictV Q l) (lt : ∀ e ∈ l, Term.compare (Term.fuel k e.1) k e.1 = .lt) : DictV Q ((k, f) :: l) := by
  refine ⟨fun e me => ?_, List.pairwise_cons.mpr ⟨lt, hl.2⟩⟩
  rcases List.mem_cons.mp me with rfl | me
  · exact ⟨hk, hq⟩
  · exact hl.1 e me

/-- `orddict:store/3` on a sorted dictionary of atoms. -/
theorem store_dict {Q : Term × Term → Prop} (a : String) {f : Term} (hq : Q (.atom a, f)) :
    ∀ {l : List (Term × Term)}, DictV Q l → ∃ l', Erlang.orddict.«store/3» (.atom a) f (fieldsTerm l) = .ok (fieldsTerm l') ∧
      DictV Q l' ∧ (∀ e ∈ l', e = (.atom a, f) ∨ e ∈ l) ∧
      ∀ s, mapLookup l' (.atom s) = if a = s then some f else mapLookup l (.atom s)
  | [], _ => by
    refine ⟨[(.atom a, f)], ?_, dictV_cons ⟨a, rfl⟩ hq ⟨by simp, by simp⟩ (by simp), by simp, fun s => ?_⟩
    · rw [Erlang.orddict.«store/3».eq_def]; simp [fieldsTerm, Term.list]
    · by_cases e : a = s
      · subst e; simp [lookup_cons_atom]
      · rw [lookup_cons_atom, ite_eq_right e]
  | (k, v) :: t, sl => by
    obtain ⟨b, rfl⟩ := (sl.1 _ List.mem_cons_self).1
    have hv := (sl.1 _ List.mem_cons_self).2
    have st := dictV_tail sl
    have hd : ∀ e ∈ t, Term.compare (Term.fuel (.atom b) e.1) (.atom b) e.1 = .lt := (List.pairwise_cons.mp sl.2).1
    rcases cmp : Term.compare (Term.fuel (.atom a) (.atom b)) (.atom a) (.atom b)
    · refine ⟨(.atom a, f) :: (.atom b, v) :: t, ?_, dictV_cons ⟨a, rfl⟩ hq sl fun e me => ?_,
        fun e me => (List.mem_cons.mp me).imp id id, fun s => ?_⟩
      · rw [Erlang.orddict.«store/3».eq_def]
        simp [fieldsTerm, Term.list, Erlang.erlang.«</2», cmp]
      · rcases List.mem_cons.mp me with rfl | me
        · exact cmp
        · exact cmp_lt_trans cmp (hd e me)
      · by_cases e : a = s
        · subst e; simp [lookup_cons_atom]
        · rw [lookup_cons_atom, ite_eq_right e]
    · have ab : a = b := Std.compare_eq_iff_eq.mp (by rw [← atoms_cmp]; exact cmp)
      subst ab
      refine ⟨(.atom a, f) :: t, ?_, dictV_cons ⟨a, rfl⟩ hq st hd,
        fun e me => (List.mem_cons.mp me).imp id (List.mem_cons_of_mem _), fun s => ?_⟩
      · rw [Erlang.orddict.«store/3».eq_def]
        simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2»]
      · by_cases e : a = s
        · subst e; simp [lookup_cons_atom]
        · simp [lookup_cons_atom, e]
    · obtain ⟨l', run, sl', mem, look⟩ := store_dict a hq st
      have cmp' : Term.compare (Term.fuel (.atom b) (.atom a)) (.atom b) (.atom a) = .lt := Lynx.Term.compare_gt_iff_lt.mp cmp
      refine ⟨(.atom b, v) :: l', ?_, dictV_cons ⟨b, rfl⟩ hv sl' fun e me => ?_, fun e me => ?_, fun s => ?_⟩
      · rw [Erlang.orddict.«store/3».eq_def]
        simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp] at run ⊢
        simp [run]
      · rcases mem e me with rfl | me
        · exact cmp'
        · exact hd e me
      · rcases List.mem_cons.mp me with rfl | me
        · exact Or.inr List.mem_cons_self
        · exact (mem e me).imp id (List.mem_cons_of_mem _)
      · by_cases e : b = s
        · subst e
          have ne : a ≠ b := fun h => by subst h; simp at cmp
          simp [lookup_cons_atom, ne]
        · simp [lookup_cons_atom, e, look]

/-- `orddict:erase/2` on a sorted dictionary of atoms. -/
theorem erase_dict {Q : Term × Term → Prop} (a : String) :
    ∀ {l : List (Term × Term)}, DictV Q l → ∃ l', Erlang.orddict.«erase/2» (.atom a) (fieldsTerm l) = .ok (fieldsTerm l') ∧
      DictV Q l' ∧ (∀ e ∈ l', e ∈ l) ∧
      ∀ s, mapLookup l' (.atom s) = if a = s then none else mapLookup l (.atom s)
  | [], _ => by
    refine ⟨[], ?_, ⟨by simp, by simp⟩, by simp, fun s => by simp [mapLookup]⟩
    rw [Erlang.orddict.«erase/2».eq_def]; simp [fieldsTerm, Term.list]
  | (k, v) :: t, sl => by
    obtain ⟨b, rfl⟩ := (sl.1 _ List.mem_cons_self).1
    have hv := (sl.1 _ List.mem_cons_self).2
    have st := dictV_tail sl
    have hd : ∀ e ∈ t, Term.compare (Term.fuel (.atom b) e.1) (.atom b) e.1 = .lt := (List.pairwise_cons.mp sl.2).1
    -- Keys after the head are not the head.
    have notIn : ∀ c, Term.compare (Term.fuel (.atom c) (.atom b)) (.atom c) (.atom b) ≠ .gt → mapLookup t (.atom c) = none := by
      intro c hc
      cases h : mapLookup t (.atom c) with
      | none => rfl
      | some f =>
        exfalso
        obtain ⟨e, me, e₁, -⟩ := lookup_some_mem h
        have lt := hd e me
        rw [e₁] at lt
        exact hc (Lynx.Term.compare_gt_iff_lt.mpr lt)
    rcases cmp : Term.compare (Term.fuel (.atom a) (.atom b)) (.atom a) (.atom b)
    · refine ⟨(.atom b, v) :: t, ?_, sl, fun e me => me, fun s => ?_⟩
      · rw [Erlang.orddict.«erase/2».eq_def]
        simp [fieldsTerm, Term.list, Erlang.erlang.«</2», cmp]
      · by_cases e : a = s
        · subst e
          have ne : a ≠ b := fun h => by subst h; simp at cmp
          rw [ite_eq_left rfl, lookup_cons_atom, ite_eq_right (Ne.symm ne), notIn a (by rw [cmp]; simp)]
        · rw [ite_eq_right e]
    · have ab : a = b := Std.compare_eq_iff_eq.mp (by rw [← atoms_cmp]; exact cmp)
      subst ab
      refine ⟨t, ?_, st, fun e me => List.mem_cons_of_mem _ me, fun s => ?_⟩
      · rw [Erlang.orddict.«erase/2».eq_def]
        simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2»]
      · by_cases e : a = s
        · subst e; simp [notIn a (by simp)]
        · simp [lookup_cons_atom, e]
    · obtain ⟨l', run, sl', mem, look⟩ := erase_dict a st
      refine ⟨(.atom b, v) :: l', ?_, dictV_cons ⟨b, rfl⟩ hv sl' fun e me => hd e (mem e me),
        fun e me => ?_, fun s => ?_⟩
      · rw [Erlang.orddict.«erase/2».eq_def]
        simp [fieldsTerm, Term.list, Erlang.erlang.«</2», Erlang.erlang.«>/2», cmp] at run ⊢
        simp [run]
      · rcases List.mem_cons.mp me with rfl | me
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem e me)
      · by_cases e : b = s
        · subst e
          have ne : a ≠ b := fun h => by subst h; simp at cmp
          simp [lookup_cons_atom, ne]
        · simp [lookup_cons_atom, e, look]

/-- Entries of domain dictionaries. -/
abbrev DomQ (E : Term → Prop) (e : Term × Term) : Prop := (∃ s, e.1 = .atom s ∧ s ∈ domainKinds) ∧ E e.2

theorem domsV_iff {dl : List (Term × Term)} : DomsV E dl ↔ DictV (DomQ E) dl :=
  ⟨fun h => ⟨fun e me => ⟨by obtain ⟨⟨s, e₁, -⟩, -⟩ := h.1 e me; exact ⟨s, e₁⟩, h.1 e me⟩, h.2⟩,
   fun h => ⟨fun e me => (h.1 e me).2, h.2⟩⟩

/-- Every kind with `term()`, as domains. -/
theorem allTerm_doms (ef : LB E Ty V den K) : DomsV E (domainKinds.map fun k => (.atom k, .atom "term")) := by
  refine ⟨fun e me => ?_, ?_⟩
  · obtain ⟨k, mk, rfl⟩ := List.mem_map.mp me
    exact ⟨⟨k, rfl, mk⟩, ef.term⟩
  · have := kinds_sorted
    simp only [domainKinds, List.map] at this ⊢
    simpa [List.pairwise_map] using this

/-- `map_replace_domain/3` sets the type a tag gives a kind. -/
theorem replace_domain_any (ef : LB E Ty V den K) {tag : Term} (g : TagV E tag) {d : String} (hd : d ∈ domainKinds)
    {type : Term} (hty : E type) :
    ∃ T, (∀ m, Elixir.Module.Types.Descr.«map_replace_domain/3» (D (m + 1)) tag (.atom d) type = .ok T) ∧ TagV E T ∧
      ∀ kind ∈ domainKinds, ∀ x, den (tagType T kind) x ↔ if kind = d then den type x else den (tagType tag kind) x := by
  have nn : ∀ x, ¬den (.map []) x := fun x h => ef.den_none x h
  have drop : Term.compare (Term.fuel type (.map [])) type (.map []) = .eq → ∀ x, ¬den type x := fun e x h =>
    nn x (ef.resp ef.none hty (Lynx.Term.compare_eq_symm e) h)
  -- Storing into domains.
  have store : ∀ dl, DomsV E dl → ∃ T, Erlang.orddict.«store/3» (.atom d) type (fieldsTerm dl) = .ok T ∧ TagV E T ∧
      ∀ kind ∈ domainKinds, ∀ x, den (tagType T kind) x ↔
        if kind = d then den type x else den (tagType (fieldsTerm dl) kind) x := fun dl dv => by
    obtain ⟨l', run, sl', -, look⟩ := store_dict (Q := DomQ E) d ⟨⟨d, rfl, hd⟩, hty⟩ (domsV_iff.mp dv)
    refine ⟨_, run, Or.inr (Or.inr ⟨l', rfl, domsV_iff.mpr sl'⟩), fun kind mk x => ?_⟩
    rw [tagType_dom, tagType_dom, look]
    by_cases k : kind = d
    · subst k; simp
    · simp [k, Ne.symm k]
  rcases g with rfl | rfl | ⟨dl, rfl, dv⟩
  · by_cases tt : type = .atom "term"
    · subst tt
      refine ⟨.atom "open", fun m => ?_, Or.inl rfl, fun kind _ x => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_replace_domain/3».eq_def]; rfl
      · by_cases k : kind = d <;> simp [k, tagType, ef.den_term x]
    · obtain ⟨T, rT, gT, sT⟩ := store _ (allTerm_doms ef)
      refine ⟨T, fun m => ?_, gT, fun kind mk x => (sT kind mk x).trans ?_⟩
      · have hA := all_term_run "-map_replace_domain/3-anonymous-0-" (Or.inr rfl) m
        simp only [allTerm] at hA rT
        rw [Elixir.Module.Types.Descr.«map_replace_domain/3».eq_def]
        split
        · rename_i h; exact absurd rfl (by cases h; exact tt)
        · simp only [pure_bind] at hA ⊢
          simp only [domainKinds, List.map] at hA rT
          rw [hA, Lynx.Except.ok_bind, rT]
        all_goals simp_all
      · by_cases k : kind = d
        · simp [k]
        · simp only [k, ↓reduceIte, tagType_dom, lookup_term_map mk]
          simp [tagType, ef.den_term x]
  · by_cases e : Term.compare (Term.fuel type (.map [])) type (.map []) = .eq
    · refine ⟨.atom "closed", fun m => ?_, Or.inr (Or.inl rfl), fun kind _ x => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_replace_domain/3».eq_def]; simp [eqq_val, e, boolAtom]
      · by_cases k : kind = d <;> simp [k, tagType, nn, drop e]
    · refine ⟨fieldsTerm [(.atom d, type)], fun m => ?_, Or.inr (Or.inr ⟨_, rfl, ?_⟩), fun kind mk x => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_replace_domain/3».eq_def]
        simp [eqq_val, e, boolAtom, usort_cons_nil, Erlang.lists.«map/2», Erlang.lists.«map_1/2»,
          Erlang.erlang.«is_function/2», fieldsTerm, Term.list,
          Erlang.program.«Elixir.Module.Types.Descr:-map_replace_domain/3-anonymous-1-/1».pure,
          Elixir.Module.Types.Descr.«-map_replace_domain/3-anonymous-1-/2»]
      · exact ⟨fun e me => by simp at me; subst me; exact ⟨⟨d, rfl, hd⟩, hty⟩, by simp⟩
      · rw [tagType_dom]
        by_cases k : kind = d
        · subst k; simp [lookup_cons_atom]
        · simp [k, mapLookup, tagType, nn]
  · have notAtom : ∀ a : String, fieldsTerm dl ≠ .atom a := fun a h => fieldsTerm_ne_atom dl a h
    by_cases e : Term.compare (Term.fuel type (.map [])) type (.map []) = .eq
    · obtain ⟨l', run, sl', -, look⟩ := erase_dict (Q := DomQ E) d (domsV_iff.mp dv)
      refine ⟨fieldsTerm l', fun m => ?_, Or.inr (Or.inr ⟨l', rfl, domsV_iff.mpr sl'⟩), fun kind mk x => ?_⟩
      · rw [Elixir.Module.Types.Descr.«map_replace_domain/3».eq_def]
        cases dl with
        | nil =>
          simp [fieldsTerm, Term.list, Erlang.erlang.«is_list/1», eqq_val, e, boolAtom]
          simpa [fieldsTerm, Term.list] using run
        | cons hd' tl =>
          simp [fieldsTerm, Term.list, Erlang.erlang.«is_list/1», eqq_val, e, boolAtom]
          simpa [fieldsTerm] using run
      · rw [tagType_dom, tagType_dom, look]
        by_cases k : kind = d
        · subst k; simp [nn, drop e]
        · simp [k, Ne.symm k]
    · obtain ⟨T, rT, gT, sT⟩ := store dl dv
      refine ⟨T, fun m => ?_, gT, sT⟩
      rw [Elixir.Module.Types.Descr.«map_replace_domain/3».eq_def]
      cases dl with
      | nil =>
        simp [fieldsTerm, Term.list, Erlang.erlang.«is_list/1», eqq_val, e, boolAtom]
        simpa [fieldsTerm, Term.list] using rT
      | cons hd' tl =>
        simp [fieldsTerm, Term.list, Erlang.erlang.«is_list/1», eqq_val, e, boolAtom]
        simpa [fieldsTerm] using rT

/-- Absent, or a value outside a type. -/
def OutV (den : Term → V → Prop) (v : Term) (o : Option V) : Prop := o = none ∨ ∃ x, o = some x ∧ ¬den v x

/-- The field `map_update_box_unset/4` gives a named key. -/
def unsetField (ks : List String) (nt : Term) (s : String) : Term :=
  if s ∈ ks then .tuple #[nt, .atom "true"] else .tuple #[.atom "term", .atom "true"]

/-- The fields of `map_update_box_unset/4`: the updated keys may hold values outside the type, other named keys
anything. -/
theorem unset_fields (ef : LB E Ty V den K) (ks : List String) {nt : Term} (hnt : E nt) (R : List Term)
    (hR : ∀ r ∈ R, ∃ s, r = .atom s) :
    ∃ l, (∀ m, Erlang.lists.«foldl/3» (D (m + 1)) (.function false "Elixir.Module.Types.Descr" "-map_update_box_unset/4-fun-1-" 2
        #[Term.list (ks.map Term.atom), nt]) .nil (Term.list R) = .ok (fieldsTerm l)) ∧ FieldsV E l ∧
      ∀ s, (.atom s ∈ R → mapLookup l (.atom s) = some (unsetField ks nt s)) ∧
        (.atom s ∉ R → mapLookup l (.atom s) = none) := by
  obtain ⟨r, ⟨l, rfl, sl, look⟩, run⟩ := foldl_rel_atU (K := 0) "Elixir.Module.Types.Descr"
    "-map_update_box_unset/4-fun-1-" #[Term.list (ks.map Term.atom), nt]
    (fun pre a => ∃ l, a = fieldsTerm l ∧ FieldsV E l ∧ ∀ s, (.atom s ∈ pre → mapLookup l (.atom s) = some (unsetField ks nt s)) ∧
        (.atom s ∉ pre → mapLookup l (.atom s) = none)) R
    (fun pre x a mx ⟨l, ha, sl, look⟩ => by
      subst ha
      obtain ⟨s, rfl⟩ := hR x mx
      have hf : FieldValue E (unsetField ks nt s) := by
        unfold unsetField; split
        · exact ⟨nt, Bool.true, rfl, hnt⟩
        · exact ⟨_, Bool.true, rfl, ef.term⟩
      obtain ⟨l', rl', sl', -, look'⟩ := store_val s hf sl
      refine ⟨_, ⟨l', rfl, sl', fun s' => ⟨fun m' => ?_, fun m' => ?_⟩⟩, fun m _ => ?_⟩
      · rw [look' s']
        by_cases e : s = s'
        · subst e; simp
        · rw [ite_eq_right e]
          exact (look s').1 (by
            rcases List.mem_append.mp m' with m' | m'
            · exact m'
            · simp at m'; exact absurd m'.symm e)
      · rw [look' s']
        have e : s ≠ s' := fun h => m' (by simp [h])
        rw [ite_eq_right e]
        exact (look s').2 (fun h => m' (List.mem_append_left _ h))
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_box_unset/4-fun-1-/2».pure]
        have mem := member_atoms s ks
        by_cases sk : s ∈ ks
        · simp [Elixir.Module.Types.Descr.«-map_update_box_unset/4-fun-1-/4», mem, sk, Term.true]
          simpa [unsetField, sk] using rl'
        · simp [Elixir.Module.Types.Descr.«-map_update_box_unset/4-fun-1-/4», mem, sk, Term.false]
          simpa [unsetField, sk] using rl')
    (fieldsTerm []) ⟨[], rfl, ⟨by simp, by simp⟩, fun s => ⟨by simp, fun _ => by simp [mapLookup]⟩⟩
  exact ⟨l, fun m => by simpa [fieldsTerm, Term.list] using run (m + 1) (by omega), sl, look⟩

/-- What a tag allows at a kind, from the values its type holds. -/
theorem tagSem_iff (ef : LB E Ty V den K) {tag : Term} (g : TagV E tag) (kind : String) (o : Option V) :
    TagSem den tag kind o ↔ o = none ∨ ∃ x, o = some x ∧ den (tagType tag kind) x := by
  cases o with
  | none => simp [tagSem_none]
  | some x => simp [tagSem_some ef.ob (TagV.mono (fun _ h => ef.up h) g)]

/-- The maps of `map_update_box_unset/4` with the domains `Ds`: the updated named keys, the atoms that are not named
when the atom domain is updated, and the keys of the other domains, are absent or hold a value outside the type. -/
def UnsetSemD (den : Term → V → Prop) (ks AK Ds : List String) (v : Term) (w : MW V) : Prop :=
  (∀ s, (s ∈ ks ∨ ("atom" ∈ Ds ∧ s ∉ ks ∧ s ∉ AK)) → OutV den v (w (.atom s))) ∧
    ∀ k i, domKind k ∈ Ds → OutV den v (w (.dom k i))

/-- The tag of `map_update_box_unset/4`: the type at the given domains, anything elsewhere. -/
theorem unset_tag (ef : LB E Ty V den K) {nt : Term} (hnt : E nt) (Ds : List String)
    (hD : ∀ d ∈ Ds, d ∈ domainKinds) :
    ∃ T, (∀ m, Erlang.lists.«foldl/3» (D (m + 2))
        (.function false "Elixir.Module.Types.Descr" "-map_update_box_unset/4-fun-0-" 2 #[nt]) (.atom "open")
        (Term.list (Ds.map Term.atom)) = .ok T) ∧ TagV E T ∧
      ∀ kind ∈ domainKinds, ∀ x, den (tagType T kind) x ↔ (kind ∈ Ds → den nt x) := by
  obtain ⟨T, ⟨gT, sT⟩, run⟩ := foldl_rel_atU (K := 2) "Elixir.Module.Types.Descr"
    "-map_update_box_unset/4-fun-0-" #[nt]
    (fun pre a => TagV E a ∧ ∀ kind ∈ domainKinds, ∀ x, den (tagType a kind) x ↔ (.atom kind ∈ pre → den nt x))
    (Ds.map Term.atom)
    (fun pre x a mx ⟨g, sa⟩ => by
      obtain ⟨d, md, rfl⟩ := List.mem_map.mp mx
      obtain ⟨T', rT', gT', sT'⟩ := replace_domain_any ef g (hD d md) hnt
      refine ⟨T', ⟨gT', fun kind mk x => ?_⟩, fun m hm => ?_⟩
      · rw [sT' kind mk x]
        by_cases e : kind = d
        · subst e; simp
        · simp only [e, ↓reduceIte]
          rw [sa kind mk x]
          simp [e]
      · obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
        rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_box_unset/4-fun-0-/2».pure]
        simpa [Elixir.Module.Types.Descr.«-map_update_box_unset/4-fun-0-/3»] using rT' j)
    (.atom "open") ⟨Or.inl rfl, fun kind _ x => by simp [tagType, ef.den_term x]⟩
  exact ⟨T, fun m => run (m + 2) (by omega), gT, fun kind mk x => by rw [sT kind mk x]; simp⟩

/-- `map_update_box_unset/4` on the updated keys, the updated domains, and the named atoms. -/
theorem box_unsetD (ef : LC E E' Ty V den K) (ks AK Ds : List String)
    (hD : ∀ d ∈ Ds, d ∈ domainKinds) {v : Term} (hv : E v) (sv : v = .atom "term" ∨ ∃ Z, v = .map Z) :
    ∃ b, (∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«map_update_box_unset/4» (D (m + 2)) (Term.list (ks.map Term.atom))
        (Term.list (Ds.map Term.atom)) (Term.list (AK.map Term.atom)) v = .ok b) ∧ MField E' b ∧ LitsLe 1 b ∧
      ∀ w, denMF Ty den b w = Bool.true ↔ UnsetSemD den ks AK Ds v w := by
  obtain ⟨nt, rnt, hnt, snt⟩ := opt_neg_val ef hv sv
  obtain ⟨T, rT, gT, sT⟩ := unset_tag ef.lb' hnt Ds hD
  obtain ⟨R, rR, -, mR⟩ := usort_atoms (ks.map Term.atom ++ AK.map Term.atom) (fun k mk => by
    rcases List.mem_append.mp mk with mk | mk <;> obtain ⟨s, -, rfl⟩ := List.mem_map.mp mk <;> exact ⟨s, rfl⟩)
  obtain ⟨l, rl, sl, look⟩ := unset_fields ef.lb' ks hnt R (fun r mr => by
    have := (mR r).mp mr
    rcases List.mem_append.mp this with mk | mk <;> obtain ⟨s, -, rfl⟩ := List.mem_map.mp mk <;> exact ⟨s, rfl⟩)
  obtain ⟨b, rb, fb, lb, sb⟩ := map_new_leaf ef.lb' gT sl
  refine ⟨b, fun m hm => ?_, fb, lb, fun w => (sb w).trans ?_⟩
  · simp [Elixir.Module.Types.Descr.«map_update_box_unset/4», rnt (m + 2) (by omega), rT m, rR, rl (m + 1), rb]
  · have inR : ∀ s, .atom s ∈ R ↔ s ∈ ks ∨ s ∈ AK := fun s => by
      rw [mR]; simp
    rw [msem_keys]
    constructor
    · intro h
      refine ⟨fun s hs => ?_, fun k i dk => ?_⟩
      · have := h (.atom s)
        simp only [KeyAllow, FSem] at this
        by_cases r : .atom s ∈ R
        · rw [(look s).1 r] at this
          have sk : s ∈ ks := by
            rcases hs with hs | ⟨-, hs, ha⟩
            · exact hs
            · exact absurd ((inR s).mp r) (by simp [hs, ha])
          simp only [unsetField, sk, ↓reduceIte] at this
          rw [show (Term.atom "true") = boolAtom Bool.true from rfl, fieldSem_mk] at this
          rcases this with ⟨h, -⟩ | ⟨x, h, hx⟩
          · exact Or.inl h
          · exact Or.inr ⟨x, h, (snt x).mp hx⟩
        · rw [(look s).2 r] at this
          simp only at this
          have ua : "atom" ∈ Ds := by
            rcases hs with hs | ⟨hu, -⟩
            · exact absurd ((inR s).mpr (Or.inl hs)) r
            · exact hu
          rcases (tagSem_iff ef.lb' gT "atom" _).mp this with h | ⟨x, h, hx⟩
          · exact Or.inl h
          · exact Or.inr ⟨x, h, (snt x).mp ((sT "atom" (by simp [domainKinds]) x).mp hx ua)⟩
      · have := h (.dom k i)
        simp only [KeyAllow] at this
        rcases (tagSem_iff ef.lb' gT _ _).mp this with h | ⟨x, h, hx⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, h, (snt x).mp ((sT _ (domKind_mem k) x).mp hx dk)⟩
    · intro ⟨h, hd⟩ q
      cases q with
      | atom s =>
        simp only [KeyAllow, FSem]
        by_cases r : .atom s ∈ R
        · rw [(look s).1 r]
          simp only
          unfold unsetField
          by_cases sk : s ∈ ks
          · simp only [sk, ↓reduceIte]
            rw [show (Term.atom "true") = boolAtom Bool.true from rfl, fieldSem_mk]
            rcases h s (Or.inl sk) with h | ⟨x, h, hx⟩
            · exact Or.inl ⟨h, rfl⟩
            · exact Or.inr ⟨x, h, (snt x).mpr hx⟩
          · simp only [sk, ↓reduceIte]
            rw [show (Term.atom "true") = boolAtom Bool.true from rfl, fieldSem_mk]
            cases w (.atom s) with
            | none => exact Or.inl ⟨rfl, rfl⟩
            | some x => exact Or.inr ⟨x, rfl, ef.den_term x⟩
        · rw [(look s).2 r]
          simp only
          rw [tagSem_iff ef.lb' gT]
          cases o : w (.atom s) with
          | none => exact Or.inl rfl
          | some x =>
            refine Or.inr ⟨x, rfl, (sT "atom" (by simp [domainKinds]) x).mpr fun hu => ?_⟩
            have nk : s ∉ ks ∧ s ∉ AK := by
              constructor <;> intro m' <;> exact r ((inR s).mpr (by simp [m']))
            rcases h s (Or.inr ⟨hu, nk⟩) with h | ⟨y, h, hy⟩
            · rw [o] at h; cases h
            · rw [o] at h; cases h; exact (snt x).mpr hy
      | dom k i =>
        simp only [KeyAllow]
        rw [tagSem_iff ef.lb' gT]
        cases o : w (.dom k i) with
        | none => exact Or.inl rfl
        | some x =>
          refine Or.inr ⟨x, rfl, (sT _ (domKind_mem k) x).mpr fun dk => ?_⟩
          rcases hd k i dk with h | ⟨y, h, hy⟩
          · rw [o] at h; cases h
          · rw [o] at h; cases h; exact (snt x).mpr hy

theorem map_atom_inj : ∀ {A B : List String}, A.map Term.atom = B.map Term.atom → A = B
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: A, b :: B, h => by
    simp only [List.map_cons, List.cons.injEq, Term.atom.injEq] at h
    rw [h.1, map_atom_inj h.2]

/-- The named keys of `map_update_box/6`: the atom keys and those the lines name, sorted. -/
theorem box_named (lines : List Term) (hl : ∀ L ∈ lines, MLine E L) (AK : List String) :
    ∃ NK : List String, NK.Nodup ∧ SAK (NK.map Term.atom) ∧ (∀ s ∈ AK, s ∈ NK) ∧
      (∀ L ∈ lines, ∀ s, LineNames L s → s ∈ NK) ∧ (∀ s ∈ NK, s ∈ AK ∨ ∃ L ∈ lines, LineNames L s) ∧
      ∀ m, ∃ X : List Term, Erlang.lists.«foldl/3» (D (m + 3))
          (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-3-" 2 #[]) (Term.list (AK.map Term.atom))
          (Term.list lines) = .ok (Term.list X) ∧
        Erlang.lists.«usort/1» (Term.list X) = .ok (Term.list (NK.map Term.atom)) := by
  have per : ∀ m,
      ∃ (X : List Term) (NK : List String), Erlang.lists.«foldl/3» (D (m + 3))
            (.function false "Elixir.Module.Types.Descr" "-map_update_box/6-fun-3-" 2 #[]) (Term.list (AK.map Term.atom))
            (Term.list lines) = .ok (Term.list X) ∧
          Erlang.lists.«usort/1» (Term.list X) = .ok (Term.list (NK.map Term.atom)) ∧ NK.Nodup ∧ SAK (NK.map Term.atom) ∧
        (∀ s ∈ AK, s ∈ NK) ∧ (∀ L ∈ lines, ∀ s, LineNames L s → s ∈ NK) ∧
        ∀ s ∈ NK, s ∈ AK ∨ ∃ L ∈ lines, LineNames L s := fun m => by
    obtain ⟨X, rX, hacc, hn, hk⟩ := box_names (E := E) m lines hl (AK.map Term.atom)
    have atoms : ∀ k ∈ X, ∃ s, k = .atom s := fun k mk => by
      rcases hk k mk with mk | ⟨L, -, s, rfl, -⟩
      · obtain ⟨s, -, rfl⟩ := List.mem_map.mp mk; exact ⟨s, rfl⟩
      · exact ⟨s, rfl⟩
    obtain ⟨R, rR, sR, mR⟩ := usort_atoms X atoms
    obtain ⟨NK, rfl⟩ : ∃ NK : List String, R = NK.map Term.atom := by
      have aR : ∀ r ∈ R, ∃ s, r = .atom s := fun r mr => atoms r ((mR r).mp mr)
      clear rR sR mR
      induction R with
      | nil => exact ⟨[], rfl⟩
      | cons r rs ih =>
        obtain ⟨s, rfl⟩ := aR r List.mem_cons_self
        obtain ⟨B, rfl⟩ := ih fun x mx => aR x (List.mem_cons_of_mem _ mx)
        exact ⟨s :: B, rfl⟩
    refine ⟨X, NK, rX, rR, ?_, sR, fun s ms => ?_, fun L mL s hs => ?_, fun s ms => ?_⟩
    · have := List.Pairwise.imp (fun h e => cmp_lt_ne h e) sR
      exact (List.pairwise_map.mp this).imp fun h e => h (by rw [e])
    · have := (mR (.atom s)).mpr (hacc _ (List.mem_map_of_mem ms))
      simpa using this
    · have := (mR (.atom s)).mpr (hn L mL s hs)
      simpa using this
    · rcases hk _ ((mR (.atom s)).mp (List.mem_map_of_mem ms)) with h | ⟨L, mL, s', e, hs⟩
      · exact Or.inl (by simpa using h)
      · cases e; exact Or.inr ⟨L, mL, hs⟩
  obtain ⟨-, NK, -, -, nd, sa, ak, ln, or⟩ := per 0
  refine ⟨NK, nd, sa, ak, ln, or, fun m => ?_⟩
  obtain ⟨X', NK', rX', rNK', -, sa', ak', ln', or'⟩ := per m
  have e : NK' = NK := map_atom_inj (sak_uniq sa' sa fun x => by
    constructor <;> intro hx <;> obtain ⟨s, ms, rfl⟩ := List.mem_map.mp hx <;> refine List.mem_map_of_mem ?_
    · rcases or' s ms with h | ⟨L, mL, h⟩
      · exact ak s h
      · exact ln L mL s h
    · rcases or s ms with h | ⟨L, mL, h⟩
      · exact ak' s h
      · exact ln' L mL s h)
  subst e
  exact ⟨X', rX', rNK'⟩

/-- A tag that compares equal to every kind with `term()` allows any value at every kind. -/
theorem allTerm_full (ef : LB E Ty V den K) {T : Term} (g : TagV E T)
    (e : Term.compare (Term.fuel T allTerm) T allTerm = .eq) : ∀ kind ∈ domainKinds, ∀ x, den (tagType T kind) x := by
  intro kind mk x
  rcases g with rfl | rfl | ⟨dl, rfl, dv⟩
  · simp [tagType, ef.den_term x]
  · exfalso
    simp only [allTerm, domainKinds, List.map, fieldsTerm, Term.list] at e
    rw [Lynx.Term.compare_step] at e; simp [Lynx.Term.Compare.compareStep] at e
  · obtain ⟨t', lt', ct⟩ := fields_cmp_lookup dl _ (fun e me => ⟨_, (dv.1 e me).1.choose_spec.1⟩) e kind
      (.atom "term") (lookup_term_map mk)
    rw [tagType_dom, lt']
    obtain ⟨e', me', rfl⟩ := lookup_mem lt'
    exact ef.resp (dv.1 e' me').2 ef.term ct (ef.den_term x)

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs
variable {nd : Term} {E E' Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}
section
variable {Safe : List (Term × Term) → Prop}

theorem keyStrs_mem {l : List (Term × Term)} {s : String} : s ∈ keyStrs l ↔ ∃ e ∈ l, e.1 = .atom s := by
  induction l with
  | nil => simp [keyStrs]
  | cons e t ih =>
    obtain ⟨k, v⟩ := e
    simp only [keyStrs, List.filterMap_cons] at ih ⊢
    cases k <;> simp [ih, eq_comm]

end
end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs
variable {nd : Term} {E E' Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- Keys of the negated literals of a line. -/
def litStrs : Term → List String
  | .tuple ⟨[_, _, f]⟩ => keyStrs (domFields f)
  | _ => []

def negStrs (negs : List Term) : List String := negs.flatMap litStrs

theorem negStrs_mem {negs : List Term} {k : Int} {t : Term} {l : List (Term × Term)}
    (h : .tuple #[.integer k, t, fieldsTerm l] ∈ negs) : ∀ s ∈ keyStrs l, s ∈ negStrs negs := fun s ms =>
  List.mem_flatMap.mpr ⟨_, h, by simpa [litStrs, domFields_fieldsTerm] using ms⟩

/-- A line allows at an atom it does not name, in its fields or negations, whatever its tag allows there. -/
theorem line_at {tag : Term} {l : List (Term × Term)} {negs : List Term} {w₀ : MW V}
    (h₀ : InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) w₀) (lits : ∀ t ∈ negs, MapLitV E t)
    {s : String} (sl : s ∉ keyStrs l) (sn : s ∉ negStrs negs) {o : Option V} (ho : TagSem den tag "atom" o) :
    ∃ w, InMLine den (.tuple #[tag, fieldsTerm l, Term.list negs]) w ∧ w (.atom s) = o := by
  obtain ⟨hm, hn⟩ := inMLine_iff.mp h₀
  let M := ((keyStrs l ++ negStrs negs ++ [s]).map String.length).foldr max 0
  have fr : ∀ c ∈ freshStrs M (negs.length + 1), c ∉ keyStrs l ++ negStrs negs ++ [s] := fun c mc m => by
    have := le_maxLen _ c m; have := freshStrs_len mc; omega
  obtain ⟨κ, mκ, out⟩ := survive_set (den := den) o negs hn ((freshStrs M (negs.length + 1)).map MKey.atom)
    (List.Pairwise.map MKey.atom (fun _ _ ne e => ne (MKey.atom.inj e)) (freshStrs_nodup M _))
    (by simp [freshStrs_length])
  obtain ⟨c, mc, rfl⟩ := List.mem_map.mp mκ
  have cl : c ∉ keyStrs l := fun m => fr c mc (by simp [m])
  have cn : c ∉ negStrs negs := fun m => fr c mc (by simp [m])
  have cs : c ≠ s := fun e => fr c mc (by simp [e])
  -- The map with the value at the fresh key, then swapped to the key.
  have hm' : MSem den tag l (setW (.atom c) o w₀) := msem_keys.mpr fun κ' => by
    by_cases e : κ' = .atom c
    · subst e
      simp only [KeyAllow, FSem, setW, ↓reduceIte, lookup_fresh' cl]
      exact ho
    · simpa [setW, e] using msem_keys.mp hm κ'
  refine ⟨swapW s c (setW (.atom c) o w₀), inMLine_iff.mpr ⟨?_, fun N mN hN => ?_⟩, by simp [swapW, setW]⟩
  · exact (msem_swapW_iff (lookup_fresh' sl) (lookup_fresh' cl)).mpr hm'
  · obtain ⟨k, t, l', rfl, -, -⟩ := lits N mN
    have s' : s ∉ keyStrs l' := fun m => sn (negStrs_mem mN s m)
    have c' : c ∉ keyStrs l' := fun m => cn (negStrs_mem mN c m)
    rw [nsem_lit, msem_swapW_iff (lookup_fresh' s') (lookup_fresh' c'), ← nsem_lit] at hN
    exact out _ mN hN

theorem domKind_inj {k k' : Fin 11} (h : domKind k = domKind k') : k = k' := by
  revert k k'; decide

/-- Values maps hold at a key, or its absence. -/
def Old (M : MW V → Prop) (κ : MKey) (o : Option V) : Prop := ∃ u, M u ∧ u κ = o

/-- The atoms of a negated set, as strings. -/
def setStrs (N : List (Term × Term)) : List String := keyStrs (mapEntries N)

theorem setStrs_mem {N : List (Term × Term)} {s : String} : s ∈ setStrs N ↔ mapLookup N (.atom s) ≠ none := by
  have h := mapLookup_isSome (mapEntries N) (.atom s)
  rw [mapLookup_mapEntries] at h
  rw [setStrs, keyStrs_mem]
  constructor
  · rintro ⟨e, me, ee⟩ hn
    have := h.mpr ⟨e, me, by rw [ee]; exact compareExact_self _⟩
    rw [hn] at this; simp at this
  · intro hn
    obtain ⟨e, me, ee⟩ := h.mp (Option.isSome_iff_ne_none.mpr hn)
    exact ⟨e, me, (compareExact_eq_atom _ _).mp (compareExact_eq_symm ee)⟩

/-- A domain update of `map_update_widen/3`: a kind, the tag's type there, and the new type, holding the values `P`
gives the kind. -/
def DomUpdP (E : Term → Prop) (den : Term → V → Prop) (tag : Term) (P : String → V → Prop) (d : String) (u : Term) :
    Prop :=
  ∃ nt, u = .tuple #[.atom d, tagType tag d, nt] ∧ E nt ∧ ∀ x, den nt x ↔ P d x

/-- The step of `map_widen_domains/3`, with the type of the tag at the kind. -/
theorem widen_dom_eval {tag0 : Term} (g0 : TagV E tag0) (dsp : Dispatcher) (negT old new acc : Term) (d : String) :
    Elixir.Module.Types.Descr.«-map_widen_domains/3-fun-0-/4» dsp tag0 negT (.tuple #[.atom d, old, new]) acc = (do
      let s ← Lynx.Except.andAlso (pure negT) (do
        let x ← Elixir.Module.Types.Descr.«subtype?/2» dsp old (tagType tag0 d)
        Erlang.erlang.«not/1» x) true
      let _ok : Term ← Lynx.Except.guard (Except.ok (s.isMember [Term.atom "false", Term.atom "nil"]))
        (fun _ => (pure (Term.atom "ok") : Except Exception Term))
        (fun _ => Except.error (Lynx.Exception.throw (Term.atom "discard")))
      let u ← Elixir.Module.Types.Descr.«opt_union/2» dsp (tagType tag0 d) new
      Elixir.Module.Types.Descr.«map_replace_domain/3» dsp acc (.atom d) u) := by
  rcases g0 with rfl | rfl | ⟨dl, rfl, dv⟩
  · simp [Elixir.Module.Types.Descr.«-map_widen_domains/3-fun-0-/4», tagType]
  · simp [Elixir.Module.Types.Descr.«-map_widen_domains/3-fun-0-/4», tagType]
  · have fd := find_dom d dv
    have ne := fieldsTerm_ne_atom dl
    have il := is_list_fieldsTerm dl
    have gt : Elixir.Module.Types.Descr.«fields_get/3» (fieldsTerm dl) (.atom d) (.map []) = .ok (tagType (fieldsTerm dl) d) := by
      rw [tagType_dom]
      simp [Elixir.Module.Types.Descr.«fields_get/3», fd]
      cases mapLookup dl (.atom d) <;> rfl
    generalize tagType (fieldsTerm dl) d = TT at gt ⊢
    generalize fieldsTerm dl = T at fd ne il gt
    rw [Elixir.Module.Types.Descr.«-map_widen_domains/3-fun-0-/4».eq_def]
    simp only
    split
    · exact absurd rfl (ne _)
    · exact absurd rfl (ne _)
    · simp [il, gt]

/-- Whether a negation's tag contains the line's old values at a kind. -/
def SubAt (den : Term → V → Prop) (tagL tag0 : Term) (d : String) : Prop :=
  ∀ x, den (tagType tagL d) x → den (tagType tag0 d) x

/-- What a widened tag allows at the keys of a kind: what the tag allows, or, at the updated kinds, a value of the
type. -/
def WTagP (den : Term → V → Prop) (tag : Term) (Ds : List String) (P : String → V → Prop) (kind : String) (o : Option V) : Prop :=
  o = none ∨ ∃ x, o = some x ∧ (den (tagType tag kind) x ∨ (kind ∈ Ds ∧ P kind x))

/-- Maps of a literal whose tag is widened at some kinds. -/
def WMSemP (den : Term → V → Prop) (tag : Term) (l : List (Term × Term)) (Ds : List String) (P : String → V → Prop) (w : MW V) : Prop :=
  (∀ s, FSem den tag l s (w (.atom s))) ∧ ∀ k i, WTagP den tag Ds P (domKind k) (w (.dom k i))

/-- A tag widened at kinds other than atoms holds the maps of the widened literal. -/
theorem msem_widen (ob : OptBase E V den K) {tag r : Term} (g : TagV E tag) (gr : TagV E r) {Ds : List String}
    (hA : "atom" ∉ Ds) {P : String → V → Prop}
    (sr : ∀ kind ∈ domainKinds, ∀ x, den (tagType r kind) x ↔
      if kind ∈ Ds then den (tagType tag kind) x ∨ P kind x else den (tagType tag kind) x)
    (l : List (Term × Term)) (w : MW V) : MSem den r l w ↔ WMSemP den tag l Ds P w := by
  have atomT : ∀ o, TagSem den r "atom" o ↔ TagSem den tag "atom" o := fun o => by
    rw [tagSem_iff ob.lb gr, tagSem_iff ob.lb g]
    have := sr "atom" (by simp [domainKinds])
    simp only [hA, ↓reduceIte] at this
    simp [this]
  have domT : ∀ k o, TagSem den r (domKind k) o ↔ WTagP den tag Ds P (domKind k) o := fun k o => by
    rw [tagSem_iff ob.lb gr, WTagP]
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

/-- Negations a line keeps when widening some kinds: those whose tags hold its old values at each. -/
def KeptNeg (den : Term → V → Prop) (tagL : Term) (Ds : List String) (N : Term) : Prop :=
  ∃ (k : Int) (nt : Term) (nl : List (Term × Term)), N = .tuple #[.integer k, nt, fieldsTerm nl] ∧ ∀ d ∈ Ds, SubAt den tagL nt d

/-- The maps a kept negation excludes after widening. -/
def NWideP (den : Term → V → Prop) (Ds : List String) (P : String → V → Prop) (N : Term) (w : MW V) : Prop :=
  ∃ (k : Int) (nt : Term) (nl : List (Term × Term)), N = .tuple #[.integer k, nt, fieldsTerm nl] ∧ WMSemP den nt nl Ds P w

/-- Fields with a required key. -/
def HasReq (l : List (Term × Term)) : Prop := ∃ e ∈ l, ∃ t, e.2 = .tuple #[t, .atom "false"]

/-- `map_update_domains_add/3`: maps with a required key are unchanged, others updated. -/
theorem domains_add (m : Nat) (out : Term) {l : List (Term × Term)} (sl : FieldsV E l) (Up Un : List Term) :
    Elixir.Module.Types.Descr.«map_update_domains_add/3» (D (m + 1)) out (fieldsTerm l)
        (.tuple #[Term.list Up, Term.list Un]) = .ok (.tuple #[Term.list Up, Term.list (out :: Un)]) ∧ HasReq l ∨
    Elixir.Module.Types.Descr.«map_update_domains_add/3» (D (m + 1)) out (fieldsTerm l)
        (.tuple #[Term.list Up, Term.list Un]) = .ok (.tuple #[Term.list (out :: Up), Term.list Un]) ∧ ¬HasReq l := by
  classical
  let res : Term → Bool := fun e => decide (∃ k t, e = .tuple #[k, .tuple #[t, .atom "false"]])
  have hany := any_list (D (m + 1)) "Elixir.Module.Types.Descr" "-map_update_domains_add/3-fun-0-" #[] res
    (l.map fun e => .tuple #[e.1, e.2]) (fun x mx => by
      obtain ⟨e, me, rfl⟩ := List.mem_map.mp mx
      obtain ⟨-, t, o, he, -⟩ := sl.1 e me
      rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_domains_add/3-fun-0-/1».pure]
      cases o <;> simp [Elixir.Module.Types.Descr.«-map_update_domains_add/3-fun-0-/1», he, boolAtom, res,
        Erlang.erlang.«not/1»])
  have hreq : (l.map (fun e => Term.tuple #[e.1, e.2])).any res = Bool.true ↔ HasReq l := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨x, mx, hx⟩
      obtain ⟨e, me, rfl⟩ := List.mem_map.mp mx
      simp only [res, decide_eq_true_eq] at hx
      obtain ⟨k, t, h⟩ := hx
      simp at h
      exact ⟨e, me, t, h.2⟩
    · rintro ⟨e, me, t, h⟩
      exact ⟨_, List.mem_map_of_mem me, by simp only [res, decide_eq_true_eq]; exact ⟨e.1, t, by rw [h]⟩⟩
  simp only [Elixir.Module.Types.Descr.«map_update_domains_add/3», fieldsTerm, pure_bind] at hany ⊢
  rw [hany]
  by_cases h : HasReq l
  · have : (l.map (fun e => Term.tuple #[e.1, e.2])).any res = Bool.true := hreq.mpr h
    exact Or.inl ⟨by simp [this, boolAtom, Lynx.Term.isMember, Term.list], h⟩
  · have : (l.map (fun e => Term.tuple #[e.1, e.2])).any res = Bool.false := by
      cases hh : (l.map (fun e => Term.tuple #[e.1, e.2])).any res
      · rfl
      · exact absurd (hreq.mp hh) h
    exact Or.inr ⟨by simp [this, boolAtom, Lynx.Term.isMember, Term.list], h⟩

/-- The maps a line gives when widening some kinds by the values `P` gives them. -/
def WLineP (den : Term → V → Prop) (L : Term) (Ds : List String) (P : String → V → Prop) (w : MW V) : Prop :=
  ∃ (tag : Term) (l : List (Term × Term)) (negs : List Term), L = .tuple #[tag, fieldsTerm l, Term.list negs] ∧
    WMSemP den tag l Ds P w ∧ ∀ N ∈ negs, KeptNeg den tag Ds N → ¬NWideP den Ds P N w

/-- Types holding only maps, given by entries whose map field, over `E`, holds the maps of a set over `Ty`. -/
def MapsD (E Ty : Term → Prop) (den : Term → V → Prop) (X : List (Term × Term)) (S : MW V → Prop) : Prop :=
  (∀ q, (mapLookup X q).isSome → q = .atom "map") ∧ (∀ c, mapLookup X (.atom "map") = some c → MField E c) ∧
    ∀ w, (∃ c, mapLookup X (.atom "map") = some c ∧ denMF Ty den c w = Bool.true) ↔ S w

theorem MapsD.mono (h : ∀ {a}, E a → E' a)
    {X : List (Term × Term)} {S : MW V → Prop} (hX : MapsD E Ty den X S) : MapsD E' Ty den X S :=
  ⟨hX.1, fun c hc => OField.mono (fun _ ht => MLit.mono (fun _ he => h he) ht) (hX.2.1 c hc), hX.2.2⟩

theorem mapsD_static {X : List (Term × Term)} {S : MW V → Prop}
    (h : MapsD E Ty den X S) : mapLookup X (.atom "dynamic") = none := by
  cases e : mapLookup X (.atom "dynamic") with
  | none => rfl
  | some c =>
    have := h.1 _ (by rw [e]; rfl)
    injection this with h'
    exact absurd h' (by decide)

theorem mapsD_field {r : Term} (fr : MField E r) {S : MW V → Prop}
    (sr : ∀ w, denMF Ty den r w = Bool.true ↔ S w) : MapsD E Ty den [(.atom "map", r)] S :=
  ⟨fun q hq => by
      by_cases e : q = .atom "map"
      · exact e
      · simp [mapLookup] at hq
        exact absurd hq e,
    fun c hc => by simp [mapLookup] at hc; subst hc; exact fr,
    fun w => by simp [mapLookup, sr]⟩

theorem mapsD_nil {S : MW V → Prop} (h : ∀ w, ¬S w) :
    MapsD E Ty den [] S :=
  ⟨fun q hq => by simp [mapLookup] at hq, fun c hc => by simp [mapLookup] at hc,
    fun w => by simp [mapLookup, h w]⟩

/-- The map field of `empty_map()`. -/
abbrev emptyLeaf : Term := .tuple #[.integer (-288230376038284242), .atom "closed", .nil]

theorem emptyLeaf_field : MField E emptyLeaf :=
  mleaf_field (l := []) (Or.inr (Or.inl rfl)) ⟨by simp, by simp⟩ fun k tag l e => by
    obtain ⟨e₁, e₂, -⟩ := tuple3_inj e
    simp only [Term.integer.injEq, Term.atom.injEq] at e₁ e₂
    subst e₁ e₂
    exact ⟨fun _ => by omega, fun h => by simp at h⟩

theorem emptyLeaf_sem (obT : OptBase Ty V den K) (w : MW V) : denMF Ty den emptyLeaf w = Bool.true ↔ w = wNone := by
  show denMF Ty den (.tuple #[.integer (-288230376038284242), .atom "closed", fieldsTerm []]) w = Bool.true ↔ _
  rw [denMF_leaf obT ⟨by simp, by simp⟩ (Or.inr (Or.inl rfl))]
  constructor
  · intro h
    funext κ
    cases κ with
    | atom s => have := h.atoms s; simp [FSem, mapLookup, tagSem_closed] at this; exact this
    | dom k i => have := h.doms k i; simp [tagSem_closed] at this; exact this
  · rintro rfl
    exact ⟨fun s => by simp [FSem, mapLookup, wNone, tagSem_closed], fun k i => by simp [wNone, tagSem_closed]⟩

/-- `w` agrees with `u` off the kinds `Ds`, and at the keys of `F` of those kinds is absent, kept, or holds a value
`P` gives the kind. -/
def AgreeP (Ds : List String) (P : String → V → Prop) (F : List MKey) (w u : MW V) : Prop :=
  (∀ s, w (.atom s) = u (.atom s)) ∧ (∀ k i, domKind k ∉ Ds → w (.dom k i) = u (.dom k i)) ∧
    ∀ k i, .dom k i ∈ F → domKind k ∈ Ds →
      (w (.dom k i) = none ∨ w (.dom k i) = u (.dom k i) ∨ ∃ x, w (.dom k i) = some x ∧ P (domKind k) x)

/-- The index of a domain key. -/
def domIdx : MKey → Option Nat
  | .dom _ i => some i
  | _ => none

/-- Indices above those of the domain keys of a list. -/
def freshIdx (F : List MKey) : Nat := (F.filterMap domIdx).foldr max 0 + 1

theorem freshIdx_not_mem {F : List MKey} {k : Fin 11} {i : Nat} (h : freshIdx F ≤ i) : MKey.dom k i ∉ F := by
  intro m
  have mi : i ∈ F.filterMap domIdx := List.mem_filterMap.mpr ⟨_, m, rfl⟩
  have le : i ≤ (F.filterMap domIdx).foldr max 0 := (foldr_max_le.mp (Nat.le_refl _)) i mi
  unfold freshIdx at h
  omega

/-- A line producing a map holds, for any finite set of keys, a map agreeing with it as `DomC` requires. -/
theorem wline_witness (obT : OptBase Ty V den K) (subE : ∀ {a}, E a → Ty a) {L : Term} (hL : MLine E L) {Ds : List String} (hA : "atom" ∉ Ds)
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
    rw [tagSem_iff obT.lb (TagV.mono (fun _ h => subE h) g)]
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
        rw [uN k i dk, tagSem_iff obT.lb (TagV.mono (fun _ h => subE h) gN)] at this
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
      rw [uq, tagSem_iff obT.lb (TagV.mono (fun _ h => subE h) gN)] at this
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
theorem wline_of_agree (obT : OptBase Ty V den K) (subE : ∀ {a}, E a → Ty a) {L : Term} (hL : MLine E L) {Ds : List String} {P : String → V → Prop} {w : MW V}
    (h : ∀ F, ∃ u, InMLine den L u ∧ AgreeP Ds P F w u) : WLineP den L Ds P w := by
  obtain ⟨tag, l, negs, rfl, g, sl, lits⟩ := hL
  obtain ⟨u₀, hu₀, a₀⟩ := h []
  obtain ⟨m₀, n₀⟩ := inMLine_iff.mp hu₀
  refine ⟨tag, l, negs, rfl, ⟨fun s => by rw [a₀.1 s]; exact m₀.atoms s, fun k i => ?_⟩, fun N mN kept hN => ?_⟩
  · obtain ⟨u, hu, a⟩ := h [.dom k i]
    have t := (inMLine_iff.mp hu).1.doms k i
    rw [tagSem_iff obT.lb (TagV.mono (fun _ h => subE h) g)] at t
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
    rw [tagSem_iff obT.lb (TagV.mono (fun _ h => subE h) gN)]
    by_cases dk : domKind k ∈ Ds
    · have t := m₀.doms k i
      rw [tagSem_iff obT.lb (TagV.mono (fun _ h => subE h) g)] at t
      rcases t with t | ⟨x, t, hx⟩
      · exact Or.inl t
      · exact Or.inr ⟨x, t, sub _ dk x hx⟩
    · rw [← a₀.2.1 k i dk]
      rcases hw.2 k i with t | ⟨x, t, hx | ⟨hd, _⟩⟩
      · exact Or.inl t
      · exact Or.inr ⟨x, t, hx⟩
      · exact absurd hd dk

theorem msem_req_ne_none {tag : Term} {l : List (Term × Term)} (sl : FieldsV E l) (hr : HasReq l) {w : MW V}
    (h : MSem den tag l w) : w ≠ wNone := by
  rintro rfl
  obtain ⟨e, me, t, he⟩ := hr
  obtain ⟨⟨s, es⟩, -⟩ := sl.1 e me
  have := h.atoms s
  unfold FSem at this
  rw [lookup_of_mem sl me es] at this
  simp only at this
  rw [he, show (Term.atom "false") = boolAtom Bool.false from rfl, fieldSem_mk] at this
  simp [wNone] at this

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs
variable {nd : Term} {E E' Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}
section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}

/-- `map_get_domain/3` from no type unites the types the tags of the lines give a kind, one level per line. -/
theorem get_domain1 (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a)
    (htag : ∀ {tag}, TagV B tag → ∀ s, F 0 (tagType tag s)) (hN : F 0 (.map []))
    (ops : ∀ i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K []) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L)
    (hM : lines.length ≤ M) (s : String) :
    ∃ c, (∀ n, K + 1 ≤ n →
        Elixir.Module.Types.Descr.«map_get_domain/3» (D n) (Term.list lines) (.atom s) (.map []) = .ok c) ∧
      F lines.length c ∧ ∀ x, den c x ↔ ∃ L ∈ lines, LineTag den L s x := by
  have nn : ∀ x, ¬den (.map []) x := fun x h => obT.den_none x h
  obtain ⟨c, ⟨hc, sc⟩, rc⟩ := foldl_rel_atBU (K := K + 1) "Elixir.Module.Types.Descr" "-map_get_domain/3-fun-0-"
    #[.atom s] (fun pre a => F pre.length a ∧ ∀ x, den a x ↔ ∃ L ∈ pre, LineTag den L s x) lines
    (fun pre L b ⟨rest, e⟩ ⟨hb, sb⟩ => by
      have mL : L ∈ lines := by rw [← e]; simp
      have hlt : pre.length < M := by
        have := congrArg List.length e; simp at this; omega
      obtain ⟨tag, l, negs, rfl, g, -, -⟩ := hl L mL
      have hty : F pre.length (tagType tag s) :=
lvl_le mono (Nat.zero_le _) (htag g s)
      obtain ⟨c, hc, rc, sc⟩ := (ops pre.length hlt).opt_unionU hty hb
      refine ⟨c, ⟨by simpa using hc, fun x => ?_⟩, fun m hm => ?_⟩
      · rw [sc, sb]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro (h | ⟨L', m', h⟩)
          · exact ⟨_, Or.inr rfl, tag, l, negs, rfl, h⟩
          · exact ⟨L', Or.inl m', h⟩
        · rintro ⟨L', m' | e, h⟩
          · exact Or.inr ⟨L', m', h⟩
          · subst e
            obtain ⟨tag', l', negs', e', h'⟩ := h
            obtain ⟨rfl, -, -⟩ := tuple3_inj e'
            exact Or.inl h'
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [Erlang.program.«Elixir.Module.Types.Descr:-map_get_domain/3-fun-0-/2».pure,
          tag_type_run g s, Elixir.Module.Types.Descr.«opt_union/2», rc k (by omega)])
    (.map []) ⟨hN, fun x => by simp [nn x]⟩
  exact ⟨c, fun n hn => by simpa [Elixir.Module.Types.Descr.«map_get_domain/3»] using rc n hn, hc, sc⟩

end
end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs
variable {nd : Term} {E E' Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- The level of the literal of a box over lines. -/
def boxLvl (lines : List Term) : Nat := fcost lines + lines.length + 2

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs
variable {nd : Term} {E E' Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}
section
variable {Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S)
include obT mono sub fT fN ops

/-- `opt_difference/2` of two types holding only maps: the maps of the first outside the second, `mapClimb` levels
up. -/
theorem map_opt_diff1 {J mx my : Nat} (hJ : J + mapClimb mx my ≤ M) {a b : Term} (fa : MField (F J) a)
    (fb : MField (F J) b) (la : LitsLe mx a) (lb : LitsLe my b) :
    ∃ r, (∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«opt_difference/2» (D (m + 2)) (.map [(.atom "map", a)])
        (.map [(.atom "map", b)]) = .ok r) ∧ ((r = .map [] ∧ ∀ w, (denMF Ty den a w && !denMF Ty den b w) = Bool.false) ∨
        ∃ c, r = .map [(.atom "map", c)] ∧ MField (F (J + mapClimb mx my)) c ∧
          ∀ w, denMF Ty den c w = (denMF Ty den a w && !denMF Ty den b w)) := by
  have oe : OptSeen (LevelOpsC (fun i => F (J + i)) V den K (mapClimb mx my)) [] "map_difference"
      (MField (F (J + 0))) (MField (F (J + 0))) := fun _ _ S' _ _ _ i hi =>
    ⟨(ops S' (J + i) (by omega)).toD, (ops S' (J + i) (by omega)).toI, (ops S' (J + i) (by omega)).toU⟩
  obtain ⟨r, run0, -, k, d⟩ := opt_map_diff_climbU mx my obT (F := fun i => F (J + i)) (fun h => sub h)
    (fun h => mono h) (fun _ => fT _) (fun _ => fN _) fa fb la lb [] oe
  let g : Term → Term → Term → Term := fun _ _ _ => r
  have res : ∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«opt_difference/2» (D (m + 2)) (.map [(.atom "map", a)])
      (.map [(.atom "map", b)]) = .ok (.map (differenceStep g [(.atom "map", a)] (.atom "map", b))) := by
    intro m hm
    have run : Elixir.Module.Types.Descr.«opt_difference/4» (D m) (.atom "map") a b (.map []) = .ok r := by
      obtain ⟨n, rfl, hn⟩ := succ_of_le hm
      simpa [Elixir.Module.Types.Descr.«opt_difference/4»] using run0 n hn
    have step := difference_step m
      (.function false "Elixir.Module.Types.Descr" "-opt_difference/3-anonymous-0-" 3 #[.map []]) g [(.atom "map", a)]
      (.atom "map") b (fun v₁ hv => by
        simp [mapLookup] at hv; subst hv
        rw [Erlang.program.«Elixir.Module.Types.Descr:-opt_difference/3-anonymous-0-/3».pure]
        simpa [Elixir.Module.Types.Descr.«-opt_difference/3-anonymous-0-/4»] using run)
    unfold Elixir.Module.Types.Descr.«opt_difference/2» Elixir.Module.Types.Descr.«opt_difference/3»
    simp [Erlang.erlang.«==/2», unfold_map, Erlang.erlang.«is_map_key/2», mapLookup]
    unfold Elixir.Module.Types.Descr.«dynamic_difference/3»
    simp [Erlang.erlang.«==/2», Erlang.maps.«fold/3», step]
  refine ⟨_, res, ?_⟩
  cases kr : kept (.atom "map", r)
  · refine Or.inl ⟨by simp [differenceStep, mapLookup, g, kr], d kr⟩
  · obtain ⟨fr, sr⟩ := k kr
    exact Or.inr ⟨r, by simp [differenceStep, mapLookup, g, kr], fr, sr⟩

end
end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs
variable {nd : Term} {E E' Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-! `map_update_widen/3` over the leveled classes: puts at domain kinds
other than atoms widen each line, the outputs of the lines are united, and the empty map is removed. The value and
the lines are over a class `B` below the levels; the per-line outputs lie two levels up, their union climbs one
level per line, and the removal of the empty map climbs `mapClimb` levels for a bound on the literals of the
union, which is tracked through the folds (`OField (· ∈ Us)`).

* `widen_run`, `widen_run_empty`: `map_update_widen/3`, the maps of the widened lines, at level `wlev lines`.
* `mapsD_union`, `mapsD_cases`: unions and cases of types holding only maps over a level.
* `wlines_domc`, `wline_witness`, `wline_of_agree`, `msem_widen`: semantic lemmas over
  an `OptBase` of the semantic class. -/

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs
variable {nd : Term} {E E' Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}
section
variable {E Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

/-- `map_new/2` makes a map field of the maps of a literal, a leaf. -/
theorem map_new_leafW (obT : OptBase Ty V den K) (subE : ∀ {a}, E a → Ty a) {tag : Term} (g : TagV E tag)
    {l : List (Term × Term)} (sl : FieldsV E l) :
    ∃ b, Elixir.Module.Types.Descr.«map_new/2» tag (fieldsTerm l) = .ok b ∧ MField E b ∧
      (∃ k : Int, b = .tuple #[.integer k, tag, fieldsTerm l]) ∧
      ∀ w, denMF Ty den b w = Bool.true ↔ MSem den tag l w := by
  obtain ⟨k, leaf, key⟩ := leaf_new_keyM g (l.map fun e => .tuple #[e.1, e.2])
  refine ⟨_, by simpa [Elixir.Module.Types.Descr.«map_new/2», fieldsTerm] using leaf, ?_, ⟨k, by simp [fieldsTerm]⟩,
    fun w => ?_⟩
  · by_cases top : tag = .atom "open" ∧ l = []
    · obtain ⟨rfl, rfl⟩ := top
      exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Bdd.leaf_iff.mpr ⟨⟨k, tag, l, rfl, g, sl⟩, fun ⟨_, e⟩ => leaf_not_top top e, key⟩)
  · have := denMF_leaf obT (k := k) (FieldsV.mono (fun _ h => subE h) sl) (TagV.mono (fun _ h => subE h) g) w
    simpa [fieldsTerm] using this

/-- A leaf is a BDD over itself. -/
theorem ofield_leaf {k : Int} {x y : Term} {Us : List Term} (h : Term.tuple #[.integer k, x, y] ∈ Us) :
    OField (· ∈ Us) (.tuple #[.integer k, x, y]) := Or.inr (Bdd.leaf_iff.mpr h)

/-- `map_difference/2` of map fields keeps the literals of its operands. -/
theorem map_diff_keepW {x y w : Term} (fx : MField E x) (fy : MField E y)
    (run : Elixir.Module.Types.Descr.«map_difference/2» x y = .ok w) (ok : Term → Prop) (ox : OField ok x)
    (oy : OField ok y) : OField ok w := by
  rcases fy with ⟨k, rfl⟩ | wy
  · have e : Elixir.Module.Types.Descr.«map_difference/2» x (.tuple #[.integer k, .atom "open", .nil]) =
        .ok (.atom "bdd_bot") := by unfold Elixir.Module.Types.Descr.«map_difference/2»; rfl
    rw [e] at run; cases run; exact Or.inr Bdd.bot
  have ny := not_top_of_ok wy mlit_not
  have oy' : Bdd ok y := oy.resolve_left fun ⟨k, e⟩ => ny _ e
  rcases fx with ⟨kt, rfl⟩ | wx
  · rcases wy.shape with rfl | rfl | ⟨k', a, b, rfl⟩ | ⟨h, lit, c, u, d, rfl⟩
    · have := run
      unfold Elixir.Module.Types.Descr.«map_difference/2» at this
      simp [diff_leaf_top] at this
      subst this; exact Or.inr Bdd.bot
    · have := run
      unfold Elixir.Module.Types.Descr.«map_difference/2» at this
      simp [diff_leaf_bot] at this
      subst this; exact Or.inl ⟨kt, rfl⟩
    all_goals
      obtain ⟨w', run', keep, -⟩ := neg_ok wy
      rw [map_difference_neg ny _ rfl, run'] at run
      cases run
      exact Or.inr (keep _ oy')
  · have ox' : Bdd ok x := ox.resolve_left fun ⟨k, e⟩ => not_top_of_ok wx mlit_not _ e
    obtain ⟨w', run', keep, -⟩ := diff_ok wx wy
    rw [map_difference_bdd (not_top_of_ok wx mlit_not) ny, run'] at run
    cases run
    exact Or.inr (keep _ ox' oy')

end
end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs
variable {nd : Term} {E E' Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}
section
variable {Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S)
include obT mono sub fT fN ops

omit mono sub fT fN ops obT in
theorem mergeOk_true : MergeOk Ty (fun _ => True) := fun _ _ _ _ _ _ _ _ _ _ => trivial

omit fT fN in
/-- `opt_union/4` of two map fields of a level, one level up. -/
theorem mfield_unionL {j : Nat} (hj : j < M) {x y : Term} (fx : MField (F j) x) (fy : MField (F j) y) :
    ∃ u, (∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«opt_union/4» (D m) (.atom "map") x y (.map []) = .ok u) ∧
      MField (F (j + 1)) u ∧ ∀ w, denMF Ty den u w = (denMF Ty den x w || denMF Ty den y w) := by
  obtain ⟨r, run, fr, -, sem⟩ := munion_pair obT mono sub (fun S i hi => (ops S i hi).toU) (ok := fun _ => True)
    mergeOk_true hj fx fy (OField.mono (fun _ _ => trivial) fx) (OField.mono (fun _ _ => trivial) fy)
  exact ⟨r, fun m hm => by simpa [Elixir.Module.Types.Descr.«opt_union/4»] using run m hm, fr, sem⟩

omit fT fN in
/-- `map_union_pairs/1` over a level, with the literals of the results among a list growing by one per union. -/
theorem munion_listLL {j : Nat} (hj : j < M) : ∀ (Bs : List Term) (T : Nat) (Us : List Term),
    (∀ b ∈ Bs, MField (F j) b) → Us.length + Bs.length ≤ T → (∀ b ∈ Bs, OField (· ∈ Us) b) →
      ∃ Cs : List Term, (∀ m, K + 2 ≤ m →
        Elixir.Module.Types.Descr.«map_union_pairs/1» (D m) (Term.list Bs) = .ok (Term.list Cs)) ∧
        Cs.length ≤ Bs.length ∧ (2 ≤ Bs.length → Cs.length < Bs.length) ∧ (∀ c ∈ Cs, MField (F (j + 1)) c) ∧
        (∃ Us' : List Term, Us'.length + Cs.length ≤ T ∧ (∀ t ∈ Us, t ∈ Us') ∧ ∀ c ∈ Cs, OField (· ∈ Us') c) ∧
        ∀ w : MW V, (∃ c ∈ Cs, denMF Ty den c w = Bool.true) ↔ ∃ b ∈ Bs, denMF Ty den b w = Bool.true
  | [], _, Us, _, hT, _ => ⟨[], fun m _ => by simp [Elixir.Module.Types.Descr.«map_union_pairs/1», Term.list],
      by simp, by simp, by simp, ⟨Us, by simpa using hT, fun _ h => h, by simp⟩, fun w => by simp⟩
  | [b], _, Us, hB, hT, oB => ⟨[b], fun m _ => by simp [Elixir.Module.Types.Descr.«map_union_pairs/1», Term.list],
      by simp, by simp, fun c mc => by
        rw [List.mem_singleton] at mc; subst mc
        exact mfield_lvl mono (Nat.le_succ j) (hB c (by simp)),
      ⟨Us, hT, fun _ h => h, oB⟩, fun w => Iff.rfl⟩
  | b₁ :: b₂ :: Bs, T, Us, hB, hT, oB => by
    have f₁ := hB b₁ (by simp)
    have f₂ := hB b₂ (by simp)
    obtain ⟨c, rc, fc, -, sc⟩ := munion_pair obT mono sub (fun S i hi => (ops S i hi).toU) (ok := fun _ => True)
      mergeOk_true hj f₁ f₂ (OField.mono (fun _ _ => trivial) f₁) (OField.mono (fun _ _ => trivial) f₂)
    have oeT : OptSeen (OptUAt (F j) (F j) Ty V den K) [] "map_union" (MLit (F j)) (MLit (F j)) :=
      fun _ _ S' _ _ _ => ⟨fun ha hb => let ⟨c, hc, run, sem⟩ := (ops S' j hj).opt_unionU ha hb; ⟨c, sub hc, run, sem⟩⟩
    obtain ⟨r', run', -, kr, -⟩ := opt_map_union_lits obT sub (m := K + 2) (Nat.le_refl _) f₁ f₂ [] oeT
    rw [rc (K + 2) (Nat.le_refl _)] at run'
    cases run'
    obtain ⟨Us₁, l₁, s₁, o₁⟩ : ∃ Us₁ : List Term, Us₁.length ≤ Us.length + 1 ∧ (∀ t ∈ Us, t ∈ Us₁) ∧
        OField (· ∈ Us₁) c := by
      rcases kr with k | ⟨k, tg, f, e⟩
      · exact ⟨Us, by omega, fun _ h => h, k _ (oB b₁ (by simp)) (oB b₂ (by simp))⟩
      · refine ⟨c :: Us, by simp, fun _ h => List.mem_cons_of_mem _ h, ?_⟩
        have mc : c ∈ c :: Us := List.mem_cons_self
        rw [e] at mc ⊢
        exact ofield_leaf mc
    have hT' : Us.length + (Bs.length + 2) ≤ T := by simp at hT; omega
    obtain ⟨Cs, rCs, len, -, hCs, ⟨Us', lU', sU', oU'⟩, sCs⟩ := munion_listLL hj Bs (T - 1) Us₁
      (fun b mb => hB b (by simp [mb])) (by omega)
      (fun b mb => OField.mono (fun t h => s₁ t h) (oB b (by simp [mb])))
    refine ⟨c :: Cs, fun m hm => ?_, by simp; omega, fun _ => by simp; omega, fun c' mc => ?_,
      ⟨Us', by simp; omega, fun t h => sU' t (s₁ t h), fun c' mc => ?_⟩, fun w => ?_⟩
    · rw [Elixir.Module.Types.Descr.«map_union_pairs/1».eq_def]
      simp [Term.list, rc m hm, rCs m hm]
    · rcases List.mem_cons.mp mc with rfl | mc
      · exact fc
      · exact hCs c' mc
    · rcases List.mem_cons.mp mc with rfl | mc
      · exact OField.mono (fun t h => sU' t h) o₁
      · exact oU' c' mc
    · simp only [List.mem_cons, exists_eq_or_imp] at sCs ⊢
      rw [sc, Bool.or_eq_true, sCs]
      exact or_assoc

omit fT fN in
/-- `map_union_all/1` over a level climbs at most as many levels as map fields it unites, and the literals of the
union are bounded by those of the fields and the number of unions. -/
theorem munion_allLL : ∀ (n j : Nat) (Bs : List Term), Bs.length ≤ n → j + n ≤ M → (∀ b ∈ Bs, MField (F j) b) →
    ∀ (T : Nat) (Us : List Term), Us.length + Bs.length ≤ T → (∀ b ∈ Bs, OField (· ∈ Us) b) →
      ∃ r, (∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«map_union_all/1» (D m) (Term.list Bs) = .ok r) ∧
        MField (F (j + n)) r ∧ LitsLe (T + 1) r ∧
        ∀ w : MW V, denMF Ty den r w = Bool.true ↔ ∃ b ∈ Bs, denMF Ty den b w = Bool.true
  | n, j, [], _, _, _, T, _, _, _ => ⟨.atom "bdd_bot",
      fun m _ => by rw [Elixir.Module.Types.Descr.«map_union_all/1».eq_def]; rfl,
      Or.inr Bdd.bot, litsLe_bot.mono (Nat.zero_le _), fun w => by simp [denMF_bot]⟩
  | n, j, [b], _, _, hb, T, Us, hT, oB => ⟨b, fun m _ => by rw [Elixir.Module.Types.Descr.«map_union_all/1».eq_def]; rfl,
      mfield_lvl mono (Nat.le_add_right j n) (hb b (by simp)),
      (ofield_litsLe (oB b (by simp))).mono (by simp at hT; omega), fun w => by simp⟩
  | n + 1, j, b₁ :: b₂ :: Bs, len, hj, hB, T, Us, hT, oB => by
    obtain ⟨Cs, rCs, -, shorter, hCs, ⟨Us', lU', -, oU'⟩, sCs⟩ :=
      munion_listLL obT mono sub ops (j := j) (by omega) (b₁ :: b₂ :: Bs) T Us hB hT oB
    have := shorter (by simp)
    obtain ⟨r, rr, fr, lr, sr⟩ := munion_allLL n (j + 1) Cs (by simp at len this; omega) (by omega) hCs T Us' lU' oU'
    refine ⟨r, fun m hm => ?_, by rw [show j + (n + 1) = j + 1 + n by omega]; exact fr, lr,
      fun w => (sr w).trans (sCs w)⟩
    have rCs := rCs m hm
    rw [Elixir.Module.Types.Descr.«map_union_all/1».eq_def]
    simp only [Term.list] at rCs ⊢
    simp [rCs, rr m hm]
  | 0, _, _ :: _ :: _, len, _, _, _, _, _, _ => by simp at len

omit fT fN in
theorem mapsD_union {j : Nat} (hj : j < M) {m : Nat} (hm : K + 2 ≤ m) {L R : List (Term × Term)}
    {S₁ S₂ : MW V → Prop} (hL : MapsD (F j) Ty den L S₁) (hR : MapsD (F j) Ty den R S₂) :
    ∃ U, Elixir.Module.Types.Descr.«opt_union/2» (D (m + 1)) (.map L) (.map R) = .ok (.map U) ∧
      MapsD (F (j + 1)) Ty den U (fun w => S₁ w ∨ S₂ w) ∧
      (mapLookup R (.atom "map") = none → mapLookup U (.atom "map") = mapLookup L (.atom "map")) ∧
      (∀ y, mapLookup R (.atom "map") = some y → mapLookup L (.atom "map") = none →
        mapLookup U (.atom "map") = some y) ∧
      (∀ x y u, mapLookup L (.atom "map") = some x → mapLookup R (.atom "map") = some y →
        Elixir.Module.Types.Descr.«opt_union/4» (D m) (.atom "map") x y (.map []) = .ok u →
        mapLookup U (.atom "map") = some u) := by
  obtain ⟨U, run, look, keysU⟩ := opt_union_lookup m L R (.map []) (mapsD_static hL) (mapsD_static hR)
    fun q x y hx hy => by
      have := hL.1 q (by simp [hx]); subst this
      obtain ⟨u, ru, -, -⟩ := mfield_unionL obT mono sub ops hj (hL.2.1 x hx) (hR.2.1 y hy)
      exact ⟨u, ru m hm⟩
  refine ⟨U, by simpa [Elixir.Module.Types.Descr.«opt_union/2»] using run, ⟨fun q hq => ?_, ?_, fun w => ?_⟩,
    (look "map").1, (look "map").2.1, (look "map").2.2⟩
  · rcases keysU q hq with h | h
    · exact hL.1 q h
    · exact hR.1 q h
  · obtain ⟨l₁, l₂, l₃⟩ := look "map"
    intro c hc
    cases hx : mapLookup L (.atom "map") with
    | none =>
      cases hy : mapLookup R (.atom "map") with
      | none => rw [l₁ hy, hx] at hc; cases hc
      | some y => rw [l₂ y hy hx] at hc; cases hc; exact mfield_lvl mono (Nat.le_succ _) (hR.2.1 _ hy)
    | some x =>
      cases hy : mapLookup R (.atom "map") with
      | none => rw [l₁ hy, hx] at hc; cases hc; exact mfield_lvl mono (Nat.le_succ _) (hL.2.1 _ hx)
      | some y =>
        obtain ⟨u, ru, fu, -⟩ := mfield_unionL obT mono sub ops hj (hL.2.1 x hx) (hR.2.1 y hy)
        rw [l₃ x y u hx hy (ru m hm)] at hc; cases hc; exact fu
  · obtain ⟨l₁, l₂, l₃⟩ := look "map"
    show _ ↔ S₁ w ∨ S₂ w
    rw [← hL.2.2 w, ← hR.2.2 w]
    cases hx : mapLookup L (.atom "map") with
    | none =>
      cases hy : mapLookup R (.atom "map") with
      | none => simp [l₁ hy, hx]
      | some y => simp [l₂ y hy hx]
    | some x =>
      cases hy : mapLookup R (.atom "map") with
      | none => simp [l₁ hy, hx]
      | some y =>
        obtain ⟨u, ru, fu, su⟩ := mfield_unionL obT mono sub ops hj (hL.2.1 x hx) (hR.2.1 y hy)
        simp [l₃ x y u hx hy (ru m hm), su]

omit fT fN in
/-- Unions of types holding only maps with given map fields have a map field fixed at every call depth from
`K + 2`. -/
theorem mapsD_unionU {j : Nat} (hj : j < M) (oL oR : Option Term) (hoL : ∀ x, oL = some x → MField (F j) x)
    (hoR : ∀ y, oR = some y → MField (F j) y) :
    ∃ oU : Option Term, ∀ m, K + 2 ≤ m → ∀ {L R : List (Term × Term)} {S₁ S₂ : MW V → Prop},
      MapsD (F j) Ty den L S₁ → MapsD (F j) Ty den R S₂ →
      mapLookup L (.atom "map") = oL → mapLookup R (.atom "map") = oR →
      ∃ U, Elixir.Module.Types.Descr.«opt_union/2» (D (m + 1)) (.map L) (.map R) = .ok (.map U) ∧
        MapsD (F (j + 1)) Ty den U (fun w => S₁ w ∨ S₂ w) ∧ mapLookup U (.atom "map") = oU := by
  cases oL with
  | none =>
    refine ⟨oR, fun m hm L R S₁ S₂ hL hR eL eR => ?_⟩
    obtain ⟨U, run, mU, l₁, l₂, -⟩ := mapsD_union obT mono sub ops hj hm hL hR
    refine ⟨U, run, mU, ?_⟩
    cases h : oR with
    | none => rw [l₁ (eR.trans h), eL]
    | some y => exact l₂ y (eR.trans h) eL
  | some x =>
    cases oR with
    | none =>
      refine ⟨some x, fun m hm L R S₁ S₂ hL hR eL eR => ?_⟩
      obtain ⟨U, run, mU, l₁, -, -⟩ := mapsD_union obT mono sub ops hj hm hL hR
      exact ⟨U, run, mU, by rw [l₁ eR, eL]⟩
    | some y =>
      obtain ⟨u, ru, -, -⟩ := mfield_unionL obT mono sub ops hj (hoL x rfl) (hoR y rfl)
      refine ⟨some u, fun m hm L R S₁ S₂ hL hR eL eR => ?_⟩
      obtain ⟨U, run, mU, -, -, l₃⟩ := mapsD_union obT mono sub ops hj hm hL hR
      exact ⟨U, run, mU, l₃ x y u eL eR (ru m hm)⟩

/-- `map_update_domains_result/1` on map fields of level `j`: the updated maps other than the empty map, and the
unchanged maps, `nU + mapClimb (T + 1) 1 + 1` levels up, for at most `nU` fields of each kind and the literals of
the updated ones among `T` minus their number. -/
theorem domains_result {j nU T : Nat} (hM : j + nU + mapClimb (T + 1) 1 + 1 ≤ M)
    (Up Un : List Term) (fUp : ∀ b ∈ Up, MField (F j) b) (fUn : ∀ b ∈ Un, MField (F j) b)
    (lUp : Up.length ≤ nU) (lUn : Un.length ≤ nU) (Us : List Term) (hUs : Us.length + Up.length ≤ T)
    (oUp : ∀ b ∈ Up, OField (· ∈ Us) b) :
    ∃ oR : Option Term, ∀ m, K + 1 ≤ m → ∃ R, Elixir.Module.Types.Descr.«map_update_domains_result/1» (D (m + 2))
        (.tuple #[Term.list Up, Term.list Un]) = .ok (.map R) ∧ MapsD (F (j + nU + mapClimb (T + 1) 1 + 1)) Ty den R
          (fun w => ((∃ b ∈ Up, denMF Ty den b w = Bool.true) ∧ w ≠ wNone) ∨
            ∃ b ∈ Un, denMF Ty den b w = Bool.true) ∧ mapLookup R (.atom "map") = oR := by
  obtain ⟨u, ru, fu, lu, su⟩ := munion_allLL obT mono sub ops nU j Up lUp (by omega) fUp T Us hUs oUp
  obtain ⟨c, rc, fc, -, sc⟩ := munion_all obT mono sub (fun S i hi => (ops S i hi).toU) (ok := fun _ => True)
    mergeOk_true nU j Un lUn (by omega) (fun b mb => ⟨fUn b mb, OField.mono (fun _ _ => trivial) (fUn b mb)⟩)
  have semU : ∀ w, (denMF Ty den u w && !denMF Ty den emptyLeaf w) = Bool.true ↔
      (∃ b ∈ Up, denMF Ty den b w = Bool.true) ∧ w ≠ wNone := fun w => by
    rw [Bool.and_eq_true, Bool.not_eq_true', su]
    constructor
    · rintro ⟨h, he⟩; exact ⟨h, fun e => by rw [(emptyLeaf_sem obT w).mpr e] at he; cases he⟩
    · rintro ⟨h, he⟩
      refine ⟨h, ?_⟩
      cases h' : denMF Ty den emptyLeaf w
      · rfl
      · exact absurd ((emptyLeaf_sem obT w).mp h') he
  -- The updated part, as a type of maps.
  have upd : u ≠ .atom "bdd_bot" → ∃ R4, (∀ m, K + 1 ≤ m → Elixir.Module.Types.Descr.«opt_difference/2» (D (m + 2))
      (.map [(.atom "map", u)]) emptyMapT = .ok (.map R4)) ∧
      MapsD (F (j + nU + mapClimb (T + 1) 1)) Ty den R4
        (fun w => (∃ b ∈ Up, denMF Ty den b w = Bool.true) ∧ w ≠ wNone) := fun bot => by
    obtain ⟨r, rr, hr⟩ := map_opt_diff1 obT mono sub fT fN ops (J := j + nU) (mx := T + 1) (my := 1) (by omega)
      fu emptyLeaf_field lu (litsLe_leaf _ _ _)
    rcases hr with ⟨rfl, emp⟩ | ⟨c', rfl, fc', sc'⟩
    · exact ⟨[], fun m hm => by simpa [emptyMapT] using rr m hm,
        mapsD_nil fun w h => by have := (semU w).mpr h; rw [emp w] at this; cases this⟩
    · refine ⟨[(.atom "map", c')], fun m hm => by simpa [emptyMapT] using rr m hm, fun q hq => ?_, fun c hc => ?_,
        fun w => ?_⟩
      · by_cases e : q = .atom "map"
        · exact e
        · simp [mapLookup] at hq; exact hq
      · simp [mapLookup] at hc; subst hc; exact fc'
      · simp only [mapLookup, List.find?_cons, compareExact_self, decide_true, Option.map_some, Option.some.injEq,
          exists_eq_left', equalExact_eq_decide]
        rw [sc', semU]
  have noneU : u = .atom "bdd_bot" → ∀ w, ¬((∃ b ∈ Up, denMF Ty den b w = Bool.true) ∧ w ≠ wNone) := by
    rintro rfl w ⟨⟨b, mb, hb⟩, _⟩
    have := (su w).mpr ⟨b, mb, hb⟩; simp [denMF_bot] at this
  have mUn : MapsD (F (j + nU + mapClimb (T + 1) 1)) Ty den [(.atom "map", c)]
      (fun w => ∃ b ∈ Un, denMF Ty den b w = Bool.true) :=
    (mapsD_field fc sc).mono fun h => lvl_le mono (by omega) h
  have lUn : mapLookup [(Term.atom "map", c)] (.atom "map") = some c := by simp [mapLookup, compareExact_self]
  have noneC : c = .atom "bdd_bot" → ∀ w, ¬∃ b ∈ Un, denMF Ty den b w = Bool.true := by
    rintro rfl w ⟨b, mb, hb⟩
    have := (sc w).mpr ⟨b, mb, hb⟩; simp [denMF_bot] at this
  have rEmpty : Elixir.Module.Types.Descr.«empty_map/0» = .ok emptyMapT := rfl
  by_cases bu : u = .atom "bdd_bot" <;> by_cases bc : c = .atom "bdd_bot"
  · refine ⟨none, fun m hm => ⟨[], ?_, mapsD_nil fun w h => h.elim (noneU bu w) (noneC bc w), rfl⟩⟩
    have ru := ru (m + 2) (by omega)
    have rc := rc (m + 2) (by omega)
    subst bu bc
    simp [Elixir.Module.Types.Descr.«map_update_domains_result/1», ru, rc]
  · obtain ⟨oU, hU⟩ := mapsD_unionU obT mono sub ops (j := j + nU + mapClimb (T + 1) 1) (by omega) (some c) none
      (fun x e => by cases e; exact mUn.2.1 c lUn) (by simp)
    refine ⟨oU, fun m hm => ?_⟩
    obtain ⟨U, rU, mU, lU⟩ := hU (m + 1) (by omega) mUn
      (mapsD_nil (S := fun w => (∃ b ∈ Up, denMF Ty den b w = Bool.true) ∧ w ≠ wNone) (noneU bu)) lUn
      (by simp [mapLookup])
    refine ⟨U, ?_, ⟨mU.1, mU.2.1, fun w => (mU.2.2 w).trans ⟨fun h => h.symm, fun h => h.symm⟩⟩, lU⟩
    have ru := ru (m + 2) (by omega)
    have rc := rc (m + 2) (by omega)
    subst bu
    simp only [Elixir.Module.Types.Descr.«map_update_domains_result/1», ru, rc, Lynx.Except.ok_bind]
    simpa using rU
  · obtain ⟨R4, r4, m4⟩ := upd bu
    have m4 := m4.mono fun h => mono h
    refine ⟨mapLookup R4 (.atom "map"), fun m hm => ⟨R4, ?_, ⟨m4.1, m4.2.1, fun w => (m4.2.2 w).trans
      ⟨Or.inl, fun h => h.elim id fun h' => absurd h' (noneC bc w)⟩⟩, rfl⟩⟩
    have ru := ru (m + 2) (by omega)
    have rc := rc (m + 2) (by omega)
    subst bc
    simp only [Elixir.Module.Types.Descr.«map_update_domains_result/1», ru, rc, Lynx.Except.ok_bind]
    simp [rEmpty, r4 m hm]
  · obtain ⟨R4, r4, m4⟩ := upd bu
    obtain ⟨oU, hU⟩ := mapsD_unionU obT mono sub ops (j := j + nU + mapClimb (T + 1) 1) (by omega) (some c)
      (mapLookup R4 (.atom "map")) (fun x e => by cases e; exact mUn.2.1 c lUn) (fun y e => m4.2.1 y e)
    refine ⟨oU, fun m hm => ?_⟩
    obtain ⟨U, rU, mU, lU⟩ := hU (m + 1) (by omega) mUn m4 lUn rfl
    refine ⟨U, ?_, ⟨mU.1, mU.2.1, fun w => (mU.2.2 w).trans ⟨fun h => h.symm, fun h => h.symm⟩⟩, lU⟩
    have ru := ru (m + 2) (by omega)
    have rc := rc (m + 2) (by omega)
    simp only [Elixir.Module.Types.Descr.«map_update_domains_result/1», ru, rc, Lynx.Except.ok_bind]
    simp [rEmpty, r4 m hm]
    simpa using rU

end
end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs
variable {nd : Term} {E E' Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-- The level of the results of `map_update_widen/3` on lines: the per-line outputs two levels up, one level per line
for their union, the removal of the empty map, and the union with the unchanged maps. -/
noncomputable def wlev (lines : List Term) : Nat := 2 + lines.length + mapClimb (fcost lines + lines.length + 1) 1 + 1

end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs
variable {nd : Term} {E E' Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}
section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (fT : ∀ i, F i (.atom "term")) (fN : ∀ i, F i (.map []))
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K S) (inB : ∀ {a}, B a → F 0 a)
  (ob : OptBase B V den K)
  (subcB : ∀ {a b}, B a → B b → (∀ v, den a v → den b v) → ∀ m, K ≤ m →
    Elixir.Module.Types.Descr.«subtype?/2» (D m) a b = .ok (.atom "true"))
include obT mono sub fT fN ops inB ob subcB

theorem widen_step (h1 : 1 < M) {tag0 tagL acc : Term} (g0 : TagV B tag0)
    (gL : TagV B tagL) (gA : TagV (F 2) acc) {d : String} (hd : d ∈ domainKinds) {P : String → V → Prop} {nt : Term} (hnt : F 1 nt)
    (snt : ∀ x, den nt x ↔ P d x) (neg : Bool) :
    (neg = Bool.true ∧ ¬SubAt den tagL tag0 d ∧ ∀ m, K ≤ m →
      (D (m + 2)).pure (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg])
        #[.tuple #[.atom d, tagType tagL d, nt], acc] = .error (.throw (.atom "discard"))) ∨
    ((neg = Bool.true → SubAt den tagL tag0 d) ∧ ∃ A, (∀ m, K ≤ m → (D (m + 2)).pure
        (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg])
        #[.tuple #[.atom d, tagType tagL d, nt], acc] = .ok A) ∧ TagV (F 2) A ∧
      ∀ kind ∈ domainKinds, ∀ x, den (tagType A kind) x ↔
        if kind = d then den (tagType tag0 d) x ∨ P d x else den (tagType acc kind) x) := by
  have pureE : ∀ m a, (D (m + 2)).pure (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2
      #[tag0, boolAtom neg]) #[.tuple #[.atom d, tagType tagL d, nt], a] =
      Elixir.Module.Types.Descr.«-map_widen_domains/3-fun-0-/4» (D (m + 1)) tag0 (boolAtom neg)
        (Term.tuple #[.atom d, tagType tagL d, nt]) a := fun m a => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_widen_domains/3-fun-0-/2».pure]
  obtain ⟨sb, rsb, hsb⟩ := ob.sub (tagType_value ob.mopsE gL d) (tagType_value ob.mopsE g0 d)
  have sbI : sb = Bool.true ↔ SubAt den tagL tag0 d := ⟨hsb, fun h => by
    have := subcB (tagType_value ob.mopsE gL d) (tagType_value ob.mopsE g0 d) h (K + 1) (by omega)
    rw [rsb (K + 1) (by omega)] at this; cases sb <;> simp_all [boolAtom]⟩
  obtain ⟨c, hc, rc, sc⟩ := ((lcF obT mono sub fT fN ops (i := 1) h1).optAt []).opt_unionU (mono (inB (tagType_value ob.mopsE g0 d))) hnt
  obtain ⟨A, rA, gA', sA⟩ := replace_domain_any (lbF obT sub fT fN 2) gA hd hc
  by_cases bad : neg = Bool.true ∧ sb = Bool.false
  · obtain ⟨rfl, rfl⟩ := bad
    refine Or.inl ⟨rfl, fun h => absurd (sbI.mpr h) (by simp), fun m hm => ?_⟩
    rw [pureE, widen_dom_eval g0]
    simp [Lynx.Except.andAlso, boolAtom, rsb (m + 1) (by omega), Erlang.erlang.«not/1», Lynx.Term.isMember]
  · refine Or.inr ⟨fun hn => sbI.mp (by cases sb <;> simp_all), A, fun m hm => ?_, gA', fun kind mk x => ?_⟩
    · have rc' := rc (m + 1) (by omega)
      have rA' := rA m
      have rsb' := rsb (m + 1) (by omega)
      clear rc rA rsb sbI hsb
      rw [pureE]
      rw [widen_dom_eval g0]
      cases neg <;> cases sb <;> simp_all [Lynx.Except.andAlso, boolAtom, Erlang.erlang.«not/1»,
        Lynx.Term.isMember, Elixir.Module.Types.Descr.«opt_union/2»]
    · rw [sA kind mk x]
      by_cases k : kind = d
      · subst k; simp [sc, snt]
      · simp [k]

theorem widen_fold (h1 : 1 < M) {tag0 tagL : Term} (g0 : TagV B tag0)
    (gL : TagV B tagL) {P : String → V → Prop} (neg : Bool) :
    ∀ (Ds : List String) (U : List Term) (done : List String) (acc : Term), U.length = Ds.length →
      (∀ p ∈ Ds.zip U, DomUpdP (F 1) den tagL P p.1 p.2) → (∀ d ∈ Ds, d ∈ domainKinds) → TagV (F 2) acc →
      (∀ kind ∈ domainKinds, ∀ x, den (tagType acc kind) x ↔
        if kind ∈ done then den (tagType tag0 kind) x ∨ P kind x else den (tagType tag0 kind) x) →
      ((neg = Bool.true ∧ ∃ d ∈ Ds, ¬SubAt den tagL tag0 d) ∧ ∀ m, K ≤ m → Erlang.lists.«foldl_1/3» (D (m + 2))
          (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg]) acc
          (Term.list U) = .error (.throw (.atom "discard"))) ∨
      ((neg = Bool.true → ∀ d ∈ Ds, SubAt den tagL tag0 d) ∧ ∃ r, (∀ m, K ≤ m → Erlang.lists.«foldl_1/3» (D (m + 2))
          (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg]) acc
          (Term.list U) = .ok r) ∧ TagV (F 2) r ∧
        ∀ kind ∈ domainKinds, ∀ x, den (tagType r kind) x ↔
          if kind ∈ done ++ Ds then den (tagType tag0 kind) x ∨ P kind x else den (tagType tag0 kind) x)
  | [], U, done, acc, lU, _, _, gA, sA => by
    obtain rfl : U = [] := List.eq_nil_of_length_eq_zero (by simpa using lU)
    exact Or.inr ⟨by simp, acc, fun m _ => by simp [Erlang.lists.«foldl_1/3»], gA, by simpa using sA⟩
  | d :: Ds, [], _, _, lU, _, _, _, _ => by simp at lU
  | d :: Ds, u :: U, done, acc, lU, fU, hD, gA, sA => by
    obtain ⟨nt, eu, hnt, snt⟩ := fU (d, u) (by simp)
    simp only at eu
    subst eu
    have hd := hD d (by simp)
    have fU' : ∀ p ∈ Ds.zip U, DomUpdP (F 1) den tagL P p.1 p.2 := fun p mp => fU p (by simp [mp])
    have hD' : ∀ d ∈ Ds, d ∈ domainKinds := fun d' md => hD d' (by simp [md])
    rcases widen_step obT mono sub fT fN ops inB ob subcB h1 g0 gL gA hd hnt snt neg with ⟨hn, hs, run⟩ | ⟨hs, A, run, gA', sA'⟩
    · refine Or.inl ⟨⟨hn, d, by simp, hs⟩, fun m hm => ?_⟩
      have run := run m hm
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
      rcases widen_fold h1 g0 gL neg Ds U (done ++ [d]) A (by simpa using lU) fU' hD' gA' sA'' with
        ⟨⟨hn, d', md', hs'⟩, rr⟩ | ⟨hs', r, rr, gr, sr⟩
      · refine Or.inl ⟨⟨hn, d', by simp [md'], hs'⟩, fun m hm => ?_⟩
        have run := run m hm
        have rr := rr m hm
        rw [Erlang.lists.«foldl_1/3».eq_def]
        simp only at run rr ⊢
        simp [run, rr]
      · refine Or.inr ⟨fun hn d' md' => ?_, r, fun m hm => ?_, gr, fun kind mk x => by simpa using sr kind mk x⟩
        · rcases List.mem_cons.mp md' with rfl | md'
          · exact hs hn
          · exact hs' hn d' md'
        · have run := run m hm
          have rr := rr m hm
          rw [Erlang.lists.«foldl_1/3».eq_def]
          simp only at run rr ⊢
          simp [run, rr]

theorem widen_tag (h1 : 1 < M) {tag0 tagL : Term} (g0 : TagV B tag0)
    (gL : TagV B tagL) {P : String → V → Prop} (neg : Bool) (Ds : List String) (U : List Term) (lU : U.length = Ds.length)
    (fU : ∀ p ∈ Ds.zip U, DomUpdP (F 1) den tagL P p.1 p.2) (hD : ∀ d ∈ Ds, d ∈ domainKinds) :
    ∃ r, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«map_widen_domains/3» (D (m + 2)) tag0 (Term.list U) (boolAtom neg) = .ok r) ∧
      ((neg = Bool.true ∧ (∃ d ∈ Ds, ¬SubAt den tagL tag0 d) ∧ r = .atom "discard") ∨
       ((neg = Bool.true → ∀ d ∈ Ds, SubAt den tagL tag0 d) ∧ TagV (F 2) r ∧
        ∀ kind ∈ domainKinds, ∀ x, den (tagType r kind) x ↔
          if kind ∈ Ds then den (tagType tag0 kind) x ∨ P kind x else den (tagType tag0 kind) x)) := by
  -- `lists:foldl/3` from `lists:foldl_1/3`.
  have toFoldl : ∀ m res, Erlang.lists.«foldl_1/3» (D (m + 2))
      (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg]) tag0 (Term.list U) =
        res → Erlang.lists.«foldl/3» (D (m + 2))
      (.function false "Elixir.Module.Types.Descr" "-map_widen_domains/3-fun-0-" 2 #[tag0, boolAtom neg]) tag0 (Term.list U) =
        res := fun m res run => by
    cases U with
    | nil =>
      have e : res = .ok tag0 := by simpa [Term.list, Erlang.lists.«foldl_1/3», pure, Except.pure] using run.symm
      subst e
      simp [Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
    | cons x xs =>
      rw [Erlang.lists.«foldl_1/3».eq_def] at run
      simpa [Erlang.lists.«foldl/3», Lynx.Except.guard, Erlang.erlang.«is_function/2», Term.list] using run
  rcases widen_fold obT mono sub fT fN ops inB ob subcB h1 g0 gL neg Ds U [] tag0 lU fU hD
    (TagV.mono (fun _ h => lvl_le mono (Nat.zero_le _) (inB h)) g0) (fun kind _ x => by simp) with
    ⟨⟨hn, hs⟩, rr⟩ | ⟨hs, r, rr, gr, sr⟩
  · refine ⟨.atom "discard", fun m hm => ?_, Or.inl ⟨hn, hs, rfl⟩⟩
    simp only [Elixir.Module.Types.Descr.«map_widen_domains/3», pure_bind, toFoldl m _ (rr m hm)]
    simp [Lynx.Except.tryWith, Lynx.Exception.classTerm, Lynx.Exception.reason]
  · refine ⟨r, fun m hm => ?_, Or.inr ⟨hs, gr, fun kind mk x => by simpa using sr kind mk x⟩⟩
    simp only [Elixir.Module.Types.Descr.«map_widen_domains/3», pure_bind, toFoldl m _ (rr m hm)]
    simp

/-- The fold of `map_update_widen/3` over the negations of a line: kept negations, widened, are removed; the literals
of the output are those of the input and one per negation. -/
theorem widen_negs (h1 : 1 < M) {tagL : Term} (gL : TagV B tagL) {P : String → V → Prop}
    (Ds : List String) (hA : "atom" ∉ Ds) (U : List Term) (lU : U.length = Ds.length)
    (fU : ∀ p ∈ Ds.zip U, DomUpdP (F 1) den tagL P p.1 p.2) (hD : ∀ d ∈ Ds, d ∈ domainKinds) :
    ∀ (negs : List Term), (∀ N ∈ negs, MapLitV B N) → ∀ (out : Term), MField (F 2) out → ∀ (Us : List Term),
      OField (· ∈ Us) out →
      ∃ out', (∀ n, K ≤ n → Erlang.lists.«foldl/3» (D (n + 3))
          (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-1-" 2 #[Term.list U]) out (Term.list negs) =
          .ok out') ∧ MField (F 2) out' ∧ (∃ Us' : List Term, Us'.length ≤ Us.length + negs.length ∧ OField (· ∈ Us') out') ∧
        ∀ w, denMF Ty den out' w = Bool.true ↔ denMF Ty den out w = Bool.true ∧
          ∀ N ∈ negs, KeptNeg den tagL Ds N → ¬NWideP den Ds P N w := by
  intro negs lits out fo Us oo
  obtain ⟨r, ⟨o', eo, fo', ⟨Us', lUs', oUs'⟩, so'⟩, run⟩ := foldl_rel_atU (K := K + 3) "Elixir.Module.Types.Descr"
    "-map_update_widen/3-fun-1-" #[Term.list U]
    (fun pre a => ∃ o', a = o' ∧ MField (F 2) o' ∧
      (∃ Us' : List Term, Us'.length ≤ Us.length + pre.length ∧ OField (· ∈ Us') o') ∧
      ∀ w, denMF Ty den o' w = Bool.true ↔ denMF Ty den out w = Bool.true ∧
      ∀ N ∈ pre, KeptNeg den tagL Ds N → ¬NWideP den Ds P N w) negs
    (fun pre N acc mN ⟨o', ea, fo', ⟨Us₁, lUs₁, oUs₁⟩, so'⟩ => by
      subst ea
      obtain ⟨k, nt, nl, rfl, gn, snl⟩ := lits _ mN
      obtain ⟨r, rr, hr⟩ := widen_tag obT mono sub fT fN ops inB ob subcB h1 gn gL Bool.true Ds U lU fU hD
      have rr : ∀ n, K ≤ n → Elixir.Module.Types.Descr.«map_widen_domains/3» (D (n + 2)) nt (Term.list U) (.atom "true") = .ok r := rr
      have pureE : ∀ n, (D (n + 3)).pure (.function false "Elixir.Module.Types.Descr" "-map_update_widen/3-fun-1-" 2
          #[Term.list U]) #[.tuple #[.integer k, nt, fieldsTerm nl], acc] =
          Elixir.Module.Types.Descr.«-map_update_widen/3-fun-1-/3» (D (n + 2)) (Term.list U)
            (.tuple #[.integer k, nt, fieldsTerm nl]) acc := fun n => by
        rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_widen/3-fun-1-/2».pure]
      rcases hr with ⟨-, ⟨d, md, hs⟩, rfl⟩ | ⟨hs, gr, sr⟩
      · -- Discarded: unchanged.
        refine ⟨acc, ⟨acc, rfl, fo', ⟨Us₁, by simp; omega, oUs₁⟩, fun w => ?_⟩, fun m hm => ?_⟩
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
        · obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
          rw [pureE]
          simp [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-1-/3», rr n (by omega)]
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
        refine ⟨d', ⟨d', rfl, fd, ⟨nb :: Us₁, by simp; omega, od⟩, fun w => ?_⟩, fun m hm => ?_⟩
        · rw [sd, Bool.and_eq_true, so', Bool.not_eq_true']
          have nw : NWideP den Ds P (.tuple #[.integer k, nt, fieldsTerm nl]) w ↔ denMF Ty den nb w = Bool.true := by
            rw [snb, msem_widen obT (TagV.mono (fun _ h => sub (inB h)) gn) (TagV.mono (fun _ h => sub h) gr) hA sr]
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
        · obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
          rw [pureE]
          have ne : r ≠ .atom "discard" := by
            rcases gr with rfl | rfl | ⟨dl, rfl, -⟩
            · simp
            · simp
            · exact fieldsTerm_ne_atom dl "discard"
          simp only [Elixir.Module.Types.Descr.«-map_update_widen/3-fun-1-/3», rr n (by omega), Lynx.Except.ok_bind]
          simp [rnb, rd])
    out ⟨out, rfl, fo, ⟨Us, by simp, oo⟩, fun w => by simp⟩
  subst eo
  exact ⟨r, fun n hn => run (n + 3) (by omega), fo', ⟨Us', lUs', oUs'⟩, so'⟩

end
end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs
variable {nd : Term} {E E' Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}
section
variable {E Ty : Term → Prop} {V : Type} {den : Term → V → Prop}

theorem map_new_shape {tag : Term} (g : TagV E tag) {l : List (Term × Term)} {b : Term}
    (h : Elixir.Module.Types.Descr.«map_new/2» tag (fieldsTerm l) = .ok b) :
    ∃ k : Int, b = .tuple #[.integer k, tag, fieldsTerm l] := by
  obtain ⟨k, leaf, -⟩ := leaf_new_keyM g (l.map fun e => .tuple #[e.1, e.2])
  have r : Elixir.Module.Types.Descr.«map_new/2» tag (fieldsTerm l) = .ok (.tuple #[.integer k, tag, fieldsTerm l]) := by
    simpa [Elixir.Module.Types.Descr.«map_new/2», fieldsTerm] using leaf
  rw [r] at h
  cases h
  exact ⟨k, rfl⟩

/-- The result of `map_update_box/6` as a type holding only maps over a level. -/
theorem mapsD_box {res : Term} {S : MW V → Prop}
    (h : (res = .map [] ∧ ∀ w, ¬S w) ∨ ∃ c, res = .map [(.atom "map", c)] ∧ MField E c ∧
      ∀ w, denMF Ty den c w = Bool.true ↔ S w) : ∃ R, res = .map R ∧ MapsD E Ty den R S := by
  rcases h with ⟨rfl, emp⟩ | ⟨c, rfl, fc, sc⟩
  · exact ⟨[], rfl, mapsD_nil emp⟩
  · exact ⟨_, rfl, mapsD_field fc sc⟩

end
end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs
section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

/-! The old values and errors of `map_update_static_dnf/6` when the return type is asked. -/

theorem any_ok (d : Dispatcher) (m nm : String) (caps : Array Term) (l : List Term)
    (hf : ∀ x ∈ l, ∃ b : Bool, d.pure (.function false m nm 1 caps) #[x] = .ok (boolAtom b)) :
    ∃ c : Bool, Erlang.lists.«any/2» d (.function false m nm 1 caps) (Term.list l) = .ok (boolAtom c) := by
  classical
  let res : Term → Bool := fun x => if h : ∃ b : Bool, d.pure (.function false m nm 1 caps) #[x] = .ok (boolAtom b) then
    Classical.choose h else Bool.false
  refine ⟨l.any res, any_list d m nm caps res l fun x mx => ?_⟩
  have h := hf x mx
  simp only [res, h, dite_true]
  exact Classical.choose_spec h

theorem map_ok (d : Dispatcher) (mo nm : String) (caps : Array Term) (l : List Term)
    (hf : ∀ x ∈ l, ∃ y, d.pure (.function false mo nm 1 caps) #[x] = .ok y) :
    ∃ l' : List Term, Erlang.lists.«map/2» d (.function false mo nm 1 caps) (Term.list l) = .ok (Term.list l') := by
  classical
  let g : Term → Term := fun x => if h : ∃ y, d.pure (.function false mo nm 1 caps) #[x] = .ok y then Classical.choose h
    else .nil
  refine ⟨l.map g, map_list d mo nm caps g l fun x mx => ?_⟩
  have h := hf x mx
  simp only [g, h, dite_true]
  exact Classical.choose_spec h

/-- `domain_key_to_descr/1` on the kinds of keys. -/
theorem domain_descr_ok {s : String} (h : s ∈ domainKinds) :
    ∃ y, Elixir.Module.Types.Descr.«domain_key_to_descr/1» (.atom s) = .ok y := by
  simp only [domainKinds, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, rfl⟩

/-- The errors of the missing domains of `map_update_static_dnf/6`. -/
theorem domain_errors_ok (m : Nat) (mis : List Term) (h : ∀ d ∈ mis, ∃ s ∈ domainKinds, d = .atom s) :
    ∃ errs : List Term, Erlang.lists.«map/2» (D (m + 1))
      (.function false "Elixir.Module.Types.Descr" "-map_update_static_dnf/6-fun-1-" 1 #[]) (Term.list mis) =
        .ok (Term.list errs) :=
  map_ok _ _ _ _ mis fun x mx => by
    obtain ⟨s, ms, rfl⟩ := h x mx
    obtain ⟨y, hy⟩ := domain_descr_ok ms
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_static_dnf/6-fun-1-/1».pure]
    exact ⟨.tuple #[.atom "baddomain", y], by simp [Elixir.Module.Types.Descr.«-map_update_static_dnf/6-fun-1-/1», hy]⟩

end
end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs
section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}
section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}

/-- `map_update_get_domains/5` asking for the type, over the levels: one level per domain above the lines. -/
theorem upd_domains (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
    (htag : ∀ {tag}, TagV B tag → ∀ s, F 0 (tagType tag s)) (hN : F 0 (.map []))
    (ops : ∀ i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K []) {n : Nat} (hn : K + 4 ≤ n) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L) (cb : Term) (hcb : ∃ c : Bool, (D (n + 3)).pure cb #[] = .ok (boolAtom c))
    (Ds : List String) {acc : Term} {j : Nat} (ha : F j acc) (hlj : lines.length ≤ j) (hj : j + Ds.length ≤ M) :
    ∃ (f : Bool) (val mis : List Term) (T : Term),
      Elixir.Module.Types.Descr.«map_update_get_domains/5» (D (n + 4)) (Term.list lines) (Term.list (Ds.map Term.atom))
        acc (.atom "true") cb = .ok (.tuple #[boolAtom f, Term.list val, Term.list mis, T]) ∧ F (j + Ds.length) T ∧
      (∀ x, den T x ↔ den acc x ∨ ∃ s ∈ Ds, ∃ L ∈ lines, LineTag den L s x) ∧ (Ds = [] → f = Bool.false) ∧
      ∀ d ∈ mis, ∃ s ∈ Ds, d = .atom s := by
  obtain ⟨c, hc⟩ := hcb
  obtain ⟨r, ⟨f, val, mis, T, rfl, hT, sT, fD, mD⟩, run⟩ := foldl_rel_atB (m := n + 4) "Elixir.Module.Types.Descr"
    "-map_update_get_domains/5-fun-0-" #[Term.list lines, .atom "true", cb]
    (fun pre a => ∃ (f : Bool) (val mis : List Term) (T : Term), a = .tuple #[boolAtom f, Term.list val, Term.list mis, T] ∧
      F (j + pre.length) T ∧ (∀ x, den T x ↔ den acc x ∨ ∃ s, .atom s ∈ pre ∧ ∃ L ∈ lines, LineTag den L s x) ∧
      (pre = [] → f = Bool.false) ∧ ∀ d ∈ mis, d ∈ pre)
    (Ds.map Term.atom) (fun pre x a ⟨rst, ex⟩ ⟨f, val, mis, T, ea, hT, sT, fD, mD⟩ => by
      subst ea
      have mx : x ∈ Ds.map Term.atom := by rw [← ex]; simp
      have len : pre.length + 1 + rst.length = Ds.length := by
        have := congrArg List.length ex; simp at this; omega
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp mx
      obtain ⟨g, rg, hg, sg⟩ := get_domain1 obT mono htag hN ops lines hl (by omega) s
      have rg := rg (n + 3) (by omega)
      obtain ⟨b, rb, sb⟩ := obT.empty1 (m := n + 3) (by omega) (sub hg)
      obtain ⟨u, hu, ru, su⟩ := (ops (j + pre.length) (by omega)).opt_unionU hT (lvl_le mono (by omega) hg)
      have ru := ru (n + 3) (by omega)
      have hu' : F (j + (pre ++ [Term.atom s]).length) u := by simpa [Nat.add_assoc] using hu
      have hT' : F (j + (pre ++ [Term.atom s]).length) T := by
        simpa [Nat.add_assoc] using mono hT
      rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_get_domains/5-fun-0-/2».pure]
      simp only [Elixir.Module.Types.Descr.«-map_update_get_domains/5-fun-0-/5», rg, rb, Lynx.Except.ok_bind,
        Elixir.Module.Types.Descr.«opt_union/2», ru, Erlang.erlang.«==/2», equal_eq_decide]
      have semU : ∀ x, den u x ↔ den acc x ∨ ∃ s', .atom s' ∈ pre ++ [.atom s] ∧ ∃ L ∈ lines, LineTag den L s' x :=
        fun x => by
          rw [su, sT, sg]
          simp only [List.mem_append, List.mem_singleton, Term.atom.injEq]
          constructor
          · rintro ((h | ⟨s', m', h⟩) | h)
            · exact Or.inl h
            · exact Or.inr ⟨s', Or.inl m', h⟩
            · exact Or.inr ⟨s, Or.inr rfl, h⟩
          · rintro (h | ⟨s', m' | rfl, h⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr ⟨s', m', h⟩)
            · exact Or.inr h
      have semT : b = Bool.true → ∀ x, den T x ↔ den acc x ∨ ∃ s', .atom s' ∈ pre ++ [.atom s] ∧ ∃ L ∈ lines, LineTag den L s' x :=
        fun eb x => by
          rw [sT]
          simp only [List.mem_append, List.mem_singleton, Term.atom.injEq]
          constructor
          · rintro (h | ⟨s', m', h⟩)
            · exact Or.inl h
            · exact Or.inr ⟨s', Or.inl m', h⟩
          · rintro (h | ⟨s', m' | rfl, h⟩)
            · exact Or.inl h
            · exact Or.inr ⟨s', m', h⟩
            · exact absurd ((sg x).mpr h) (sb.mp eb x)
      by_cases sa : s = "atom"
      · subst sa
        cases b
        · refine ⟨_, ⟨Bool.true, .atom "atom" :: val, mis, u, rfl, hu', semU, by simp, fun d md => by simp [mD d md]⟩, ?_⟩
          simp [boolAtom, Lynx.Term.isMember, Term.list]
        · have mis' : ∀ d ∈ Term.atom "atom" :: mis, d ∈ pre ++ [.atom "atom"] := fun d md => by
            rcases List.mem_cons.mp md with rfl | md
            · simp
            · simp [mD d md]
          cases c
          · refine ⟨_, ⟨f, val, .atom "atom" :: mis, T, rfl, hT', semT rfl, by simp, mis'⟩, ?_⟩
            simp [boolAtom, Term.list, hc, Erlang.erlang.«/=/2»]
          · refine ⟨_, ⟨Bool.true, val, .atom "atom" :: mis, T, rfl, hT', semT rfl, by simp, mis'⟩, ?_⟩
            simp [boolAtom, Term.list, hc, Erlang.erlang.«/=/2»]
      · have ne : Term.compare (Term.fuel (.atom s) (.atom "atom")) (.atom s) (.atom "atom") ≠ .eq := by
          rw [atoms_cmp]; exact fun e => sa (Std.compare_eq_iff_eq.mp e)
        cases b
        · refine ⟨_, ⟨Bool.true, .atom s :: val, mis, u, rfl, hu', semU, by simp, fun d md => by simp [mD d md]⟩, ?_⟩
          simp [boolAtom, Lynx.Term.isMember, Term.list, ne]
        · refine ⟨_, ⟨f, val, .atom s :: mis, T, rfl, hT', semT rfl, by simp, fun d md => ?_⟩, ?_⟩
          · rcases List.mem_cons.mp md with rfl | md
            · simp
            · simp [mD d md]
          · simp [boolAtom, Term.list, ne])
    (.tuple #[.atom "false", .nil, .nil, acc]) ⟨Bool.false, [], [], acc, rfl, by simpa using ha, fun x => by simp,
      fun _ => rfl, by simp⟩
  refine ⟨f, val, mis, T, ?_, by simpa using hT, fun x => by rw [sT]; simp, fun e => fD (by simp [e]), fun d md => ?_⟩
  · simpa [Elixir.Module.Types.Descr.«map_update_get_domains/5», boolAtom, Term.list] using run
  · obtain ⟨s, ms, rfl⟩ := List.mem_map.mp (mD d md); exact ⟨s, ms, rfl⟩

end
end
end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs
section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}
section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4)) (obT : OptBase Ty V den K)
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a) (subB : ∀ {a}, B a → Ty a)
  (sub : ∀ {i a}, F i a → Ty a) (ops : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K S)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
  (resp : ∀ {i j e e' v}, F i e → F j e' → compare (fuel e e') e e' = .eq → den e' v → den e v)
include ob mz obT mono inB subB sub ops cv resp

omit subB cv in
/-- `map_update_any_named_key?/2` on the non-empty lines of a map type. -/
theorem any_named_ok {n : Nat} (hn : K + 4 ≤ n) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : fcost lines ≤ M) (ks : List String) :
    ∃ c : Bool, Elixir.Module.Types.Descr.«map_update_any_named_key?/2» (D (n + 4)) (Term.list lines)
      (Term.list (ks.map Term.atom)) = .ok (boolAtom c) := by
  simp only [Elixir.Module.Types.Descr.«map_update_any_named_key?/2»]
  exact any_ok _ _ _ _ _ fun x mx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp mx
    obtain ⟨Fo, rF, hF, -⟩ := mdnf_fetch ob mz mono inB (fun i hi => ops [] i hi) resp a lines hl hc
    have rF := rF n hn
    obtain ⟨ty, o, rfl, hty⟩ := hF
    obtain ⟨b, rb, -⟩ := obT.empty1 (m := n + 3) (by omega) (sub hty)
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_any_named_key?/2-fun-0-/1».pure]
    exact ⟨!b, by cases b <;> simp [Elixir.Module.Types.Descr.«-map_update_any_named_key?/2-fun-0-/2», rF, rb,
      Erlang.erlang.«not/1», boolAtom]⟩

end
end
end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs
section
variable {nd : Term} {E : Term → Prop} {V : Type} {den : Term → V → Prop} {tl : V → Prop} {K : Nat}

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

-- end dnf_old

theorem atoms_of {l : List Term} (h : ∀ r ∈ l, ∃ s, r = .atom s) : ∃ A : List String, l = A.map Term.atom := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons r rs ih =>
    obtain ⟨s, rfl⟩ := h r List.mem_cons_self
    obtain ⟨B, rfl⟩ := ih fun x mx => h x (List.mem_cons_of_mem _ mx)
    exact ⟨s :: B, rfl⟩

end
end Elixir.STTDescrProofsTest.Nest
