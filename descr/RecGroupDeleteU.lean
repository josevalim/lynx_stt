module

public import Erlang.program
public import RecGroupDeleteLaws

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The deletion and replacement of `RecGroupDelete`/`RecGroupDeleteLaws` with results fixed at every call depth from a
bound on: the optimized operations are uniform in the call depth (`OptAt.opt_*U`, `FuseAt.fuseU`), so the leveled
chains give one result for all depths. A second deep invariant can then cover the results (laws fetching from them or
operating on them again). Booleans the walks compute are uniform for free (`bool_unif`): their meaning fixes them. -/

/-- A Boolean computed at every call depth from `K` on, whose meaning is fixed, is the same at all of them. -/
theorem bool_unif {K : Nat} {f : Nat → Except Exception Term} {P : Prop}
    (h : ∀ n, K ≤ n → ∃ s : Bool, f n = .ok (boolAtom s) ∧ (s = Bool.true ↔ P)) :
    ∃ s : Bool, (s = Bool.true ↔ P) ∧ ∀ n, K ≤ n → f n = .ok (boolAtom s) := by
  classical
  refine ⟨decide P, by simp, fun n hn => ?_⟩
  obtain ⟨s, hs, ps⟩ := h n hn
  have : s = decide P := by
    cases s
    · have : ¬P := fun p => by cases ps.mpr p
      simp [this]
    · simp [ps.mp rfl]
  rw [hs, this]

theorem foldl1_rel_atBU {K : Nat} (f : Term) (R : List Term → Term → Prop) (l : List Term)
    (step : ∀ pre x a, (∃ rest, pre ++ x :: rest = l) → R pre a → ∃ a', R (pre ++ [x]) a' ∧
      ∀ m, K ≤ m → (D m).pure f #[x, a] = .ok a') :
    ∀ (rest pre : List Term) acc, pre ++ rest = l → R pre acc →
      ∃ r, R (pre ++ rest) r ∧ ∀ m, K ≤ m → Erlang.lists.«foldl_1/3» (D m) f acc (Term.list rest) = .ok r := by
  intro rest
  induction rest with
  | nil => intro pre acc _ h; exact ⟨acc, by simpa using h, fun m _ => by simp [Erlang.lists.«foldl_1/3»]⟩
  | cons x xs ih =>
    intro pre acc e h
    obtain ⟨a', h', run⟩ := step pre x acc ⟨xs, e⟩ h
    obtain ⟨r, hr, rest⟩ := ih (pre ++ [x]) a' (by simpa using e) h'
    refine ⟨r, by simpa using hr, fun m hm => ?_⟩
    have rest := rest m hm
    rw [Erlang.lists.«foldl_1/3».eq_def]
    simp only at rest ⊢
    simp only [run m hm, Lynx.Except.ok_bind]
    exact rest

/-- Folds whose steps keep a relation between the elements folded so far and the accumulator, knowing the elements
still to fold, with the same steps at every call depth from `K`. -/
theorem foldl_rel_atBU {K : Nat} (mo nm : String) (caps : Array Term) (R : List Term → Term → Prop) (l : List Term)
    (step : ∀ pre x a, (∃ rest, pre ++ x :: rest = l) → R pre a → ∃ a', R (pre ++ [x]) a' ∧
      ∀ m, K ≤ m → (D m).pure (.function false mo nm 2 caps) #[x, a] = .ok a') (acc : Term) (h : R [] acc) :
    ∃ r, R l r ∧ ∀ m, K ≤ m → Erlang.lists.«foldl/3» (D m) (.function false mo nm 2 caps) acc (Term.list l) = .ok r := by
  obtain ⟨r, hr, run⟩ := foldl1_rel_atBU (.function false mo nm 2 caps) R l step l [] acc (by simp) h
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

/-! The projections of tuple lines at an index, uniform in the call depth. -/

section
variable {B : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (tz : TupEx B V den (K + 1))
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a)
  (ops : ∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K [])
  (emp : ∀ {i a}, F i a → ∃ b : Bool, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) a = .ok (boolAtom b)) ∧
    (b = Bool.true ↔ ∀ v, ¬den a v))
  (resp : ∀ {i j e e' v}, F i e → F j e' → compare (fuel e e') e e' = .eq → den e' v → den e v)
include ob tz mono inB ops emp resp

/-- `prepend_tuple_pair_unless_empty_diff/4` keeps the pair of the difference, unless it is empty. -/
theorem prepend_pairLU {j : Nat} (hj : j < M) {f nv b : Term} (hf : F j f) (hnv : F j nv)
    (hb : TField B b) (nb : ∃ w, denTF B den b w = Bool.true) :
    ∃ new, (∀ A m, K ≤ m → Elixir.Module.Types.Descr.«prepend_tuple_pair_unless_empty_diff/4» (D m) f nv b (Term.list A) =
        .ok (Term.list (new ++ A))) ∧ QOkL (F (j + 1)) B den new ∧
      (∀ y w, InPairs B den new y w ↔ (den f y ∧ ¬den nv y) ∧ denTF B den b w = Bool.true) ∧ QF den new ∧
      new.length ≤ 1 := by
  obtain ⟨d, hd, rd, sd⟩ := (ops j hj).opt_diffU hf hnv
  obtain ⟨e, re, se⟩ := emp hd
  cases e
  · refine ⟨[.tuple #[d, b]], fun A m hm => ?_, ?_, fun y w => ?_, fun p mp => ?_, by simp⟩
    · simp [Elixir.Module.Types.Descr.«prepend_tuple_pair_unless_empty_diff/4»,
        Elixir.Module.Types.Descr.«opt_difference/2», rd m hm, re m hm, Lynx.Term.isMember, Term.list]
    · intro p mp; simp at mp; subst mp; exact ⟨d, b, rfl, hd, hb, nb⟩
    · simp [InPairs, pairIn_iff, sd]
    · simp at mp; subst mp
      exact ⟨d, b, rfl, Classical.byContradiction fun none => by
        have := se.mpr fun v hv => none ⟨v, hv⟩
        cases this⟩
  · refine ⟨[], fun A m hm => ?_, by simp [QOkL], fun y w => ?_, by simp [QF], by simp⟩
    · simp [Elixir.Module.Types.Descr.«prepend_tuple_pair_unless_empty_diff/4»,
        Elixir.Module.Types.Descr.«opt_difference/2», rd m hm, re m hm, Lynx.Term.isMember]
    · simp only [InPairs, List.not_mem_nil, false_and, exists_false, false_iff, not_and]
      intro h₁ _
      exact se.mp rfl y ((sd y).mpr h₁)


/-- One step of `tuple_project_negative_pairs/3`: a pair minus a negated pair, as pairs of non-empty tuple types. -/
theorem project_stepLU {j : Nat} (hj : j < M) {nv nb x : Term} (hnv : F j nv)
    (hnb : TField B nb) (hx : QOkL (F j) B den [x]) :
    ∃ new, (∀ A m, K + 1 ≤ m → Elixir.Module.Types.Descr.«-tuple_project_negative_pairs/3-fun-0-/4» (D m) nb nv x (Term.list A) =
        .ok (Term.list (new ++ A))) ∧ QOkL (F (j + 1)) B den new ∧
      (∀ y w, InPairs B den new y w ↔ PairIn B den x y w ∧ ¬(den nv y ∧ denTF B den nb w = Bool.true)) ∧
        (QF den [x] → QF den new) ∧ new.length ≤ 2 := by
  obtain ⟨f, b, rfl, hf, hb, nbw⟩ := hx _ List.mem_cons_self
  obtain ⟨ib, rib, tib, sib, -⟩ := tuple_inter_lh (den := den) hb hnb
  obtain ⟨eib, reib, seib⟩ := tz tib
  obtain ⟨i_f, hif, rif, sif⟩ := (ops j hj).opt_interU hf hnv
  obtain ⟨e1, re1, se1⟩ := emp hif
  obtain ⟨db, rdb, tdb, sdb, -⟩ := tuple_diff_lh ob.litOk hb hnb
  obtain ⟨e2, re2, se2⟩ := tz tdb
  obtain ⟨pnew, rp, qp, sp, fp, lp⟩ := prepend_pairLU ob tz mono inB ops emp resp hj hf hnv hb nbw
  have keepSem : ∀ y w, InPairs B den [.tuple #[f, b]] y w ↔ PairIn B den (.tuple #[f, b]) y w := fun y w => by
    simp [InPairs]
  by_cases keep : (∃ k r, nb = .tuple #[k, .atom "closed", r]) ∧ eib = Bool.true
  · obtain ⟨⟨k, r, rfl⟩, rfl⟩ := keep
    refine ⟨[.tuple #[f, b]], fun A m hm => ?_, hx.mono mono, fun y w => ?_, id, by simp⟩
    · rw [Elixir.Module.Types.Descr.«-tuple_project_negative_pairs/3-fun-0-/4».eq_def]
      simp [rib, reib m hm, Lynx.Term.isMember, Term.list]
    · rw [keepSem, pairIn_iff]
      refine ⟨fun h => ⟨h, fun ⟨_, h'⟩ => ?_⟩, fun h => h.1⟩
      have := seib.mp rfl w
      rw [sib, h.2, h'] at this
      cases this
  -- The pair meets the negated pair: the intersection of the remaining tuples is not known to be empty.
  cases e1
  · cases e2
    · refine ⟨pnew ++ [.tuple #[i_f, db]], fun A m hm => ?_, ?_, fun y w => ?_, fun _ p mp => ?_, by simp; omega⟩
      · rw [Elixir.Module.Types.Descr.«-tuple_project_negative_pairs/3-fun-0-/4».eq_def]
        have rp' := rp (.tuple #[i_f, db] :: A) m (by omega)
        simp only [Term.list] at rp'
        by_cases hc : ∃ k r, nb = .tuple #[k, .atom "closed", r]
        · obtain ⟨k, r, rfl⟩ := hc
          have : eib = Bool.false := by
            cases eib
            · rfl
            · exact absurd ⟨⟨k, r, rfl⟩, rfl⟩ keep
          subst this
          simp [rib, reib m hm, Lynx.Term.isMember, Elixir.Module.Types.Descr.«opt_intersection/2», rif m (by omega), re1 m (by omega), rdb,
            re2 m hm, rp']
        · simp only
          split
          · exact absurd ⟨_, _, rfl⟩ hc
          · simp [Lynx.Term.isMember, Elixir.Module.Types.Descr.«opt_intersection/2», rif m (by omega), re1 m (by omega), rdb, re2 m hm, rp']
      · intro p mp
        rcases List.mem_append.mp mp with mp | mp
        · exact qp p mp
        · simp at mp; subst mp
          refine ⟨i_f, db, rfl, hif, tdb, ?_⟩
          exact Classical.byContradiction fun none => by
            have := se2.mpr fun v => by
              cases h : denTF B den db v
              · rfl
              · exact absurd ⟨v, h⟩ none
            cases this
      · simp only [InPairs, List.mem_append, List.mem_singleton] at sp ⊢
        rw [pairIn_iff]
        constructor
        · rintro ⟨p, mp | rfl, hp⟩
          · obtain ⟨⟨h₁, h₂⟩, h₃⟩ := (sp y w).mp ⟨p, mp, hp⟩
            exact ⟨⟨h₁, h₃⟩, fun h => h₂ h.1⟩
          · rw [pairIn_iff, sif, sdb] at hp
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
            refine ⟨⟨hp.1.1, hp.2.1⟩, fun h => ?_⟩
            rw [h.2] at hp; cases hp.2.2
        · rintro ⟨⟨h₁, h₂⟩, h₃⟩
          by_cases hn : den nv y
          · refine ⟨_, Or.inr rfl, ?_⟩
            rw [pairIn_iff, sif, sdb, h₂]
            cases h : denTF B den nb w
            · exact ⟨⟨h₁, hn⟩, rfl⟩
            · exact absurd ⟨hn, h⟩ h₃
          · obtain ⟨p, mp, hp⟩ := (sp y w).mpr ⟨⟨h₁, hn⟩, h₂⟩
            exact ⟨p, Or.inl mp, hp⟩
      · rcases List.mem_append.mp mp with mp | mp
        · exact fp p mp
        · simp at mp; subst mp
          exact ⟨i_f, db, rfl, Classical.byContradiction fun none => by
            have := se1.mpr fun v hv => none ⟨v, hv⟩
            cases this⟩
    · refine ⟨pnew, fun A m hm => ?_, qp, fun y w => ?_, fun _ => fp, by omega⟩
      · rw [Elixir.Module.Types.Descr.«-tuple_project_negative_pairs/3-fun-0-/4».eq_def]
        by_cases hc : ∃ k r, nb = .tuple #[k, .atom "closed", r]
        · obtain ⟨k, r, rfl⟩ := hc
          have : eib = Bool.false := by
            cases eib
            · rfl
            · exact absurd ⟨⟨k, r, rfl⟩, rfl⟩ keep
          subst this
          simp [rib, reib m hm, Lynx.Term.isMember, Elixir.Module.Types.Descr.«opt_intersection/2», rif m (by omega), re1 m (by omega), rdb, re2 m hm, rp A m (by omega)]
        · simp only
          split
          · exact absurd ⟨_, _, rfl⟩ hc
          · simp [Lynx.Term.isMember, Elixir.Module.Types.Descr.«opt_intersection/2», rif m (by omega), re1 m (by omega), rdb, re2 m hm, rp A m (by omega)]
      · rw [sp, pairIn_iff]
        have cover : ∀ w, denTF B den b w = Bool.true → denTF B den nb w = Bool.true := fun w h => by
          have := se2.mp rfl w
          rw [sdb, h] at this
          simpa using this
        constructor
        · rintro ⟨⟨h₁, h₂⟩, h₃⟩; exact ⟨⟨h₁, h₃⟩, fun h => h₂ h.1⟩
        · rintro ⟨⟨h₁, h₂⟩, h₃⟩; exact ⟨⟨h₁, fun hn => h₃ ⟨hn, cover w h₂⟩⟩, h₂⟩
  · refine ⟨[.tuple #[f, b]], fun A m hm => ?_, hx.mono mono, fun y w => ?_, id, by simp⟩
    · rw [Elixir.Module.Types.Descr.«-tuple_project_negative_pairs/3-fun-0-/4».eq_def]
      by_cases hc : ∃ k r, nb = .tuple #[k, .atom "closed", r]
      · obtain ⟨k, r, rfl⟩ := hc
        have : eib = Bool.false := by
          cases eib
          · rfl
          · exact absurd ⟨⟨k, r, rfl⟩, rfl⟩ keep
        subst this
        simp [rib, reib m hm, Lynx.Term.isMember, Elixir.Module.Types.Descr.«opt_intersection/2», rif m (by omega), re1 m (by omega), Term.list]
      · simp only
        split
        · exact absurd ⟨_, _, rfl⟩ hc
        · simp [Lynx.Term.isMember, Elixir.Module.Types.Descr.«opt_intersection/2», rif m (by omega), re1 m (by omega), Term.list]
    · rw [keepSem, pairIn_iff]
      refine ⟨fun h => ⟨h, fun h' => (se1.mp rfl) y ((sif y).mpr ⟨h.1, h'.1⟩)⟩, fun h => h.1⟩

theorem project_pairsLU (P : List Term) (hP : ∀ p ∈ P, PairOk B p) (hPM : P.length ≤ M)
    {value rest : Term} (hv : F 0 value) (hr : TField B rest) (nr : ∃ w, denTF B den rest w = Bool.true) :
    ∃ Q, (∀ n, K + 1 ≤ n → Elixir.Module.Types.Descr.«tuple_project_negative_pairs/3» (D (n + 2)) (Term.list P) value
        rest = .ok (Term.list Q)) ∧ QOkL (F P.length) B den Q ∧
      (∀ y w, InPairs B den Q y w ↔ den value y ∧ denTF B den rest w = Bool.true ∧ ∀ p ∈ P, ¬PairIn B den p y w) ∧
        ((∃ y, den value y) → QF den Q) ∧ Q.length ≤ 2 ^ P.length := by
  obtain ⟨r, ⟨Q, rfl, qQ, sQ, fQ, lQ⟩, run⟩ := foldl_rel_atBU (K := K + 3) "Elixir.Module.Types.Descr"
    "-tuple_project_negative_pairs/3-fun-1-" #[]
    (fun pre a => ∃ Q, a = Term.list Q ∧ QOkL (F pre.length) B den Q ∧ (∀ y w, InPairs B den Q y w ↔
      den value y ∧ denTF B den rest w = Bool.true ∧ ∀ p ∈ pre, ¬PairIn B den p y w) ∧
      ((∃ y, den value y) → QF den Q) ∧ Q.length ≤ 2 ^ pre.length) P
    (fun pre x a ⟨rst, ex⟩ ⟨Q, ea, qQ, sQ, fQ, lQ⟩ => by
      subst ea
      have mx : x ∈ P := by rw [← ex]; simp
      have hj : pre.length < M := by
        have := congrArg List.length ex; simp at this; omega
      obtain ⟨nv, nb, rfl, hnv, hnb⟩ := hP x mx
      have each : ∀ p ∈ Q, ∃ new, (∀ A n, K + 1 ≤ n → Elixir.Module.Types.Descr.«-tuple_project_negative_pairs/3-fun-0-/4»
          (D n) nb nv p (Term.list A) = .ok (Term.list (new ++ A))) ∧ QOkL (F (pre.length + 1)) B den new ∧
          (∀ y w, InPairs B den new y w ↔ PairIn B den p y w ∧ ¬(den nv y ∧ denTF B den nb w = Bool.true)) ∧
          (QF den [p] → QF den new) ∧ new.length ≤ 2 :=
        fun p mp => project_stepLU ob tz mono inB ops emp resp hj (lvl_le mono (Nat.zero_le _) (inB hnv)) hnb
          fun p' mp' => by rw [List.mem_singleton] at mp'; rw [mp']; exact qQ p mp
      classical
      let h : Term → List Term := fun p => if hp : p ∈ Q then Classical.choose (each p hp) else []
      have hh : ∀ p ∈ Q, (∀ A n, K + 1 ≤ n → Elixir.Module.Types.Descr.«-tuple_project_negative_pairs/3-fun-0-/4»
          (D n) nb nv p (Term.list A) = .ok (Term.list (h p ++ A))) ∧ QOkL (F (pre.length + 1)) B den (h p) ∧
          (∀ y w, InPairs B den (h p) y w ↔ PairIn B den p y w ∧ ¬(den nv y ∧ denTF B den nb w = Bool.true)) ∧
          (QF den [p] → QF den (h p)) ∧ (h p).length ≤ 2 := by
        intro p mp
        simp only [h, dite_eq_left mp]
        exact Classical.choose_spec (each p mp)
      have inner : ∀ k, K + 1 ≤ k → Erlang.lists.«foldl/3» (D (k + 1))
          (.function false "Elixir.Module.Types.Descr" "-tuple_project_negative_pairs/3-fun-0-" 2 #[nb, nv])
          (Term.list []) (Term.list Q) = .ok (Term.list (Q.reverse.flatMap h ++ [])) := fun k hk =>
        foldl_lists (K := K + 2) "Elixir.Module.Types.Descr" "-tuple_project_negative_pairs/3-fun-0-"
          #[nb, nv] h Q (fun p mp A m' hm' => by
            obtain ⟨k', rfl⟩ : ∃ k', m' = k' + 1 := ⟨m' - 1, by omega⟩
            rw [Erlang.program.«Elixir.Module.Types.Descr:-tuple_project_negative_pairs/3-fun-0-/2».pure]
            exact (hh p mp).1 A k' (by omega)) [] (m := k + 1) (by omega)
      refine ⟨Term.list (Q.reverse.flatMap h), ⟨Q.reverse.flatMap h, rfl, fun p mp => ?_, fun y w => ?_, fun nv p mp => ?_,
        ?_⟩, ?_⟩
      · simp only [List.mem_flatMap, List.mem_reverse] at mp
        obtain ⟨q, mq, mp⟩ := mp
        simpa using (hh q mq).2.1 p mp
      · simp only [InPairs, List.mem_flatMap, List.mem_reverse, List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨p, ⟨q, mq, mp⟩, hp⟩
          obtain ⟨hq, hn'⟩ := ((hh q mq).2.2.1 y w).mp ⟨p, mp, hp⟩
          obtain ⟨h₁, h₂, h₃⟩ := (sQ y w).mp ⟨q, mq, hq⟩
          refine ⟨h₁, h₂, fun p' mp' hp' => ?_⟩
          rcases mp' with mp' | rfl
          · exact h₃ p' mp' hp'
          · exact hn' (pairIn_iff.mp hp')
        · rintro ⟨h₁, h₂, h₃⟩
          obtain ⟨q, mq, hq⟩ := (sQ y w).mpr ⟨h₁, h₂, fun p' mp' => h₃ p' (Or.inl mp')⟩
          obtain ⟨p, mp, hp⟩ := ((hh q mq).2.2.1 y w).mpr ⟨hq, fun h => h₃ _ (Or.inr rfl) (pairIn_iff.mpr h)⟩
          exact ⟨p, ⟨q, mq, mp⟩, hp⟩
      · simp only [List.mem_flatMap, List.mem_reverse] at mp
        obtain ⟨q, mq, mp⟩ := mp
        exact (hh q mq).2.2.2.1 (fun p' mp' => by rw [List.mem_singleton] at mp'; rw [mp']; exact fQ nv q mq) p mp
      · have := flatMap_len_le (Q.reverse) h 2 fun q mq => (hh q (List.mem_reverse.mp mq)).2.2.2.2
        simp only [List.length_reverse] at this
        simp only [List.length_append, List.length_singleton, Nat.pow_succ]
        omega
      · intro m hm
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
        rw [Erlang.program.«Elixir.Module.Types.Descr:-tuple_project_negative_pairs/3-fun-1-/2».pure]
        simpa [Elixir.Module.Types.Descr.«-tuple_project_negative_pairs/3-fun-1-/2»] using inner k (by omega))
    (Term.list [.tuple #[value, rest]]) ⟨[.tuple #[value, rest]], rfl, fun p mp => by
      simp at mp; subst mp; exact ⟨value, rest, rfl, hv, hr, nr⟩, fun y w => by simp [InPairs, pairIn_iff],
      fun ⟨y, hy⟩ p mp => by simp at mp; subst mp; exact ⟨value, rest, rfl, y, hy⟩, by simp⟩
  exact ⟨Q, fun n hn => by simpa [Elixir.Module.Types.Descr.«tuple_project_negative_pairs/3»] using run (n + 2) (by omega),
    qQ, sQ, fQ, lQ⟩

end

/-! The leveled deletion, uniform in the call depth. -/

section
variable {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

/-- `tuple_split_negative_pairs/2` splits the negated literals of a line at an index. -/
theorem split_pairsOU (ef : OptBase E V den K) (negs : List Term) (lits : ∀ N ∈ negs, TupleLit E N) (i : Nat) :
    ∃ P, (∀ m, Elixir.Module.Types.Descr.«tuple_split_negative_pairs/2» (D m) (Term.list negs) (.integer i) =
      .ok (Term.list P)) ∧
      (∀ p ∈ P, PairOk E p) ∧ (∀ (v₁ : List V) y v₂, v₁.length = i →
        ((∃ N ∈ negs, LitSem den N (v₁ ++ y :: v₂)) ↔ ∃ p ∈ P, PairIn E den p y (v₁ ++ v₂))) ∧
      P.length ≤ negs.length := by
  have each : ∀ N ∈ negs, (∀ (A : List Term) m', 0 ≤ m' →
      (D m').pure (.function false "Elixir.Module.Types.Descr" "-tuple_split_negative_pairs/2-fun-0-" 2 #[.integer i])
        #[N, Term.list A] = .ok (Term.list (splitH i N ++ A))) ∧ (∀ p ∈ splitH i N, PairOk E p) ∧
      ∀ (v₁ : List V) y v₂, v₁.length = i →
        (LitSem den N (v₁ ++ y :: v₂) ↔ ∃ p ∈ splitH i N, PairIn E den p y (v₁ ++ v₂)) := by
    intro N mN
    obtain ⟨k, tag, l, rfl, g, hl⟩ := lits N mN
    obtain ⟨res, run, ⟨rfl, none⟩ | ⟨ok, ne, -, sem⟩⟩ := take_pairO ef g hl i
    · have h : splitH i (.tuple #[.integer k, .atom tag, Term.list l]) = [] := by simp [splitH, run]
      refine ⟨fun A m' _ => ?_, by simp [h], fun v₁ y v₂ len => ?_⟩
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-tuple_split_negative_pairs/2-fun-0-/2».pure, h]
        simp [Elixir.Module.Types.Descr.«-tuple_split_negative_pairs/2-fun-0-/3», run]
      · simp only [h, List.not_mem_nil, false_and, exists_false, iff_false]
        exact fun hN => none v₁ y v₂ len (lit_sem hN)
    · have h : splitH i (.tuple #[.integer k, .atom tag, Term.list l]) = [res] := by simp [splitH, run, ne]
      refine ⟨fun A m' _ => ?_, by simp [h, ok], fun v₁ y v₂ len => ?_⟩
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-tuple_split_negative_pairs/2-fun-0-/2».pure, h]
        simp only [Elixir.Module.Types.Descr.«-tuple_split_negative_pairs/2-fun-0-/3», run, Lynx.Except.ok_bind]
        rfl
      · simp only [h, List.mem_singleton, exists_eq_left]
        rw [← sem v₁ y v₂ len]
        exact ⟨lit_sem, fun hv => ⟨k, tag, l, rfl, hv⟩⟩
  have fold := fun m => foldl_lists (K := 0) "Elixir.Module.Types.Descr" "-tuple_split_negative_pairs/2-fun-0-"
    #[.integer i] (splitH i) negs (fun N mN A m' h => (each N mN).1 A m' h) [] (m := m) (Nat.zero_le _)
  refine ⟨negs.reverse.flatMap (splitH i), fun m => ?_, fun p mp => ?_, fun v₁ y v₂ len => ?_, ?_⟩
  · simpa [Elixir.Module.Types.Descr.«tuple_split_negative_pairs/2»] using fold m
  · simp only [List.mem_flatMap, List.mem_reverse] at mp
    obtain ⟨N, mN, mp⟩ := mp
    exact (each N mN).2.1 p mp
  · simp only [List.mem_flatMap, List.mem_reverse]
    constructor
    · rintro ⟨N, mN, hN⟩
      obtain ⟨p, mp, hp⟩ := ((each N mN).2.2 v₁ y v₂ len).mp hN
      exact ⟨p, ⟨N, mN, mp⟩, hp⟩
    · rintro ⟨p, ⟨N, mN, mp⟩, hp⟩
      exact ⟨N, mN, ((each N mN).2.2 v₁ y v₂ len).mpr ⟨p, mp, hp⟩⟩
  · have := flatMap_len_le negs.reverse (splitH i) 1 fun N _ => splitH_len i N
    simpa using this


end


section
variable {B : Term → Prop} {V : Type} {den den' : Term → V → Prop} {K M U : Nat} {F G : Nat → Term → Prop}
  (ob : OptBase B V den K) (tz : TupEx B V den (K + 1))
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a)
  (ops : ∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) V den K [])
  (emp : ∀ {i a}, F i a → ∃ b : Bool, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) a = .ok (boolAtom b)) ∧
    (b = Bool.true ↔ ∀ v, ¬den a v))
  (resp : ∀ {i j e e' v}, F i e → F j e' → compare (fuel e e') e e' = .eq → den e' v → den e v)
  (gmono : ∀ {j a}, G j a → G (j + 1) a) (gB : ∀ {a}, B a → G 0 a)
  (gob : ∀ j, j ≤ U → OptBase (G j) V den' K) (gfu : ∀ j, j < U → FuseAt (G j) (G (j + 1)) V den' K)
  (tB : ∀ e, B e → ∀ w, den e w ↔ den' e w)

section
include ob mono inB ops emp

/-- `tuple_pair_projection_keeps_full_snd?/2`, the same at every call depth from `K` on. -/
theorem keeps_sndLU (P : List Term) (hP : ∀ p ∈ P, PairOk B p) (hPM : P.length + 1 ≤ M)
    {value : Term} (hv : F 0 value) : ∃ s : Bool,
      (s = Bool.true ↔ ∃ y, den value y ∧ ∀ p ∈ P, ∀ f nb, p = .tuple #[f, nb] → ¬den f y) ∧
      ∀ n, K ≤ n → Elixir.Module.Types.Descr.«tuple_pair_projection_keeps_full_snd?/2» (D (n + 1)) (Term.list P) value =
        .ok (boolAtom s) :=
  bool_unif (f := fun n => Elixir.Module.Types.Descr.«tuple_pair_projection_keeps_full_snd?/2» (D (n + 1))
    (Term.list P) value) fun n hn => keeps_sndL ob mono inB ops emp hn P hP hPM hv

end

section
include ob gmono gB gob gfu tB
omit ob gB tB in
/-- One union of the fold, one level up. -/
theorem union_stepGU {j : Nat} (hj : j < U) {x y : Term} (hx : TField (G j) x)
    (hy : TField (G j) y) :
    ∃ r, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«opt_tuple_union/2» (D m) x y = .ok r) ∧ TField (G (j + 1)) r ∧
      ∀ w, denTF (G U) den' r w = (denTF (G U) den' x w || denTF (G U) den' y w) := by
  obtain ⟨r, run, fr, sr⟩ := opt_tuple_union_semU (gob (j + 1) (by omega)) gmono (gfu j hj) hx hy
  have rU : ∀ {e e' : Term} {v : V}, G U e → G U e' → compare (fuel e e') e e' = .eq → den' e' v → den' e v :=
    fun he he' c d => (gob U (Nat.le_refl _)).resp he he' c d
  have rJ : ∀ {e e' : Term} {v : V}, G (j + 1) e → G (j + 1) e' → compare (fuel e e') e e' = .eq → den' e' v →
      den' e v := fun he he' c d => (gob (j + 1) (by omega)).resp he he' c d
  have up : ∀ {a}, G (j + 1) a → G U a := fun h => lvl_le gmono (by omega) h
  refine ⟨r, run, fr, fun w => ?_⟩
  rw [denTF_classUp (E := G (j + 1)) (E' := G U) (den := den') up rJ rU fr,
    denTF_classUp (E := G (j + 1)) (E' := G U) (den := den') up rJ rU (tfield_up gmono hx),
    denTF_classUp (E := G (j + 1)) (E' := G U) (den := den') up rJ rU (tfield_up gmono hy), sr]

end

section
include ob tz mono inB ops emp resp gmono gB gob gfu tB

/-- One step of `tuple_delete_static/2`: a line without the element at an index, united with an accumulator of a union
level, as many levels up as the pieces of the line. -/
theorem delete_stepLU (i : Nat) {L : Term} (hL : TLine B L)
    (ne : ∃ v, InLine den L v ∧ i < List.length v) (hLM : lineCost L ≤ M) {j : Nat} (hjU : j + dcost L ≤ U)
    {acc : Term} (ha : TField (G j) acc) :
    ∃ r, (∀ n, K + 1 ≤ n →
      Elixir.Module.Types.Descr.«-tuple_delete_static/2-fun-1-/3» (D (n + 2)) (.integer i) L acc = .ok r) ∧
      TField (G (j + dcost L)) r ∧
      ∀ w, denTF (G U) den' r w = Bool.true ↔ denTF (G U) den' acc w = Bool.true ∨ Proj den L i w := by
  obtain ⟨tag, l, negs, rfl, g, hl, lits⟩ := hL
  rw [dcost_eq] at hjU ⊢
  rw [lineCost_eq] at hLM
  obtain ⟨res, rt, ⟨rfl, none⟩ | ⟨⟨value, rest, rfl, hv, hr⟩, nemp, lng, sem⟩⟩ := take_pairO ob g hl i
  · -- No tuple of the line is long enough: there are none.
    exfalso
    obtain ⟨v, hv, lt⟩ := ne
    obtain ⟨hv, -⟩ := inLine_iff.mp hv
    obtain ⟨v₁, v₂, rfl, l₁⟩ := split_at (w := v) (i := i) (by omega)
    cases v₂ with
    | nil => simp at lt; omega
    | cons y v₂ => exact none v₁ y v₂ l₁ hv
  -- The values and remaining tuples of the line are not empty.
  obtain ⟨y₀, w₀, hy₀, hw₀⟩ : ∃ y w, den value y ∧ denTF B den rest w = Bool.true := by
    obtain ⟨v, hv, lt⟩ := ne
    obtain ⟨hv, -⟩ := inLine_iff.mp hv
    obtain ⟨v₁, v₂, rfl, l₁⟩ := split_at (w := v) (i := i) (by omega)
    cases v₂ with
    | nil => simp at lt; omega
    | cons y v₂ => exact ⟨y, _, pairIn_iff.mp ((sem v₁ y v₂ l₁).mp hv)⟩
  have restLong : ∀ w, denTF B den rest w = Bool.true → i ≤ List.length w := fun w h => lng y₀ w (pairIn_iff.mpr ⟨hy₀, h⟩)
  have fieldG : ∀ k {x}, TField B x → TField (G k) x := fun k x hx =>
    tfield_up (fun h => lvl_le gmono (Nat.zero_le _) (gB h)) hx
  have upG : ∀ {k k' x}, k ≤ k' → TField (G k) x → TField (G k') x := fun {k k' _} le hx =>
    tfield_up (E := G k) (E' := G k') (fun h => lvl_le (F := G) gmono le h) hx
  cases negs with
  | nil =>
    obtain ⟨r, rr, tr, sr⟩ := union_stepGU gmono gob gfu (j := j) (by simp at hjU; omega)
      (fieldG j hr) ha
    refine ⟨r, fun n hn => ?_, by simpa using tr, fun w => ?_⟩
    · simp [Elixir.Module.Types.Descr.«-tuple_delete_static/2-fun-1-/3», rt, rr (n + 2) (by omega)]
    · rw [sr, denB_up ob gmono gB gob tB hr, Bool.or_eq_true, or_comm]
      refine or_congr Iff.rfl ⟨fun h => ?_, fun ⟨v₁, y, v₂, e, l₁, h⟩ => ?_⟩
      · obtain ⟨w₁, w₂, rfl, l₁⟩ := split_at (restLong w h)
        exact ⟨w₁, y₀, w₂, rfl, l₁, inLine_iff.mpr ⟨(sem w₁ y₀ w₂ l₁).mpr (pairIn_iff.mpr ⟨hy₀, h⟩), by simp⟩⟩
      · subst e
        exact (pairIn_iff.mp ((sem v₁ y v₂ l₁).mp (inLine_iff.mp h).1)).2
  | cons N negs =>
    obtain ⟨P, rP, okP, semP, lenP⟩ := split_pairsOU (den := den) ob (N :: negs) lits i
    simp only [List.length_cons] at lenP hLM hjU ⊢
    have p2 : 2 ^ P.length ≤ 2 ^ (negs.length + 1) := Nat.pow_le_pow_right (by omega) lenP
    have p1 := Nat.two_pow_pos P.length
    obtain ⟨s, ss, rs⟩ := keeps_sndLU ob mono inB ops emp P okP (by omega) (inB hv)
    have line : ∀ v₁ y v₂, List.length v₁ = i → (InLine den (.tuple #[.atom tag, Term.list l, Term.list (N :: negs)])
        (v₁ ++ y :: v₂) ↔ (den value y ∧ denTF B den rest (v₁ ++ v₂) = Bool.true) ∧
          ¬∃ p ∈ P, PairIn B den p y (v₁ ++ v₂)) := by
      intro v₁ y v₂ l₁
      rw [inLine_iff, sem v₁ y v₂ l₁, pairIn_iff, ← semP v₁ y v₂ l₁]
      simp only [not_exists, not_and]
    cases s
    · obtain ⟨Q, rQ, qQ, sQ, fQ, lQ⟩ := project_pairsLU ob tz mono inB ops emp resp P okP (by omega) (inB hv) hr
        ⟨w₀, hw₀⟩
      have fQ := fQ ⟨y₀, hy₀⟩
      obtain ⟨u, ⟨tu, su⟩, ru⟩ := foldl_rel_atBU (K := K + 1) "Elixir.Module.Types.Descr" "-tuple_delete_static/2-fun-0-" #[]
        (fun pre a => TField (G (j + pre.length)) a ∧ ∀ w, denTF (G U) den' a w = Bool.true ↔
          denTF (G U) den' acc w = Bool.true ∨ ∃ p ∈ pre, ∃ f b, p = .tuple #[f, b] ∧ denTF B den b w = Bool.true) Q
        (fun pre x a ⟨rst, ex⟩ ⟨ta, sa⟩ => by
          have mx : x ∈ Q := by rw [← ex]; simp
          have len : pre.length + 1 + rst.length = Q.length := by rw [← ex]; simp; omega
          obtain ⟨f, b, rfl, -, hb, -⟩ := qQ x mx
          obtain ⟨c, rc, tc, sc⟩ := union_stepGU gmono gob gfu (j := j + pre.length) (by omega)
            (fieldG _ hb) ta
          refine ⟨c, ⟨by simpa [Nat.add_assoc] using tc, fun w => ?_⟩, ?_⟩
          · rw [sc, Bool.or_eq_true, sa, denB_up ob gmono gB gob tB hb]
            constructor
            · rintro (h | h | ⟨p, mp, h⟩)
              · exact Or.inr ⟨_, by simp, f, b, rfl, h⟩
              · exact Or.inl h
              · exact Or.inr ⟨p, by simp [mp], h⟩
            · rintro (h | ⟨p, mp, f', b', e, h⟩)
              · exact Or.inr (Or.inl h)
              simp only [List.mem_append, List.mem_singleton] at mp
              rcases mp with mp | rfl
              · exact Or.inr (Or.inr ⟨p, mp, f', b', e, h⟩)
              · simp only [Term.tuple.injEq] at e
                obtain ⟨rfl, rfl, -⟩ := e
                exact Or.inl h
          · intro m hm
            obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
            rw [Erlang.program.«Elixir.Module.Types.Descr:-tuple_delete_static/2-fun-0-/2».pure]
            simpa [Elixir.Module.Types.Descr.«-tuple_delete_static/2-fun-0-/2»] using rc k (by omega))
        acc ⟨by simpa using ha, fun w => by simp⟩
      refine ⟨u, fun n hn => ?_, upG (by omega) tu, fun w => ?_⟩
      · simp [Elixir.Module.Types.Descr.«-tuple_delete_static/2-fun-1-/3», Term.list, rt, rP (n + 2),
          rs (n + 1) (by omega), rQ n hn, ru (n + 2) (by omega), boolAtom, Lynx.Term.isMember]
      · rw [su]
        refine or_congr Iff.rfl ⟨fun ⟨p, mp, f, b, e, h⟩ => ?_, fun ⟨v₁, y, v₂, e, l₁, h⟩ => ?_⟩
        · subst e
          obtain ⟨f', b', e, y, hy⟩ := fQ _ mp
          simp only [Term.tuple.injEq] at e
          obtain ⟨rfl, rfl, -⟩ := e
          obtain ⟨h₁, h₂, h₃⟩ := (sQ y w).mp ⟨_, mp, pairIn_iff.mpr ⟨hy, h⟩⟩
          obtain ⟨w₁, w₂, rfl, l₁⟩ := split_at (restLong w h₂)
          exact ⟨w₁, y, w₂, rfl, l₁, (line w₁ y w₂ l₁).mpr ⟨⟨h₁, h₂⟩, fun ⟨p, mp, hp⟩ => h₃ p mp hp⟩⟩
        · subst e
          obtain ⟨⟨h₁, h₂⟩, h₃⟩ := (line v₁ y v₂ l₁).mp h
          obtain ⟨p, mp, f, b, rfl, -, hb⟩ := (sQ y (v₁ ++ v₂)).mpr ⟨h₁, h₂, fun p mp hp => h₃ ⟨p, mp, hp⟩⟩
          exact ⟨_, mp, f, b, rfl, hb⟩
    · obtain ⟨y, hy, out⟩ := ss.mp rfl
      obtain ⟨r, rr, tr, sr⟩ := union_stepGU gmono gob gfu (j := j) (by omega)
        (fieldG j hr) ha
      refine ⟨r, fun n hn => ?_, upG (by omega) tr, fun w => ?_⟩
      · simp [Elixir.Module.Types.Descr.«-tuple_delete_static/2-fun-1-/3», Term.list, rt, rP (n + 2),
          rs (n + 1) (by omega), rr (n + 2) (by omega), boolAtom, Lynx.Term.isMember]
      · rw [sr, denB_up ob gmono gB gob tB hr, Bool.or_eq_true, or_comm]
        refine or_congr Iff.rfl ⟨fun h => ?_, fun ⟨v₁, y', v₂, e, l₁, h'⟩ => ?_⟩
        · obtain ⟨w₁, w₂, rfl, l₁⟩ := split_at (restLong w h)
          refine ⟨w₁, y, w₂, rfl, l₁, (line w₁ y w₂ l₁).mpr ⟨⟨hy, h⟩, fun ⟨p, mp, hp⟩ => ?_⟩⟩
          obtain ⟨f, nb, e, hf, -⟩ := hp
          exact out p mp f nb e hf
        · subst e
          exact ((line v₁ y' v₂ l₁).mp h').1.2

/-- `tuple_delete_static/2` removes the element at an index from every tuple of a tuple field with long tuples, in the
top union level, once the levels cover the lines of the field. -/
theorem delete_staticLU {Y : List (Term × Term)} {b : Term}
    (hb : mapLookup Y (.atom "tuple") = some b) (wb : Bdd (TLit B) b) (i : Nat)
    (long : ∀ v, denTF B den b v = Bool.true → i < List.length v)
    (hM : ∀ lines, (∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_with_negations/1» (D m) b =
      .ok (Term.list lines)) → fcost lines ≤ M ∧ dsum lines ≤ U) :
    ∃ r, (∀ n, K + 1 ≤ n → Elixir.Module.Types.Descr.«tuple_delete_static/2» (D (n + 3)) (.map Y) (.integer i) =
        .ok (.map [(.atom "tuple", r)])) ∧ TField (G U) r ∧
      ∀ w, denTF (G U) den' r w = Bool.true ↔
        ∃ v₁ y v₂, w = v₁ ++ v₂ ∧ List.length v₁ = i ∧ denTF B den b (v₁ ++ y :: v₂) = Bool.true := by
  obtain ⟨lines, rl, tl', sl⟩ := dnf_negU (den := den) ob.opsU ob.dopsU ob.msemZ rfl wb
  obtain ⟨cM, cU⟩ := hM lines rl
  have inB' : ∀ v, denTF B den b v = Bool.true ↔ ∃ L ∈ lines, InLine den L v := fun v => by
    rw [denTF_bdd wb]; exact sl v
  obtain ⟨r, ⟨tr, sr⟩, run⟩ := foldl_rel_atBU (K := K + 4) "Elixir.Module.Types.Descr" "-tuple_delete_static/2-fun-1-"
    #[.integer i] (fun pre a => TField (G (dsum pre)) a ∧
      ∀ w, denTF (G U) den' a w = Bool.true ↔ ∃ L ∈ pre, Proj den L i w) lines
    (fun pre L a ⟨rst, ex⟩ ⟨ta, sa⟩ => by
      have mL : L ∈ lines := by rw [← ex]; simp
      have hc : dsum pre + dcost L ≤ U := by
        have := congrArg dsum ex
        rw [dsum_append, dsum_cons] at this
        omega
      have hLM : lineCost L ≤ M := Nat.le_trans (le_sum_nat _ _ (List.mem_map.mpr ⟨L, mL, rfl⟩)) cM
      obtain ⟨hL, v, hv⟩ := tl' L mL
      obtain ⟨c, rc, tc, sc⟩ := delete_stepLU ob tz mono inB ops emp resp gmono gB gob gfu tB i hL
        ⟨v, hv, long v ((inB' v).mpr ⟨L, mL, hv⟩)⟩ hLM hc ta
      refine ⟨c, ⟨by rw [dsum_append, dsum_single]; exact tc, fun w => ?_⟩, ?_⟩
      · rw [sc, sa]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro (⟨L', mL', h⟩ | h)
          · exact ⟨L', Or.inl mL', h⟩
          · exact ⟨L, Or.inr rfl, h⟩
        · rintro ⟨L', mL' | rfl, h⟩
          · exact Or.inl ⟨L', mL', h⟩
          · exact Or.inr h
      · intro m hm
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
        rw [Erlang.program.«Elixir.Module.Types.Descr:-tuple_delete_static/2-fun-1-/2».pure]
        exact rc k (by omega))
    (.atom "bdd_bot") ⟨Or.inr Bdd.bot, fun w => by simp [denTF_bot]⟩
  refine ⟨r, fun n hn => ?_, tfield_up (fun h => lvl_le gmono cU h) tr, fun w => ?_⟩
  · unfold Elixir.Module.Types.Descr.«tuple_delete_static/2»
    simp [getMapKeys_single, hb, rl (n + 3) (by omega), run (n + 3) (by omega)]
  · rw [sr]
    constructor
    · rintro ⟨L, mL, v₁, y, v₂, e, l₁, h⟩
      exact ⟨v₁, y, v₂, e, l₁, (inB' _).mpr ⟨L, mL, h⟩⟩
    · rintro ⟨v₁, y, v₂, e, l₁, h⟩
      obtain ⟨L, mL, hL⟩ := (inB' _).mp h
      exact ⟨L, mL, v₁, y, v₂, e, l₁, hL⟩

end
end


/-! `tuple_delete_at/2` on the static types of a group, with one result at every call depth from a bound on. -/

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [])
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  {U Kg : Nat} {G : Nat → Term → Prop} (gmono : ∀ {j a}, G j a → G (j + 1) a) (gTy : ∀ {a}, Ty a → G 0 a)
  (gob : ∀ j, j ≤ U → OptBase (G j) GW (TDen Nd (G U)) Kg)
  (gfu : ∀ j, j < U → FuseAt (G j) (G (j + 1)) GW (TDen Nd (G U)) Kg)
  (tG : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd (G U) x w)
include pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG

/-- `tuple_delete_at/2` on a static map type of a group gives the same result at every call depth from a bound on,
the map of a tuple field of the top union level when the type holds only tuples, all long enough. -/
theorem g_deleteU {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) (i : Nat)
    (hM : ∀ b, mapLookup X (.atom "tuple") = some b → Bdd (TLit (TDA Nd L N n)) b → ∀ lines,
      (∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kg + 2 ≤ m →
        Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_with_negations/1» (D m) b = .ok (Term.list lines)) →
      fcost lines ≤ M ∧ dsum lines ≤ U) :
    ∃ res, (∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kg + 5 ≤ m →
        Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map X) (.integer i) = .ok res) ∧
      (TOnlyG Nd L N (n + 1) X → ¬ShortG Nd L N (n + 1) X i → ∃ r, res = .map [(.atom "tuple", r)] ∧
        TField (G U) r) := by
  have pk := pl.pk
  have sX : DescrT Nd L N n X := tda_succ_fields pk.gc.shape hX
  obtain ⟨ob, tz, ops', emp, resp⟩ := fetch_base pl sp sp' up tr mapC mono inF sub ops lift
  have inB : ∀ {a}, TDA Nd L N n a → F 0 a := fun h => inF (tda_mono (Nat.le_succ n) h)
  have key : ∀ b, mapLookup X (.atom "tuple") = some b →
      Elixir.Module.Types.Descr.«descr_key?/2» (.map X) (.atom "tuple") = .ok (.atom "true") := fun b hb => by
    simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Term.true]
  cases hb : mapLookup X (.atom "tuple") with
  | none =>
    refine ⟨.atom "badtuple", fun m hm => ?_, fun ok => absurd ok fun ⟨_, u, hu⟩ => gden_tup_none pl hb u hu⟩
    rw [Elixir.Module.Types.Descr.«tuple_delete_at/2».eq_def]
    simp [Lynx.Except.andAlso, Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2», Int.isGE_compare,
      Erlang.maps.«take/2», sD, Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key,
      hb, Elixir.Module.Types.Descr.«tuple_of_size_at_least_static?/2», Erlang.erlang.«/=/2», getMapKeys_single]
  | some b =>
    have fb : TField (TDA Nd L N n) b := fieldC_tuple (sX.fields "tuple" b hb)
    have tt : ∀ u, GDen Nd L N (n + 1) (.map X) (gwTup u) ↔ denTF (TDA Nd L N n) (TDen Nd Ty) b u = Bool.true :=
      fun u => by rw [gden_tup pk hb fb u, denTF_congrE (fun e he w => lift_down pl lift he w)]
    -- The checks before the deletion, at a call depth.
    have pre : ∀ k, K₀ + K₀ + 3 + Kp + Kl + K + Kg + 2 ≤ k → ∃ c sz : Bool,
        Elixir.Module.Types.Descr.«non_empty_tuple_only?/1» (D (k + 3)) (.map X) = .ok (boolAtom c) ∧
        (c = Bool.true ↔ TOnlyG Nd L N (n + 1) X) ∧
        Elixir.Module.Types.Descr.«tuple_of_size_at_least_static?/2» (D (k + 3)) (.map [(.atom "tuple", b)])
          (.integer ((i : Int) + 1)) = .ok (boolAtom sz) ∧
        (sz = Bool.true ↔ ∀ v, denTF (TDA Nd L N n) (TDen Nd Ty) b v = Bool.true → i + 1 ≤ List.length v) := by
      intro k hk
      obtain ⟨c, rc, sc⟩ := g_only_run pl hX hb (m := k + 3) (by omega)
      obtain ⟨sz, rs, ss⟩ := size_at_leastO ob tz (m := k + 3) (by omega) fb (i + 1) (by omega)
      exact ⟨c, sz, rc, sc, by simpa using rs, ss⟩
    by_cases ok : TOnlyG Nd L N (n + 1) X
    · by_cases short : ShortG Nd L N (n + 1) X i
      · refine ⟨.atom "badindex", fun m hm => ?_, fun _ ns => absurd short ns⟩
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
        obtain ⟨c, sz, rc, sc, rs', ss⟩ := pre k (by omega)
        have c_true : c = Bool.true := sc.mpr ok
        subst c_true
        have sz_false : sz = Bool.false := by
          cases sz
          · rfl
          · obtain ⟨u, hu, len⟩ := short
            have := ss.mp rfl u ((tt u).mp hu); omega
        subst sz_false
        rw [Elixir.Module.Types.Descr.«tuple_delete_at/2».eq_def]
        simp [Lynx.Except.andAlso, Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2», Int.isGE_compare,
          Erlang.maps.«take/2», sD, key b hb, rc, size_map _ hb, rs', boolAtom, Erlang.erlang.«/=/2»]
      · have long : ∀ u, denTF (TDA Nd L N n) (TDen Nd Ty) b u = Bool.true → i < List.length u := fun u hu =>
          Classical.byContradiction fun h => short ⟨u, (tt u).mpr hu, by omega⟩
        have wb : Bdd (TLit (TDA Nd L N n)) b := by
          rcases fb with ⟨k', rfl⟩ | wb
          · have := long [] (denTF_top _ _); simp at this
          · exact wb
        obtain ⟨r, rr, tr', -⟩ := delete_staticLU (K := K₀ + K₀ + 3 + Kp + Kl + K + Kg) (U := U) (M := M)
          (den' := TDen Nd (G U)) (ob.mono (by omega)) (tz.mono (by omega)) mono inB
          (fun j hj => ⟨fun ha hb => (let ⟨c, hc, run, sem⟩ := (ops' j hj).opt_unionU ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩),
            fun ha hb => (let ⟨c, hc, run, sem⟩ := (ops' j hj).opt_interU ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩), fun ha hb => (let ⟨c, hc, run, sem⟩ := (ops' j hj).opt_diffU ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩)⟩)
          (fun ha => let ⟨e, re, se⟩ := emp ha; ⟨e, fun m hm => re m (by omega), se⟩) resp gmono
          (fun h => gTy (sub (inB h))) (fun j hj => (gob j hj).mono (by omega))
          (fun j hj => (gfu j hj).restrict id (by omega)) (fun e he w => tG (sub (inB he)) w)
          hb wb i long (fun lines r => hM b hb wb lines fun m hm => r m (by omega))
        refine ⟨_, fun m hm => ?_, fun _ _ => ⟨r, rfl, tr'⟩⟩
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
        obtain ⟨c, sz, rc, sc, rs', ss⟩ := pre k (by omega)
        have c_true : c = Bool.true := sc.mpr ok
        subst c_true
        have sz_true : sz = Bool.true := ss.mpr fun u hu => long u hu
        subst sz_true
        rw [Elixir.Module.Types.Descr.«tuple_delete_at/2».eq_def]
        simp [Lynx.Except.andAlso, Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2», Int.isGE_compare,
          Erlang.maps.«take/2», sD, key b hb, rc, size_map _ hb, rs', boolAtom, Erlang.erlang.«/=/2», rr k (by omega)]
    · refine ⟨.atom "badtuple", fun m hm => ?_, fun o => absurd o ok⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      obtain ⟨c, sz, rc, sc, rs', -⟩ := pre k (by omega)
      have c_false : c = Bool.false := by
        cases c
        · rfl
        · exact absurd (sc.mp rfl) ok
      subst c_false
      rw [Elixir.Module.Types.Descr.«tuple_delete_at/2».eq_def]
      cases sz <;>
      simp [Lynx.Except.andAlso, Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2», Int.isGE_compare,
        Erlang.maps.«take/2», sD, key b hb, rc, size_map _ hb, rs', boolAtom, Erlang.erlang.«/=/2»]

end

/-! Inserting into maps of a tuple field only, with one result at every call depth from a bound on. -/

section
variable {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

/-- `tuple_insert_at_checked/3` on a map of a non-empty tuple field only, of tuples long enough, inserts into its
tuples, the same at every call depth from `K + 4` on. -/
theorem insert_singleU (ob : OptBase E V den K) (tz : TupEx E V den (K + 1)) {r : Term} (fr : TField E r)
    (ne : ∃ w, denTF E den r w = Bool.true) {x : Term} (hx : E x) (i : Nat)
    (long : ∀ w, denTF E den r w = Bool.true → i ≤ List.length w) :
    ∃ r', (∀ m, K + 4 ≤ m → Elixir.Module.Types.Descr.«tuple_insert_at_checked/3» (D m) (.map [(.atom "tuple", r)])
        (.integer i) x = .ok (.map [(.atom "tuple", r')])) ∧ TField E r' ∧
      ∀ w, denTF E den r' w = Bool.true ↔ Ins (fun u => denTF E den r u = Bool.true) i (den x) w := by
  have hb : mapLookup [(.atom "tuple", r)] (.atom "tuple") = some r := by simp [mapLookup]
  obtain ⟨res, rres⟩ := insert_static_okU (den := den) ob hb fr hx i
  obtain ⟨r', rfl, tr', sr'⟩ := insert_static (den := den) ob (n := K) (Nat.le_refl _) hb fr hx i (rres K (Nat.le_refl _))
  rw [mapPut_tuple_single] at rres
  refine ⟨r', fun m hm => ?_, tr', sr'⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  obtain ⟨e, rc, se⟩ := only_single tz fr (m := k + 3) (by omega)
  have e_false : e = Bool.false := by
    cases e
    · rfl
    · obtain ⟨w, hw⟩ := ne
      rw [se.mp rfl w] at hw; cases hw
  subst e_false
  have key : Elixir.Module.Types.Descr.«descr_key?/2» (.map [(.atom "tuple", r)]) (.atom "tuple") =
      .ok (.atom "true") := by
    simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Term.true]
  have size : Lynx.Except.orElse (Erlang.erlang.«==/2» (.integer i) (.integer 0))
      (Elixir.Module.Types.Descr.«tuple_of_size_at_least_static?/2» (D (k + 3)) (.map [(.atom "tuple", r)])
        (.integer i)) = .ok (boolAtom Bool.true) := by
    by_cases z : i = 0
    · subst z; simp [Lynx.Except.orElse, Erlang.erlang.«==/2», boolAtom]
    · obtain ⟨sz, rs, ss⟩ := size_at_leastO ob tz (m := k + 3) (by omega) fr i (by omega)
      have sz_true : sz = Bool.true := ss.mpr long
      subst sz_true
      have eq0 : Erlang.erlang.«==/2» (.integer (i : Int)) (.integer 0) = .ok (.atom "false") := by
        simp [Erlang.erlang.«==/2»]; omega
      rw [eq0]
      simpa [Lynx.Except.orElse] using rs
  have sD : mapLookup [(.atom "tuple", r)] (.atom "dynamic") = none := by simp [mapLookup]
  unfold Elixir.Module.Types.Descr.«tuple_insert_at_checked/3»
  simp only [Erlang.maps.«take/2», sD, Lynx.Except.ok_bind]
  simp only [key, rc, size]
  simp [boolAtom, Lynx.Except.andAlso, Erlang.erlang.«/=/2», pure, Except.pure, rres k (by omega)]

end


/-! `tuple_replace_at/3` on the static types of a group, with one result at every call depth from a bound on. -/

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [])
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  {U Kg Kz : Nat} {G : Nat → Term → Prop} {Tz : Term → Prop} (gmono : ∀ {j a}, G j a → G (j + 1) a)
  (gTy : ∀ {a}, Ty a → G 0 a)
  (gob : ∀ j, j ≤ U → OptBase (G j) GW (TDen Nd (G U)) Kg)
  (gfu : ∀ j, j < U → FuseAt (G j) (G (j + 1)) GW (TDen Nd (G U)) Kg)
  (tG : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd (G U) x w)
  (spZ : SPkg Fn Nd Tz nodeExp Kz) (zU : ∀ {x}, G U x → Tz x) (mapZ : ∀ {x}, MapC Fn (G U) x → Tz x)
  (trZ : ∀ {x}, G U x → ∀ w, TDen Nd (G U) x w ↔ TDen Nd Tz x w)
include pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG spZ zU mapZ trZ

/-- `tuple_replace_at/3` on a static map type of a group gives the same result at every call depth from a bound on. -/
theorem g_replaceU {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) (i : Nat) {x : Term} (hx : TDA Nd L N n x)
    (sx : x = .atom "term" ∨ ∃ Z, x = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (hM : ∀ b, mapLookup X (.atom "tuple") = some b → Bdd (TLit (TDA Nd L N n)) b → ∀ lines,
      (∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kg + 2 ≤ m →
        Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_with_negations/1» (D m) b = .ok (Term.list lines)) →
      fcost lines ≤ M ∧ dsum lines ≤ U) :
    ∃ res, ∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kg + Kz + 5 ≤ m →
      Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) (.map X) (.integer i) x = .ok res := by
  obtain ⟨dres, rd, cls⟩ := g_deleteU pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG hX sD i hM
  by_cases h : TOnlyG Nd L N (n + 1) X ∧ ¬ShortG Nd L N (n + 1) X i
  · obtain ⟨onlyX, short⟩ := h
    obtain ⟨r, rfl, -⟩ := cls onlyX short
    -- The semantics of the deletion, at one call depth.
    obtain ⟨res, run, ⟨rfl, -⟩ | ⟨rfl, -, -⟩ | ⟨-, -, r₀, rfl, tr', sr⟩⟩ :=
      g_delete pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG hX sD i hM
        (m := K₀ + K₀ + 3 + Kp + Kl + K + Kg + 5) (Nat.le_refl _)
    · rw [rd _ (Nat.le_refl _)] at run; cases run
    · rw [rd _ (Nat.le_refl _)] at run; cases run
    have e := Except.ok.inj ((rd _ (Nat.le_refl _)).symm.trans run)
    simp only [Term.map.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at e
    subst e
    have long : ∀ u, GDen Nd L N (n + 1) (.map X) (gwTup u) → i < u.length := fun u hu =>
      Classical.byContradiction fun h' => short ⟨u, hu, by omega⟩
    obtain ⟨u₀, hu₀⟩ := onlyX.2
    have ne : ∃ w, denTF (G U) (TDen Nd (G U)) r w = Bool.true :=
      ⟨u₀.take i ++ u₀.drop (i + 1), (sr _).mpr ⟨u₀.take i, u₀[i]'(long u₀ hu₀), u₀.drop (i + 1), rfl,
        by simp; have := long u₀ hu₀; omega, by simpa using hu₀⟩⟩
    have obU : OptBase (G U) GW (TDen Nd (G U)) (Kg + Kz) := (gob U (Nat.le_refl _)).mono (by omega)
    have tzU : TupEx (G U) GW (TDen Nd (G U)) (Kg + Kz + 1) :=
      TupEx.mono (tupEx_up spZ mapZ zU trZ (E := G U) id) (by omega)
    obtain ⟨gx, -⟩ := g_top_down pl sp mono inF sub lift gmono gTy tG hx
    obtain ⟨r', rI, -, -⟩ := insert_singleU obU tzU tr' ne gx i (fun w hw => by
      obtain ⟨v₁, y, v₂, rfl, l₁, -⟩ := (sr w).mp hw
      simp; omega)
    refine ⟨.map [(.atom "tuple", r')], fun m hm => ?_⟩
    simp [Elixir.Module.Types.Descr.«tuple_replace_at/3», Lynx.Except.andAlso, Erlang.erlang.«is_integer/1»,
      Erlang.erlang.«>=/2», Int.isGE_compare, rd m (by omega), Lynx.Except.orElse, Erlang.erlang.«is_map/1»,
      insert_at_static _ _ _ sx, rI m (by omega)]
  · refine ⟨dres, fun m hm => ?_⟩
    obtain ⟨res, run, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨onlyX, short, -⟩⟩ :=
      g_delete pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG hX sD i hM (m := m) (by omega)
    · rw [rd m (by omega)] at run; cases run
      simp [Elixir.Module.Types.Descr.«tuple_replace_at/3», Lynx.Except.andAlso, Erlang.erlang.«is_integer/1»,
        Erlang.erlang.«>=/2», Int.isGE_compare, rd m (by omega), Lynx.Except.orElse, Erlang.erlang.«is_map/1»,
        Erlang.erlang.«==/2», pure, Except.pure]
    · rw [rd m (by omega)] at run; cases run
      simp [Elixir.Module.Types.Descr.«tuple_replace_at/3», Lynx.Except.andAlso, Erlang.erlang.«is_integer/1»,
        Erlang.erlang.«>=/2», Int.isGE_compare, rd m (by omega), Lynx.Except.orElse, Erlang.erlang.«is_map/1»,
        Erlang.erlang.«==/2», pure, Except.pure]
    · exact absurd ⟨onlyX, short⟩ h

end

end Elixir.STTDescrProofsTest.Nest
