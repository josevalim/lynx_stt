module

public import Erlang.program
public import RecGroupMapPut
public import RecGroupDeleteU

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The put chain of `RecGroupMapPut` with results fixed at every call depth from a bound on: the optimized operations
are uniform in the call depth, so the split of the lines at the key, their union over the levels and the stored key give
one result for all depths. A second deep invariant can then cover the result of a put (laws fetching from it or putting
into it again). -/

section
variable {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

theorem field_union_valOU (ob : OptBase E V den K) {f g : Term} (hf : FieldValue E f)
    (hg : FieldValue E g) : ∃ h, FieldValue E h ∧
      (∀ m, K ≤ m → Elixir.Module.Types.Descr.«field_union/2» (D m) f g = .ok h) ∧
      ∀ o, FieldSem den h o ↔ FieldSem den f o ∨ FieldSem den g o := by
  obtain ⟨t₁, o₁, rfl, h₁⟩ := hf
  obtain ⟨t₂, o₂, rfl, h₂⟩ := hg
  obtain ⟨c, hc, run, sem⟩ := ob.union h₁ h₂
  refine ⟨.tuple #[c, boolAtom (o₁ || o₂)], ⟨c, _, rfl, hc⟩, fun m hm => ?_, fun o => ?_⟩
  · simp only [Elixir.Module.Types.Descr.«field_union/2», run m hm]
    cases o₁ <;> cases o₂ <;> simp [boolAtom, Lynx.Except.orElse]
  · rw [fieldSem_mk, fieldSem_mk, fieldSem_mk]
    cases o with
    | none => cases o₁ <;> cases o₂ <;> simp
    | some x =>
      simp only [reduceCtorEq, false_and, Option.some.injEq, exists_eq_left', false_or, sem x]

theorem field_inter_valOU (ob : OptBase E V den K) {f g : Term} (hf : FieldValue E f)
    (hg : FieldValue E g) : ∃ h, FieldValue E h ∧
      (∀ m, K ≤ m → Elixir.Module.Types.Descr.«field_intersection/2» (D m) f g = .ok h) ∧
      ∀ o, FieldSem den h o ↔ FieldSem den f o ∧ FieldSem den g o := by
  obtain ⟨t₁, o₁, rfl, h₁⟩ := hf
  obtain ⟨t₂, o₂, rfl, h₂⟩ := hg
  obtain ⟨c, hc, run, sem⟩ := ob.inter h₁ h₂
  refine ⟨.tuple #[c, boolAtom (o₁ && o₂)], ⟨c, _, rfl, hc⟩, fun m hm => ?_, fun o => ?_⟩
  · simp only [Elixir.Module.Types.Descr.«field_intersection/2», run m hm]
    cases o₁ <;> cases o₂ <;> simp [boolAtom, Lynx.Except.andAlso]
  · rw [fieldSem_mk, fieldSem_mk, fieldSem_mk]
    cases o with
    | none => cases o₁ <;> cases o₂ <;> simp
    | some x => simp [sem x]

theorem field_diff_valOU (ob : OptBase E V den K) {f g : Term} (hf : FieldValue E f)
    (hg : FieldValue E g) : ∃ h, FieldValue E h ∧
      (∀ m, K ≤ m → Elixir.Module.Types.Descr.«field_difference/2» (D m) f g = .ok h) ∧
      ∀ o, FieldSem den h o ↔ FieldSem den f o ∧ ¬FieldSem den g o := by
  obtain ⟨t₁, o₁, rfl, h₁⟩ := hf
  obtain ⟨t₂, o₂, rfl, h₂⟩ := hg
  obtain ⟨c, hc, run, sem⟩ := ob.diff h₁ h₂
  refine ⟨.tuple #[c, boolAtom (o₁ && !o₂)], ⟨c, _, rfl, hc⟩, fun m hm => ?_, fun o => ?_⟩
  · simp only [Elixir.Module.Types.Descr.«field_difference/2», run m hm]
    cases o₁ <;> cases o₂ <;> simp [boolAtom, Lynx.Except.andAlso, Erlang.erlang.«not/1»]
  · rw [fieldSem_mk, fieldSem_mk, fieldSem_mk]
    cases o with
    | none => cases o₁ <;> cases o₂ <;> simp
    | some x => simp [sem x]

theorem field_empty_valOU (ob : OptBase E V den K) {f : Term} (hf : FieldValue E f) :
    ∃ b : Bool, (∀ m, K ≤ m → Elixir.Module.Types.Descr.«field_empty?/1» (D m) f = .ok (boolAtom b)) ∧
      (b = Bool.true ↔ ∀ o, ¬FieldSem den f o) := by
  obtain ⟨t, o, rfl, ht⟩ := hf
  exact field_empty1_valU ob ht o

/-- `prepend_tuple_pair_unless_empty_diff/4` keeps the pair of the difference, unless it is empty. -/
theorem mprepend_pairOU (ob : OptBase E V den K) {f nv b : Term} (hf : FieldValue E f) (hnv : FieldValue E nv)
    (hb : MField E b) (nb : ∃ w, denMF E den b w = Bool.true) :
    ∃ new, (∀ m, K ≤ m → ∀ A, Elixir.Module.Types.Descr.«prepend_map_pair_unless_empty_diff/4» (D m) f nv b
        (Term.list A) = .ok (Term.list (new ++ A))) ∧ MQOk E den new ∧ (∀ ok, OField ok b → KeepsQ ok new) ∧
      FilledQ den new ∧ new.length ≤ 1 ∧
      ∀ y w, MInPairs E den new y w ↔ (FieldSem den f y ∧ ¬FieldSem den nv y) ∧ denMF E den b w = Bool.true := by
  obtain ⟨d, hd, rd, sd⟩ := field_diff_valOU (den := den) ob hf hnv
  obtain ⟨e, re, se⟩ := field_empty_valOU (den := den) ob hd
  cases e
  · refine ⟨[.tuple #[d, b]], fun m hm A => ?_, ?_, fun ok ob p mp => ?_, fun p mp => ?_, by simp, fun y w => ?_⟩
    · simp [Elixir.Module.Types.Descr.«prepend_map_pair_unless_empty_diff/4»,
        rd m hm, re m hm, Lynx.Term.isMember, Term.list]
    · intro p mp; simp at mp; subst mp; exact ⟨d, b, rfl, hd, hb, nb⟩
    · simp at mp; subst mp; exact ⟨d, b, rfl, ob⟩
    · simp at mp; subst mp
      refine ⟨d, b, rfl, Classical.byContradiction fun none => ?_⟩
      have := se.mpr fun o h => none ⟨o, h⟩
      cases this
    · simp [MInPairs, mpairIn_iff, sd]
  · refine ⟨[], fun m hm A => ?_, by simp [MQOk], fun _ _ => by simp [KeepsQ], by simp [FilledQ], by simp,
      fun y w => ?_⟩
    · simp [Elixir.Module.Types.Descr.«prepend_map_pair_unless_empty_diff/4»,
        rd m hm, re m hm, Lynx.Term.isMember]
    · simp only [MInPairs, List.not_mem_nil, false_and, exists_false, false_iff, not_and]
      intro h₁ _
      exact se.mp rfl y ((sd y).mpr h₁)

/-- One step of `map_remove_negative/3`: a pair minus a negated pair, as pairs of non-empty map types. -/
theorem mproject_stepOU (ob : OptBase E V den K) (mz : MapEx E V den (K + 4)) {nv nb x : Term}
    (hnv : FieldValue E nv) (hnb : MField E nb) (hx : MQOk E den [x]) :
    ∃ new, (∀ m, K + 4 ≤ m → ∀ A, Elixir.Module.Types.Descr.«-map_remove_negative/3-fun-0-/4» (D m) nb nv x
        (Term.list A) = .ok (Term.list (new ++ A))) ∧ MQOk E den new ∧
      (∀ ok, OField ok nb → KeepsQ ok [x] → KeepsQ ok new) ∧
      (FilledQ den [x] → FilledQ den new) ∧ new.length ≤ 2 ∧
      ∀ y w, MInPairs E den new y w ↔ MPairIn E den x y w ∧ ¬(FieldSem den nv y ∧ denMF E den nb w = Bool.true) := by
  obtain ⟨f, b, rfl, hf, hb, nbw⟩ := hx _ List.mem_cons_self
  have kx : ∀ ok, KeepsQ ok [.tuple #[f, b]] → OField ok b := fun ok k => by
    obtain ⟨f', b', e, ob⟩ := k _ List.mem_cons_self
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
    obtain ⟨-, rfl⟩ := e
    exact ob
  obtain ⟨ib, rib, tib, sib, -⟩ := map_inter_lh (den := den) hb hnb
  obtain ⟨eib, reib, seib⟩ := mz tib
  obtain ⟨i_f, hif, rif, sif⟩ := field_inter_valOU (den := den) ob hf hnv
  obtain ⟨e1, re1, se1⟩ := field_empty_valOU (den := den) ob hif
  obtain ⟨db, rdb, tdb, sdb, -⟩ := map_diff_lh hb hnb
  obtain ⟨e2, re2, se2⟩ := mz tdb
  obtain ⟨pnew, rp, qp, kp, fp, lp, sp⟩ := mprepend_pairOU ob hf hnv hb nbw
  have keepSem : ∀ y w, MInPairs E den [.tuple #[f, b]] y w ↔ MPairIn E den (.tuple #[f, b]) y w := fun y w => by
    simp [MInPairs]
  by_cases keep : (∃ k r, nb = .tuple #[k, .atom "closed", r]) ∧ eib = Bool.true
  · obtain ⟨⟨k, r, rfl⟩, rfl⟩ := keep
    refine ⟨[.tuple #[f, b]], fun m hm A => ?_, hx, fun _ _ k => k, id, by simp, fun y w => ?_⟩
    · rw [Elixir.Module.Types.Descr.«-map_remove_negative/3-fun-0-/4».eq_def]
      simp [rib, reib m hm, Lynx.Term.isMember, Term.list]
    · rw [keepSem, mpairIn_iff]
      refine ⟨fun h => ⟨h, fun ⟨_, h'⟩ => ?_⟩, fun h => h.1⟩
      have := seib.mp rfl w
      rw [sib, h.2, h'] at this
      cases this
  cases e1
  · cases e2
    · refine ⟨pnew ++ [.tuple #[i_f, db]], fun m hm A => ?_, ?_, fun ok onb k p mp => ?_, fun _ p mp => ?_,
        by simp; omega, fun y w => ?_⟩
      · rw [Elixir.Module.Types.Descr.«-map_remove_negative/3-fun-0-/4».eq_def]
        have rp' := rp m (by omega) (.tuple #[i_f, db] :: A)
        simp only [Term.list] at rp'
        by_cases hc : ∃ k r, nb = .tuple #[k, .atom "closed", r]
        · obtain ⟨k, r, rfl⟩ := hc
          have : eib = Bool.false := by
            cases eib
            · rfl
            · exact absurd ⟨⟨k, r, rfl⟩, rfl⟩ keep
          subst this
          simp [rib, reib m hm, Lynx.Term.isMember, rif m (by omega), re1 m (by omega), rdb,
            re2 m hm, rp']
        · simp only
          split
          · exact absurd ⟨_, _, rfl⟩ hc
          · simp [Lynx.Term.isMember, rif m (by omega), re1 m (by omega), rdb, re2 m hm, rp']
      · intro p mp
        rcases List.mem_append.mp mp with mp | mp
        · exact qp p mp
        · simp at mp; subst mp
          refine ⟨i_f, db, rfl, hif, tdb, ?_⟩
          exact Classical.byContradiction fun none => by
            have := se2.mpr fun v => by
              cases h : denMF E den db v
              · rfl
              · exact absurd ⟨v, h⟩ none
            cases this
      · rcases List.mem_append.mp mp with mp | mp
        · exact kp ok (kx ok k) p mp
        · simp at mp; subst mp; exact ⟨i_f, db, rfl, map_diff_keeps hb hnb rdb (kx ok k) onb⟩
      · rcases List.mem_append.mp mp with mp | mp
        · exact fp p mp
        · simp at mp; subst mp
          refine ⟨i_f, db, rfl, Classical.byContradiction fun none => ?_⟩
          have := se1.mpr fun o h => none ⟨o, h⟩
          cases this
      · simp only [MInPairs, List.mem_append, List.mem_singleton] at sp ⊢
        rw [mpairIn_iff]
        constructor
        · rintro ⟨p, mp | rfl, hp⟩
          · obtain ⟨⟨h₁, h₂⟩, h₃⟩ := (sp y w).mp ⟨p, mp, hp⟩
            exact ⟨⟨h₁, h₃⟩, fun h => h₂ h.1⟩
          · rw [mpairIn_iff, sif, sdb] at hp
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
            refine ⟨⟨hp.1.1, hp.2.1⟩, fun h => ?_⟩
            rw [h.2] at hp; cases hp.2.2
        · rintro ⟨⟨h₁, h₂⟩, h₃⟩
          by_cases hn : FieldSem den nv y
          · refine ⟨_, Or.inr rfl, ?_⟩
            rw [mpairIn_iff, sif, sdb, h₂]
            cases h : denMF E den nb w
            · exact ⟨⟨h₁, hn⟩, rfl⟩
            · exact absurd ⟨hn, h⟩ h₃
          · obtain ⟨p, mp, hp⟩ := (sp y w).mpr ⟨⟨h₁, hn⟩, h₂⟩
            exact ⟨p, Or.inl mp, hp⟩
    · refine ⟨pnew, fun m hm A => ?_, qp, fun ok _ k => kp ok (kx ok k), fun _ => fp, by omega, fun y w => ?_⟩
      · rw [Elixir.Module.Types.Descr.«-map_remove_negative/3-fun-0-/4».eq_def]
        by_cases hc : ∃ k r, nb = .tuple #[k, .atom "closed", r]
        · obtain ⟨k, r, rfl⟩ := hc
          have : eib = Bool.false := by
            cases eib
            · rfl
            · exact absurd ⟨⟨k, r, rfl⟩, rfl⟩ keep
          subst this
          simp [rib, reib m hm, Lynx.Term.isMember, rif m (by omega), re1 m (by omega), rdb, re2 m hm,
            rp m (by omega) A]
        · simp only
          split
          · exact absurd ⟨_, _, rfl⟩ hc
          · simp [Lynx.Term.isMember, rif m (by omega), re1 m (by omega), rdb, re2 m hm, rp m (by omega) A]
      · rw [sp, mpairIn_iff]
        have cover : ∀ w, denMF E den b w = Bool.true → denMF E den nb w = Bool.true := fun w h => by
          have := se2.mp rfl w
          rw [sdb, h] at this
          simpa using this
        constructor
        · rintro ⟨⟨h₁, h₂⟩, h₃⟩; exact ⟨⟨h₁, h₃⟩, fun h => h₂ h.1⟩
        · rintro ⟨⟨h₁, h₂⟩, h₃⟩; exact ⟨⟨h₁, fun hn => h₃ ⟨hn, cover w h₂⟩⟩, h₂⟩
  · refine ⟨[.tuple #[f, b]], fun m hm A => ?_, hx, fun _ _ k => k, id, by simp, fun y w => ?_⟩
    · rw [Elixir.Module.Types.Descr.«-map_remove_negative/3-fun-0-/4».eq_def]
      by_cases hc : ∃ k r, nb = .tuple #[k, .atom "closed", r]
      · obtain ⟨k, r, rfl⟩ := hc
        have : eib = Bool.false := by
          cases eib
          · rfl
          · exact absurd ⟨⟨k, r, rfl⟩, rfl⟩ keep
        subst this
        simp [rib, reib m hm, Lynx.Term.isMember, rif m (by omega), re1 m (by omega), Term.list]
      · simp only
        split
        · exact absurd ⟨_, _, rfl⟩ hc
        · simp [Lynx.Term.isMember, rif m (by omega), re1 m (by omega), Term.list]
    · rw [keepSem, mpairIn_iff]
      refine ⟨fun h => ⟨h, fun h' => (se1.mp rfl) y ((sif y).mpr ⟨h.1, h'.1⟩)⟩, fun h => h.1⟩

/-- `map_remove_negative/3` splits a pair minus negated pairs into pairs of non-empty map types, the same at every call
depth. -/
theorem mproject_pairsOU (ob : OptBase E V den K) (mz : MapEx E V den (K + 4)) (P : List Term)
    (hP : ∀ p ∈ P, MPairOk E p) {value rest : Term} (hv : FieldValue E value) (hr : MField E rest)
    (nr : ∃ w, denMF E den rest w = Bool.true) :
    ∃ Q, (∀ m, K + 6 ≤ m → Elixir.Module.Types.Descr.«map_remove_negative/3» (D m) (Term.list P) value rest =
        .ok (Term.list Q)) ∧ MQOk E den Q ∧ (∀ ok, OField ok rest → KeepsQ ok P → KeepsQ ok Q) ∧
      ((∃ o, FieldSem den value o) → FilledQ den Q) ∧ Q.length ≤ 2 ^ P.length ∧
      ∀ y w, MInPairs E den Q y w ↔ FieldSem den value y ∧ denMF E den rest w = Bool.true ∧
        ∀ p ∈ P, ¬MPairIn E den p y w := by
  obtain ⟨r, ⟨Q, rfl, qQ, kQ, fQ, lQ, sQ⟩, run⟩ := foldl_rel_atBU (K := K + 6) "Elixir.Module.Types.Descr"
    "-map_remove_negative/3-fun-1-" #[]
    (fun pre a => ∃ Q, a = Term.list Q ∧ MQOk E den Q ∧ (∀ ok, OField ok rest → KeepsQ ok pre → KeepsQ ok Q) ∧
      ((∃ o, FieldSem den value o) → FilledQ den Q) ∧ Q.length ≤ 2 ^ pre.length ∧
      ∀ y w, MInPairs E den Q y w ↔
        FieldSem den value y ∧ denMF E den rest w = Bool.true ∧ ∀ p ∈ pre, ¬MPairIn E den p y w) P
    (fun pre x a ⟨rest', ex⟩ ⟨Q, ea, qQ, kQ, fQ, lQ, sQ⟩ => by
      subst ea
      have mx : x ∈ P := by rw [← ex]; simp
      obtain ⟨nv, nb, rfl, hnv, hnb⟩ := hP x mx
      have each : ∀ p ∈ Q, ∃ new, (∀ m, K + 4 ≤ m → ∀ A, Elixir.Module.Types.Descr.«-map_remove_negative/3-fun-0-/4»
          (D m) nb nv p (Term.list A) = .ok (Term.list (new ++ A))) ∧ MQOk E den new ∧
          (∀ ok, OField ok nb → KeepsQ ok [p] → KeepsQ ok new) ∧ (FilledQ den [p] → FilledQ den new) ∧
          new.length ≤ 2 ∧ ∀ y w, MInPairs E den new y w ↔
            MPairIn E den p y w ∧ ¬(FieldSem den nv y ∧ denMF E den nb w = Bool.true) :=
        fun p mp => mproject_stepOU ob mz hnv hnb fun p' mp' => by
          rw [List.mem_singleton] at mp'; rw [mp']; exact qQ p mp
      classical
      let h : Term → List Term := fun p => if hp : p ∈ Q then Classical.choose (each p hp) else []
      have hh : ∀ p ∈ Q, (∀ m, K + 4 ≤ m → ∀ A, Elixir.Module.Types.Descr.«-map_remove_negative/3-fun-0-/4» (D m)
          nb nv p (Term.list A) = .ok (Term.list (h p ++ A))) ∧ MQOk E den (h p) ∧
          (∀ ok, OField ok nb → KeepsQ ok [p] → KeepsQ ok (h p)) ∧ (FilledQ den [p] → FilledQ den (h p)) ∧
          (h p).length ≤ 2 ∧ ∀ y w, MInPairs E den (h p) y w ↔
            MPairIn E den p y w ∧ ¬(FieldSem den nv y ∧ denMF E den nb w = Bool.true) := by
        intro p mp
        simp only [h, dite_eq_left mp]
        exact Classical.choose_spec (each p mp)
      refine ⟨Term.list (Q.reverse.flatMap h), ⟨Q.reverse.flatMap h, rfl, fun p mp => ?_,
        fun ok orest kpre p mp => ?_, fun nv p mp => ?_, ?_, fun y w => ?_⟩, fun m hm => ?_⟩
      · simp only [List.mem_flatMap, List.mem_reverse] at mp
        obtain ⟨q, mq, mp⟩ := mp
        exact (hh q mq).2.1 p mp
      · simp only [List.mem_flatMap, List.mem_reverse] at mp
        obtain ⟨q, mq, mp⟩ := mp
        have kq := kQ ok orest (fun p' mp' => kpre p' (List.mem_append_left _ mp'))
        obtain ⟨f', b', ex, onb⟩ := kpre _ (List.mem_append_right _ List.mem_cons_self)
        simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at ex
        obtain ⟨rfl, rfl⟩ := ex
        exact (hh q mq).2.2.1 ok onb (fun p' mp' => by rw [List.mem_singleton] at mp'; rw [mp']; exact kq q mq) p mp
      · simp only [List.mem_flatMap, List.mem_reverse] at mp
        obtain ⟨q, mq, mp⟩ := mp
        exact (hh q mq).2.2.2.1 (fun p' mp' => by rw [List.mem_singleton] at mp'; rw [mp']; exact fQ nv q mq) p mp
      · have := flatMap_len_le (Q.reverse) h 2 fun q mq => (hh q (List.mem_reverse.mp mq)).2.2.2.2.1
        simp only [List.length_reverse] at this
        simp only [List.length_append, List.length_singleton, Nat.pow_succ]
        omega
      · simp only [MInPairs, List.mem_flatMap, List.mem_reverse, List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨p, ⟨q, mq, mp⟩, hp⟩
          obtain ⟨hq, hn'⟩ := ((hh q mq).2.2.2.2.2 y w).mp ⟨p, mp, hp⟩
          obtain ⟨h₁, h₂, h₃⟩ := (sQ y w).mp ⟨q, mq, hq⟩
          refine ⟨h₁, h₂, fun p' mp' hp' => ?_⟩
          rcases mp' with mp' | rfl
          · exact h₃ p' mp' hp'
          · exact hn' (mpairIn_iff.mp hp')
        · rintro ⟨h₁, h₂, h₃⟩
          obtain ⟨q, mq, hq⟩ := (sQ y w).mpr ⟨h₁, h₂, fun p' mp' => h₃ p' (Or.inl mp')⟩
          obtain ⟨p, mp, hp⟩ := ((hh q mq).2.2.2.2.2 y w).mpr ⟨hq, fun h => h₃ _ (Or.inr rfl) (mpairIn_iff.mpr h)⟩
          exact ⟨p, ⟨q, mq, mp⟩, hp⟩
      · obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
        have inner := foldl_lists_at (m := n + 1) "Elixir.Module.Types.Descr" "-map_remove_negative/3-fun-0-"
          #[nb, nv] h Q (fun p mp A => by
            rw [Erlang.program.«Elixir.Module.Types.Descr:-map_remove_negative/3-fun-0-/2».pure]
            exact (hh p mp).1 n (by omega) A) []
        rw [Erlang.program.«Elixir.Module.Types.Descr:-map_remove_negative/3-fun-1-/2».pure]
        simpa [Elixir.Module.Types.Descr.«-map_remove_negative/3-fun-1-/2»] using inner)
    (Term.list [.tuple #[value, rest]]) ⟨[.tuple #[value, rest]], rfl, fun p mp => by
      simp at mp; subst mp; exact ⟨value, rest, rfl, hv, hr, nr⟩,
      fun ok orest _ p mp => by simp at mp; subst mp; exact ⟨value, rest, rfl, orest⟩,
      fun nv p mp => by simp at mp; subst mp; exact ⟨value, rest, rfl, nv⟩, by simp,
      fun y w => by simp [MInPairs, mpairIn_iff]⟩
  exact ⟨Q, fun m hm => by simp [Elixir.Module.Types.Descr.«map_remove_negative/3», run m hm], qQ, kQ, fQ, lQ, sQ⟩

/-- `map_pair_projection_keeps_full_snd?/2` checks for a value at the key outside every negated pair, the same at every
call depth. -/
theorem mkeeps_sndOU (ob : OptBase E V den K) (P : List Term) (hP : ∀ p ∈ P, MPairOk E p)
    {field : Term} (hf : FieldValue E field) : ∃ s : Bool,
      (∀ m, K + 5 ≤ m → Elixir.Module.Types.Descr.«map_pair_projection_keeps_full_snd?/2» (D m) (Term.list P) field =
        .ok (boolAtom s)) ∧
      (s = Bool.true ↔ ∃ o, FieldSem den field o ∧ ∀ p ∈ P, ∀ f nb, p = .tuple #[f, nb] → ¬FieldSem den f o) := by
  obtain ⟨s, hs, run⟩ := bool_unif (K := K + 5) (P := ∃ o, FieldSem den field o ∧
      ∀ p ∈ P, ∀ f nb, p = .tuple #[f, nb] → ¬FieldSem den f o)
    (f := fun m => Elixir.Module.Types.Descr.«map_pair_projection_keeps_full_snd?/2» (D m) (Term.list P) field)
    (fun m hm => by
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      exact mkeeps_sndO (den := den) ob (m := n) (by omega) P hP hf)
  exact ⟨s, run, hs⟩

/-- One step of `map_dnf_pop_key/2`, the same at every call depth: the map types of the maps of a non-empty line
without a key, as maps whose key may hold anything, at most as many as the levels the line climbs. -/
theorem mline_popOU (ob : OptBase E V den K) (mz : MapEx E V den (K + 4)) (a : String)
    {L : Term} (hL : MLine E L) (ne : ∃ w, InMLine den L w) :
    ∃ Bs : List Term, (∀ m, K + 7 ≤ m →
        (D m).pure (.function false "Elixir.Module.Types.Descr" "-map_dnf_pop_key/2-fun-1-" 1 #[.atom a])
        #[L] = .ok (Term.list Bs)) ∧ (∀ b ∈ Bs, MField E b ∧ OField (LitA E a) b) ∧ Bs.length ≤ lineCost L ∧
      ∀ w, (∃ b ∈ Bs, denMF E den b (eraseK a w) = Bool.true) ↔ ∃ o, InMLine den L (setK a o w) := by
  obtain ⟨tag, l, negs, rfl, g, sl, lits⟩ := hL
  obtain ⟨w₀, hw₀⟩ := ne
  obtain ⟨hm₀, -⟩ := inMLine_iff.mp hw₀
  obtain ⟨k, run, ⟨f, b, ef', hf, hb⟩, rest, -⟩ := pop_pairO (den := den) ob g sl a
  simp only [Term.tuple.injEq] at ef'
  obtain ⟨rfl, rfl, -⟩ := ef'
  have split₀ := (msem_atO ob g l a w₀).mp hm₀
  have orest := oField_litA hb (a := a) (by simp [lookup_eraseKey])
  have key : ∀ w o, MSem den tag l (setK a o w) ↔
      FieldSem den (fieldAt tag l a) o ∧ denMF E den (.tuple #[.integer k, tag, fieldsTerm (eraseKey a l)]) (eraseK a w) =
        Bool.true := by
    intro w o
    rw [msem_atO ob g l a, rest, eraseK_setK]
    simp [setK]
  have cost : lineCost (.tuple #[tag, fieldsTerm l, Term.list negs]) = negs.length + 2 ^ negs.length + 1 :=
    lineCost_eq _ _ _
  have pureE : ∀ m, (D (m + 1)).pure (.function false "Elixir.Module.Types.Descr" "-map_dnf_pop_key/2-fun-1-" 1
      #[.atom a]) #[.tuple #[tag, fieldsTerm l, Term.list negs]] =
      Elixir.Module.Types.Descr.«-map_dnf_pop_key/2-fun-1-/2» (D m) (.atom a) (.tuple #[tag, fieldsTerm l, Term.list negs]) :=
    fun m => by rw [Erlang.program.«Elixir.Module.Types.Descr:-map_dnf_pop_key/2-fun-1-/1».pure]
  by_cases nn : negs = []
  · subst nn
    refine ⟨[.tuple #[.integer k, tag, fieldsTerm (eraseKey a l)]], fun m hm => ?_, by simpa using ⟨hb, orest⟩,
      by rw [cost]; simp, fun w => ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      rw [pureE]
      simp [Elixir.Module.Types.Descr.«-map_dnf_pop_key/2-fun-1-/2», run, Term.list]
    · constructor
      · rintro ⟨b', mb, hb'⟩
        rw [List.mem_singleton] at mb; subst mb
        exact ⟨w₀ (.atom a), inMLine_iff.mpr ⟨(key w _).mpr ⟨split₀.1, hb'⟩, by simp⟩⟩
      · rintro ⟨o, ho⟩
        exact ⟨_, List.mem_singleton_self _, ((key w o).mp (inMLine_iff.mp ho).1).2⟩
  obtain ⟨N₀, negs₀, rfl⟩ : ∃ N₀ negs₀, negs = N₀ :: negs₀ := by
    cases negs with
    | nil => exact absurd rfl nn
    | cons x xs => exact ⟨x, xs, rfl⟩
  obtain ⟨r, rr, ⟨rfl, N, mN, hN⟩ | ⟨P, rfl, hP, lP, sP⟩⟩ := msplit_negsO (den := den) ob a (N₀ :: negs₀) lits []
  all_goals have rr' := rr; simp only [Term.list] at rr'
  · refine ⟨[], fun m hm => ?_, by simp, by simp, fun w => ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      rw [pureE]
      simp [Elixir.Module.Types.Descr.«-map_dnf_pop_key/2-fun-1-/2», run,
        Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr', Term.list]
    · simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_exists]
      intro o hw
      exact (inMLine_iff.mp hw).2 N mN (hN _)
  simp only [List.append_nil] at rr
  have restNe : ∃ w, denMF E den (.tuple #[.integer k, tag, fieldsTerm (eraseKey a l)]) w = Bool.true :=
    ⟨_, (rest _).mpr split₀.2⟩
  have hP' : ∀ p ∈ P, MPairOk E p := fun p mp => (hP p mp).1
  have kP : KeepsQ (LitA E a) P := fun p mp => by
    obtain ⟨⟨f, b, e, -, fb⟩, f', k', ntag, nl, e', -, -, na, -⟩ := hP p mp
    subst e'
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨_, _, rfl, oField_litA fb na⟩
  have line : ∀ w o, InMLine den (.tuple #[tag, fieldsTerm l, Term.list (N₀ :: negs₀)]) (setK a o w) ↔
      FieldSem den (fieldAt tag l a) o ∧
        denMF E den (.tuple #[.integer k, tag, fieldsTerm (eraseKey a l)]) (eraseK a w) = Bool.true ∧
        ∀ p ∈ P, ¬MPairIn E den p o (eraseK a w) := by
    intro w o
    rw [inMLine_iff, key, and_assoc]
    refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h p mp hp => ?_, fun h N mN hN' => ?_⟩)
    · obtain ⟨N, mN, hN'⟩ := (sP (setK a o w)).mpr ⟨p, mp, by simpa [setK, eraseK_setK] using hp⟩
      exact h N mN hN'
    · obtain ⟨p, mp, hp⟩ := (sP (setK a o w)).mp ⟨N, mN, hN'⟩
      exact h p mp (by simpa [setK, eraseK_setK] using hp)
  obtain ⟨s, rs, ss⟩ := mkeeps_sndOU (den := den) ob P hP' hf
  cases s
  · obtain ⟨Q, rQ, qQ, kQ, fQ, lQ, sQ⟩ := mproject_pairsOU ob mz P hP' hf hb restNe
    have fQ := fQ ⟨_, split₀.1⟩
    refine ⟨Q.map pairSnd, fun m hm => ?_, fun b' mb => ?_, ?_, fun w => ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      rw [pureE]
      have rm := map_list (Dispatcher.ofTable Erlang.program.fun_table n) "Elixir.Module.Types.Descr"
        "-map_dnf_pop_key/2-fun-0-" #[] pairSnd Q fun q mq => by
          obtain ⟨f', b', rfl, -⟩ := qQ q mq
          obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
          rw [Erlang.program.«Elixir.Module.Types.Descr:-map_dnf_pop_key/2-fun-0-/1».pure]
          simp [Elixir.Module.Types.Descr.«-map_dnf_pop_key/2-fun-0-/1», Erlang.erlang.«element/2», pairSnd]
      have rs := rs n (by omega)
      have rQ := rQ n (by omega)
      cases P with
      | nil => simp [Elixir.Module.Types.Descr.«-map_dnf_pop_key/2-fun-1-/2», run,
          Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr', rs, rQ, rm, Lynx.Term.isMember, boolAtom,
          Term.list]
      | cons p P => simp [Elixir.Module.Types.Descr.«-map_dnf_pop_key/2-fun-1-/2», run,
          Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr', rs, rQ, rm, Lynx.Term.isMember, boolAtom,
          Term.list]
    · obtain ⟨q, mq, rfl⟩ := List.mem_map.mp mb
      obtain ⟨f', b'', rfl, -, fb, -⟩ := qQ q mq
      obtain ⟨f₂, b₂, e, ob'⟩ := kQ (LitA E a) orest kP _ mq
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at e
      obtain ⟨-, rfl⟩ := e
      exact ⟨fb, ob'⟩
    · rw [cost, List.length_map, ← lP]; omega
    · constructor
      · rintro ⟨b', mb, hb'⟩
        obtain ⟨q, mq, rfl⟩ := List.mem_map.mp mb
        obtain ⟨f', b'', rfl, o, ho⟩ := fQ q mq
        obtain ⟨hy, hr, hout⟩ := (sQ o (eraseK a w)).mp ⟨_, mq, mpairIn_iff.mpr ⟨ho, hb'⟩⟩
        exact ⟨o, (line w o).mpr ⟨hy, hr, hout⟩⟩
      · rintro ⟨o, ho⟩
        obtain ⟨q, mq, hq⟩ := (sQ o (eraseK a w)).mpr ((line w o).mp ho)
        obtain ⟨f', b'', rfl, -, hb'⟩ := hq
        exact ⟨b'', List.mem_map.mpr ⟨_, mq, rfl⟩, hb'⟩
  · obtain ⟨o₀, ho₀, out₀⟩ := ss.mp rfl
    refine ⟨[.tuple #[.integer k, tag, fieldsTerm (eraseKey a l)]], fun m hm => ?_, by simpa using ⟨hb, orest⟩,
      by rw [cost]; simp, fun w => ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      rw [pureE]
      have rs := rs n (by omega)
      cases P with
      | nil => simp [Elixir.Module.Types.Descr.«-map_dnf_pop_key/2-fun-1-/2», run,
          Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr', rs, Lynx.Term.isMember, boolAtom, Term.list]
      | cons p P => simp [Elixir.Module.Types.Descr.«-map_dnf_pop_key/2-fun-1-/2», run,
          Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr', rs, Lynx.Term.isMember, boolAtom, Term.list]
    · constructor
      · rintro ⟨b', mb, hb'⟩
        rw [List.mem_singleton] at mb; subst mb
        refine ⟨o₀, (line w o₀).mpr ⟨ho₀, hb', fun p mp hp => ?_⟩⟩
        obtain ⟨f', nb, e, hf', -⟩ := hp
        exact out₀ p mp f' nb e hf'
      · rintro ⟨o, ho⟩
        exact ⟨_, List.mem_singleton_self _, ((line w o).mp ho).2.1⟩

end

/-! `map_union_all/1` over leveled classes, uniform in the call depth. -/

section
variable {Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K S)
include obT mono sub ops

theorem munion_pairLU {ok : Term → Prop} (mok : MergeOk Ty ok) {j : Nat} (hj : j < M)
    {x y : Term} (fx : MField (F j) x) (fy : MField (F j) y) (ox : OField ok x) (oy : OField ok y) :
    ∃ r, (∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«opt_map_union/3» (D m) x y (.map []) = .ok r) ∧
      MField (F (j + 1)) r ∧ OField ok r ∧ ∀ w, denMF Ty den r w = (denMF Ty den x w || denMF Ty den y w) := by
  have oeT : OptSeen (OptUAt (F j) (F j) Ty V den K) [] "map_union" (MLit (F j)) (MLit (F j)) :=
    fun _ _ S' _ _ _ => ⟨fun ha hb => let ⟨c, hc, run, sem⟩ := (ops S' j hj).opt_unionU ha hb; ⟨c, sub hc, run, sem⟩⟩
  have oeF : OptSeen (OptUAt (F j) (F j) (F (j + 1)) V den K) [] "map_union" (MLit (F j)) (MLit (F j)) :=
    fun _ _ S' _ _ _ => ops S' j hj
  obtain ⟨r, run, -, keep, sem⟩ := opt_map_union_semU obT sub fx fy [] oeT
  obtain ⟨r', run', fr'⟩ := opt_map_union_semC obT mono sub (m := K + 2) (Nat.le_refl _) fx fy [] oeF
  rw [run (K + 2) (Nat.le_refl _)] at run'
  cases run'
  exact ⟨r, run, fr', keep ok mok ox oy, sem⟩

theorem munion_listLU {ok : Term → Prop} (mok : MergeOk Ty ok) {j : Nat} (hj : j < M) :
    ∀ Bs : List Term, (∀ b ∈ Bs, MField (F j) b ∧ OField ok b) →
      ∃ Cs : List Term, (∀ m, K + 2 ≤ m →
        Elixir.Module.Types.Descr.«map_union_pairs/1» (D m) (Term.list Bs) = .ok (Term.list Cs)) ∧
        Cs.length ≤ Bs.length ∧ (2 ≤ Bs.length → Cs.length < Bs.length) ∧
        (∀ c ∈ Cs, MField (F (j + 1)) c ∧ OField ok c) ∧
        ∀ w : MW V, (∃ c ∈ Cs, denMF Ty den c w = Bool.true) ↔ ∃ b ∈ Bs, denMF Ty den b w = Bool.true
  | [] , _ => ⟨[], fun m _ => by simp [Elixir.Module.Types.Descr.«map_union_pairs/1», Term.list], by simp, by simp,
      by simp, fun w => by simp⟩
  | [b], hb => ⟨[b], fun m _ => by simp [Elixir.Module.Types.Descr.«map_union_pairs/1», Term.list], by simp, by simp,
      fun c mc => by
        rw [List.mem_singleton] at mc; subst mc
        exact ⟨mfield_lvl mono (Nat.le_succ j) (hb c (by simp)).1, (hb c (by simp)).2⟩,
      fun w => Iff.rfl⟩
  | b₁ :: b₂ :: Bs, hB => by
    obtain ⟨f₁, o₁⟩ := hB b₁ (by simp)
    obtain ⟨f₂, o₂⟩ := hB b₂ (by simp)
    obtain ⟨c, rc, fc, kc, sc⟩ := munion_pairLU obT mono sub ops mok hj f₁ f₂ o₁ o₂
    obtain ⟨Cs, rCs, len, -, hCs, sCs⟩ := munion_listLU mok hj Bs fun b mb => hB b (by simp [mb])
    refine ⟨c :: Cs, fun m hm => ?_, by simp; omega, fun _ => by simp; omega, fun c' mc => ?_, fun w => ?_⟩
    · rw [Elixir.Module.Types.Descr.«map_union_pairs/1».eq_def]
      simp [Term.list, rc m hm, rCs m hm]
    · rcases List.mem_cons.mp mc with rfl | mc
      · exact ⟨fc, kc⟩
      · exact hCs c' mc
    · simp only [List.mem_cons, exists_eq_or_imp] at sCs ⊢
      rw [sc, Bool.or_eq_true, sCs]
      exact or_assoc

theorem munion_allLU {ok : Term → Prop} (mok : MergeOk Ty ok) :
    ∀ (n j : Nat) (Bs : List Term), Bs.length ≤ n → j + n ≤ M → (∀ b ∈ Bs, MField (F j) b ∧ OField ok b) →
      ∃ r, (∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«map_union_all/1» (D m) (Term.list Bs) = .ok r) ∧
        MField (F (j + n)) r ∧ OField ok r ∧
        ∀ w : MW V, denMF Ty den r w = Bool.true ↔ ∃ b ∈ Bs, denMF Ty den b w = Bool.true
  | n, j, [], _, _, _ => ⟨.atom "bdd_bot", fun m _ => by rw [Elixir.Module.Types.Descr.«map_union_all/1».eq_def]; rfl,
      Or.inr Bdd.bot, Or.inr Bdd.bot, fun w => by simp [denMF_bot]⟩
  | n, j, [b], _, _, hb => by
    obtain ⟨fb, ob⟩ := hb b (by simp)
    exact ⟨b, fun m _ => by rw [Elixir.Module.Types.Descr.«map_union_all/1».eq_def]; rfl,
      mfield_lvl mono (Nat.le_add_right j n) fb, ob, fun w => by simp⟩
  | n + 1, j, b₁ :: b₂ :: Bs, len, hj, hB => by
    obtain ⟨Cs, rCs, -, shorter, hCs, sCs⟩ := munion_listLU obT mono sub ops mok (j := j) (by omega)
      (b₁ :: b₂ :: Bs) hB
    have := shorter (by simp)
    obtain ⟨r, rr, fr, kr, sr⟩ := munion_allLU mok n (j + 1) Cs (by simp at len this; omega) (by omega) hCs
    refine ⟨r, fun m hm => ?_, by rw [show j + (n + 1) = j + 1 + n by omega]; exact fr, kr,
      fun w => (sr w).trans (sCs w)⟩
    have rCs := rCs m hm
    rw [Elixir.Module.Types.Descr.«map_union_all/1».eq_def]
    simp only [Term.list] at rCs ⊢
    simp [rCs, rr m hm]
  | 0, _, _ :: _ :: _, len, _, _ => by simp at len

end

/-- `map_union_all/1` of at most one map field is that field, or the empty BDD, at every call depth. -/
theorem munion_le1U {E : Term → Prop} {V : Type} {den : Term → V → Prop} : ∀ (Bs : List Term), Bs.length ≤ 1 →
    (∀ b ∈ Bs, MField E b) →
    ∃ r, (∀ m, Elixir.Module.Types.Descr.«map_union_all/1» (D m) (Term.list Bs) = .ok r) ∧ MField E r ∧
      ∀ w : MW V, denMF E den r w = Bool.true ↔ ∃ b ∈ Bs, denMF E den b w = Bool.true
  | [], _, _ => ⟨.atom "bdd_bot", fun m => by rw [Elixir.Module.Types.Descr.«map_union_all/1».eq_def]; rfl,
      Or.inr Bdd.bot, fun w => by simp [denMF_bot]⟩
  | [b], _, hb => ⟨b, fun m => by rw [Elixir.Module.Types.Descr.«map_union_all/1».eq_def]; rfl, hb b (by simp),
      fun w => by simp⟩
  | _ :: _ :: _, h, _ => by simp at h

/-! The put chain, uniform in the call depth. -/

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4)) (obT : OptBase Ty V den K)
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a) (subB : ∀ {a}, B a → Ty a)
  (sub : ∀ {i a}, F i a → Ty a) (ops : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K S)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
include ob mz obT mono inB subB sub ops cv

theorem mdnf_popLU (a : String) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : fcost lines ≤ M) :
    ∃ r, (∀ m, K + 7 ≤ m → Elixir.Module.Types.Descr.«map_dnf_pop_key/2» (D m) (Term.list lines) (.atom a) = .ok r) ∧
      MField (F (fcost lines)) r ∧ OField (LitA Ty a) r ∧
      ∀ w, denMF Ty den r (eraseK a w) = Bool.true ↔ ∃ L ∈ lines, ∃ o, InMLine den L (setK a o w) := by
  classical
  have each : ∀ L ∈ lines, ∃ Bs : List Term, (∀ m, K + 7 ≤ m →
      (D m).pure (.function false "Elixir.Module.Types.Descr" "-map_dnf_pop_key/2-fun-1-" 1 #[.atom a]) #[L] =
        .ok (Term.list Bs)) ∧ (∀ b ∈ Bs, MField B b ∧ OField (LitA B a) b) ∧ Bs.length ≤ lineCost L ∧
      ∀ w, (∃ b ∈ Bs, denMF B den b (eraseK a w) = Bool.true) ↔ ∃ o, InMLine den L (setK a o w) :=
    fun L mL => mline_popOU ob mz a (hl L mL).1 (hl L mL).2
  let h : Term → List Term := fun L => if hL : L ∈ lines then Classical.choose (each L hL) else []
  have hh : ∀ L ∈ lines, (∀ m, K + 7 ≤ m →
      (D m).pure (.function false "Elixir.Module.Types.Descr" "-map_dnf_pop_key/2-fun-1-" 1 #[.atom a]) #[L] =
        .ok (Term.list (h L))) ∧ (∀ b ∈ h L, MField B b ∧ OField (LitA B a) b) ∧ (h L).length ≤ lineCost L ∧
      ∀ w, (∃ b ∈ h L, denMF B den b (eraseK a w) = Bool.true) ↔ ∃ o, InMLine den L (setK a o w) := fun L mL => by
    simp only [h, dite_eq_left mL]
    exact Classical.choose_spec (each L mL)
  have len := flatMap_cost h lines fun L mL => (hh L mL).2.2.1
  obtain ⟨r, rr, fr, kr, sr⟩ := munion_allLU obT mono sub ops (mergeOk_litA a) (fcost lines) 0
    (lines.flatMap h) len (by omega) fun b mb => by
      obtain ⟨L, mL, mb⟩ := List.mem_flatMap.mp mb
      obtain ⟨fb, ob'⟩ := (hh L mL).2.1 b mb
      exact ⟨OField.mono (ok := MLit B) (fun _ h => MLit.mono (E := B) (E' := F 0) (fun _ h => inB h) h) fb,
        OField.mono (ok := LitA B a) (fun _ h => ⟨MLit.mono (E := B) (E' := Ty) (fun _ h => subB h) h.1, h.2⟩) ob'⟩
  refine ⟨r, fun m hm => ?_, by simpa using fr, kr, fun w => ?_⟩
  · have fm := flatmap_lists (m := m) "Elixir.Module.Types.Descr" "-map_dnf_pop_key/2-fun-1-" #[.atom a] h lines
      fun L mL => (hh L mL).1 m hm
    simp [Elixir.Module.Types.Descr.«map_dnf_pop_key/2», fm, rr m (by omega)]
  · rw [sr]
    constructor
    · rintro ⟨b, mb, hb⟩
      obtain ⟨L, mL, mb⟩ := List.mem_flatMap.mp mb
      rw [← cv ((hh L mL).2.1 b mb).1] at hb
      exact ⟨L, mL, ((hh L mL).2.2.2 w).mp ⟨b, mb, hb⟩⟩
    · rintro ⟨L, mL, hL⟩
      obtain ⟨b, mb, hb⟩ := ((hh L mL).2.2.2 w).mpr hL
      rw [cv ((hh L mL).2.1 b mb).1] at hb
      exact ⟨b, List.mem_flatMap.mpr ⟨L, mL, mb⟩, hb⟩

theorem put_linesLU (a : String) {v ov : Term} {P : MW V → Prop}
    (lp : LeafPut Ty den a v ov P) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w)
    (hc : fcost lines ≤ M) :
    ∃ bdds : List Term, (∀ m, K + 7 ≤ m →
        Elixir.Module.Types.Descr.«map_update_named_key/5» (D m) (Term.list lines) (.atom a)
          (.tuple #[.tuple #[.atom "constant", .tuple #[v, ov]], .atom "force"]) (.atom "true")
          (.atom "false") = .ok (.tuple #[Term.list bdds, .atom "nil"])) ∧ bdds.length ≤ 1 ∧
      (∀ b ∈ bdds, MField Ty b) ∧
      ∀ w, (∃ b ∈ bdds, denMF Ty den b w = Bool.true) ↔
        P w ∧ ∃ L ∈ lines, ∃ o, InMLine den L (setK a o w) := by
  obtain ⟨r, rr, -, kr, sr⟩ := mdnf_popLU ob mz obT mono inB subB sub ops cv a lines hl hc
  rcases kr with ⟨k, rfl⟩ | wr
  · obtain ⟨lit', run, ml', il', sem⟩ := lp.top k
    refine ⟨[lit'], fun m hm => ?_, by simp, fun b mb => by
      rw [List.mem_singleton] at mb; subst mb; obtain ⟨k', x, y, rfl⟩ := il'; exact Or.inr (Bdd.leaf_iff.mpr ml'),
      fun w => ?_⟩
    · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», rr m hm, Elixir.Module.Types.Descr.«map_put_key_bdd/5»,
        run, Lynx.Term.isMember, Term.list, boolAtom]
    · obtain ⟨k', x, y, rfl⟩ := il'
      have top := (sr w).mp (by simp [denMF_top])
      simp only [List.mem_singleton, exists_eq_left]
      rw [denMF_bdd (Bdd.leaf_iff.mpr ml'), eval_leaf, sem, bp_true]
      exact ⟨fun h => ⟨h, top⟩, fun h => h.1⟩
  obtain ⟨r', run, wr', sem⟩ := put_bdd a lp _ r wr (fun _ h => h) Bool.false
  have wr₀ : Bdd (MLit Ty) r := wr.mono fun _ h => h.1
  by_cases bot : r = .atom "bdd_bot"
  · subst bot
    refine ⟨[], fun m hm => ?_, by simp, by simp, fun w => ?_⟩
    · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», rr m hm, Lynx.Term.isMember, Term.list, boolAtom]
    · simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and]
      intro _ h
      have := (sr w).mpr h
      simp [denMF_bot] at this
  refine ⟨[r'], fun m hm => ?_, by simp, fun b mb => by rw [List.mem_singleton] at mb; subst mb; exact Or.inr wr',
    fun w => ?_⟩
  · have run' : Elixir.Module.Types.Descr.«map_put_key_bdd/5» r (.atom a) v ov (.atom "false") = .ok r' := run
    rcases wr₀.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h, lit, c, u, d, rfl⟩
    · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», rr m hm, run', Lynx.Term.isMember, Term.list, boolAtom]
    · exact absurd rfl bot
    all_goals
      simp [Elixir.Module.Types.Descr.«map_update_named_key/5», rr m hm, run', Lynx.Term.isMember, Term.list, boolAtom]
  · simp only [List.mem_singleton, exists_eq_left]
    rw [denMF_bdd wr', ← sr, denMF_bdd wr₀]
    by_cases hp : P w
    · rw [(sem w).1 hp]; simp [hp]
    · rw [(sem w).2 rfl hp]; simp [hp]

theorem put_static_dnfLU (a : String) {v ov : Term} {P : MW V → Prop}
    (lp : LeafPut Ty den a v ov P) (bdd : Term) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : fcost lines ≤ M) :
    ∃ Y, (∀ m, K + 8 ≤ m → Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D m) bdd (Term.list lines)
        (.tuple #[Term.list [.atom a], .nil, .atom "nil", .nil, .nil])
        (.tuple #[.tuple #[.atom "constant", .tuple #[v, ov]], .atom "force"]) (.atom "false") (.atom "true") =
        .ok (.tuple #[.map [], Y, .nil, .atom "true"])) ∧ PutMaps Ty den a P lines Y := by
  obtain ⟨bdds, rb, lb, fb, sb⟩ := put_linesLU ob mz obT mono inB subB sub ops cv a lp lines hl hc
  obtain ⟨r, rr, fr, sr⟩ := munion_le1U (den := den) bdds lb fb
  have sem : ∀ w, denMF Ty den r w = Bool.true ↔ P w ∧ ∃ L ∈ lines, ∃ o, InMLine den L (setK a o w) :=
    fun w => (sr w).trans (sb w)
  obtain ⟨Y, hY, pY⟩ : ∃ Y, (r = .atom "bdd_bot" ∧ Y = .map [] ∨ r ≠ .atom "bdd_bot" ∧ Y = .map [(.atom "map", r)]) ∧
      PutMaps Ty den a P lines Y := by
    by_cases bot : r = .atom "bdd_bot"
    · subst bot
      exact ⟨.map [], Or.inl ⟨rfl, rfl⟩, .atom "bdd_bot", fr, Or.inr ⟨rfl, fun w => denMF_bot w⟩, sem⟩
    · exact ⟨.map [(.atom "map", r)], Or.inr ⟨bot, rfl⟩, r, fr, Or.inl rfl, sem⟩
  refine ⟨Y, fun m hm => ?_, pY⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 4 := ⟨m - 4, by omega⟩
  have rb := rb (n + 3) (by omega)
  have nk₁ : Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 4)) (.tuple #[.map [], .nil, .nil, .atom "false"])
      (Term.list lines) (.cons (.atom a) .nil) (.tuple #[.tuple #[.atom "constant", .tuple #[v, ov]], .atom "force"])
      (.atom "true") (.atom "true") (.atom "false") (.atom "true") =
      .ok (.tuple #[.map [], Term.list bdds, .nil, .atom "true"]) := by
    have rb' := rb
    simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
      Erlang.erlang.«not/1», Erlang.lists.«foldl/3», Erlang.lists.«foldl_1/3», Erlang.erlang.«is_function/2»,
      Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_keys/8-fun-0-/2».pure,
      Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9», rb']
    rw [show (Term.nil) = Term.list [] from rfl, append_list]
    simp
  have nk₂ : ∀ acc, Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 4)) acc (Term.list lines) .nil
      (.tuple #[.tuple #[.atom "constant", .tuple #[v, ov]], .atom "force"])
      (.atom "false") (.atom "true") (.atom "false") (.atom "true") = .ok acc := fun acc => by
    simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
      Erlang.erlang.«not/1», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2»]
  unfold Elixir.Module.Types.Descr.«map_update_static_dnf/6»
  simp [Elixir.Module.Types.Descr.«map_keys_from_negated_set/2», Erlang.erlang.«==/2», Erlang.erlang.«/=/2»,
    Lynx.Term.isMember, Erlang.erlang.«--/2», Erlang.erlang.«++/2», Erlang.erlang.«not/1», Term.list, Term.properList?, nk₁,
    nk₂]
  rcases hY with ⟨rfl, rfl⟩ | ⟨bot, rfl⟩
  · simp [rr]
  · simp only [rr, Lynx.Except.ok_bind]

end

/-! The lines of map BDDs, the same at every call depth. -/

section
variable {E : Term → Prop} {K : Nat} {V : Type} {den : Term → V → Prop} {Safe : List (Term × Term) → Prop}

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

/-- `map_line_intersection/3` of a positive line and a literal, the same at every call depth from `K + 2`. -/
theorem inter_valU (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSound E K V den Safe)
    {S : List (Term × Term)} (hS : Safe S) {pos lit : Term} (hp : MapPosV E pos) (hl : MapLitV E lit) :
    ((∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«map_line_intersection/3» (D m) pos lit (.map S) =
        .ok (.atom "empty")) ∧ ∀ w, InPosM den pos w → ¬NSem den lit w) ∨
    ∃ pos', (∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«map_line_intersection/3» (D m) pos lit (.map S) =
        .ok pos') ∧ MapPosV E pos' ∧ ∀ w, InPosM den pos' w ↔ InPosM den pos w ∧ NSem den lit w := by
  obtain ⟨tag, l, rfl, gt, sl⟩ := hp
  obtain ⟨k, ntag, nl, rfl, gn, snl⟩ := hl
  rcases literal_valIU ops dops esem (fun n => K + 1 ≤ n) (fun n => n) (fun _ h => by omega) id ops.term ops.none
    (bare_ifunU (c := 0) ops esem) (bare_ifunU (c := 1) ops esem) hS gt gn sl snl with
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

/-- `map_bdd_to_dnf/5` lists the lines of a map BDD, the same at every call depth. -/
theorem dnf_mapU (ops : ElemOk E K) (dops : ElemDiff E K) (sem : ElemSem E K V den Safe)
    {S : List (Term × Term)} (hS : Safe S) {ok : Term → Prop} {r : Term} (wr : Bdd ok r)
    (okT : ∀ t, ok t → MapLitV E t) :
    ∀ (acc : List Term) (pos : Term) (negs : List Term), MapPosV E pos → (∀ t ∈ negs, MapLitV E t) →
      ∃ lines : List Term, (∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6» (D m) (.atom "map")
          (Term.list acc) pos (Term.list negs) r (.map S) = .ok (Term.list (lines ++ acc))) ∧ (∀ L ∈ lines, MLine E L) ∧
        ∀ v, (∃ L ∈ lines, InMLine den L v) ↔
          (InPosM den pos v ∧ (∀ N ∈ negs, ¬NSem den N v) ∧ eval (valM E den v) r = Bool.true) := by
  refine Bdd.induction (P := fun ok r => (∀ t, ok t → MapLitV E t) →
    ∀ (acc : List Term) (pos : Term) (negs : List Term), MapPosV E pos → (∀ t ∈ negs, MapLitV E t) →
      ∃ lines : List Term, (∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6» (D m) (.atom "map")
          (Term.list acc) pos (Term.list negs) r (.map S) = .ok (Term.list (lines ++ acc))) ∧ (∀ L ∈ lines, MLine E L) ∧
        ∀ v, (∃ L ∈ lines, InMLine den L v) ↔
          (InPosM den pos v ∧ (∀ N ∈ negs, ¬NSem den N v) ∧ eval (valM E den v) r = Bool.true))
    ?_ ?_ ?_ ?_ ok r wr okT
  · intro ok _ acc pos negs hp lits
    obtain ⟨tag, l, rfl, gt, el⟩ := hp
    refine ⟨[.tuple #[tag, fieldsTerm l, Term.list negs]], fun m _ => ?_, ?_, fun v => ?_⟩
    · rw [Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6».eq_def]; simp [Term.list]
    · intro L mL; simp at mL; subst mL; exact ⟨tag, l, negs, rfl, gt, el, lits⟩
    · simp [inMLine_iff, inPosM_iff]
  · intro ok _ acc pos negs _ _
    refine ⟨[], fun m _ => ?_, by simp, fun v => by simp⟩
    rw [Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6».eq_def]; simp
  · intro ok k x y okl okLit acc pos negs hp lits
    have hl := okLit _ okl
    rcases inter_valU ops dops sem.sound hS hp hl with ⟨empty, none⟩ | ⟨pos', run, hp', sem'⟩
    · refine ⟨[], fun m hm => ?_, by simp, fun v => ?_⟩
      · rw [Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6».eq_def]; simp [line_inter_map, empty m hm]
      · simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and, eval_leaf]
        intro hv _ e
        exact none v hv ((valM_iff ops dops sem hl).mp e)
    obtain ⟨tag, l, rfl, gt, el⟩ := hp'
    refine ⟨[.tuple #[tag, fieldsTerm l, Term.list negs]], fun m hm => ?_, ?_, fun v => ?_⟩
    · rw [Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6».eq_def]; simp [line_inter_map, run m hm, Term.list]
    · intro L mL; simp at mL; subst mL; exact ⟨tag, l, negs, rfl, gt, el, lits⟩
    · simp only [List.mem_singleton, exists_eq_left, inMLine_iff, eval_leaf, valM_iff ops dops sem hl]
      rw [← inPosM_iff, sem' v]
      exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, c, b⟩, fun ⟨a, c, b⟩ => ⟨⟨a, b⟩, c⟩⟩
  · intro ok h lit c u d leaf okl hc hu hd ic iu idd okLit acc pos negs hp lits
    have hl := okLit _ okl
    have okLit' : ∀ t, Above ok lit t → MapLitV E t := fun t ht => okLit t ht.1
    obtain ⟨Lu, ru, tu, su⟩ := iu okLit' acc pos negs hp lits
    have lits' : ∀ t ∈ lit :: negs, MapLitV E t := fun t mt => by
      rcases List.mem_cons.mp mt with rfl | mt
      · exact hl
      · exact lits t mt
    obtain ⟨Lc, runC, tc, sc⟩ : ∃ Lc,
        (((∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«map_line_intersection/3» (D m) pos lit (.map S) =
            .ok (.atom "empty")) ∧ Lc = []) ∨
          ∃ tag2 l2, ∀ m, K + 2 ≤ m → Elixir.Module.Types.Descr.«map_line_intersection/3» (D m) pos lit (.map S) =
              .ok (.tuple #[tag2, fieldsTerm l2]) ∧
            Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6» (D m) (.atom "map") (Term.list (Lu ++ acc))
              (.tuple #[tag2, fieldsTerm l2]) (Term.list negs) c (.map S) = .ok (Term.list (Lc ++ (Lu ++ acc)))) ∧
          (∀ L ∈ Lc, MLine E L) ∧
          ∀ v, (∃ L ∈ Lc, InMLine den L v) ↔
            (InPosM den pos v ∧ NSem den lit v ∧ (∀ N ∈ negs, ¬NSem den N v) ∧ eval (valM E den v) c = Bool.true) := by
      rcases inter_valU ops dops sem.sound hS hp hl with ⟨empty, none⟩ | ⟨pos2, run, hp2, sem2⟩
      · exact ⟨[], Or.inl ⟨empty, rfl⟩, by simp, fun v => by
          simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and]
          exact fun hv hlit => absurd hlit (none v hv)⟩
      obtain ⟨Lc, rc, tc, sc⟩ := ic okLit' (Lu ++ acc) pos2 negs hp2 lits
      obtain ⟨tag2, l2, rfl, -⟩ := hp2
      refine ⟨Lc, Or.inr ⟨tag2, l2, fun m hm => ⟨run m hm, rc m hm⟩⟩, tc, fun v => ?_⟩
      rw [sc v, sem2 v]
      exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩
    obtain ⟨Ld, rd, td, sd⟩ := idd okLit' (Lc ++ (Lu ++ acc)) pos (lit :: negs) hp lits'
    refine ⟨Ld ++ Lc ++ Lu, fun m hm => ?_, ?_, fun v => ?_⟩
    · have rd := rd m hm
      rw [list_cons] at rd
      rw [Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6».eq_def]
      obtain ⟨tag, l, rfl, -⟩ := hp
      rcases runC with ⟨e, rfl⟩ | ⟨tag2, l2, e⟩
      · simp only [List.nil_append] at rd
        simp [line_inter_map, ru m hm, e m hm, rd]
      · simp [line_inter_map, ru m hm, (e m hm).1, (e m hm).2, rd]
    · intro L mL
      simp only [List.mem_append] at mL
      rcases mL with (mL | mL) | mL
      · exact td L mL
      · exact tc L mL
      · exact tu L mL
    · have split : (∃ L ∈ Ld ++ Lc ++ Lu, InMLine den L v) ↔
          (∃ L ∈ Ld, InMLine den L v) ∨ (∃ L ∈ Lc, InMLine den L v) ∨ (∃ L ∈ Lu, InMLine den L v) := by
        constructor
        · rintro ⟨L, mL, hL⟩
          simp only [List.mem_append] at mL
          rcases mL with (mL | mL) | mL
          · exact Or.inl ⟨L, mL, hL⟩
          · exact Or.inr (Or.inl ⟨L, mL, hL⟩)
          · exact Or.inr (Or.inr ⟨L, mL, hL⟩)
        · rintro (⟨L, mL, hL⟩ | ⟨L, mL, hL⟩ | ⟨L, mL, hL⟩) <;> exact ⟨L, by simp [mL], hL⟩
      rw [split, sd v, sc v, su v, eval_node]
      by_cases hlit : NSem den lit v
      · have e : valM E den v lit = Bool.true := (valM_iff ops dops sem hl).mpr hlit
        simp [e, hlit]
        exact ⟨fun h => h.elim (fun ⟨a, b, c⟩ => ⟨a, b, Or.inl c⟩) (fun ⟨a, b, c⟩ => ⟨a, b, Or.inr c⟩),
          fun ⟨a, b, c⟩ => c.elim (fun c => Or.inl ⟨a, b, c⟩) (fun c => Or.inr ⟨a, b, c⟩)⟩
      · have e : valM E den v lit = Bool.false := by
          cases h' : valM E den v lit
          · rfl
          · exact absurd ((valM_iff ops dops sem hl).mp h') hlit
        simp [e, hlit]
        exact ⟨fun h => h.elim (fun ⟨a, b, c⟩ => ⟨a, b, Or.inr c⟩) (fun ⟨a, b, c⟩ => ⟨a, b, Or.inl c⟩),
          fun ⟨a, b, c⟩ => c.elim (fun c => Or.inr ⟨a, b, c⟩) (fun c => Or.inl ⟨a, b, c⟩)⟩

/-- `map_bdd_to_dnf_remove_empty/1` lists the non-empty lines of a map BDD, the same at every call depth. -/
theorem dnf_neg_mapU (ops : ElemOk E K) (dops : ElemDiff E K) (sem : ElemSemS E K V den Safe) (jops : ElemDisj E K)
    (jsem : ElemDisjSem E K V den Safe) (hS : Safe []) {r : Term} (wr : Bdd (MLit E) r) :
    ∃ lines : List Term, (∀ m, K + 4 ≤ m → Elixir.Module.Types.Descr.«map_bdd_to_dnf_remove_empty/1» (D m) r =
        .ok (Term.list lines)) ∧ (∀ L ∈ lines, MLine E L ∧ ∃ w, InMLine den L w) ∧
      ∀ w, eval (valM E den w) r = Bool.true ↔ ∃ L ∈ lines, InMLine den L w := by
  obtain ⟨all, run, tl, sl⟩ := dnf_mapU (den := den) ops dops sem.toElemSem hS wr (fun t h => h.1) []
    (.tuple #[.atom "open", .nil]) [] ⟨.atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩ (by simp)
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
  have e := foldl_filter keep all []
  simp only [List.append_nil] at e
  simp only [Term.list] at e
  refine ⟨(all.filter keep).reverse, fun m hm => ?_, fun L mL => ?_, fun w => ?_⟩
  · have fold := foldl_det (K := K + 4) "Elixir.Module.Types.Descr" "-map_bdd_to_dnf_remove_empty/1-fun-0-" #[]
      (fun x a => if keep x then .cons x a else a) all (fun x mx a m hm => (hk x mx).1 m a hm) .nil hm
    unfold Elixir.Module.Types.Descr.«map_bdd_to_dnf_remove_empty/1»
    have run' : Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6» (D m) (.atom "map") .nil (.tuple #[.atom "open", .nil])
        .nil r (.map []) = .ok (Term.list all) := by simpa using run m (by omega)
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

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4)) (obT : OptBase Ty V den K)
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a) (subB : ∀ {a}, B a → Ty a)
  (sub : ∀ {i a}, F i a → Ty a) (ops : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K S)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
include ob mz obT mono inB subB sub ops cv

/-- `map_update_static/5` puts a constant into a map field over `B`, the same at every call depth: `:badmap` when it
is empty, otherwise a map over `Ty` of the maps of the field with the key set as the put says. -/
theorem put_update_staticLU (esem : ElemSemS B K V den (fun S => S = [])) (jops : ElemDisj B K)
    (jsem : ElemDisjSem B K V den (fun S => S = [])) (a : String) {v ov : Term}
    {P : MW V → Prop} (lp : LeafPut Ty den a v ov P)
    {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b) (fb : MField B b)
    (hM : sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 ≤ M) :
    ∃ res, (∀ m, K + 8 ≤ m → Elixir.Module.Types.Descr.«map_update_static/5» (D m) (.map X)
        (.tuple #[Term.list [.atom a], .nil, .atom "nil", .nil, .nil])
        (.tuple #[.tuple #[.atom "constant", .tuple #[v, ov]], .atom "force"]) (.atom "false") (.atom "true") =
        .ok res) ∧
      ((res = .atom "badmap" ∧ ∀ w, denMF B den b w = Bool.false) ∨
        ∃ Y, res = .tuple #[.map [], Y, .nil, .atom "true"] ∧ (∃ w, denMF B den b w = Bool.true) ∧
          PutField Ty den a P b Y) := by
  have pf : ∀ {lines : List Term} {Y : Term}, (∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w) →
      PutMaps Ty den a P lines Y → PutField Ty den a P b Y := fun {lines Y} inB' h =>
    putMaps_field (fun w => by rw [← cv fb]; exact inB' w) h
  by_cases three : ∃ k x y, b = .tuple #[k, x, y]
  · obtain ⟨k₀, x₀, y₀, e₀⟩ := three
    obtain ⟨k, tag, l, rfl, g, sl⟩ := mfield_three fb e₀
    have sem : ∀ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔ MSem den tag l w :=
      fun w => denMF_leaf ob sl g w
    obtain ⟨e, run⟩ := init_total ob.mopsE ob.mdopsE jops [] g.plain (fun e me => (sl.1 e me).2) (negs := []) (by simp)
    have run : ∀ m, K + 8 ≤ m → Elixir.Module.Types.Descr.«map_line_empty?/4» (D m) tag (fieldsTerm l) .nil
        (.map []) = .ok (boolAtom e) := fun m hm => run m (by omega)
    cases e
    · have ne : ∃ w, MSem den tag l w := Classical.byContradiction fun none => by
        have := (run (K + 8) (Nat.le_refl _)).symm.trans (init_val ob.mopsE ob.mdopsE esem jops jsem (m := K + 8)
          (by omega) rfl g sl (negs := []) (by simp) fun w hw => absurd ⟨w, hw⟩ none)
        simp [boolAtom] at this
      obtain ⟨w₀, h₀⟩ := ne
      have hl : ∀ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], MLine B L ∧ ∃ w, InMLine den L w := by
        intro L mL
        rw [List.mem_singleton] at mL; subst mL
        exact ⟨⟨tag, l, [], rfl, g, sl, by simp⟩, w₀, inMLine_iff.mpr ⟨h₀, fun N mN => by simp at mN⟩⟩
      have hc : fcost [Term.tuple #[tag, fieldsTerm l, Term.list []]] ≤ M := by
        rw [fcost_cons, lineCost_eq]; simp [fcost]; omega
      obtain ⟨Y, rY, pY⟩ := put_static_dnfLU ob mz obT mono inB subB sub ops cv a lp
        (.tuple #[.integer k, tag, fieldsTerm l]) _ hl hc
      refine ⟨_, fun m hm => ?_, Or.inr ⟨Y, rfl, ⟨w₀, (sem w₀).mpr h₀⟩, pf (fun w => ?_) pY⟩⟩
      · unfold Elixir.Module.Types.Descr.«map_update_static/5»
        simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
          Elixir.Module.Types.Descr.«map_line_empty?/3», run m hm, Lynx.Term.isMember, boolAtom]
        simpa [Term.list] using rY m hm
      · rw [sem]
        simp only [List.mem_singleton, exists_eq_left]
        exact ⟨fun h => inMLine_iff.mpr ⟨h, fun N mN => by simp at mN⟩, fun h => (inMLine_iff.mp h).1⟩
    · refine ⟨.atom "badmap", fun m hm => ?_, Or.inl ⟨rfl, fun w => ?_⟩⟩
      · unfold Elixir.Module.Types.Descr.«map_update_static/5»
        simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
          Elixir.Module.Types.Descr.«map_line_empty?/3», run m hm, Lynx.Term.isMember, boolAtom]
      · cases h : denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w
        · rfl
        · obtain ⟨N, mN, -⟩ := init_sound ob.mopsE ob.mdopsE esem.soundS jops (m := K + 8) (by omega) rfl g sl
            (negs := []) (by simp) (run (K + 8) (Nat.le_refl _)) w ((sem w).mp h)
          simp at mN
  · have wb : Bdd (MLit B) b := by
      rcases fb with ⟨k, rfl⟩ | wb
      · exact absurd ⟨_, _, _, rfl⟩ three
      · exact wb
    obtain ⟨lines, rl, hl, sl⟩ := dnf_neg_mapU (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl wb
    have inBd : ∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w := fun w => by
      rw [denMF_bdd wb]; exact sl w
    cases lines with
    | nil =>
      refine ⟨.atom "badmap", fun m hm => ?_, Or.inl ⟨rfl, fun w => ?_⟩⟩
      · have rl := rl m (by omega)
        unfold Elixir.Module.Types.Descr.«map_update_static/5»
        rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
        · simp [getMapKeys_single, hb, rl, Term.list]
        · simp [getMapKeys_single, hb, rl, Term.list]
        · exact absurd ⟨_, _, _, rfl⟩ three
        · simp [getMapKeys_single, hb, rl, Term.list]
      · cases h : denMF B den b w
        · rfl
        · simpa using (inBd w).mp h
    | cons L rest =>
      have cost := (dnf_neg_map_fcost (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl (m := K + 4)
        (Nat.le_refl _) wb (rl (K + 4) (Nat.le_refl _))).1
      obtain ⟨Y, rY, pY⟩ := put_static_dnfLU ob mz obT mono inB subB sub ops cv a lp b (L :: rest) hl (by omega)
      obtain ⟨w₀, h₀⟩ := (hl L List.mem_cons_self).2
      refine ⟨_, fun m hm => ?_, Or.inr ⟨Y, rfl, ⟨w₀, (inBd w₀).mpr ⟨L, List.mem_cons_self, h₀⟩⟩, pf inBd pY⟩⟩
      have rl := rl m (by omega)
      have rY := rY m hm
      unfold Elixir.Module.Types.Descr.«map_update_static/5»
      rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
      · simpa [getMapKeys_single, hb, rl, Term.list] using rY
      · simpa [getMapKeys_single, hb, rl, Term.list] using rY
      · exact absurd ⟨_, _, _, rfl⟩ three
      · simpa [getMapKeys_single, hb, rl, Term.list] using rY

end

/-! `map_put_key/3` on the static types of a group, the same at every call depth. -/

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl Kb M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S)
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
  (obT : OptBase Ty GW (gdw Ty Nd nodeExp) Kb)
include pl sp sp' up tr mapC mono inF sub ops lift obT

/-- `map_update_unchecked/4` forcing a constant field at an atom key of a static map type of a group, the same at
every call depth from a bound on (see `g_update_map`). -/
theorem g_update_mapU {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) (a : String) {v ov : Term} {P : MW GW → Prop}
    (lp : LeafPut Ty (TDen Nd Ty) a v ov P)
    (hM : ∀ b, mapLookup X (.atom "map") = some b → sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 ≤ M) :
    ∃ res, (∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kb + 8 ≤ m →
      Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
        (.tuple #[Term.list [.atom a], .nil, .atom "nil", .nil, .nil])
        (.tuple #[.tuple #[.atom "constant", .tuple #[v, ov]], .atom "force"]) (.atom "false") = .ok res) ∧
      ((res = .atom "badmap" ∧ ¬MOnlyT Nd Tp X) ∨
        ∃ Y b, res = .tuple #[.map [], Y, .nil] ∧ MOnlyT Nd Tp X ∧ mapLookup X (.atom "map") = some b ∧
          MField (TDA Nd L N n) b ∧ PutField Ty (TDen Nd Ty) a P b Y) := by
  obtain ⟨ob, -, -, -, -⟩ := fetch_base pl sp sp' up tr mapC mono inF sub (fun i hi => ops [] i hi) lift
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have inB : ∀ {a}, TDA Nd L N n a → F 0 a := fun h => inF (tda_mono (Nat.le_succ n) h)
  have hKB : Kp + 3 ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 := by omega
  have opsB := ob.mopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have dopsB := ob.mdopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have mz : MapEx (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb + 4) := fun fx =>
    let ⟨b, r, e⟩ := mapEx_up sp' up tr subB ob.none hKB opsB dopsB mapC fx
    ⟨b, fun m hm => r m (by omega), e⟩
  have cI : ∀ {a b c : Term} {m : Nat}, TDA Nd L N n a → TDA Nd L N n b → K₀ ≤ m →
      Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b = .ok c → TDA Nd L N n c := fun ha hb hm run => by
    obtain ⟨c', hc', run'⟩ := pl.gc.inter ha hb
    rw [run' _ hm] at run; cases run; exact hc'
  have cD : ∀ {a b c : Term} {m : Nat}, TDA Nd L N n a → TDA Nd L N n b → K₀ ≤ m →
      Elixir.Module.Types.Descr.«bare_difference/2» (D m) a b = .ok c → TDA Nd L N n c := fun ha hb hm run => by
    obtain ⟨c', hc', run'⟩ := pl.gc.diff ha hb
    rw [run' _ hm] at run; cases run; exact hc'
  have esem : ElemSemS (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) GW (TDen Nd Ty) (· = []) :=
    (((pl.pk.ex.1.restrict fun h => tda_mono (Nat.le_succ n) h).congrDen
      fun he v => lift_down pl lift he v) (tda_term n) cI cD).mono (by omega)
  have jsem : ElemDisjSem (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) GW (TDen Nd Ty) (· = []) :=
    ElemDisjSem.mono (ElemDisjSem.congrDen (ElemDisjSem.restrict pl.pk.ex.2.1 fun h => tda_mono (Nat.le_succ n) h)
      fun he v => lift_down pl lift he v) (by omega)
  have jops : ElemDisj (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := pl.gc.jops.mono (by omega)
  have ob' : OptBase (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := ob.mono (by omega)
  have obT' : OptBase Ty GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) := obT.mono (by omega)
  have ops' : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + Kb) S :=
    fun S i hi => ⟨fun ha hb => let ⟨c, hc, run, sem⟩ := (ops S i hi).opt_unionU ha hb
      ⟨c, hc, fun m hm => run m (by omega), sem⟩⟩
  have cv : ∀ {x}, MField (TDA Nd L N n) x → ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) x w = denMF Ty (TDen Nd Ty) x w :=
    fun fx w => denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N n) K₀).mono (by omega)) fx w
  have sX : DescrT Nd L N n X := tda_succ_fields pl.pk.gc.shape hX
  have bad : ∀ k r, Lynx.Dispatcher.pure (D (k + 8))
      (.function false "Elixir.Module.Types.Descr" "-map_update_unchecked/4-fun-0-" 1 #[]) #[r] =
        Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1» r := fun k r => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-0-/1».pure]
  cases hb : mapLookup X (.atom "map") with
  | none =>
    refine ⟨.atom "badmap", fun m hm => ?_, Or.inl ⟨rfl, fun ⟨h₁, w, hw⟩ => ?_⟩⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 8 := ⟨m - 8, by omega⟩
      rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
      simp only [Erlang.maps.«take/2», sD]
      simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Lynx.Except.andAlso,
        bad, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»]
    · have hn := h₁ w hw
      rw [TDen, gdw_map_iff sp'.gc, hn, hb, dn_none] at hw
      cases hw
  | some b =>
    have fb : MField (TDA Nd L N n) b := fieldC_map (sX.fields "map" b hb)
    have hR : TDA Nd L N (n + 1) (.map (rmM X)) := tda_map (descrC_rmM sX) (hashD_rmM (tda_hashD hX))
    have sR : ∀ w, TDen Nd Tp (.map (rmM X)) w ↔
        TDen Nd Tp (.map X) w ∧ (gptW Tp Nd nodeExp w).1.1 ≠ "map" := fun w => by
      rw [TDen, TDen, gdw_map_iff sp'.gc, gdw_map_iff sp'.gc, lookup_rmM]
      by_cases h : (gptW Tp Nd nodeExp w).1.1 = "map"
      · simp [h, dn_none]
      · simp [h]
    have only : MOnlyT Nd Tp X ↔ (∀ w, ¬TDen Nd Tp (.map (rmM X)) w) ∧
        ∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true := by
      constructor
      · rintro ⟨h₁, w, hw⟩
        refine ⟨fun v hv => ((sR v).mp hv).2 (h₁ v ((sR v).mp hv).1), ?_⟩
        have hn := h₁ w hw
        obtain ⟨w', hw'⟩ := pt_up sp' up tr subB ob.none hKB opsB dopsB hn
        rw [TDen, gdw_map_iff sp'.gc, hn, hb, hw' b fb] at hw
        exact ⟨w', hw⟩
      · rintro ⟨h₁, w, hw⟩
        refine ⟨fun v hv => Classical.byContradiction fun ne => h₁ v ((sR v).mpr ⟨hv, ne⟩), ?_⟩
        obtain ⟨fs, hfs⟩ := fin_up sp' up tr subB ob.none hKB opsB dopsB w [b] (by simpa using fb)
        refine ⟨gwMp fs, ?_⟩
        have hn : (gptW Tp Nd nodeExp (gwMp fs)).1.1 = "map" := by rw [gptW_mp]
        rw [TDen, gdw_map_iff sp'.gc, hn, hb, hfs b (by simp)]
        exact hw
    have key : Elixir.Module.Types.Descr.«descr_key?/2» (.map X) (.atom "map") = .ok (.atom "true") := by
      simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Term.true]
    have mo : ∀ k, K₀ + K₀ + 3 + Kp + Kl + K + Kb ≤ k → Elixir.Module.Types.Descr.«map_only?/1» (D (k + 8)) (.map X) =
        .ok (boolAtom (bp (∀ w, ¬TDen Nd Tp (.map (rmM X)) w))) := fun k hk => by
      simp only [Elixir.Module.Types.Descr.«map_only?/1», Erlang.maps.«remove/2», Lynx.Except.ok_bind,
        equalExact_eq_decide]
      exact g_empty1T sp' (up (sub (inF hR))) (m := k + 8) (by omega)
    by_cases restE : ∀ w, ¬TDen Nd Tp (.map (rmM X)) w
    · rw [bp_true.mpr restE] at mo
      obtain ⟨res, run, ⟨rfl, emp⟩ | ⟨Y, rfl, ⟨w₀, hw₀⟩, pY⟩⟩ := put_update_staticLU ob' mz obT' mono inB subB sub ops'
        cv esem jops jsem a lp hb fb (hM b hb)
      · refine ⟨.atom "badmap", fun m hm => ?_, Or.inl ⟨rfl, fun h => ?_⟩⟩
        · obtain ⟨k, rfl⟩ : ∃ k, m = k + 8 := ⟨m - 8, by omega⟩
          rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
          simp only [Erlang.maps.«take/2», sD]
          simp [key, mo k (by omega), run (k + 8) (by omega), Lynx.Except.andAlso, bad,
            Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»]
        · obtain ⟨-, w, hw⟩ := only.mp h
          rw [emp w] at hw; cases hw
      · refine ⟨_, fun m hm => ?_, Or.inr ⟨Y, b, rfl, only.mpr ⟨restE, w₀, hw₀⟩, rfl, fb, pY⟩⟩
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 8 := ⟨m - 8, by omega⟩
        rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
        simp only [Erlang.maps.«take/2», sD]
        simp [key, mo k (by omega), run (k + 8) (by omega), Lynx.Except.andAlso, Lynx.Term.isMember]
    · rw [bp_false.mpr restE] at mo
      refine ⟨.atom "badmap", fun m hm => ?_, Or.inl ⟨rfl, fun h => restE (only.mp h).1⟩⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 8 := ⟨m - 8, by omega⟩
      rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
      simp only [Erlang.maps.«take/2», sD]
      simp [key, mo k (by omega), Lynx.Except.andAlso, bad, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»,
        boolAtom]

/-- `map_put_key/3` on a static map type of a group and a static value, the same at every call depth from a bound on
(see `g_put_map`). -/
theorem g_put_mapU {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) (a : String) {v : Term} (hv : Ty v)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (hM : ∀ b, mapLookup X (.atom "map") = some b → sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 ≤ M) :
    ∃ res, (∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kb + 8 ≤ m →
      Elixir.Module.Types.Descr.«map_put_key/3» (D m) (.map X) (.atom a) v = .ok res) ∧
      ((res = .atom "badmap" ∧ ¬MOnlyT Nd Tp X) ∨
        ∃ Y b, res = .tuple #[.atom "ok", Y] ∧ MOnlyT Nd Tp X ∧ mapLookup X (.atom "map") = some b ∧
          MField (TDA Nd L N n) b ∧ PutField Ty (TDen Nd Ty) a (PutAt (TDen Nd Ty) v a) b Y) := by
  have shared : ∀ m, Elixir.Module.Types.Descr.«map_put_key/3» (D m) (.map X) (.atom a) v =
      (do
        let r ← Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
          (.tuple #[Term.list [.atom a], .nil, .atom "nil", .nil, .nil])
          (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], .atom "force"]) (.atom "false")
        match r with
        | .tuple ⟨[_, d, _]⟩ => pure (.tuple #[.atom "ok", d])
        | .tuple ⟨[.atom "error", _]⟩ => pure (.tuple #[.atom "ok", .map []])
        | .atom "badmap" => pure (.atom "badmap")
        | x => .error (.error (.tuple #[.atom "case_clause", x]))) := by
    intro m
    unfold Elixir.Module.Types.Descr.«map_put_key/3» Elixir.Module.Types.Descr.«map_put_shared/3»
    rcases sv with rfl | ⟨Z, rfl, sZ⟩
    · simp [Term.list]
      rfl
    · simp [getMapKeys_single, sZ, Term.list]
      rfl
  obtain ⟨res, run, ⟨rfl, h⟩ | ⟨Y, b, rfl, h⟩⟩ :=
    g_update_mapU pl sp sp' up tr mapC mono inF sub ops lift obT hX sD a (leafPut_putO obT a hv) hM
  · exact ⟨_, fun m hm => by rw [shared, run m hm]; rfl, Or.inl ⟨rfl, h⟩⟩
  · exact ⟨_, fun m hm => by rw [shared, run m hm]; rfl, Or.inr ⟨Y, b, rfl, h⟩⟩

end

end Elixir.STTDescrProofsTest.Nest
