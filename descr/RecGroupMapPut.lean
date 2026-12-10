module

public import Erlang.program
public import RecGroupMapFetch

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Putting a key into the static map types of a recursive group. `map_put_key/3` forces a constant field at an atom
key through `map_update_unchecked/4`: the lines of the map field are split at the key (`map_dnf_pop_key/2`), whose
rests are map types over the element types of the input (plain operations keep them there), then united with
`map_union_all/1`, whose optimized unions climb one level of the leveled classes of `RecGroupFold` per round, and the
key is stored into the union. So the result is a map over the semantic class `Ty` of the levels, with the maps of the
input with the key set to a value of the type.

* `mkeeps_sndO`, `mline_popO`, `put_leafO`, `put_topO`, `leafPut_putO`: the phase-1 lemmas over an `OptBase`
  instead of an `LEF`.
* `munion_listL`/`munion_allL`: `map_union_all/1` over the levels, with the semantics of the class `Ty` (the run of
  each optimized union is the same as an element of the next level and as an element of `Ty`).
* `mdnf_popL`, `put_linesL`, `put_static_dnfL`, `put_update_staticL`: leveled copies of the phase-1 put chain.
* `g_put_map`: `map_put_key/3` on a static map type of a group; the laws `g_put_badmap`, `g_put_subtype`. -/

section
variable {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

theorem field_union_valO (ob : OptBase E V den K) {m : Nat} (hm : K ≤ m) {f g : Term} (hf : FieldValue E f)
    (hg : FieldValue E g) : ∃ h, FieldValue E h ∧ Elixir.Module.Types.Descr.«field_union/2» (D m) f g = .ok h ∧
      ∀ o, FieldSem den h o ↔ FieldSem den f o ∨ FieldSem den g o := by
  obtain ⟨t₁, o₁, rfl, h₁⟩ := hf
  obtain ⟨t₂, o₂, rfl, h₂⟩ := hg
  obtain ⟨c, hc, run, sem⟩ := ob.union h₁ h₂
  refine ⟨.tuple #[c, boolAtom (o₁ || o₂)], ⟨c, _, rfl, hc⟩, ?_, fun o => ?_⟩
  · simp only [Elixir.Module.Types.Descr.«field_union/2», run m hm]
    cases o₁ <;> cases o₂ <;> simp [boolAtom, Lynx.Except.orElse]
  · rw [fieldSem_mk, fieldSem_mk, fieldSem_mk]
    cases o with
    | none => cases o₁ <;> cases o₂ <;> simp
    | some x =>
      simp only [reduceCtorEq, false_and, Option.some.injEq, exists_eq_left', false_or, sem x]

/-- `map_pair_projection_keeps_full_snd?/2` checks for a value at the key outside every negated pair. -/
theorem mkeeps_sndO (ob : OptBase E V den K) {m : Nat} (hm : K + 4 ≤ m) (P : List Term) (hP : ∀ p ∈ P, MPairOk E p)
    {field : Term} (hf : FieldValue E field) : ∃ s : Bool,
      Elixir.Module.Types.Descr.«map_pair_projection_keeps_full_snd?/2» (D (m + 1)) (Term.list P) field =
        .ok (boolAtom s) ∧
      (s = Bool.true ↔ ∃ o, FieldSem den field o ∧ ∀ p ∈ P, ∀ f nb, p = .tuple #[f, nb] → ¬FieldSem den f o) := by
  obtain ⟨u, ⟨tu, su⟩, run⟩ := foldl_rel_at (m := m + 1) "Elixir.Module.Types.Descr"
    "-map_pair_projection_keeps_full_snd?/2-fun-0-" #[]
    (fun pre a => FieldValue E a ∧ ∀ o, FieldSem den a o ↔ ∃ p ∈ pre, ∃ f b, p = .tuple #[f, b] ∧ FieldSem den f o) P
    (fun pre x a mx ⟨ta, sa⟩ => by
      obtain ⟨f, b, rfl, hf', -⟩ := hP x mx
      obtain ⟨r, tr, run, sr⟩ := field_union_valO (den := den) ob (m := m) (by omega) hf' ta
      refine ⟨r, ⟨tr, fun o => ?_⟩, ?_⟩
      · rw [sr, sa]
        constructor
        · rintro (h | ⟨p, mp, h⟩)
          · exact ⟨_, by simp, f, b, rfl, h⟩
          · exact ⟨p, by simp [mp], h⟩
        · rintro ⟨p, mp, f', b', e, h⟩
          simp only [List.mem_append, List.mem_singleton] at mp
          rcases mp with mp | rfl
          · exact Or.inr ⟨p, mp, f', b', e, h⟩
          · simp only [Term.tuple.injEq] at e
            obtain ⟨rfl, rfl, -⟩ := e
            exact Or.inl h
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-map_pair_projection_keeps_full_snd?/2-fun-0-/2».pure]
        simpa [Elixir.Module.Types.Descr.«-map_pair_projection_keeps_full_snd?/2-fun-0-/2»] using run)
    (.tuple #[.map [], .atom "false"]) ⟨(none_fieldO ob).1, fun o => by simp [(none_fieldO (den := den) ob).2 o]⟩
  obtain ⟨d, td, rd, sd⟩ := field_diff_valO (den := den) ob (m := m + 1) (by omega) hf tu
  obtain ⟨e, re, se⟩ := field_empty_valO (den := den) ob (m := m + 1) (by omega) td
  refine ⟨!e, ?_, ?_⟩
  · cases e <;> simp [Elixir.Module.Types.Descr.«map_pair_projection_keeps_full_snd?/2», run, rd, re,
      Erlang.erlang.«not/1», boolAtom]
  · cases e
    · simp only [Bool.not_false, true_iff]
      obtain ⟨o, ho⟩ := Classical.not_forall.mp (mt se.mpr (by simp))
      rw [Classical.not_not, sd, su] at ho
      exact ⟨o, ho.1, fun p mp f nb e hfo => ho.2 ⟨p, mp, f, nb, e, hfo⟩⟩
    · simp only [Bool.not_true, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro o ho none
      refine (se.mp rfl) o ((sd o).mpr ⟨ho, fun h => ?_⟩)
      obtain ⟨p, mp, f, b, e, hfo⟩ := (su o).mp h
      exact none p mp f b e hfo

/-- One step of `map_dnf_pop_key/2`: the map types of the maps of a non-empty line without a key, as maps whose key
may hold anything, at most as many as the levels the line climbs. -/
theorem mline_popO (ob : OptBase E V den K) (mz : MapEx E V den (K + 4)) {n : Nat} (hn : K + 4 ≤ n) (a : String)
    {L : Term} (hL : MLine E L) (ne : ∃ w, InMLine den L w) :
    ∃ Bs : List Term, (D (n + 3)).pure (.function false "Elixir.Module.Types.Descr" "-map_dnf_pop_key/2-fun-1-" 1 #[.atom a])
        #[L] = .ok (Term.list Bs) ∧ (∀ b ∈ Bs, MField E b ∧ OField (LitA E a) b) ∧ Bs.length ≤ lineCost L ∧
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
  rw [Erlang.program.«Elixir.Module.Types.Descr:-map_dnf_pop_key/2-fun-1-/1».pure]
  by_cases nn : negs = []
  · subst nn
    refine ⟨[.tuple #[.integer k, tag, fieldsTerm (eraseKey a l)]], ?_, by simpa using ⟨hb, orest⟩,
      by rw [cost]; simp, fun w => ?_⟩
    · simp [Elixir.Module.Types.Descr.«-map_dnf_pop_key/2-fun-1-/2», run, Term.list]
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
  · refine ⟨[], ?_, by simp, by simp, fun w => ?_⟩
    · simp [Elixir.Module.Types.Descr.«-map_dnf_pop_key/2-fun-1-/2», run,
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
  -- Values at the key of maps of the line, with the rest of a map.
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
  obtain ⟨s, rs, ss⟩ := mkeeps_sndO (den := den) ob (m := n + 1) (by omega) P hP' hf
  cases s
  · obtain ⟨Q, rQ, qQ, kQ, fQ, lQ, sQ⟩ := mproject_pairsO ob mz hn P hP' hf hb restNe
    have fQ := fQ ⟨_, split₀.1⟩
    refine ⟨Q.map pairSnd, ?_, fun b' mb => ?_, ?_, fun w => ?_⟩
    · have rm := map_list (Dispatcher.ofTable Erlang.program.fun_table (n + 2)) "Elixir.Module.Types.Descr"
        "-map_dnf_pop_key/2-fun-0-" #[] pairSnd Q fun q mq => by
          obtain ⟨f', b', rfl, -⟩ := qQ q mq
          rw [Erlang.program.«Elixir.Module.Types.Descr:-map_dnf_pop_key/2-fun-0-/1».pure]
          simp [Elixir.Module.Types.Descr.«-map_dnf_pop_key/2-fun-0-/1», Erlang.erlang.«element/2», pairSnd]
      cases P with
      | nil => simp [Elixir.Module.Types.Descr.«-map_dnf_pop_key/2-fun-1-/2», run,
          Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr', rs, rQ, rm, Lynx.Term.isMember, boolAtom, Term.list]
      | cons p P => simp [Elixir.Module.Types.Descr.«-map_dnf_pop_key/2-fun-1-/2», run,
          Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr', rs, rQ, rm, Lynx.Term.isMember, boolAtom, Term.list]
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
    refine ⟨[.tuple #[.integer k, tag, fieldsTerm (eraseKey a l)]], ?_, by simpa using ⟨hb, orest⟩,
      by rw [cost]; simp, fun w => ?_⟩
    · cases P with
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

/-- `map_put_key_leaf/4` stores a required field into a literal without the key. -/
theorem put_leafO (ob : OptBase E V den K) (a : String) {v : Term} (hv : E v) {lit : Term} (hl : MLit E lit)
    (la : Lacks a lit) :
    ∃ lit', Elixir.Module.Types.Descr.«map_put_key_leaf/4» lit (.atom a) v (.atom "false") = .ok lit' ∧
      MLit E lit' ∧ IsLeaf lit' ∧
      ∀ w, valM E den w lit' = (valM E den (eraseK a w) lit && bp (PutAt den v a w)) := by
  obtain ⟨⟨k, tag, l, rfl, g, sl⟩, -, -⟩ := hl
  have lka := la k tag l rfl
  obtain ⟨k', l', runS, leaf, ml', sem⟩ := store_leaf (den := den) ob g sl a (putFieldV hv)
  refine ⟨_, ?_, ml', ⟨k', tag, fieldsTerm l', rfl⟩, fun w => ?_⟩
  · unfold Elixir.Module.Types.Descr.«map_put_key_leaf/4»
    simp [runS, leaf]
  · apply Bool.eq_iff_iff.mpr
    rw [sem w, Bool.and_eq_true, valM_leaf ob sl g, bp_true, putField_sem, ← msemExcept_erase lka]
    rfl

/-- `map_put_key_leaf/4` stores a required field into the top literal. -/
theorem put_topO (ob : OptBase E V den K) (a : String) {v : Term} (hv : E v) (k : Int := 61102469) :
    ∃ lit', Elixir.Module.Types.Descr.«map_put_key_leaf/4» (.tuple #[.integer k, .atom "open", .nil]) (.atom a)
        v (.atom "false") = .ok lit' ∧ MLit E lit' ∧ IsLeaf lit' ∧ ∀ w, valM E den w lit' = bp (PutAt den v a w) := by
  have sl : FieldsV E [] := ⟨by simp, by simp⟩
  obtain ⟨k', l', runS, leaf, ml', sem⟩ := store_leaf (den := den) ob (Or.inl rfl) sl a (putFieldV hv)
  refine ⟨_, ?_, ml', ⟨k', .atom "open", fieldsTerm l', rfl⟩, fun w => ?_⟩
  · unfold Elixir.Module.Types.Descr.«map_put_key_leaf/4»
    have e : fieldsTerm ([] : List (Term × Term)) = .nil := rfl
    rw [e] at runS
    simp [runS, leaf]
  · apply Bool.eq_iff_iff.mpr
    rw [sem w, bp_true, putField_sem]
    exact ⟨fun h => h.2, fun h => ⟨⟨fun s _ => Or.inl rfl, fun k i => Or.inl rfl⟩, h⟩⟩

/-- Puts store a required field of a type. -/
theorem leafPut_putO (ob : OptBase E V den K) (a : String) {v : Term} (hv : E v) :
    LeafPut E den a v (.atom "false") (PutAt den v a) :=
  ⟨fun hl la => put_leafO ob a hv hl la, fun k => put_topO ob a hv k⟩

end

/-! `map_union_all/1` over leveled classes, with the semantics of a class above them. -/

section
variable {Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (obT : OptBase Ty V den K) (mono : ∀ {i a}, F i a → F (i + 1) a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K S)
include obT mono sub ops

omit obT sub ops in
theorem mfield_lvl {i j : Nat} (le : i ≤ j) {x : Term} (h : MField (F i) x) : MField (F j) x :=
  OField.mono (ok := MLit (F i)) (fun _ h => MLit.mono (E := F i) (E' := F j) (fun _ h => lvl_le mono le h) h) h

omit obT mono ops in
theorem mfield_ty {i : Nat} {x : Term} (h : MField (F i) x) : MField Ty x :=
  OField.mono (ok := MLit (F i)) (fun _ h => MLit.mono (E := F i) (E' := Ty) (fun _ h => sub h) h) h

/-- One optimized union of map fields of a level: a map field of the next level holding the maps of either. -/
theorem munion_pairL {m : Nat} (hm : K + 2 ≤ m) {ok : Term → Prop} (mok : MergeOk Ty ok) {j : Nat} (hj : j < M)
    {x y : Term} (fx : MField (F j) x) (fy : MField (F j) y) (ox : OField ok x) (oy : OField ok y) :
    ∃ r, Elixir.Module.Types.Descr.«opt_map_union/3» (D m) x y (.map []) = .ok r ∧ MField (F (j + 1)) r ∧
      OField ok r ∧ ∀ w, denMF Ty den r w = (denMF Ty den x w || denMF Ty den y w) := by
  have oeT : OptSeen (OptUAt (F j) (F j) Ty V den K) [] "map_union" (MLit (F j)) (MLit (F j)) :=
    fun _ _ S' _ _ _ => ⟨fun ha hb => let ⟨c, hc, run, sem⟩ := (ops S' j hj).opt_unionU ha hb; ⟨c, sub hc, run, sem⟩⟩
  have oeF : OptSeen (OptUAt (F j) (F j) (F (j + 1)) V den K) [] "map_union" (MLit (F j)) (MLit (F j)) :=
    fun _ _ S' _ _ _ => ops S' j hj
  obtain ⟨r, run, -, keep, sem⟩ := opt_map_union_semU obT sub fx fy [] oeT
  obtain ⟨r', run', fr'⟩ := opt_map_union_semC obT mono sub hm fx fy [] oeF
  rw [run m hm] at run'
  cases run'
  exact ⟨r, run m hm, fr', keep ok mok ox oy, sem⟩

/-- `map_union_pairs/1` over a level gives map fields of the next level. -/
theorem munion_listL {m : Nat} (hm : K + 2 ≤ m) {ok : Term → Prop} (mok : MergeOk Ty ok) {j : Nat} (hj : j < M) :
    ∀ Bs : List Term, (∀ b ∈ Bs, MField (F j) b ∧ OField ok b) →
      ∃ Cs : List Term, Elixir.Module.Types.Descr.«map_union_pairs/1» (D m) (Term.list Bs) = .ok (Term.list Cs) ∧
        Cs.length ≤ Bs.length ∧ (2 ≤ Bs.length → Cs.length < Bs.length) ∧
        (∀ c ∈ Cs, MField (F (j + 1)) c ∧ OField ok c) ∧
        ∀ w : MW V, (∃ c ∈ Cs, denMF Ty den c w = Bool.true) ↔ ∃ b ∈ Bs, denMF Ty den b w = Bool.true
  | [] , _ => ⟨[], by simp [Elixir.Module.Types.Descr.«map_union_pairs/1», Term.list], by simp, by simp, by simp,
      fun w => by simp⟩
  | [b], hb => ⟨[b], by simp [Elixir.Module.Types.Descr.«map_union_pairs/1», Term.list], by simp, by simp,
      fun c mc => by
        rw [List.mem_singleton] at mc; subst mc
        exact ⟨mfield_lvl mono (Nat.le_succ j) (hb c (by simp)).1, (hb c (by simp)).2⟩,
      fun w => Iff.rfl⟩
  | b₁ :: b₂ :: Bs, hB => by
    obtain ⟨f₁, o₁⟩ := hB b₁ (by simp)
    obtain ⟨f₂, o₂⟩ := hB b₂ (by simp)
    obtain ⟨c, rc, fc, kc, sc⟩ := munion_pairL obT mono sub ops hm mok hj f₁ f₂ o₁ o₂
    obtain ⟨Cs, rCs, len, -, hCs, sCs⟩ := munion_listL hm mok hj Bs fun b mb => hB b (by simp [mb])
    refine ⟨c :: Cs, ?_, by simp; omega, fun _ => by simp; omega, fun c' mc => ?_, fun w => ?_⟩
    · rw [Elixir.Module.Types.Descr.«map_union_pairs/1».eq_def]
      simp [Term.list, rc, rCs]
    · rcases List.mem_cons.mp mc with rfl | mc
      · exact ⟨fc, kc⟩
      · exact hCs c' mc
    · simp only [List.mem_cons, exists_eq_or_imp] at sCs ⊢
      rw [sc, Bool.or_eq_true, sCs]
      exact or_assoc

/-- `map_union_all/1` over a level climbs at most as many levels as map fields it unites. -/
theorem munion_allL {m : Nat} (hm : K + 2 ≤ m) {ok : Term → Prop} (mok : MergeOk Ty ok) :
    ∀ (n j : Nat) (Bs : List Term), Bs.length ≤ n → j + n ≤ M → (∀ b ∈ Bs, MField (F j) b ∧ OField ok b) →
      ∃ r, Elixir.Module.Types.Descr.«map_union_all/1» (D m) (Term.list Bs) = .ok r ∧ MField (F (j + n)) r ∧
        OField ok r ∧ ∀ w : MW V, denMF Ty den r w = Bool.true ↔ ∃ b ∈ Bs, denMF Ty den b w = Bool.true
  | n, j, [], _, _, _ => ⟨.atom "bdd_bot", by rw [Elixir.Module.Types.Descr.«map_union_all/1».eq_def]; rfl,
      Or.inr Bdd.bot, Or.inr Bdd.bot, fun w => by simp [denMF_bot]⟩
  | n, j, [b], _, _, hb => by
    obtain ⟨fb, ob⟩ := hb b (by simp)
    exact ⟨b, by rw [Elixir.Module.Types.Descr.«map_union_all/1».eq_def]; rfl,
      mfield_lvl mono (Nat.le_add_right j n) fb, ob, fun w => by simp⟩
  | n + 1, j, b₁ :: b₂ :: Bs, len, hj, hB => by
    obtain ⟨Cs, rCs, -, shorter, hCs, sCs⟩ := munion_listL obT mono sub ops hm mok (j := j) (by omega)
      (b₁ :: b₂ :: Bs) hB
    have := shorter (by simp)
    obtain ⟨r, rr, fr, kr, sr⟩ := munion_allL hm mok n (j + 1) Cs (by simp at len this; omega) (by omega) hCs
    refine ⟨r, ?_, by rw [show j + (n + 1) = j + 1 + n by omega]; exact fr, kr, fun w => (sr w).trans (sCs w)⟩
    rw [Elixir.Module.Types.Descr.«map_union_all/1».eq_def]
    simp only [Term.list] at rCs ⊢
    simp [rCs, rr]
  | 0, _, _ :: _ :: _, len, _, _ => by simp at len

end

/-! The put chain: lines of a map field over element types `B`, split at the key and united over the levels, with the
semantics of the class `Ty` above them. -/

section
variable {V : Type} {den : Term → V → Prop}

theorem flatMap_cost (h : Term → List Term) : ∀ lines : List Term, (∀ L ∈ lines, (h L).length ≤ lineCost L) →
    (lines.flatMap h).length ≤ fcost lines
  | [], _ => by simp
  | L :: rest, hl => by
    rw [List.flatMap_cons, List.length_append, fcost_cons]
    have := hl L List.mem_cons_self
    have := flatMap_cost h rest fun L' m => hl L' (List.mem_cons_of_mem _ m)
    omega

/-- `map_union_all/1` of at most one map field is that field, or the empty BDD. -/
theorem munion_le1 {E : Term → Prop} {m : Nat} : ∀ (Bs : List Term), Bs.length ≤ 1 → (∀ b ∈ Bs, MField E b) →
    ∃ r, Elixir.Module.Types.Descr.«map_union_all/1» (D m) (Term.list Bs) = .ok r ∧ MField E r ∧
      ∀ w : MW V, denMF E den r w = Bool.true ↔ ∃ b ∈ Bs, denMF E den b w = Bool.true
  | [], _, _ => ⟨.atom "bdd_bot", by rw [Elixir.Module.Types.Descr.«map_union_all/1».eq_def]; rfl, Or.inr Bdd.bot,
      fun w => by simp [denMF_bot]⟩
  | [b], _, hb => ⟨b, by rw [Elixir.Module.Types.Descr.«map_union_all/1».eq_def]; rfl, hb b (by simp), fun w => by simp⟩
  | _ :: _ :: _, h, _ => by simp at h

end

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4)) (obT : OptBase Ty V den K)
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a) (subB : ∀ {a}, B a → Ty a)
  (sub : ∀ {i a}, F i a → Ty a) (ops : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K S)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
include ob mz obT mono inB subB sub ops cv

/-- `map_dnf_pop_key/2` on non-empty lines over `B`: a map type over the levels without the key whose maps, with the
key removed, are the maps of the lines with the key changed to anything. -/
theorem mdnf_popL {n : Nat} (hn : K + 4 ≤ n) (a : String) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : fcost lines ≤ M) :
    ∃ r, Elixir.Module.Types.Descr.«map_dnf_pop_key/2» (D (n + 3)) (Term.list lines) (.atom a) = .ok r ∧
      MField (F (fcost lines)) r ∧ OField (LitA Ty a) r ∧
      ∀ w, denMF Ty den r (eraseK a w) = Bool.true ↔ ∃ L ∈ lines, ∃ o, InMLine den L (setK a o w) := by
  classical
  have each : ∀ L ∈ lines, ∃ Bs : List Term,
      (D (n + 3)).pure (.function false "Elixir.Module.Types.Descr" "-map_dnf_pop_key/2-fun-1-" 1 #[.atom a]) #[L] =
        .ok (Term.list Bs) ∧ (∀ b ∈ Bs, MField B b ∧ OField (LitA B a) b) ∧ Bs.length ≤ lineCost L ∧
      ∀ w, (∃ b ∈ Bs, denMF B den b (eraseK a w) = Bool.true) ↔ ∃ o, InMLine den L (setK a o w) :=
    fun L mL => mline_popO ob mz hn a (hl L mL).1 (hl L mL).2
  let h : Term → List Term := fun L => if hL : L ∈ lines then Classical.choose (each L hL) else []
  have hh : ∀ L ∈ lines,
      (D (n + 3)).pure (.function false "Elixir.Module.Types.Descr" "-map_dnf_pop_key/2-fun-1-" 1 #[.atom a]) #[L] =
        .ok (Term.list (h L)) ∧ (∀ b ∈ h L, MField B b ∧ OField (LitA B a) b) ∧ (h L).length ≤ lineCost L ∧
      ∀ w, (∃ b ∈ h L, denMF B den b (eraseK a w) = Bool.true) ↔ ∃ o, InMLine den L (setK a o w) := fun L mL => by
    simp only [h, dite_eq_left mL]
    exact Classical.choose_spec (each L mL)
  have fm := flatmap_lists (m := n + 3) "Elixir.Module.Types.Descr" "-map_dnf_pop_key/2-fun-1-" #[.atom a] h lines
    fun L mL => (hh L mL).1
  have len := flatMap_cost h lines fun L mL => (hh L mL).2.2.1
  obtain ⟨r, rr, fr, kr, sr⟩ := munion_allL obT mono sub ops (m := n + 3) (by omega) (mergeOk_litA a) (fcost lines) 0
    (lines.flatMap h) len (by omega) fun b mb => by
      obtain ⟨L, mL, mb⟩ := List.mem_flatMap.mp mb
      obtain ⟨fb, ob'⟩ := (hh L mL).2.1 b mb
      exact ⟨OField.mono (ok := MLit B) (fun _ h => MLit.mono (E := B) (E' := F 0) (fun _ h => inB h) h) fb,
        OField.mono (ok := LitA B a) (fun _ h => ⟨MLit.mono (E := B) (E' := Ty) (fun _ h => subB h) h.1, h.2⟩) ob'⟩
  refine ⟨r, ?_, by simpa using fr, kr, fun w => ?_⟩
  · simp [Elixir.Module.Types.Descr.«map_dnf_pop_key/2», fm, rr]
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

/-- The force clause of `map_update_named_key/5` for a constant on lines over `B`: the maps of the lines with the key
set to a value of the type, over `Ty`. -/
theorem put_linesL {n : Nat} (hn : K + 4 ≤ n) (a : String) {v ov : Term} {P : MW V → Prop}
    (lp : LeafPut Ty den a v ov P) (lines : List Term) (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w)
    (hc : fcost lines ≤ M) :
    ∃ bdds : List Term, (∀ (ow : Bool) (Fo : Term),
        (ow = Bool.true → Elixir.Module.Types.Descr.«map_dnf_fetch_static/2» (D (n + 3)) (Term.list lines) (.atom a) =
          .ok Fo) →
        Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3)) (Term.list lines) (.atom a)
          (.tuple #[.tuple #[.atom "constant", .tuple #[v, ov]], .atom "force"]) (.atom "true")
          (boolAtom ow) = .ok (.tuple #[Term.list bdds, if ow then Fo else .atom "nil"])) ∧ bdds.length ≤ 1 ∧
      (∀ b ∈ bdds, MField Ty b) ∧
      ∀ w, (∃ b ∈ bdds, denMF Ty den b w = Bool.true) ↔
        P w ∧ ∃ L ∈ lines, ∃ o, InMLine den L (setK a o w) := by
  obtain ⟨r, rr, -, kr, sr⟩ := mdnf_popL ob mz obT mono inB subB sub ops cv hn a lines hl hc
  rcases kr with ⟨k, rfl⟩ | wr
  · obtain ⟨lit', run, ml', il', sem⟩ := lp.top k
    refine ⟨[lit'], fun ow Fo hF => ?_, by simp, fun b mb => by
      rw [List.mem_singleton] at mb; subst mb; obtain ⟨k', x, y, rfl⟩ := il'; exact Or.inr (Bdd.leaf_iff.mpr ml'),
      fun w => ?_⟩
    · cases ow
      · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», rr, Elixir.Module.Types.Descr.«map_put_key_bdd/5»,
          run, Lynx.Term.isMember, Term.list, boolAtom]
      · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», rr, Elixir.Module.Types.Descr.«map_put_key_bdd/5»,
          run, Lynx.Term.isMember, Term.list, boolAtom, hF rfl]
    · obtain ⟨k', x, y, rfl⟩ := il'
      have top := (sr w).mp (by simp [denMF_top])
      simp only [List.mem_singleton, exists_eq_left]
      rw [denMF_bdd (Bdd.leaf_iff.mpr ml'), eval_leaf, sem, bp_true]
      exact ⟨fun h => ⟨h, top⟩, fun h => h.1⟩
  obtain ⟨r', run, wr', sem⟩ := put_bdd a lp _ r wr (fun _ h => h) Bool.false
  have wr₀ : Bdd (MLit Ty) r := wr.mono fun _ h => h.1
  by_cases bot : r = .atom "bdd_bot"
  · subst bot
    refine ⟨[], fun ow Fo hF => ?_, by simp, by simp, fun w => ?_⟩
    · cases ow
      · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», rr, Lynx.Term.isMember, Term.list, boolAtom]
      · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», rr, Lynx.Term.isMember, Term.list, boolAtom, hF rfl]
    · simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and]
      intro _ h
      have := (sr w).mpr h
      simp [denMF_bot] at this
  refine ⟨[r'], fun ow Fo hF => ?_, by simp, fun b mb => by rw [List.mem_singleton] at mb; subst mb; exact Or.inr wr',
    fun w => ?_⟩
  · have run' : Elixir.Module.Types.Descr.«map_put_key_bdd/5» r (.atom a) v ov (.atom "false") = .ok r' := run
    rcases wr₀.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h, lit, c, u, d, rfl⟩
    · cases ow
      · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», rr, run', Lynx.Term.isMember, Term.list, boolAtom]
      · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», rr, run', Lynx.Term.isMember, Term.list, boolAtom,
          hF rfl]
    · exact absurd rfl bot
    all_goals
      cases ow
      · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», rr, run', Lynx.Term.isMember, Term.list, boolAtom]
      · simp [Elixir.Module.Types.Descr.«map_update_named_key/5», rr, run', Lynx.Term.isMember, Term.list, boolAtom,
          hF rfl]
  · simp only [List.mem_singleton, exists_eq_left]
    rw [denMF_bdd wr', ← sr, denMF_bdd wr₀]
    by_cases hp : P w
    · rw [(sem w).1 hp]; simp [hp]
    · rw [(sem w).2 rfl hp]; simp [hp]

theorem put_static_dnfL {n : Nat} (hn : K + 4 ≤ n) (a : String) {v ov : Term} {P : MW V → Prop}
    (lp : LeafPut Ty den a v ov P) (bdd : Term) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : fcost lines ≤ M) :
    ∃ Y, Elixir.Module.Types.Descr.«map_update_static_dnf/6» (D (n + 4)) bdd (Term.list lines)
        (.tuple #[Term.list [.atom a], .nil, .atom "nil", .nil, .nil])
        (.tuple #[.tuple #[.atom "constant", .tuple #[v, ov]], .atom "force"]) (.atom "false") (.atom "true") =
        .ok (.tuple #[.map [], Y, .nil, .atom "true"]) ∧ PutMaps Ty den a P lines Y := by
  obtain ⟨bdds, rb, lb, fb, sb⟩ := put_linesL ob mz obT mono inB subB sub ops cv hn a lp lines hl hc
  have rb : Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3)) (Term.list lines) (.atom a)
      (.tuple #[.tuple #[.atom "constant", .tuple #[v, ov]], .atom "force"]) (.atom "true") (.atom "false") =
      .ok (.tuple #[Term.list bdds, .atom "nil"]) := by simpa [boolAtom] using rb Bool.false .nil (by simp)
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
  obtain ⟨r, rr, fr, sr⟩ := munion_le1 (den := den) (m := n + 4) bdds lb fb
  have sem : ∀ w, denMF Ty den r w = Bool.true ↔ P w ∧ ∃ L ∈ lines, ∃ o, InMLine den L (setK a o w) :=
    fun w => (sr w).trans (sb w)
  by_cases bot : r = .atom "bdd_bot"
  · subst bot
    refine ⟨.map [], by simp [rr], .atom "bdd_bot", fr, Or.inr ⟨rfl, fun w => denMF_bot w⟩, sem⟩
  · refine ⟨.map [(.atom "map", r)], ?_, r, fr, Or.inl rfl, sem⟩
    simp only [rr, Lynx.Except.ok_bind]

end

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4)) (obT : OptBase Ty V den K)
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a) (subB : ∀ {a}, B a → Ty a)
  (sub : ∀ {i a}, F i a → Ty a) (ops : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K S)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
include ob mz obT mono inB subB sub ops cv

/-- `map_update_static/5` puts a constant into a map field over `B`: `:badmap` when it is empty, otherwise a map over
`Ty` of the maps of the field with the key set as the put says. -/
theorem put_update_staticL (esem : ElemSemS B K V den (fun S => S = [])) (jops : ElemDisj B K)
    (jsem : ElemDisjSem B K V den (fun S => S = [])) {n : Nat} (hn : K + 4 ≤ n) (a : String) {v ov : Term}
    {P : MW V → Prop} (lp : LeafPut Ty den a v ov P)
    {X : List (Term × Term)} {b : Term} (hb : mapLookup X (.atom "map") = some b) (fb : MField B b)
    (hM : sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 ≤ M) :
    ∃ res, Elixir.Module.Types.Descr.«map_update_static/5» (D (n + 4)) (.map X)
        (.tuple #[Term.list [.atom a], .nil, .atom "nil", .nil, .nil])
        (.tuple #[.tuple #[.atom "constant", .tuple #[v, ov]], .atom "force"]) (.atom "false") (.atom "true") =
        .ok res ∧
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
    have run : Elixir.Module.Types.Descr.«map_line_empty?/4» (D (n + 4)) tag (fieldsTerm l) .nil (.map []) =
        .ok (boolAtom e) := run (n + 4) (by omega)
    cases e
    · have ne : ∃ w, MSem den tag l w := Classical.byContradiction fun none => by
        have := run.symm.trans (init_val ob.mopsE ob.mdopsE esem jops jsem (m := n + 4) (by omega) rfl g sl (negs := [])
          (by simp) fun w hw => absurd ⟨w, hw⟩ none)
        simp [boolAtom] at this
      obtain ⟨w₀, h₀⟩ := ne
      have hl : ∀ L ∈ [Term.tuple #[tag, fieldsTerm l, Term.list []]], MLine B L ∧ ∃ w, InMLine den L w := by
        intro L mL
        rw [List.mem_singleton] at mL; subst mL
        exact ⟨⟨tag, l, [], rfl, g, sl, by simp⟩, w₀, inMLine_iff.mpr ⟨h₀, fun N mN => by simp at mN⟩⟩
      have hc : fcost [Term.tuple #[tag, fieldsTerm l, Term.list []]] ≤ M := by
        rw [fcost_cons, lineCost_eq]; simp [fcost]; omega
      obtain ⟨Y, rY, pY⟩ := put_static_dnfL ob mz obT mono inB subB sub ops cv hn a lp
        (.tuple #[.integer k, tag, fieldsTerm l]) _ hl hc
      refine ⟨_, ?_, Or.inr ⟨Y, rfl, ⟨w₀, (sem w₀).mpr h₀⟩, pf (fun w => ?_) pY⟩⟩
      · unfold Elixir.Module.Types.Descr.«map_update_static/5»
        simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
          Elixir.Module.Types.Descr.«map_line_empty?/3», run, Lynx.Term.isMember, boolAtom]
        simpa [Term.list] using rY
      · rw [sem]
        simp only [List.mem_singleton, exists_eq_left]
        exact ⟨fun h => inMLine_iff.mpr ⟨h, fun N mN => by simp at mN⟩, fun h => (inMLine_iff.mp h).1⟩
    · refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun w => ?_⟩⟩
      · unfold Elixir.Module.Types.Descr.«map_update_static/5»
        simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
          Elixir.Module.Types.Descr.«map_line_empty?/3», run, Lynx.Term.isMember, boolAtom]
      · cases h : denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w
        · rfl
        · obtain ⟨N, mN, -⟩ := init_sound ob.mopsE ob.mdopsE esem.soundS jops (m := n + 4) (by omega) rfl g sl
            (negs := []) (by simp) run w ((sem w).mp h)
          simp at mN
  · have wb : Bdd (MLit B) b := by
      rcases fb with ⟨k, rfl⟩ | wb
      · exact absurd ⟨_, _, _, rfl⟩ three
      · exact wb
    obtain ⟨lines, rl, hl, sl⟩ := dnf_neg_map (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl (m := n + 4)
      (by omega) wb
    have inBd : ∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w := fun w => by
      rw [denMF_bdd wb]; exact sl w
    cases lines with
    | nil =>
      refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun w => ?_⟩⟩
      · unfold Elixir.Module.Types.Descr.«map_update_static/5»
        rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
        · simp [getMapKeys_single, hb, rl, Term.list]
        · simp [getMapKeys_single, hb, rl, Term.list]
        · exact absurd ⟨_, _, _, rfl⟩ three
        · simp [getMapKeys_single, hb, rl, Term.list]
      · cases h : denMF B den b w
        · rfl
        · simpa using (inBd w).mp h
    | cons L rest =>
      have cost := (dnf_neg_map_fcost (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl (m := n + 4) (by omega) wb
        rl).1
      obtain ⟨Y, rY, pY⟩ := put_static_dnfL ob mz obT mono inB subB sub ops cv hn a lp b (L :: rest) hl (by omega)
      obtain ⟨w₀, h₀⟩ := (hl L List.mem_cons_self).2
      refine ⟨_, ?_, Or.inr ⟨Y, rfl, ⟨w₀, (inBd w₀).mpr ⟨L, List.mem_cons_self, h₀⟩⟩, pf inBd pY⟩⟩
      unfold Elixir.Module.Types.Descr.«map_update_static/5»
      rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
      · simpa [getMapKeys_single, hb, rl, Term.list] using rY
      · simpa [getMapKeys_single, hb, rl, Term.list] using rY
      · exact absurd ⟨_, _, _, rfl⟩ three
      · simpa [getMapKeys_single, hb, rl, Term.list] using rY

end

/-! The setup of the put laws: the levels of `group_fold_setup`, whose optimized operations climb at every seen set
(the unions of map fields run their element unions under the seen sets of the walk), and the facts of the optimized
operations for the semantic class above them. -/

theorem group_put_setup {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (ins : List Term) :
    ∃ (Nd L : List Term) (N : Nat), node ∈ Nd ∧ (∀ a ∈ ins, HashD N (· ∈ L) a) ∧
      (∀ d, ∃ K, GPkgL Nd L N d K) ∧ ∀ d M, ∃ (K Kp Kl Kb : Nat) (Fn Ty Tp : Term → Prop) (F : Nat → Term → Prop),
        SPkg Fn Nd Ty nodeExp K ∧ SPkg Fn Nd Tp nodeExp Kp ∧ (∀ {x}, Ty x → Tp x) ∧
        (∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w) ∧ (∀ {x}, MapC Fn Ty x → Tp x) ∧
        (∀ {i a}, F i a → F (i + 1) a) ∧ (∀ i, F i (.atom "term")) ∧ (∀ i, F i (.map [])) ∧
        (∀ {a}, TDA Nd L N d a → F 0 a) ∧ (∀ {i a}, F i a → Ty a) ∧
        (∀ S i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl S) ∧
        (∀ {x}, TDA Nd L N d x → ∀ w, GDen Nd L N d x w ↔ TDen Nd Ty x w) ∧
        OptBase Ty GW (gdw Ty Nd nodeExp) Kb := by
  obtain ⟨k, v, S, A, rfl, env, hn, dis⟩ := recursive_node_spec cn rn
  obtain ⟨L, N, G, hx⟩ := grp_covers (k := k) env hn dis ins
  refine ⟨_, L, N, root_mem, hx, gpkgL_of G, fun d M => ?_⟩
  obtain ⟨C, K, Kl, F, sp, mono, fT, fN, inF, sub, cg, ops⟩ := env_levelsFAC env hn dis G.g G.no d M
  have acov := acov_env (k := k) env hn dis
  have fo := fnOk_FA G.g G.no acov d
  obtain ⟨Kp, sp'⟩ := spkg_FA G.g G.no acov d (C + 1)
  have e : d + 1 + (C + 1) = d + 1 + C + 1 := by omega
  rw [e] at sp'
  have up : ∀ {x}, TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C) x →
      TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C + 1) x :=
    fun h => td_monoNA (Nat.le_succ _) h
  have ob := fo.base sp.gc (fun h => h) (fun h => td_monoNA (by omega) h) sp.tyT
  refine ⟨K, Kp, Kl, _, _, _, _, F, sp, sp', up, fun hx w => gdw_transferFA sp.gc sp'.gc up hx w,
    fun h => Or.inr h, mono, fT, fN, inF, sub, fun S' i hi => ?_, fun hx w => (tda_liftFA G.g G.no sp.gc hx).2 w, ob⟩
  obtain ⟨od, oi, ou⟩ := ops S' i hi
  exact OptAt.mk3 ou oi od

/-! `map_put_key/3` on the static types of a group. -/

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

/-- `map_update_unchecked/4` forcing a constant field at an atom key of a static map type of a group: `:badmap` on
types not only of maps, otherwise a map type over `Ty` of the maps of its map field with the key set as the put
says, once the levels cover the size of the map field. -/
theorem g_update_map {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) (a : String) {v ov : Term} {P : MW GW → Prop}
    (lp : LeafPut Ty (TDen Nd Ty) a v ov P)
    (hM : ∀ b, mapLookup X (.atom "map") = some b → sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 8 ≤ m) :
    ∃ res, Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
        (.tuple #[Term.list [.atom a], .nil, .atom "nil", .nil, .nil])
        (.tuple #[.tuple #[.atom "constant", .tuple #[v, ov]], .atom "force"]) (.atom "false") = .ok res ∧
      ((res = .atom "badmap" ∧ ¬MOnlyT Nd Tp X) ∨
        ∃ Y b, res = .tuple #[.map [], Y, .nil] ∧ MOnlyT Nd Tp X ∧ mapLookup X (.atom "map") = some b ∧
          MField (TDA Nd L N n) b ∧ PutField Ty (TDen Nd Ty) a P b Y) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 8 := ⟨m - 8, by omega⟩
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
  rw [Elixir.Module.Types.Descr.«map_update_unchecked/4».eq_def]
  simp only [Erlang.maps.«take/2», sD]
  have bad : ∀ r, Lynx.Dispatcher.pure (D (k + 8))
      (.function false "Elixir.Module.Types.Descr" "-map_update_unchecked/4-fun-0-" 1 #[]) #[r] =
        Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1» r := fun r => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_update_unchecked/4-fun-0-/1».pure]
  cases hb : mapLookup X (.atom "map") with
  | none =>
    refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun ⟨h₁, w, hw⟩ => ?_⟩⟩
    · simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Lynx.Except.andAlso,
        bad, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»]
    · have hn := h₁ w hw
      rw [TDen, gdw_map_iff sp'.gc, hn, hb, dn_none] at hw
      cases hw
  | some b =>
    have fb : MField (TDA Nd L N n) b := fieldC_map (sX.fields "map" b hb)
    have hR : TDA Nd L N (n + 1) (.map (rmM X)) := tda_map (descrC_rmM sX) (hashD_rmM (tda_hashD hX))
    have rE := g_empty1T sp' (up (sub (inF hR))) (m := k + 8) (by omega)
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
    have mo : Elixir.Module.Types.Descr.«map_only?/1» (D (k + 8)) (.map X) =
        .ok (boolAtom (bp (∀ w, ¬TDen Nd Tp (.map (rmM X)) w))) := by
      simp only [Elixir.Module.Types.Descr.«map_only?/1», Erlang.maps.«remove/2», Lynx.Except.ok_bind,
        equalExact_eq_decide]
      exact rE
    by_cases restE : ∀ w, ¬TDen Nd Tp (.map (rmM X)) w
    · rw [bp_true.mpr restE] at mo
      obtain ⟨res, run, ⟨rfl, emp⟩ | ⟨Y, rfl, ⟨w₀, hw₀⟩, pY⟩⟩ := put_update_staticL ob' mz obT' mono inB subB sub ops' cv
        esem jops jsem (n := k + 4) (by omega) a lp hb fb (hM b hb)
      · refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun h => ?_⟩⟩
        · simp [key, mo, run, Lynx.Except.andAlso, bad, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1»]
        · obtain ⟨-, w, hw⟩ := only.mp h
          rw [emp w] at hw; cases hw
      · refine ⟨_, ?_, Or.inr ⟨Y, b, rfl, only.mpr ⟨restE, w₀, hw₀⟩, rfl, fb, pY⟩⟩
        simp [key, mo, run, Lynx.Except.andAlso, Lynx.Term.isMember]
    · rw [bp_false.mpr restE] at mo
      refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun h => restE (only.mp h).1⟩⟩
      simp [key, mo, Lynx.Except.andAlso, bad, Elixir.Module.Types.Descr.«-map_update_unchecked/4-fun-0-/1», boolAtom]

/-- `map_put_key/3` on a static map type of a group and a static value: `:badmap` on types not only of maps,
otherwise a map type over `Ty` of the maps of its map field with the key set to a value of the type. -/
theorem g_put_map {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) (a : String) {v : Term} (hv : Ty v)
    (sv : v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (hM : ∀ b, mapLookup X (.atom "map") = some b → sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + Kb + 8 ≤ m) :
    ∃ res, Elixir.Module.Types.Descr.«map_put_key/3» (D m) (.map X) (.atom a) v = .ok res ∧
      ((res = .atom "badmap" ∧ ¬MOnlyT Nd Tp X) ∨
        ∃ Y b, res = .tuple #[.atom "ok", Y] ∧ MOnlyT Nd Tp X ∧ mapLookup X (.atom "map") = some b ∧
          MField (TDA Nd L N n) b ∧ PutField Ty (TDen Nd Ty) a (PutAt (TDen Nd Ty) v a) b Y) := by
  have shared : Elixir.Module.Types.Descr.«map_put_key/3» (D m) (.map X) (.atom a) v =
      (do
        let r ← Elixir.Module.Types.Descr.«map_update_unchecked/4» (D m) (.map X)
          (.tuple #[Term.list [.atom a], .nil, .atom "nil", .nil, .nil])
          (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], .atom "force"]) (.atom "false")
        match r with
        | .tuple ⟨[_, d, _]⟩ => pure (.tuple #[.atom "ok", d])
        | .tuple ⟨[.atom "error", _]⟩ => pure (.tuple #[.atom "ok", .map []])
        | .atom "badmap" => pure (.atom "badmap")
        | x => .error (.error (.tuple #[.atom "case_clause", x]))) := by
    unfold Elixir.Module.Types.Descr.«map_put_key/3» Elixir.Module.Types.Descr.«map_put_shared/3»
    rcases sv with rfl | ⟨Z, rfl, sZ⟩
    · simp [Term.list]
      rfl
    · simp [getMapKeys_single, sZ, Term.list]
      rfl
  obtain ⟨res, run, ⟨rfl, h⟩ | ⟨Y, b, rfl, h⟩⟩ :=
    g_update_map pl sp sp' up tr mapC mono inF sub ops lift obT hX sD a (leafPut_putO obT a hv) hM hm
  · exact ⟨_, by rw [shared, run]; rfl, Or.inl ⟨rfl, h⟩⟩
  · exact ⟨_, by rw [shared, run]; rfl, Or.inr ⟨Y, b, rfl, h⟩⟩

end

/-! The laws of `map_put_key/3`, for any recursive node. -/

/-- The levels a put into a map type climbs are bounded by the size of its map field. -/
theorem put_bound (X : List (Term × Term)) :
    ∃ M, ∀ b, mapLookup X (.atom "map") = some b → sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 ≤ M := by
  cases mapLookup X (.atom "map") with
  | none => exact ⟨0, fun b h => by cases h⟩
  | some b => exact ⟨_, fun b' h => by obtain rfl := Option.some.inj h; exact Nat.le_refl _⟩

/-- The top map type holds the maps. -/
theorem tden_mapTop {Fn : Term → Prop} {Nd : List Term} {Tp : Term → Prop} {K : Nat}
    (gc : GClass Fn Nd Tp nodeExp K) (w : GW) :
    TDen Nd Tp gMapTop w ↔ (gptW Tp Nd nodeExp w).1.1 = "map" := by
  rw [TDen, gdw_map_iff gc]
  by_cases h : (gptW Tp Nd nodeExp w).1.1 = "map"
  · simp [mapLookup, h, dn_map, denO_top]
  · simp [mapLookup, h, dn_none]

/-- On a static type with arrows of a group, `map_put_key/3` gives `:badmap` exactly when the type is not a non-empty
type of maps. -/
theorem g_put_badmap {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map value : Term} (ct : Canonical map) (cv : Canonical value)
    (h : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (a : String) :
    ∃ B, ∀ m, B ≤ m → ∃ (res : Term) (sT eE : Bool),
      Elixir.Module.Types.Descr.«map_put_key/3» (D m) map (.atom a) value = .ok res ∧
      Elixir.Module.Types.Descr.«subtype?/2» (D m) map gMapTop = .ok (boolAtom sT) ∧
      Elixir.Module.Types.Descr.«empty?/1» (D m) map = .ok (boolAtom eE) ∧
      ((res = .atom "badmap" ∧ ¬(sT = Bool.true ∧ eE = Bool.false)) ∨
        (∃ Y, res = .tuple #[.atom "ok", Y]) ∧ sT = Bool.true ∧ eE = Bool.false) := by
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_put_setup cn rn [map, value]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt (n + 1) h ct (hx _ (by simp))
  obtain ⟨tV, sv⟩ := arrows_static_tda cn mt n hv cv (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  obtain ⟨M, hM⟩ := put_bound (match map with | .map X => X | _ => [])
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift, obT⟩ :=
    lev (n + 1 + 1) M
  have tTop : Tp gMapTop := mapC ⟨_, rfl, descrC_single_map (Or.inl ⟨_, rfl⟩)⟩
  have tyV : Ty value := sub (inF (tda_mono (Nat.le_succ _) tV))
  rcases st with rfl | ⟨X, rfl, sD⟩
  · refine ⟨Kp + K, fun m hm => ⟨_, Bool.false, Bool.false, ?_, ?_, ?_, Or.inl ⟨rfl, by simp⟩⟩⟩
    · simp [Elixir.Module.Types.Descr.«map_put_key/3»]
    · rw [sub2_eq, g_sub3T sp' (up sp.gc.ops.term) tTop (by omega), bp_false.mpr fun hs => ?_]
      have := (tden_mapTop sp'.gc _).mp (hs ⟨.atm .nil, wf_atm _⟩ ((tyBase sp'.gc).den_term _))
      rw [gptW_atm] at this
      simp at this
    · rw [g_empty1T sp sp.gc.ops.term (by omega),
        bp_false.mpr fun h => h ⟨.atm .nil, wf_atm _⟩ ((tyBase sp.gc).den_term _)]
  have tyX : Ty (.map X) := sub (inF tT)
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 8, fun m hm => ?_⟩
  obtain ⟨res, run, hres⟩ := g_put_map pl sp sp' up tr mapC mono inF sub ops lift obT tT sD a tyV sv
    (by simpa using hM) hm
  refine ⟨res, bp (TSub Nd Tp (.map X) gMapTop), bp (∀ w, ¬TDen Nd Ty (.map X) w), run, ?_, ?_, ?_⟩
  · rw [sub2_eq, g_sub3T sp' (up tyX) tTop (by omega)]
  · exact g_empty1T sp tyX (by omega)
  have only : MOnlyT Nd Tp X ↔ TSub Nd Tp (.map X) gMapTop ∧ ¬∀ w, ¬TDen Nd Ty (.map X) w := by
    constructor
    · rintro ⟨h₁, w, hw⟩
      exact ⟨fun w hw => (tden_mapTop sp'.gc w).mpr (h₁ w hw), fun h => h w ((tr tyX w).mpr hw)⟩
    · rintro ⟨h₁, h₂⟩
      obtain ⟨w, hw⟩ := Classical.not_forall_not.mp h₂
      exact ⟨fun w hw => (tden_mapTop sp'.gc w).mp (h₁ w hw), w, (tr tyX w).mp hw⟩
  rcases hres with ⟨rfl, nonly⟩ | ⟨Y, b, rfl, only', -⟩
  · refine Or.inl ⟨rfl, fun ⟨h₁, h₂⟩ => nonly (only.mpr ⟨bp_true.mp h₁, ?_⟩)⟩
    intro h
    rw [bp_true.mpr h] at h₂
    cases h₂
  · obtain ⟨h₁, h₂⟩ := only.mp only'
    exact Or.inr ⟨⟨Y, rfl⟩, bp_true.mpr h₁, bp_false.mpr h₂⟩

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty Tp : Term → Prop} {K Kp : Nat}
  (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x)
include sp sp' up tr mapC

omit sp' tr in
/-- The result of a put is a type of the class one up. -/
theorem putField_tp {a : String} {P : MW GW → Prop} {b Y : Term} (h : PutField Ty (TDen Nd Ty) a P b Y) : Tp Y := by
  obtain ⟨r, fr, rfl | ⟨rfl, -⟩, -⟩ := h
  · exact mapC ⟨_, rfl, descrC_single_map fr⟩
  · exact up sp.gc.ops.none

omit mapC in
/-- The values of the result of a put, in the class one up, are the maps over `Ty` its map field holds. -/
theorem putField_den {a : String} {P : MW GW → Prop} {b Y : Term} (h : PutField Ty (TDen Nd Ty) a P b Y) (w : GW) :
    TDen Nd Tp Y w → ∃ w' : MW GW, (∀ x, MField Ty x →
      dn "map" (some x) (gptW Tp Nd nodeExp w).1.2 = denMF Ty (TDen Nd Ty) x w') ∧
      P w' ∧ ∃ o, denMF Ty (TDen Nd Ty) b (setK a o w') = Bool.true := by
  intro hw
  obtain ⟨r, fr, rfl | ⟨rfl, -⟩, sr⟩ := h
  · obtain ⟨hn, hd⟩ := (single_gdw sp'.gc w).mp hw
    obtain ⟨w', hw'⟩ := pt_up sp' up tr (E := Ty) id sp.gc.ops.none (show Kp + 3 ≤ K + Kp + 3 by omega)
      (sp.gc.ops.mono (by omega)) ((⟨sp.gc.diff⟩ : ElemDiff Ty K).mono (by omega)) hn
    rw [hw' r fr] at hd
    exact ⟨w', hw', (sr w').mp hd⟩
  · rw [TDen, gdw_map_iff sp'.gc] at hw
    simp [mapLookup, dn_none] at hw

omit sp up tr mapC in
/-- The maps over `Ty` a map field holds are in the result of a put whose field holds them. -/
theorem putField_mem {a : String} {P : MW GW → Prop} {b Y : Term} (h : PutField Ty (TDen Nd Ty) a P b Y) {w : GW}
    {w' : MW GW} (hn : (gptW Tp Nd nodeExp w).1.1 = "map")
    (hw' : ∀ x, MField Ty x → dn "map" (some x) (gptW Tp Nd nodeExp w).1.2 = denMF Ty (TDen Nd Ty) x w')
    (hp : P w') (ho : ∃ o, denMF Ty (TDen Nd Ty) b (setK a o w') = Bool.true) : TDen Nd Tp Y w := by
  obtain ⟨r, fr, rfl | ⟨rfl, emp⟩, sr⟩ := h
  · refine (single_gdw sp'.gc w).mpr ⟨hn, ?_⟩
    rw [hw' r fr]
    exact (sr w').mpr ⟨hp, ho⟩
  · have := (sr w').mpr ⟨hp, ho⟩
    rw [emp w'] at this
    cases this

omit mapC in
/-- Map types of a subtype hold, over `Ty`, maps of the map field of the supertype. -/
theorem mfield_sub_of {X X' : List (Term × Term)} {b b' : Term} (hb : mapLookup X (.atom "map") = some b)
    (hb' : mapLookup X' (.atom "map") = some b') (fb : MField Ty b) (fb' : MField Ty b')
    (sub : TSub Nd Tp (.map X) (.map X')) (w : MW GW) (hw : denMF Ty (TDen Nd Ty) b w = Bool.true) :
    denMF Ty (TDen Nd Ty) b' w = Bool.true := by
  obtain ⟨fs, hfs⟩ := fin_up sp' up tr (E := Ty) id sp.gc.ops.none (show Kp + 3 ≤ K + Kp + 3 by omega)
    (sp.gc.ops.mono (by omega)) ((⟨sp.gc.diff⟩ : ElemDiff Ty K).mono (by omega)) w [b, b']
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)
  have hn : (gptW Tp Nd nodeExp (gwMp fs)).1.1 = "map" := by rw [gptW_mp]
  have inX : TDen Nd Tp (.map X) (gwMp fs) := by
    rw [TDen, gdw_map_iff sp'.gc, hn, hb, hfs b (by simp)]
    exact hw
  have := sub _ inX
  rw [TDen, gdw_map_iff sp'.gc, hn, hb', hfs b' (by simp)] at this
  exact this

end

/-- The fields of a map type, none for other terms. -/
def gMapsOf : Term → List (Term × Term)
  | .map X => X
  | _ => []

/-- Putting values of a subtype into maps of a subtype gives a subtype, for static types with arrows of a group. -/
theorem g_put_subtype {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {left right small large : Term} (cl : Canonical left) (cr : Canonical right) (cs : Canonical small)
    (cg : Canonical large)
    (hl : «arrows_static?/2» left (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hr : «arrows_static?/2» right (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hs : «arrows_static?/2» small (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hg : «arrows_static?/2» large (.tuple #[.integer n, node]) = .ok (.atom "true")) (a : String) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«subtype?/2» (D m) left right = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) small large = .ok (.atom "true") →
      ∃ resL resR, Elixir.Module.Types.Descr.«map_put_key/3» (D m) left (.atom a) small = .ok resL ∧
        Elixir.Module.Types.Descr.«map_put_key/3» (D m) right (.atom a) large = .ok resR ∧
        (resL = .atom "badmap" ∨ resR = .atom "badmap" ∨ ∃ YL YR, resL = .tuple #[.atom "ok", YL] ∧
          resR = .tuple #[.atom "ok", YR] ∧
          Elixir.Module.Types.Descr.«subtype?/2» (D m) YL YR = .ok (.atom "true")) := by
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_put_setup cn rn [left, right, small, large]
  obtain ⟨tL, stL⟩ := arrows_static_tda cn mt (n + 1) hl cl (hx _ (by simp))
  obtain ⟨tR, stR⟩ := arrows_static_tda cn mt (n + 1) hr cr (hx _ (by simp))
  obtain ⟨tS, svS⟩ := arrows_static_tda cn mt n hs cs (hx _ (by simp))
  obtain ⟨tG, svG⟩ := arrows_static_tda cn mt n hg cg (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  obtain ⟨ML, hML⟩ := put_bound (gMapsOf left)
  obtain ⟨MR, hMR⟩ := put_bound (gMapsOf right)
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift, obT⟩ :=
    lev (n + 1 + 1) (ML + MR)
  have tyS : Ty small := sub (inF (tda_mono (Nat.le_succ _) tS))
  have tyG : Ty large := sub (inF (tda_mono (Nat.le_succ _) tG))
  -- The puts run on both maps.
  have runs : ∀ {mp v : Term} {Mx : Nat}, TDA Nd L N (n + 1 + 1) mp →
      (mp = .atom "term" ∨ ∃ X, mp = .map X ∧ mapLookup X (.atom "dynamic") = none) → Ty v →
      (v = .atom "term" ∨ ∃ Z, v = .map Z ∧ mapLookup Z (.atom "dynamic") = none) →
      (∀ b, mapLookup (gMapsOf mp) (.atom "map") = some b →
        sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) + 2 ≤ Mx) → Mx ≤ ML + MR →
      ∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kb + 8 ≤ m →
      ∃ res, Elixir.Module.Types.Descr.«map_put_key/3» (D m) mp (.atom a) v = .ok res ∧
        (res = .atom "badmap" ∨ ∃ X Y b, mp = .map X ∧ res = .tuple #[.atom "ok", Y] ∧
          mapLookup X (.atom "map") = some b ∧ MField (TDA Nd L N (n + 1)) b ∧
          PutField Ty (TDen Nd Ty) a (PutAt (TDen Nd Ty) v a) b Y) := by
    intro mp v Mx tm st tv sv hM le m hm
    rcases st with rfl | ⟨X, rfl, sD⟩
    · exact ⟨_, by simp [Elixir.Module.Types.Descr.«map_put_key/3»], Or.inl rfl⟩
    obtain ⟨res, run, ⟨rfl, -⟩ | ⟨Y, b, rfl, -, hb, fb, pY⟩⟩ := g_put_map pl sp sp' up tr mapC mono inF sub
      (M := ML + MR) (fun S i hi => ops S i hi) lift obT tm sD a tv sv
      (fun b hb => by have := hM b (by simpa [gMapsOf] using hb); omega) hm
    · exact ⟨_, run, Or.inl rfl⟩
    · exact ⟨_, run, Or.inr ⟨X, Y, b, rfl, rfl, hb, fb, pY⟩⟩
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 8, fun m hm hLR hSG => ?_⟩
  obtain ⟨resL, runL, rfl | ⟨XL, YL, bL, rfl, rfl, hbL, fbL, pL⟩⟩ :=
    runs tL stL tyS svS hML (by omega) m hm
  · obtain ⟨resR, runR, -⟩ := runs tR stR tyG svG hMR (by omega) m hm
    exact ⟨_, _, runL, runR, Or.inl rfl⟩
  obtain ⟨resR, runR, rfl | ⟨XR, YR, bR, rfl, rfl, hbR, fbR, pR⟩⟩ :=
    runs tR stR tyG svG hMR (by omega) m hm
  · exact ⟨_, _, runL, runR, Or.inr (Or.inl rfl)⟩
  refine ⟨_, _, runL, runR, Or.inr (Or.inr ⟨YL, YR, rfl, rfl, ?_⟩)⟩
  have tyL : Ty (.map XL) := sub (inF tL)
  have tyR : Ty (.map XR) := sub (inF tR)
  rw [sub2_eq, g_sub3T sp' (up tyL) (up tyR) (by omega)] at hLR
  have subM := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hLR))
  rw [sub2_eq, g_sub3T sp tyS tyG (by omega)] at hSG
  have subV := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hSG))
  have subB : ∀ {x}, TDA Nd L N (n + 1) x → Ty x := fun h => sub (inF (tda_mono (Nat.le_succ _) h))
  have fbLT : MField Ty bL := OField.mono (ok := MLit (TDA Nd L N (n + 1)))
    (fun _ h => MLit.mono (E := TDA Nd L N (n + 1)) (E' := Ty) (fun _ h => subB h) h) fbL
  have fbRT : MField Ty bR := OField.mono (ok := MLit (TDA Nd L N (n + 1)))
    (fun _ h => MLit.mono (E := TDA Nd L N (n + 1)) (E' := Ty) (fun _ h => subB h) h) fbR
  have incl : TSub Nd Tp YL YR := fun w hw => by
    obtain ⟨w', hw', ⟨x, wx, hx⟩, o, ho⟩ := putField_den sp sp' up tr pL w hw
    have hn : (gptW Tp Nd nodeExp w).1.1 = "map" := by
      obtain ⟨r, -, e, -⟩ := pL
      rcases e with rfl | ⟨rfl, -⟩
      · exact ((single_gdw sp'.gc w).mp hw).1
      · rw [TDen, gdw_map_iff sp'.gc] at hw
        simp [mapLookup, dn_none] at hw
    exact putField_mem sp' pR hn hw' ⟨x, wx, subV x hx⟩
      ⟨o, mfield_sub_of sp sp' up tr hbL hbR fbLT fbRT subM _ ho⟩
  rw [sub2_eq, g_sub3T sp' (putField_tp sp up mapC pL) (putField_tp sp up mapC pR) (by omega), bp_true.mpr incl]
  rfl

/-- The maps of a static type with arrows of a group whose key already holds a value of the type are maps of the put
of the type at the key. -/
theorem g_put_hold {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map value : Term} (ct : Canonical map) (cv : Canonical value)
    (h : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (a : String) :
    ∃ B, ∀ m, B ≤ m → ∃ res, Elixir.Module.Types.Descr.«map_put_key/3» (D m) map (.atom a) value = .ok res ∧
      (res = .atom "badmap" ∨ ∃ Y O c, res = .tuple #[.atom "ok", Y] ∧
        Elixir.Module.Types.Descr.«open_map/1» (D m) (Term.list [.tuple #[.atom a, .tuple #[value, .atom "false"]]]) =
          .ok O ∧
        Elixir.Module.Types.Descr.«opt_intersection/2» (D m) map O = .ok c ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) c Y = .ok (.atom "true")) := by
  -- The open map of the value, fixed at every call depth.
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, -⟩ := recursive_group_pkgL cn rn [value]
  have sv₀ := (arrows_static_tda cn mt₀ n hv cv (hx₀ _ (by simp))).2
  obtain ⟨k, rom, keyk⟩ := open_map_runU a (show Static value from sv₀.imp id Or.inl)
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_put_setup cn rn
    [map, value, .map [(.atom "map", .tuple #[.integer k, .atom "open", fieldsTerm [(.atom a, .tuple #[value, .atom "false"])]])]]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt (n + 1) h ct (hx _ (by simp))
  obtain ⟨tV, sv⟩ := arrows_static_tda cn mt n hv cv (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  obtain ⟨M, hM⟩ := put_bound (gMapsOf map)
  obtain ⟨K, Kp, Kl, Kb, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift, obT⟩ :=
    lev (n + 1 + 1) (M + 1)
  rcases st with rfl | ⟨X, rfl, sD⟩
  · exact ⟨0, fun m _ => ⟨_, by simp [Elixir.Module.Types.Descr.«map_put_key/3»], Or.inl rfl⟩⟩
  have slV := fieldsV_req1 (a := a) tV
  have tO : TDA Nd L N (n + 1 + 1)
      (.map [(.atom "map", .tuple #[.integer k, .atom "open", fieldsTerm [(.atom a, .tuple #[value, .atom "false"])]])]) :=
    tda_map (descrC_single_map (Fn := FunA (TDA Nd L N (n + 1))) (mleaf_field (Or.inl rfl) slV keyk)) (hx _ (by simp))
  have tyV : Ty value := sub (inF (tda_mono (Nat.le_succ _) tV))
  have tyX : Ty (.map X) := sub (inF tT)
  have tyO := sub (inF tO)
  obtain ⟨c, hc, rc, sc⟩ := (ops [] 0 (by omega)).opt_interU (inF tT) (inF tO)
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kb + 8, fun m hm => ?_⟩
  obtain ⟨res, run, ⟨rfl, -⟩ | ⟨Y, b, rfl, -, hb, fb, pY⟩⟩ := g_put_map pl sp sp' up tr mapC mono inF sub
    (M := M + 1) (fun S i hi => ops S i hi) lift obT tT sD a tyV sv
    (fun b hb => by have := hM b (by simpa [gMapsOf] using hb); omega) hm
  · exact ⟨_, run, Or.inl rfl⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have rI : Elixir.Module.Types.Descr.«opt_intersection/2» (D (m' + 1)) (.map X)
      (.map [(.atom "map", .tuple #[.integer k, .atom "open", fieldsTerm [(.atom a, .tuple #[value, .atom "false"])]])]) =
        .ok c := by
    simpa [Elixir.Module.Types.Descr.«opt_intersection/2»] using rc (m' + 1) (by omega)
  refine ⟨_, run, Or.inr ⟨Y, _, c, rfl, rom m', rI, ?_⟩⟩
  have subB : ∀ {x}, TDA Nd L N (n + 1) x → Ty x := fun h => sub (inF (tda_mono (Nat.le_succ _) h))
  have fbT : MField Ty b := OField.mono (ok := MLit (TDA Nd L N (n + 1)))
    (fun _ h => MLit.mono (E := TDA Nd L N (n + 1)) (E' := Ty) (fun _ h => subB h) h) fb
  have slT := fieldsV_req1 (a := a) tyV
  have flf := mleaf_field (Or.inl rfl) slT keyk
  have incl : TSub Nd Tp c Y := by
    intro w hw
    obtain ⟨hX, hO⟩ := (sc w).mp ((tr (sub hc) w).mpr hw)
    have hX := (tr tyX w).mp hX
    have hO := (tr tyO w).mp hO
    obtain ⟨hn, hd⟩ := (single_gdw sp'.gc w).mp hO
    obtain ⟨w', hw'⟩ := pt_up sp' up tr (E := Ty) id sp.gc.ops.none (show Kp + 3 ≤ K + Kp + 3 by omega)
      (sp.gc.ops.mono (by omega)) ((⟨sp.gc.diff⟩ : ElemDiff Ty K).mono (by omega)) hn
    rw [hw' _ flf, denMF_lit sp.gc (Or.inl rfl) slT keyk, msem_req1] at hd
    obtain ⟨x, wx, hxv⟩ := hd
    rw [TDen, gdw_map_iff sp'.gc, hn, hb, hw' b fbT] at hX
    have e : setK a (w' (.atom a)) w' = w' := by
      funext q; by_cases hq : q = .atom a <;> simp [setK, hq]
    exact putField_mem sp' pY hn hw' ⟨x, wx, hxv⟩ ⟨w' (.atom a), by rw [e]; exact hX⟩
  rw [sub2_eq, g_sub3T sp' (up (sub hc)) (putField_tp sp up mapC pY) (by omega), bp_true.mpr incl]
  rfl

end Elixir.STTDescrProofsTest.Nest
