module

public import Erlang.program
public import RecGroupFold

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The map split chain with optimized unions climbing leveled classes: `field_opt_union/3` is the only optimized
operation of `map_dnf_fetch_static/2`; it climbs one level per step. A line climbs at most `lineCost` levels: one for
the union with the whole field, and one per pair `map_remove_negative/3` may split it into. -/

/-- The number of negated literals of a line. -/
def lineNegs : Term → Nat
  | .tuple ⟨[_, _, negs]⟩ => tlen negs
  | _ => 0

theorem fcost_append (A B : List Term) : fcost (A ++ B) = fcost A + fcost B := by
  simp [fcost]

section
variable {F : Nat → Term → Prop} {V : Type} {den : Term → V → Prop}
  (resp : ∀ {i j e e' v}, F i e → F j e' → compare (fuel e e') e e' = .eq → den e' v → den e v)
include resp

/-- Fields of levels that compare equal allow the same values. -/
theorem fieldSem_cmpL {i i' : Nat} {t t' : Term} {o o' : Bool} (ht : F i t) (ht' : F i' t')
    (h : Term.compare (Term.fuel (.tuple #[t, boolAtom o]) (.tuple #[t', boolAtom o'])) (.tuple #[t, boolAtom o])
      (.tuple #[t', boolAtom o']) = .eq) (x : Option V) :
    FieldSem den (.tuple #[t, boolAtom o]) x ↔ FieldSem den (.tuple #[t', boolAtom o']) x := by
  rw [compare_tuple] at h
  simp only [Ordering.then_eq_eq] at h
  have h2 := h.2
  simp only [List.compareLex_cons_cons, Ordering.then_eq_eq] at h2
  obtain ⟨et, eo, -⟩ := h2
  have oo : o = o' := by
    cases o <;> cases o' <;> first | rfl | (exfalso; simp [boolAtom] at eo)
  subst oo
  rw [fieldSem_mk, fieldSem_mk]
  constructor
  · rintro (h | ⟨y, rfl, hy⟩)
    · exact Or.inl h
    · exact Or.inr ⟨y, rfl, resp ht' ht (Lynx.Term.compare_eq_symm et) hy⟩
  · rintro (h | ⟨y, rfl, hy⟩)
    · exact Or.inl h
    · exact Or.inr ⟨y, rfl, resp ht ht' et hy⟩

end

section
variable {F : Nat → Term → Prop} (mono : ∀ {i a}, F i a → F (i + 1) a)
include mono

theorem fv_lvl {i j : Nat} {f : Term} (le : i ≤ j) (h : FieldValue (F i) f) : FieldValue (F j) f :=
  let ⟨t, o, e, ht⟩ := h; ⟨t, o, e, lvl_le mono le ht⟩

end

section
variable {B : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4))
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a)
  (ops : ∀ i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K [])
  (resp : ∀ {i j e e' v}, F i e → F j e' → compare (fuel e e') e e' = .eq → den e' v → den e v)
include ob mz mono inB ops resp

omit ob mz resp in
/-- The final fold of `map_split_key_line/5` unites the fields of the pairs into the accumulated field, one level per
pair. -/
theorem munion_fieldsL {n : Nat} (hn : K ≤ n) (Q : List Term)
    (hQ : ∀ p ∈ Q, ∃ f b, p = .tuple #[f, b] ∧ FieldValue B f) {acc : Term} {j : Nat} (ha : FieldValue (F j) acc)
    (hj : j + Q.length ≤ M) :
    ∃ u, FieldValue (F (j + Q.length)) u ∧ Erlang.lists.«foldl/3» (D (n + 1))
        (.function false "Elixir.Module.Types.Descr" "-map_split_key_line/5-fun-0-" 2 #[]) acc (Term.list Q) = .ok u ∧
      ∀ o, FieldSem den u o ↔ FieldSem den acc o ∨ ∃ p ∈ Q, ∃ f b, p = .tuple #[f, b] ∧ FieldSem den f o := by
  obtain ⟨u, ⟨hu, su⟩, run⟩ := foldl_rel_atB (m := n + 1) "Elixir.Module.Types.Descr" "-map_split_key_line/5-fun-0-" #[]
    (fun pre a => FieldValue (F (j + pre.length)) a ∧ ∀ o, FieldSem den a o ↔ FieldSem den acc o ∨
      ∃ p ∈ pre, ∃ f b, p = .tuple #[f, b] ∧ FieldSem den f o) Q
    (fun pre x a ⟨rst, ex⟩ ⟨ha', sa⟩ => by
      have mx : x ∈ Q := by rw [← ex]; simp
      have len : pre.length + 1 + rst.length = Q.length := by rw [← ex]; simp; omega
      obtain ⟨f, b, rfl, hf⟩ := hQ x mx
      obtain ⟨t₁, o₁, rfl, h₁⟩ := hf
      obtain ⟨t₂, o₂, rfl, h₂⟩ := ha'
      obtain ⟨c, hc, rc, sc⟩ := field_opt_union_valU (den := den) hn rfl rfl
        (lvl_le mono (Nat.zero_le (j + pre.length)) (inB h₁)) h₂ [] (ops (j + pre.length) (by omega))
      refine ⟨.tuple #[c, boolAtom (o₁ || o₂)], ⟨⟨c, _, rfl, by simpa [Nat.add_assoc] using hc⟩, fun o => ?_⟩, ?_⟩
      · rw [sc, sa]
        constructor
        · rintro (h | h | ⟨p, mp, h⟩)
          · exact Or.inr ⟨_, by simp, _, b, rfl, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨p, by simp [mp], h⟩
        · rintro (h | ⟨p, mp, f', b', e, h⟩)
          · exact Or.inr (Or.inl h)
          · simp only [List.mem_append, List.mem_singleton] at mp
            rcases mp with mp | rfl
            · exact Or.inr (Or.inr ⟨p, mp, f', b', e, h⟩)
            · simp only [Term.tuple.injEq] at e
              obtain ⟨rfl, rfl, -⟩ := e
              exact Or.inl h
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-map_split_key_line/5-fun-0-/2».pure]
        simpa [Elixir.Module.Types.Descr.«-map_split_key_line/5-fun-0-/2»] using rc)
    acc ⟨by simpa using ha, fun o => by simp⟩
  exact ⟨u, hu, run, su⟩

/-- The field a line with negations projects to, united with the accumulated one: the values at the key of its pair,
outside the negated pairs; it climbs at most one level per pair the negated pairs may split the line into. -/
theorem mproj_valueL {n : Nat} (hn : K + 4 ≤ n) (P : List Term) (hP : ∀ p ∈ P, MPairOk B p)
    (hPr : ∀ p ∈ P, MRestLit B den p) {field acc : Term} {k : Int} {tag : Term} {l : List (Term × Term)}
    (sl : FieldsV B l) (hr : MField B (.tuple #[.integer k, tag, fieldsTerm l]))
    (sr : ∀ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔ MSem den tag l w)
    (nr : ∃ w, MSem den tag l w) (hv : FieldValue B field) {j : Nat} (ha : FieldValue (F j) acc)
    (hj : j + 2 ^ P.length ≤ M) :
    ∃ full acc', Elixir.Module.Types.Descr.«field_opt_union/3» (D (n + 2)) field acc (.map []) = .ok full ∧
      ((Term.compare (Term.fuel full acc) full acc = .eq ∧ acc' = acc) ∨
        (Term.compare (Term.fuel full acc) full acc ≠ .eq ∧ ∃ s : Bool,
          Elixir.Module.Types.Descr.«map_pair_projection_keeps_full_fst?/2» (D (n + 2)) (Term.list P)
            (.tuple #[.integer k, tag, fieldsTerm l]) = .ok (boolAtom s) ∧
          ((s = Bool.true ∧ acc' = full) ∨ (s = Bool.false ∧ ∃ Q,
            Elixir.Module.Types.Descr.«map_remove_negative/3» (D (n + 2)) (Term.list P) field
              (.tuple #[.integer k, tag, fieldsTerm l]) = .ok (Term.list Q) ∧
            Erlang.lists.«foldl/3» (D (n + 2)) (.function false "Elixir.Module.Types.Descr" "-map_split_key_line/5-fun-0-" 2 #[])
              acc (Term.list Q) = .ok acc')))) ∧
      FieldValue (F (j + 2 ^ P.length)) acc' ∧
      ∀ o, FieldSem den acc' o ↔ FieldSem den acc o ∨
        ∃ w, FieldSem den field o ∧ denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ∧
          ∀ p ∈ P, ¬MPairIn B den p o w := by
  have one : 1 ≤ 2 ^ P.length := Nat.one_le_two_pow
  have nr' : ∃ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true :=
    let ⟨w, hw⟩ := nr; ⟨w, (sr w).mpr hw⟩
  have hv₀ := hv
  have ha₀ := ha
  obtain ⟨t₁, o₁, rfl, h₁⟩ := hv
  obtain ⟨t₂, o₂, rfl, h₂⟩ := ha
  obtain ⟨c, hc, rc, sc⟩ := field_opt_union_valU (den := den) (m := n + 2) (by omega) rfl rfl
    (lvl_le mono (Nat.zero_le j) (inB h₁)) h₂ [] (ops j (by omega))
  by_cases eq : Term.compare (Term.fuel (.tuple #[c, boolAtom (o₁ || o₂)]) (.tuple #[t₂, boolAtom o₂]))
      (.tuple #[c, boolAtom (o₁ || o₂)]) (.tuple #[t₂, boolAtom o₂]) = .eq
  · refine ⟨_, _, rc, Or.inl ⟨eq, rfl⟩, fv_lvl mono (by omega) ha₀, fun o => ⟨Or.inl, fun h => h.elim id fun ⟨w, hf, _⟩ => ?_⟩⟩
    exact (@fieldSem_cmpL F V den resp (j + 1) j _ _ _ _ hc h₂ eq o).mp ((sc o).mpr (Or.inl hf))
  obtain ⟨s, rs, ss⟩ := mkeeps_full (den := den) ob mz (m := n + 2) (by omega) P hP hPr sl hr sr nr
  cases s
  · obtain ⟨Q, rQ, qQ, -, -, lQ, sQ⟩ := mproject_pairs ob mz hn P hP hv₀ hr nr'
    obtain ⟨u, hu, ru, su⟩ := munion_fieldsL mono inB ops (n := n + 1) (by omega) Q (fun p mp => by
      obtain ⟨f, b, e, hf, -⟩ := qQ p mp
      exact ⟨f, b, e, hf⟩) ha₀ (by omega)
    refine ⟨_, u, rc, Or.inr ⟨eq, Bool.false, rs, Or.inr ⟨rfl, Q, rQ, ru⟩⟩, fv_lvl mono (by omega) hu, fun o => ?_⟩
    rw [su]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨p, mp, f, b, rfl, hy⟩
      obtain ⟨f', b', e, -, -, w, hw⟩ := qQ _ mp
      simp only [Term.tuple.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      exact ⟨w, (sQ o w).mp ⟨_, mp, mpairIn_iff.mpr ⟨hy, hw⟩⟩⟩
    · rintro ⟨w, h⟩
      obtain ⟨p, mp, hp⟩ := (sQ o w).mpr h
      obtain ⟨f, b, rfl, hy, -⟩ := hp
      exact ⟨_, mp, f, b, rfl, hy⟩
  · obtain ⟨w₀, hw₀, out⟩ := ss.mp rfl
    refine ⟨_, _, rc, Or.inr ⟨eq, Bool.true, rs, Or.inl ⟨rfl, rfl⟩⟩, ⟨c, _, rfl, lvl_le mono (by omega) hc⟩, fun o => ?_⟩
    rw [sc, or_comm]
    refine or_congr Iff.rfl ⟨fun hy => ⟨w₀, hy, hw₀, fun p mp hp => ?_⟩, fun ⟨_, hy, _⟩ => hy⟩
    obtain ⟨f, nb, rfl, -, hnb⟩ := hp
    rw [out _ mp f nb rfl] at hnb
    cases hnb

/-- One step of `map_dnf_fetch_static/2`: the field accumulated so far, united with the values at the key of the maps
of a non-empty line, climbing at most `lineCost` levels. -/
theorem mline_stepL {n : Nat} (hn : K + 4 ≤ n) (a : String) {L : Term} (hL : MLine B L)
    (ne : ∃ w, InMLine den L w) {acc : Term} {j : Nat} (ha : FieldValue (F j) acc) (hj : j + lineCost L ≤ M) :
    ∃ acc', (D (n + 3)).pure (.function false "Elixir.Module.Types.Descr" "-map_dnf_fetch_static/2-fun-0-" 2 #[.atom a])
        #[L, acc] = .ok acc' ∧ FieldValue (F (j + lineCost L)) acc' ∧
      ∀ o, FieldSem den acc' o ↔ FieldSem den acc o ∨ LongM den L a o := by
  obtain ⟨tag, l, negs, rfl, g, sl, lits⟩ := hL
  rw [lineCost_eq] at hj ⊢
  obtain ⟨w₀, hw₀⟩ := ne
  obtain ⟨hm₀, hn₀⟩ := inMLine_iff.mp hw₀
  obtain ⟨k, run, ⟨f, b, ef', hf, hb⟩, rest, sem⟩ := pop_pair (den := den) ob g sl a
  simp only [Term.tuple.injEq] at ef'
  obtain ⟨rfl, rfl, -⟩ := ef'
  have split₀ := (msem_at ob g l a w₀).mp hm₀
  rw [Erlang.program.«Elixir.Module.Types.Descr:-map_dnf_fetch_static/2-fun-0-/2».pure]
  by_cases nn : negs = []
  · subst nn
    obtain ⟨t₁, o₁, e₁, h₁⟩ := hf
    obtain ⟨t₂, o₂, e₂, h₂⟩ := ha
    obtain ⟨c, hc, rc, sc⟩ := field_opt_union_valU (den := den) (m := n + 2) (by omega) e₁ e₂
      (lvl_le mono (Nat.zero_le j) (inB h₁)) h₂ [] (ops j (by simp at hj; omega))
    refine ⟨.tuple #[c, boolAtom (o₁ || o₂)], ?_, ⟨c, _, rfl, lvl_le mono (by simp) hc⟩, fun o => ?_⟩
    · simp [Elixir.Module.Types.Descr.«-map_dnf_fetch_static/2-fun-0-/3»,
        Elixir.Module.Types.Descr.«map_split_key_line/5», run, rc]
    · rw [sc, or_comm]
      refine or_congr Iff.rfl ⟨fun ho => long_of_rest ob a g (P := []) (by simp) (fun w => by simp) ho split₀.2
        (by simp), ?_⟩
      rintro ⟨w, hw, rfl⟩
      exact ((msem_at ob g l a w).mp (inMLine_iff.mp hw).1).1
  · have nnil : Term.list negs ≠ .nil := by cases negs <;> simp_all [Term.list]
    obtain ⟨r, rr, ⟨rfl, N, mN, hN⟩ | ⟨P, rfl, hP, lP, sP⟩⟩ := msplit_negs (den := den) ob a negs lits []
    · refine ⟨acc, ?_, fv_lvl mono (Nat.le_add_right _ _) ha, fun o => ⟨fun h => Or.inl h, fun h => h.elim id fun ⟨w, hw, _⟩ =>
        absurd (hN w) ((inMLine_iff.mp hw).2 N mN)⟩⟩
      simp only [Elixir.Module.Types.Descr.«-map_dnf_fetch_static/2-fun-0-/3»]
      rw [Elixir.Module.Types.Descr.«map_split_key_line/5».eq_def]
      split
      · exact absurd ‹_› nnil
      · simp [run, Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr]
    simp only [List.append_nil] at rr
    have restNe : ∃ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm (eraseKey a l)]) w = Bool.true :=
      ⟨_, (rest _).mpr split₀.2⟩
    have hPr : ∀ p ∈ P, MRestLit B den p := fun p mp => by
      obtain ⟨-, f, k, ntag, nl, rfl, -, snl, -, rest⟩ := hP p mp
      exact ⟨f, k, ntag, nl, rfl, snl, rest⟩
    obtain ⟨full, acc', rfull, hrun, hacc, sacc⟩ := mproj_valueL ob mz mono inB ops resp hn P (fun p mp => (hP p mp).1)
      hPr (fieldsV_eraseKey (a := a) sl) hb rest ⟨_, split₀.2⟩ hf ha (j := j) (by rw [lP]; omega)
    refine ⟨acc', ?_, fv_lvl mono (by rw [lP]; omega) hacc, fun o => ?_⟩
    · simp only [Elixir.Module.Types.Descr.«-map_dnf_fetch_static/2-fun-0-/3»]
      rw [Elixir.Module.Types.Descr.«map_split_key_line/5».eq_def]
      split
      · exact absurd ‹_› nnil
      · rcases hrun with ⟨eq, rfl⟩ | ⟨ne, s, rk, ⟨rfl, rfl⟩ | ⟨rfl, Q, rQ, rf⟩⟩
        · cases P with
          | nil => simp [run, Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr, rfull,
              Erlang.erlang.«==/2», eq, Term.list]
          | cons p P => simp [run, Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr, rfull,
              Erlang.erlang.«==/2», eq, Term.list]
        · cases P with
          | nil => simp [run, Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr, rfull,
              Erlang.erlang.«==/2», ne, rk, boolAtom, Term.list, Erlang.erlang.«/=/2», Lynx.Except.andAlso]
          | cons p P => simp [run, Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr, rfull,
              Erlang.erlang.«==/2», ne, rk, boolAtom, Term.list, Erlang.erlang.«/=/2», Lynx.Except.andAlso]
        · cases P with
          | nil => simp [run, Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr, rfull,
              Erlang.erlang.«==/2», ne, rk, rQ, rf, boolAtom, Term.list, Erlang.erlang.«/=/2», Lynx.Except.andAlso]
          | cons p P => simp [run, Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr, rfull,
              Erlang.erlang.«==/2», ne, rk, rQ, rf, boolAtom, Term.list, Erlang.erlang.«/=/2», Lynx.Except.andAlso]
    · rw [sacc]
      refine or_congr Iff.rfl ⟨fun ⟨w', hf', hr', out⟩ => long_of_rest ob a g hP sP hf' ((rest w').mp hr') out, ?_⟩
      rintro ⟨w, hw, rfl⟩
      obtain ⟨hmw, hnw⟩ := inMLine_iff.mp hw
      obtain ⟨hfw, hrw⟩ := (msem_at ob g l a w).mp hmw
      exact ⟨eraseK a w, hfw, (rest _).mpr hrw, fun p mp hp => by
        obtain ⟨N, mN, hN⟩ := (sP w).mpr ⟨p, mp, hp⟩
        exact hnw N mN hN⟩

/-- `map_dnf_fetch_static/2` unites the values at a key of the maps of non-empty lines, climbing at most `fcost`
levels. -/
theorem mdnf_fetchL {n : Nat} (hn : K + 4 ≤ n) (a : String) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hM : fcost lines ≤ M) :
    ∃ Fv, Elixir.Module.Types.Descr.«map_dnf_fetch_static/2» (D (n + 3)) (Term.list lines) (.atom a) = .ok Fv ∧
      FieldValue (F (fcost lines)) Fv ∧ ∀ o, FieldSem den Fv o ↔ ∃ L ∈ lines, LongM den L a o := by
  obtain ⟨Fv, ⟨hF, sF⟩, run⟩ := foldl_rel_atB (m := n + 3) "Elixir.Module.Types.Descr" "-map_dnf_fetch_static/2-fun-0-"
    #[.atom a] (fun pre acc => FieldValue (F (fcost pre)) acc ∧ ∀ o, FieldSem den acc o ↔ ∃ L ∈ pre, LongM den L a o) lines
    (fun pre L acc ⟨rst, ex⟩ ⟨ha, sa⟩ => by
      have mL : L ∈ lines := by rw [← ex]; simp
      have cost : fcost pre + lineCost L + fcost rst = fcost lines := by
        rw [← ex, fcost_append, fcost_cons]; omega
      obtain ⟨acc', run, hacc, sacc⟩ := mline_stepL ob mz mono inB ops resp hn a (hl L mL).1 (hl L mL).2 ha (by omega)
      refine ⟨acc', ⟨by rw [fcost_append, fcost_cons, show fcost [] = 0 from rfl, Nat.add_zero]; exact hacc, fun o => ?_⟩, run⟩
      rw [sacc, sa]
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro (⟨L', mL', h⟩ | h)
        · exact ⟨L', Or.inl mL', h⟩
        · exact ⟨L, Or.inr rfl, h⟩
      · rintro ⟨L', mL' | rfl, h⟩
        · exact Or.inl ⟨L', mL', h⟩
        · exact Or.inr h)
    _ ⟨(let ⟨t, o, e, ht⟩ := (none_field (den := den) ob).1; ⟨t, o, e, inB ht⟩ : FieldValue (F 0) _), fun o => by simp [(none_field (den := den) ob).2 o]⟩
  exact ⟨Fv, by simpa [Elixir.Module.Types.Descr.«map_dnf_fetch_static/2»] using run, hF, sF⟩

end

/-! The lines of a map BDD, whatever the call depth, are bounded by its size: at most `sizeOf r` lines, each with at
most `sizeOf r` negated literals. So the levels `map_dnf_fetch_static/2` climbs are bounded before the call depth is
chosen. -/

theorem lineCost_le (L : Term) : lineCost L ≤ lineNegs L + 2 ^ lineNegs L + 1 := by
  unfold lineCost
  split
  · simp [lineNegs]
  · exact Nat.zero_le _

theorem fcost_le (lines : List Term) (c : Nat) (h : ∀ L ∈ lines, lineNegs L ≤ c) :
    fcost lines ≤ lines.length * (c + 2 ^ c + 1) := by
  induction lines with
  | nil => simp [fcost]
  | cons L rest ih =>
    rw [fcost_cons, List.length_cons, Nat.succ_mul]
    have h1 := lineCost_le L
    have h2 : lineNegs L ≤ c := h L List.mem_cons_self
    have h3 : 2 ^ lineNegs L ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) h2
    have := ih fun L' m => h L' (List.mem_cons_of_mem _ m)
    omega

section
variable {E : Term → Prop} {K : Nat} {V : Type} {den : Term → V → Prop} {Safe : List (Term × Term) → Prop}

/-- `bdd_lines_to_dnf/6` on a map BDD gives at most `sizeOf r` lines, each with at most `sizeOf r` more negated
literals. -/
theorem dnf_map_bound (ops : ElemOk E K) (dops : ElemDiff E K) (sem : ElemSem E K V den Safe) {m : Nat}
    (hm : K + 2 ≤ m) {S : List (Term × Term)} (hS : Safe S) {ok : Term → Prop} {r : Term} (wr : Bdd ok r)
    (okT : ∀ t, ok t → MapLitV E t) :
    ∀ (acc : List Term) (pos : Term) (negs : List Term), MapPosV E pos → (∀ t ∈ negs, MapLitV E t) →
      ∃ lines : List Term, Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6» (D m) (.atom "map") (Term.list acc) pos
          (Term.list negs) r (.map S) = .ok (Term.list (lines ++ acc)) ∧ (∀ L ∈ lines, MLine E L) ∧
        lines.length ≤ sizeOf r ∧ ∀ L ∈ lines, lineNegs L ≤ negs.length + sizeOf r := by
  refine Bdd.induction (P := fun ok r => (∀ t, ok t → MapLitV E t) →
    ∀ (acc : List Term) (pos : Term) (negs : List Term), MapPosV E pos → (∀ t ∈ negs, MapLitV E t) →
      ∃ lines : List Term, Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6» (D m) (.atom "map") (Term.list acc) pos
          (Term.list negs) r (.map S) = .ok (Term.list (lines ++ acc)) ∧ (∀ L ∈ lines, MLine E L) ∧
        lines.length ≤ sizeOf r ∧ ∀ L ∈ lines, lineNegs L ≤ negs.length + sizeOf r)
    ?_ ?_ ?_ ?_ ok r wr okT
  · intro ok _ acc pos negs hp lits
    obtain ⟨tag, l, rfl, gt, el⟩ := hp
    refine ⟨[.tuple #[tag, fieldsTerm l, Term.list negs]], ?_, ?_, by simp, fun L mL => ?_⟩
    · rw [Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6».eq_def]; simp [Term.list]
    · intro L mL; simp at mL; subst mL; exact ⟨tag, l, negs, rfl, gt, el, lits⟩
    · simp at mL; subst mL; simp [lineNegs, tlen_list]
  · intro ok _ acc pos negs _ _
    refine ⟨[], ?_, by simp, by simp, by simp⟩
    rw [Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6».eq_def]; simp
  · intro ok k x y okl okLit acc pos negs hp lits
    have hl := okLit _ okl
    rcases inter_val ops dops sem.sound hm hS hp hl with ⟨empty, none⟩ | ⟨pos', run, hp', sem'⟩
    · refine ⟨[], ?_, by simp, by simp, by simp⟩
      rw [Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6».eq_def]; simp [line_inter_map, empty]
    obtain ⟨tag, l, rfl, gt, el⟩ := hp'
    refine ⟨[.tuple #[tag, fieldsTerm l, Term.list negs]], ?_, ?_, by simp, fun L mL => ?_⟩
    · rw [Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6».eq_def]; simp [line_inter_map, run, Term.list]
    · intro L mL; simp at mL; subst mL; exact ⟨tag, l, negs, rfl, gt, el, lits⟩
    · simp at mL; subst mL; simp [lineNegs, tlen_list]
  · intro ok h lit c u d leaf okl hc hu hd ic iu idd okLit acc pos negs hp lits
    have sz : sizeOf c + sizeOf u + sizeOf d + 1 ≤ sizeOf (Term.tuple #[.integer h, lit, c, u, d]) := by
      simp; omega
    have hl := okLit _ okl
    have okLit' : ∀ t, Above ok lit t → MapLitV E t := fun t ht => okLit t ht.1
    obtain ⟨Lu, ru, tu, nu, bu⟩ := iu okLit' acc pos negs hp lits
    have lits' : ∀ t ∈ lit :: negs, MapLitV E t := fun t mt => by
      rcases List.mem_cons.mp mt with rfl | mt
      · exact hl
      · exact lits t mt
    obtain ⟨Lc, runC, tc, nc, bc⟩ : ∃ Lc,
        ((Elixir.Module.Types.Descr.«map_line_intersection/3» (D m) pos lit (.map S) = .ok (.atom "empty") ∧ Lc = []) ∨
          ∃ tag2 l2, Elixir.Module.Types.Descr.«map_line_intersection/3» (D m) pos lit (.map S) =
              .ok (.tuple #[tag2, fieldsTerm l2]) ∧
            Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6» (D m) (.atom "map") (Term.list (Lu ++ acc))
              (.tuple #[tag2, fieldsTerm l2]) (Term.list negs) c (.map S) = .ok (Term.list (Lc ++ (Lu ++ acc)))) ∧
          (∀ L ∈ Lc, MLine E L) ∧ Lc.length ≤ sizeOf c ∧ ∀ L ∈ Lc, lineNegs L ≤ negs.length + sizeOf c := by
      rcases inter_val ops dops sem.sound hm hS hp hl with ⟨empty, none⟩ | ⟨pos2, run, hp2, sem2⟩
      · exact ⟨[], Or.inl ⟨empty, rfl⟩, by simp, by simp, by simp⟩
      obtain ⟨Lc, rc, tc, nc, bc⟩ := ic okLit' (Lu ++ acc) pos2 negs hp2 lits
      obtain ⟨tag2, l2, rfl, -⟩ := hp2
      exact ⟨Lc, Or.inr ⟨tag2, l2, run, rc⟩, tc, nc, bc⟩
    obtain ⟨Ld, rd, td, nd, bd⟩ := idd okLit' (Lc ++ (Lu ++ acc)) pos (lit :: negs) hp lits'
    rw [list_cons] at rd
    refine ⟨Ld ++ Lc ++ Lu, ?_, ?_, ?_, fun L mL => ?_⟩
    · rw [Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6».eq_def]
      obtain ⟨tag, l, rfl, -⟩ := hp
      rcases runC with ⟨e, rfl⟩ | ⟨tag2, l2, e, rc⟩
      · simp only [List.nil_append] at rd
        simp [line_inter_map, ru, e, rd]
      · simp [line_inter_map, ru, e, rc, rd]
    · intro L mL
      simp only [List.mem_append] at mL
      rcases mL with (mL | mL) | mL
      · exact td L mL
      · exact tc L mL
      · exact tu L mL
    · simp only [List.length_append]; omega
    · simp only [List.mem_append] at mL
      rcases mL with (mL | mL) | mL
      · have := bd L mL; simp only [List.length_cons] at this; omega
      · have := bc L mL; omega
      · have := bu L mL; omega

/-- `map_bdd_to_dnf_remove_empty/1` lists at most `sizeOf r` lines of a map BDD, which climb boundedly many levels. -/
theorem dnf_neg_map_fcost (ops : ElemOk E K) (dops : ElemDiff E K) (sem : ElemSemS E K V den Safe)
    (jops : ElemDisj E K) (jsem : ElemDisjSem E K V den Safe) (hS : Safe []) {m : Nat}
    (hm : K + 4 ≤ m) {r : Term} (wr : Bdd (MLit E) r) {lines : List Term}
    (run : Elixir.Module.Types.Descr.«map_bdd_to_dnf_remove_empty/1» (D m) r = .ok (Term.list lines)) :
    fcost lines ≤ sizeOf r * (sizeOf r + 2 ^ sizeOf r + 1) ∧ lines.length ≤ sizeOf r := by
  obtain ⟨all, runA, tl, nA, bA⟩ := dnf_map_bound (den := den) ops dops sem.toElemSem (m := m) (by omega) hS wr
    (fun t h => h.1) [] (.tuple #[.atom "open", .nil]) [] ⟨.atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩ (by simp)
  have keeps : ∀ L ∈ all, ∃ keep : Bool, (∀ m acc, K + 4 ≤ m →
      (D m).pure (.function false "Elixir.Module.Types.Descr" "-map_bdd_to_dnf_remove_empty/1-fun-0-" 2 #[]) #[L, acc] =
        .ok (if keep then .cons L acc else acc)) ∧ (keep = Bool.true ↔ ∃ w, InMLine den L w) :=
    fun L mL => mline_keep ops dops sem jops jsem hS (tl L mL)
  classical
  let keep : Term → Bool := fun L => if h : L ∈ all then Classical.choose (keeps L h) else Bool.false
  have hk : ∀ L ∈ all, (∀ m acc, K + 4 ≤ m →
      (D m).pure (.function false "Elixir.Module.Types.Descr" "-map_bdd_to_dnf_remove_empty/1-fun-0-" 2 #[]) #[L, acc] =
        .ok (if keep L then .cons L acc else acc)) := by
    intro L mL
    simp only [keep, dite_eq_left mL]
    exact (Classical.choose_spec (keeps L mL)).1
  have fold := foldl_det (K := K + 4) "Elixir.Module.Types.Descr" "-map_bdd_to_dnf_remove_empty/1-fun-0-" #[]
    (fun x a => if keep x then .cons x a else a) all (fun x mx a m hm => hk x mx m a hm) .nil hm
  have e := foldl_filter keep all []
  simp only [List.append_nil] at e
  simp only [Term.list] at e
  have run' : Elixir.Module.Types.Descr.«map_bdd_to_dnf_remove_empty/1» (D m) r =
      .ok (Term.list (all.filter keep).reverse) := by
    unfold Elixir.Module.Types.Descr.«map_bdd_to_dnf_remove_empty/1»
    have runA' : Elixir.Module.Types.Descr.«bdd_lines_to_dnf/6» (D m) (.atom "map") .nil (.tuple #[.atom "open", .nil])
        .nil r (.map []) = .ok (Term.list all) := by simpa using runA
    simp only [runA', Lynx.Except.ok_bind]
    rw [show (do
        let f ← (pure (Term.function false "Elixir.Module.Types.Descr" "-map_bdd_to_dnf_remove_empty/1-fun-0-" 2 #[]) :
          Except Exception Term)
        Erlang.lists.«foldl/3» (D m) f .nil (Term.list all)) =
        Erlang.lists.«foldl/3» (D m) (.function false "Elixir.Module.Types.Descr" "-map_bdd_to_dnf_remove_empty/1-fun-0-" 2 #[])
          .nil (Term.list all) from rfl, fold, e]
  rw [run'] at run
  obtain rfl := list_inj (Except.ok.inj run)
  have len : ((all.filter keep).reverse).length ≤ sizeOf r := by
    simp only [List.length_reverse]
    exact Nat.le_trans (List.length_filter_le _ _) nA
  refine ⟨Nat.le_trans (fcost_le _ (sizeOf r) fun L mL => ?_) (Nat.mul_le_mul_right _ len), len⟩
  simp only [List.mem_reverse, List.mem_filter] at mL
  simpa using bA L mL.1

end

section
variable {B : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4))
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a)
  (ops : ∀ i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K [])
  (resp : ∀ {i j e e' v}, F i e → F j e' → compare (fuel e e') e e' = .eq → den e' v → den e v)
include ob mz mono inB ops resp

/-- `map_fetch_key_static/3` on a map field: `:badmap` when it is empty, otherwise the field of the values at a key of
its maps. -/
theorem mstatic_fetchL (esem : ElemSemS B K V den (fun S => S = [])) (jops : ElemDisj B K)
    (jsem : ElemDisjSem B K V den (fun S => S = [])) {n : Nat} (hn : K + 4 ≤ n) {X : List (Term × Term)} {b : Term}
    (hb : mapLookup X (.atom "map") = some b) (fb : MField B b) (a : String)
    (hM : sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) ≤ M) :
    ∃ res, Elixir.Module.Types.Descr.«map_fetch_key_static/3» (D (n + 3)) (.map X) (.atom a) (.atom "true") = .ok res ∧
      ((res = .atom "badmap" ∧ ∀ w, denMF B den b w = Bool.false) ∨
        (FieldValue (F M) res ∧ (∃ w, denMF B den b w = Bool.true) ∧
          ∀ o, FieldSem den res o ↔ ∃ w, denMF B den b w = Bool.true ∧ w (.atom a) = o)) := by
  by_cases three : ∃ k x y, b = .tuple #[k, x, y]
  · obtain ⟨k₀, x₀, y₀, e₀⟩ := three
    obtain ⟨k, tag, l, rfl, g, sl⟩ := mfield_three fb e₀
    have sem : ∀ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔ MSem den tag l w :=
      fun w => denMF_leaf ob sl g w
    obtain ⟨e, run⟩ := init_total ob.mopsE ob.mdopsE jops [] g.plain (fun e me => (sl.1 e me).2) (negs := []) (by simp)
    have run : Elixir.Module.Types.Descr.«map_line_empty?/4» (D (n + 3)) tag (fieldsTerm l) .nil (.map []) =
        .ok (boolAtom e) := run (n + 3) (by omega)
    cases e
    · -- Not empty: a map of the literal.
      have ne : ∃ w, MSem den tag l w := Classical.byContradiction fun none => by
        have := run.symm.trans (init_val ob.mopsE ob.mdopsE esem jops jsem (m := n + 3) (by omega) rfl g sl (negs := []) (by simp)
          fun w hw => absurd ⟨w, hw⟩ none)
        simp [boolAtom] at this
      obtain ⟨w₀, h₀⟩ := ne
      refine ⟨fieldAt tag l a, ?_, Or.inr ⟨fv_lvl mono (Nat.zero_le M) (let ⟨t, o, e, ht⟩ := fieldAt_ok ob g sl a; ⟨t, o, e, inB ht⟩), ⟨w₀, (sem w₀).mpr h₀⟩, fun o => ?_⟩⟩
      · unfold Elixir.Module.Types.Descr.«map_fetch_key_static/3»
        have ff := find_val (E := B) a sl
        simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
          Elixir.Module.Types.Descr.«map_line_empty?/3», run, Lynx.Term.isMember, boolAtom,
          Elixir.Module.Types.Descr.«map_fetch_field/3», ff, fieldAt]
        cases h : mapLookup l (.atom a) <;> simp [key_tag_field g]
      · rw [lit_values ob g a h₀]
        exact ⟨fun ⟨w, hw, e⟩ => ⟨w, (sem w).mpr hw, e⟩, fun ⟨w, hw, e⟩ => ⟨w, (sem w).mp hw, e⟩⟩
    · refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun w => ?_⟩⟩
      · unfold Elixir.Module.Types.Descr.«map_fetch_key_static/3»
        simp [getMapKeys_single, hb, Elixir.Module.Types.Descr.«map_leaf_empty?/1»,
          Elixir.Module.Types.Descr.«map_line_empty?/3», run, Lynx.Term.isMember, boolAtom]
      · cases h : denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w
        · rfl
        · obtain ⟨N, mN, -⟩ := init_sound ob.mopsE ob.mdopsE esem.soundS jops (m := n + 3) (by omega) rfl g sl (negs := []) (by simp) run w
            ((sem w).mp h)
          simp at mN
  · have wb : Bdd (MLit B) b := by
      rcases fb with ⟨k, rfl⟩ | wb
      · exact absurd ⟨_, _, _, rfl⟩ three
      · exact wb
    obtain ⟨lines, rl, hl, sl⟩ := dnf_neg_map (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl (m := n + 3) (by omega) wb
    have inBd : ∀ w, denMF B den b w = Bool.true ↔ ∃ L ∈ lines, InMLine den L w := fun w => by
      rw [denMF_bdd wb]; exact sl w
    cases lines with
    | nil =>
      refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun w => ?_⟩⟩
      · unfold Elixir.Module.Types.Descr.«map_fetch_key_static/3»
        rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
        · simp [getMapKeys_single, hb, rl, Lynx.Term.isMember, Term.list]
        · simp [getMapKeys_single, hb, rl, Lynx.Term.isMember, Term.list]
        · exact absurd ⟨_, _, _, rfl⟩ three
        · simp [getMapKeys_single, hb, rl, Lynx.Term.isMember, Term.list]
      · cases h : denMF B den b w
        · rfl
        · simpa using (inBd w).mp h
    | cons L rest =>
      have cost := (dnf_neg_map_fcost (den := den) ob.mopsE ob.mdopsE esem jops jsem rfl (m := n + 3) (by omega) wb rl).1
      obtain ⟨F', rF, hF, sF⟩ := mdnf_fetchL ob mz mono inB ops resp hn a (L :: rest) hl (by omega)
      obtain ⟨w₀, h₀⟩ := (hl L List.mem_cons_self).2
      refine ⟨F', ?_, Or.inr ⟨fv_lvl mono (by omega) hF, ⟨w₀, (inBd w₀).mpr ⟨L, List.mem_cons_self, h₀⟩⟩, fun o => ?_⟩⟩
      · unfold Elixir.Module.Types.Descr.«map_fetch_key_static/3»
        rcases wb.shape with rfl | rfl | ⟨k, x, y, rfl⟩ | ⟨h', lit, c, u, d, rfl⟩
        · simp [getMapKeys_single, hb, rl, rF, Term.list]
        · simp [getMapKeys_single, hb, rl, rF, Term.list]
        · exact absurd ⟨_, _, _, rfl⟩ three
        · simp [getMapKeys_single, hb, rl, rF, Term.list]
      · rw [sF]
        constructor
        · rintro ⟨L', mL', w, hw, rfl⟩
          exact ⟨w, (inBd w).mpr ⟨L', mL', hw⟩, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          obtain ⟨L', mL', hL'⟩ := (inBd w).mp hw
          exact ⟨L', mL', w, hL', rfl⟩


end

/-! Map fields of the types of a group, through the semantic classes of the fold. -/

theorem descrC_single_map {Fn TF LF MF : Term → Prop} {x : Term} (hx : MF x) : DescrC Fn TF LF MF [(.atom "map", x)] :=
  ⟨fun q h => by
    simp only [mapLookup, List.find?_cons, List.find?_nil, equalExact_eq_decide] at h
    by_cases e : compareExact (fuel q (.atom "map")) q (.atom "map") = .eq
    · exact ⟨"map", by simp [names], (compareExact_eq_atom _ _).mp e⟩
    · simp [e] at h,
  fun name w h => by
    simp only [mapLookup, List.find?_cons, List.find?_nil, compareExact_eq_atom, Term.atom.injEq,
      equalExact_eq_decide] at h
    by_cases e : name = "map"
    · subst e
      simp at h
      subst h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hx⟩))))
    · simp [e] at h⟩

theorem descrC_rmM {Fn TF LF MF : Term → Prop} {X : List (Term × Term)} (sX : DescrC Fn TF LF MF X) :
    DescrC Fn TF LF MF (rmM X) where
  keys q h := by
    have : (mapLookup X q).isSome := by
      simp only [rmM, mapLookup_remove] at h
      split at h
      · simp at h
      · exact h
    exact sX.keys q this
  fields name x h := by
    rw [lookup_rmM] at h
    split at h
    · cases h
    · exact sX.fields name x h

theorem hashD_rmM {N : Nat} {Lf : Term → Prop} {X : List (Term × Term)} (h : HashD N Lf (.map X)) :
    HashD N Lf (.map (rmM X)) := by
  cases h with
  | map _ h₁ h₂ h₃ =>
    exact .map _ (fun e me => h₁ e (List.mem_filter.mp me).1) (fun e me => h₂ e (List.mem_filter.mp me).1)
      (fun e me => h₃ e (List.mem_filter.mp me).1)

/-- `empty_seen?/2` of a map of a map field only checks the map field. -/
theorem map_empty_of_single {d : Dispatcher} {x S : Term} {β : Bool}
    (h : Elixir.Module.Types.Descr.«empty_seen?/2» d (.map [(.atom "map", x)]) S = .ok (boolAtom β)) :
    Elixir.Module.Types.Descr.«map_empty?/2» d x S = .ok (boolAtom β) := by
  have ne := map_ne_none (B := [(.atom "map", x)]) (by simp)
  rw [Elixir.Module.Types.Descr.«empty_seen?/2».eq_def] at h
  simp [getMapKeys_single, mapLookup, ne, equalExact_eq_decide, Lynx.Except.andAlso, Erlang.erlang.«not/1»,
    Erlang.erlang.«==/2», Erlang.erlang.«is_map_key/2»] at h
  cases ht : Elixir.Module.Types.Descr.«map_empty?/2» d x S with
  | error e => simp [ht] at h
  | ok v =>
    simp only [ht, Lynx.Except.ok_bind] at h
    split at h <;> cases β <;> simp_all [boolAtom]

section
variable {V : Type} {E : Term → Prop} {den den' : Term → V → Prop}

theorem valM_congrOn (none : E (.map [])) (h : ∀ e, E e → ∀ x, den e x ↔ den' e x) (w : MW V) (t : Term) :
    valM E den w t = valM E den' w t := by
  rw [Bool.eq_iff_iff]
  simp only [valM, decide_eq_true_eq]
  constructor <;> rintro ⟨t', c, ht', hn⟩
  · exact ⟨t', c, ht', (nsem_congrOn ht' none fun e he _ x _ => h e he x).mp hn⟩
  · exact ⟨t', c, ht', (nsem_congrOn ht' none fun e he _ x _ => h e he x).mpr hn⟩

end

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty Tp : Term → Prop} {Kp : Nat}
  (sp' : SPkg Fn Nd Tp nodeExp Kp) (up : ∀ {x}, Ty x → Tp x)
  (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  {E : Term → Prop} (subE : ∀ {a}, E a → Ty a) (noneE : E (.map [])) {K' : Nat} (hK : Kp + 3 ≤ K')
  (opsE : ElemOk E K') (dopsE : ElemDiff E K')
include sp' up tr subE noneE hK opsE dopsE

omit sp' up hK opsE dopsE in
theorem valM_up (w : MW GW) (t : Term) : valM E (TDen Nd Ty) w t = valM E (gdw Tp Nd nodeExp) w t :=
  valM_congrOn noneE (fun _e he x => tr (subE he) x) w t

/-- The maps of values a map point of the class one up holds, as maps of values of the fields over `E`. -/
theorem pt_up {w : GW} (hn : (gptW Tp Nd nodeExp w).1.1 = "map") : ∃ w' : MW GW, ∀ x, MField E x →
    dn "map" (some x) (gptW Tp Nd nodeExp w).1.2 = denMF E (TDen Nd Ty) x w' := by
  obtain ⟨w', hw'⟩ := map_valC sp'.gc (fun h => up (subE h)) hK opsE dopsE hn
  refine ⟨w', fun x fx => ?_⟩
  rw [hw' x fx, denMF_eval fx]
  congr 1
  funext t
  exact (valM_up tr subE noneE w' t).symm

/-- Finite maps of values, in the class one up, that map fields over `E` hold as they hold a map of values. -/
theorem fin_up (w : MW GW) (xs : List Term) (hxs : ∀ x ∈ xs, MField E x) :
    ∃ fs, ∀ x ∈ xs, dn "map" (some x) (gptW Tp Nd nodeExp (gwMp fs)).1.2 = denMF E (TDen Nd Ty) x w := by
  obtain ⟨fs, hfs⟩ := map_evalC sp'.gc (fun h => up (subE h)) hK opsE dopsE w xs hxs
  refine ⟨fs, fun x mx => ?_⟩
  rw [hfs x mx, denMF_eval (hxs x mx)]
  congr 1
  funext t
  exact (valM_up tr subE noneE w t).symm

variable (mapC : ∀ {x}, MapC Fn Ty x → Tp x)
include mapC

/-- Emptiness of map fields over a subclass of a class is exact, through the maps over the class. -/
theorem mapEx_up : MapEx E GW (TDen Nd Ty) Kp := by
  intro x fx
  have fxT : MField Ty x := fx.imp id fun wb => wb.mono fun t ht => MLit.mono (fun _ h => subE h) ht
  have tM : Tp (.map [(.atom "map", x)]) := mapC ⟨_, rfl, descrC_single_map fxT⟩
  refine ⟨bp (∀ w, ¬TDen Nd Tp (.map [(.atom "map", x)]) w), fun m hm => ?_, ?_⟩
  · have r := g_empty1T sp' tM hm
    rw [empty_map_seen] at r
    exact map_empty_of_single r
  · rw [bp_true]
    constructor
    · intro h mw
      cases hd : denMF E (TDen Nd Ty) x mw
      · rfl
      · obtain ⟨fs, hfs⟩ := fin_up sp' up tr subE noneE hK opsE dopsE mw [x] (by simpa using fx)
        exact absurd ((single_gdw sp'.gc (gwMp fs)).mpr ⟨by rw [gptW_mp], by rw [hfs x (by simp)]; exact hd⟩) (h _)
    · intro h w hw
      obtain ⟨hn, hd⟩ := (single_gdw sp'.gc w).mp hw
      obtain ⟨w', hw'⟩ := pt_up sp' up tr subE noneE hK opsE dopsE hn
      rw [hw' x fx, h] at hd
      cases hd

end

section
variable {Fn : Term → Prop} {Nd : List Term} {Ty : Term → Prop} {K : Nat} (gc : GClass Fn Nd Ty nodeExp K)
include gc

/-- A map literal over a class holds the maps of values its fields allow. -/
theorem denMF_lit {k : Int} {tag : Term} {l : List (Term × Term)} (g : TagV Ty tag) (sl : FieldsV Ty l)
    (key : KeyOk (.tuple #[.integer k, tag, fieldsTerm l])) (w : MW GW) :
    denMF Ty (gdw Ty Nd nodeExp) (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔
      MSem (gdw Ty Nd nodeExp) tag l w := by
  rw [denMF_eval (mleaf_field g sl key), eval_leaf]
  constructor
  · intro h
    exact nsem_lit.mp (valM_lit (gc.ops.mono (by omega)) ((⟨gc.diff⟩ : ElemDiff Ty K).mono (by omega))
      (semGW gc (Nat.le_refl _)) ⟨k, tag, l, rfl, g, sl⟩ h)
  · intro h
    exact valM_true ⟨k, tag, l, rfl, g, sl⟩ (nsem_lit.mpr h)

/-- Map fields over a subclass hold the maps of values they hold over the class. -/
theorem denMF_subC {C : Term → Prop} (sub : ∀ {a}, C a → Ty a) {K' : Nat} (hK : K + 3 ≤ K')
    (opsC : ElemOk C K') (dopsC : ElemDiff C K') {x : Term} (fx : MField C x) (w : MW GW) :
    denMF C (gdw Ty Nd nodeExp) x w = denMF Ty (gdw Ty Nd nodeExp) x w := by
  have fx' : MField Ty x := fx.imp id fun wx => wx.mono fun t ht => MLit.mono (fun _ h => sub h) ht
  rw [denMF_eval fx, denMF_eval fx']
  rcases fx with ⟨k, rfl⟩ | wx
  · rw [eval_leaf, eval_leaf]
    exact valM_subC gc sub hK opsC dopsC w (t := .tuple #[.integer k, .atom "open", .nil])
      ⟨k, .atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩
  · exact (eval_ext wx fun t ht => (valM_subC gc sub hK opsC dopsC w ht.1).symm).symm

end

/-- The literal of an open map of one required key. -/
theorem fieldsV_req1 {E : Term → Prop} {a : String} {e : Term} (he : E e) :
    FieldsV E [(.atom a, .tuple #[e, .atom "false"])] :=
  ⟨fun x mx => by simp at mx; subst mx; exact ⟨⟨a, rfl⟩, ⟨e, Bool.false, rfl, he⟩⟩, by simp⟩

theorem msem_req1 {V : Type} {den : Term → V → Prop} (a : String) (e : Term) (w : MW V) :
    MSem den (.atom "open") [(.atom a, .tuple #[e, .atom "false"])] w ↔ ∃ x, w (.atom a) = some x ∧ den e x := by
  rw [msem_open_one, show Term.atom "false" = boolAtom Bool.false from rfl, fieldSem_mk]
  simp

/-! `map_fetch_key/2` on the static types of a group. -/

/-- Map types holding only maps, and some, in a semantic class. -/
def MOnlyT (Nd : List Term) (Tp : Term → Prop) (X : List (Term × Term)) : Prop :=
  (∀ w, TDen Nd Tp (.map X) w → (gptW Tp Nd nodeExp w).1.1 = "map") ∧ ∃ w, TDen Nd Tp (.map X) w

section
variable {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀)
  {Fn Ty Tp : Term → Prop} {K Kp Kl M : Nat} (sp : SPkg Fn Nd Ty nodeExp K) (sp' : SPkg Fn Nd Tp nodeExp Kp)
  (up : ∀ {x}, Ty x → Tp x) (tr : ∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w)
  (mapC : ∀ {x}, MapC Fn Ty x → Tp x) {F : Nat → Term → Prop}
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inF : ∀ {a}, TDA Nd L N (n + 1) a → F 0 a) (sub : ∀ {i a}, F i a → Ty a)
  (ops : ∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl [])
  (lift : ∀ {x}, TDA Nd L N (n + 1) x → ∀ w, GDen Nd L N (n + 1) x w ↔ TDen Nd Ty x w)
include pl sp sp' up tr mapC mono inF sub ops lift

/-- `map_fetch_key/2` on a static map type of a group: `:badmap` on types not only of maps, `:badkey` on types holding
a map without the key, and otherwise the values at the key of its maps, in the top level of the fold, once the levels
cover the size of the map field. -/
theorem g_fetch_key {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) (a : String)
    (hM : ∀ b, mapLookup X (.atom "map") = some b → sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) ≤ M)
    {m : Nat} (hm : K₀ + K₀ + 3 + Kp + Kl + K + 7 ≤ m) :
    ∃ res, Elixir.Module.Types.Descr.«map_fetch_key/2» (D m) (.map X) (.atom a) = .ok res ∧
      ((res = .atom "badmap" ∧ ¬MOnlyT Nd Tp X) ∨
        (res = .atom "badkey" ∧ MOnlyT Nd Tp X ∧ ∃ b, mapLookup X (.atom "map") = some b ∧
          ∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧ w (.atom a) = none) ∨
        ∃ e b, res = .tuple #[.atom "false", e] ∧ F M e ∧ MOnlyT Nd Tp X ∧ mapLookup X (.atom "map") = some b ∧
          (∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true → ∃ x, w (.atom a) = some x ∧ TDen Nd Ty e x) ∧
          (∀ x, TDen Nd Ty e x → ∃ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = Bool.true ∧ w (.atom a) = some x)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 7 := ⟨m - 7, by omega⟩
  obtain ⟨ob, -, ops', emp, resp⟩ := fetch_base pl sp sp' up tr mapC inF sub ops lift
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have inB : ∀ {a}, TDA Nd L N n a → F 0 a := fun h => inF (tda_mono (Nat.le_succ n) h)
  have hKB : Kp + 3 ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 := by omega
  have opsB := ob.mopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have dopsB := ob.mdopsE.mono (show _ ≤ K₀ + K₀ + 3 + Kp + Kl + K + 3 by omega)
  have mz : MapEx (TDA Nd L N n) GW (TDen Nd Ty) (K₀ + K₀ + 3 + Kp + Kl + K + 4) := fun fx =>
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
  have esem : ElemSemS (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K) GW (TDen Nd Ty) (· = []) :=
    (((pl.pk.ex.1.restrict fun h => tda_mono (Nat.le_succ n) h).congrDen
      fun he v => lift_down lift he v) (tda_term n) cI cD).mono (by omega)
  have jsem : ElemDisjSem (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K) GW (TDen Nd Ty) (· = []) :=
    ElemDisjSem.mono (ElemDisjSem.congrDen (ElemDisjSem.restrict pl.pk.ex.2.1 fun h => tda_mono (Nat.le_succ n) h)
      fun he v => lift_down lift he v) (by omega)
  have jops : ElemDisj (TDA Nd L N n) (K₀ + K₀ + 3 + Kp + Kl + K) := pl.gc.jops.mono (by omega)
  have sX : DescrT Nd L N n X := tda_succ_fields pl.pk.gc.shape hX
  have tyX : Tp (.map X) := up (sub (inF hX))
  rw [Elixir.Module.Types.Descr.«map_fetch_key/2».eq_def]
  simp only [Erlang.maps.«take/2», sD]
  have bad : ∀ r, Lynx.Dispatcher.pure (D (k + 7))
      (.function false "Elixir.Module.Types.Descr" "-map_fetch_key/2-fun-0-" 1 #[]) #[r] =
        Elixir.Module.Types.Descr.«-map_fetch_key/2-fun-0-/1» r := fun r => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_fetch_key/2-fun-0-/1».pure]
  cases hb : mapLookup X (.atom "map") with
  | none =>
    refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun ⟨h₁, w, hw⟩ => ?_⟩⟩
    · simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Lynx.Except.andAlso,
        bad, Elixir.Module.Types.Descr.«-map_fetch_key/2-fun-0-/1»]
    · have hn := h₁ w hw
      rw [TDen, gdw_map_iff sp'.gc, hn, hb, dn_none] at hw
      cases hw
  | some b =>
    have fb : MField (TDA Nd L N n) b := fieldC_map (sX.fields "map" b hb)
    have hR : TDA Nd L N (n + 1) (.map (rmM X)) := tda_map (descrC_rmM sX) (hashD_rmM (tda_hashD hX))
    have rE := g_empty1T sp' (up (sub (inF hR))) (m := k + 7) (by omega)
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
    have mo : Elixir.Module.Types.Descr.«map_only?/1» (D (k + 7)) (.map X) =
        .ok (boolAtom (bp (∀ w, ¬TDen Nd Tp (.map (rmM X)) w))) := by
      simp only [Elixir.Module.Types.Descr.«map_only?/1», Erlang.maps.«remove/2», Lynx.Except.ok_bind,
        equalExact_eq_decide]
      exact rE
    by_cases restE : ∀ w, ¬TDen Nd Tp (.map (rmM X)) w
    · rw [bp_true.mpr restE] at mo
      obtain ⟨res, run, ⟨rfl, emptyB⟩ | ⟨hF, ⟨w₀, hw₀⟩, sF⟩⟩ := mstatic_fetchL ob mz mono inB
        (fun i hi => (ops' i hi).toU) resp esem jops jsem (n := k + 4) (by omega) hb fb a (hM b hb)
      · refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun h => ?_⟩⟩
        · simp [key, mo, run, Lynx.Except.andAlso, bad, Elixir.Module.Types.Descr.«-map_fetch_key/2-fun-0-/1»]
        · obtain ⟨-, w, hw⟩ := only.mp h
          rw [emptyB w] at hw; cases hw
      obtain ⟨ty, opt, rfl, hty⟩ := hF
      have ok : MOnlyT Nd Tp X := only.mpr ⟨restE, w₀, hw₀⟩
      obtain ⟨eb, reb, seb⟩ := emp hty
      cases opt
      · cases eb
        · refine ⟨_, ?_, Or.inr (Or.inr ⟨ty, b, rfl, hty, ok, rfl, fun w hw => ?_, fun x hx => ?_⟩)⟩
          · simp [key, mo, run, Lynx.Except.andAlso, reb (k + 7) (by omega), Lynx.Except.orElse, Lynx.Term.isMember,
              boolAtom]
          · have := (sF (w (.atom a))).mpr ⟨w, hw, rfl⟩
            rw [fieldSem_mk] at this
            rcases this with ⟨-, h⟩ | ⟨x, hx, hd⟩
            · cases h
            · exact ⟨x, hx, hd⟩
          · exact (sF (some x)).mp ((fieldSem_mk (opt := Bool.false)).mpr (Or.inr ⟨x, rfl, hx⟩))
        · exfalso
          have := (sF (w₀ (.atom a))).mpr ⟨w₀, hw₀, rfl⟩
          rw [fieldSem_mk] at this
          rcases this with ⟨-, h⟩ | ⟨x, -, hd⟩
          · cases h
          · exact seb.mp rfl x hd
      · refine ⟨.atom "badkey", ?_, Or.inr (Or.inl ⟨rfl, ok, b, rfl, ?_⟩)⟩
        · simp [key, mo, run, Lynx.Except.andAlso, Lynx.Except.orElse, Lynx.Term.isMember, boolAtom]
        · exact (sF none).mp ((fieldSem_mk (opt := Bool.true)).mpr (Or.inl ⟨rfl, rfl⟩))
    · rw [bp_false.mpr restE] at mo
      refine ⟨.atom "badmap", ?_, Or.inl ⟨rfl, fun h => restE (only.mp h).1⟩⟩
      simp [key, mo, Lynx.Except.andAlso, bad, Elixir.Module.Types.Descr.«-map_fetch_key/2-fun-0-/1», boolAtom]

end

/-! The laws of `map_fetch_key/2`, for any recursive node. -/

/-- The top map type, as `open_map/0` builds it. -/
abbrev gMapTop : Term := .map [(.atom "map", .tuple #[.integer 61102469, .atom "open", .nil])]

/-- The levels the fetch of a map type climbs are bounded by the size of its map field. -/
theorem fetch_key_bound (X : List (Term × Term)) :
    ∃ M, ∀ b, mapLookup X (.atom "map") = some b → sizeOf b * (sizeOf b + 2 ^ sizeOf b + 1) ≤ M := by
  cases mapLookup X (.atom "map") with
  | none => exact ⟨0, fun b h => by cases h⟩
  | some b => exact ⟨_, fun b' h => by obtain rfl := Option.some.inj h; exact Nat.le_refl _⟩

/-- On a static type of maps of a group, `map_fetch_key/2` gives a type of the values at the key of its maps, so the
type holds only maps with such values there. -/
theorem g_fetch_key_sound {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map : Term} (ct : Canonical map)
    (h : «arrows_static?/2» map (.tuple #[.integer n, node]) = .ok (.atom "true")) (a : String) :
    ∃ B, ∀ m, B ≤ m → ∃ res, Elixir.Module.Types.Descr.«map_fetch_key/2» (D m) map (.atom a) = .ok res ∧
      (res = .atom "badmap" ∨ res = .atom "badkey" ∨ ∃ e O, res = .tuple #[.atom "false", e] ∧
        Elixir.Module.Types.Descr.«open_map/1» (D m) (Term.list [.tuple #[.atom a, .tuple #[e, .atom "false"]]]) =
          .ok O ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) map O = .ok (.atom "true")) := by
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_fold_setup cn rn [map]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt n h ct (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL n
  rcases st with rfl | ⟨X, rfl, sD⟩
  · exact ⟨0, fun m _ => ⟨_, fetch_map_term _ a, Or.inl rfl⟩⟩
  obtain ⟨M, hM⟩ := fetch_key_bound X
  obtain ⟨K, Kp, Kl, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift⟩ := lev (n + 1) M
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have tyX : Tp (.map X) := up (sub (inF tT))
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + 7, fun m hm => ?_⟩
  obtain ⟨res, run, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨e, b, rfl, he, only, hb, s₁, -⟩⟩ :=
    g_fetch_key pl sp sp' up tr mapC mono inF sub ops lift tT sD a hM hm
  · exact ⟨_, run, Or.inl rfl⟩
  · exact ⟨_, run, Or.inr (Or.inl rfl)⟩
  have tyE : Ty e := sub he
  obtain ⟨k, rom, keyk⟩ := open_map_runU a (class_static sp.gc tyE)
  have sl := fieldsV_req1 (a := a) tyE
  have flf := mleaf_field (Or.inl rfl) sl keyk
  have tO : Tp (.map [(.atom "map", .tuple #[.integer k, .atom "open", fieldsTerm [(.atom a, .tuple #[e, .atom "false"])]])]) :=
    mapC ⟨_, rfl, descrC_single_map flf⟩
  have fb : MField (TDA Nd L N n) b := fieldC_map ((tda_succ_fields pl.pk.gc.shape tT).fields "map" b hb)
  have fbT : MField Ty b := fb.imp id fun wx => wx.mono fun t ht => MLit.mono (fun _ h => subB h) ht
  have opsT := sp.gc.ops.mono (show K ≤ K + Kp + 3 by omega)
  have dopsT := (⟨sp.gc.diff⟩ : ElemDiff Ty K).mono (show K ≤ K + Kp + 3 by omega)
  have eqB : ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = denMF Ty (TDen Nd Ty) b w := fun w =>
    denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N n) K₀).mono (by omega)) fb w
  have incl : TSub Nd Tp (.map X)
      (.map [(.atom "map", .tuple #[.integer k, .atom "open", fieldsTerm [(.atom a, .tuple #[e, .atom "false"])]])]) := by
    intro w hw
    have hn := only.1 w hw
    obtain ⟨w', hw'⟩ := pt_up sp' up tr (E := Ty) id sp.gc.ops.none (by omega) opsT dopsT hn
    rw [TDen, gdw_map_iff sp'.gc, hn, hb, hw' b fbT, ← eqB] at hw
    obtain ⟨x, wa, hx⟩ := s₁ w' hw
    refine (single_gdw sp'.gc w).mpr ⟨hn, ?_⟩
    rw [hw' _ flf, denMF_lit sp.gc (Or.inl rfl) sl keyk, msem_req1]
    exact ⟨x, wa, hx⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  refine ⟨_, run, Or.inr (Or.inr ⟨e, _, rfl, rom m', ?_⟩)⟩
  rw [sub2_eq, g_sub3T sp' tyX tO (by omega), bp_true.mpr incl]
  rfl

/-- On a static type of maps of a group, `map_fetch_key/2` gives the least type of the values at the key of its
maps. -/
theorem g_fetch_key_least {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map value : Term} (ct : Canonical map) (cv : Canonical value)
    (h : «arrows_static?/2» map (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (a : String) :
    ∃ B, ∀ m, B ≤ m → ∃ res, Elixir.Module.Types.Descr.«map_fetch_key/2» (D m) map (.atom a) = .ok res ∧
      (res = .atom "badmap" ∨ res = .atom "badkey" ∨ ∃ e O, res = .tuple #[.atom "false", e] ∧
        Elixir.Module.Types.Descr.«open_map/1» (D m) (Term.list [.tuple #[.atom a, .tuple #[value, .atom "false"]]]) =
          .ok O ∧
        (Elixir.Module.Types.Descr.«subtype?/2» (D m) map O = .ok (.atom "true") →
          Elixir.Module.Types.Descr.«subtype?/2» (D m) e value = .ok (.atom "true"))) := by
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_fold_setup cn rn [map, value]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt (n + 1) h ct (hx _ (by simp))
  have tV := (arrows_static_tda cn mt n hv cv (hx _ (by simp))).1
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  rcases st with rfl | ⟨X, rfl, sD⟩
  · exact ⟨0, fun m _ => ⟨_, fetch_map_term _ a, Or.inl rfl⟩⟩
  obtain ⟨M, hM⟩ := fetch_key_bound X
  obtain ⟨K, Kp, Kl, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift⟩ := lev (n + 1 + 1) M
  have subB : ∀ {a}, TDA Nd L N (n + 1) a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ _) h))
  have tyX : Tp (.map X) := up (sub (inF tT))
  have tyV : Ty value := subB tV
  obtain ⟨k, rom, keyk⟩ := open_map_runU a (class_static sp.gc tyV)
  have sl := fieldsV_req1 (a := a) tyV
  have flf := mleaf_field (Or.inl rfl) sl keyk
  have tO : Tp (.map [(.atom "map", .tuple #[.integer k, .atom "open",
      fieldsTerm [(.atom a, .tuple #[value, .atom "false"])]])]) := mapC ⟨_, rfl, descrC_single_map flf⟩
  have opsT := sp.gc.ops.mono (show K ≤ K + Kp + 3 by omega)
  have dopsT := (⟨sp.gc.diff⟩ : ElemDiff Ty K).mono (show K ≤ K + Kp + 3 by omega)
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + 7, fun m hm => ?_⟩
  obtain ⟨res, run, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨e, b, rfl, he, -, hb, -, s₂⟩⟩ :=
    g_fetch_key pl sp sp' up tr mapC mono inF sub ops lift tT sD a hM hm
  · exact ⟨_, run, Or.inl rfl⟩
  · exact ⟨_, run, Or.inr (Or.inl rfl)⟩
  have fb : MField (TDA Nd L N (n + 1)) b := fieldC_map ((tda_succ_fields pl.pk.gc.shape tT).fields "map" b hb)
  have fbT : MField Ty b := fb.imp id fun wx => wx.mono fun t ht => MLit.mono (fun _ h => subB h) ht
  have eqB : ∀ w, denMF (TDA Nd L N (n + 1)) (TDen Nd Ty) b w = denMF Ty (TDen Nd Ty) b w := fun w =>
    denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
      ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N (n + 1)) K₀).mono (by omega)) fb w
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  refine ⟨_, run, Or.inr (Or.inr ⟨e, _, rfl, rom m', fun hsub => ?_⟩)⟩
  rw [sub2_eq, g_sub3T sp' tyX tO (by omega)] at hsub
  have incl := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hsub))
  have vals : TSub Nd Ty e value := fun y hy => by
    obtain ⟨w, hw, wa⟩ := s₂ y hy
    obtain ⟨fs, hfs⟩ := fin_up sp' up tr (E := Ty) id sp.gc.ops.none (by omega) opsT dopsT w
      [b, .tuple #[.integer k, .atom "open", fieldsTerm [(.atom a, .tuple #[value, .atom "false"])]]]
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)
    have hn : (gptW Tp Nd nodeExp (gwMp fs)).1.1 = "map" := by rw [gptW_mp]
    have inX : TDen Nd Tp (.map X) (gwMp fs) := by
      rw [TDen, gdw_map_iff sp'.gc, hn, hb, hfs b (by simp), ← eqB]
      exact hw
    have := ((single_gdw sp'.gc _).mp (incl _ inX)).2
    rw [hfs (.tuple #[.integer k, .atom "open", fieldsTerm [(.atom a, .tuple #[value, .atom "false"])]]) (by simp),
      denMF_lit sp.gc (Or.inl rfl) sl keyk, msem_req1] at this
    obtain ⟨x, wa', hx⟩ := this
    rw [wa] at wa'
    cases wa'
    exact hx
  rw [sub2_eq, g_sub3T sp (sub he) tyV (by omega), bp_true.mpr vals]
  rfl

/-- On a static non-empty type of maps of a group, `map_fetch_key/2` gives `:badkey` exactly when some of its maps
lacks the key. -/
theorem g_fetch_key_badkey {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {map : Term} (ct : Canonical map)
    (h : «arrows_static?/2» map (.tuple #[.integer n, node]) = .ok (.atom "true")) (a : String) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«subtype?/2» (D m) map gMapTop = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«empty?/1» (D m) map = .ok (.atom "false") →
      ∃ (res O : Term) (s : Bool), Elixir.Module.Types.Descr.«map_fetch_key/2» (D m) map (.atom a) = .ok res ∧
        Elixir.Module.Types.Descr.«open_map/1» (D m)
          (Term.list [.tuple #[.atom a, .tuple #[.atom "term", .atom "false"]]]) = .ok O ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) map O = .ok (boolAtom s) ∧
        ((res = .atom "badkey" ∧ s = Bool.false) ∨ (s = Bool.true ∧ ∃ e, res = .tuple #[.atom "false", e])) := by
  obtain ⟨Nd, L, N, mt, hx, pkL, lev⟩ := group_fold_setup cn rn [map]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt n h ct (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL n
  obtain ⟨M, hM⟩ := fetch_key_bound (match map with | .map X => X | _ => [])
  obtain ⟨K, Kp, Kl, Fn, Ty, Tp, F, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, ops, lift⟩ := lev (n + 1) M
  have tTop : Tp gMapTop := mapC ⟨_, rfl, descrC_single_map (Or.inl ⟨_, rfl⟩)⟩
  rcases st with rfl | ⟨X, rfl, sD⟩
  · refine ⟨Kp, fun m hm hT _ => ?_⟩
    rw [sub2_eq, g_sub3T sp' (up sp.gc.ops.term) tTop hm,
      bp_false.mpr fun hs => ?_] at hT
    · simp [boolAtom] at hT
    · have := ((single_gdw sp'.gc _).mp (hs ⟨.atm .nil, wf_atm _⟩ ((tyBase sp'.gc).den_term _))).1
      rw [gptW_atm] at this
      simp at this
  have subB : ∀ {a}, TDA Nd L N n a → Ty a := fun h => sub (inF (tda_mono (Nat.le_succ n) h))
  have tyX : Ty (.map X) := sub (inF tT)
  obtain ⟨k, rom, keyk⟩ := open_map_runU a (show Static (.atom "term") from Or.inl rfl)
  have sl := fieldsV_req1 (a := a) sp.gc.ops.term
  have flf := mleaf_field (Or.inl rfl) sl keyk
  have tO : Tp (.map [(.atom "map", .tuple #[.integer k, .atom "open",
      fieldsTerm [(.atom a, .tuple #[.atom "term", .atom "false"])]])]) := mapC ⟨_, rfl, descrC_single_map flf⟩
  have opsT := sp.gc.ops.mono (show K ≤ K + Kp + 3 by omega)
  have dopsT := (⟨sp.gc.diff⟩ : ElemDiff Ty K).mono (show K ≤ K + Kp + 3 by omega)
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + 7, fun m hm hT hE => ?_⟩
  rw [sub2_eq, g_sub3T sp' (up tyX) tTop (by omega)] at hT
  have onlyT := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hT))
  rw [g_empty1T sp tyX (by omega)] at hE
  have ne := bp_false.mp (boolAtom_inj (q := Bool.false) (Except.ok.inj hE))
  have only : MOnlyT Nd Tp X := by
    refine ⟨fun w hw => ((single_gdw sp'.gc w).mp (onlyT w hw)).1, ?_⟩
    obtain ⟨w, hw⟩ := Classical.not_forall_not.mp ne
    exact ⟨w, (tr tyX w).mp hw⟩
  have rs := g_sub3T sp' (up tyX) tO (m := m) (by omega)
  rw [← sub2_eq] at rs
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨res, run, ⟨rfl, nonly⟩ | ⟨rfl, -, b, hb, w, hw, wa⟩ | ⟨e, b, rfl, -, -, hb, s₁, -⟩⟩ :=
    g_fetch_key pl sp sp' up tr mapC mono inF sub ops lift tT sD a (by simpa using hM) hm
  · exact absurd only nonly
  all_goals
    have fb : MField (TDA Nd L N n) b := fieldC_map ((tda_succ_fields pl.pk.gc.shape tT).fields "map" b hb)
    have fbT : MField Ty b := fb.imp id fun wx => wx.mono fun t ht => MLit.mono (fun _ h => subB h) ht
    have eqB : ∀ w, denMF (TDA Nd L N n) (TDen Nd Ty) b w = denMF Ty (TDen Nd Ty) b w := fun w =>
      denMF_subC sp.gc subB (show K + 3 ≤ K + K₀ + 3 by omega) (pl.gc.ops.mono (by omega))
        ((⟨pl.gc.diff⟩ : ElemDiff (TDA Nd L N n) K₀).mono (by omega)) fb w
  · refine ⟨_, _, _, run, rom m', rs, Or.inl ⟨rfl, bp_false.mpr fun hs => ?_⟩⟩
    obtain ⟨fs, hfs⟩ := fin_up sp' up tr (E := Ty) id sp.gc.ops.none (by omega) opsT dopsT w
      [b, .tuple #[.integer k, .atom "open", fieldsTerm [(.atom a, .tuple #[.atom "term", .atom "false"])]]]
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)
    have hn : (gptW Tp Nd nodeExp (gwMp fs)).1.1 = "map" := by rw [gptW_mp]
    have inX : TDen Nd Tp (.map X) (gwMp fs) := by
      rw [TDen, gdw_map_iff sp'.gc, hn, hb, hfs b (by simp), ← eqB]
      exact hw
    have := ((single_gdw sp'.gc _).mp (hs _ inX)).2
    rw [hfs (.tuple #[.integer k, .atom "open", fieldsTerm [(.atom a, .tuple #[.atom "term", .atom "false"])]])
      (by simp), denMF_lit sp.gc (Or.inl rfl) sl keyk, msem_req1] at this
    obtain ⟨x, wa', -⟩ := this
    rw [wa] at wa'
    cases wa'
  · refine ⟨_, _, _, run, rom m', rs, Or.inr ⟨bp_true.mpr fun w hw => ?_, e, rfl⟩⟩
    have hn := only.1 w hw
    obtain ⟨w', hw'⟩ := pt_up sp' up tr (E := Ty) id sp.gc.ops.none (by omega) opsT dopsT hn
    rw [TDen, gdw_map_iff sp'.gc, hn, hb, hw' b fbT, ← eqB] at hw
    obtain ⟨x, wa, -⟩ := s₁ w' hw
    refine (single_gdw sp'.gc w).mpr ⟨hn, ?_⟩
    rw [hw' _ flf, denMF_lit sp.gc (Or.inl rfl) sl keyk, msem_req1]
    exact ⟨x, wa, (tyBase sp.gc).den_term x⟩

end Elixir.STTDescrProofsTest.Nest
