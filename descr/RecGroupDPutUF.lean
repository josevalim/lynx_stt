module

public import Erlang.program
public import RecGroupDPutUA

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! `map_dnf_fetch_static/2` over leveled classes (`RecGroupMapFetch`) with results fixed at every call depth from a
bound on. -/

section
variable {B : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4))
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a)
  (ops : ∀ i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K [])
  (resp : ∀ {i j e e' v}, F i e → F j e' → compare (fuel e e') e e' = .eq → den e' v → den e v)
include ob mz mono inB ops resp

omit ob mz resp in
/-- `munion_fieldsL`, the same at every call depth from `K`. -/
theorem munion_fieldsPK (Q : List Term)
    (hQ : ∀ p ∈ Q, ∃ f b, p = .tuple #[f, b] ∧ FieldValue B f) {acc : Term} {j : Nat} (ha : FieldValue (F j) acc)
    (hj : j + Q.length ≤ M) :
    ∃ u, FieldValue (F (j + Q.length)) u ∧ (∀ n, K ≤ n → Erlang.lists.«foldl/3» (D (n + 1))
        (.function false "Elixir.Module.Types.Descr" "-map_split_key_line/5-fun-0-" 2 #[]) acc (Term.list Q) = .ok u) ∧
      ∀ o, FieldSem den u o ↔ FieldSem den acc o ∨ ∃ p ∈ Q, ∃ f b, p = .tuple #[f, b] ∧ FieldSem den f o := by
  obtain ⟨u, ⟨hu, su⟩, run⟩ := foldl_rel_atBU (K := K + 1) "Elixir.Module.Types.Descr" "-map_split_key_line/5-fun-0-" #[]
    (fun pre a => FieldValue (F (j + pre.length)) a ∧ ∀ o, FieldSem den a o ↔ FieldSem den acc o ∨
      ∃ p ∈ pre, ∃ f b, p = .tuple #[f, b] ∧ FieldSem den f o) Q
    (fun pre x a ⟨rst, ex⟩ ⟨ha', sa⟩ => by
      have mx : x ∈ Q := by rw [← ex]; simp
      have len : pre.length + 1 + rst.length = Q.length := by rw [← ex]; simp; omega
      obtain ⟨f, b, rfl, hf⟩ := hQ x mx
      obtain ⟨t₁, o₁, rfl, h₁⟩ := hf
      obtain ⟨t₂, o₂, rfl, h₂⟩ := ha'
      obtain ⟨c, hc, rc, sc⟩ := field_opt_union_valUni (den := den) rfl rfl
        (lvl_le mono (Nat.zero_le (j + pre.length)) (inB h₁)) h₂ [] (ops (j + pre.length) (by omega))
      refine ⟨.tuple #[c, boolAtom (o₁ || o₂)], ⟨⟨c, _, rfl, by simpa [Nat.add_assoc] using hc⟩, fun o => ?_⟩,
        fun m hm => ?_⟩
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
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [Erlang.program.«Elixir.Module.Types.Descr:-map_split_key_line/5-fun-0-/2».pure]
        simpa [Elixir.Module.Types.Descr.«-map_split_key_line/5-fun-0-/2»] using rc k (by omega))
    acc ⟨by simpa using ha, fun o => by simp⟩
  exact ⟨u, hu, fun n hn => run (n + 1) (by omega), su⟩

/-- `mproj_valueL`, the same at every call depth from a bound on. -/
theorem mproj_valuePK (P : List Term) (hP : ∀ p ∈ P, MPairOk B p)
    (hPr : ∀ p ∈ P, MRestLit B den p) {field acc : Term} {k : Int} {tag : Term} {l : List (Term × Term)}
    (sl : FieldsV B l) (hr : MField B (.tuple #[.integer k, tag, fieldsTerm l]))
    (sr : ∀ w, denMF B den (.tuple #[.integer k, tag, fieldsTerm l]) w = Bool.true ↔ MSem den tag l w)
    (nr : ∃ w, MSem den tag l w) (hv : FieldValue B field) {j : Nat} (ha : FieldValue (F j) acc)
    (hj : j + 2 ^ P.length ≤ M) :
    ∃ full acc', (∀ n, K + 4 ≤ n →
        Elixir.Module.Types.Descr.«field_opt_union/3» (D (n + 2)) field acc (.map []) = .ok full) ∧
      ((Term.compare (Term.fuel full acc) full acc = .eq ∧ acc' = acc) ∨
        (Term.compare (Term.fuel full acc) full acc ≠ .eq ∧ ∃ s : Bool,
          (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_pair_projection_keeps_full_fst?/2» (D (n + 2)) (Term.list P)
            (.tuple #[.integer k, tag, fieldsTerm l]) = .ok (boolAtom s)) ∧
          ((s = Bool.true ∧ acc' = full) ∨ (s = Bool.false ∧ ∃ Q,
            (∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«map_remove_negative/3» (D (n + 2)) (Term.list P) field
              (.tuple #[.integer k, tag, fieldsTerm l]) = .ok (Term.list Q)) ∧
            ∀ n, K + 4 ≤ n → Erlang.lists.«foldl/3» (D (n + 2))
              (.function false "Elixir.Module.Types.Descr" "-map_split_key_line/5-fun-0-" 2 #[])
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
  obtain ⟨c, hc, rc, sc⟩ := field_opt_union_valUni (den := den) rfl rfl
    (lvl_le mono (Nat.zero_le j) (inB h₁)) h₂ [] (ops j (by omega))
  have rc' : ∀ n, K + 4 ≤ n → Elixir.Module.Types.Descr.«field_opt_union/3» (D (n + 2)) (.tuple #[t₁, boolAtom o₁])
      (.tuple #[t₂, boolAtom o₂]) (.map []) = .ok (.tuple #[c, boolAtom (o₁ || o₂)]) := fun n hn => rc _ (by omega)
  by_cases eq : Term.compare (Term.fuel (.tuple #[c, boolAtom (o₁ || o₂)]) (.tuple #[t₂, boolAtom o₂]))
      (.tuple #[c, boolAtom (o₁ || o₂)]) (.tuple #[t₂, boolAtom o₂]) = .eq
  · refine ⟨_, _, rc', Or.inl ⟨eq, rfl⟩, fv_lvl mono (by omega) ha₀, fun o => ⟨Or.inl, fun h => h.elim id fun ⟨w, hf, _⟩ => ?_⟩⟩
    exact (@fieldSem_cmpL F V den resp (j + 1) j _ _ _ _ hc h₂ eq o).mp ((sc o).mpr (Or.inl hf))
  obtain ⟨s, rs, ss⟩ := bool_unifPK (K := K + 4) fun m hm => mkeeps_fullO (den := den) ob mz (m := m) hm P hP hPr sl hr sr nr
  cases s
  · obtain ⟨Q, rQ, qQ, -, -, lQ, sQ⟩ := mproject_pairsOU ob mz P hP hv₀ hr nr'
    obtain ⟨u, hu, ru, su⟩ := munion_fieldsPK mono inB ops Q (fun p mp => by
      obtain ⟨f, b, e, hf, -⟩ := qQ p mp
      exact ⟨f, b, e, hf⟩) ha₀ (by omega)
    refine ⟨_, u, rc', Or.inr ⟨eq, Bool.false, fun n hn => rs _ (by omega), Or.inr ⟨rfl, Q,
      fun n hn => rQ _ (by omega), fun n hn => ru (n + 1) (by omega)⟩⟩, fv_lvl mono (by omega) hu, fun o => ?_⟩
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
    refine ⟨_, _, rc', Or.inr ⟨eq, Bool.true, fun n hn => rs _ (by omega), Or.inl ⟨rfl, rfl⟩⟩,
      ⟨c, _, rfl, lvl_le mono (by omega) hc⟩, fun o => ?_⟩
    rw [sc, or_comm]
    refine or_congr Iff.rfl ⟨fun hy => ⟨w₀, hy, hw₀, fun p mp hp => ?_⟩, fun ⟨_, hy, _⟩ => hy⟩
    obtain ⟨f, nb, rfl, -, hnb⟩ := hp
    rw [out _ mp f nb rfl] at hnb
    cases hnb

/-- `mline_stepL`, the same at every call depth from a bound on. -/
theorem mline_stepPK (a : String) {L : Term} (hL : MLine B L)
    (ne : ∃ w, InMLine den L w) {acc : Term} {j : Nat} (ha : FieldValue (F j) acc) (hj : j + lineCost L ≤ M) :
    ∃ acc', (∀ n, K + 4 ≤ n → (D (n + 3)).pure
        (.function false "Elixir.Module.Types.Descr" "-map_dnf_fetch_static/2-fun-0-" 2 #[.atom a])
        #[L, acc] = .ok acc') ∧ FieldValue (F (j + lineCost L)) acc' ∧
      ∀ o, FieldSem den acc' o ↔ FieldSem den acc o ∨ LongM den L a o := by
  obtain ⟨tag, l, negs, rfl, g, sl, lits⟩ := hL
  rw [lineCost_eq] at hj ⊢
  obtain ⟨w₀, hw₀⟩ := ne
  obtain ⟨hm₀, hn₀⟩ := inMLine_iff.mp hw₀
  obtain ⟨k, run, ⟨f, b, ef', hf, hb⟩, rest, sem⟩ := pop_pairO (den := den) ob g sl a
  simp only [Term.tuple.injEq] at ef'
  obtain ⟨rfl, rfl, -⟩ := ef'
  have split₀ := (msem_atO ob g l a w₀).mp hm₀
  have pureE : ∀ n, (D (n + 3)).pure (.function false "Elixir.Module.Types.Descr" "-map_dnf_fetch_static/2-fun-0-" 2
      #[.atom a]) #[.tuple #[tag, fieldsTerm l, Term.list negs], acc] =
      Elixir.Module.Types.Descr.«-map_dnf_fetch_static/2-fun-0-/3» (D (n + 2)) (.atom a)
        (.tuple #[tag, fieldsTerm l, Term.list negs]) acc := fun n => by
    rw [Erlang.program.«Elixir.Module.Types.Descr:-map_dnf_fetch_static/2-fun-0-/2».pure]
  by_cases nn : negs = []
  · subst nn
    obtain ⟨t₁, o₁, e₁, h₁⟩ := hf
    obtain ⟨t₂, o₂, e₂, h₂⟩ := ha
    obtain ⟨c, hc, rc, sc⟩ := field_opt_union_valUni (den := den) e₁ e₂
      (lvl_le mono (Nat.zero_le j) (inB h₁)) h₂ [] (ops j (by simp at hj; omega))
    refine ⟨.tuple #[c, boolAtom (o₁ || o₂)], fun n hn => ?_, ⟨c, _, rfl, lvl_le mono (by simp) hc⟩, fun o => ?_⟩
    · rw [pureE]
      simp [Elixir.Module.Types.Descr.«-map_dnf_fetch_static/2-fun-0-/3»,
        Elixir.Module.Types.Descr.«map_split_key_line/5», run, rc (n + 2) (by omega)]
    · rw [sc, or_comm]
      refine or_congr Iff.rfl ⟨fun ho => long_of_restO ob a g (P := []) (by simp) (fun w => by simp) ho split₀.2
        (by simp), ?_⟩
      rintro ⟨w, hw, rfl⟩
      exact ((msem_atO ob g l a w).mp (inMLine_iff.mp hw).1).1
  · have nnil : Term.list negs ≠ .nil := by cases negs <;> simp_all [Term.list]
    obtain ⟨r, rr, ⟨rfl, N, mN, hN⟩ | ⟨P, rfl, hP, lP, sP⟩⟩ := msplit_negsO (den := den) ob a negs lits []
    · refine ⟨acc, fun n hn => ?_, fv_lvl mono (Nat.le_add_right _ _) ha, fun o => ⟨fun h => Or.inl h, fun h => h.elim id fun ⟨w, hw, _⟩ =>
        absurd (hN w) ((inMLine_iff.mp hw).2 N mN)⟩⟩
      rw [pureE]
      simp only [Elixir.Module.Types.Descr.«-map_dnf_fetch_static/2-fun-0-/3»]
      rw [Elixir.Module.Types.Descr.«map_split_key_line/5».eq_def]
      split
      · exact absurd ‹_› nnil
      · simp [run, Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr]
    simp only [List.append_nil] at rr
    have hPr : ∀ p ∈ P, MRestLit B den p := fun p mp => by
      obtain ⟨-, f, k, ntag, nl, rfl, -, snl, -, rest⟩ := hP p mp
      exact ⟨f, k, ntag, nl, rfl, snl, rest⟩
    obtain ⟨full, acc', rfull, hrun, hacc, sacc⟩ := mproj_valuePK ob mz mono inB ops resp P (fun p mp => (hP p mp).1)
      hPr (fieldsV_eraseKey (a := a) sl) hb rest ⟨_, split₀.2⟩ hf ha (j := j) (by rw [lP]; omega)
    refine ⟨acc', fun n hn => ?_, fv_lvl mono (by rw [lP]; omega) hacc, fun o => ?_⟩
    · rw [pureE]
      simp only [Elixir.Module.Types.Descr.«-map_dnf_fetch_static/2-fun-0-/3»]
      rw [Elixir.Module.Types.Descr.«map_split_key_line/5».eq_def]
      split
      · exact absurd ‹_› nnil
      · have rfull := rfull n hn
        rcases hrun with ⟨eq, rfl⟩ | ⟨ne, s, rk, ⟨rfl, rfl⟩ | ⟨rfl, Q, rQ, rf⟩⟩
        · cases P with
          | nil => simp [run, Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr, rfull,
              Erlang.erlang.«==/2», eq, Term.list]
          | cons p P => simp [run, Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr, rfull,
              Erlang.erlang.«==/2», eq, Term.list]
        · have rk := rk n hn
          cases P with
          | nil => simp [run, Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr, rfull,
              Erlang.erlang.«==/2», ne, rk, Lynx.Term.isMember, boolAtom, Term.list, Erlang.erlang.«/=/2», Lynx.Except.andAlso]
          | cons p P => simp [run, Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr, rfull,
              Erlang.erlang.«==/2», ne, rk, Lynx.Term.isMember, boolAtom, Term.list, Erlang.erlang.«/=/2», Lynx.Except.andAlso]
        · have rk := rk n hn
          have rQ := rQ n hn
          have rf := rf n hn
          cases P with
          | nil => simp [run, Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr, rfull,
              Erlang.erlang.«==/2», ne, rk, rQ, rf, Lynx.Term.isMember, boolAtom, Term.list, Erlang.erlang.«/=/2», Lynx.Except.andAlso]
          | cons p P => simp [run, Elixir.Module.Types.Descr.«map_split_negative_pairs_key/2», rr, rfull,
              Erlang.erlang.«==/2», ne, rk, rQ, rf, Lynx.Term.isMember, boolAtom, Term.list, Erlang.erlang.«/=/2», Lynx.Except.andAlso]
    · rw [sacc]
      refine or_congr Iff.rfl ⟨fun ⟨w', hf', hr', out⟩ => long_of_restO ob a g hP sP hf' ((rest w').mp hr') out, ?_⟩
      rintro ⟨w, hw, rfl⟩
      obtain ⟨hmw, hnw⟩ := inMLine_iff.mp hw
      obtain ⟨hfw, hrw⟩ := (msem_atO ob g l a w).mp hmw
      exact ⟨eraseK a w, hfw, (rest _).mpr hrw, fun p mp hp => by
        obtain ⟨N, mN, hN⟩ := (sP w).mpr ⟨p, mp, hp⟩
        exact hnw N mN hN⟩

/-- `mdnf_fetchL`, the same at every call depth from a bound on. -/
theorem mdnf_fetchPK (a : String) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hM : fcost lines ≤ M) :
    ∃ Fv, (∀ n, K + 4 ≤ n →
        Elixir.Module.Types.Descr.«map_dnf_fetch_static/2» (D (n + 3)) (Term.list lines) (.atom a) = .ok Fv) ∧
      FieldValue (F (fcost lines)) Fv ∧ ∀ o, FieldSem den Fv o ↔ ∃ L ∈ lines, LongM den L a o := by
  obtain ⟨Fv, ⟨hF, sF⟩, run⟩ := foldl_rel_atBU (K := K + 7) "Elixir.Module.Types.Descr" "-map_dnf_fetch_static/2-fun-0-"
    #[.atom a] (fun pre acc => FieldValue (F (fcost pre)) acc ∧ ∀ o, FieldSem den acc o ↔ ∃ L ∈ pre, LongM den L a o) lines
    (fun pre L acc ⟨rst, ex⟩ ⟨ha, sa⟩ => by
      have mL : L ∈ lines := by rw [← ex]; simp
      have cost : fcost pre + lineCost L + fcost rst = fcost lines := by
        rw [← ex, fcost_append, fcost_cons]; omega
      obtain ⟨acc', run, hacc, sacc⟩ := mline_stepPK ob mz mono inB ops resp a (hl L mL).1 (hl L mL).2 ha (by omega)
      refine ⟨acc', ⟨by rw [fcost_append, fcost_cons, show fcost [] = 0 from rfl, Nat.add_zero]; exact hacc, fun o => ?_⟩,
        fun m hm => ?_⟩
      · rw [sacc, sa]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro (⟨L', mL', h⟩ | h)
          · exact ⟨L', Or.inl mL', h⟩
          · exact ⟨L, Or.inr rfl, h⟩
        · rintro ⟨L', mL' | rfl, h⟩
          · exact Or.inl ⟨L', mL', h⟩
          · exact Or.inr h
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
        exact run k (by omega))
    _ ⟨(let ⟨t, o, e, ht⟩ := (none_fieldO (den := den) ob).1; ⟨t, o, e, inB ht⟩ : FieldValue (F 0) _), fun o => by simp [(none_fieldO (den := den) ob).2 o]⟩
  exact ⟨Fv, fun n hn => by simpa [Elixir.Module.Types.Descr.«map_dnf_fetch_static/2»] using run (n + 3) (by omega),
    hF, sF⟩

end

end Elixir.STTDescrProofsTest.Nest
