module

public import Erlang.program
public import RecGroupFold

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Deleting elements from the tuples of the types of a recursive group. `tuple_delete_static/2` folds
`opt_tuple_union/2` over the remaining tuples of the lines of the tuple field: the remaining tuples are tuples of the
input's element types (plain operations keep them there), but the accumulator holds tuples whose elements were fused,
each union fusing elements of a class into a class some depths up (`td_fuseAt`). So the accumulator climbs a second
family of leveled classes `G`, one level per union, as many as the pieces of the lines (`dsum`), fixed by the lines,
which are the same at every call depth; the projections of the lines with negations climb the levels `F` of the
fetch, as in `RecGroupFold`.

* `delete_stepL`/`delete_staticL`: leveled copies of the phase-1 `delete_step`/`delete_static`.
* `group_del_setup`: the levels of `group_fold_setup` and, for any number of unions `U`, levels `G` of the types of
  a group with element fusions between consecutive levels, and a class `Tz` holding the maps over the top level. -/

/-! Changing the class of tuple fields. -/

section
variable {E E' : Term → Prop} {V : Type} {den den' : Term → V → Prop}

theorem tupleLit_mono (sub : ∀ {a}, E a → E' a) {t : Term} (ht : TupleLit E t) : TupleLit E' t :=
  let ⟨k, tag, l, e, g, hl⟩ := ht; ⟨k, tag, l, e, g, fun x mx => sub (hl x mx)⟩

theorem tfield_up (sub : ∀ {a}, E a → E' a) {x : Term} (fx : TField E x) : TField E' x :=
  OField.mono (fun _ h => TLit.mono (fun _ h => sub h) h) fx

/-- Tuple fields over a class hold the same tuples over a larger class, when both respect equal types. -/
theorem denTF_classUp (sub : ∀ {a}, E a → E' a)
    (r : ∀ {e e' : Term} {v : V}, E e → E e' → compare (fuel e e') e e' = .eq → den e' v → den e v)
    (r' : ∀ {e e' : Term} {v : V}, E' e → E' e' → compare (fuel e e') e e' = .eq → den e' v → den e v)
    {x : Term} (fx : TField E x) (v : List V) : denTF E' den x v = denTF E den x v := by
  rcases fx with ⟨k, rfl⟩ | wx
  · rw [denTF_top, denTF_top]
  · rw [denTF_bdd (wx.mono fun t ht => TLit.mono (fun _ h => sub h) ht), denTF_bdd wx]
    refine eval_ext wx fun t ht => ?_
    have h₁ := valT_iffR (E := E) (den := den) (fun _ _ _ a b c d => r a b c d) (v := v) ht.1.1
    have h₂ := valT_iffR (E := E') (den := den) (fun _ _ _ a b c d => r' a b c d) (v := v) (tupleLit_mono sub ht.1.1)
    cases e₁ : valT E den v t <;> cases e₂ : valT E' den v t <;> simp_all

/-- Element fusions hold the values `den'` says, when it agrees with `den` on the classes. -/
theorem FuseAt.transferD {Ein E : Term → Prop} {K : Nat} (fu : FuseAt Ein E V den K)
    (hin : ∀ e, Ein e → ∀ w, den e w ↔ den' e w) (h : ∀ e, E e → ∀ w, den e w ↔ den' e w) :
    FuseAt Ein E V den' K where
  fuseU := fun {_ _} n pa pb ne => by
    obtain ⟨r, run, hr⟩ := fu.fuseU n pa pb ne
    refine ⟨r, run, hr.imp id fun ⟨er, sem⟩ => ⟨er, fun v => ?_⟩⟩
    rw [← h _ er, ← hin _ pa, ← h _ pb]; exact sem v

end

/-- A bound covering finitely many indexes. -/
theorem bound_upto (P : Nat → Nat → Prop) (mono : ∀ {j K K'}, K ≤ K' → P j K → P j K') (h : ∀ j, ∃ K, P j K) :
    ∀ U, ∃ K, ∀ j, j ≤ U → P j K
  | 0 => by
    obtain ⟨K, hK⟩ := h 0
    refine ⟨K, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact hK
  | U + 1 => by
    obtain ⟨K, hK⟩ := bound_upto P mono h U
    obtain ⟨K', hK'⟩ := h (U + 1)
    refine ⟨max K K', fun j hj => ?_⟩
    by_cases hj' : j ≤ U
    · exact mono (Nat.le_max_left _ _) (hK j hj')
    · obtain rfl : j = U + 1 := by omega
      exact mono (Nat.le_max_right _ _) hK'

/-! The pieces of the lines of a tuple field: the unions `tuple_delete_static/2` makes on a line. -/

/-- The unions `tuple_delete_static/2` makes on a line, at most. -/
def dcost : Term → Nat
  | .tuple ⟨[_, _, negs]⟩ => 2 ^ tlen negs
  | _ => 0

theorem dcost_eq (a b : Term) (negs : List Term) : dcost (.tuple #[a, b, Term.list negs]) = 2 ^ negs.length := by
  simp [dcost, tlen_list]

/-- The unions `tuple_delete_static/2` makes on lines, at most. -/
def dsum (lines : List Term) : Nat := (lines.map dcost).sum

theorem dsum_append (P Q : List Term) : dsum (P ++ Q) = dsum P + dsum Q := by
  simp [dsum]

theorem dsum_cons (L : Term) (P : List Term) : dsum (L :: P) = dcost L + dsum P := by
  simp [dsum]

theorem dsum_single (L : Term) : dsum [L] = dcost L := by
  simp [dsum]

/-! The leveled deletion. -/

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

/-- `tuple_pair_projection_keeps_full_snd?/2` checks for a value outside every negated pair, climbing one level per
pair and one for the difference. -/
theorem keeps_sndL (P : List Term) (hP : ∀ p ∈ P, PairOk B p) (hPM : P.length + 1 ≤ M)
    {value : Term} (hv : F 0 value) : ∃ s : Bool,
      (∀ n, K ≤ n → Elixir.Module.Types.Descr.«tuple_pair_projection_keeps_full_snd?/2» (D (n + 1)) (Term.list P) value =
        .ok (boolAtom s)) ∧ (s = Bool.true ↔ ∃ y, den value y ∧ ∀ p ∈ P, ∀ f nb, p = .tuple #[f, nb] → ¬den f y) := by
  refine bool_unif (f := fun n => Elixir.Module.Types.Descr.«tuple_pair_projection_keeps_full_snd?/2» (D (n + 1))
    (Term.list P) value) fun n hn => ?_
  obtain ⟨u, ⟨hu, su⟩, run⟩ := foldl_rel_atB (m := n + 1) "Elixir.Module.Types.Descr"
    "-tuple_pair_projection_keeps_full_snd?/2-fun-0-" #[]
    (fun pre a => F pre.length a ∧ ∀ y, den a y ↔ ∃ p ∈ pre, ∃ f b, p = .tuple #[f, b] ∧ den f y) P
    (fun pre x a ⟨rst, ex⟩ ⟨ha, sa⟩ => by
      have mx : x ∈ P := by rw [← ex]; simp
      have hj : pre.length < M := by
        have := congrArg List.length ex; simp at this; omega
      obtain ⟨f, b, rfl, hf, -⟩ := hP x mx
      obtain ⟨c, hc, rc, sc⟩ := (ops pre.length hj).opt_union (lvl_le mono (Nat.zero_le _) (inB hf)) ha hn
      refine ⟨c, ⟨by simpa using hc, fun y => ?_⟩, ?_⟩
      · rw [sc, sa]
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
      · rw [Erlang.program.«Elixir.Module.Types.Descr:-tuple_pair_projection_keeps_full_snd?/2-fun-0-/2».pure]
        simpa [Elixir.Module.Types.Descr.«-tuple_pair_projection_keeps_full_snd?/2-fun-0-/2»,
          Elixir.Module.Types.Descr.«opt_union/2»] using rc)
    (.map []) ⟨inB ob.none, fun y => by simp [ob.den_none y]⟩
  obtain ⟨d, hd, rd, sd⟩ := (ops P.length (by omega)).opt_diff (lvl_le mono (Nat.zero_le _) hv) hu
    (show K ≤ n + 1 by omega)
  obtain ⟨e, re, se⟩ := emp hd
  refine ⟨!e, ?_, ?_⟩
  · cases e <;> simp [Elixir.Module.Types.Descr.«tuple_pair_projection_keeps_full_snd?/2», run,
      Elixir.Module.Types.Descr.«opt_difference/2», rd, re (n + 1) (by omega), Erlang.erlang.«not/1», boolAtom]
  · cases e
    · simp only [Bool.not_false, true_iff]
      obtain ⟨y, hy⟩ := Classical.not_forall.mp (mt se.mpr (by simp))
      rw [Classical.not_not, sd, su] at hy
      refine ⟨y, hy.1, fun p mp f nb e hf => hy.2 ⟨p, mp, f, nb, e, hf⟩⟩
    · simp only [Bool.not_true, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro y hy none
      have := (se.mp rfl) y
      rw [sd, su] at this
      apply this ⟨hy, ?_⟩
      rintro ⟨p, mp, f, nb, e, hf⟩
      exact none p mp f nb e hf

end

section
include ob gmono gB gob gfu tB

omit gfu in
/-- The tuples of a tuple field of the element types, over the top union level. -/
theorem denB_up {x : Term} (fx : TField B x) (w : List V) : denTF (G U) den' x w = denTF B den x w := by
  exact (denTF_classUp (E := B) (E' := G U) (den := den') (fun h => lvl_le gmono (Nat.zero_le _) (gB h))
    (fun he he' c d => ((ob.transferD tB).resp he he' c d)) (fun he he' c d => (gob U (Nat.le_refl _)).resp he he' c d)
    fx w).trans (denTF_congrE tB x w).symm

omit ob gB tB in
/-- One union of the fold, one level up. -/
theorem union_stepG {j : Nat} (hj : j < U) {x y : Term} (hx : TField (G j) x)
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

omit resp in
/-- One step of `tuple_delete_static/2`: a line without the element at an index, united with an accumulator of a union
level, as many levels up as the pieces of the line. -/
theorem delete_stepL (i : Nat) {L : Term} (hL : TLine B L)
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
    obtain ⟨r, rr, tr, sr⟩ := union_stepG gmono gob gfu (j := j) (by simp at hjU; omega)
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
    obtain ⟨P, rP, okP, semP, lenP⟩ := split_pairsO (den := den) ob (N :: negs) lits i
    simp only [List.length_cons] at lenP hLM hjU ⊢
    have p2 : 2 ^ P.length ≤ 2 ^ (negs.length + 1) := Nat.pow_le_pow_right (by omega) lenP
    have p1 := Nat.two_pow_pos P.length
    obtain ⟨s, rs, ss⟩ := keeps_sndL ob mono inB ops emp P okP (by omega) (inB hv)
    have line : ∀ v₁ y v₂, List.length v₁ = i → (InLine den (.tuple #[.atom tag, Term.list l, Term.list (N :: negs)])
        (v₁ ++ y :: v₂) ↔ (den value y ∧ denTF B den rest (v₁ ++ v₂) = Bool.true) ∧
          ¬∃ p ∈ P, PairIn B den p y (v₁ ++ v₂)) := by
      intro v₁ y v₂ l₁
      rw [inLine_iff, sem v₁ y v₂ l₁, pairIn_iff, ← semP v₁ y v₂ l₁]
      simp only [not_exists, not_and]
    cases s
    · obtain ⟨Q, rQ, qQ, sQ, fQ, lQ⟩ := project_pairsL ob tz mono inB ops emp P okP (by omega) (inB hv) hr
        ⟨w₀, hw₀⟩
      have fQ := fQ ⟨y₀, hy₀⟩
      obtain ⟨u, ⟨tu, su⟩, ru⟩ := foldl_rel_atBU (K := K + 1) "Elixir.Module.Types.Descr" "-tuple_delete_static/2-fun-0-" #[]
        (fun pre a => TField (G (j + pre.length)) a ∧ ∀ w, denTF (G U) den' a w = Bool.true ↔
          denTF (G U) den' acc w = Bool.true ∨ ∃ p ∈ pre, ∃ f b, p = .tuple #[f, b] ∧ denTF B den b w = Bool.true) Q
        (fun pre x a ⟨rst, ex⟩ ⟨ta, sa⟩ => by
          have mx : x ∈ Q := by rw [← ex]; simp
          have len : pre.length + 1 + rst.length = Q.length := by rw [← ex]; simp; omega
          obtain ⟨f, b, rfl, -, hb, -⟩ := qQ x mx
          obtain ⟨c, rc, tc, sc⟩ := union_stepG gmono gob gfu (j := j + pre.length) (by omega)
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
      obtain ⟨r, rr, tr, sr⟩ := union_stepG gmono gob gfu (j := j) (by omega)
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

omit resp in
/-- `tuple_delete_static/2` removes the element at an index from every tuple of a tuple field with long tuples, in the
top union level, once the levels cover the lines of the field. -/
theorem delete_staticL {Y : List (Term × Term)} {b : Term}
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
      obtain ⟨c, rc, tc, sc⟩ := delete_stepL ob tz mono inB ops emp gmono gB gob gfu tB i hL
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


/-! The levels of the deletion over a recursive group. -/

theorem TupEx.mono {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K K' : Nat} (tz : TupEx E V den K)
    (le : K ≤ K') : TupEx E V den K' := fun fx =>
  let ⟨b, run, ex⟩ := tz fx; ⟨b, fun m hm => run m (by omega), ex⟩

section
variable {Nd L : List Term} {N : Nat}

/-- Hashed nested types whose arrows are between types of a depth are types of the group of a larger depth. -/
theorem tdFA_tda {a : Nat} : ∀ {k : Nat} {x : Term}, TD (FA Nd L N a) Nd L N k x → HashD N (· ∈ L) x →
    TDA Nd L N (a + 1 + k) x
  | 0, x, h, hx => by
    rcases h.2 with rfl | mn | ⟨M, rfl, sM⟩
    · exact tda_term _
    · exact tda_mono (Nat.zero_le _) (tda_zero ⟨h.1, Or.inr (Or.inl mn)⟩)
    · exact tda_map (d := a) (sM.mono_el fun e he => tda_mono (Nat.zero_le a) (tda_zero (e0_eld he))) hx
  | k + 1, x, Or.inl h, hx => tda_mono (by omega) (tdFA_tda h hx)
  | k + 1, x, Or.inr h, hx => by
    obtain ⟨M, e, sM⟩ := h
    subst e
    have s2 := descrC_hashD sM hx
    exact tda_map (d := a + 1 + k) ((s2.mono_el fun e he => tdFA_tda he.1 he.2).mono_fun
      fun f => FunA.mono (fun e he => tda_mono (by omega) he) f) hx

/-- The values of a type of a group do not depend on the depth giving the semantics. -/
theorem gden_up (pkL : ∀ d, ∃ K, GPkgL Nd L N d K) {d d' : Nat} (le : d ≤ d') {x : Term} (hx : TDA Nd L N d x)
    (w : GW) : GDen Nd L N d x w ↔ GDen Nd L N d' x w := by
  obtain ⟨K, pl⟩ := pkL d
  obtain ⟨K', pl'⟩ := pkL d'
  exact gdw_transferA pl.gc pl'.gc (fun h => tda_mono le h) hx w

end

/-- The levels of the deletion over a group, with lookup-congruent fold levels, and the maps over the top union level
types of the group of any large enough depth. -/
def DLevC (Nd L : List Term) (N : Nat) : Prop :=
  ∀ d M U, ∃ (K Kp Kl Kg Kz : Nat) (Fn Ty Tp Tz : Term → Prop)
    (F G : Nat → Term → Prop),
    SPkg Fn Nd Ty nodeExp K ∧ SPkg Fn Nd Tp nodeExp Kp ∧ (∀ {x}, Ty x → Tp x) ∧
    (∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd Tp x w) ∧ (∀ {x}, MapC Fn Ty x → Tp x) ∧
    (∀ {i a}, F i a → F (i + 1) a) ∧ (∀ i, F i (.atom "term")) ∧ (∀ i, F i (.map [])) ∧
    (∀ {a}, TDA Nd L N d a → F 0 a) ∧ (∀ {i a}, F i a → Ty a) ∧
    (∀ i {A B : List (Term × Term)}, F i (.map B) → (∀ q, mapLookup A q = mapLookup B q) → F i (.map A)) ∧
    (∀ i, i < M → OptAt (F i) (F i) (F (i + 1)) GW (gdw Ty Nd nodeExp) Kl []) ∧
    (∀ {x}, TDA Nd L N d x → ∀ w, GDen Nd L N d x w ↔ TDen Nd Ty x w) ∧
    (∀ {j a}, G j a → G (j + 1) a) ∧ (∀ {a}, Ty a → G 0 a) ∧
    (∀ j, j ≤ U → OptBase (G j) GW (TDen Nd (G U)) Kg) ∧
    (∀ j, j < U → FuseAt (G j) (G (j + 1)) GW (TDen Nd (G U)) Kg) ∧
    (∀ {x}, Ty x → ∀ w, TDen Nd Ty x w ↔ TDen Nd (G U) x w) ∧
    SPkg Fn Nd Tz nodeExp Kz ∧ (∀ {x}, G U x → Tz x) ∧ (∀ {x}, MapC Fn (G U) x → Tz x) ∧
    (∀ {x}, G U x → ∀ w, TDen Nd (G U) x w ↔ TDen Nd Tz x w) ∧
    ∃ Bz, ∀ {x}, Tz x → HashD N (· ∈ L) x → ∀ j, Bz ≤ j → TDA Nd L N j x ∧
      ∀ w, TDen Nd Tz x w ↔ GDen Nd L N j x w

/-- The levels of the deletion over a group, with lookup-congruent fold levels and unfolding of nodes, and hashed maps
over the top union level are types of the group of any large enough depth, with the same values. -/
theorem group_del_setup {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (ins : List Term) :
    ∃ (Nd L : List Term) (N : Nat), node ∈ Nd ∧ (∀ a ∈ ins, HashD N (· ∈ L) a) ∧
      (∀ d, ∃ K, GPkgL Nd L N d K) ∧
      (∀ {j a} {A : List (Term × Term)}, TDA Nd L N j a → (∀ m, 3 ≤ m → Unf (D m) a A) → TDA Nd L N j (.map A)) ∧
      DLevC Nd L N := by
  obtain ⟨k, v, S, A, rfl, env, hn, dis⟩ := recursive_node_spec cn rn
  obtain ⟨L, N, G, hx⟩ := grp_covers (k := k) env hn dis ins
  refine ⟨_, L, N, root_mem, hx, gpkgL_of G, fun ha uA => unfA G.g G.no ha uA, fun d M U => ?_⟩
  obtain ⟨C, K, Kl, F, sp, mono, fT, fN, inF, sub, cg, ops⟩ := env_levelsFAC env hn dis G.g G.no d M
  have acov := acov_env (k := k) env hn dis
  have fo := fnOk_FA G.g G.no acov d
  obtain ⟨Kp, sp'⟩ := spkg_FA G.g G.no acov d (C + 1)
  have e : d + 1 + (C + 1) = d + 1 + C + 1 := by omega
  rw [e] at sp'
  -- The union levels, `d + 2` depths apart, the gap of the element fusions.
  let dep : Nat → Nat := fun j => C + j * (d + 2)
  let Gl : Nat → Term → Prop := fun j => TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + dep j)
  have spG : ∀ j, ∃ K, SPkg (FA (groupNodes k S A v) L N d) (groupNodes k S A v) (Gl j) nodeExp K :=
    fun j => spkg_FA G.g G.no acov d (dep j)
  have gmono : ∀ {j a}, Gl j a → Gl (j + 1) a := fun {j a} h =>
    td_monoNA (show d + 1 + dep j ≤ d + 1 + dep (j + 1) by simp only [dep, Nat.succ_mul]; omega) h
  have gle : ∀ {j j' a}, j ≤ j' → Gl j a → Gl j' a := fun le h => lvl_le (F := Gl) gmono le h
  have gTy : ∀ {a}, TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + C) a → Gl 0 a :=
    fun h => td_monoNA (show d + 1 + C ≤ d + 1 + dep 0 by simp [dep]) h
  obtain ⟨KU, spU⟩ := spG U
  have each : ∀ j, ∃ Kj, (j ≤ U → OptBase (Gl j) GW (TDen (groupNodes k S A v) (Gl U)) Kj) ∧
      (j < U → FuseAt (Gl j) (Gl (j + 1)) GW (TDen (groupNodes k S A v) (Gl U)) Kj) := by
    intro j
    obtain ⟨Kj, spj⟩ := spG j
    obtain ⟨Kj', spj'⟩ := spG (j + 1)
    have ob := fo.base spj.gc (fun h => h) (fun h => td_monoNA (by simp only [dep]; omega) h) spj.tyT
    obtain ⟨Ke, fu⟩ := td_fuseAt G.g G.no fo (d + 1 + dep j) (d + 1 + dep j + (d + 1)) (by omega)
    have e : d + 1 + dep j + (d + 1) + 1 = d + 1 + dep (j + 1) := by simp only [dep, Nat.succ_mul]; omega
    rw [e] at fu
    refine ⟨Kj + 15 + Ke, fun hj => ?_, fun hj => ?_⟩
    · exact (ob.transferD fun x hx w => gdw_transferA spj.gc spU.gc (gle hj) hx w).mono (by omega)
    · refine (fu.transferD (fun x hx w => gdw_transferA spj'.gc spU.gc (gle hj) (gmono hx) w)
        (fun x hx w => gdw_transferA spj'.gc spU.gc (gle hj) hx w)).restrict id (by omega)
  obtain ⟨Kg, hg⟩ := bound_upto (fun j Kj => (j ≤ U → OptBase (Gl j) GW (TDen (groupNodes k S A v) (Gl U)) Kj) ∧
      (j < U → FuseAt (Gl j) (Gl (j + 1)) GW (TDen (groupNodes k S A v) (Gl U)) Kj))
    (fun le ⟨h₁, h₂⟩ => ⟨fun hj => (h₁ hj).mono le, fun hj => (h₂ hj).restrict id le⟩) each U
  -- The maps over the top level.
  obtain ⟨Kz, spZ⟩ := spkg_FA G.g G.no acov d (dep U + 1)
  have zU : ∀ {x}, Gl U x → TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + (dep U + 1)) x :=
    fun h => Or.inl h
  refine ⟨K, Kp, Kl, Kg, Kz, _, _, _, _, F, Gl, sp, sp',
    fun h => td_monoNA (Nat.le_succ _) h, fun hx w => gdw_transferA sp.gc sp'.gc (fun h => td_monoNA (Nat.le_succ _) h) hx w,
    fun h => Or.inr h, mono, fT, fN, inF, sub, cg, fun i hi => ?_,
    fun hx w => (tda_liftFA G.g G.no sp.gc hx).2 w, gmono, gTy, fun j hj => (hg j hj).1 hj,
    fun j hj => (hg j (by omega)).2 hj, fun hx w => gdw_transferA sp.gc spU.gc (fun h => gle (Nat.zero_le _) (gTy h)) hx w,
    spZ, zU, fun h => Or.inr h, fun hx w => gdw_transferA spU.gc spZ.gc zU hx w,
    d + 1 + (d + 1 + (dep U + 1)), fun {x} hz hh j hj => ?_⟩
  · obtain ⟨od, oi, ou⟩ := ops [] i hi
    exact OptAt.mk3 ou oi od
  · -- Hashed maps over the top level are types of the group of a larger depth, with the same values: both classes
    -- lie in a class of nested types whose arrows are those of that depth.
    have hA : TDA (groupNodes k S A v) L N j x := tda_mono (by omega) (tdFA_tda hz hh)
    obtain ⟨KA, gcA, -⟩ := gclassA G.g G.no (exp := nodeExp) j
    obtain ⟨KB, spB⟩ := spkg_FA G.g G.no acov j (d + 1 + (dep U + 1))
    have subA : ∀ {y}, TDA (groupNodes k S A v) L N j y →
        TD (FA (groupNodes k S A v) L N j) (groupNodes k S A v) L N (j + 1 + (d + 1 + (dep U + 1))) y :=
      fun h => td_monoNA (by omega) (tda_tdFA (Nat.le_succ j) h)
    have subZ : ∀ {y}, TD (FA (groupNodes k S A v) L N d) (groupNodes k S A v) L N (d + 1 + (dep U + 1)) y →
        TD (FA (groupNodes k S A v) L N j) (groupNodes k S A v) L N (j + 1 + (d + 1 + (dep U + 1))) y :=
      fun h => td_monoNA (by omega) (td_monoFA (fun f => FunA.mono (fun e he => tda_mono (by omega) he) f) h)
    exact ⟨hA, fun w => (gdw_transferA spZ.gc spB.gc subZ hz w).trans (gdw_transferA gcA spB.gc subA hA w).symm⟩

/-! `tuple_delete_at/2` on the static types of a group. -/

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

/-- `tuple_delete_at/2` on a static map type of a group: `:badtuple` on types not only of tuples, `:badindex` on types
holding a tuple too short, and otherwise the map of the tuples without the element at the index, in the top union
level, once the levels cover the lines of the tuple field. -/
theorem g_delete {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) (i : Nat)
    (hM : ∀ b, mapLookup X (.atom "tuple") = some b → Bdd (TLit (TDA Nd L N n)) b → ∀ lines,
      (∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kg + 2 ≤ m →
        Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_with_negations/1» (D m) b = .ok (Term.list lines)) →
      fcost lines ≤ M ∧ dsum lines ≤ U) :
    ∃ res, (∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kg + 5 ≤ m →
        Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map X) (.integer i) = .ok res) ∧
      ((res = .atom "badtuple" ∧ ¬TOnlyG Nd L N (n + 1) X) ∨
        (res = .atom "badindex" ∧ TOnlyG Nd L N (n + 1) X ∧ ShortG Nd L N (n + 1) X i) ∨
        (TOnlyG Nd L N (n + 1) X ∧ ¬ShortG Nd L N (n + 1) X i ∧ ∃ r, res = .map [(.atom "tuple", r)] ∧
          TField (G U) r ∧ ∀ u, denTF (G U) (TDen Nd (G U)) r u = Bool.true ↔
            ∃ v₁ y v₂, u = v₁ ++ v₂ ∧ List.length v₁ = i ∧ GDen Nd L N (n + 1) (.map X) (gwTup (v₁ ++ y :: v₂)))) := by
  have pk := pl.pk
  have sX : DescrT Nd L N n X := tda_succ_fields pk.gc.shape hX
  obtain ⟨ob, tz, ops', emp, resp⟩ := fetch_base pl sp sp' up tr mapC inF sub ops lift
  have inB : ∀ {a}, TDA Nd L N n a → F 0 a := fun h => inF (tda_mono (Nat.le_succ n) h)
  have key : ∀ b, mapLookup X (.atom "tuple") = some b →
      Elixir.Module.Types.Descr.«descr_key?/2» (.map X) (.atom "tuple") = .ok (.atom "true") := fun b hb => by
    simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key, hb, Term.true]
  cases hb : mapLookup X (.atom "tuple") with
  | none =>
    refine ⟨.atom "badtuple", fun m hm => ?_, Or.inl ⟨rfl, fun ⟨_, u, hu⟩ => gden_tup_none pl hb u hu⟩⟩
    rw [Elixir.Module.Types.Descr.«tuple_delete_at/2».eq_def]
    simp [Lynx.Except.andAlso, Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2», Int.isGE_compare,
      Erlang.maps.«take/2», sD, Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», any_key,
      hb, Elixir.Module.Types.Descr.«tuple_of_size_at_least_static?/2», Erlang.erlang.«/=/2», getMapKeys_single]
  | some b =>
    have fb : TField (TDA Nd L N n) b := fieldC_tuple (sX.fields "tuple" b hb)
    have tt : ∀ u, GDen Nd L N (n + 1) (.map X) (gwTup u) ↔ denTF (TDA Nd L N n) (TDen Nd Ty) b u = Bool.true :=
      fun u => by rw [gden_tup pk hb fb u, denTF_congrE (fun e he w => lift_down lift he w)]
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
      · refine ⟨.atom "badindex", fun m hm => ?_, Or.inr (Or.inl ⟨rfl, ok, short⟩)⟩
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
        obtain ⟨r, rr, tr', sr⟩ := delete_staticL (K := K₀ + K₀ + 3 + Kp + Kl + K + Kg) (U := U) (M := M)
          (den' := TDen Nd (G U)) (ob.mono (by omega)) (tz.mono (by omega)) mono inB
          (fun j hj => ⟨fun ha hb => (let ⟨c, hc, run, sem⟩ := (ops' j hj).opt_unionU ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩),
            fun ha hb => (let ⟨c, hc, run, sem⟩ := (ops' j hj).opt_interU ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩), fun ha hb => (let ⟨c, hc, run, sem⟩ := (ops' j hj).opt_diffU ha hb; ⟨c, hc, fun m hm => run m (by omega), sem⟩)⟩)
          (fun ha => let ⟨e, re, se⟩ := emp ha; ⟨e, fun m hm => re m (by omega), se⟩) gmono
          (fun h => gTy (sub (inB h))) (fun j hj => (gob j hj).mono (by omega))
          (fun j hj => (gfu j hj).restrict id (by omega)) (fun e he w => tG (sub (inB he)) w)
          hb wb i long (fun lines r => hM b hb wb lines fun m hm => r m (by omega))
        refine ⟨_, fun m hm => ?_, Or.inr (Or.inr ⟨ok, short, r, rfl, tr', fun u => by rw [sr]; simp only [tt]⟩)⟩
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
        obtain ⟨c, sz, rc, sc, rs', ss⟩ := pre k (by omega)
        have c_true : c = Bool.true := sc.mpr ok
        subst c_true
        have sz_true : sz = Bool.true := ss.mpr fun u hu => long u hu
        subst sz_true
        rw [Elixir.Module.Types.Descr.«tuple_delete_at/2».eq_def]
        simp [Lynx.Except.andAlso, Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2», Int.isGE_compare,
          Erlang.maps.«take/2», sD, key b hb, rc, size_map _ hb, rs', boolAtom, Erlang.erlang.«/=/2», rr k (by omega)]
    · refine ⟨.atom "badtuple", fun m hm => ?_, Or.inl ⟨rfl, ok⟩⟩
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

/-! Inserting into maps of a tuple field only, over any class with the optimized operations' facts. -/

section
variable {E : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

theorem mapPut_tuple_single (r r' : Term) :
    mapPut (.atom "tuple") r' [(.atom "tuple", r)] = [(.atom "tuple", r')] := by
  simp [mapPut]

/-- `non_empty_tuple_only?/1` on a map of a tuple field only checks that the field is not empty. -/
theorem only_single (tz : TupEx E V den K) {r : Term} (fr : TField E r) {m : Nat} (hm : K ≤ m) :
    ∃ e : Bool, Elixir.Module.Types.Descr.«non_empty_tuple_only?/1» (D m) (.map [(.atom "tuple", r)]) =
      .ok (boolAtom (!e)) ∧ (e = Bool.true ↔ ∀ v, denTF E den r v = Bool.false) := by
  obtain ⟨e, re, se⟩ := tz fr
  refine ⟨e, ?_, se⟩
  simp only [Elixir.Module.Types.Descr.«non_empty_tuple_only?/1», Erlang.maps.«take/2», mapLookup,
    equalExact_eq_decide]
  cases e <;> simp [empty_none, re m hm, Lynx.Except.andAlso, Erlang.erlang.«not/1», boolAtom, Term.true]

/-- `tuple_insert_at_checked/3` on a map of a non-empty tuple field only, of tuples long enough, inserts into its
tuples. -/
theorem insert_single (ob : OptBase E V den K) (tz : TupEx E V den (K + 1)) {r : Term} (fr : TField E r)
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
    simp [Elixir.Module.Types.Descr.«descr_key?/2», Erlang.erlang.«is_map_key/2», Term.true]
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

/-! The laws of `tuple_delete_at/2`, for any recursive node. -/

/-- The lines of the tuple field of a type of a group bound the levels its deletion climbs. -/
theorem del_bound {Nd L : List Term} {N n K₀ : Nat} (pl : GPkgL Nd L N n K₀) (X : List (Term × Term)) :
    ∃ M U, ∀ b, mapLookup X (.atom "tuple") = some b → Bdd (TLit (TDA Nd L N n)) b → ∀ K' lines,
      (∀ m, K' ≤ m → Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_with_negations/1» (D m) b = .ok (Term.list lines)) →
      fcost lines ≤ M ∧ dsum lines ≤ U := by
  cases hb : mapLookup X (.atom "tuple") with
  | none => exact ⟨0, 0, fun b h => by cases h⟩
  | some b =>
    by_cases wb : Bdd (TLit (TDA Nd L N n)) b
    · obtain ⟨lines₀, r₀, -, -⟩ := dnf_negU (den := GDen Nd L N (n + 1)) pl.obE.opsU pl.obE.dopsU pl.obE.msemZ rfl wb
      refine ⟨fcost lines₀, dsum lines₀, fun b' h _ K' lines r => ?_⟩
      cases h
      have e := (r₀ (K' + K₀ + K₀ + 5) (by omega)).symm.trans (r (K' + K₀ + K₀ + 5) (by omega))
      rw [list_inj (Except.ok.inj e)]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨0, 0, fun b' h wb' => by cases h; exact absurd wb' wb⟩

/-- On a static type of tuples of a group, deleting an index and inserting any value back holds the tuples of the type
long enough. -/
theorem g_delete_sound {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple : Term} (ct : Canonical tuple)
    (h : «arrows_static?/2» tuple (.tuple #[.integer n, node]) = .ok (.atom "true")) (i : Nat) :
    ∃ B, ∀ m, B ≤ m → (∃ Z, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) tuple (.integer i) = .ok (.map Z)) →
      ∃ Z O I Y, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) tuple (.integer i) = .ok (.map Z) ∧
        Elixir.Module.Types.Descr.«open_tuple/1» (Term.list (List.replicate (i + 1) (.atom "term"))) = .ok O ∧
        Elixir.Module.Types.Descr.«opt_intersection/2» (D m) tuple O = .ok I ∧
        Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) (.map Z) (.integer i) (.atom "term") = .ok Y ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) I Y = .ok (.atom "true") := by
  obtain ⟨k₁, rot₁, key₁⟩ := open_tuple_run (List.replicate (i + 1) (.atom "term"))
    fun x mx => by rw [List.eq_of_mem_replicate mx]; exact Or.inl rfl
  obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_del_setup cn rn [tuple,
    .map [(.atom "tuple", .tuple #[.integer k₁, .atom "open", Term.list (List.replicate (i + 1) (.atom "term"))])]]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt n h ct (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL n
  have pk := pl.pk
  have hl₁ : ∀ x ∈ List.replicate (i + 1) (.atom "term"), TDA Nd L N n x := fun x mx => by
    rw [List.eq_of_mem_replicate mx]; exact tda_term n
  have tO := tda_map (descrC_leaf (Fn := FunA (TDA Nd L N n)) (Or.inl rfl) hl₁ key₁) (hx _ (by simp))
  rcases st with rfl | ⟨X, rfl, sD⟩
  · refine ⟨0, fun m _ ⟨Z, hZ⟩ => ?_⟩
    rw [Elixir.Module.Types.Descr.«tuple_delete_at/2».eq_def] at hZ
    simp at hZ
  obtain ⟨M, U, hM⟩ := del_bound pl X
  obtain ⟨K, Kp, Kl, Kg, Kz, Fn, Ty, Tp, Tz, F, G, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift,
    gmono, gTy, gob, gfu, tG, spZ, zU, mapZ, trZ, -⟩ := lev (n + 1) (M + 1) U
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kg + Kz + 5, fun m hm ⟨Z₀, hZ₀⟩ => ?_⟩
  obtain ⟨res, run, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨only, short, r, rfl, tr', sr⟩⟩ :=
    exU_at (g_delete pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG tT sD i
      (fun b hb wb lines r => let ⟨h₁, h₂⟩ := hM b hb wb _ lines r; ⟨by omega, h₂⟩)) (m := m) (by omega)
  · rw [run] at hZ₀; cases hZ₀
  · rw [run] at hZ₀; cases hZ₀
  -- The tuples of the type, all longer than the index.
  have long : ∀ u, GDen Nd L N (n + 1) (.map X) (gwTup u) → i < u.length := fun u hu =>
    Classical.byContradiction fun h' => short ⟨u, hu, by omega⟩
  obtain ⟨u₀, hu₀⟩ := only.2
  have ne : ∃ w, denTF (G U) (TDen Nd (G U)) r w = Bool.true :=
    ⟨u₀.take i ++ u₀.drop (i + 1), (sr _).mpr ⟨u₀.take i, u₀[i]'(long u₀ hu₀), u₀.drop (i + 1), rfl,
      by simp; have := long u₀ hu₀; omega, by simpa using hu₀⟩⟩
  have obU : OptBase (G U) GW (TDen Nd (G U)) (Kg + Kz) := (gob U (Nat.le_refl _)).mono (by omega)
  have tzU : TupEx (G U) GW (TDen Nd (G U)) (Kg + Kz + 1) :=
    TupEx.mono (tupEx_up spZ mapZ zU trZ (E := G U) id) (by omega)
  obtain ⟨r', rI, tr'', sr'⟩ := insert_single obU tzU tr' ne obU.term i (fun w hw => by
    obtain ⟨v₁, y, v₂, rfl, l₁, -⟩ := (sr w).mp hw
    simp; omega)
  replace rI := rI m (by omega)
  -- The intersection with the open tuple.
  obtain ⟨I, hI, rI', sI⟩ := (ops 0 (by omega)).opt_inter (inF tT) (inF tO) (show Kl ≤ m by omega)
  have tyI : Ty I := sub hI
  have zI : Tz I := zU (lvl_le gmono (Nat.zero_le _) (gTy tyI))
  have zY : Tz (.map [(.atom "tuple", r')]) := mapZ ⟨_, rfl, descrC_put descrC_nil tr''⟩
  have incl : TSub Nd Tz I (.map [(.atom "tuple", r')]) := by
    intro w hw
    have hw' : TDen Nd Ty I w := (tG tyI w).mpr ((trZ (lvl_le gmono (Nat.zero_le _) (gTy tyI)) w).mpr hw)
    obtain ⟨hX, -⟩ := (sI w).mp hw'
    have hX := (lift tT w).mpr hX
    obtain ⟨u, rfl⟩ := only.1 _ hX
    rw [tden_field spZ zU trZ (E := G U) id tr'' u, sr']
    have lu := long u hX
    refine ⟨u.take i, u[i], u.drop (i + 1), by simp, by simp; omega, (gob U (Nat.le_refl _)).den_term _, ?_⟩
    exact (sr _).mpr ⟨u.take i, u[i], u.drop (i + 1), rfl, by simp; omega, by simpa using hX⟩
  refine ⟨_, _, I, _, run, rot₁, by simpa [Elixir.Module.Types.Descr.«opt_intersection/2»] using rI',
    by rw [insert_at_static _ _ _ (Or.inl rfl)]; exact rI, ?_⟩
  rw [sub2_eq, g_sub3T spZ zI zY (by omega), bp_true.mpr incl]
  rfl
end Elixir.STTDescrProofsTest.Nest

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! The laws of `tuple_delete_at/2` and `tuple_replace_at/3` for any recursive node, over the union levels of
`RecGroupDelete`: the results are maps over the top union level, compared in the class `Tz` of those maps. -/

/-- `tuple_delete_at/2` gives no map on a static type of a group at a negative index. -/
theorem g_delete_neg {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple : Term} (ct : Canonical tuple)
    (h : «arrows_static?/2» tuple (.tuple #[.integer n, node]) = .ok (.atom "true")) {z : Int} (neg : z < 0)
    (d : Dispatcher) : ¬∃ Z, Elixir.Module.Types.Descr.«tuple_delete_at/2» d tuple (.integer z) = .ok (.map Z) := by
  obtain ⟨Nd, L, N, mt, hx, -⟩ := recursive_group_pkgL cn rn [tuple]
  have : ¬0 ≤ z := by omega
  rintro ⟨Z, hZ⟩
  rcases (arrows_static_tda cn mt n h ct (hx _ (by simp))).2 with rfl | ⟨X, rfl, -⟩
  · rw [Elixir.Module.Types.Descr.«tuple_delete_at/2».eq_def] at hZ
    simp at hZ
  · rw [Elixir.Module.Types.Descr.«tuple_delete_at/2».eq_def] at hZ
    simp [Lynx.Except.andAlso, Erlang.erlang.«is_integer/1», Erlang.erlang.«>=/2», Int.isGE_compare, this] at hZ

/-! Replacing elements of the tuples of the static types of a group. -/

/-- Maps of a tuple field only hold only tuples. -/
theorem tden_single_tuple {Fn : Term → Prop} {Nd : List Term} {Tz : Term → Prop} {Kz : Nat}
    (spZ : SPkg Fn Nd Tz nodeExp Kz) {x : Term} {w : GW}
    (hw : TDen Nd Tz (.map [(.atom "tuple", x)]) w) : ∃ u, w = gwTup u := by
  by_cases ht : (gptW Tz Nd nodeExp w).1.1 = "tuple"
  · exact gw_tuple ht
  · rw [TDen, gdw_map_iff spZ.gc] at hw
    simp [mapLookup, ht, dn_none] at hw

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

omit sp' up tr mapC ops gob gfu spZ zU mapZ trZ sp mono pl in
/-- The types of a group one depth down lie in the top union level, with the same values. -/
theorem g_top_down {e : Term} (he : TDA Nd L N n e) :
    G U e ∧ ∀ y, GDen Nd L N (n + 1) e y ↔ TDen Nd (G U) e y := by
  have te : Ty e := sub (inF (tda_mono (Nat.le_succ n) he))
  exact ⟨lvl_le gmono (Nat.zero_le _) (gTy te), fun y => (lift_down lift he y).trans (tG te y)⟩

omit sp' up tr mapC ops gob gfu spZ mapZ pl sp mono in
/-- The types of a group lie in the class of the maps over the top union level, with the same values. -/
theorem g_top {e : Term} (he : TDA Nd L N (n + 1) e) :
    Tz e ∧ ∀ y, GDen Nd L N (n + 1) e y ↔ TDen Nd Tz e y := by
  have te : Ty e := sub (inF he)
  have ge : G U e := lvl_le gmono (Nat.zero_le _) (gTy te)
  exact ⟨zU ge, fun y => (lift he y).trans ((tG te y).trans (trZ ge y))⟩

/-- `tuple_replace_at/3` on a static map type of a group: `:badtuple` on types not only of tuples, `:badindex` on types
holding a tuple too short, and otherwise the map of the tuples with the element at the index set to a value of the
type, over the top union level. -/
theorem g_replace {X : List (Term × Term)} (hX : TDA Nd L N (n + 1) (.map X))
    (sD : mapLookup X (.atom "dynamic") = none) (i : Nat) {x : Term} (hx : TDA Nd L N n x)
    (sx : x = .atom "term" ∨ ∃ Z, x = .map Z ∧ mapLookup Z (.atom "dynamic") = none)
    (hM : ∀ b, mapLookup X (.atom "tuple") = some b → Bdd (TLit (TDA Nd L N n)) b → ∀ lines,
      (∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kg + 2 ≤ m →
        Elixir.Module.Types.Descr.«tuple_bdd_to_dnf_with_negations/1» (D m) b = .ok (Term.list lines)) →
      fcost lines ≤ M ∧ dsum lines ≤ U) :
    ∃ res, (∀ m, K₀ + K₀ + 3 + Kp + Kl + K + Kg + Kz + 5 ≤ m →
        Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) (.map X) (.integer i) x = .ok res) ∧
      ((res = .atom "badtuple" ∧ ¬TOnlyG Nd L N (n + 1) X) ∨
        (res = .atom "badindex" ∧ TOnlyG Nd L N (n + 1) X ∧ ShortG Nd L N (n + 1) X i) ∨
        (TOnlyG Nd L N (n + 1) X ∧ ¬ShortG Nd L N (n + 1) X i ∧ ∃ r, res = .map [(.atom "tuple", r)] ∧
          TField (G U) r ∧ ∀ u, denTF (G U) (TDen Nd (G U)) r u = Bool.true ↔
            ∃ x' y, GDen Nd L N (n + 1) (.map X) (gwTup x') ∧ i < x'.length ∧ GDen Nd L N (n + 1) x y ∧
              u = x'.set i y)) := by
  obtain ⟨res, run, ⟨rfl, nonly⟩ | ⟨rfl, onlyX, short⟩ | ⟨onlyX, short, r, rfl, tr', sr⟩⟩ :=
    g_delete pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG hX sD i hM
  · refine ⟨_, fun m hm => ?_, Or.inl ⟨rfl, nonly⟩⟩
    simp [Elixir.Module.Types.Descr.«tuple_replace_at/3», Lynx.Except.andAlso, Erlang.erlang.«is_integer/1»,
      Erlang.erlang.«>=/2», Int.isGE_compare, run m (by omega), Lynx.Except.orElse, Erlang.erlang.«is_map/1»,
      Erlang.erlang.«==/2», pure, Except.pure]
  · refine ⟨_, fun m hm => ?_, Or.inr (Or.inl ⟨rfl, onlyX, short⟩)⟩
    simp [Elixir.Module.Types.Descr.«tuple_replace_at/3», Lynx.Except.andAlso, Erlang.erlang.«is_integer/1»,
      Erlang.erlang.«>=/2», Int.isGE_compare, run m (by omega), Lynx.Except.orElse, Erlang.erlang.«is_map/1»,
      Erlang.erlang.«==/2», pure, Except.pure]
  have long : ∀ u, GDen Nd L N (n + 1) (.map X) (gwTup u) → i < u.length := fun u hu =>
    Classical.byContradiction fun h' => short ⟨u, hu, by omega⟩
  obtain ⟨u₀, hu₀⟩ := onlyX.2
  have ne : ∃ w, denTF (G U) (TDen Nd (G U)) r w = Bool.true :=
    ⟨u₀.take i ++ u₀.drop (i + 1), (sr _).mpr ⟨u₀.take i, u₀[i]'(long u₀ hu₀), u₀.drop (i + 1), rfl,
      by simp; have := long u₀ hu₀; omega, by simpa using hu₀⟩⟩
  have obU : OptBase (G U) GW (TDen Nd (G U)) (Kg + Kz) := (gob U (Nat.le_refl _)).mono (by omega)
  have tzU : TupEx (G U) GW (TDen Nd (G U)) (Kg + Kz + 1) :=
    TupEx.mono (tupEx_up spZ mapZ zU trZ (E := G U) id) (by omega)
  obtain ⟨gx, sxU⟩ := g_top_down inF sub lift gmono gTy tG hx
  obtain ⟨r', rI, tr'', sr'⟩ := insert_single obU tzU tr' ne gx i (fun w hw => by
    obtain ⟨v₁, y, v₂, rfl, l₁, -⟩ := (sr w).mp hw
    simp; omega)
  refine ⟨_, fun m hm => ?_, Or.inr (Or.inr ⟨onlyX, short, r', rfl, tr'', fun u => ?_⟩)⟩
  · simp [Elixir.Module.Types.Descr.«tuple_replace_at/3», Lynx.Except.andAlso, Erlang.erlang.«is_integer/1»,
      Erlang.erlang.«>=/2», Int.isGE_compare, run m (by omega), Lynx.Except.orElse, Erlang.erlang.«is_map/1»,
      insert_at_static _ _ _ sx, rI m (by omega)]
  have se := fun w => (sr w).trans (split_erase (P := fun v => GDen Nd L N (n + 1) (.map X) (gwTup v)) (i := i) (w := w))
  rw [sr', ins_insert]
  constructor
  · rintro ⟨w, y, hw, lw, hy, rfl⟩
    obtain ⟨x', hx', lx', rfl⟩ := (se w).mp hw
    exact ⟨x', y, hx', lx', (sxU y).mpr hy, erase_insert lx' y⟩
  · rintro ⟨x', y, hx', lx', hy, rfl⟩
    refine ⟨x'.eraseIdx i, y, (se _).mpr ⟨x', hx', lx', rfl⟩, ?_, (sxU y).mp hy, (erase_insert lx' y).symm⟩
    rw [List.length_eraseIdx]; split <;> omega

end

/-- Deleting an index from the tuples of static types of a group is monotone. -/
theorem g_delete_subtype {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {left right : Term} (cl : Canonical left) (cr : Canonical right)
    (hl : «arrows_static?/2» left (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hr : «arrows_static?/2» right (.tuple #[.integer n, node]) = .ok (.atom "true")) (i : Nat) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«subtype?/2» (D m) left right = .ok (.atom "true") →
      (∃ Z, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) left (.integer i) = .ok (.map Z)) →
      (∃ Z, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) right (.integer i) = .ok (.map Z)) →
      ∃ ZL ZR, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) left (.integer i) = .ok (.map ZL) ∧
        Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) right (.integer i) = .ok (.map ZR) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) (.map ZL) (.map ZR) = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_del_setup cn rn [left, right]
  obtain ⟨tL, stL⟩ := arrows_static_tda cn mt n hl cl (hx _ (by simp))
  obtain ⟨tR, stR⟩ := arrows_static_tda cn mt n hr cr (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL n
  have pk := pl.pk
  rcases stL with rfl | ⟨XL, rfl, sDL⟩
  · refine ⟨0, fun m _ _ ⟨Z, hZ⟩ => ?_⟩
    rw [Elixir.Module.Types.Descr.«tuple_delete_at/2».eq_def] at hZ
    simp at hZ
  rcases stR with rfl | ⟨XR, rfl, sDR⟩
  · refine ⟨0, fun m _ _ _ ⟨Z, hZ⟩ => ?_⟩
    rw [Elixir.Module.Types.Descr.«tuple_delete_at/2».eq_def] at hZ
    simp at hZ
  obtain ⟨ML, UL, hML⟩ := del_bound pl XL
  obtain ⟨MR, UR, hMR⟩ := del_bound pl XR
  obtain ⟨K, Kp, Kl, Kg, Kz, Fn, Ty, Tp, Tz, F, G, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift,
    gmono, gTy, gob, gfu, tG, spZ, zU, mapZ, trZ, -⟩ := lev (n + 1) (ML + MR) (UL + UR)
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kg + Kz + 5, fun m hm hs ⟨ZL₀, hZL⟩ ⟨ZR₀, hZR⟩ => ?_⟩
  obtain ⟨resL, runL, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨onlyL, shortL, rL, rfl, tL', sL⟩⟩ :=
    exU_at (g_delete pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG tL sDL i
      (fun b hb wb lines r => let ⟨h₁, h₂⟩ := hML b hb wb _ lines r; ⟨by omega, by omega⟩)) (m := m) (by omega)
  · rw [runL] at hZL; cases hZL
  · rw [runL] at hZL; cases hZL
  obtain ⟨resR, runR, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, -, rR, rfl, tR', sR⟩⟩ :=
    exU_at (g_delete pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG tR sDR i
      (fun b hb wb lines r => let ⟨h₁, h₂⟩ := hMR b hb wb _ lines r; ⟨by omega, by omega⟩)) (m := m) (by omega)
  · rw [runR] at hZR; cases hZR
  · rw [runR] at hZR; cases hZR
  rw [g_sub2 pk tL tR (by omega)] at hs
  have hs := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hs))
  have zL : Tz (.map [(.atom "tuple", rL)]) := mapZ ⟨_, rfl, descrC_put descrC_nil tL'⟩
  have zR : Tz (.map [(.atom "tuple", rR)]) := mapZ ⟨_, rfl, descrC_put descrC_nil tR'⟩
  have incl : TSub Nd Tz (.map [(.atom "tuple", rL)]) (.map [(.atom "tuple", rR)]) := by
    intro w hw
    obtain ⟨u, rfl⟩ := tden_single_tuple spZ hw
    rw [tden_field spZ zU trZ (E := G _) id tL' u, sL] at hw
    rw [tden_field spZ zU trZ (E := G _) id tR' u, sR]
    obtain ⟨v₁, y, v₂, e, l₁, h⟩ := hw
    exact ⟨v₁, y, v₂, e, l₁, hs _ h⟩
  refine ⟨_, _, runL, runR, ?_⟩
  rw [sub2_eq, g_sub3T spZ zL zR (by omega), bp_true.mpr incl]
  rfl

/-- On a non-empty static type of tuples of a group, deleting an index gives `:badindex` exactly when some tuple is
too short. -/
theorem g_delete_badindex {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple : Term} (ct : Canonical tuple)
    (h : «arrows_static?/2» tuple (.tuple #[.integer n, node]) = .ok (.atom "true")) (i : Nat) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«subtype?/2» (D m) tuple tupTop = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«empty?/1» (D m) tuple = .ok (.atom "false") →
      ∃ (res O : Term) (s : Bool), Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) tuple (.integer i) = .ok res ∧
        Elixir.Module.Types.Descr.«open_tuple/1» (Term.list (List.replicate (i + 1) (.atom "term"))) = .ok O ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) tuple O = .ok (boolAtom s) ∧
        ((res = .atom "badindex" ∧ s = Bool.false) ∨ (s = Bool.true ∧ ∃ Z, res = .map Z)) := by
  obtain ⟨k₁, rot₁, key₁⟩ := open_tuple_run (List.replicate (i + 1) (.atom "term"))
    fun x mx => by rw [List.eq_of_mem_replicate mx]; exact Or.inl rfl
  obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_del_setup cn rn [tuple, tupTop,
    .map [(.atom "tuple", .tuple #[.integer k₁, .atom "open", Term.list (List.replicate (i + 1) (.atom "term"))])]]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt n h ct (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL n
  have pk := pl.pk
  have tTop : TDA Nd L N (n + 1) tupTop := tda_tupTop (hx _ (by simp))
  have hl₁ : ∀ x ∈ List.replicate (i + 1) (.atom "term"), TDA Nd L N n x := fun x mx => by
    rw [List.eq_of_mem_replicate mx]; exact tda_term n
  have tO₁ := tda_map (descrC_leaf (Fn := FunA (TDA Nd L N n)) (Or.inl rfl) hl₁ key₁) (hx _ (by simp))
  rcases st with rfl | ⟨X, rfl, sD⟩
  · refine ⟨K₀, fun m hm hT _ => ?_⟩
    rw [g_sub2 pk tT tTop hm, bp_false.mpr (not_gsub_term_tupTop pk)] at hT
    simp [boolAtom] at hT
  obtain ⟨M, U, hM⟩ := del_bound pl X
  obtain ⟨K, Kp, Kl, Kg, Kz, Fn, Ty, Tp, Tz, F, G, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift,
    gmono, gTy, gob, gfu, tG, spZ, zU, mapZ, trZ, -⟩ := lev (n + 1) M U
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kg + 5, fun m hm hT hE => ?_⟩
  rw [g_sub2 pk tT tTop (by omega)] at hT
  have onlyT := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hT))
  rw [g_empty1 pk tT (by omega)] at hE
  have ne := bp_false.mp (boolAtom_inj (q := Bool.false) (Except.ok.inj hE))
  have only : TOnlyG Nd L N (n + 1) X := by
    refine ⟨fun w hw => gw_tuple ((gden_tupTop pk w).mp (onlyT w hw)), ?_⟩
    obtain ⟨w, hw⟩ := Classical.not_forall_not.mp ne
    obtain ⟨u, rfl⟩ := gw_tuple ((gden_tupTop pk w).mp (onlyT w hw))
    exact ⟨u, hw⟩
  have subIff : GSub Nd L N (n + 1) (.map X)
      (.map [(.atom "tuple", .tuple #[.integer k₁, .atom "open", Term.list (List.replicate (i + 1) (.atom "term"))])]) ↔
      ∀ u, GDen Nd L N (n + 1) (.map X) (gwTup u) → i + 1 ≤ u.length := by
    have sem : ∀ u, GDen Nd L N (n + 1) (.map [(.atom "tuple", .tuple #[.integer k₁, .atom "open",
        Term.list (List.replicate (i + 1) (.atom "term"))])]) (gwTup u) ↔ i + 1 ≤ u.length := fun u =>
      ((tden_lit pk.gc (Or.inl rfl) (fun x mx => tda_mono (Nat.le_succ n) (hl₁ x mx)) u).trans
        (by simp only [show ("open" == "closed") = Bool.false from rfl])).trans
        (inT_terms_iff (fun y => (tyBase pk.gc).den_term y) (i + 1) u)
    constructor
    · intro hs u hu; exact (sem u).mp (hs _ hu)
    · intro hs w hw
      obtain ⟨u, rfl⟩ := only.1 w hw
      exact (sem u).mpr (hs u hw)
  have rs := g_sub2 pk tT tO₁ (m := m) (by omega)
  obtain ⟨res, run, ⟨rfl, nonly⟩ | ⟨rfl, -, u, hu, len⟩ | ⟨-, short, r, rfl, -⟩⟩ :=
    exU_at (g_delete pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG tT sD i
      (fun b hb wb lines r => hM b hb wb _ lines r)) (m := m) (by omega)
  · exact absurd only nonly
  · refine ⟨_, _, _, run, rot₁, rs, Or.inl ⟨rfl, bp_false.mpr fun h => ?_⟩⟩
    have := (subIff.mp h) u hu
    omega
  · exact ⟨_, _, _, run, rot₁, rs, Or.inr ⟨bp_true.mpr (subIff.mpr fun u hu =>
      Classical.byContradiction fun h' => short ⟨u, hu, by omega⟩), _, rfl⟩⟩

/-! The laws of `tuple_replace_at/3`, for any recursive node. -/

/-- Replacing an index of the tuples of static types of a group is monotone in the tuples and the values. -/
theorem g_replace_subtype {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {left right small large : Term} (cl : Canonical left) (cr : Canonical right) (cs : Canonical small)
    (cg : Canonical large)
    (hl : «arrows_static?/2» left (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hr : «arrows_static?/2» right (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hs : «arrows_static?/2» small (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (hg : «arrows_static?/2» large (.tuple #[.integer n, node]) = .ok (.atom "true")) (i : Nat) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«subtype?/2» (D m) left right = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«subtype?/2» (D m) small large = .ok (.atom "true") →
      (∃ Y, Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) left (.integer i) small = .ok (.map Y)) →
      (∃ Y, Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) right (.integer i) large = .ok (.map Y)) →
      ∃ YL YR, Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) left (.integer i) small = .ok (.map YL) ∧
        Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) right (.integer i) large = .ok (.map YR) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) (.map YL) (.map YR) = .ok (.atom "true") := by
  obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_del_setup cn rn [left, right, small, large]
  obtain ⟨tL, stL⟩ := arrows_static_tda cn mt (n + 1) hl cl (hx _ (by simp))
  obtain ⟨tR, stR⟩ := arrows_static_tda cn mt (n + 1) hr cr (hx _ (by simp))
  obtain ⟨tS, sS⟩ := arrows_static_tda cn mt n hs cs (hx _ (by simp))
  obtain ⟨tG', sG⟩ := arrows_static_tda cn mt n hg cg (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  have pk := pl.pk
  rcases stL with rfl | ⟨XL, rfl, sDL⟩
  · refine ⟨0, fun m _ _ _ ⟨Y, hY⟩ => ?_⟩
    rw [replace_term] at hY; cases hY
  rcases stR with rfl | ⟨XR, rfl, sDR⟩
  · refine ⟨0, fun m _ _ _ _ ⟨Y, hY⟩ => ?_⟩
    rw [replace_term] at hY; cases hY
  obtain ⟨ML, UL, hML⟩ := del_bound pl XL
  obtain ⟨MR, UR, hMR⟩ := del_bound pl XR
  obtain ⟨K, Kp, Kl, Kg, Kz, Fn, Ty, Tp, Tz, F, G, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift,
    gmono, gTy, gob, gfu, tG, spZ, zU, mapZ, trZ, -⟩ := lev (n + 1 + 1) (ML + MR) (UL + UR)
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kg + Kz + 5, fun m hm hsub hsv ⟨YL₀, hYL⟩ ⟨YR₀, hYR⟩ => ?_⟩
  obtain ⟨resL, runL, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, -, rL, rfl, tL', sL⟩⟩ :=
    exU_at (g_replace pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG spZ zU mapZ trZ tL sDL i tS sS
      (fun b hb wb lines r => let ⟨h₁, h₂⟩ := hML b hb wb _ lines r; ⟨by omega, by omega⟩)) (m := m) (by omega)
  · rw [runL] at hYL; cases hYL
  · rw [runL] at hYL; cases hYL
  obtain ⟨resR, runR, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, -, rR, rfl, tR', sR⟩⟩ :=
    exU_at (g_replace pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG spZ zU mapZ trZ tR sDR i tG' sG
      (fun b hb wb lines r => let ⟨h₁, h₂⟩ := hMR b hb wb _ lines r; ⟨by omega, by omega⟩)) (m := m) (by omega)
  · rw [runR] at hYR; cases hYR
  · rw [runR] at hYR; cases hYR
  rw [g_sub2 pk tL tR (by omega)] at hsub
  have hsub := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hsub))
  rw [g_sub2 pk (tda_mono (Nat.le_succ _) tS) (tda_mono (Nat.le_succ _) tG') (by omega)] at hsv
  have hsv := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hsv))
  have zL : Tz (.map [(.atom "tuple", rL)]) := mapZ ⟨_, rfl, descrC_put descrC_nil tL'⟩
  have zR : Tz (.map [(.atom "tuple", rR)]) := mapZ ⟨_, rfl, descrC_put descrC_nil tR'⟩
  have incl : TSub Nd Tz (.map [(.atom "tuple", rL)]) (.map [(.atom "tuple", rR)]) := by
    intro w hw
    obtain ⟨u, rfl⟩ := tden_single_tuple spZ hw
    rw [tden_field spZ zU trZ (E := G _) id tL' u, sL] at hw
    rw [tden_field spZ zU trZ (E := G _) id tR' u, sR]
    obtain ⟨x', y, hx', lx', hy, e⟩ := hw
    exact ⟨x', y, hsub _ hx', lx', hsv _ hy, e⟩
  refine ⟨_, _, runL, runR, ?_⟩
  rw [sub2_eq, g_sub3T spZ zL zR (by omega), bp_true.mpr incl]
  rfl

/-- On a non-empty static type of tuples of a group, replacing an index gives `:badindex` exactly when some tuple is
too short. -/
theorem g_replace_badindex {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple value : Term} (ct : Canonical tuple) (cv : Canonical value)
    (h : «arrows_static?/2» tuple (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (i : Nat) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«subtype?/2» (D m) tuple tupTop = .ok (.atom "true") →
      Elixir.Module.Types.Descr.«empty?/1» (D m) tuple = .ok (.atom "false") →
      ∃ (res O : Term) (s : Bool), Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) tuple (.integer i) value =
          .ok res ∧
        Elixir.Module.Types.Descr.«open_tuple/1» (Term.list (List.replicate (i + 1) (.atom "term"))) = .ok O ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) tuple O = .ok (boolAtom s) ∧
        ((res = .atom "badindex" ∧ s = Bool.false) ∨ (s = Bool.true ∧ ∃ Z, res = .map Z)) := by
  obtain ⟨k₁, rot₁, key₁⟩ := open_tuple_run (List.replicate (i + 1) (.atom "term"))
    fun x mx => by rw [List.eq_of_mem_replicate mx]; exact Or.inl rfl
  obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_del_setup cn rn [tuple, value, tupTop,
    .map [(.atom "tuple", .tuple #[.integer k₁, .atom "open", Term.list (List.replicate (i + 1) (.atom "term"))])]]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt (n + 1) h ct (hx _ (by simp))
  obtain ⟨tV, sV⟩ := arrows_static_tda cn mt n hv cv (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  have pk := pl.pk
  have tTop : TDA Nd L N (n + 1 + 1) tupTop := tda_tupTop (hx _ (by simp))
  have hl₁ : ∀ x ∈ List.replicate (i + 1) (.atom "term"), TDA Nd L N (n + 1) x := fun x mx => by
    rw [List.eq_of_mem_replicate mx]; exact tda_term _
  have tO₁ := tda_map (descrC_leaf (Fn := FunA (TDA Nd L N (n + 1))) (Or.inl rfl) hl₁ key₁) (hx _ (by simp))
  rcases st with rfl | ⟨X, rfl, sD⟩
  · refine ⟨K₀, fun m hm hT _ => ?_⟩
    rw [g_sub2 pk tT tTop hm, bp_false.mpr (not_gsub_term_tupTop pk)] at hT
    simp [boolAtom] at hT
  obtain ⟨M, U, hM⟩ := del_bound pl X
  obtain ⟨K, Kp, Kl, Kg, Kz, Fn, Ty, Tp, Tz, F, G, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift,
    gmono, gTy, gob, gfu, tG, spZ, zU, mapZ, trZ, -⟩ := lev (n + 1 + 1) M U
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kg + Kz + 5, fun m hm hT hE => ?_⟩
  rw [g_sub2 pk tT tTop (by omega)] at hT
  have onlyT := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hT))
  rw [g_empty1 pk tT (by omega)] at hE
  have ne := bp_false.mp (boolAtom_inj (q := Bool.false) (Except.ok.inj hE))
  have only : TOnlyG Nd L N (n + 1 + 1) X := by
    refine ⟨fun w hw => gw_tuple ((gden_tupTop pk w).mp (onlyT w hw)), ?_⟩
    obtain ⟨w, hw⟩ := Classical.not_forall_not.mp ne
    obtain ⟨u, rfl⟩ := gw_tuple ((gden_tupTop pk w).mp (onlyT w hw))
    exact ⟨u, hw⟩
  have subIff : GSub Nd L N (n + 1 + 1) (.map X)
      (.map [(.atom "tuple", .tuple #[.integer k₁, .atom "open", Term.list (List.replicate (i + 1) (.atom "term"))])]) ↔
      ∀ u, GDen Nd L N (n + 1 + 1) (.map X) (gwTup u) → i + 1 ≤ u.length := by
    have sem : ∀ u, GDen Nd L N (n + 1 + 1) (.map [(.atom "tuple", .tuple #[.integer k₁, .atom "open",
        Term.list (List.replicate (i + 1) (.atom "term"))])]) (gwTup u) ↔ i + 1 ≤ u.length := fun u =>
      ((tden_lit pk.gc (Or.inl rfl) (fun x mx => tda_mono (Nat.le_succ _) (hl₁ x mx)) u).trans
        (by simp only [show ("open" == "closed") = Bool.false from rfl])).trans
        (inT_terms_iff (fun y => (tyBase pk.gc).den_term y) (i + 1) u)
    constructor
    · intro hs u hu; exact (sem u).mp (hs _ hu)
    · intro hs w hw
      obtain ⟨u, rfl⟩ := only.1 w hw
      exact (sem u).mpr (hs u hw)
  have rs := g_sub2 pk tT tO₁ (m := m) (by omega)
  obtain ⟨res, run, ⟨rfl, nonly⟩ | ⟨rfl, -, u, hu, len⟩ | ⟨-, short, r, rfl, -⟩⟩ :=
    exU_at (g_replace pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG spZ zU mapZ trZ tT sD i tV sV
      (fun b hb wb lines r => hM b hb wb _ lines r)) (m := m) (by omega)
  · exact absurd only nonly
  · refine ⟨_, _, _, run, rot₁, rs, Or.inl ⟨rfl, bp_false.mpr fun h => ?_⟩⟩
    have := (subIff.mp h) u hu
    omega
  · exact ⟨_, _, _, run, rot₁, rs, Or.inr ⟨bp_true.mpr (subIff.mpr fun u hu =>
      Classical.byContradiction fun h' => short ⟨u, hu, by omega⟩), _, rfl⟩⟩

/-- On a static type of tuples of a group, replacing an index by a value keeps the tuples holding such a value
there. -/
theorem g_replace_hold {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple value : Term} (ct : Canonical tuple) (cv : Canonical value)
    (h : «arrows_static?/2» tuple (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (i : Nat) :
    ∃ B, ∀ m, B ≤ m → (∃ Y, Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) tuple (.integer i) value =
        .ok (.map Y)) →
      ∃ Y O I, Elixir.Module.Types.Descr.«tuple_replace_at/3» (D m) tuple (.integer i) value = .ok (.map Y) ∧
        Elixir.Module.Types.Descr.«open_tuple/1» (Term.list (List.replicate i (.atom "term") ++ [value])) = .ok O ∧
        Elixir.Module.Types.Descr.«opt_intersection/2» (D m) tuple O = .ok I ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) I (.map Y) = .ok (.atom "true") := by
  -- The open tuple, fixed by a first hash invariant giving the value's static form.
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, -⟩ := recursive_group_pkgL cn rn [value]
  have sV₀ := (arrows_static_tda cn mt₀ n hv cv (hx₀ _ (by simp))).2
  obtain ⟨k₁, rot₁, key₁⟩ := open_tuple_run (List.replicate i (.atom "term") ++ [value]) fun x mx => by
    rcases List.mem_append.mp mx with mx | mx
    · rw [List.eq_of_mem_replicate mx]; exact Or.inl rfl
    · simp at mx; subst mx
      rcases sV₀ with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
  obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_del_setup cn rn [tuple, value,
    .map [(.atom "tuple", .tuple #[.integer k₁, .atom "open", Term.list (List.replicate i (.atom "term") ++ [value])])]]
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt (n + 1) h ct (hx _ (by simp))
  obtain ⟨tV, sV⟩ := arrows_static_tda cn mt n hv cv (hx _ (by simp))
  obtain ⟨K₀, pl⟩ := pkL (n + 1)
  have pk := pl.pk
  have hl₁ : ∀ x ∈ List.replicate i (.atom "term") ++ [value], TDA Nd L N (n + 1) x := fun x mx => by
    rcases List.mem_append.mp mx with mx | mx
    · rw [List.eq_of_mem_replicate mx]; exact tda_term _
    · simp at mx; subst mx; exact tV
  have tO := tda_map (descrC_leaf (Fn := FunA (TDA Nd L N (n + 1))) (Or.inl rfl) hl₁ key₁) (hx _ (by simp))
  rcases st with rfl | ⟨X, rfl, sD⟩
  · refine ⟨0, fun m _ ⟨Y, hY⟩ => ?_⟩
    rw [replace_term] at hY; cases hY
  obtain ⟨M, U, hM⟩ := del_bound pl X
  obtain ⟨K, Kp, Kl, Kg, Kz, Fn, Ty, Tp, Tz, F, G, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift,
    gmono, gTy, gob, gfu, tG, spZ, zU, mapZ, trZ, -⟩ := lev (n + 1 + 1) (M + 1) U
  refine ⟨K₀ + K₀ + 3 + Kp + Kl + K + Kg + Kz + 5, fun m hm ⟨Y₀, hY₀⟩ => ?_⟩
  obtain ⟨res, run, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨only, short, r, rfl, tr', sr⟩⟩ :=
    exU_at (g_replace pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG spZ zU mapZ trZ tT sD i tV sV
      (fun b hb wb lines r => let ⟨h₁, h₂⟩ := hM b hb wb _ lines r; ⟨by omega, h₂⟩)) (m := m) (by omega)
  · rw [run] at hY₀; cases hY₀
  · rw [run] at hY₀; cases hY₀
  have long : ∀ u, GDen Nd L N (n + 1 + 1) (.map X) (gwTup u) → i < u.length := fun u hu =>
    Classical.byContradiction fun h' => short ⟨u, hu, by omega⟩
  -- The intersection with the open tuple.
  obtain ⟨I, hI, rI, sI⟩ := (ops 0 (by omega)).opt_inter (inF tT) (inF tO) (show Kl ≤ m by omega)
  have tyI : Ty I := sub hI
  have zI : Tz I := zU (lvl_le gmono (Nat.zero_le _) (gTy tyI))
  have zY : Tz (.map [(.atom "tuple", r)]) := mapZ ⟨_, rfl, descrC_put descrC_nil tr'⟩
  have incl : TSub Nd Tz I (.map [(.atom "tuple", r)]) := by
    intro w hw
    have hw' : TDen Nd Ty I w := (tG tyI w).mpr ((trZ (lvl_le gmono (Nat.zero_le _) (gTy tyI)) w).mpr hw)
    obtain ⟨hX, hO⟩ := (sI w).mp hw'
    have hX := (lift tT w).mpr hX
    have hO := (lift tO w).mpr hO
    obtain ⟨u, rfl⟩ := only.1 _ hX
    replace hO := (tden_lit pk.gc (Or.inl rfl) (fun x mx => tda_mono (Nat.le_succ _) (hl₁ x mx)) u).mp hO
    rw [show ("open" == "closed") = Bool.false from rfl] at hO
    obtain ⟨v₁, y, v₂, rfl, l₁, hy⟩ := (inT_open_at (fun y => (tyBase pk.gc).den_term y) value i _).mp hO
    rw [tden_field spZ zU trZ (E := G U) id tr' _, sr]
    refine ⟨v₁ ++ y :: v₂, y, hX, long _ hX, hy, ?_⟩
    rw [← l₁, List.set_append_right _ _ (Nat.le_refl _)]
    simp
  refine ⟨_, _, I, run, rot₁, by simpa [Elixir.Module.Types.Descr.«opt_intersection/2»] using rI, ?_⟩
  rw [sub2_eq, g_sub3T spZ zI zY (by omega), bp_true.mpr incl]
  rfl

/-! Deleting after inserting, for any recursive node. -/

/-- Inserting a non-empty type at an index of the tuples of a static type of a group and deleting that index gives the
type back. -/
theorem g_insert_delete {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple value : Term} (ct : Canonical tuple) (cv : Canonical value)
    (ht : «arrows_static?/2» tuple (.tuple #[.integer ((n + 1 : Nat) : Int), node]) = .ok (.atom "true"))
    (hv : «arrows_static?/2» value (.tuple #[.integer n, node]) = .ok (.atom "true")) (z : Int) :
    ∃ B, ∀ m, B ≤ m → Elixir.Module.Types.Descr.«empty?/1» (D m) value = .ok (.atom "false") →
      (∃ Y, Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) tuple (.integer z) value = .ok (.map Y)) →
      ∃ Y Z, Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) tuple (.integer z) value = .ok (.map Y) ∧
        Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) (.map Y) (.integer z) = .ok (.map Z) ∧
        Elixir.Module.Types.Descr.«equal?/2» (D m) (.map Z) tuple = .ok (.atom "true") := by
  -- The inserted map, fixed at every call depth by a first hash invariant.
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, pk₀⟩ := recursive_group_pkgL cn rn [tuple, value]
  obtain ⟨K₀, pl₀⟩ := pk₀ (n + 1)
  have tl₀ := arrows_static_tda cn mt₀ (n + 1) ht ct (hx₀ _ (by simp))
  have tv₀ := arrows_static_tda cn mt₀ n hv cv (hx₀ _ (by simp))
  rcases tl₀.2 with rfl | ⟨X, rfl, sD⟩
  · refine ⟨0, fun m _ _ ⟨Y, h⟩ => ?_⟩
    rw [insert_at_term] at h; cases h
  by_cases neg : z < 0
  · refine ⟨0, fun m _ _ ⟨Y, h⟩ => ?_⟩
    rw [insert_at_neg _ _ _ neg] at h; cases h
  obtain ⟨i, rfl⟩ : ∃ i : Nat, z = i := ⟨z.toNat, by omega⟩
  cases hb : mapLookup X (.atom "tuple") with
  | none =>
    refine ⟨K₀ + K₀ + 6, fun m hm _ ⟨Y, h⟩ => ?_⟩
    rw [insert_at_static _ _ _ tv₀.2] at h
    have := (g_insert_tuple pl₀ tl₀.1 sD tv₀.1 i hm h).1
    rw [hb] at this; cases this
  | some b =>
  have fb : TField (TDA Nd₀ L₀ N₀ (n + 1)) b :=
    fieldC_tuple ((tda_succ_fields pl₀.pk.gc.shape tl₀.1).fields "tuple" b hb)
  obtain ⟨res, rres⟩ := insert_static_okU (den := gdw (TDA Nd₀ L₀ N₀ (n + 1 + 1)) Nd₀ nodeExp) pl₀.obE hb fb tv₀.1 i
  by_cases hres : ∃ Y₀, res = .map Y₀
  rotate_left
  · refine ⟨K₀ + K₀ + 6, fun m hm _ ⟨Y, h⟩ => ?_⟩
    rw [insert_at_static _ _ _ tv₀.2] at h
    obtain ⟨-, -, srun, -⟩ := g_insert_tuple pl₀ tl₀.1 sD tv₀.1 i (by omega) h
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    exact absurd ⟨Y, Except.ok.inj ((rres k (by omega)).symm.trans srun)⟩ hres
  obtain ⟨Y₀, rfl⟩ := hres
  -- A second hash invariant covering the inserted map, and the levels of its deletion.
  obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_del_setup cn rn [.map X, value, .map Y₀]
  obtain ⟨K₁, pl⟩ := pkL (n + 1)
  have pk := pl.pk
  have tX := (arrows_static_tda cn mt (n + 1) ht ct (hx _ (by simp))).1
  have tV := (arrows_static_tda cn mt n hv cv (hx _ (by simp))).1
  obtain ⟨M, U, hM⟩ := del_bound pl Y₀
  obtain ⟨K, Kp, Kl, Kg, Kz, Fn, Ty, Tp, Tz, F, G, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift,
    gmono, gTy, gob, gfu, tG, spZ, zU, mapZ, trZ, -⟩ := lev (n + 1 + 1) M U
  have tV' : TDA Nd L N (n + 1 + 1) value := tda_mono (Nat.le_succ _) tV
  refine ⟨K₀ + K₀ + 6 + K₁ + K₁ + 6 + Kp + Kl + K + Kg + Kz + 5, fun m hm hne ⟨Y, h⟩ => ?_⟩
  have h₀ := h
  rw [insert_at_static _ _ _ tv₀.2] at h
  obtain ⟨onlyX, longX⟩ := g_insert_long pl sp sp' up tr mapC inF sub ops lift tX sD i (m := m) (by omega) h
  obtain ⟨-, -, srun, b', eY, tb', sb'⟩ := g_insert_tuple pl tX sD tV i (by omega) h
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have eq := Except.ok.inj ((rres k (by omega)).symm.trans srun)
  have eq' : Y = Y₀ := by cases eq; rfl
  subst eq'
  have tY : TDA Nd L N (n + 1 + 1) (.map Y) := by
    have hY := hx (.map Y) (by simp)
    rw [eY] at hY ⊢
    exact tda_map (descrC_put (tda_succ_fields pk.gc.shape tX) tb') hY
  have sDY : mapLookup Y (.atom "dynamic") = none := by
    rw [eY, lookup_put]; simp [sD]
  -- The tuples of the inserted map.
  have ttY : ∀ u, GDen Nd L N (n + 1 + 1) (.map Y) (gwTup u) ↔
      Ins (fun v => GDen Nd L N (n + 1 + 1) (.map X) (gwTup v)) i (GDen Nd L N (n + 1 + 1) value) u := fun u => by
    rw [eY, gden_tup pk (by rw [lookup_put]; simp) tb' u]
    exact sb' u
  -- The value has values.
  rw [g_empty1 pk tV' (by omega)] at hne
  have ne := bp_false.mp (boolAtom_inj (q := Bool.false) (Except.ok.inj hne))
  obtain ⟨y₀, hy₀⟩ := Classical.not_forall_not.mp ne
  obtain ⟨u₀, hu₀⟩ := onlyX.2
  have inY : ∀ u y, GDen Nd L N (n + 1 + 1) (.map X) (gwTup u) → GDen Nd L N (n + 1 + 1) value y →
      GDen Nd L N (n + 1 + 1) (.map Y) (gwTup (u.take i ++ y :: u.drop i)) := fun u y hu hy =>
    (ttY _).mpr ⟨u.take i, y, u.drop i, rfl, by simp; have := longX u hu; omega, hy, by simpa using hu⟩
  have onlyY : TOnlyG Nd L N (n + 1 + 1) Y := by
    refine ⟨fun w hw => ?_, ⟨_, inY u₀ y₀ hu₀ hy₀⟩⟩
    rw [eY, gden_put pk tb'] at hw
    rcases hw with ⟨hX, ne⟩ | ⟨u, rfl, -⟩
    · obtain ⟨u, rfl⟩ := onlyX.1 _ hX
      exact absurd (by rw [gptW_tup]) ne
    · exact ⟨u, rfl⟩
  obtain ⟨res, run, ⟨rfl, nonly⟩ | ⟨rfl, -, u, hu, len⟩ | ⟨-, -, r, rfl, tr', sr⟩⟩ :=
    exU_at (g_delete pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG tY sDY i
      (fun b hb wb lines r => hM b hb wb _ lines r)) (m := k + 3) (by omega)
  · exact absurd onlyY nonly
  · obtain ⟨w₁, y, w₂, rfl, l₁, -, -⟩ := (ttY u).mp hu
    simp at len; omega
  obtain ⟨zX, sX⟩ := g_top inF sub lift gmono gTy tG zU trZ tX
  have zZ : Tz (.map [(.atom "tuple", r)]) := mapZ ⟨_, rfl, descrC_put descrC_nil tr'⟩
  refine ⟨Y, _, h₀, run, gT_eq_true spZ zZ zX (by omega) fun w => ?_⟩
  constructor
  · intro hw
    obtain ⟨u, rfl⟩ := tden_single_tuple spZ hw
    rw [tden_field spZ zU trZ (E := G U) id tr' u, sr] at hw
    obtain ⟨v₁, y, v₂, rfl, l₁, hYv⟩ := hw
    obtain ⟨w₁, y', w₂, ew, lw, -, hX'⟩ := (ttY _).mp hYv
    obtain ⟨e₁, e₂⟩ := List.append_inj ew (by omega)
    simp only [List.cons.injEq] at e₂
    rw [e₁, e₂.2]
    exact (sX _).mp hX'
  · intro hw
    have hw := (sX w).mpr hw
    obtain ⟨u, rfl⟩ := onlyX.1 _ hw
    have lu := longX u hw
    rw [tden_field spZ zU trZ (E := G U) id tr' u, sr]
    exact ⟨u.take i, y₀, u.drop i, by simp, by simp; omega, inY u y₀ hw hy₀⟩

/-- On a static type of tuples of a group, deleting an index gives the least type whose tuples with any value inserted
there hold the tuples of the type. -/
theorem g_delete_least {node : Term} (cn : Canonical node) (rn : «recursive_node?/1» node = .ok Term.true)
    (n : Nat) {tuple other : Term} (ct : Canonical tuple) (co : Canonical other)
    (ht : «arrows_static?/2» tuple (.tuple #[.integer n, node]) = .ok (.atom "true"))
    (ho : «arrows_static?/2» other (.tuple #[.integer n, node]) = .ok (.atom "true")) (i : Nat) :
    ∃ B, ∀ m, B ≤ m → (∃ Z, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) tuple (.integer i) = .ok (.map Z)) →
      (∃ Y, Elixir.Module.Types.Descr.«tuple_insert_at/3» (D m) other (.integer i) (.atom "term") = .ok (.map Y) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) tuple (.map Y) = .ok (.atom "true")) →
      ∃ Z, Elixir.Module.Types.Descr.«tuple_delete_at/2» (D m) tuple (.integer i) = .ok (.map Z) ∧
        Elixir.Module.Types.Descr.«subtype?/2» (D m) (.map Z) other = .ok (.atom "true") := by
  -- The inserted map, fixed at every call depth by a first hash invariant.
  obtain ⟨Nd₀, L₀, N₀, mt₀, hx₀, pk₀⟩ := recursive_group_pkgL cn rn [other]
  obtain ⟨K₀, pl₀⟩ := pk₀ n
  have to₀ := arrows_static_tda cn mt₀ n ho co (hx₀ _ (by simp))
  rcases to₀.2 with rfl | ⟨S, rfl, sDS⟩
  · refine ⟨0, fun m _ _ ⟨Y, h, _⟩ => ?_⟩
    rw [insert_at_term] at h; cases h
  cases hb : mapLookup S (.atom "tuple") with
  | none =>
    refine ⟨K₀ + K₀ + 6, fun m hm _ ⟨Y, h, _⟩ => ?_⟩
    rw [insert_at_static _ _ _ (Or.inl rfl)] at h
    have := (g_insert_tuple pl₀ to₀.1 sDS (tda_term n) i hm h).1
    rw [hb] at this; cases this
  | some b =>
  have fb : TField (TDA Nd₀ L₀ N₀ n) b :=
    fieldC_tuple ((tda_succ_fields pl₀.pk.gc.shape to₀.1).fields "tuple" b hb)
  obtain ⟨res, rres⟩ := insert_static_okU (den := gdw (TDA Nd₀ L₀ N₀ (n + 1)) Nd₀ nodeExp) pl₀.obE hb fb
    (tda_term n) i
  by_cases hres : ∃ Y₀, res = .map Y₀
  rotate_left
  · refine ⟨K₀ + K₀ + 6, fun m hm _ ⟨Y, h, _⟩ => ?_⟩
    rw [insert_at_static _ _ _ (Or.inl rfl)] at h
    obtain ⟨-, -, srun, -⟩ := g_insert_tuple pl₀ to₀.1 sDS (tda_term n) i (by omega) h
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    exact absurd ⟨Y, Except.ok.inj ((rres k (by omega)).symm.trans srun)⟩ hres
  obtain ⟨Y₀, rfl⟩ := hres
  -- A second hash invariant covering the inserted map, and the levels of the deletion.
  obtain ⟨Nd, L, N, mt, hx, pkL, -, lev⟩ := group_del_setup cn rn [tuple, .map S, .map Y₀]
  obtain ⟨K₁, pl⟩ := pkL n
  have pk := pl.pk
  obtain ⟨tT, st⟩ := arrows_static_tda cn mt n ht ct (hx _ (by simp))
  have tS := (arrows_static_tda cn mt n ho co (hx _ (by simp))).1
  rcases st with rfl | ⟨X, rfl, sD⟩
  · refine ⟨0, fun m _ ⟨Z, hZ⟩ => ?_⟩
    rw [Elixir.Module.Types.Descr.«tuple_delete_at/2».eq_def] at hZ
    simp at hZ
  obtain ⟨M, U, hM⟩ := del_bound pl X
  obtain ⟨K, Kp, Kl, Kg, Kz, Fn, Ty, Tp, Tz, F, G, sp, sp', up, tr, mapC, mono, fT, fN, inF, sub, -, ops, lift,
    gmono, gTy, gob, gfu, tG, spZ, zU, mapZ, trZ, -⟩ := lev (n + 1) M U
  refine ⟨K₀ + K₀ + 6 + K₁ + K₁ + 6 + Kp + Kl + K + Kg + Kz + 5, fun m hm ⟨Z₀, hZ₀⟩ ⟨Y, h, hsub⟩ => ?_⟩
  rw [insert_at_static _ _ _ (Or.inl rfl)] at h
  obtain ⟨-, -, srun, b', eY, tb', sb'⟩ := g_insert_tuple pl tS sDS (tda_term n) i (by omega) h
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have eq := Except.ok.inj ((rres k (by omega)).symm.trans srun)
  have eq' : Y = Y₀ := by cases eq; rfl
  subst eq'
  have tY : TDA Nd L N (n + 1) (.map Y) := by
    have hY := hx (.map Y) (by simp)
    rw [eY] at hY ⊢
    exact tda_map (descrC_put (tda_succ_fields pk.gc.shape tS) tb') hY
  have ttY : ∀ u, GDen Nd L N (n + 1) (.map Y) (gwTup u) ↔
      Ins (fun v => GDen Nd L N (n + 1) (.map S) (gwTup v)) i (GDen Nd L N (n + 1) (.atom "term")) u := fun u => by
    rw [eY, gden_tup pk (by rw [lookup_put]; simp) tb' u]
    exact sb' u
  rw [g_sub2 pk tT tY (by omega)] at hsub
  have hsub := bp_true.mp (boolAtom_inj (q := Bool.true) (Except.ok.inj hsub))
  obtain ⟨res, run, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨only, -, r, rfl, tr', sr⟩⟩ :=
    exU_at (g_delete pl sp sp' up tr mapC mono inF sub ops lift gmono gTy gob gfu tG tT sD i
      (fun b hb wb lines r => hM b hb wb _ lines r)) (m := k + 3) (by omega)
  · rw [run] at hZ₀; cases hZ₀
  · rw [run] at hZ₀; cases hZ₀
  obtain ⟨zS, sS⟩ := g_top inF sub lift gmono gTy tG zU trZ tS
  have zZ : Tz (.map [(.atom "tuple", r)]) := mapZ ⟨_, rfl, descrC_put descrC_nil tr'⟩
  have incl : TSub Nd Tz (.map [(.atom "tuple", r)]) (.map S) := by
    intro w hw
    obtain ⟨u, rfl⟩ := tden_single_tuple spZ hw
    rw [tden_field spZ zU trZ (E := G U) id tr' u, sr] at hw
    obtain ⟨v₁, y, v₂, rfl, l₁, hXv⟩ := hw
    obtain ⟨w₁, y', w₂, ew, lw, -, hS'⟩ := (ttY _).mp (hsub _ hXv)
    obtain ⟨e₁, e₂⟩ := List.append_inj ew (by omega)
    simp only [List.cons.injEq] at e₂
    rw [e₁, e₂.2]
    exact (sS _).mp hS'
  refine ⟨_, run, ?_⟩
  rw [sub2_eq, g_sub3T spZ zZ zS (by omega), bp_true.mpr incl]
  rfl

end Elixir.STTDescrProofsTest.Nest
