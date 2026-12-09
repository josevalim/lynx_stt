module

public import Erlang.program
public import RecSem

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Emptiness checks of a recursive group are sound: by induction on the size of values, a check that answers true
under a seen set whose keys hold no values below a size finds no values below that size. The walks of the kinds are
instantiated with the values below the size, `GWB s`. -/


/-- The function fields of groups without function constructors: the top function type. -/
theorem funTop_class {E : Term → Prop} : FunClass E FunTop where
  ops := {
    funF := fun {x} hx => by subst hx; exact FunA.funF (funA_top (E := E))
    union := fun {x y} hx hy m w hm run => by
      subst hx; subst hy
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      rw [show funTopT = .tuple #[.atom "negation", .map []] from rfl, fun_top_union n] at run; cases run
      exact ⟨rfl, fun _ => by simp [funTopT]⟩
    inter := fun {x y} hx hy m w hm run _ => by
      subst hx; subst hy
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      rw [fun_top_inter n] at run; cases run
      exact ⟨rfl, fun _ => by simp⟩
    diff := fun {x y} hx hy m w hm run kw => by
      subst hx; subst hy
      rw [fun_top_diff m] at run; cases run
      simp [kept] at kw }
  top := rfl
  funA := fun {x} hx => by subst hx; exact funA_top


/-- Walking the lines of a BDD, continuing each into `next`, answers true only when no point of the walked positives,
outside the negations, satisfies both, when intersecting positives with literals is exact and the walk of `next` is
sound. -/
theorem walk_sound_next {W : Type} (dsp : Dispatcher) (kind S next : Term) (Inv L : Term → Prop) (Good : W → Prop)
    (InP LitS : Term → W → Prop) (val : W → Term → Bool) (hval : ∀ w t, L t → (val w t = Bool.true ↔ LitS t w))
    (inter : ∀ p t, Inv p → L t →
      (Elixir.Module.Types.Descr.«bdd_line_intersection/4» dsp kind p t S = .ok (.atom "empty") ∧
          ∀ w, Good w → InP p w → ¬LitS t w) ∨
        ∃ p', Inv p' ∧ (∃ a b, p' = .tuple #[a, b]) ∧
          Elixir.Module.Types.Descr.«bdd_line_intersection/4» dsp kind p t S = .ok p' ∧
          ∀ w, Good w → (InP p' w ↔ InP p w ∧ LitS t w))
    (hnext : ∀ pos negs, Inv pos → (∀ N ∈ negs, L N) → ∃ b : Bool,
      Elixir.Module.Types.Descr.«bdd_lines_empty?/6» dsp kind pos (Term.list negs) (.atom "bdd_top") next S =
        .ok (boolAtom b) ∧
      (b = Bool.true → ∀ w, Good w → InP pos w → (∀ N ∈ negs, ¬LitS N w) → eval (val w) next = Bool.false)) :
    ∀ (ok : Term → Prop) (x : Term), Bdd ok x → (∀ t, ok t → L t) → ∀ pos negs, Inv pos → (∀ N ∈ negs, L N) →
      ∃ b : Bool, Elixir.Module.Types.Descr.«bdd_lines_empty?/6» dsp kind pos (Term.list negs) x next S =
          .ok (boolAtom b) ∧
        (b = Bool.true → ∀ w, Good w → InP pos w → (∀ N ∈ negs, ¬LitS N w) →
          (eval (val w) x && eval (val w) next) = Bool.false) := by
  refine Bdd.induction (P := fun ok x => (∀ t, ok t → L t) → ∀ pos negs, Inv pos → (∀ N ∈ negs, L N) →
      ∃ b : Bool, Elixir.Module.Types.Descr.«bdd_lines_empty?/6» dsp kind pos (Term.list negs) x next S =
          .ok (boolAtom b) ∧
        (b = Bool.true → ∀ w, Good w → InP pos w → (∀ N ∈ negs, ¬LitS N w) →
          (eval (val w) x && eval (val w) next) = Bool.false)) ?_ ?_ ?_ ?_
  · intro ok _ pos negs hp hn
    obtain ⟨b, run, sem⟩ := hnext pos negs hp hn
    exact ⟨b, run, fun hb w g hw hneg => by simpa using sem hb w g hw hneg⟩
  · intro ok _ pos negs _ _
    exact ⟨Bool.true, lines_bot _ _ _ _ _ _, fun _ w _ _ _ => by simp⟩
  · intro ok k x y okl lits pos negs hp hn
    have hl := lits _ okl
    rcases inter pos _ hp hl with ⟨empty, none⟩ | ⟨p', hp', ⟨a, b, rfl⟩, run, sem'⟩
    · refine ⟨Bool.true, lines_leaf_next_empty _ _ _ _ _ _ _ _ _ empty, fun _ w g hw _ => ?_⟩
      rw [eval_leaf]
      cases e : val w (.tuple #[.integer k, x, y])
      · rfl
      · exact absurd ((hval w _ hl).mp e) (none w g hw)
    · obtain ⟨b, run', sem⟩ := hnext _ negs hp' hn
      refine ⟨b, by rw [lines_leaf_next_pos _ _ _ _ _ _ _ _ _ _ _ run]; exact run', fun hb w g hw hneg => ?_⟩
      rw [eval_leaf]
      cases e : val w (.tuple #[.integer k, x, y])
      · rfl
      · rw [sem hb w g ((sem' w g).mpr ⟨hw, (hval w _ hl).mp e⟩) hneg]; rfl
  · intro ok h lit c u d isl okl hc hu hd ic iu idd lits pos negs hp hn
    have hl := lits _ okl
    have lits' : ∀ t, Above ok lit t → L t := fun t ht => lits t ht.1
    have hn' : ∀ N ∈ lit :: negs, L N := fun N m => by
      rcases List.mem_cons.mp m with rfl | m
      · exact hl
      · exact hn N m
    obtain ⟨bd, rd, sd⟩ := idd lits' pos (lit :: negs) hp hn'
    obtain ⟨bu, ru, su⟩ := iu lits' pos negs hp hn
    rw [list_cons] at rd
    have dPart : bd = Bool.true → ∀ w, Good w → InP pos w → (∀ N ∈ negs, ¬LitS N w) → val w lit = Bool.false →
        (eval (val w) d && eval (val w) next) = Bool.false := fun hb w g hw hneg nl =>
      sd hb w g hw fun N m => by
        rcases List.mem_cons.mp m with rfl | m
        · exact fun h => by rw [(hval w _ hl).mpr h] at nl; cases nl
        · exact hneg N m
    have fin : ∀ w, (val w lit = Bool.false → (eval (val w) d && eval (val w) next) = Bool.false) →
        (val w lit = Bool.true → (eval (val w) c && eval (val w) next) = Bool.false) →
        (eval (val w) u && eval (val w) next) = Bool.false →
        (eval (val w) (.tuple #[.integer h, lit, c, u, d]) && eval (val w) next) = Bool.false := by
      intro w a₁ a₂ a₃
      rw [eval_node]
      cases e : val w lit
      · have a := a₁ e
        revert a a₃
        generalize eval (val w) c = C; generalize eval (val w) u = U; generalize eval (val w) d = Dd
        generalize eval (val w) next = Nx
        cases C <;> cases U <;> cases Dd <;> cases Nx <;> simp
      · have a := a₂ e
        revert a a₃
        generalize eval (val w) c = C; generalize eval (val w) u = U; generalize eval (val w) d = Dd
        generalize eval (val w) next = Nx
        cases C <;> cases U <;> cases Dd <;> cases Nx <;> simp
    rcases inter pos lit hp hl with ⟨empty, none⟩ | ⟨p2, hp2, ⟨a, b, rfl⟩, run, sem2⟩
    · refine ⟨bd && bu, ?_, fun hb w g hw hneg => ?_⟩
      · rw [Elixir.Module.Types.Descr.«bdd_lines_empty?/6».eq_def]
        cases bd <;> cases bu <;> simp [empty, rd, ru, Lynx.Except.andAlso, boolAtom]
      · simp only [Bool.and_eq_true] at hb
        exact fin w (dPart hb.1 w g hw hneg) (fun e => absurd ((hval w _ hl).mp e) (none w g hw))
          (su hb.2 w g hw hneg)
    · obtain ⟨bc, rc, sc⟩ := ic lits' _ negs hp2 hn
      refine ⟨bd && bc && bu, ?_, fun hb w g hw hneg => ?_⟩
      · rw [Elixir.Module.Types.Descr.«bdd_lines_empty?/6».eq_def]
        cases bd <;> cases bc <;> cases bu <;> simp [run, rd, rc, ru, Lynx.Except.andAlso, boolAtom]
      · simp only [Bool.and_eq_true] at hb
        exact fin w (dPart hb.1.1 w g hw hneg)
          (fun e => sc hb.1.2 w g ((sem2 w g).mpr ⟨hw, (hval w _ hl).mp e⟩) hneg) (su hb.2 w g hw hneg)


section
variable {E : Term → Prop} {K : Nat} {V : Type} {den : Term → V → Prop} {Safe : List (Term × Term) → Prop}

/-- Walking two tuple BDDs answers true only when no tuple satisfies both, under sound element checks. -/
theorem tuple_walk_sound (ops : ElemOk E K) (dops : ElemDiff E K) (sem : ElemSound E K V den Safe)
    {S : List (Term × Term)} (hS : Safe S) {m : Nat} (hm : K + 1 ≤ m) {x y : Term} {okx oky : Term → Prop}
    (wx : Bdd okx x) (lx : ∀ t, okx t → TupleLit E t) (wy : Bdd oky y) (ly : ∀ t, oky t → TupleLit E t) :
    ∃ b : Bool, Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "tuple") (.tuple #[.atom "open", .nil])
        .nil x y (.map S) = .ok (boolAtom b) ∧
      (b = Bool.true → ∀ v : List V, (eval (valT E den v) x && eval (valT E den v) y) = Bool.false) := by
  have inter : ∀ p t, TuplePos E p → TupleLit E t →
      (Elixir.Module.Types.Descr.«bdd_line_intersection/4» (D m) (.atom "tuple") p t (.map S) = .ok (.atom "empty") ∧
          ∀ v : List V, True → InPos den p v → ¬LitSem den t v) ∨
        ∃ p', TuplePos E p' ∧ (∃ a b, p' = .tuple #[a, b]) ∧
          Elixir.Module.Types.Descr.«bdd_line_intersection/4» (D m) (.atom "tuple") p t (.map S) = .ok p' ∧
          ∀ v : List V, True → (InPos den p' v ↔ InPos den p v ∧ LitSem den t v) := by
    intro p t hp ht
    rw [line_inter_tuple]
    rcases inter_sem ops sem.toElemSemOps hm hp ht (.map S) with ⟨run, none⟩ | ⟨p', run, hp', sem'⟩
    · exact Or.inl ⟨run, fun v _ => none v⟩
    · refine Or.inr ⟨p', hp', ?_, run, fun v _ => sem' v⟩
      obtain ⟨tag, l, rfl, -⟩ := hp'
      exact ⟨_, _, rfl⟩
  have hval : ∀ (v : List V) t, TupleLit E t → (valT E den v t = Bool.true ↔ LitSem den t v) :=
    fun v t ht => valT_iff sem.toElemSemOps ht
  have line : ∀ pos negs, TuplePos E pos → (∀ N ∈ negs, TupleLit E N) → ∃ b : Bool,
      Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "tuple") pos (Term.list negs) (.atom "bdd_top")
        (.atom "bdd_top") (.map S) = .ok (boolAtom b) ∧
      (b = Bool.true → ∀ v : List V, True → InPos den pos v → (∀ N ∈ negs, ¬LitSem den N v) →
        eval (valT E den v) (.atom "bdd_top") = Bool.false) := by
    intro pos negs hp hn
    obtain ⟨tag, l, rfl, g, el⟩ := hp
    rw [lines_top, line_empty_tuple]
    obtain ⟨b, hb⟩ := line_seen_total (tag := tag) ops dops S el hn
    refine ⟨b, hb m hm, fun e v _ hv hneg => ?_⟩
    have f := line_seen_false ops dops sem hm S hS g el hn v (inPos_iff.mp hv) hneg
    have r := hb m hm
    dsimp only at r
    rw [r, e] at f
    simp [boolAtom] at f
  have next : ∀ pos negs, TuplePos E pos → (∀ N ∈ negs, TupleLit E N) → ∃ b : Bool,
      Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "tuple") pos (Term.list negs) (.atom "bdd_top") y
        (.map S) = .ok (boolAtom b) ∧
      (b = Bool.true → ∀ v : List V, True → InPos den pos v → (∀ N ∈ negs, ¬LitSem den N v) →
        eval (valT E den v) y = Bool.false) := by
    intro pos negs hp hn
    by_cases yt : y = .atom "bdd_top"
    · subst yt; exact line pos negs hp hn
    · obtain ⟨b, run, ex⟩ := walk_sound_next (D m) (.atom "tuple") (.map S) (.atom "bdd_top") (TuplePos E)
        (TupleLit E) (fun _ : List V => True) (InPos den) (LitSem den) (valT E den) hval inter line oky y wy ly
        pos negs hp hn
      refine ⟨b, by rw [lines_top_next _ _ _ _ _ _ yt]; exact run, fun hb v g hv hneg => ?_⟩
      have := ex hb v g hv hneg
      simpa using this
  obtain ⟨b, run, ex⟩ := walk_sound_next (D m) (.atom "tuple") (.map S) y (TuplePos E) (TupleLit E)
    (fun _ : List V => True) (InPos den) (LitSem den) (valT E den) hval inter next okx x wx lx
    (.tuple #[.atom "open", .nil]) [] ⟨"open", [], rfl, Or.inl rfl, by simp⟩ (by simp)
  exact ⟨b, by simpa [Term.list] using run, fun hb v => ex hb v trivial ⟨"open", [], rfl, InT.open_nil v⟩ (by simp)⟩

end


section
variable {E : Term → Prop} {K : Nat} {V : Type} {den : Term → V → Prop} {Safe : List (Term × Term) → Prop}
  {tl : V → Prop}

/-- Walking two list BDDs answers true only when no list satisfies both, under sound element checks. -/
theorem nl_walk_sound (ops : ElemOk E K) (dops : ElemDiff E K) (sem : ElemSoundS E K V den Safe)
    (tsem : TailSem E den tl) {S : List (Term × Term)} (hS : Safe S) {m : Nat} (hm : K + 2 ≤ m) {x y : Term}
    {okx oky : Term → Prop} (wx : Bdd okx x) (lx : ∀ t, okx t → LLit E t) (wy : Bdd oky y)
    (ly : ∀ t, oky t → LLit E t) :
    ∃ b : Bool, Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "list") (.tuple #[.atom "term", .atom "term"])
        .nil x y (.map S) = .ok (boolAtom b) ∧
      (b = Bool.true → ∀ v : LV V, v.xs ≠ [] → ¬tl v.last →
        (eval (valL E den v) x && eval (valL E den v) y) = Bool.false) := by
  have inter : ∀ p t, ListPos E p → LLit E t →
      (Elixir.Module.Types.Descr.«bdd_line_intersection/4» (D m) (.atom "list") p t (.map S) = .ok (.atom "empty") ∧
          ∀ v : LV V, (v.xs ≠ [] ∧ ¬tl v.last) → InPosL den p v → ¬LLitSem den t v) ∨
        ∃ p', ListPos E p' ∧ (∃ a b, p' = .tuple #[a, b]) ∧
          Elixir.Module.Types.Descr.«bdd_line_intersection/4» (D m) (.atom "list") p t (.map S) = .ok p' ∧
          ∀ v : LV V, (v.xs ≠ [] ∧ ¬tl v.last) → (InPosL den p' v ↔ InPosL den p v ∧ LLitSem den t v) := by
    intro p t hp ht
    rcases list_inter_val ops sem.toElemSound (show K ≤ m by omega) S hS hp ht with ⟨run, none⟩ |
      ⟨a, b, ha, hb, run, sem'⟩
    · exact Or.inl ⟨run, fun v g => none v g.1⟩
    · exact Or.inr ⟨_, ⟨a, b, rfl, ha, hb⟩, ⟨a, b, rfl⟩, run, fun v _ => sem' v⟩
  have hval : ∀ (v : LV V) t, LLit E t → (valL E den v t = Bool.true ↔ LLitSem den t v) :=
    fun v t ht => valL_iff sem.toElemSemOps ht
  have line : ∀ pos negs, ListPos E pos → (∀ N ∈ negs, LLit E N) → ∃ b : Bool,
      Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "list") pos (Term.list negs) (.atom "bdd_top")
        (.atom "bdd_top") (.map S) = .ok (boolAtom b) ∧
      (b = Bool.true → ∀ v : LV V, (v.xs ≠ [] ∧ ¬tl v.last) → InPosL den pos v → (∀ N ∈ negs, ¬LLitSem den N v) →
        eval (valL E den v) (.atom "bdd_top") = Bool.false) := by
    intro pos negs hp hn
    obtain ⟨a, b, rfl, ha, hb⟩ := hp
    obtain ⟨r, hr⟩ := line_list_total ops dops tsem.ok S ha hb hn
    have run := hr m hm
    dsimp only at run
    refine ⟨r, by rw [lines_top, line_empty_list]; exact run, fun e v g hv hneg => ?_⟩
    subst e
    obtain ⟨hxs, hl⟩ := inPosL_iff.mp hv
    obtain ⟨N, mN, hN⟩ := nl_line_sound ops dops sem tsem S hS ha hb hn hm run v.xs g.1 hxs v.last hl g.2
    exact absurd hN (hneg N mN)
  have next : ∀ pos negs, ListPos E pos → (∀ N ∈ negs, LLit E N) → ∃ b : Bool,
      Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "list") pos (Term.list negs) (.atom "bdd_top") y
        (.map S) = .ok (boolAtom b) ∧
      (b = Bool.true → ∀ v : LV V, (v.xs ≠ [] ∧ ¬tl v.last) → InPosL den pos v → (∀ N ∈ negs, ¬LLitSem den N v) →
        eval (valL E den v) y = Bool.false) := by
    intro pos negs hp hn
    by_cases yt : y = .atom "bdd_top"
    · subst yt; exact line pos negs hp hn
    · obtain ⟨b, run, ex⟩ := walk_sound_next (D m) (.atom "list") (.map S) (.atom "bdd_top") (ListPos E) (LLit E)
        (fun v : LV V => v.xs ≠ [] ∧ ¬tl v.last) (InPosL den) (LLitSem den) (valL E den) hval inter line oky y wy ly
        pos negs hp hn
      refine ⟨b, by rw [lines_top_next _ _ _ _ _ _ yt]; exact run, fun hb v g hv hneg => ?_⟩
      have := ex hb v g hv hneg
      simpa using this
  obtain ⟨b, run, ex⟩ := walk_sound_next (D m) (.atom "list") (.map S) y (ListPos E) (LLit E)
    (fun v : LV V => v.xs ≠ [] ∧ ¬tl v.last) (InPosL den) (LLitSem den) (valL E den) hval inter next okx x wx lx
    (.tuple #[.atom "term", .atom "term"]) [] ⟨_, _, rfl, ops.term, ops.term⟩ (by simp)
  exact ⟨b, by simpa [Term.list] using run, fun hb v ne nl =>
    ex hb v ⟨ne, nl⟩ (inPosL_iff.mpr ⟨fun x _ => sem.term x, sem.term _⟩) (by simp)⟩

end


section
variable {E : Term → Prop} {K : Nat} {V : Type} {den : Term → V → Prop} {Safe : List (Term × Term) → Prop}

/-- Walking two map BDDs answers true only when no map satisfies both, under sound element checks. -/
theorem map_walk_sound (ops : ElemOk E K) (dops : ElemDiff E K) (esem : ElemSoundS E K V den Safe)
    (jops : ElemDisj E K) {S : List (Term × Term)} (hS : Safe S) {m : Nat} (hm : K + 4 ≤ m) {x y : Term}
    {okx oky : Term → Prop} (wx : Bdd okx x) (lx : ∀ t, okx t → MapLitV E t) (wy : Bdd oky y)
    (ly : ∀ t, oky t → MapLitV E t) :
    ∃ b : Bool, Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "map") (.tuple #[.atom "open", .nil])
        .nil x y (.map S) = .ok (boolAtom b) ∧
      (b = Bool.true → ∀ w : MW V, (eval (valM E den w) x && eval (valM E den w) y) = Bool.false) := by
  have inter : ∀ p t, MapPosV E p → MapLitV E t →
      (Elixir.Module.Types.Descr.«bdd_line_intersection/4» (D m) (.atom "map") p t (.map S) = .ok (.atom "empty") ∧
          ∀ w : MW V, True → InPosM den p w → ¬NSem den t w) ∨
        ∃ p', MapPosV E p' ∧ (∃ a b, p' = .tuple #[a, b]) ∧
          Elixir.Module.Types.Descr.«bdd_line_intersection/4» (D m) (.atom "map") p t (.map S) = .ok p' ∧
          ∀ w : MW V, True → (InPosM den p' w ↔ InPosM den p w ∧ NSem den t w) := by
    intro p t hp ht
    rw [line_inter_map]
    rcases inter_val ops dops esem.toElemSound (m := m) (by omega) hS hp ht with ⟨run, none⟩ | ⟨p', run, hp', sem'⟩
    · exact Or.inl ⟨run, fun w _ => none w⟩
    · refine Or.inr ⟨p', hp', ?_, run, fun w _ => sem' w⟩
      obtain ⟨tag, l, rfl, -⟩ := hp'
      exact ⟨_, _, rfl⟩
  have hval : ∀ (w : MW V) t, MapLitV E t → (valM E den w t = Bool.true ↔ NSem den t w) :=
    fun w t ht => ⟨valM_lit ops dops esem.toElemSound ht, valM_true ht⟩
  have line : ∀ pos negs, MapPosV E pos → (∀ N ∈ negs, MapLitV E N) → ∃ b : Bool,
      Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "map") pos (Term.list negs) (.atom "bdd_top")
        (.atom "bdd_top") (.map S) = .ok (boolAtom b) ∧
      (b = Bool.true → ∀ w : MW V, True → InPosM den pos w → (∀ N ∈ negs, ¬NSem den N w) →
        eval (valM E den w) (.atom "bdd_top") = Bool.false) := by
    intro pos negs hp hn
    obtain ⟨tag, l, rfl, gt, sl⟩ := hp
    rw [lines_top, line_empty_map]
    obtain ⟨b, hb⟩ := init_total ops dops jops S gt.plain (fun e me => (sl.1 e me).2) (fun t m => (hn t m).plain)
    have run := hb m (by omega)
    dsimp only at run
    refine ⟨b, run, fun e w _ hw hneg => ?_⟩
    subst e
    obtain ⟨N, mN, hN⟩ := init_sound ops dops esem jops hm hS gt sl hn (by simpa [boolAtom] using run) w
      (inPosM_iff.mp hw)
    exact absurd hN (hneg N mN)
  have next : ∀ pos negs, MapPosV E pos → (∀ N ∈ negs, MapLitV E N) → ∃ b : Bool,
      Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom "map") pos (Term.list negs) (.atom "bdd_top") y
        (.map S) = .ok (boolAtom b) ∧
      (b = Bool.true → ∀ w : MW V, True → InPosM den pos w → (∀ N ∈ negs, ¬NSem den N w) →
        eval (valM E den w) y = Bool.false) := by
    intro pos negs hp hn
    by_cases yt : y = .atom "bdd_top"
    · subst yt; exact line pos negs hp hn
    · obtain ⟨b, run, ex⟩ := walk_sound_next (D m) (.atom "map") (.map S) (.atom "bdd_top") (MapPosV E)
        (MapLitV E) (fun _ : MW V => True) (InPosM den) (NSem den) (valM E den) hval inter line oky y wy ly
        pos negs hp hn
      refine ⟨b, by rw [lines_top_next _ _ _ _ _ _ yt]; exact run, fun hb w g hw hneg => ?_⟩
      have := ex hb w g hw hneg
      simpa using this
  obtain ⟨b, run, ex⟩ := walk_sound_next (D m) (.atom "map") (.map S) y (MapPosV E) (MapLitV E)
    (fun _ : MW V => True) (InPosM den) (NSem den) (valM E den) hval inter next okx x wx lx
    (.tuple #[.atom "open", .nil]) [] ⟨.atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩ (by simp)
  exact ⟨b, by simpa [Term.list] using run, fun hb w =>
    ex hb w trivial (inPosM_iff.mpr (msem_open_top w)) (by simp)⟩

end

/-- The size of a value. -/
noncomputable def sz (w : GW) : Nat := sizeOf w.1

/-- Values below a size. -/
abbrev GWB (s : Nat) : Type := {w : GW // sz w < s}

/-- A value below a size, or a given one otherwise. -/
noncomputable def liftB {s : Nat} (d : GWB s) (w : GW) : GWB s :=
  if hw : sz w < s then ⟨w, hw⟩ else d

theorem liftB_val {s : Nat} (d : GWB s) {w : GW} (hw : sz w < s) : (liftB d w).1 = w := by
  simp [liftB, hw]

section
variable {Fn : Term → Prop} {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K) (no : NodesOk Fn Nd L N exp)
include g no

/-- The checks on the semantic element types of a group run from some call depth. -/
theorem eld_ops : ∃ K', K + 3 ≤ K' ∧ ElemOk (ELd Fn Nd L N) K' ∧ ElemDiff (ELd Fn Nd L N) K' ∧
    ElemDisj (ELd Fn Nd L N) K' := by
  obtain ⟨ops, jops⟩ := totOk_elemOk (group_totOk g)
  generalize K + 14 * ((univ Nd L N).length + 1) = K' at ops jops
  refine ⟨K' + K + 3, by omega, ⟨⟨.atom _, Or.inl rfl⟩, fun ha hb => ?_, fun ha S _ => ?_, ?_, by omega,
    fun ha hb S _ => ?_, fun ha hb S _ => ?_⟩, ⟨fun ha hb => ?_⟩, ⟨fun ha hb S _ => ?_⟩⟩
  · obtain ⟨c, hc, run, -⟩ := eld_inter g no ha hb
    exact ⟨c, hc, fun m hm => run m (by omega)⟩
  · obtain ⟨b, run⟩ := ops.empty (eld_el no.fn.funA ha) S
    exact ⟨b, fun m hm => run m (by omega)⟩
  · exact ⟨hashD_map.mpr fun e me => by simp at me,
      Or.inr (Or.inr ⟨[], rfl, ⟨fun q h => by simp [mapLookup] at h, fun name w h => by simp [mapLookup] at h⟩⟩)⟩
  · obtain ⟨b, run⟩ := ops.sub (eld_el no.fn.funA ha) (eld_el no.fn.funA hb) S
    exact ⟨b, fun m hm => run m (by omega)⟩
  · obtain ⟨b, run⟩ := ops.gsub (eld_el no.fn.funA ha) (eld_el no.fn.funA hb) S
    exact ⟨b, fun m hm => run m (by omega)⟩
  · obtain ⟨c, hc, run, -⟩ := eld_diff g no ha hb
    exact ⟨c, hc, fun m hm => run m (by omega)⟩
  · exact (jops.disj (eld_el no.fn.funA ha) (eld_el no.fn.funA hb) S).mono (by omega)

/-- The plain operations on the values below a size. -/
theorem semB (s : Nat) {K' : Nat} (hK : K + 3 ≤ K') :
    ElemSemOps (ELd Fn Nd L N) K' (GWB s) (fun a w => gdw (E0 Nd L N) Nd exp a w.1) where
  term := fun w => gden_term (term_notin no) w.1.1
  inter := fun {a b c m} ha hb hm run w => by
    obtain ⟨c', -, run', sem⟩ := eld_inter g no ha hb
    rw [run' m (by omega)] at run; cases run
    exact sem w.1
  diff := fun {a b c m} ha hb hm run w => by
    obtain ⟨c', -, run', sem⟩ := eld_diff g no ha hb
    rw [run' m (by omega)] at run; cases run
    exact sem w.1
  resp := fun he he' c d => gdw_resp no he he' c _ d

end


section
variable {Fn : Term → Prop} {Nd L : List Term} {N : Nat} {exp : Term → Term}

variable (Fn Nd L N exp) in
/-- Keys the walks of the group put: nodes, and kinds with their fields. -/
def GrpKey (k : Term) : Prop :=
  k ∈ Nd ∨ (∃ (K : String) (x : Term), k = .cons (.atom K) x ∧
    FieldC Fn (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) K x) ∨
    ∃ (K : String) (x y : Term), k = disjKey K x y ∧
      FieldC Fn (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) K x ∧
      FieldC Fn (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) K y

variable (Fn Nd L N exp) in
/-- The values a key of the group holds. -/
def keyDen (k : Term) (w : GW) : Prop :=
  (k ∈ Nd ∧ gdw (E0 Nd L N) Nd exp k w) ∨
    (∃ (K : String) (x : Term), k = .cons (.atom K) x ∧ (gptW (E0 Nd L N) Nd exp w).1.1 = K ∧
      dn K (some x) (gptW (E0 Nd L N) Nd exp w).1.2 = Bool.true) ∨
    ∃ (K : String) (x y : Term), k = disjKey K x y ∧ (gptW (E0 Nd L N) Nd exp w).1.1 = K ∧
      dn K (some x) (gptW (E0 Nd L N) Nd exp w).1.2 = Bool.true ∧
      dn K (some y) (gptW (E0 Nd L N) Nd exp w).1.2 = Bool.true

variable (Fn Nd L N exp) in
/-- Seen sets whose keys hold no values below a size. -/
def GoodB (S : List (Term × Term)) (t : Nat) : Prop :=
  ∀ e ∈ S, ∀ k, GrpKey Fn Nd L N k → Term.compareExact (Term.fuel k e.1) k e.1 = .eq →
    ∀ w, keyDen Nd L N exp k w → t ≤ sz w

theorem GoodB.mono {S : List (Term × Term)} {t t' : Nat} (h : GoodB Fn Nd L N exp S t) (le : t' ≤ t) :
    GoodB Fn Nd L N exp S t' :=
  fun e me k gk c w hw => Nat.le_trans le (h e me k gk c w hw)

variable (Fn Nd L N exp) in
/-- Emptiness and inclusion checks under seen sets without values below a size find no values below it. -/
def SoundAt (K' s : Nat) : Prop :=
  ∀ S, GoodB Fn Nd L N exp S s →
    (∀ a m, ELd Fn Nd L N a → K' ≤ m →
      Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S) = .ok (.atom "true") →
      ∀ w, sz w < s → ¬gdw (E0 Nd L N) Nd exp a w) ∧
    (∀ a b m, ELd Fn Nd L N a → ELd Fn Nd L N b → K' ≤ m →
      Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a b (.map S) = .ok (.atom "true") →
      ∀ w, sz w < s → gdw (E0 Nd L N) Nd exp a w → gdw (E0 Nd L N) Nd exp b w)

end

section
variable {Fn : Term → Prop} {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K) (no : NodesOk Fn Nd L N exp)
include g no

/-- Sound checks below a size make sound element types of the values below it. -/
theorem soundB {K' s : Nat} (hK : K + 3 ≤ K') (h : SoundAt Fn Nd L N exp K' s) :
    ElemSoundS (ELd Fn Nd L N) K' (GWB s) (fun a w => gdw (E0 Nd L N) Nd exp a w.1) (fun S => GoodB Fn Nd L N exp S s) where
  toElemSemOps := semB g no s hK
  sound := fun ha hS hm run w => (h _ hS).1 _ _ ha hm run w.1 w.2
  subSound := fun ha hb hS hm run w hw => (h _ hS).2 _ _ _ ha hb hm run w.1 w.2 hw

end


/-- A value of a property of least size. -/
theorem exists_min {P : GW → Prop} {w : GW} (h : P w) :
    ∃ w₁, P w₁ ∧ sz w₁ ≤ sz w ∧ ∀ w', P w' → sz w₁ ≤ sz w' := by
  classical
  suffices H : ∀ n, ∀ w, sz w ≤ n → P w → ∃ w₁, P w₁ ∧ sz w₁ ≤ sz w ∧ ∀ w', P w' → sz w₁ ≤ sz w' from
    H _ w (Nat.le_refl _) h
  intro n
  induction n with
  | zero => exact fun w hw h => ⟨w, h, Nat.le_refl _, fun w' _ => by omega⟩
  | succ n ih =>
    intro w hw h
    by_cases ex : ∃ w', P w' ∧ sz w' < sz w
    · obtain ⟨w', h', lt⟩ := ex
      obtain ⟨w₁, h₁, le₁, min₁⟩ := ih w' (by omega) h'
      exact ⟨w₁, h₁, by omega, min₁⟩
    · exact ⟨w, h, Nat.le_refl _, fun w' h' => Nat.le_of_not_lt fun lt => ex ⟨w', h', lt⟩⟩

section
variable {Fn : Term → Prop} {Nd L : List Term} {N : Nat} {exp : Term → Term} (no : NodesOk Fn Nd L N exp)
include no

/-- Keys of the group equal by exact comparison hold the same values. -/
theorem keyDen_congr {k k' : Term} (gk : GrpKey Fn Nd L N k) (gk' : GrpKey Fn Nd L N k')
    (c : Term.compareExact (Term.fuel k k') k k' = .eq) {w : GW} (h : keyDen Nd L N exp k w) :
    keyDen Nd L N exp k' w := by
  have c' := Term.compare_eq_of_compareExact_eq _ _ c
  have cg : ∀ {K : String} {x x' : Term},
      FieldC Fn (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) K x →
      FieldC Fn (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) K x' →
      Term.compare (Term.fuel x x') x x' = .eq → (gptW (E0 Nd L N) Nd exp w).1.1 = K →
      dn K (some x) (gptW (E0 Nd L N) Nd exp w).1.2 = dn K (some x') (gptW (E0 Nd L N) Nd exp w).1.2 := by
    intro K x x' fx fx' cx hn
    subst hn
    exact fieldC_congr (FV := FVal (E0 Nd L N) (gdw (E0 Nd L N) Nd exp)) (kindsCongr _ _ tlw)
      (fun f => no.fn.ops.funF f) fx fx' cx _ (gptW _ _ _ w).2.2
  rcases gk with mk | ⟨K, x, rfl, fx⟩ | ⟨K, x, y, rfl, fx, fy⟩ <;>
    rcases gk' with mk' | ⟨K', x', rfl, fx'⟩ | ⟨K', x', y', rfl, fx', fy'⟩
  · rw [← no.distinct _ mk _ mk' c']; exact h
  · obtain ⟨k₀, z, S, rfl⟩ := no.shape _ mk
    rw [Term.compare_step] at c'; simp [Compare.compareStep] at c'
  · obtain ⟨k₀, z, S, rfl⟩ := no.shape _ mk
    rw [Term.compare_step] at c'; simp [Compare.compareStep, disjKey] at c'
  · obtain ⟨k₀, z, S, rfl⟩ := no.shape _ mk'
    rw [Term.compare_step] at c'; simp [Compare.compareStep] at c'
  · rw [Term.compare_cons, Ordering.then_eq_eq, Term.compare_atoms] at c'
    obtain ⟨cK, cx⟩ := c'
    have eK : K = K' := by simpa using cK
    subst eK
    rcases h with ⟨mk, -⟩ | ⟨K₁, x₁, e, hn, hd⟩ | ⟨K₁, x₁, y₁, e, -⟩
    · obtain ⟨k₀, y, S, e⟩ := no.shape _ mk; cases e
    · simp only [Term.cons.injEq, Term.atom.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact Or.inr (Or.inl ⟨_, x', rfl, hn, by rw [← cg fx fx' cx hn]; exact hd⟩)
    · simp [disjKey] at e
  · rw [disjKey, Term.compare_cons, Ordering.then_eq_eq] at c'
    rw [Term.compare_step] at c'; simp [Compare.compareStep] at c'
  · obtain ⟨k₀, z, S, rfl⟩ := no.shape _ mk'
    rw [Term.compare_step] at c'; simp [Compare.compareStep, disjKey] at c'
  · rw [disjKey, Term.compare_cons, Ordering.then_eq_eq] at c'
    rw [Term.compare_step] at c'; simp [Compare.compareStep] at c'
  · rw [disjKey, disjKey, Term.compare_cons, Ordering.then_eq_eq, Term.compare_cons, Ordering.then_eq_eq] at c'
    obtain ⟨cK, cx, cy⟩ := c'
    rw [Term.compare_tuple] at cK
    simp only [List.compareLex_cons_cons, Ordering.then_eq_eq, Term.compare_atoms, List.compareLex_nil_nil] at cK
    have eK : K = K' := by simpa using cK.2
    subst eK
    rcases h with ⟨mk, -⟩ | ⟨K₁, x₁, e, -⟩ | ⟨K₁, x₁, y₁, e, hn, hx, hy⟩
    · obtain ⟨k₀, y, S, e⟩ := no.shape _ mk; simp [disjKey] at e
    · simp [disjKey] at e
    · simp only [disjKey, Term.cons.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.atom.injEq,
        and_true, true_and] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact Or.inr (Or.inr ⟨_, x', y', rfl, hn, by rw [← cg fx fx' cx hn]; exact hx,
        by rw [← cg fy fy' cy hn]; exact hy⟩)

/-- Putting a key whose values are no smaller than a size keeps the seen set without values below it. -/
theorem goodB_put {S : List (Term × Term)} {t s : Nat} {k : Term} (gS : GoodB Fn Nd L N exp S t) (le : s ≤ t)
    (gk : GrpKey Fn Nd L N k) (hk : ∀ w, keyDen Nd L N exp k w → s ≤ sz w) :
    GoodB Fn Nd L N exp (S ++ [(k, .atom "true")]) s := by
  intro e me k' gk' c w hw
  rcases mem_put_seen.mp me with rfl | me
  · exact hk w (keyDen_congr no gk' gk c hw)
  · exact Nat.le_trans le (gS e me k' gk' c w hw)

end


theorem valT_attach {E : Term → Prop} {A B : Type} {den : Term → B → Prop} {den' : Term → A → Prop} (vs : List A)
    (f : {x // x ∈ vs} → B) (h : ∀ x t, den t (f x) ↔ den' t x.1) :
    valT E den (vs.attach.map f) = valT E den' vs := by
  calc valT E den (vs.attach.map f) = valT E (fun a x => den a (f x)) vs.attach := valT_map _ _ _
    _ = valT E (fun a x => den' a x.1) vs.attach := valT_congr fun x _ t => h x t
    _ = valT E den' (vs.attach.map Subtype.val) := (valT_map _ _ _).symm
    _ = valT E den' vs := by rw [List.attach_map_subtype_val]

section
variable {Fn : Term → Prop} {Nd L : List Term} {N : Nat} {exp : Term → Term}

theorem point_tuple {w : GW} (h : (gptW (E0 Nd L N) Nd exp w).1.1 = "tuple") :
    ∃ vs, w.1 = .tup vs ∧
      (gptW (E0 Nd L N) Nd exp w).1.2.2.2 = valT (E0 Nd L N) (fun a y => gden (E0 Nd L N) Nd exp y a) vs := by
  obtain ⟨v, hv⟩ := w
  cases v <;> simp [gptW, gpoint] at h ⊢

end

section
variable {Fn : Term → Prop} {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K) (no : NodesOk Fn Nd L N exp)
include g no

omit g in
/-- The components of a tuple value, below its size, evaluate the literals of the group as the tuple does. -/
theorem tuple_lift {w : GW} {vs : List GVal} (hv : w.1 = .tup vs) :
    ∃ v' : List (GWB (sz w)), ∀ t, TupleLit (E0 Nd L N) t →
      valT (ELd Fn Nd L N) (fun a y => gdw (E0 Nd L N) Nd exp a y.1) v' t =
        valT (E0 Nd L N) (fun a y => gden (E0 Nd L N) Nd exp y a) vs t := by
  have wf : ∀ y ∈ vs, GVal.WF y := fun y my => w.2.comp (by rw [hv]; exact my)
  have small : ∀ y ∈ vs, sz (toW y) < sz w := fun y my => by
    simp only [sz, toW_val (wf y my), hv]
    exact GVal.sizeOf_comp (show GVal.Comp y (.tup vs) from my)
  refine ⟨vs.attach.map fun y => ⟨toW y.1, small y.1 y.2⟩, fun t ht => ?_⟩
  have e₁ : valT (ELd Fn Nd L N) (fun a y => gdw (E0 Nd L N) Nd exp a y.1)
      (vs.attach.map fun y => (⟨toW y.1, small y.1 y.2⟩ : GWB (sz w))) =
      valT (ELd Fn Nd L N) (gdw (E0 Nd L N) Nd exp) (vs.map toW) := by
    rw [valT_attach (E := ELd Fn Nd L N) (den := fun a (y : GWB (sz w)) => gdw (E0 Nd L N) Nd exp a y.1)
      (den' := fun a y => gdw (E0 Nd L N) Nd exp a (toW y)) vs (fun y => ⟨toW y.1, small y.1 y.2⟩)
      (fun _ _ => Iff.rfl)]
    exact (valT_map _ _ _).symm
  have e₂ : valT (E0 Nd L N) (fun a y => gden (E0 Nd L N) Nd exp y a) vs =
      valT (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) (vs.map toW) := by
    rw [valT_map]
    exact valT_congr fun y my a => by rw [gdw, toW_val (wf y my)]
  rw [e₁, e₂]
  have resp : ∀ (e e' : Term) (y : GW), ELd Fn Nd L N e → ELd Fn Nd L N e' → Term.compare (Term.fuel e e') e e' = .eq →
      gdw (E0 Nd L N) Nd exp e' y → gdw (E0 Nd L N) Nd exp e y := fun e e' y he he' c d => gdw_resp no he he' c y d
  have ht' : TupleLit (ELd Fn Nd L N) t := by
    obtain ⟨k, tag, l, rfl, gt, el⟩ := ht
    exact ⟨k, tag, l, rfl, gt, fun e me => e0_eld (el e me)⟩
  have i₁ := valT_iffR resp ht' (v := vs.map toW)
  have i₂ := valT_iffR (E := E0 Nd L N) (fun e e' y he he' c d => resp e e' y (e0_eld he) (e0_eld he') c d) ht
    (v := vs.map toW)
  cases h₁ : valT (ELd Fn Nd L N) (gdw (E0 Nd L N) Nd exp) (vs.map toW) t <;>
    cases h₂ : valT (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) (vs.map toW) t <;> simp_all

end


section
variable {Fn : Term → Prop} {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K) (no : NodesOk Fn Nd L N exp)
include g no

omit g in
theorem keyDen_kind {K₀ : String} {x : Term} {w : GW} (h : keyDen Nd L N exp (.cons (.atom K₀) x) w) :
    (gptW (E0 Nd L N) Nd exp w).1.1 = K₀ ∧ dn K₀ (some x) (gptW (E0 Nd L N) Nd exp w).1.2 = Bool.true := by
  rcases h with ⟨mk, -⟩ | ⟨K₁, x₁, e, hn, hd⟩ | ⟨K₁, x₁, y₁, e, -⟩
  · obtain ⟨k, y, S, e⟩ := no.shape _ mk; cases e
  · simp only [Term.cons.injEq, Term.atom.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨hn, hd⟩
  · simp [disjKey] at e

/-- A tuple walk under a seen set without the key of its field, whose keys hold no values smaller than a tuple of
the field below the sizes the checks are sound for, answers false. -/
theorem tuple_step {K' n : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd Fn Nd L N) K') (dops : ElemDiff (ELd Fn Nd L N) K')
    (IH : ∀ s < n, SoundAt Fn Nd L N exp K' s) {x : Term} (fx : TField (E0 Nd L N) x) {S : List (Term × Term)}
    (fresh : S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom "tuple") x) e.1)
      (.cons (.atom "tuple") x) e.1 = .eq)) = Bool.false)
    {t : Nat} (gS : GoodB Fn Nd L N exp S t) {w : GW} (hw : keyDen Nd L N exp (.cons (.atom "tuple") x) w)
    (le : sz w ≤ t) (lt : sz w < n) {m : Nat} (hm : K' + 1 ≤ m) :
    Elixir.Module.Types.Descr.«tuple_empty?/2» (D m) x (.map S) = .ok (.atom "false") := by
  obtain ⟨w₁, h₁, le₁, min₁⟩ := exists_min hw
  rw [tuple_empty_step fresh]
  have gk : GrpKey Fn Nd L N (.cons (.atom "tuple") x) := Or.inr (Or.inl ⟨"tuple", x, rfl, Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨rfl, fx⟩))))⟩)
  have gS₂ := goodB_put no gS (Nat.le_trans le₁ le) gk fun w' h' => min₁ w' h'
  rcases fx with ⟨k, rfl⟩ | wx
  · exact tuple_walk_top_leaf _ _ _
  obtain ⟨hn, hd⟩ := keyDen_kind no h₁
  obtain ⟨vs, hv, hρ⟩ := point_tuple hn
  obtain ⟨v', agree⟩ := tuple_lift no hv
  have sem := soundB g no hK (IH (sz w₁) (by omega))
  have okLit : ∀ t, TLit (E0 Nd L N) t → TupleOk (ELd Fn Nd L N) t := fun t ht => by
    obtain ⟨⟨⟨k, tag, l, rfl, gt, el⟩, nt⟩, -⟩ := ht
    exact ⟨⟨k, tag, l, rfl, gt, fun e me => e0_eld (el e me)⟩, nt⟩
  have ev : eval (valT (ELd Fn Nd L N) (fun a y => gdw (E0 Nd L N) Nd exp a y.1) v') x = Bool.true := by
    rw [eval_ext wx (ρ := valT (E0 Nd L N) (fun a y => gden (E0 Nd L N) Nd exp y a) vs)
      fun t ht => agree t ht.1.1, ← hρ, ← denO_bdd tlit_not wx, ← dn_tuple]
    exact hd
  have f := tuple_bdd_false ops dops sem.toElemSound (m := m) (by omega) _ gS₂ wx okLit _ [] ⟨"open", [], rfl,
    Or.inl rfl, by simp⟩ (by simp) v' ⟨"open", [], rfl, InT.open_nil v'⟩ (by simp) ev
  simpa [Term.list] using f

end


theorem lookup_noList (M : List (Term × Term)) (name : String) :
    mapLookup (noList M) (.atom name) = if name = "list" then Option.none else mapLookup M (.atom name) := by
  simp only [noList, mapLookup_remove]
  by_cases h : name = "list"
  · subst h; simp [compareExact_eq_atom]
  · have : Term.compareExact (Term.fuel (.atom name) (.atom "list")) (.atom name) (.atom "list") ≠ .eq := by
      intro c; exact h (by simpa using (compareExact_eq_atom _ _).mp c)
    simp [this, h]

theorem tailTerm_top {name : String} (m : name ∈ names) (nl : name ≠ "list") :
    ∃ t, mapLookup tailTerm (.atom name) = some t ∧ TopAt name t := by
  rcases names_mem m with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.integer 255, by simp [mapLookup, List.find?, tailTerm, equalExact_eq_decide], by simp [TopAt]⟩
  · exact ⟨.tuple #[.atom "negation", .map []], by simp [mapLookup, List.find?, tailTerm, equalExact_eq_decide],
      by simp [TopAt]⟩
  · exact ⟨.tuple #[.atom "negation", .map []], by simp [mapLookup, List.find?, tailTerm, equalExact_eq_decide],
      by simp [TopAt]⟩
  · exact absurd rfl nl
  · exact ⟨.tuple #[.integer 61102469, .atom "open", .nil],
      by simp [mapLookup, List.find?, tailTerm, equalExact_eq_decide], by simp [TopAt]⟩
  · exact ⟨.tuple #[.integer 61102469, .atom "open", .nil],
      by simp [mapLookup, List.find?, tailTerm, equalExact_eq_decide], by simp [TopAt]⟩

theorem tailTerm_list : mapLookup tailTerm (.atom "list") = Option.none := by
  simp [mapLookup, List.find?, tailTerm, equalExact_eq_decide]

theorem tailTerm_keys {q : Term} (h : (mapLookup tailTerm q).isSome) : ∃ name ∈ names, q = .atom name := by
  have k : ∀ s, s ∈ names → Term.equalExact (Term.fuel q (.atom s)) q (.atom s) = Bool.true →
      ∃ name ∈ names, q = .atom name := fun s ms e =>
    ⟨s, ms, (compareExact_eq_atom _ _).mp (by simpa [equalExact_eq_decide] using e)⟩
  simp only [mapLookup, List.find?, tailTerm] at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (rename_i e; exact k "bitmap" (by simp [names]) e)
    | (rename_i e; exact k "tuple" (by simp [names]) e)
    | (rename_i e; exact k "fun" (by simp [names]) e)
    | (rename_i e; exact k "map" (by simp [names]) e)
    | (rename_i e; exact k "atom" (by simp [names]) e)


theorem unf_det {d : Dispatcher} {a : Term} {A B : List (Term × Term)} (hA : Unf d a A) (hB : Unf d a B) : A = B := by
  rcases hA with ⟨rfl, tA⟩ | rfl | ⟨⟨x, y, z, rfl⟩, r, ra, rr⟩
  · rcases hB with ⟨-, tB⟩ | h | ⟨⟨x, y, z, h⟩, -⟩
    · rw [tA] at tB; cases tB; rfl
    · cases h
    · cases h
  · rcases hB with ⟨h, -⟩ | h | ⟨⟨x, y, z, h⟩, -⟩
    · cases h
    · cases h; rfl
    · cases h
  · rcases hB with ⟨h, -⟩ | h | ⟨-, r', rb, rr'⟩
    · cases h
    · cases h
    · rw [ra] at rb; cases rb
      rcases rr with ⟨rfl, tA⟩ | rfl <;> rcases rr' with ⟨h, tB⟩ | h
      · rw [tA] at tB; cases tB; rfl
      · cases h
      · cases h
      · cases h; rfl

theorem tlw_iff {E : Term → Prop} {Nd : List Term} {exp : Term → Term} (w : GW) :
    tlw w ↔ (gptW E Nd exp w).1.1 = "list" := by
  obtain ⟨v, hv⟩ := w
  cases v <;> simp [tlw, GVal.IsList, gptW, gpoint]

section
variable {Fn : Term → Prop} {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K) (no : NodesOk Fn Nd L N exp)
include g no

/-- The tails of the semantic types of a group: the semantic types holding their values that are not lists. -/
theorem eld_tail {e : Term} (he : ELd Fn Nd L N e) :
    ∃ e', (∀ m, 3 ≤ m → Elixir.Module.Types.Descr.«list_tail_unfold/1» (D m) e = .ok e') ∧ ELd Fn Nd L N e' ∧
      ∀ w, gdw (E0 Nd L N) Nd exp e' w ↔ gdw (E0 Nd L N) Nd exp e w ∧ ¬tlw w := by
  by_cases te : e = .atom "term"
  · subst te
    obtain ⟨T, run, look⟩ := tail_term_lookup
    have tops : ∀ name x, mapLookup T (.atom name) = some x → name ∈ names ∧ name ≠ "list" ∧ TopAt name x := by
      intro name x h
      rw [look] at h
      obtain ⟨name', m', e'⟩ := tailTerm_keys (by rw [h]; rfl)
      have en : name = name' := by simpa using e'
      subst en
      have nl : name ≠ "list" := fun e => by subst e; rw [tailTerm_list] at h; cases h
      obtain ⟨t, ht, top⟩ := tailTerm_top m' nl
      rw [ht] at h; cases h
      exact ⟨m', nl, top⟩
    refine ⟨.map T, fun m _ => run _, ⟨g.tail T run, Or.inr (Or.inr ⟨T, rfl, ⟨fun q h => ?_, fun name x h => ?_⟩⟩)⟩,
      fun w => ?_⟩
    · rw [look] at h; exact tailTerm_keys h
    · exact (topAt_fieldC (FV := FVal (E0 Nd L N) (gdw (E0 Nd L N) Nd exp)) (Fn := Fn) (groupOps no 0) no.fn.top
        (tops name x h).2.2).1
    · rw [gdw_map_iff g no, tlw_iff (E := E0 Nd L N) (Nd := Nd) (exp := exp)]
      have tt := gden_term (E := E0 Nd L N) (exp := exp) (term_notin no) w.1
      have pt := (gptW (E0 Nd L N) Nd exp w).2
      by_cases nl : (gptW (E0 Nd L N) Nd exp w).1.1 = "list"
      · rw [nl, look, tailTerm_list, dn_none]
        simp
      · obtain ⟨t, ht, top⟩ := tailTerm_top pt.1 nl
        rw [look, ht, (topAt_fieldC (FV := FVal (E0 Nd L N) (gdw (E0 Nd L N) Nd exp)) (Fn := Fn) (groupOps no 0) no.fn.top
          top).2.2 _ pt.2]
        exact ⟨fun _ => ⟨tt, nl⟩, fun _ => rfl⟩
  obtain ⟨A, uA, sA, eA⟩ := eld_unf no he te
  obtain ⟨A', uA', -, hA⟩ := unfEL g (eld_el no.fn.funA he) te
  obtain rfl := unf_det (uA 3 (Nat.le_refl _)) (uA' 3 (Nat.le_refl _))
  refine ⟨.map (noList A), fun m hm => ?_, ⟨hashD_map.mpr ((hashD_map.mp hA).sub fun _ me => (List.mem_filter.mp me).1),
    Or.inr (Or.inr ⟨_, rfl, DescrC.congr (Y := noList A) ⟨fun q h => sA.keys q (by rw [noList_lookup _ _ h] at h; exact h),
      fun name x h => sA.fields name x (by rw [noList_lookup _ _ (by rw [h]; rfl)] at h; exact h)⟩ fun _ => rfl⟩)⟩,
    fun w => ?_⟩
  · rcases uA m hm with ⟨rfl, -⟩ | rfl | ⟨⟨x, y, z, rfl⟩, r, ra, rr⟩
    · exact absurd rfl te
    · exact tail_map _ _
    · rw [Elixir.Module.Types.Descr.«list_tail_unfold/1».eq_def]
      rcases rr with ⟨rfl, ta⟩ | rfl <;>
        simp [*, unfold_map, unfold_term, Erlang.maps.«remove/2», noList]
  · rw [eA, gdw_map_iff g no, gdw_map_iff g no, tlw_iff (E := E0 Nd L N) (Nd := Nd) (exp := exp), lookup_noList]
    by_cases nl : (gptW (E0 Nd L N) Nd exp w).1.1 = "list"
    · rw [if_pos nl, dn_none]; simp [nl]
    · rw [if_neg nl]; simp [nl]

end


theorem point_list {Nd L : List Term} {N : Nat} {exp : Term → Term} {w : GW}
    (h : (gptW (E0 Nd L N) Nd exp w).1.1 = "list") :
    ∃ xs last, w.1 = .lst xs last ∧
      (gptW (E0 Nd L N) Nd exp w).1.2.2.2 = valL (E0 Nd L N) (fun a y => gden (E0 Nd L N) Nd exp y a) ⟨xs, last⟩ := by
  obtain ⟨v, hv⟩ := w
  cases v <;> simp [gptW, gpoint] at h ⊢
  exact ⟨_, _, ⟨rfl, rfl⟩, rfl⟩

section
variable {Fn : Term → Prop} {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K) (no : NodesOk Fn Nd L N exp)
include g no

/-- The tails of the semantic types of a group over the values below a size. -/
theorem tailB (s : Nat) :
    TailSem (ELd Fn Nd L N) (fun a (w : GWB s) => gdw (E0 Nd L N) Nd exp a w.1) (fun w => tlw w.1) :=
  ⟨fun he => let ⟨e', run, he', sem⟩ := eld_tail g no he; ⟨e', run, he', fun w => sem w.1⟩⟩

omit g in
/-- The components of a list value, below its size, evaluate the literals of the group as the list does. -/
theorem list_lift {w : GW} {xs : List GVal} {last : GVal} (hv : w.1 = .lst xs last) :
    ∃ v' : LV (GWB (sz w)), v'.xs ≠ [] ∧ ¬tlw v'.last.1 ∧
      valL (E0 Nd L N) (fun a y => gden (E0 Nd L N) Nd exp y a) ⟨xs, last⟩ =
        valL (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) ⟨xs.map toW, toW last⟩ ∧ ∀ t, LLit (E0 Nd L N) t →
      valL (ELd Fn Nd L N) (fun a y => gdw (E0 Nd L N) Nd exp a y.1) v' t =
        valL (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) ⟨xs.map toW, toW last⟩ t := by
  have lv := w.2.local
  rw [hv] at lv
  have comp : ∀ y, (y ∈ xs ∨ y = last) → GVal.Comp y (.lst xs last) := fun y h => h
  have wf : ∀ y, (y ∈ xs ∨ y = last) → GVal.WF y := fun y h => w.2.comp (by rw [hv]; exact comp y h)
  have small : ∀ y, (y ∈ xs ∨ y = last) → sz (toW y) < sz w := fun y h => by
    simp only [sz, toW_val (wf y h), hv]
    exact GVal.sizeOf_comp (comp y h)
  let v' : LV (GWB (sz w)) := ⟨xs.attach.map fun y => ⟨toW y.1, small y.1 (Or.inl y.2)⟩,
    ⟨toW last, small last (Or.inr rfl)⟩⟩
  have e₂ : valL (E0 Nd L N) (fun a y => gden (E0 Nd L N) Nd exp y a) ⟨xs, last⟩ =
      valL (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) ⟨xs.map toW, toW last⟩ := by
    rw [valL_map]
    exact valL_congr fun y my a => by rw [gdw, toW_val (wf y my)]
  refine ⟨v', by simpa [v'] using lv.1, by simpa [v', tlw, toW_val (wf last (Or.inr rfl))] using lv.2, e₂,
    fun t ht => ?_⟩
  have e₁ : valL (ELd Fn Nd L N) (fun a y => gdw (E0 Nd L N) Nd exp a y.1) v' =
      valL (ELd Fn Nd L N) (gdw (E0 Nd L N) Nd exp) ⟨xs.map toW, toW last⟩ := by
    have h := valL_map (E := ELd Fn Nd L N) (gdw (E0 Nd L N) Nd exp) Subtype.val v'.xs v'.last
    have ex : v'.xs.map Subtype.val = xs.map toW := by
      simp [v', List.map_map]
    rw [ex] at h
    exact h.symm
  rw [e₁]
  have resp : ∀ (e e' : Term) (y : GW), ELd Fn Nd L N e → ELd Fn Nd L N e' → Term.compare (Term.fuel e e') e e' = .eq →
      gdw (E0 Nd L N) Nd exp e' y → gdw (E0 Nd L N) Nd exp e y := fun e e' y he he' c d => gdw_resp no he he' c y d
  have ht' : LLit (ELd Fn Nd L N) t := by
    obtain ⟨k, a, b, rfl, ha, hb⟩ := ht
    exact ⟨k, a, b, rfl, e0_eld ha, e0_eld hb⟩
  have i₁ := valL_iffR resp ht' (v := ⟨xs.map toW, toW last⟩)
  have i₂ := valL_iffR (E := E0 Nd L N) (fun e e' y he he' c d => resp e e' y (e0_eld he) (e0_eld he') c d) ht
    (v := ⟨xs.map toW, toW last⟩)
  cases h₁ : valL (ELd Fn Nd L N) (gdw (E0 Nd L N) Nd exp) ⟨xs.map toW, toW last⟩ t <;>
    cases h₂ : valL (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) ⟨xs.map toW, toW last⟩ t <;> simp_all

end


section
variable {Fn : Term → Prop} {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K) (no : NodesOk Fn Nd L N exp)
include g no

/-- A list walk under a seen set without the key of its field, whose keys hold no values smaller than a list of the
field below the sizes the checks are sound for, answers false. -/
theorem list_step {K' n : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd Fn Nd L N) K') (dops : ElemDiff (ELd Fn Nd L N) K')
    (IH : ∀ s < n, SoundAt Fn Nd L N exp K' s) {x : Term} (fx : LF (E0 Nd L N) x) {S : List (Term × Term)}
    (fresh : S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom "list") x) e.1)
      (.cons (.atom "list") x) e.1 = .eq)) = Bool.false)
    {t : Nat} (gS : GoodB Fn Nd L N exp S t) {w : GW} (hw : keyDen Nd L N exp (.cons (.atom "list") x) w)
    (le : sz w ≤ t) (lt : sz w < n) {m : Nat} (hm : K' + 2 ≤ m) :
    Elixir.Module.Types.Descr.«list_empty?/2» (D m) x (.map S) = .ok (.atom "false") := by
  obtain ⟨w₁, h₁, le₁, min₁⟩ := exists_min hw
  have gk : GrpKey Fn Nd L N (.cons (.atom "list") x) := Or.inr (Or.inl ⟨"list", x, rfl, Or.inr (Or.inr (Or.inr (Or.inl
    ⟨rfl, fx⟩)))⟩)
  have gS₂ := goodB_put no gS (Nat.le_trans le₁ le) gk fun w' h' => min₁ w' h'
  obtain ⟨hn, hd⟩ := keyDen_kind no h₁
  obtain ⟨xs, last, hv, hρ⟩ := point_list hn
  obtain ⟨v', ne, ntl, e₂, agree⟩ := list_lift no hv
  have wx : Bdd (LLit (ELd Fn Nd L N)) x := fx.mono fun t ht => by
    obtain ⟨k, a, b, rfl, ha, hb⟩ := ht
    exact ⟨k, a, b, rfl, e0_eld ha, e0_eld hb⟩
  have sem := soundB g no hK (IH (sz w₁) (by omega))
  have tail := tailB g no (sz w₁)
  obtain ⟨b, run⟩ := list_total ops dops tail.ok S wx
  cases b
  · exact run m hm
  · exfalso
    have f := nl_list_sound ops dops sem tail (m := m) hm wx S fresh gS₂ (run m hm) v' ne ntl
    rw [dn_listL (e0Base no) fx (hρ.trans e₂), dL, eval_ext fx (ρ := valL (ELd Fn Nd L N)
      (fun a y => gdw (E0 Nd L N) Nd exp a y.1) v') fun t ht => (agree t ht).symm, f] at hd
    cases hd

end


theorem mapLitV_mono {E E' : Term → Prop} (h : ∀ e, E e → E' e) {t : Term} (ht : MapLitV E t) : MapLitV E' t := by
  obtain ⟨k, tag, l, rfl, g, sl⟩ := ht
  refine ⟨k, tag, l, rfl, ?_, fun e me => ⟨(sl.1 e me).1, ?_⟩, sl.2⟩
  · rcases g with rfl | rfl | ⟨dl, rfl, dv⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨dl, rfl, fun e me => ⟨(dv.1 e me).1, h _ (dv.1 e me).2⟩, dv.2⟩)
  · obtain ⟨u, o, he, hu⟩ := (sl.1 e me).2
    exact ⟨u, o, he, h _ hu⟩

theorem point_map {Nd L : List Term} {N : Nat} {exp : Term → Term} {w : GW}
    (h : (gptW (E0 Nd L N) Nd exp w).1.1 = "map") :
    ∃ fs, w.1 = .mp fs ∧
      (gptW (E0 Nd L N) Nd exp w).1.2.2.2 = valM (E0 Nd L N) (fun a y => gden (E0 Nd L N) Nd exp y a) (gmw fs) := by
  obtain ⟨v, hv⟩ := w
  cases v <;> simp [gptW, gpoint] at h ⊢

section
variable {Fn : Term → Prop} {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K) (no : NodesOk Fn Nd L N exp)
include g no

/-- The plain operations on well-formed values, with emptiness sound under no seen set. -/
theorem semGW {K' : Nat} (hK : K + 3 ≤ K') :
    ElemSound (ELd Fn Nd L N) K' GW (gdw (E0 Nd L N) Nd exp) (fun _ => False) where
  term := fun w => gden_term (term_notin no) w.1
  inter := fun {a b c m} ha hb hm run w => by
    obtain ⟨c', -, run', sem⟩ := eld_inter g no ha hb
    rw [run' m (by omega)] at run; cases run
    exact sem w
  diff := fun {a b c m} ha hb hm run w => by
    obtain ⟨c', -, run', sem⟩ := eld_diff g no ha hb
    rw [run' m (by omega)] at run; cases run
    exact sem w
  resp := fun he he' c d => gdw_resp no he he' c _ d
  sound := fun _ h => h.elim

/-- The components of a map value, below its size, evaluate the literals of the group as the map does. -/
theorem map_lift {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd Fn Nd L N) K') (dops : ElemDiff (ELd Fn Nd L N) K')
    {w : GW} {fs : List (MKey × GVal)} (hv : w.1 = .mp fs) :
    ∃ v' : MW (GWB (sz w)),
      valM (E0 Nd L N) (fun a y => gden (E0 Nd L N) Nd exp y a) (gmw fs) =
        valM (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) (fun k => (gmw fs k).map toW) ∧ ∀ t, MapLitV (E0 Nd L N) t →
      valM (ELd Fn Nd L N) (fun a y => gdw (E0 Nd L N) Nd exp a y.1) v' t =
        valM (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) (fun k => (gmw fs k).map toW) t := by
  have comp : ∀ k y, y ∈ gmw fs k → GVal.Comp y (.mp fs) := fun k y h => gmw_comp h
  have wf : ∀ k y, y ∈ gmw fs k → GVal.WF y := fun k y h => w.2.comp (by rw [hv]; exact comp k y h)
  have small : ∀ k y, y ∈ gmw fs k → sz (toW y) < sz w := fun k y h => by
    simp only [sz, toW_val (wf k y h), hv]
    exact GVal.sizeOf_comp (comp k y h)
  let v' : MW (GWB (sz w)) := fun k => (gmw fs k).attach.map fun y => ⟨toW y.1, small k y.1 y.2⟩
  have e₂ : valM (E0 Nd L N) (fun a y => gden (E0 Nd L N) Nd exp y a) (gmw fs) =
      valM (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) (fun k => (gmw fs k).map toW) := by
    rw [valM_map]
    exact valM_congr fun k y e a => by rw [gdw, toW_val (wf k y e)]
  refine ⟨v', e₂, fun t ht => ?_⟩
  have e₁ : valM (ELd Fn Nd L N) (fun a y => gdw (E0 Nd L N) Nd exp a y.1) v' =
      valM (ELd Fn Nd L N) (gdw (E0 Nd L N) Nd exp) (fun k => (gmw fs k).map toW) := by
    have h := valM_map (E := ELd Fn Nd L N) (gdw (E0 Nd L N) Nd exp) Subtype.val v'
    have ex : (fun k => (v' k).map Subtype.val) = fun k => (gmw fs k).map toW := by
      funext k
      simp only [v', Option.map_map]
      have : ∀ (o : Option GVal) (f : {y // y ∈ o} → GWB (sz w)), (∀ y, (f y).1 = toW y.1) →
          Option.map (Subtype.val ∘ f) o.attach = Option.map toW o := by
        intro o f hf
        cases o <;> simp [hf]
      exact this (gmw fs k) _ fun y => rfl
    rw [ex] at h
    exact h.symm
  rw [e₁]
  have sGW := semGW g no hK
  cases h₁ : valM (ELd Fn Nd L N) (gdw (E0 Nd L N) Nd exp) (fun k => (gmw fs k).map toW) t <;>
    cases h₂ : valM (E0 Nd L N) (gdw (E0 Nd L N) Nd exp) (fun k => (gmw fs k).map toW) t <;> try rfl
  · exfalso
    simp only [valM, decide_eq_true_eq] at h₂
    obtain ⟨t', c, lt', hn⟩ := h₂
    have : valM (ELd Fn Nd L N) (gdw (E0 Nd L N) Nd exp) (fun k => (gmw fs k).map toW) t = Bool.true := by
      simp only [valM, decide_eq_true_eq]
      exact ⟨t', c, mapLitV_mono (fun e he => e0_eld he) lt', hn⟩
    rw [h₁] at this; cases this
  · exfalso
    have hn := valM_lit ops dops sGW (mapLitV_mono (fun e he => e0_eld he) ht) h₁
    rw [valM_true ht hn] at h₂; cases h₂

end


theorem map_walk_top_leaf (m : Nat) (k : Int) (S : Term) :
    Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D (m + 1)) (.atom "map") (.tuple #[.atom "open", .nil]) .nil
      (.tuple #[.integer k, .atom "open", .nil]) (.atom "bdd_top") S = .ok (.atom "false") := by
  have merge : ∀ (mod name : String) (caps : Array Term),
      Erlang.orddict.«merge/3» (D (m + 1)) (.function false mod name 3 caps) .nil .nil = .ok .nil := by
    intro mod name caps; rw [Erlang.orddict.«merge/3».eq_def]; simp [Erlang.erlang.«is_function/2»]
  simp [Elixir.Module.Types.Descr.«bdd_lines_empty?/6», Elixir.Module.Types.Descr.«bdd_line_empty?/4»,
    Elixir.Module.Types.Descr.«bdd_line_intersection/4», Elixir.Module.Types.Descr.«map_line_intersection/3»,
    Elixir.Module.Types.Descr.«map_literal_intersection/6», boolAtom, merge, init_open_nil]

section
variable {Fn : Term → Prop} {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K) (no : NodesOk Fn Nd L N exp)
include g no

/-- A map walk under a seen set without the key of its field, whose keys hold no values smaller than a map of the
field below the sizes the checks are sound for, answers false. -/
theorem map_step {K' n : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd Fn Nd L N) K') (dops : ElemDiff (ELd Fn Nd L N) K')
    (jops : ElemDisj (ELd Fn Nd L N) K')
    (IH : ∀ s < n, SoundAt Fn Nd L N exp K' s) {x : Term} (fx : MField (E0 Nd L N) x) {S : List (Term × Term)}
    (fresh : S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom "map") x) e.1)
      (.cons (.atom "map") x) e.1 = .eq)) = Bool.false)
    {t : Nat} (gS : GoodB Fn Nd L N exp S t) {w : GW} (hw : keyDen Nd L N exp (.cons (.atom "map") x) w)
    (le : sz w ≤ t) (lt : sz w < n) {m : Nat} (hm : K' + 4 ≤ m) :
    Elixir.Module.Types.Descr.«map_empty?/2» (D m) x (.map S) = .ok (.atom "false") := by
  obtain ⟨w₁, h₁, le₁, min₁⟩ := exists_min hw
  have gk : GrpKey Fn Nd L N (.cons (.atom "map") x) := Or.inr (Or.inl ⟨"map", x, rfl, Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr ⟨rfl, fx⟩))))⟩)
  have gS₂ := goodB_put no gS (Nat.le_trans le₁ le) gk fun w' h' => min₁ w' h'
  have lift : ∀ t, MLit (E0 Nd L N) t → MapLitV (ELd Fn Nd L N) t := fun t ht =>
    mapLitV_mono (fun e he => e0_eld he) ht.1
  have field : MapField (ELd Fn Nd L N) x := fx.imp id fun wx => wx.mono fun t ht => mlit_ok ⟨lift t ht, ht.2⟩
  obtain ⟨b, run⟩ := map_total ops dops jops S field
  cases b
  · exact run m (by omega)
  exfalso
  have r := run m (by omega)
  dsimp only at r
  rw [map_empty_step fresh] at r
  obtain ⟨hn, hd⟩ := keyDen_kind no h₁
  obtain ⟨fs, hv, hρ⟩ := point_map hn
  rcases fx with ⟨k, rfl⟩ | wx
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [map_walk_top_leaf] at r; simp [boolAtom] at r
  obtain ⟨v', e₂, agree⟩ := map_lift g no hK ops dops hv
  have sem := soundB g no hK (IH (sz w₁) (by omega))
  have unsat := map_bdd_sound ops dops sem jops (m := m) hm _ gS₂ wx lift _ []
    ⟨.atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩ (by simp) (by simpa [boolAtom, Term.list, fieldsTerm] using r) v'
    (inPosM_iff.mpr ⟨fun s => fsem_nil.mpr (Or.inl rfl), fun k i => Or.inl rfl⟩) (by simp)
  rw [dn_map, hρ, e₂, denO_bdd mlit_not wx, eval_ext wx (ρ := valM (ELd Fn Nd L N)
    (fun a y => gdw (E0 Nd L N) Nd exp a y.1) v') fun t ht => (agree t ht.1).symm, unsat] at hd
  cases hd

end


section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- Kind keys of a seen set hold only values larger than a size. -/
def KindsAbove (Nd L : List Term) (N : Nat) (exp : Term → Term) (S : List (Term × Term)) (s : Nat) : Prop :=
  ∀ e ∈ S, ∀ (K₀ : String) (x : Term), GrpKey FunTop Nd L N (.cons (.atom K₀) x) →
    Term.compareExact (Term.fuel (.cons (.atom K₀) x) e.1) (.cons (.atom K₀) x) e.1 = .eq →
    ∀ w, keyDen Nd L N exp (.cons (.atom K₀) x) w → s < sz w

omit g no in
theorem fresh_of_above {S : List (Term × Term)} {w : GW} (hS : KindsAbove Nd L N exp S (sz w)) {K₀ : String}
    {x : Term} (gk : GrpKey FunTop Nd L N (.cons (.atom K₀) x)) (hw : keyDen Nd L N exp (.cons (.atom K₀) x) w) :
    S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom K₀) x) e.1) (.cons (.atom K₀) x) e.1 = .eq)) =
      Bool.false := by
  cases h : S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom K₀) x) e.1)
    (.cons (.atom K₀) x) e.1 = .eq))
  · rfl
  · obtain ⟨e, me, c⟩ := List.any_eq_true.mp h
    have := hS e me K₀ x gk (of_decide_eq_true c) w hw
    omega

/-- The emptiness check of a map type of the group, under a seen set whose keys hold no values smaller than one of its
values, and whose kind keys hold only larger ones, answers false. -/
theorem descr_step {K' n : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd FunTop Nd L N) K')
    (dops : ElemDiff (ELd FunTop Nd L N) K') (jops : ElemDisj (ELd FunTop Nd L N) K')
    (IH : ∀ s < n, SoundAt FunTop Nd L N exp K' s) {M : List (Term × Term)}
    (sM : DescrC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) M) {S : List (Term × Term)}
    {t : Nat} (gS : GoodB FunTop Nd L N exp S t) {w : GW} (above : KindsAbove Nd L N exp S (sz w))
    (hw : gdw (E0 Nd L N) Nd exp (.map M) w) (le : sz w ≤ t) (lt : sz w < n) {m : Nat} (hm : K' + 4 ≤ m) :
    Elixir.Module.Types.Descr.«empty_seen?/2» (D m) (.map M) (.map S) = .ok (.atom "false") := by
  rw [gdw_map_iff g no] at hw
  have pt := (gptW (E0 Nd L N) Nd exp w).2
  generalize hq : (gptW (E0 Nd L N) Nd exp w).1 = q at hw pt
  obtain ⟨name, p⟩ := q
  simp only at hw pt
  have hq₁ : (gptW (E0 Nd L N) Nd exp w).1.1 = name := by rw [hq]
  have hq₂ : (gptW (E0 Nd L N) Nd exp w).1.2 = p := by rw [hq]
  have kd : ∀ x, mapLookup M (.atom name) = some x → keyDen Nd L N exp (.cons (.atom name) x) w := fun x h =>
    Or.inr (Or.inl ⟨name, x, rfl, hq₁, by rw [hq₂, ← h]; exact hw⟩)
  have gk : ∀ x, mapLookup M (.atom name) = some x → GrpKey FunTop Nd L N (.cons (.atom name) x) := fun x h =>
    Or.inr (Or.inl ⟨name, x, rfl, sM.fields name x h⟩)
  have ne : M ≠ [] := by rintro rfl; simp [mapLookup, dn_none] at hw
  have lit : ∀ t, TLit (E0 Nd L N) t → TupleOk (ELd FunTop Nd L N) t := fun t ht => by
    obtain ⟨⟨⟨k, tag, l, rfl, gt, el⟩, nt⟩, -⟩ := ht
    exact ⟨⟨k, tag, l, rfl, gt, fun e me => e0_eld (el e me)⟩, nt⟩
  -- the kinds other than the value's run to booleans, the value's to false
  have tup : ∃ b, (∀ x, mapLookup M (.atom "tuple") = some x →
      Elixir.Module.Types.Descr.«tuple_empty?/2» (D m) x (.map S) = .ok (boolAtom b)) ∧
      (name = "tuple" → b = Bool.false) := by
    cases hx : mapLookup M (.atom "tuple") with
    | none =>
      refine ⟨Bool.true, fun _ h => by simp at h, fun e => ?_⟩
      subst e; rw [hx, dn_none] at hw; cases hw
    | some x =>
      have fx : TField (E0 Nd L N) x := fieldC_tuple (sM.fields _ x hx)
      obtain ⟨b, run⟩ := tuple_total ops dops S (w := x) (fx.imp id fun wx => wx.mono fun t ht => lit t ht)
      refine ⟨b, fun x' h => by cases h; exact run m (by omega), fun e => ?_⟩
      have r := run m (by omega)
      dsimp only at r
      subst e
      have := tuple_step g no hK ops dops IH fx (fresh_of_above above (gk x hx) (kd x hx)) gS (kd x hx) le lt
        (m := m) (by omega)
      rw [r] at this
      cases b <;> simp_all [boolAtom]
  have lst : ∃ b, (∀ x, mapLookup M (.atom "list") = some x →
      Elixir.Module.Types.Descr.«list_empty?/2» (D m) x (.map S) = .ok (boolAtom b)) ∧
      (name = "list" → b = Bool.false) := by
    cases hx : mapLookup M (.atom "list") with
    | none =>
      refine ⟨Bool.true, fun _ h => by simp at h, fun e => ?_⟩
      subst e; rw [hx, dn_none] at hw; cases hw
    | some x =>
      have fx : LF (E0 Nd L N) x := fieldC_list (sM.fields _ x hx)
      have wx : Bdd (LLit (ELd FunTop Nd L N)) x := fx.mono fun t ht => by
        obtain ⟨k, a, b, rfl, ha, hb⟩ := ht
        exact ⟨k, a, b, rfl, e0_eld ha, e0_eld hb⟩
      obtain ⟨b, run⟩ := list_total ops dops (tailB g no 0).ok S wx
      refine ⟨b, fun x' h => by cases h; exact run m (by omega), fun e => ?_⟩
      have r := run m (by omega)
      dsimp only at r
      subst e
      have := list_step g no hK ops dops IH fx (fresh_of_above above (gk x hx) (kd x hx)) gS (kd x hx) le lt
        (m := m) (by omega)
      rw [r] at this
      cases b <;> simp_all [boolAtom]
  have mp : ∃ b, (∀ x, mapLookup M (.atom "map") = some x →
      Elixir.Module.Types.Descr.«map_empty?/2» (D m) x (.map S) = .ok (boolAtom b)) ∧
      (name = "map" → b = Bool.false) := by
    cases hx : mapLookup M (.atom "map") with
    | none =>
      refine ⟨Bool.true, fun _ h => by simp at h, fun e => ?_⟩
      subst e; rw [hx, dn_none] at hw; cases hw
    | some x =>
      have fx : MField (E0 Nd L N) x := fieldC_map (sM.fields _ x hx)
      have field : MapField (ELd FunTop Nd L N) x := fx.imp id fun wx => wx.mono fun t ht =>
        mlit_ok ⟨mapLitV_mono (fun e he => e0_eld he) ht.1, ht.2⟩
      obtain ⟨b, run⟩ := map_total ops dops jops S field
      refine ⟨b, fun x' h => by cases h; exact run m (by omega), fun e => ?_⟩
      have r := run m (by omega)
      dsimp only at r
      subst e
      have := map_step g no hK ops dops jops IH fx (fresh_of_above above (gk x hx) (kd x hx)) gS (kd x hx) le
        lt (m := m) hm
      rw [r] at this
      cases b <;> simp_all [boolAtom]
  have fn : ∃ b, (∀ x, mapLookup M (.atom "fun") = some x →
      Elixir.Module.Types.Descr.«fun_empty?/2» (D m) x (.map S) = .ok (boolAtom b)) ∧
      (name = "fun" → b = Bool.false) := by
    cases hx : mapLookup M (.atom "fun") with
    | none =>
      refine ⟨Bool.true, fun _ h => by simp at h, fun e => ?_⟩
      subst e; rw [hx, dn_none] at hw; cases hw
    | some x =>
      have fx : FunTop x := fieldC_fun (sM.fields _ x hx)
      subst fx
      refine ⟨Bool.false, fun x' h => ?_, fun _ => rfl⟩
      simp only [Option.some.injEq] at h
      subst h
      simp [funTopT, Elixir.Module.Types.Descr.«fun_empty?/2», boolAtom]
  obtain ⟨bt, rt, nt⟩ := tup
  obtain ⟨bl, rl, nl⟩ := lst
  obtain ⟨bm, rm, nm⟩ := mp
  obtain ⟨bf, rf, nf⟩ := fn
  rw [descr_empty_run (D m) sM.static ne rt rm rl rf]
  obtain ⟨x, hx⟩ : ∃ x, mapLookup M (.atom name) = some x := by
    cases h : mapLookup M (.atom name)
    · rw [h, dn_none] at hw; cases hw
    · exact ⟨_, rfl⟩
  rcases names_mem pt.1 with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [hx, boolAtom]
  · simp [hx, boolAtom]
  · simp [hx, nf rfl, boolAtom]
  · simp [hx, nl rfl, boolAtom]
  · simp [hx, nt rfl, boolAtom]
  · simp [hx, nm rfl, boolAtom]

end


section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- A kind check of a field holding a value, under a seen set without its key whose keys hold no values smaller than
the value, answers false. -/
theorem kind_step {K' n : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd FunTop Nd L N) K')
    (dops : ElemDiff (ELd FunTop Nd L N) K') (jops : ElemDisj (ELd FunTop Nd L N) K')
    (IH : ∀ s < n, SoundAt FunTop Nd L N exp K' s) {name : String} {x : Term}
    (fx : FieldC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) name x) {S : List (Term × Term)}
    (fresh : S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom name) x) e.1)
      (.cons (.atom name) x) e.1 = .eq)) = Bool.false)
    {t : Nat} (gS : GoodB FunTop Nd L N exp S t) {w : GW} (hw : keyDen Nd L N exp (.cons (.atom name) x) w)
    (le : sz w ≤ t) (lt : sz w < n) {m : Nat} (hm : K' + 4 ≤ m) :
    Elixir.Module.Types.Descr.«empty_key?/3» (D m) (.atom name) x (.map S) = .ok (.atom "false") := by
  rcases fieldC_cases fx with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [Elixir.Module.Types.Descr.«empty_key?/3»]
  · simp [Elixir.Module.Types.Descr.«empty_key?/3»]
  · have := fieldC_fun fx
    subst this
    exact fun_top_ne _ _
  · simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using
      list_step g no hK ops dops IH (fieldC_list fx) fresh gS hw le lt (m := m) (by omega)
  · simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using
      tuple_step g no hK ops dops IH (fieldC_tuple fx) fresh gS hw le lt (m := m) (by omega)
  · simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using
      map_step g no hK ops dops jops IH (fieldC_map fx) fresh gS hw le lt (m := m) hm

omit g in
/-- Semantic types unfold, the top type included, to map types holding the same values. -/
theorem eld_unfT {a : Term} (ha : ELd FunTop Nd L N a) :
    ∃ A, (∀ m, 3 ≤ m → Unf (D m) a A) ∧
      DescrC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) A ∧
      (∀ w, gdw (E0 Nd L N) Nd exp a w ↔ gdw (E0 Nd L N) Nd exp (.map A) w) := by
  by_cases ta : a = .atom "term"
  · subst ta
    obtain ⟨T, term, -⟩ := unfolded_term_fields
    obtain ⟨-, sT⟩ := gdw_unfolded_term no term ⟨GVal.atm .nil, wf_atm _⟩
    exact ⟨T, fun m _ => Or.inl ⟨rfl, term⟩, sT, fun w =>
      ⟨fun _ => (gdw_unfolded_term no term w).1, fun _ => gden_term (term_notin no) w.1⟩⟩
  · exact eld_unf no ha ta

/-- The inclusion check of semantic types, under a seen set whose keys hold no values below a size, answers true only
when the values below the size of the first are in the second. -/
theorem edsub_step {K' n : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd FunTop Nd L N) K')
    (dops : ElemDiff (ELd FunTop Nd L N) K') (jops : ElemDisj (ELd FunTop Nd L N) K')
    (IH : ∀ s < n, SoundAt FunTop Nd L N exp K' s) {a b : Term} (ha : ELd FunTop Nd L N a)
    (hb : ELd FunTop Nd L N b) {S : List (Term × Term)} (gS : GoodB FunTop Nd L N exp S n) {m : Nat}
    (hm : K' + 4 ≤ m)
    (run : Elixir.Module.Types.Descr.«empty_difference_subtype?/3» (D m) a b (.map S) = .ok (.atom "true"))
    (w : GW) (lt : sz w < n) (hw : gdw (E0 Nd L N) Nd exp a w) : gdw (E0 Nd L N) Nd exp b w := by
  by_cases tb : b = .atom "term"
  · subst tb; exact gden_term (term_notin no) w.1
  obtain ⟨A, uA, sA, eA⟩ := eld_unfT no ha
  obtain ⟨B, uB, sB, eB⟩ := eld_unfT no hb
  rw [unf_edsub _ (uA m (by omega)) (uB m (by omega)) tb sA.static sB.static, edsub_walk _ A B _ sA.static] at run
  have walk := iterator_soundS (D m) B (.map S) (mapEntries A) run
  rw [eA, gdw_map_iff g no] at hw
  rw [eB, gdw_map_iff g no]
  have pt := (gptW (E0 Nd L N) Nd exp w).2
  generalize hq : (gptW (E0 Nd L N) Nd exp w).1 = q at hw pt ⊢
  obtain ⟨name, p⟩ := q
  simp only at hw pt ⊢
  have hq₁ : (gptW (E0 Nd L N) Nd exp w).1.1 = name := by rw [hq]
  have hq₂ : (gptW (E0 Nd L N) Nd exp w).1.2 = p := by rw [hq]
  cases hA : mapLookup A (.atom name) with
  | none => rw [hA, dn_none] at hw; cases hw
  | some x =>
  rw [hA] at hw
  refine Classical.byContradiction fun nb => ?_
  have nb' : dn name (mapLookup B (.atom name)) p = Bool.false := by simpa using nb
  obtain ⟨e, me, qe, ex'⟩ := lookup_entry hA
  have e1 : e.1 = .atom name := by simpa using Lynx.Term.compareExact_eq_symm qe
  have key := walk e me
  rw [e1, ex'] at key
  have fresh : ∀ y, FieldC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) name y →
      dn name (some y) p = Bool.true →
      S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom name) y) e.1)
        (.cons (.atom name) y) e.1 = .eq)) = Bool.false := fun y fy hy => by
    cases h : S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom name) y) e.1)
      (.cons (.atom name) y) e.1 = .eq))
    · rfl
    · obtain ⟨e, me, c⟩ := List.any_eq_true.mp h
      have := gS e me _ (Or.inr (Or.inl ⟨name, y, rfl, fy⟩)) (of_decide_eq_true c) w
        (Or.inr (Or.inl ⟨name, y, rfl, hq₁, by rw [hq₂]; exact hy⟩))
      omega
  have step := fun y fy hy => kind_step g no hK ops dops jops IH (name := name) (x := y) fy (fresh y fy hy) gS
    (w := w) (Or.inr (Or.inl ⟨name, y, rfl, hq₁, by rw [hq₂]; exact hy⟩)) (Nat.le_of_lt lt) lt (m := m) hm
  have fx := sA.fields name x hA
  rcases key with ⟨y, w', hy, rd, e⟩ | ⟨hy, e⟩
  · obtain ⟨w'', rd', k, sem⟩ := fieldC_diff (groupOps no 1) no.fn.ops (m := m) (by omega) fx (sB.fields name y hy)
    rw [rd] at rd'; cases rd'
    have hd := sem p pt.2
    rw [hy] at nb'
    rw [hw, nb'] at hd
    cases kw : kept (.atom name, w')
    · rw [keptO_false kw, dn_none] at hd; cases hd
    · rw [keptO_true kw] at hd
      rcases e with rfl | rfl | e
      · simp [kept] at kw
      · simp [kept] at kw
      · rw [step w' (k kw).1 (by simpa using hd)] at e; simp at e
  · rw [step x fx hw] at e; simp at e

end


theorem empty_term_seen (d : Dispatcher) (S : Term) :
    Elixir.Module.Types.Descr.«empty_seen?/2» d (.atom "term") S = .ok (.atom "false") := by
  unfold Elixir.Module.Types.Descr.«empty_seen?/2»; rfl

section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- The emptiness check of a semantic type, under a seen set whose keys hold no values below a size, answers true only
when the type holds no values below it. -/
theorem empty_step {K' n : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd FunTop Nd L N) K')
    (dops : ElemDiff (ELd FunTop Nd L N) K') (jops : ElemDisj (ELd FunTop Nd L N) K')
    (IH : ∀ s < n, SoundAt FunTop Nd L N exp K' s) {a : Term} (ha : ELd FunTop Nd L N a) {S : List (Term × Term)}
    (gS : GoodB FunTop Nd L N exp S n) {m : Nat} (hm : K' + 4 ≤ m)
    (run : Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map S) = .ok (.atom "true"))
    (w : GW) (lt : sz w < n) : ¬gdw (E0 Nd L N) Nd exp a w := by
  intro hw
  have aboveOf : ∀ {S : List (Term × Term)} {t : Nat}, GoodB FunTop Nd L N exp S t → ∀ s, s < t →
      KindsAbove Nd L N exp S s := fun gS' s st e me K₀ x gk c w' hk =>
    Nat.lt_of_lt_of_le st (gS' e me _ gk c w' hk)
  rcases ha.2 with rfl | mn | ⟨M, rfl, sM⟩
  · rw [empty_term_seen] at run; simp at run
  · obtain ⟨w₀, h₀, le₀, min₀⟩ := exists_min hw
    have tr : IsTriple a := let ⟨k, x, S, e⟩ := no.shape a mn; ⟨_, _, _, e⟩
    have fresh : seenK S a = Bool.false := by
      cases h : seenK S a
      · rfl
      · obtain ⟨e, me, c⟩ := List.any_eq_true.mp h
        have := gS e me a (Or.inl mn) (of_decide_eq_true c) w₀ (Or.inl ⟨mn, h₀⟩)
        omega
    have put : Erlang.maps.«put/3» a (.atom "true") (.map S) = .ok (.map (S ++ [(a, .atom "true")])) := by
      simp [Erlang.maps.«put/3», mapPut_fresh fresh]
    obtain ⟨he, ne⟩ := no.expd a mn
    rw [empty_node_fresh (D m) tr fresh put (no.run a mn m (by omega))] at run
    have h₀' : gdw (E0 Nd L N) Nd exp (exp a) w₀ := by
      have := h₀; rw [gdw, gden_node mn ne] at this; exact this
    have gS₁ : GoodB FunTop Nd L N exp (S ++ [(a, .atom "true")]) (sz w₀) :=
      goodB_put no gS (by omega) (Or.inl mn) fun w' h' => by
        rcases h' with ⟨-, h'⟩ | ⟨K₀, x, e, -⟩ | ⟨K₀, x, y, e, -⟩
        · exact min₀ w' h'
        · obtain ⟨k, y, S', e'⟩ := no.shape a mn; rw [e'] at e; cases e
        · obtain ⟨k, y', S', e'⟩ := no.shape a mn; rw [e'] at e; simp [disjKey] at e
    have above : KindsAbove Nd L N exp (S ++ [(a, .atom "true")]) (sz w₀) := by
      intro e me K₀ x gk c w' hk
      rcases mem_put_seen.mp me with rfl | me
      · have c' := Term.compare_eq_of_compareExact_eq _ _ c
        obtain ⟨k, y, S', e'⟩ := no.shape a mn
        rw [e', Term.compare_step] at c'; simp [Compare.compareStep] at c'
      · have := gS e me _ gk c w' hk; omega
    rcases he.2 with ht | mn' | ⟨M, hM, sM⟩
    · rw [ht, empty_term_seen] at run; simp at run
    · exact ne mn'
    · rw [hM] at run h₀'
      rw [descr_step g no hK ops dops jops IH sM gS₁ above h₀' (Nat.le_refl _) (by omega) (m := m) hm] at run
      simp at run
  · rw [descr_step g no hK ops dops jops IH sM gS (aboveOf gS _ lt) hw (Nat.le_of_lt lt) lt (m := m) hm] at run
    simp at run

/-- Emptiness and inclusion checks of the semantic types of a group are sound below every size. -/
theorem sound_all {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd FunTop Nd L N) K')
    (dops : ElemDiff (ELd FunTop Nd L N) K') (jops : ElemDisj (ELd FunTop Nd L N) K') (n : Nat) :
    SoundAt FunTop Nd L N exp K' n := by
  suffices h : ∀ n, ∀ s ≤ n, SoundAt FunTop Nd L N exp K' s from h n n (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro s hs S _
    exact ⟨fun _ _ _ _ _ w lt => absurd lt (by omega), fun _ _ _ _ _ _ _ w lt => absurd lt (by omega)⟩
  | succ n ih =>
    intro s hs
    by_cases le : s ≤ n
    · exact ih s le
    have IH : ∀ s' < s, SoundAt FunTop Nd L N exp K' s' := fun s' lt => ih s' (by omega)
    intro S gS
    refine ⟨fun a m ha hm run w lt => ?_, fun a b m ha hb hm run w lt hw => ?_⟩
    · obtain ⟨b, rb⟩ := ops.empty ha S
      have e := (rb m hm).symm.trans run
      have run' := rb (m + 4) (by omega)
      rw [show b = Bool.true by cases b <;> simp_all [boolAtom]] at run'
      exact empty_step g no hK ops dops jops IH ha gS (m := m + 4) (by omega) run' w lt
    · obtain ⟨c, rc⟩ := ops.sub ha hb S
      have e := (rc m hm).symm.trans run
      have run' := rc (m + 4) (by omega)
      rw [show c = Bool.true by cases c <;> simp_all [boolAtom]] at run'
      exact edsub_step g no hK ops dops jops IH ha hb gS (m := m + 4) (by omega) run' w lt hw

/-- Emptiness checks of the semantic types of a group answer true, with no seen set, only for empty types. -/
theorem group_sound {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd FunTop Nd L N) K')
    (dops : ElemDiff (ELd FunTop Nd L N) K') (jops : ElemDisj (ELd FunTop Nd L N) K') {a : Term}
    (ha : ELd FunTop Nd L N a) {m : Nat} (hm : K' ≤ m)
    (run : Elixir.Module.Types.Descr.«empty_seen?/2» (D m) a (.map []) = .ok (.atom "true")) (w : GW) :
    ¬gdw (E0 Nd L N) Nd exp a w :=
  (sound_all g no hK ops dops jops (sz w + 1) [] (fun e me => by simp at me)).1 a m ha hm run w (by omega)

end


section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- The disjointness check of the fields of a kind that share a value, under a seen set whose keys hold no values
below a larger size, answers false, given that walking both fields under the put disjointness key answers false when
the key's least value bounds the seen set. -/
theorem disj_frame {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd FunTop Nd L N) K')
    (dops : ElemDiff (ELd FunTop Nd L N) K') (jops : ElemDisj (ELd FunTop Nd L N) K') {kind : String}
    {x y top : Term} (fx : FieldC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) kind x)
    (fy : FieldC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) kind y)
    (htop : Elixir.Module.Types.Descr.«bdd_line_top/1» (.atom kind) = .ok top)
    (xb : x ≠ .atom "bdd_bot") (yb : y ≠ .atom "bdd_bot") {S : List (Term × Term)} {n : Nat}
    (gS : GoodB FunTop Nd L N exp S n) {w : GW} (hx : keyDen Nd L N exp (.cons (.atom kind) x) w)
    (hy : keyDen Nd L N exp (.cons (.atom kind) y) w) (lt : sz w < n) {m : Nat} (hm : K' + 4 ≤ m)
    (walk : ∀ w₁, keyDen Nd L N exp (disjKey kind x y) w₁ →
      GoodB FunTop Nd L N exp (S ++ [(disjKey kind x y, .atom "true")]) (sz w₁) →
      Elixir.Module.Types.Descr.«bdd_lines_empty?/6» (D m) (.atom kind) top .nil x y
        (.map (S ++ [(disjKey kind x y, .atom "true")])) = .ok (.atom "false")) :
    Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) (.atom kind) x y (.map S) = .ok (.atom "false") := by
  obtain ⟨hn, hdx⟩ := keyDen_kind no hx
  obtain ⟨-, hdy⟩ := keyDen_kind no hy
  have hxy : keyDen Nd L N exp (disjKey kind x y) w := Or.inr (Or.inr ⟨kind, x, y, rfl, hn, hdx, hdy⟩)
  have gk : GrpKey FunTop Nd L N (disjKey kind x y) := Or.inr (Or.inr ⟨kind, x, y, rfl, fx, fy⟩)
  by_cases same : Term.compareExact (Term.fuel y x) y x = .eq
  · rw [disjoint_same _ _ _ _ _ same xb yb]
    have fresh : S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom kind) x) e.1)
        (.cons (.atom kind) x) e.1 = .eq)) = Bool.false := by
      cases h : S.any (fun e => decide (Term.compareExact (Term.fuel (.cons (.atom kind) x) e.1)
        (.cons (.atom kind) x) e.1 = .eq))
      · rfl
      · obtain ⟨e, me, c⟩ := List.any_eq_true.mp h
        have := gS e me _ (Or.inr (Or.inl ⟨kind, x, rfl, fx⟩)) (of_decide_eq_true c) w hx
        omega
    exact kind_step g no hK ops dops jops (fun s _ => sound_all g no hK ops dops jops s) fx fresh gS hx
      (Nat.le_of_lt lt) lt hm
  have fresh : S.any (fun e => decide (Term.compareExact (Term.fuel (disjKey kind x y) e.1) (disjKey kind x y) e.1 =
      .eq)) = Bool.false := by
    cases h : S.any (fun e => decide (Term.compareExact (Term.fuel (disjKey kind x y) e.1) (disjKey kind x y) e.1 =
      .eq))
    · rfl
    · obtain ⟨e, me, c⟩ := List.any_eq_true.mp h
      have := gS e me _ gk (of_decide_eq_true c) w hxy
      omega
  rw [disj_step htop xb yb same fresh]
  obtain ⟨w₁, h₁, le₁, min₁⟩ := exists_min hxy
  exact walk w₁ h₁ (goodB_put no gS (by omega) gk fun w' h' => min₁ w' h')

end


section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

omit g in
/-- The components of a tuple value below its size evaluate tuple fields as the value's point does. -/
theorem tuple_eval_lift {w : GW} (hn : (gptW (E0 Nd L N) Nd exp w).1.1 = "tuple") :
    ∃ v' : List (GWB (sz w)), ∀ x, TField (E0 Nd L N) x →
      eval (valT (ELd FunTop Nd L N) (fun a y => gdw (E0 Nd L N) Nd exp a y.1) v') x =
        dn "tuple" (some x) (gptW (E0 Nd L N) Nd exp w).1.2 := by
  obtain ⟨vs, hv, hρ⟩ := point_tuple hn
  obtain ⟨v', agree⟩ := tuple_lift no hv
  refine ⟨v', fun x fx => ?_⟩
  rw [dn_tuple, hρ]
  rcases fx with ⟨k, rfl⟩ | wx
  · rw [eval_leaf, vT_top, denO_top]
  · rw [denO_bdd tlit_not wx, eval_ext wx fun t ht => (agree t ht.1.1).symm]

theorem tuple_disj_step {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd FunTop Nd L N) K')
    (dops : ElemDiff (ELd FunTop Nd L N) K') (jops : ElemDisj (ELd FunTop Nd L N) K') {x y : Term}
    (fx : TField (E0 Nd L N) x) (fy : TField (E0 Nd L N) y) {S : List (Term × Term)} {n : Nat}
    (gS : GoodB FunTop Nd L N exp S n) {w : GW} (hx : keyDen Nd L N exp (.cons (.atom "tuple") x) w)
    (hy : keyDen Nd L N exp (.cons (.atom "tuple") y) w) (lt : sz w < n) {m : Nat} (hm : K' + 4 ≤ m) :
    Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) (.atom "tuple") x y (.map S) = .ok (.atom "false") := by
  have nb : ∀ {z}, keyDen Nd L N exp (.cons (.atom "tuple") z) w → z ≠ .atom "bdd_bot" := fun h e => by
    subst e
    have := (keyDen_kind no h).2
    simp [dn, denO, isOpenTop, eval] at this
  have fC : ∀ {z}, TField (E0 Nd L N) z →
      FieldC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) "tuple" z := fun f =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f⟩))))
  have wl : ∀ {z}, TField (E0 Nd L N) z → Bdd (TupleLit (ELd FunTop Nd L N)) z := fun {z} f => by
    rcases f with ⟨k, rfl⟩ | wz
    · exact Bdd.leaf_iff.mpr ⟨k, "open", [], rfl, Or.inl rfl, by simp⟩
    · exact wz.mono fun t ht => by
        obtain ⟨⟨⟨k, tag, l, rfl, gt, el⟩, -⟩, -⟩ := ht
        exact ⟨k, tag, l, rfl, gt, fun e me => e0_eld (el e me)⟩
  refine disj_frame g no hK ops dops jops (fC fx) (fC fy) rfl (nb hx) (nb hy) gS hx hy lt hm fun w₁ h₁ gS₂ => ?_
  have sem := soundB g no hK (sound_all g no hK ops dops jops (sz w₁))
  obtain ⟨b, run, ex⟩ := tuple_walk_sound ops dops sem.toElemSound gS₂ (m := m) (by omega) (wl fx) (fun _ h => h)
    (wl fy) (fun _ h => h)
  cases b
  · exact run
  · exfalso
    rcases h₁ with ⟨mk, -⟩ | ⟨K₁, z, e, -⟩ | ⟨K₁, x₁, y₁, e, hn, hdx, hdy⟩
    · obtain ⟨k, z, S', e⟩ := no.shape _ mk; simp [disjKey] at e
    · simp [disjKey] at e
    · simp only [disjKey, Term.cons.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.atom.injEq,
        and_true, true_and] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨v', ev⟩ := tuple_eval_lift no hn
      have := ex rfl v'
      rw [ev x fx, ev y fy, hdx, hdy] at this
      cases this

end


section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

omit g in
/-- The components of a list value below its size evaluate list fields as the value's point does. -/
theorem list_eval_lift {w : GW} (hn : (gptW (E0 Nd L N) Nd exp w).1.1 = "list") :
    ∃ v' : LV (GWB (sz w)), v'.xs ≠ [] ∧ ¬tlw v'.last.1 ∧ ∀ x, LF (E0 Nd L N) x →
      eval (valL (ELd FunTop Nd L N) (fun a y => gdw (E0 Nd L N) Nd exp a y.1) v') x =
        dn "list" (some x) (gptW (E0 Nd L N) Nd exp w).1.2 := by
  obtain ⟨xs, last, hv, hρ⟩ := point_list hn
  obtain ⟨v', ne, ntl, e₂, agree⟩ := list_lift no hv
  refine ⟨v', ne, ntl, fun x fx => ?_⟩
  rw [dn_listL (e0Base no) fx (hρ.trans e₂), dL, eval_ext fx fun t ht => (agree t ht).symm]

theorem list_disj_step {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd FunTop Nd L N) K')
    (dops : ElemDiff (ELd FunTop Nd L N) K') (jops : ElemDisj (ELd FunTop Nd L N) K') {x y : Term}
    (fx : LF (E0 Nd L N) x) (fy : LF (E0 Nd L N) y) {S : List (Term × Term)} {n : Nat}
    (gS : GoodB FunTop Nd L N exp S n) {w : GW} (hx : keyDen Nd L N exp (.cons (.atom "list") x) w)
    (hy : keyDen Nd L N exp (.cons (.atom "list") y) w) (lt : sz w < n) {m : Nat} (hm : K' + 4 ≤ m) :
    Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) (.atom "list") x y (.map S) = .ok (.atom "false") := by
  have nb : ∀ {z}, keyDen Nd L N exp (.cons (.atom "list") z) w → z ≠ .atom "bdd_bot" := fun h e => by
    subst e
    have := (keyDen_kind no h).2
    simp [dn, denL, eval] at this
    obtain ⟨k, e⟩ := (listTop_iff _).mp this
    cases e
  have fC : ∀ {z}, LF (E0 Nd L N) z →
      FieldC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) "list" z := fun f =>
    Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f⟩)))
  have wl : ∀ {z}, LF (E0 Nd L N) z → Bdd (LLit (ELd FunTop Nd L N)) z := fun f => f.mono fun t ht => by
    obtain ⟨k, a, b, rfl, ha, hb⟩ := ht
    exact ⟨k, a, b, rfl, e0_eld ha, e0_eld hb⟩
  refine disj_frame g no hK ops dops jops (fC fx) (fC fy) rfl (nb hx) (nb hy) gS hx hy lt hm fun w₁ h₁ gS₂ => ?_
  have sem := soundB g no hK (sound_all g no hK ops dops jops (sz w₁))
  obtain ⟨b, run, ex⟩ := nl_walk_sound ops dops sem (tailB g no (sz w₁)) gS₂ (m := m) (by omega) (wl fx)
    (fun _ h => h) (wl fy) (fun _ h => h)
  cases b
  · exact run
  · exfalso
    rcases h₁ with ⟨mk, -⟩ | ⟨K₁, z, e, -⟩ | ⟨K₁, x₁, y₁, e, hn, hdx, hdy⟩
    · obtain ⟨k, z, S', e⟩ := no.shape _ mk; simp [disjKey] at e
    · simp [disjKey] at e
    · simp only [disjKey, Term.cons.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.atom.injEq,
        and_true, true_and] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨v', ne, ntl, ev⟩ := list_eval_lift no hn
      have := ex rfl v' ne ntl
      rw [ev x fx, ev y fy, hdx, hdy] at this
      cases this

end


section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- The components of a map value below its size evaluate map fields as the value's point does. -/
theorem map_eval_lift {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd FunTop Nd L N) K')
    (dops : ElemDiff (ELd FunTop Nd L N) K') {w : GW} (hn : (gptW (E0 Nd L N) Nd exp w).1.1 = "map") :
    ∃ v' : MW (GWB (sz w)), ∀ x, MField (E0 Nd L N) x →
      eval (valM (ELd FunTop Nd L N) (fun a y => gdw (E0 Nd L N) Nd exp a y.1) v') x =
        dn "map" (some x) (gptW (E0 Nd L N) Nd exp w).1.2 := by
  obtain ⟨fs, hv, hρ⟩ := point_map hn
  obtain ⟨v', e₂, agree⟩ := map_lift g no hK ops dops hv
  refine ⟨v', fun x fx => ?_⟩
  rw [dn_map, hρ, e₂]
  rcases fx with ⟨k, rfl⟩ | wx
  · rw [eval_leaf, denO_top]
    exact valM_true ⟨k, .atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩
      (by rw [show (Term.nil) = fieldsTerm [] by simp [fieldsTerm, Term.list], nsem_lit]; exact msem_open_top v')
  · rw [denO_bdd mlit_not wx, eval_ext wx fun t ht => (agree t ht.1).symm]

theorem map_disj_step {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd FunTop Nd L N) K')
    (dops : ElemDiff (ELd FunTop Nd L N) K') (jops : ElemDisj (ELd FunTop Nd L N) K') {x y : Term}
    (fx : MField (E0 Nd L N) x) (fy : MField (E0 Nd L N) y) {S : List (Term × Term)} {n : Nat}
    (gS : GoodB FunTop Nd L N exp S n) {w : GW} (hx : keyDen Nd L N exp (.cons (.atom "map") x) w)
    (hy : keyDen Nd L N exp (.cons (.atom "map") y) w) (lt : sz w < n) {m : Nat} (hm : K' + 4 ≤ m) :
    Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) (.atom "map") x y (.map S) = .ok (.atom "false") := by
  have nb : ∀ {z}, keyDen Nd L N exp (.cons (.atom "map") z) w → z ≠ .atom "bdd_bot" := fun h e => by
    subst e
    have := (keyDen_kind no h).2
    simp [dn, denO, isOpenTop, eval] at this
  have fC : ∀ {z}, MField (E0 Nd L N) z →
      FieldC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) "map" z := fun f =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, f⟩))))
  have wl : ∀ {z}, MField (E0 Nd L N) z → Bdd (MapLitV (ELd FunTop Nd L N)) z := fun {z} f => by
    rcases f with ⟨k, rfl⟩ | wz
    · exact Bdd.leaf_iff.mpr ⟨k, .atom "open", [], rfl, Or.inl rfl, by simp [FieldsV]⟩
    · exact wz.mono fun t ht => mapLitV_mono (fun e he => e0_eld he) ht.1
  refine disj_frame g no hK ops dops jops (fC fx) (fC fy) rfl (nb hx) (nb hy) gS hx hy lt hm fun w₁ h₁ gS₂ => ?_
  have sem := soundB g no hK (sound_all g no hK ops dops jops (sz w₁))
  obtain ⟨b, run, ex⟩ := map_walk_sound ops dops sem jops gS₂ (m := m) hm (wl fx) (fun _ h => h) (wl fy)
    (fun _ h => h)
  cases b
  · exact run
  · exfalso
    rcases h₁ with ⟨mk, -⟩ | ⟨K₁, z, e, -⟩ | ⟨K₁, x₁, y₁, e, hn, hdx, hdy⟩
    · obtain ⟨k, z, S', e⟩ := no.shape _ mk; simp [disjKey] at e
    · simp [disjKey] at e
    · simp only [disjKey, Term.cons.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.atom.injEq,
        and_true, true_and] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨v', ev⟩ := map_eval_lift g no hK ops dops hn
      have := ex rfl v'
      rw [ev x fx, ev y fy, hdx, hdy] at this
      cases this

end


section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- The disjointness checks of lazily checked fields of the group give Booleans at every seen set. -/
theorem lazy_disj_total {K' : Nat} (ops : ElemOk (ELd FunTop Nd L N) K') (dops : ElemDiff (ELd FunTop Nd L N) K')
    (jops : ElemDisj (ELd FunTop Nd L N) K') {name : String} {x y : Term}
    (fx : FieldC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) name x)
    (fy : FieldC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) name y)
    (lz : LazyKey (.atom name)) (S : List (Term × Term)) :
    BoolAt (K' + 5) (fun m => Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D m) (.atom name) x y (.map S)) := by
  have tail := (tailB g no 0).ok
  rcases lz with h | h | h <;> simp only [Term.atom.injEq] at h <;> subst h
  · have mf : ∀ {z}, MField (E0 Nd L N) z → OField (MapOk (ELd FunTop Nd L N)) z := fun f =>
      f.imp id fun wz => wz.mono fun t ht => mlit_ok ⟨mapLitV_mono (fun e he => e0_eld he) ht.1, ht.2⟩
    have wl : ∀ {w}, OField (MapOk (ELd FunTop Nd L N)) w → Bdd (MapLit (ELd FunTop Nd L N)) w := fun {w} f => by
      rcases f with ⟨k, rfl⟩ | wx
      · exact Bdd.leaf_iff.mpr ⟨k, .atom "open", [], rfl, MapTag.atom_open, by simp⟩
      · exact wx.mono fun _ h => h.1
    obtain ⟨b, run⟩ := map_total ops dops jops S (mf (fieldC_map fx))
    refine bdd_disjoint_totalP (.atom "map") (.tuple #[.atom "open", .nil]) (K' + 5) (MapPos (ELd FunTop Nd L N))
      (MapLit (ELd FunTop Nd L N)) rfl ⟨.atom "open", [], rfl, MapTag.atom_open, by simp⟩ S
      (fun _ S' _ p t hp ht => ?_) (fun _ S' _ p negs hp hn => ?_) (wl (mf (fieldC_map fx))) (fun _ h => h)
      (wl (mf (fieldC_map fy))) (fun _ h => h)
      ⟨b, fun m hm => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using run m (by omega)⟩
    · simp only [line_inter_map]
      rcases map_line_ok ops S' hp ht with line | ⟨p', hp', line⟩
      · exact Or.inl fun m hm => line m (by omega)
      · refine Or.inr ⟨p', hp', ?_, fun m hm => line m (by omega)⟩
        obtain ⟨_, _, rfl, _⟩ := hp'
        exact ⟨_, _, rfl⟩
    · obtain ⟨tag, l, rfl, gt, hl⟩ := hp
      obtain ⟨b, hb⟩ := init_total ops dops jops S' gt hl hn
      exact ⟨b, fun m hm => by dsimp only; rw [line_empty_map]; exact hb m (by omega)⟩
  · have tf : ∀ {z}, TField (E0 Nd L N) z → Bdd (TupleLit (ELd FunTop Nd L N)) z := fun {z} f => by
      rcases f with ⟨k, rfl⟩ | wz
      · exact Bdd.leaf_iff.mpr ⟨k, "open", [], rfl, Or.inl rfl, by simp⟩
      · exact wz.mono fun t ht => by
          obtain ⟨⟨⟨k, tag, l, rfl, gt, el⟩, -⟩, -⟩ := ht
          exact ⟨k, tag, l, rfl, gt, fun e me => e0_eld (el e me)⟩
    have field : TupleField (ELd FunTop Nd L N) x := (fieldC_tuple fx).imp id fun wz => wz.mono fun t ht => by
      obtain ⟨⟨⟨k, tag, l, rfl, gt, el⟩, nt⟩, -⟩ := ht
      exact ⟨⟨k, tag, l, rfl, gt, fun e me => e0_eld (el e me)⟩, nt⟩
    obtain ⟨b, run⟩ := tuple_total ops dops S field
    refine bdd_disjoint_totalP (.atom "tuple") (.tuple #[.atom "open", .nil]) (K' + 5) (TuplePos (ELd FunTop Nd L N))
      (TupleLit (ELd FunTop Nd L N)) rfl ⟨"open", [], rfl, Or.inl rfl, by simp⟩ S (fun _ S' _ p t hp ht => ?_)
      (fun _ S' _ p negs hp hn => ?_) (tf (fieldC_tuple fx)) (fun _ h => h) (tf (fieldC_tuple fy)) (fun _ h => h)
      ⟨b, fun m hm => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using run m (by omega)⟩
    · simp only [line_inter_tuple]
      rcases line_ok ops hp ht with line | ⟨p', hp', line⟩
      · exact Or.inl fun m hm => line m _ (by omega)
      · refine Or.inr ⟨p', hp', ?_, fun m hm => line m _ (by omega)⟩
        obtain ⟨_, _, rfl, _⟩ := hp'
        exact ⟨_, _, rfl⟩
    · obtain ⟨tag, l, rfl, -, el⟩ := hp
      obtain ⟨b, hb⟩ := line_seen_total (tag := tag) ops dops S' el hn
      exact ⟨b, fun m hm => by dsimp only; rw [line_empty_tuple]; exact hb m (by omega)⟩
  · have lf : ∀ {z}, LF (E0 Nd L N) z → Bdd (LLit (ELd FunTop Nd L N)) z := fun f => f.mono fun t ht => by
      obtain ⟨k, a, b, rfl, ha, hb⟩ := ht
      exact ⟨k, a, b, rfl, e0_eld ha, e0_eld hb⟩
    obtain ⟨b, run⟩ := list_total ops dops tail S (lf (fieldC_list fx))
    refine bdd_disjoint_totalP (.atom "list") (.tuple #[.atom "term", .atom "term"]) (K' + 5)
      (ListPos (ELd FunTop Nd L N)) (LLit (ELd FunTop Nd L N)) rfl ⟨_, _, rfl, ops.term, ops.term⟩ S
      (fun _ S' _ p t hp ht => ?_) (fun _ S' _ p negs hp hn => ?_) (lf (fieldC_list fx)) (fun _ h => h)
      (lf (fieldC_list fy)) (fun _ h => h)
      ⟨b, fun m hm => by simpa [Elixir.Module.Types.Descr.«empty_key?/3»] using run m (by omega)⟩
    · simp only [line_inter_list]
      obtain ⟨q, hq, run⟩ := list_line_ok ops hp ht S'
      rcases hq with rfl | hq
      · exact Or.inl fun m hm => run m (by omega)
      · refine Or.inr ⟨q, hq, ?_, fun m hm => run m (by omega)⟩
        obtain ⟨a, b, rfl, -⟩ := hq
        exact ⟨a, b, rfl⟩
    · obtain ⟨a, b, rfl, ha, hb⟩ := hp
      obtain ⟨bl, hbl⟩ := line_list_total ops dops tail S' ha hb hn
      exact ⟨bl, fun m hm => by dsimp only; rw [line_empty_list]; exact hbl m (by omega)⟩

end


section
variable {Nd L : List Term} {N K : Nat} {exp : Term → Term} (g : GroupOk Nd L N K)
  (no : NodesOk FunTop Nd L N exp)
include g no

/-- The disjointness check of semantic types, under a seen set whose keys hold no values below a size, answers true
only when they share no value below it. -/
theorem disj_sound {K' : Nat} (hK : K + 3 ≤ K') (ops : ElemOk (ELd FunTop Nd L N) K')
    (dops : ElemDiff (ELd FunTop Nd L N) K') (jops : ElemDisj (ELd FunTop Nd L N) K') {a b : Term}
    (ha : ELd FunTop Nd L N a) (hb : ELd FunTop Nd L N b) {S : List (Term × Term)} {n : Nat}
    (gS : GoodB FunTop Nd L N exp S n) {m : Nat} (hm : K' + 11 ≤ m)
    (run : Elixir.Module.Types.Descr.«disjoint_seen?/3» (D m) a b (.map S) = .ok (.atom "true"))
    (w : GW) (lt : sz w < n) (hwa : gdw (E0 Nd L N) Nd exp a w) (hwb : gdw (E0 Nd L N) Nd exp b w) : False := by
  -- Types other than two maps are checked through the emptiness of their intersection.
  have viaInter : (Elixir.Module.Types.Descr.«bare_intersection/2» (D m) a b).bind
      (fun c => Elixir.Module.Types.Descr.«empty_seen?/2» (D m) c (.map S)) = .ok (.atom "true") → False := by
    intro h
    obtain ⟨c, hc, runc, semc⟩ := eld_inter g no ha hb
    rw [runc m (by omega)] at h
    exact (sound_all g no hK ops dops jops n S gS).1 c m hc (by omega) h w lt ((semc w).mpr ⟨hwa, hwb⟩)
  rcases ha.2 with rfl | mn | ⟨A, rfl, sA⟩
  · exact viaInter (by rw [← disj_seen_nonmap_l _ _ _ (fun X h => by cases h)]; exact run)
  · obtain ⟨k, x, S', e⟩ := no.shape _ mn
    exact viaInter (by rw [← disj_seen_nonmap_l _ _ _ (fun X h => by rw [e] at h; cases h)]; exact run)
  rcases hb.2 with rfl | mn | ⟨B, rfl, sB⟩
  · exact viaInter (by rw [← disj_seen_nonmap_r _ _ _ (fun X h => by cases h)]; exact run)
  · obtain ⟨k, x, S', e⟩ := no.shape _ mn
    exact viaInter (by rw [← disj_seen_nonmap_r _ _ _ (fun X h => by rw [e] at h; cases h)]; exact run)
  -- Two maps: the walk over their common fields.
  rw [gdw_map_iff g no] at hwa hwb
  have pt := (gptW (E0 Nd L N) Nd exp w).2
  generalize hq : (gptW (E0 Nd L N) Nd exp w).1 = q at hwa hwb pt
  obtain ⟨name, p⟩ := q
  simp only at hwa hwb pt
  have hq₁ : (gptW (E0 Nd L N) Nd exp w).1.1 = name := by rw [hq]
  have hq₂ : (gptW (E0 Nd L N) Nd exp w).1.2 = p := by rw [hq]
  have kd : ∀ {X : List (Term × Term)} {x}, mapLookup X (.atom name) = some x →
      dn name (mapLookup X (.atom name)) p = Bool.true → keyDen Nd L N exp (.cons (.atom name) x) w :=
    fun {X x} h d => Or.inr (Or.inl ⟨name, x, rfl, hq₁, by rw [hq₂, ← h]; exact d⟩)
  have calls : ∀ {X Y : List (Term × Term)}, DescrC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N))
      (MField (E0 Nd L N)) X → DescrC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) Y →
      ∀ e ∈ mapEntries X, ∀ y, mapLookup Y e.1 = some y → DisjTot (K' + 5) (.map S) e.1 e.2 y := by
    intro X Y sX sY e me y hy
    have hx := mapLookup_of_mem_mapEntries me
    obtain ⟨nm, -, key⟩ := sX.keys e.1 (by simp [hx])
    rw [key] at hx hy ⊢
    refine ⟨fun lz => lazy_disj_total g no ops dops jops (sX.fields nm e.2 hx) (sY.fields nm y hy) lz S,
      fun lz d' hd => ?_⟩
    obtain ⟨w', run', k, -⟩ := fieldC_inter (FV := FVal (E0 Nd L N) (gdw (E0 Nd L N) Nd exp)) (groupOps no 1)
      no.fn.ops (m := d') (by omega) (sX.fields nm e.2 hx) (sY.fields nm y hy)
    refine ⟨w', run', fun kw => ?_⟩
    rcases fieldC_cases (k kw).1 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Bool.false, by simp [Elixir.Module.Types.Descr.«empty_key?/3», boolAtom]⟩
    · exact ⟨Bool.false, by simp [Elixir.Module.Types.Descr.«empty_key?/3», boolAtom]⟩
    · have := fieldC_fun (k kw).1
      subst this
      exact ⟨Bool.false, fun_top_ne _ _⟩
    all_goals exact absurd (by simp [LazyKey]) lz
  -- The common field of the value, whichever map the walk iterates.
  have out : ∀ {X Y : List (Term × Term)}, DescrC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N))
      (MField (E0 Nd L N)) X → DescrC FunTop (TField (E0 Nd L N)) (LF (E0 Nd L N)) (MField (E0 Nd L N)) Y →
      dn name (mapLookup X (.atom name)) p = Bool.true → dn name (mapLookup Y (.atom name)) p = Bool.true →
      (∀ e ∈ mapEntries X, ∀ y, mapLookup Y e.1 = some y → DisjOut (K' + 5) (.map S) e.1 e.2 y) → False := by
    intro X Y sX sY dX dY walk
    cases hx : mapLookup X (.atom name) with
    | none => rw [hx, dn_none] at dX; cases dX
    | some x =>
    cases hy : mapLookup Y (.atom name) with
    | none => rw [hy, dn_none] at dY; cases dY
    | some y =>
    obtain ⟨e, me, qe, ex⟩ := lookup_entry hx
    have e1 : e.1 = .atom name := by simpa using Lynx.Term.compareExact_eq_symm qe
    have o := walk e me y (by rw [e1]; exact hy)
    rw [e1, ex] at o
    have fx := sX.fields name x hx
    have fy := sY.fields name y hy
    have kx := kd hx dX
    have ky := kd hy dY
    by_cases lz : LazyKey (.atom name)
    · obtain ⟨d', hd', r⟩ := o.1 lz
      have f : Elixir.Module.Types.Descr.«bdd_disjoint?/4» (D d') (.atom name) x y (.map S) =
          .ok (.atom "false") := by
        rcases lz with h | h | h <;> simp only [Term.atom.injEq] at h <;> subst h
        · exact map_disj_step g no hK ops dops jops (fieldC_map fx) (fieldC_map fy) gS kx ky lt (by omega)
        · exact tuple_disj_step g no hK ops dops jops (fieldC_tuple fx) (fieldC_tuple fy) gS kx ky lt (by omega)
        · exact list_disj_step g no hK ops dops jops (fieldC_list fx) (fieldC_list fy) gS kx ky lt (by omega)
      rw [f] at r; simp at r
    · obtain ⟨d', hd', w', r, o'⟩ := o.2 lz
      obtain ⟨w'', r', k, sem⟩ := fieldC_inter (FV := FVal (E0 Nd L N) (gdw (E0 Nd L N) Nd exp)) (groupOps no 1)
        no.fn.ops (m := d') (by omega) fx fy
      rw [r] at r'; cases r'
      have hd := sem p pt.2
      rw [hx] at dX; rw [hy] at dY
      rw [dX, dY] at hd
      cases kw : kept (.atom name, w')
      · rw [keptO_false kw, dn_none] at hd; cases hd
      · rcases o' with o' | o'
        · rw [kw] at o'; cases o'
        · rcases fieldC_cases (k kw).1 with rfl | rfl | rfl | rfl | rfl | rfl
          · simp [Elixir.Module.Types.Descr.«empty_key?/3»] at o'
          · simp [Elixir.Module.Types.Descr.«empty_key?/3»] at o'
          · have := fieldC_fun (k kw).1
            subst this
            rw [fun_top_ne] at o'; simp at o'
          all_goals exact lz (by simp [LazyKey])
  obtain ⟨sa, hsa⟩ : ∃ sa : Int, Erlang.erlang.«map_size/1» (.map A) = .ok (.integer sa) :=
    ⟨_, by simp [Erlang.erlang.«map_size/1»]; rfl⟩
  obtain ⟨sb, hsb⟩ : ∃ sb : Int, Erlang.erlang.«map_size/1» (.map B) = .ok (.integer sb) :=
    ⟨_, by simp [Erlang.erlang.«map_size/1»]; rfl⟩
  rw [disj_seen_maps _ _ _ _ sA.static sB.static] at run
  have h' := not_true run
  rw [Elixir.Module.Types.Descr.«non_disjoint_intersection?/3».eq_def] at h'
  by_cases gt : sa > sb
  · simp [hsa, hsb, gt, Erlang.maps.«iterator/1»] at h'
    have walk := iter_disj_gen (K' + 5) A (.map S) (mapEntries B) (descrC_keys sB) (calls sB sA) m
      (by have := descrC_six sB; omega) h'
    exact out sB sA hwb hwa walk
  · simp [hsa, hsb, gt, Erlang.maps.«iterator/1»] at h'
    have walk := iter_disj_gen (K' + 5) B (.map S) (mapEntries A) (descrC_keys sA) (calls sA sB) m
      (by have := descrC_six sA; omega) h'
    exact out sA sB hwa hwb walk

end

end Elixir.STTDescrProofsTest.Nest
