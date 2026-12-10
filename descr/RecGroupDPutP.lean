module

public import Erlang.program
public import RecGroupDPutA
public import RecGroupMapPut

@[expose] public section

namespace Elixir.STTDescrProofsTest.Nest
open Lynx Lynx.Term BddProofs

/-! Puts at finite atom keys over the leveled classes of a group: `map_put_key_bdd/5` keeps the literals of a level
when the value lies in it, so the puts of `map_update_named_keys/8` give map fields of the level of the popped lines
(`put_linesLm`, `union_namedL`), which `map_union_all/1` can then unite over the levels. -/

section
variable {E Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K : Nat}

/-- `map_put_key_leaf/4` keeps the literals of a class holding the value. -/
theorem put_leafM (ob : OptBase Ty V den K) (inc : ∀ {a}, E a → Ty a) (a : String) {v : Term} (hv : E v) {lit : Term}
    (hl : MLit E lit) :
    ∃ lit', Elixir.Module.Types.Descr.«map_put_key_leaf/4» lit (.atom a) v (.atom "false") = .ok lit' ∧
      MLit E lit' ∧ IsLeaf lit' := by
  obtain ⟨⟨k, tag, l, rfl, g, sl⟩, -, -⟩ := hl
  obtain ⟨k', l', runS, leaf, ml', -⟩ := store_leafL (den := den) ob inc g sl a (putFieldV hv)
  refine ⟨_, ?_, ml', ⟨k', tag, fieldsTerm l', rfl⟩⟩
  unfold Elixir.Module.Types.Descr.«map_put_key_leaf/4»
  simp [runS, leaf]

theorem put_topM (ob : OptBase Ty V den K) (inc : ∀ {a}, E a → Ty a) (a : String) {v : Term} (hv : E v) (k : Int) :
    ∃ lit', Elixir.Module.Types.Descr.«map_put_key_leaf/4» (.tuple #[.integer k, .atom "open", .nil]) (.atom a)
        v (.atom "false") = .ok lit' ∧ MLit E lit' ∧ IsLeaf lit' := by
  have sl : FieldsV E [] := ⟨by simp, by simp⟩
  obtain ⟨k', l', runS, leaf, ml', -⟩ := store_leafL (den := den) ob inc (Or.inl rfl) sl a (putFieldV hv)
  refine ⟨_, ?_, ml', ⟨k', .atom "open", fieldsTerm l', rfl⟩⟩
  unfold Elixir.Module.Types.Descr.«map_put_key_leaf/4»
  have e : fieldsTerm ([] : List (Term × Term)) = .nil := rfl
  rw [e] at runS
  simp [runS, leaf]

/-- `map_put_key_bdd/5` keeps the literals of a class holding the value. -/
theorem put_bdd_mem (ob : OptBase Ty V den K) (inc : ∀ {a}, E a → Ty a) (a : String) {v : Term} (hv : E v) :
    ∀ (ok : Term → Prop) (r : Term), Bdd ok r → (∀ t, ok t → MLit E t ∧ Lacks a t) → ∀ p : Bool,
      ∃ r', Elixir.Module.Types.Descr.«map_put_key_bdd/5» r (.atom a) v (.atom "false") (boolAtom p) = .ok r' ∧
        Bdd (MLit E) r' := by
  refine Bdd.induction (P := fun ok r => (∀ t, ok t → MLit E t ∧ Lacks a t) → ∀ p : Bool, ∃ r',
      Elixir.Module.Types.Descr.«map_put_key_bdd/5» r (.atom a) v (.atom "false") (boolAtom p) = .ok r' ∧
        Bdd (MLit E) r') ?_ ?_ ?_ ?_
  · intro ok _ p
    cases p
    · obtain ⟨lit', run, ml', il'⟩ := put_topM (den := den) ob inc a hv 61102469
      refine ⟨lit', ?_, by obtain ⟨k, x, y, rfl⟩ := il'; exact Bdd.leaf_iff.mpr ml'⟩
      simp [Elixir.Module.Types.Descr.«map_put_key_bdd/5», boolAtom, run]
    · refine ⟨.atom "bdd_top", ?_, Bdd.top⟩
      simp [Elixir.Module.Types.Descr.«map_put_key_bdd/5», boolAtom]
  · intro ok _ p
    refine ⟨.atom "bdd_bot", ?_, Bdd.bot⟩
    simp [Elixir.Module.Types.Descr.«map_put_key_bdd/5»]
  · intro ok k x y okl hok p
    obtain ⟨ml, -⟩ := hok _ okl
    obtain ⟨lit', run, ml', il'⟩ := put_leafM (den := den) ob inc a hv ml
    refine ⟨lit', ?_, by obtain ⟨k, x, y, rfl⟩ := il'; exact Bdd.leaf_iff.mpr ml'⟩
    simp [Elixir.Module.Types.Descr.«map_put_key_bdd/5», run]
  · intro ok h lit c u d il okl _ _ _ ic iu id hok p
    obtain ⟨ml, -⟩ := hok _ okl
    have hok' : ∀ t, Above ok lit t → MLit E t ∧ Lacks a t := fun t ht => hok t ht.1
    obtain ⟨lit', rl, ml', il'⟩ := put_leafM (den := den) ob inc a hv ml
    obtain ⟨c', rc, wc⟩ := ic hok' Bool.true
    obtain ⟨u', ru, wu⟩ := iu hok' p
    obtain ⟨d', rd, wd⟩ := id hok' p
    have bc := put_before wc lit'
    have bu := put_before wu lit'
    have bd := put_before wd lit'
    obtain ⟨r, rr, wr, -⟩ := put_node (V := Unit) (den := fun _ _ => True) ml' il' wc wu wd _ rfl
    refine ⟨r, ?_, wr⟩
    have rc' : Elixir.Module.Types.Descr.«map_put_key_bdd/5» c (.atom a) v (.atom "false") (.atom "true") = .ok c' := rc
    rw [Elixir.Module.Types.Descr.«map_put_key_bdd/5».eq_def]
    simp only [rl, rc', ru, rd, bu, bd, bc, Lynx.Except.ok_bind]
    rw [← rr]
    rw [← bp_and, ← bp_and]
    generalize bp (∀ l, head c' = some l → compare (fuel lit' l) lit' l = .lt) = x
    generalize bp (∀ l, head u' = some l → compare (fuel lit' l) lit' l = .lt) = y
    generalize bp (∀ l, head d' = some l → compare (fuel lit' l) lit' l = .lt) = z
    cases x <;> cases y <;> cases z <;> simp [boolAtom]

end

section
variable {B Ty : Term → Prop} {V : Type} {den : Term → V → Prop} {K M : Nat} {F : Nat → Term → Prop}
  (ob : OptBase B V den K) (mz : MapEx B V den (K + 4)) (obT : OptBase Ty V den K)
  (mono : ∀ {i a}, F i a → F (i + 1) a) (inB : ∀ {a}, B a → F 0 a) (subB : ∀ {a}, B a → Ty a)
  (sub : ∀ {i a}, F i a → Ty a) (ops : ∀ S i, i < M → OptUAt (F i) (F i) (F (i + 1)) V den K S)
  (cv : ∀ {x}, MField B x → ∀ w, denMF B den x w = denMF Ty den x w)
include ob mz obT mono inB subB sub ops cv

/-- The force clause of `map_update_named_key/5` putting a value of `B` at an atom of lines over `B`: map fields of
the level of the popped lines holding, over `Ty`, the maps of the lines with the key set to a value of the type. -/
theorem put_linesLm {n : Nat} (hn : K + 4 ≤ n) (a : String) {v : Term} (hv : B v) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : fcost lines ≤ M) :
    ∃ bdds : List Term, (∀ (ow : Bool) (Fo : Term),
        (ow = Bool.true → Elixir.Module.Types.Descr.«map_dnf_fetch_static/2» (D (n + 3)) (Term.list lines) (.atom a) =
          .ok Fo) →
        Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3)) (Term.list lines) (.atom a)
          (.tuple #[.tuple #[.atom "constant", .tuple #[v, .atom "false"]], .atom "force"]) (.atom "true")
          (boolAtom ow) = .ok (.tuple #[Term.list bdds, if ow then Fo else .atom "nil"])) ∧ bdds.length ≤ 1 ∧
      (∀ b ∈ bdds, MField (F (fcost lines)) b) ∧
      ∀ w, (∃ b ∈ bdds, denMF Ty den b w = Bool.true) ↔
        PutAt den v a w ∧ ∃ L ∈ lines, ∃ o, InMLine den L (setK a o w) := by
  have lp := leafPut_putO obT a (subB hv)
  have hvF : F (fcost lines) v := lvl_le mono (Nat.zero_le _) (inB hv)
  have incF : ∀ {x}, F (fcost lines) x → Ty x := fun h => sub h
  obtain ⟨r, rr, fr, kr, sr⟩ := mdnf_popL ob mz obT mono inB subB sub ops cv hn a lines hl hc
  rcases kr with ⟨k, rfl⟩ | wr
  · obtain ⟨lit', run, ml', il', sem⟩ := lp.top k
    obtain ⟨lit'', run', ml'', -⟩ := put_topM (den := den) obT incF a hvF k
    rw [run] at run'; cases run'
    refine ⟨[lit'], fun ow Fo hF => ?_, by simp, fun b mb => by
      rw [List.mem_singleton] at mb; subst mb; obtain ⟨k', x, y, rfl⟩ := il'; exact Or.inr (Bdd.leaf_iff.mpr ml''),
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
  -- The literals of the popped field lie in the level.
  have wF : Bdd (MLit (F (fcost lines))) r := by
    rcases fr with ⟨k, rfl⟩ | wF
    · exact absurd ⟨_, rfl⟩ (mlit_not _ (Bdd.leaf_iff.mp wr).1)
    · exact wF
  obtain ⟨r'', run', wr''⟩ := put_bdd_mem (den := den) obT incF a hvF _ r (bdd_and wF wr)
    (fun t h => ⟨h.1, h.2.2⟩) Bool.false
  rw [run] at run'; cases run'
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
  refine ⟨[r'], fun ow Fo hF => ?_, by simp, fun b mb => by rw [List.mem_singleton] at mb; subst mb; exact Or.inr wr'',
    fun w => ?_⟩
  · have run' : Elixir.Module.Types.Descr.«map_put_key_bdd/5» r (.atom a) v (.atom "false") (.atom "false") = .ok r' := run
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
    rw [denMF_bdd (wr'.mono fun _ h => h), ← sr, denMF_bdd wr₀]
    by_cases hp : PutAt den v a w
    · rw [(sem w).1 hp]; simp [hp]
    · rw [(sem w).2 rfl hp]; simp [hp]

/-- `map_update_named_keys/8` forcing a value of `B` at a list of atoms of lines over `B`: the puts at each atom, map
fields of the level of the popped lines. -/
theorem union_namedL {n : Nat} (hn : K + 4 ≤ n) {v : Term} (hv : B v) (lines : List Term)
    (hl : ∀ L ∈ lines, MLine B L ∧ ∃ w, InMLine den L w) (hc : fcost lines ≤ M) :
    ∀ (A : List String) (Y : List Term) (f : Bool), ∃ bdds : List Term,
      Elixir.Module.Types.Descr.«map_update_named_keys/8» (D (n + 4)) (.tuple #[.map [], Term.list Y, .nil, boolAtom f])
        (Term.list lines) (Term.list (A.map Term.atom)) (forceOp v) (.atom "true") (.atom "true") (.atom "false")
        (.atom "true") = .ok (.tuple #[.map [], Term.list (bdds ++ Y), .nil, boolAtom (f || !A.isEmpty)]) ∧
      (∀ b ∈ bdds, MField (F (fcost lines)) b) ∧ bdds.length ≤ A.length ∧
      ∀ w, (∃ b ∈ bdds, denMF Ty den b w = Bool.true) ↔
        ∃ a ∈ A, PutAt den v a w ∧ ∃ L ∈ lines, ∃ o, InMLine den L (setK a o w) := by
  -- The fold over the keys.
  have loop : ∀ (A : List String) (Y : List Term) (f : Bool), ∃ bdds : List Term,
      Erlang.lists.«foldl_1/3» (D (n + 4))
        (.function false "Elixir.Module.Types.Descr" "-map_update_named_keys/8-fun-0-" 2
          #[Term.list lines, forceOp v, .atom "true", .atom "true", .atom "true", .atom "false", .atom "true"])
        (.tuple #[.map [], Term.list Y, .nil, boolAtom f]) (Term.list (A.map Term.atom)) =
        .ok (.tuple #[.map [], Term.list (bdds ++ Y), .nil, boolAtom (f || !A.isEmpty)]) ∧
      (∀ b ∈ bdds, MField (F (fcost lines)) b) ∧ bdds.length ≤ A.length ∧
      ∀ w, (∃ b ∈ bdds, denMF Ty den b w = Bool.true) ↔
        ∃ a ∈ A, PutAt den v a w ∧ ∃ L ∈ lines, ∃ o, InMLine den L (setK a o w) := by
    intro A
    induction A with
    | nil => intro Y f; exact ⟨[], by simp [Erlang.lists.«foldl_1/3», Term.list], by simp, by simp, by simp⟩
    | cons a rest ih =>
      intro Y f
      obtain ⟨ba, rba, lba, fba, sba⟩ := put_linesLm ob mz obT mono inB subB sub ops cv hn a hv lines hl hc
      have rba : Elixir.Module.Types.Descr.«map_update_named_key/5» (D (n + 3)) (Term.list lines) (.atom a)
          (forceOp v) (.atom "true") (.atom "false") = .ok (.tuple #[Term.list ba, .atom "nil"]) := by
        simpa [boolAtom] using rba Bool.false .nil (by simp)
      obtain ⟨br, rbr, fbr, lbr, sbr⟩ := ih (ba ++ Y) Bool.true
      refine ⟨br ++ ba, ?_, fun b mb => ?_, by simp; omega, fun w => ?_⟩
      · rw [Erlang.lists.«foldl_1/3».eq_def]
        simp only [Term.list, List.map] at rbr ⊢
        simp [Erlang.program.«Elixir.Module.Types.Descr:-map_update_named_keys/8-fun-0-/2».pure,
          Elixir.Module.Types.Descr.«-map_update_named_keys/8-fun-0-/9», rba,
          append_list]
        simpa [boolAtom, Term.list] using rbr
      · rcases List.mem_append.mp mb with mb | mb
        · exact fbr b mb
        · exact fba b mb
      · constructor
        · rintro ⟨b, mb, hb⟩
          rcases List.mem_append.mp mb with mb | mb
          · obtain ⟨a', ma', h⟩ := (sbr w).mp ⟨b, mb, hb⟩
            exact ⟨a', List.mem_cons_of_mem _ ma', h⟩
          · exact ⟨a, List.mem_cons_self, (sba w).mp ⟨b, mb, hb⟩⟩
        · rintro ⟨a', ma', h⟩
          rcases List.mem_cons.mp ma' with rfl | ma'
          · obtain ⟨b, mb, hb⟩ := (sba w).mpr h
            exact ⟨b, List.mem_append_right _ mb, hb⟩
          · obtain ⟨b, mb, hb⟩ := (sbr w).mpr ⟨a', ma', h⟩
            exact ⟨b, List.mem_append_left _ mb, hb⟩
  intro A Y f
  obtain ⟨bdds, run, fb, lb, sb⟩ := loop A Y f
  refine ⟨bdds, ?_, fb, lb, sb⟩
  simp [Elixir.Module.Types.Descr.«map_update_named_keys/8», Erlang.erlang.«element/2», Erlang.erlang.«==/2»,
    Erlang.erlang.«not/1», Erlang.lists.«foldl/3», Erlang.erlang.«is_function/2», Lynx.Except.orElse]
  cases A with
  | nil =>
    simp [Term.list, Erlang.lists.«foldl_1/3»] at run
    obtain rfl : bdds = [] := by simpa using (list_inj run).symm
    simp [Term.list]
  | cons a t => simp only [Term.list, List.map] at run ⊢; rw [Erlang.lists.«foldl_1/3».eq_def] at run; simpa using run

end

end Elixir.STTDescrProofsTest.Nest
